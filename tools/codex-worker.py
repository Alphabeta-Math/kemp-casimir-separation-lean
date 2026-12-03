#!/usr/bin/env python3
"""Project-local Codex launcher: owner-selected model and three process slots."""
import datetime
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

root = Path(__file__).resolve().parent.parent
slots = root / '.lake' / 'codex-worker-slots'
slots.mkdir(parents=True, exist_ok=True)
handle = None
while handle is None:
    for index in range(3):
        candidate = (slots / f'{index}.lock').open('a+')
        try:
            fcntl.flock(candidate, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            candidate.close()
            continue
        handle = candidate
        slot = index
        break
    if handle is None:
        time.sleep(0.25)

args = sys.argv[1:]
for index, arg in enumerate(args[:-1]):
    if arg in ('--model', '-m'):
        args[index + 1] = 'gpt-6.1-sol'
real_codex = os.environ.get('KEMP_REAL_CODEX', '/home/lazyinspirit/.local/bin/codex')
record = {'time': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'pid': os.getpid(), 'slot': slot,
          'model': 'gpt-6.1-sol', 'reasoning_effort': 'high',
          'automatic_compaction_tokens': 500000}
log = root / 'evidence' / 'worker-launches.jsonl'
log.parent.mkdir(parents=True, exist_ok=True)
with log.open('a') as output:
    fcntl.flock(output, fcntl.LOCK_EX)
    output.write(json.dumps(record) + '\n')
    output.flush()
child = subprocess.Popen([real_codex, *args])

def forward(signum, _frame):
    if child.poll() is None:
        child.send_signal(signum)

signal.signal(signal.SIGTERM, forward)
signal.signal(signal.SIGINT, forward)
try:
    sys.exit(child.wait())
finally:
    handle.close()
