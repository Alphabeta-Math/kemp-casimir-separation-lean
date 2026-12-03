#!/usr/bin/env bash
set -euo pipefail
project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
engine_dir=${KEMP_WORKFLOW_ENGINE_DIR:-/home/lazyinspirit/Projects/workflow-engines}
export PATH="/home/lazyinspirit/.elan/bin:/home/lazyinspirit/.local/bin:/usr/local/bin:/usr/bin:/bin:$PATH"
export CODEX_BIN="$project_dir/tools/codex-worker.py"
export LEAN_WORKFLOW_COMPILE_JOBS=1
export LEAN_WORKFLOW_PROOF_TEAMS=2
cd -- "$engine_dir"
if [[ ${1:-run} == run ]]; then
  exec bash tools/lean-workflow/run-bounded.sh "$project_dir"
fi
exec node tools/tsx-run.mjs tools/lean-workflow/cli.mts "$1" "$project_dir"
