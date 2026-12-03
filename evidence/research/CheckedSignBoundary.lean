import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Set Filter Topology

namespace KempSeparator

/-- An ordered positive-to-negative transition has a separating zero, including zero plateaus. -/
theorem sign_boundary (H : Real → Real) (hH : Continuous H) (a b : Real)
    (hab : a < b) (ha : 0 < H a) (hb : H b < 0)
    (horder : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, 0 < H x → H y < 0 → x < y) :
    ∃ z : Real, a < z ∧ z < b ∧ H z = 0 ∧
      ∀ x ∈ Icc a b, H x ≠ 0 →
        ((0 < H x ↔ x < z) ∧ (H x < 0 ↔ z < x)) := by
  let L : Set Real := {x | x ∈ Icc a b ∧ 0 < H x}
  have haL : a ∈ L := ⟨⟨le_rfl, hab.le⟩, ha⟩
  have hne : L.Nonempty := ⟨a, haL⟩
  have hbd : BddAbove L := ⟨b, fun _ hx => hx.1.2⟩
  let z := sSup L
  have haz : a ≤ z := le_csSup hbd haL
  have hzb : z ≤ b := csSup_le hne (fun _ hx => hx.1.2)
  have hclosed : IsClosed {x : Real | 0 ≤ H x} := isClosed_le continuous_const hH
  have hHz : 0 ≤ H z :=
    (closure_minimal (fun x (hx : x ∈ L) => hx.2.le) hclosed) (csSup_mem_closure hne hbd)
  have hzb' : z < b := by
    by_contra h
    have he : z = b := le_antisymm hzb (le_of_not_gt h)
    rw [he] at hHz
    linarith
  have hz : H z = 0 := by
    apply le_antisymm _ hHz
    by_contra h
    have hpos : 0 < H z := lt_of_not_ge h
    have hopen : IsOpen {x : Real | 0 < H x} := isOpen_lt continuous_const hH
    have hnhds : {x : Real | 0 < H x} ∩ Iio b ∈ 𝓝 z :=
      inter_mem (hopen.mem_nhds hpos) (Iio_mem_nhds hzb')
    obtain ⟨l, r, ⟨hlz, hzr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
    let t := (z + r) / 2
    have hzt : z < t := by dsimp [t]; linarith
    have ht : t ∈ Ioo l r := by dsimp [t]; constructor <;> linarith
    have hmem := hsub ht
    have htL : t ∈ L := ⟨⟨haz.trans hzt.le, hmem.2.le⟩, hmem.1⟩
    have htz : t ≤ z := le_csSup hbd htL
    exact (not_lt_of_ge htz) hzt
  have haz' : a < z := by
    by_contra h
    have he : z = a := le_antisymm (le_of_not_gt h) haz
    rw [he] at hz
    linarith
  refine ⟨z, haz', hzb', hz, ?_⟩
  intro x hx hnx
  have hpos (hp : 0 < H x) : x < z := by
    have hxz : x ≤ z := le_csSup hbd ⟨hx, hp⟩
    by_contra h
    have he : x = z := le_antisymm hxz (le_of_not_gt h)
    rw [he, hz] at hp
    exact (lt_irrefl 0) hp
  have hneg (hn : H x < 0) : z < x := by
    have hzx : z ≤ x := csSup_le hne (fun y hy => (horder y hy.1 x hx hy.2 hn).le)
    by_contra h
    have he : x = z := le_antisymm (le_of_not_gt h) hzx
    rw [he, hz] at hn
    exact (lt_irrefl 0) hn
  constructor
  · refine ⟨hpos, ?_⟩
    intro hxz
    by_contra hp
    have hn : H x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hnx
    have hzx := hneg hn
    linarith
  · refine ⟨hneg, ?_⟩
    intro hzx
    by_contra hn
    have hp : 0 < H x := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hnx)
    have hxz := hpos hp
    linarith

#print axioms sign_boundary

end KempSeparator
