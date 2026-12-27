-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.TransferSize

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! Both scaling regimes have explicit nonempty families of even lattices. -/

def latticeAt (d : Dim) (n : ℕ) (R : ℝ) (hr : 0 < R) : Sample where
  L := 2 * n + 4
  U := 4 * R ^ (d.toNat+2)
  valid := ⟨by omega, ⟨n+2, by omega⟩⟩
  positive := by positivity

lemma scale_latticeAt (d : Dim) (n : ℕ) (R : ℝ) (hr : 0 < R) :
    (latticeAt d n R hr).R d = R := by
  have h := sample_U_eq d (latticeAt d n R hr)
  change 4 * R ^ (d.toNat + 2) = _ at h
  apply (pow_left_inj₀ ((latticeAt d n R hr).R_pos d).le hr.le (by omega : d.toNat+2 ≠ 0)).mp
  linarith

lemma fixed_family (d : Dim) (l : Period) :
    ∃ t : ℕ → Sample, Scaling d t (𝓝 l.val) ∧ ∀ n, (t n).ratio d = l.val := by
  have hl := l.property
  let r := fun n : ℕ => ((2:ℝ) * n + 4) / l.val
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let t := fun n => latticeAt d n (r n) (hr n)
  have hR (n : ℕ) : (t n).R d = r n := scale_latticeAt d n _ _
  have he (n : ℕ) : (t n).ratio d = l.val := by
    rw [Sample.ratio, hR]
    change ((2 * n + 4 : ℕ) : ℝ) / r n = _
    unfold r
    push_cast
    field_simp
  refine ⟨t, ⟨?_, tendsto_const_nhds.congr (fun n => (he n).symm)⟩, he⟩
  simp_rw [hR]
  apply Tendsto.atTop_div_const hl
  exact tendsto_atTop_mono (fun n : ℕ => by linarith [Nat.cast_nonneg (α := ℝ) n])
    tendsto_natCast_atTop_atTop

lemma expanding_family (d : Dim) : ∃ t : ℕ → Sample, Scaling d t atTop := by
  let t := fun n : ℕ => latticeAt d (n ^ 2) (n+1) (by positivity)
  have hR (n : ℕ) : (t n).R d = (n:ℝ) + 1 := scale_latticeAt d _ _ _
  refine ⟨t, ?_, ?_⟩
  · simp_rw [hR]
    exact tendsto_atTop_mono (fun n : ℕ => by simp) tendsto_natCast_atTop_atTop
  · have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    apply tendsto_atTop_mono _ hn
    intro n
    rw [Sample.ratio, hR]
    change _ ≤ ((2 * n ^ 2 + 4 : ℕ) : ℝ) / _
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [sq_nonneg ((n : ℝ)-1)]

end HubbardRegion
