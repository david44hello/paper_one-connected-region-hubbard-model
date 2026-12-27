-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Energy

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! The cost of a split into boxes. Only a binary gap is needed, even
when the number of boxes depends on the lattice scale. -/

theorem cost_zero {d : Dim} {X : Type} [MeasurableSpace X] (D : Geometry d X) :
    cost D 0 = 0 := by
  let F : Field d X 0 := ⟨0, 0⟩
  have hp : phase F = ∅ := by ext x; simp [phase, density]
  have he : energy D F = 0 := by simp [energy, kinetic, hp]
  have h : Competitor D F := by
    refine ⟨⟨fun i => Fin.elim0 i, ?_, ?_⟩, ?_, ?_⟩
    · ext i; exact Fin.elim0 i
    · exact Eventually.of_forall fun _ => ⟨0, fun i => Fin.elim0 i⟩
    · simp [hp]
    · simp [hp]
  have hm := (minimizes_iff.mpr ⟨h, fun G _ => he.trans_le (energy_nonneg D G)⟩).2
  exact hm.symm.trans he

variable {d : Dim}

theorem subadditive_of_strict (h : StrictBinding d) (j k : ℕ) :
    cost (whole d) (j+k) ≤ cost (whole d) j + cost (whole d) k := by
  by_cases hj : j = 0
  · simp [hj, cost_zero]
  by_cases hk : k = 0
  · simp [hk, cost_zero]
  exact (h j k (by omega) (by omega)).le

theorem cost_sum_le (h : StrictBinding d) {ι : Type} (s : Finset ι) (n : ι → ℕ) :
    cost (whole d) (∑ i ∈ s, n i) ≤ ∑ i ∈ s, cost (whole d) (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cost_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (subadditive_of_strict h _ _).trans (by gcongr)

theorem cost_le_singletons (h : StrictBinding d) (j : ℕ) :
    cost (whole d) j ≤ (j : ℝ) * cost (whole d) 1 := by
  simpa using cost_sum_le h (Finset.range j) (fun _ => 1)

/-- A common positive gap exists without enumerating integer partitions. -/
theorem binary_gap (h : StrictBinding d) (j : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ n : ℕ, 0 < n → n < j →
      cost (whole d) j + g ≤ cost (whole d) n + cost (whole d) (j-n) := by
  let S := Finset.Ioo 0 j
  let delta (n : ℕ) := cost (whole d) n + cost (whole d) (j-n) - cost (whole d) j
  by_cases hs : S.Nonempty
  · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S delta hs
    obtain ⟨hk₀, hkj⟩ := Finset.mem_Ioo.mp hk
    have hlt := h k (j-k) hk₀ (by omega)
    rw [Nat.add_sub_of_le hkj.le] at hlt
    refine ⟨delta k, sub_pos.mpr hlt, fun n hn hnj => ?_⟩
    have := hmin n (Finset.mem_Ioo.mpr ⟨hn, hnj⟩)
    unfold delta at *
    linarith
  · exact ⟨1, one_pos, fun n hn hnj => False.elim (hs ⟨n, Finset.mem_Ioo.mpr ⟨hn, hnj⟩⟩)⟩

/-- The pointwise loss term for incomplete retention. -/
theorem box_defect (h : StrictBinding d) {ι : Type} [Fintype ι] (n : ι → ℕ)
    (j : ℕ) (hn : ∑ i, n i ≤ j) :
    cost (whole d) j ≤ ∑ i, cost (whole d) (n i) +
      ((j : ℝ) - ∑ i, (n i : ℝ)) * cost (whole d) 1 := by
  have h₁ := subadditive_of_strict h (∑ i, n i) (j - ∑ i, n i)
  rw [Nat.add_sub_of_le hn] at h₁
  have h₂ := cost_le_singletons h (j - ∑ i, n i)
  rw [Nat.cast_sub hn, Nat.cast_sum] at h₂
  exact h₁.trans (add_le_add (cost_sum_le h _ n) h₂)

theorem split_penalty (h : StrictBinding d) (j : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ (r : ℕ) (n : Fin r → ℕ), ∑ i, n i = j →
      (∃ i, 0 < n i ∧ n i < j) → cost (whole d) j + g ≤ ∑ i, cost (whole d) (n i) := by
  obtain ⟨g, hg, hgap⟩ := binary_gap h j
  refine ⟨g, hg, ?_⟩
  rintro r n hsum ⟨i, hpos, hlt⟩
  have hrem : ∑ b ∈ Finset.univ.erase i, n b = j - n i := by
    have h₀ := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
    omega
  rw [← Finset.add_sum_erase Finset.univ (fun b => cost (whole d) (n b)) (Finset.mem_univ i)]
  apply le_trans (hgap _ hpos hlt)
  rw [← hrem]
  exact add_le_add le_rfl (cost_sum_le h _ n)

end HubbardRegion
