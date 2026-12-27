-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

/-- Every finite set with at least `j` elements contains `j` elements of lowest value. -/
private theorem exists_lowest {ι : Type} (E : ι → ℝ) (s : Finset ι) (j : ℕ)
    (hj : j ≤ s.card) :
    ∃ T : Finset ι, T ⊆ s ∧ T.card = j ∧ ∀ a ∈ T, ∀ b ∈ s, b ∉ T → E a ≤ E b := by
  classical
  induction j with
  | zero =>
    exact ⟨∅, Finset.empty_subset s, Finset.card_empty,
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | succ n ih =>
    obtain ⟨T, hTs, hTc, hT⟩ := ih (by omega)
    have hne : (s \ T).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro h
      have := Finset.card_le_card h
      omega
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (s \ T) E hne
    have hm' := Finset.mem_sdiff.1 hm
    refine ⟨insert m T, Finset.insert_subset hm'.1 hTs, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hm'.2, hTc]
    · intro a ha b hb hbT
      have hbT' : b ∉ T := fun h => hbT (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.1 ha with h | h
      · rw [h]
        exact hmin b (Finset.mem_sdiff.2 ⟨hb, hbT'⟩)
      · exact hT a h b hb hbT'

/-- Select j distinct orthogonal slots before taking an infinite-dimensional limit. -/
theorem select_slots {ι : Type} [Fintype ι] {j : ℕ} (p E : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hE : ∀ i, 0 ≤ E i)
    (δ : ℝ) (hδ : δ ∈ Set.Ico (0:ℝ) 1) (hj : (j:ℝ) - δ ≤ ∑ i, p i) :
    ∃ k : Fin j ↪ ι, (∀ a, 0 < p (k a)) ∧
      (1-δ) * (∑ a, E (k a)) ≤ ∑ i, p i * E i := by
  classical
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).1
  have hp1 : ∀ i, p i ≤ 1 := fun i => (hp i).2
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ i, i ∈ S ↔ 0 < p i :=
    ⟨Finset.univ.filter fun i => 0 < p i, fun i => by simp⟩
  have hSp : ∑ i ∈ S, p i = ∑ i, p i := by
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    exact le_antisymm (not_lt.1 fun h => hi ((hS i).2 h)) (hp0 i)
  have hcard : j ≤ S.card := by
    have h1 : ∑ i ∈ S, p i ≤ (S.card : ℝ) := by
      calc ∑ i ∈ S, p i ≤ ∑ _i ∈ S, (1:ℝ) := Finset.sum_le_sum fun i _ => hp1 i
        _ = (S.card : ℝ) := by simp
    have h2 : (j:ℝ) < (S.card : ℝ) + 1 := by linarith
    have h3 : j < S.card + 1 := by exact_mod_cast h2
    omega
  obtain ⟨T, hTS, hTc, hlow⟩ := exists_lowest E S j hcard
  let e : Fin j ≃ T := (T.equivFinOfCardEq hTc).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),
    fun a => (hS _).1 (hTS (e a).2), ?_⟩
  have hsum : ∑ a, E ((e.toEmbedding.trans (Function.Embedding.subtype _)) a)
      = ∑ i ∈ T, E i :=
    (Equiv.sum_comp e (fun x : T => E x)).trans (Finset.sum_coe_sort T E)
  rw [hsum]
  have hpE : ∀ i, 0 ≤ p i * E i := fun i => mul_nonneg (hp0 i) (hE i)
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · rw [hT0, Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg fun i _ => hpE i
  obtain ⟨m, hmT, hmax⟩ := Finset.exists_max_image T E hTne
  have hsplit : ∑ i ∈ S \ T, p i + ∑ i ∈ T, p i = ∑ i, p i :=
    (Finset.sum_sdiff hTS).trans hSp
  have hsplitE : ∑ i ∈ S \ T, p i * E i + ∑ i ∈ T, p i * E i ≤ ∑ i, p i * E i := by
    rw [Finset.sum_sdiff hTS]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hpE i
  have hin : ∑ i ∈ T, E i - ∑ i ∈ T, p i * E i ≤ ((j:ℝ) - ∑ i ∈ T, p i) * E m := by
    have h1 : ∑ i ∈ T, (1 - p i) * E i ≤ ∑ i ∈ T, (1 - p i) * E m :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hmax i hi) (sub_nonneg.2 (hp1 i))
    have h2 : ∑ i ∈ T, (1 - p i) * E i = ∑ i ∈ T, E i - ∑ i ∈ T, p i * E i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i ∈ T, (1 - p i) * E m = ((j:ℝ) - ∑ i ∈ T, p i) * E m := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, hTc, nsmul_eq_mul,
        mul_one]
    rw [← h2, ← h3]
    exact h1
  have hout : (∑ i ∈ S \ T, p i) * E m ≤ ∑ i ∈ S \ T, p i * E i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_sdiff.1 hi
    exact mul_le_mul_of_nonneg_left (hlow m hmT i hi'.1 hi'.2) (hp0 i)
  have hmA : E m ≤ ∑ i ∈ T, E i :=
    Finset.single_le_sum (f := E) (fun i _ => hE i) hmT
  have hδA : δ * E m ≤ δ * ∑ i ∈ T, E i := mul_le_mul_of_nonneg_left hmA hδ0
  have hmiss : ((j:ℝ) - ∑ i ∈ T, p i) * E m ≤ (δ + ∑ i ∈ S \ T, p i) * E m :=
    mul_le_mul_of_nonneg_right (by linarith) (hE m)
  rw [add_mul] at hmiss
  rw [sub_mul, one_mul]
  linarith

end Pieces
end HubbardRegion
