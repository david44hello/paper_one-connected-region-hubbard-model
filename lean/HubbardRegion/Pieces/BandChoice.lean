-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

lemma repeated_scale (d : Dim) (K : ℕ) (hK : 1 ≤ K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (a : ℝ), 0 < a → ∀ u : Fin N → ℝ,
      (∀ i, a ≤ u i ∧ u i ≤ (8*(N:ℝ))^d.toNat * a) →
      ∃ (f : Fin K ↪ Fin N) (W : ℝ), a ≤ W ∧ ∀ i, W ≤ u (f i) ∧ u (f i) ≤ 2*W := by
  have grow (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ (2:ℕ) n]
      nlinarith [Nat.mul_le_mul_left n hn]
  let m := 16*K
  let N := 2^m
  let J := 3*(m+3)
  have hmk : 4 ≤ m := by unfold m; omega
  have hh : (J+1)*K ≤ N := by
    apply le_trans _ (grow _ hmk)
    unfold J m
    nlinarith
  have ht : (8*(N:ℝ))^d.toNat ≤ (2:ℝ)^J := by
    have he : 8*(N:ℝ) = (2:ℝ)^(m+3) := by
      unfold N
      rw [Nat.cast_pow,pow_add]
      norm_num
      ring
    rw [he,← pow_mul]
    have hd : d.toNat ≤ 3 := by cases d <;> decide
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _))
  refine ⟨N,by unfold N; exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro a ha u hu
  let S := Finset.range (J+1)
  have chooseBand (i : Fin N) : ∃ b ∈ S, 2^b*a ≤ u i ∧ u i ≤ 2*(2^b*a) := by
    let T := S.filter fun b => 2^b*a ≤ u i
    have hne : T.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp [S],by simpa using (hu i).1⟩⟩
    let b := T.max' hne
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp (show b ∈ T from T.max'_mem hne)
    refine ⟨b,hb,hb',?_⟩
    by_cases h : b < J
    · by_contra! hl
      have hmem : b+1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by
        rw [pow_succ]; linarith⟩
      exact (Nat.lt_succ_self b).not_ge (Finset.le_max' _ _ hmem)
    have hj : b = J := by have := Finset.mem_range.mp hb; omega
    rw [hj]
    exact ((hu i).2.trans (mul_le_mul_of_nonneg_right ht ha.le)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  choose f hf hu' using chooseBand
  have hs : S.Nonempty := ⟨0,by simp [S]⟩
  obtain ⟨b,_,hb⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Finset.univ) (f := f) (fun i _ => hf i) hs (n := K)
    (by simpa [S] using hh)
  obtain ⟨T,ht',hT⟩ := Finset.exists_subset_card_eq hb
  let e := (T.equivFinOfCardEq hT).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),2^b*a,
    le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num)),fun i => ?_⟩
  have he := (Finset.mem_filter.mp (ht' (e i).property)).2
  rw [← he]
  exact hu' (e i).val

end Pieces

end HubbardRegion
