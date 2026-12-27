-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Mean

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def convexSums (S : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
  (Set.Icc (0 : Fin n → ℝ) 1 ∩ {w | ∑ i, w i = 1}) ×ˢ (Set.univ.pi fun _ : Fin n => S)

omit [FiniteDimensional ℝ E] in
lemma compact_sums {S : Set E} (hs : IsCompact S) (n : ℕ) :
    IsCompact (convexSums S n) := by
  apply IsCompact.image _ (by fun_prop)
  exact (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)).prod
    (isCompact_univ_pi fun _ => hs)

lemma hull_union (S : Set E) :
    convexHull ℝ S = ⋃ i : Fin (Module.finrank ℝ E + 2), convexSums S i.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨ι,hi,z,w,hz,ha,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let n := Fintype.card ι
    have hn : n < Module.finrank ℝ E + 2 :=
      Nat.lt_succ_of_le (ha.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _)))
    let f : Fin n ≃ ι := (Fintype.equivFin ι).symm
    refine Set.mem_iUnion.mpr ⟨⟨n,hn⟩,(w ∘ f,z ∘ f),⟨⟨⟨fun i => (hw _).le,fun i => ?_⟩,?_⟩,
      fun i _ => hz ⟨f i,rfl⟩⟩,?_⟩
    · exact (Finset.single_le_sum (s := Finset.univ) (f := w)
        (fun y _ => (hw y).le) (Finset.mem_univ (f i))).trans_eq hs
    · exact (Equiv.sum_comp f w).trans hs
    · exact (Equiv.sum_comp f (fun i => w i • z i)).trans he
  intro hx
  obtain ⟨i,⟨w,z⟩,⟨⟨hw,hs⟩,hz⟩,rfl⟩ := Set.mem_iUnion.mp hx
  exact mem_convexHull_of_exists_fintype w z hw.1 hs (fun i => hz i (Set.mem_univ _)) rfl

lemma compact_hull {S : Set E} (hs : IsCompact S) : IsCompact (convexHull ℝ S) := by
  rw [hull_union]
  exact isCompact_iUnion fun i => compact_sums hs i.val

end Cubature
end HubbardRegion
