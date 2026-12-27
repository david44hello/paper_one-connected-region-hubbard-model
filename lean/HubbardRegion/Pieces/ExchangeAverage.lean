-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardCoexistence.Phys.ExchangeDensity.Matrix
public import HubbardCoexistence.Phys.Tensor.JoinTJ
public import Mathlib

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

open HubbardCoexistence.Phys
variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

open ExDensity

def keepGraph (G : SimpleGraph V) (O : Finset V) (a : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x+a ∉ O ∧ y+a ∉ O
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (O : Finset V) (a : V) :
    DecidableRel (keepGraph G O a).Adj := fun _ _ => by unfold keepGraph; infer_instance

lemma keep_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : ∀ a x y, G.Adj (x+a) (y+a) ↔ G.Adj x y)
    (O : Finset V) (a : V) :
    exMax (keepGraph G O a) ≤ exMax (subGraph G (fun x => x ∉ O)) := by
  let H := keepGraph G O a
  let p := fun x => x+a ∉ O
  have hcut : cutSize H p = 0 := by
    rw [cutSize,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun _ _ h => h.2 (iff_of_true h.1.2.1 h.1.2.2)
  have hb : exMax (subGraph H fun x => ¬p x) = 0 := by
    obtain ⟨ψ,_,_,he⟩ := exists_exMax (subGraph H fun x => ¬p x)
    rw [← he,qf_exchangeMat]
    have hz (x y : {x // ¬p x}) : ¬ (subGraph H fun x => ¬p x).Adj x y :=
      fun ha => x.property ha.2.1
    simp [hz]
  have he : exMax (subGraph H p) = exMax (subGraph G (fun x => x ∉ O)) := by
    let e := (Equiv.addRight a).subtypeEquiv (p := p) (q := fun x => x ∉ O) (fun _ => Iff.rfl)
    apply exMax_congr e
    intro x y
    exact ⟨fun h => (ht _ _ _).mpr h.1,fun h => ⟨(ht a x.val y.val).mp h,x.property,y.property⟩⟩
  exact (exMax_le_sub_add H p).trans (by rw [he,hb,hcut]; simp)

theorem exchange_average (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : ∀ a x y, G.Adj (x+a) (y+a) ↔ G.Adj x y)
    (O B : Finset V) (h : O ⊆ B) (hb : ∀ x y, G.Adj x y → y ∈ O → x ∈ B) :
    (Fintype.card V:ℝ) * (exMax G - exMax (subGraph G (fun x => x ∉ O))) ≤
      B.card * exMax G := by
  obtain ⟨ψ,hψ,h1,he⟩ := exists_exMax G
  let W := fun x y => if G.Adj x y then qf (singletMat x y) ψ else 0
  have hw : (1/2:ℝ) * ∑ x, ∑ y, W x y = exMax G := (qf_exchangeMat G ψ).symm.trans he
  let P := fun x => ∑ y, W x y
  have hl (a : V) : exMax G - exMax (subGraph G (fun x => x ∉ O)) ≤
      1/2 * ∑ x, if x+a ∈ B then P x else 0 := by
    refine (sub_le_sub_left ((le_exMax (keepGraph G O a) hψ h1).trans (keep_bound G ht O a)) _).trans ?_
    rw [← hw,qf_exchangeMat,← mul_sub,← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
    by_cases hx : x+a ∈ B
    · rw [ite_eq_left hx]
      exact sub_le_self _ (Finset.sum_nonneg fun y _ => by
        split
        · exact Tensor.qf_singletMat_nonneg _ _ _
        exact le_rfl)
    rw [ite_eq_right hx,sub_nonpos]
    refine Finset.sum_le_sum fun y _ => ?_
    have hg : G.Adj x y ↔ (keepGraph G O a).Adj x y :=
      ⟨fun hxy => ⟨hxy,fun hz => hx (h hz),fun hz => hx (hb _ _ ((ht _ _ _).mpr hxy) hz)⟩,And.left⟩
    exact le_of_eq (if_congr hg rfl rfl)
  have hz (x : V) : (∑ a, if x+a ∈ B then P x else 0) = (B.card:ℝ) * P x := by
    rw [show (∑ a, if x+a ∈ B then P x else 0) =
        ∑ a, if a ∈ B then P x else 0 from
          Equiv.sum_comp (Equiv.addLeft x) (fun a => if a ∈ B then P x else 0),← Finset.sum_filter]
    simp
  have H := Finset.sum_le_sum (s := Finset.univ) fun a _ => hl a
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_comm] at H
  simp only [hz,← Finset.mul_sum] at H
  rw [← hw]
  rw [← hw] at H
  exact H.trans (by unfold P; exact le_of_eq (by ring))

end Pieces

end HubbardRegion
