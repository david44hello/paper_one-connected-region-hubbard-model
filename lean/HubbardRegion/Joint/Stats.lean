-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Mixed
public import HubbardRegion.Joint.BondTest

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

variable {b : ℕ}

lemma prob_total (h : Projected d j s ρ) : (∑ X, holeSetProb ρ X) = 1 := by
  simpa only [one_mul,sum_basisProb_eq_one h.2.2.1] using hole_sum (d := d) (s := s) ρ (fun _ => 1)

lemma prob_pos (h : Projected d j s ρ) (X) : 0 ≤ holeSetProb ρ X :=
  Finset.sum_nonneg fun _ _ => by
    split
    · exact basisProb_nonneg h.2.1 _
    exact le_rfl

lemma stats (h : Projected d j s ρ) (hb : 1 ≤ b) (hL : b ≤ s.L) (X : Finset (Sites d s)) :
    (∀ x y, 0 ≤ bond ρ X x y) ∧
    subtotal (d := d) (s := s) ρ X ≤ ∑ i, block b ρ X i +
      2 * d.toNat * (s.L:ℝ)^d.toNat / b * holeSetProb ρ X := by
  obtain ⟨m,p,ψ,hp,_,hψ,he⟩ := density_spectral_decomp h.2.1 h.2.2.1 h.2.2.2
  have hm (a) := pure_cross (d := d) hb hL (hψ a).2.1 X
  rw [he]
  constructor
  · intro x y
    rw [bond_sum]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a) ((hm a).1 x y)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (hm a).2 (hp a)
  simp only [subtotal,bond_sum,block_sum,holeSetProb_sum_real_smul,Finset.mul_sum,←
    Finset.sum_add_distrib]
  simp only [subtotal,mul_add,Finset.mul_sum,Finset.sum_add_distrib] at ht
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i a => p a * block b (pureOp (ψ a)) X i)]
  refine ht.trans_eq (congrArg (_ + ·) ?_)
  exact Finset.sum_congr rfl fun a _ => by ring

end Joint

end HubbardRegion
