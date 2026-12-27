-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Compare
public import HubbardRegion.Mixture.Result

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

variable {b m : ℕ} {w : Fin m → ℝ} {σ : Fin m → Operators d s} {Ω : Fin m → Finset (Sites d s)}
  {δ e : ℝ}

open Discrete

def vacancies (d : Dim) (s : Sample) (G : C(Points d l j,ℝ)) (ρ : Operators d s) :=
  ∑ X, testValue s G X * holeSetProb ρ X

def observe (s : Sample) (g : C(Torus d l,ℝ)) (Y : Finset (Sites d s)) :=
  exchangeDensity d.toNat * (∑ z, outside z Y (val s g z)) / (s.R d)^d.toNat

lemma weighted_out (G : C(Points d l j,ℝ)) (g : C(Torus d l,ℝ)) (w : Fin m → ℝ)
    (σ : Fin m → Operators d s) (Ω : Fin m → Finset (Sites d s)) :
    (∑ X, testValue s G X * ∑ z, val s g z * target d s w σ Ω X z) / (s.R d)^d.toNat =
      mean w (fun i => vacancies d s G (σ i) * observe s g (Ω i)) := by
  simp only [vacancies,mean,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  simp only [target,mean,observe,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun X _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
  unfold outside
  split <;> ring

lemma test_le (G : C(Points d l j,ℝ)) (X : Finset (Sites d s)) :
    |testValue s G X| ≤ ‖G‖ := by
  unfold testValue
  split
  · exact G.norm_coe_le_norm _
  simpa using norm_nonneg G

lemma compare_joint (h : Reading d j s ρ w σ Ω b e)
    (G : C(Points d l j,ℝ)) (g : C(Torus d l,ℝ)) (hd : 0 ≤ δ)
    (ho : ∀ x y, torCell b x = torCell b y → |val s g x - val s g y| ≤ δ) :
    |stateExpect (jointOp s G g) ρ - mean w (fun i => vacancies d s G (σ i) * observe s g (Ω i))| ≤
      ‖G‖ * (‖g‖ * (gap d s ρ w Ω b e / (s.R d)^d.toNat) + δ*(envelope d s / (s.R d)^d.toNat)) := by
  have hr := s.R_pos d
  rw [joint_exact h.state,← weighted_out,← sub_div,abs_div,abs_of_pos (pow_pos hr d.toNat),
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hu := h.compare g hd ho
  refine (div_le_div_of_nonneg_right (b := ‖G‖ * (‖g‖ * gap d s ρ w Ω b e + δ*envelope d s))
    ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    (pow_nonneg hr.le _)).trans (le_of_eq ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun X _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (test_le G X) (abs_nonneg _)
  ring

end Joint

end HubbardRegion
