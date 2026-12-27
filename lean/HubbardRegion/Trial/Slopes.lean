-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Tail

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V]

namespace Profile
variable (p : Profile d) (e : Lattice d →+ V) (u : Directions d V) {M δ : ℝ}

def scaled (φ : V → ℂ) (x : V) := φ x • u.base x
def normal (φ : V → ℂ) (a : Fin d.toNat) (x : V) := φ x • u.slope a x

lemma gradient_bound (hu : ∀ a z, ‖u.slope a z‖ ≤ M) (c : Fin d.toNat)
    (w : Lattice d) (z : V) : ‖p.grad u c w z‖ ≤ 2*p.costBound M := by
  have hp (a) (w : Lattice d) : |p.q a w| ≤ p.strength a := by
    by_cases hw : w ∈ p.core
    · exact Finset.single_le_sum (f := fun z => |p.q a z|) (fun _ _ => abs_nonneg _) hw
    have he : p.q a w = 0 := Classical.byContradiction fun h => hw (p.inside h)
    rw [he,abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht (a) : |turnDiff p.q w c a| ≤ 2*p.strength a := by
    unfold turnDiff
    split
    · rw [abs_zero]
      linarith only [hp a w,abs_nonneg (p.q a w)]
    exact (abs_sub _ _).trans (by linarith only [hp a (w - Pi.single c 1),hp a w])
  rw [grad,costBound,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul (ht a) (hu _ _) (norm_nonneg _) ((abs_nonneg _).trans (ht a))

def liftedSlope (φ : V → ℂ) (c : Fin d.toNat) (w : Lattice d) (z : V) :=
  ∑ a, turnDiff p.q w c a • normal u φ a z

lemma lifted_estimate (φ : V → ℂ) (hd : 0 < δ) (hu : ∀ a z, ‖u.slope a z‖ ≤ M)
    (c : Fin d.toNat) (w : Lattice d) (x z : V) :
    ‖φ x‖^2 * ‖p.grad u c w z‖^2 ≤
    (1+δ)*‖p.liftedSlope u φ c w z‖^2 +
      ((1+δ⁻¹)*(2*p.costBound M)^2) * ‖scaled u φ z - scaled u φ x‖^2 := by
  have h1 : ‖φ x‖ ≤ ‖φ z‖ + ‖scaled u φ z - scaled u φ x‖ := by
    have h := norm_le_norm_add_norm_sub (scaled u φ z) (scaled u φ x)
    simpa only [scaled,norm_smul,u.unit,mul_one] using h
  have he : p.liftedSlope u φ c w z = φ z • p.grad u c w z := by
    unfold liftedSlope normal grad
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [he,norm_smul,mul_pow]
  let X := ‖φ x‖
  let Z := ‖φ z‖
  let Y := ‖scaled u φ z - scaled u φ x‖
  have h2 : X^2 ≤ (1+δ)*Z^2 + (1+δ⁻¹)*Y^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add δ ((1+δ)*_),← mul_assoc δ (1+δ⁻¹),mul_add δ 1,mul_inv_cancel₀ hd.ne']
    linarith only [sq_nonneg (δ*Z - Y)]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖p.grad u c w z‖)
  have h4 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (p.gradient_bound u hu c w z) 2)
    (by positivity : 0 ≤ (1+δ⁻¹)*Y^2)
  linarith only [h3,h4]

variable [Fintype V]

def oscillation (f : V → Spinor) :=
  ∑ w ∈ p.frame, ∑ x, ‖f (x+e w) - f x‖^2

lemma shift_sums (g : Fin d.toNat → Lattice d → V → ℝ) :
    (∑ c, ∑ x, ∑ w ∈ p.frame, g c w (x+e w)) =
    ∑ x, ∑ c, ∑ w ∈ p.frame, g c w x := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Equiv.sum_comp (Equiv.addRight (e w)) (g c w)

lemma profile_sum (φ : V → ℂ) :
    (∑ c, ∑ x, ∑ w ∈ p.frame, ‖p.liftedSlope u φ c w (x+e w)‖^2) =
    p.S * ∑ x, ∑ a, ‖normal u φ a x‖^2 := by
  rw [p.shift_sums e (fun c w z => ‖p.liftedSlope u φ c w z‖^2),Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => p.projection_rule (fun a => normal u φ a x)
end Profile
end Trial

end HubbardRegion
