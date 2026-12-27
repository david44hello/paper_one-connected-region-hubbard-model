-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Pointwise
public import HubbardRegion.Pieces.Occupation

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

namespace Rotation
open Pieces.Occupation

variable (U : Rotation V) {sg : V → V → ℝ} {F : Finset V → ℂ} {φ : Fin j → V → ℂ}
  {r δ : ℝ} {m : ℕ}

def singleLeak (j : ℕ) (r : ℝ) (φ : V → ℂ) (x : V) :=
  ‖φ x‖^2 * r^4 +
    j * ∑ z, ‖φ z • U.base z - φ x • U.base x‖^2 * ‖U.turn z x‖^2

lemma leak (h : Slater sg F φ) (x : V) (r : ℝ) :
    (∑ Y, U.leakage j r Y x (amp sg F Y x)) ≤ ∑ i, U.singleLeak j r (φ i) x := by
  simp only [leakage,singleLeak,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,slater_diag h]
  refine add_le_add le_rfl ?_
  simp_rw [mul_left_comm (‖amp sg F _ x‖^2) (j:ℝ), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [crowd, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [← mul_assoc,mul_ite,mul_zero,mul_one,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (slater_near h x z _ (U.base z) (U.unit x)) (sq_nonneg _)

def singleCost (j m : ℕ) (δ r : ℝ) (φ : V → ℂ) (x y : V) :=
  (1+δ)^2 * U.moving x y (φ x) (φ y) +
    4*(1+δ)*(1+δ⁻¹)*(U.singleLeak j r φ x + U.singleLeak j r φ y) +
    ‖φ x‖^2 * (U.tail x y + remainder m δ r)

lemma slater_sum (h : Slater sg F φ) (hf : ∀ X, X.card ≠ j → F X = 0)
    (hs : U.small j m r) {x y : V} (hxy : x ≠ y) (hd : 0 < δ) :
    (∑ Y, hop sg F U.spin Y x y) ≤ ∑ i, U.singleCost j m δ r (φ i) x y := by
  refine (Finset.sum_le_sum fun Y _ => U.pointwise sg F hf hs Y hxy hd).trans ?_
  simp only [ampCost,singleCost,moving,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    slater_shift h,slater_diag h]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (U.leak h x r) (U.leak h y r)) (by positivity))) le_rfl

end Rotation
end Trial

end HubbardRegion
