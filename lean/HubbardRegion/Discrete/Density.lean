-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Bond

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

def root (K : Kernel V) (x : V) := Real.sqrt (K.Γ x x).trace.re

def stack (p : Fin m → ℝ) (u : Fin m → V → Spinor) (x : V) :
    PiLp 2 (fun _ : Fin m => Spinor) := WithLp.toLp 2 (fun i => Real.sqrt (p i) • u i x)

lemma Resolution.nn (h : Resolution K p u) (x : V) : 0 ≤ (K.Γ x x).trace.re := by
  rw [h.diagonal]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.weights i).1.le (sq_nonneg _)

lemma Resolution.root_sq (h : Resolution K p u) (x : V) :
    root K x ^ 2 = (K.Γ x x).trace.re := Real.sq_sqrt (h.nn x)

lemma Resolution.stack_norm (h : Resolution K p u) (x : V) :
    ‖stack p u x‖ = root K x := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ root K x from Real.sqrt_nonneg _),h.root_sq,h.diagonal,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by
    simp [stack,norm_smul,mul_pow,Real.sq_sqrt (h.weights i).1.le]

lemma Resolution.stack_diff (h : Resolution K p u) (x y : V) :
    ‖stack p u y - stack p u x‖^2 = ∑ i, p i * ‖u i y - u i x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by
    simp [stack,← smul_sub,norm_smul,mul_pow,Real.sq_sqrt (h.weights i).1.le]

lemma endpoint_lb (P : SpinMatrix) (v : Spinor) (ha : a ≤ 1) :
    a * ‖v‖^2 ≤ endpoint P a v :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _))

lemma edge_lb (P Q : SpinMatrix) (v : Spinor) (ha : a ≤ 1) :
    a * ‖v‖^2 ≤ edge P Q a v := by
  unfold edge
  linarith only [endpoint_lb P v ha,endpoint_lb Q v ha]

lemma Resolution.density_cost (h : Resolution K p u) (hk : AdmissibleKernel K)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (x y : V) :
    a * (root K y - root K x)^2 ≤ bondContribution K a x y := by
  have hh := abs_norm_sub_norm_le (stack p u y) (stack p u x)
  rw [h.stack_norm,h.stack_norm] at hh
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,h.stack_diff] at hs
  refine (mul_le_mul_of_nonneg_left hs ha.1).trans ?_
  rw [Finset.mul_sum,h.bond hk]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (edge_lb _ _ _ ha.2) (h.weights i).1.le

end Discrete

end HubbardRegion
