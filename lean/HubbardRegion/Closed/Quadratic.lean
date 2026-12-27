-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Integral

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Closure
open Ortho

variable {d : Dim} {j : ℕ} {X : Type}

/-! Comparison of the varying kinetic forms by completing two squares.
The test vector is fixed at the limit. No convergence of derivatives is
used in the error, only convergence of projectors on the positive set. -/

lemma inner_re (u v : Spinor) : ⟪u, v⟫_ℝ = RCLike.re ⟪u, v⟫_ℂ := by
  linarith only [norm_sub_sq_real u v, norm_sub_sq (𝕜 := ℂ) u v]

lemma adjoint (F : Field d X j) (x : X) (u v : Spinor) :
    ⟪project F x u, v⟫_ℝ = ⟪u, project F x v⟫_ℝ := by
  have h : ⟪project F x u, v⟫_ℂ = ⟪u, project F x v⟫_ℂ := by
    simp [project, mul_comm]
  rw [inner_re, inner_re, h]

def Q (F : Field d X j) (x : X) (v : Spinor) : ℝ :=
  ‖project F x v‖ ^ 2 + alpha d * ‖v - project F x v‖ ^ 2

def Z (G : Field d X j) (x : X) (u : Spinor) : Spinor :=
  project G x u - alpha d • (u - project G x u)

def testVec (G : Field d X j) (x : X) (u : Spinor) : Spinor :=
  project G x (Z G x u) + alpha d • (u - project G x u)

def shift (F G : Field d X j) (x : X) (u : Spinor) : Spinor :=
  project G x (Z G x u) - project F x (Z G x u)

def penalty (F G : Field d X j) (x : X) (u : Spinor) : ℝ :=
  ‖shift F G x u‖ ^ 2 / (alpha d / 4) + 2 * ‖shift F G x u‖ * ‖u‖

lemma test_eq (G : Field d X j) (x : X) (u : Spinor) :
    ⟪testVec G x u, u⟫_ℝ = Q G x u := by
  rw [testVec, inner_add_left, adjoint G x (Z G x u)]
  simp only [Q, Z, inner_sub_left, real_inner_smul_left,
    ← real_inner_self_eq_norm_sq (project G x u),
    ← real_inner_self_eq_norm_sq (u - project G x u), inner_sub_right]
  ring

lemma two_squares (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (u v p q : Spinor) :
    a / 2 * ‖v - u‖ ^ 2 ≤ ‖p - q‖ ^ 2 + a * ‖(v - p) - (u - q)‖ ^ 2 := by
  have h : ‖v - u‖ ≤ ‖p - q‖ + ‖(v - p) - (u - q)‖ := by
    simpa only [show p - q + ((v - p) - (u - q)) = v - u by abel] using
      norm_add_le (p - q) ((v - p) - (u - q))
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h'' : ‖v - u‖ ^ 2 ≤ 2 * (‖p - q‖ ^ 2 + ‖(v - p) - (u - q)‖ ^ 2) := by
    nlinarith only [h', sq_nonneg (‖p - q‖ - ‖(v - p) - (u - q)‖)]
  linarith only [mul_le_mul_of_nonneg_left h'' ha.le,
    mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖p - q‖)]

lemma absorb (c : ℝ) (hc : 0 < c) (u v w : Spinor) :
    2 * ⟪w, v⟫_ℝ ≤ c * ‖v - u‖ ^ 2 + (‖w‖ ^ 2 / c + 2 * ‖w‖ * ‖u‖) := by
  have hy : 2 * ‖w‖ * ‖v - u‖ - c * ‖v - u‖ ^ 2 ≤ ‖w‖ ^ 2 / c := by
    rw [le_div_iff₀ hc]
    nlinarith only [sq_nonneg (c * ‖v - u‖ - ‖w‖)]
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm w v)
  linarith only [hy, hh, mul_le_mul_of_nonneg_left (norm_le_norm_sub_add v u) (norm_nonneg w)]

lemma quadratic_estimate (F G : Field d X j) (x : X) (u v : Spinor) :
    alpha d / 4 * ‖v - u‖ ^ 2 +
      (2 * ⟪testVec G x u, v⟫_ℝ - Q G x u - penalty F G x u) ≤ Q F x v := by
  have hs := two_squares _ (alpha_pos d) (alpha_le_one d) u v (project F x v) (project G x u)
  have ht := absorb (alpha d / 4) (by have := alpha_pos d; positivity) u v (shift F G x u)
  have he : ⟪testVec G x u, v⟫_ℝ - ⟪shift F G x u, v⟫_ℝ =
      ⟪project F x v, project G x u⟫_ℝ +
      alpha d * ⟪v - project F x v, u - project G x u⟫_ℝ := by
    unfold testVec shift
    rw [inner_add_left, inner_sub_left, adjoint F, real_inner_comm (project G x u),
      real_inner_comm (u - project G x u)]
    simp only [Z, inner_sub_left, inner_sub_right, real_inner_smul_left]
    ring
  rw [norm_sub_sq_real (project F x v), norm_sub_sq_real (v - project F x v)] at hs
  unfold Q penalty
  linarith only [hs, ht, he]

end Closure

end HubbardRegion
