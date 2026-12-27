-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cutoff
open scoped Matrix.Norms.L2Operator
variable {d : Dim} {j : ℕ} {F : Field d (Space d) j}

def cutoff (d : Dim) (n : ℕ) (x : Space d) : ℝ :=
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, by norm_num⟩
  b (((n : ℝ)+1)⁻¹ • x)

lemma cutoff_smooth (d : Dim) (n : ℕ) : ContDiff ℝ ∞ (cutoff d n) := by
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, by norm_num⟩
  have h : ContDiff ℝ ∞ (fun x : Space d => ((n:ℝ)+1)⁻¹ • x) := by fun_prop
  exact b.contDiff.comp h

lemma cutoff_small (n : ℕ) (x : Space d) : ‖cutoff d n x‖ ≤ 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, by norm_num⟩
  change ‖b _‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]
  exact b.le_one

lemma cutoff_compact (d : Dim) (n : ℕ) : HasCompactSupport (cutoff d n) := by
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, by norm_num⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) (2*(n+1:ℝ))) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  apply b.zero_of_le_dist
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
    le_inv_mul_iff₀ (by positivity)]
  change ((n:ℝ)+1)*2 ≤ _
  linarith

lemma cutoff_derivative (d : Dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Space d) (a : Fin d.toNat),
      ‖fderiv ℝ (cutoff d n) x (axis (d := d) a)‖ ≤ C := by
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, by norm_num⟩
  obtain ⟨C,hC⟩ := (show ContDiff ℝ ∞ b from b.contDiff).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport (by simp)
  refine ⟨C,C.coe_nonneg,fun n x a => ?_⟩
  have hs : LipschitzWith 1 (fun y : Space d => ((n:ℝ)+1)⁻¹ • y) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
      dist_eq_norm, NNReal.coe_one, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))
  have ht : LipschitzWith C (cutoff d n) := by simpa only [mul_one] using! hC.comp hs
  refine ((fderiv ℝ (cutoff d n) x).le_opNorm _).trans ?_
  rw [show ‖axis (d := d) a‖ = 1 by simp [axis], mul_one]
  exact norm_fderiv_le_of_lipschitz ℝ ht

lemma cutoff_eventually (x : Space d) :
    ∀ᶠ n in atTop, cutoff d n =ᶠ[𝓝 x] fun _ => 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, by norm_num⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖x‖ < (n:ℝ)+1 by linarith))] with y hy
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  change ‖y‖ ≤ ((n:ℝ)+1)*1
  rw [mul_one]
  exact le_of_lt hy

end Cutoff

end HubbardRegion
