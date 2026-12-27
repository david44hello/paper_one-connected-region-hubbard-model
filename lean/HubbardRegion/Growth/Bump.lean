-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Growth

lemma ball_bump (d : Dim) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Space d) (r : ℝ), 0 < r →
      ∃ f : Space d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        tsupport f ⊆ Metric.ball p r ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧
        (∀ x ∈ Metric.ball p (r/2), f x = 1) ∧
        ∀ x k, ‖fderiv ℝ f x (axis (d := d) k)‖ ≤ K/r := by
  let b : ContDiffBump (0 : Space d) := ⟨1/2, 3/4, by norm_num, by norm_num⟩
  obtain ⟨C,hC⟩ := (show ContDiff ℝ ∞ b from b.contDiff).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport (by simp)
  refine ⟨(C:ℝ)+1,by positivity,fun p r hr => ?_⟩
  let q := fun x => r⁻¹ • (x-p)
  have hq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  have hn (x) : dist (q x) 0 = dist x p / r := by
    rw [dist_zero_right,dist_eq_norm,show q x = r⁻¹ • (x-p) from rfl,norm_smul,
      norm_inv, Real.norm_eq_abs,abs_of_pos hr,div_eq_inv_mul]
  have hsub : tsupport (b ∘ q) ⊆ Metric.closedBall p (3/4*r) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,← div_le_iff₀ hr,← hn]
    exact le_of_not_ge (fun h => hx (b.zero_of_le_dist h))
  have hc : HasCompactSupport (b ∘ q) :=
    (isCompact_closedBall p (3/4*r)).of_isClosed_subset (isClosed_tsupport _) hsub
  refine ⟨b ∘ q, b.contDiff.comp hq,hc,hsub.trans
    (Metric.closedBall_subset_ball (by linarith)),fun _ => ⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall,hn,div_le_iff₀ hr]
    change dist x p ≤ 1/2*r
    rw [Metric.mem_ball] at hx
    linarith
  intro x k
  have hL : LipschitzWith (Real.toNNReal (r⁻¹)) q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
    unfold q
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine ((fderiv ℝ (b ∘ q) x).le_opNorm _).trans ?_
  rw [show ‖axis (d := d) k‖ = 1 by simp [axis],mul_one]
  refine (norm_fderiv_le_of_lipschitz ℝ (hC.comp hL)).trans ?_
  rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity),div_eq_mul_inv]
  gcongr
  linarith

end Growth

end HubbardRegion
