-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Pieces

lemma shell_bump (d : Dim) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Space d, ∀ t : ℝ, 0 ≤ t →
      ∃ f : Space d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        tsupport f ⊆ Metric.ball p (t+1) ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧
        (∀ x ∈ Metric.ball p t, f x = 1) ∧
        ∀ x k, ‖fderiv ℝ f x (axis (d := d) k)‖ ≤ K := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/4,3/4,by norm_num,by norm_num⟩
  obtain ⟨C,hC⟩ := (show ContDiff ℝ ∞ b from b.contDiff).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport (by simp)
  refine ⟨(C:ℝ)+1,by positivity,?_⟩
  intro p t ht
  let u := fun x => dist x p - t
  let q := fun x => max (u x) 0
  have hu : LipschitzWith 1 u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [u,Real.dist_eq] using abs_dist_sub_le x y p
  have hq : LipschitzWith 1 q := hu.max_const 0
  have hone (x : Space d) (hx : u x < 1/4) : b (q x) = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le hx.le (by change (0:ℝ) ≤ 1/4; norm_num)
  have hs : ContDiff ℝ ∞ (b ∘ q) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : u x < 1/4
    · have he : (b ∘ q) =ᶠ[𝓝 x] fun _ => 1 :=
        (hu.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy => hone y hy
      exact contDiffAt_const.congr_of_eventuallyEq he
    have hpos : 0 < u x := by linarith
    have hne : x ≠ p := by intro he; subst x; simp [u] at hpos; linarith
    have hd : ContDiffAt ℝ ∞ u x := by
      simp only [u,dist_eq_norm]
      exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hne)).sub contDiffAt_const
    have he : q =ᶠ[𝓝 x] u :=
      (hu.continuous.continuousAt.eventually (lt_mem_nhds hpos)).mono fun _ hy =>
        max_eq_left (le_of_lt hy)
    exact b.contDiff.contDiffAt.comp x (hd.congr_of_eventuallyEq he)
  have hb : tsupport (b ∘ q) ⊆ Metric.closedBall p (t+3/4) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall]
    by_contra! h
    apply hx
    apply b.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact le_trans (by change (3:ℝ)/4 ≤ dist x p - t; linarith) (le_max_left _ _)
  refine ⟨b ∘ q,hs,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hb,
    hb.trans (Metric.closedBall_subset_ball (by linarith)),fun x => ⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · intro x hx
    rw [Metric.mem_ball] at hx
    exact hone x (by unfold u; linarith)
  intro x k
  refine ((fderiv ℝ (b ∘ q) x).le_opNorm _).trans ?_
  rw [show ‖axis (d := d) k‖ = 1 by simp [axis],mul_one]
  refine (norm_fderiv_le_of_lipschitz ℝ (hC.comp hq)).trans ?_
  simp

end Pieces

end HubbardRegion
