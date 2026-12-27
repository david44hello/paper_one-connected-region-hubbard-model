-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Activity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

variable {S : ℕ → Field d X j} {b : X → ℝ} {x : X}

def slope (F : Field d X j) (i : Fin j) (a : Fin d.toNat) (x : X) :=
  fderiv ℝ retract (0,values F x) (0,direction F a x) i

omit [MeasurableSpace X] in
lemma projected_zero {t : ℝ} (ht : 0 < t) (hx : x ∉ patch F t) (i : Fin j) :
    (projected F t).value i x = 0 ∧ ∀ a, (projected F t).grad i a x = 0 := by
  have hl : score (t,values F x) ≤ 1/4 := le_of_not_gt hx
  have hs := score_smooth (not_origin (values F x) ht)
  have he : retract =ᶠ[𝓝 (t,values F x)] fun _ => 0 := by
    filter_upwards [hs.continuousAt.eventually
      (gt_mem_nhds (show score (t,values F x) < 1/2 by linarith))] with p hp
    exact retract_off (le_of_lt hp)
  refine ⟨congrFun he.eq_of_nhds i, fun a => ?_⟩
  simp [projected, he.fderiv_eq]

omit [MeasurableSpace X] in
lemma Fast.limits (h : Fast S F b x) (hr : ∃ w, LineAt F x w)
    (hz : x ∉ phase F → ∀ i a, F.grad i a x = 0) (i : Fin j) :
    Tendsto (fun n => (aligned S n).value i x) atTop (𝓝 (F.value i x)) ∧
      ∀ a, Tendsto (fun n => (aligned S n).grad i a x) atTop (𝓝 (slope F i a x)) := by
  by_cases hx : x ∈ phase F
  · have hs := retract_smooth (not_zero_of_phase hx)
    have hv := hs.continuousAt.tendsto.comp h.cone_limit
    rw [show retract (0,values F x) = values F x from (retract_line hx hr).2.1] at hv
    refine ⟨tendsto_pi_nhds.mp hv i, fun a => ?_⟩
    have hg := (hs.continuousAt_fderiv (by simp)).tendsto.comp h.cone_limit
    have hcont : Continuous (fun q : (Cone j →L[ℝ] Fibre j) × Cone j => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    exact tendsto_pi_nhds.mp (hcont.continuousAt.tendsto.comp
      (hg.prodMk_nhds (h.dir_limit a))) i
  · have hv := h.outside hx
    have h₁ := zero_off_phase F hx i
    have h₂ (a) : slope F i a x = 0 := by
      have he : direction F a x = 0 := funext fun k => hz hx k a
      unfold slope
      rw [he,show ((0:ℝ),(0 : Fibre j)) = 0 from rfl,map_zero,Pi.zero_apply]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hv] with n hn
      exact h₁.trans (projected_zero (step_pos n) hn i).1.symm
    · intro a
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hv] with n hn
      exact (h₂ a).trans ((projected_zero (step_pos n) hn i).2 a).symm

omit [MeasurableSpace X] in
lemma aligned_norm {n : ℕ} (h : Fast S F b x) (i : Fin j) :
    ‖(aligned S n).value i x‖ ≤ b x := by
  by_cases hx : x ∈ active S n
  · have hc := pauli_contract _ (patch_unit hx) ((S n).value i x)
    have hle : ‖pauliProject (texture (S n) x) ((S n).value i x)‖ ≤ ‖(S n).value i x‖ :=
      le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hc) (norm_nonneg _)
    change ‖weight (step n, values (S n) x) • pauliProject (texture (S n) x)
      ((S n).value i x)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ weight _ from
      Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      (hle.trans (h.bound n (i,none)))
  · change ‖(projected (S n) (step n)).value i x‖ ≤ _
    rw [(projected_zero (step_pos n) hx i).1,norm_zero]
    exact h.nonneg

omit [MeasurableSpace X] in
lemma aligned_grad_norm {M : ℝ} (hM : 0 < M)
    (hm : ∀ p : Cone j, p ≠ 0 → ‖fderiv ℝ retract p‖ ≤ M)
    (h : Fast S F b x) (n : ℕ) (i : Fin j) (a : Fin d.toNat) :
    ‖(aligned S n).grad i a x‖ ≤ M*b x := by
  let z : Cone j := (0,direction (S n) a x)
  let A := fderiv ℝ retract (step n,values (S n) x)
  have hz : ‖z‖ ≤ b x := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by simpa [z] using h.nonneg,(pi_norm_le_iff_of_nonneg h.nonneg).mpr
      (fun k => h.bound n (k,some a))⟩
  exact (norm_le_pi_norm (A z) i).trans ((A.le_opNorm z).trans
    (mul_le_mul (hm _ (not_origin _ (step_pos n))) hz (norm_nonneg _) hM.le))

end Smooth

end HubbardRegion
