-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Lemma

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Radial

section Helpers

def prof1 (t : ℝ) : ℝ :=
  (Polynomial.X ^ 2 : Polynomial ℝ).eval t⁻¹ * expNegInvGlue t

def prof2 (t : ℝ) : ℝ :=
  (Polynomial.X ^ 2 * ((Polynomial.X ^ 2 : Polynomial ℝ) -
    Polynomial.derivative (Polynomial.X ^ 2 : Polynomial ℝ))).eval t⁻¹ * expNegInvGlue t

lemma prof0_deriv (t : ℝ) : HasDerivAt expNegInvGlue (prof1 t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  simpa [prof1] using h

lemma prof1_deriv (t : ℝ) : HasDerivAt prof1 (prof2 t) t :=
  expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) t

lemma prof1_smooth : ContDiff ℝ ∞ prof1 :=
  expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (Polynomial.X ^ 2)

lemma prof0_smooth : ContDiff ℝ ∞ expNegInvGlue :=
  expNegInvGlue.contDiff (n := ⊤)

lemma prof2_cont : Continuous prof2 :=
  expNegInvGlue.continuous_polynomial_eval_inv_mul _

lemma prof1_zero {t : ℝ} (ht : t ≤ 0) : prof1 t = 0 := by
  rw [prof1, expNegInvGlue.zero_of_nonpos ht, mul_zero]

lemma prof2_zero {t : ℝ} (ht : t ≤ 0) : prof2 t = 0 := by
  rw [prof2, expNegInvGlue.zero_of_nonpos ht, mul_zero]

lemma prof1_eq (t : ℝ) : prof1 t = t⁻¹ ^ 2 * expNegInvGlue t := by
  simp [prof1]

lemma prof1_nonneg (t : ℝ) : 0 ≤ prof1 t := by
  rw [prof1_eq]
  exact mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg t)

lemma prof1_le (t : ℝ) : prof1 t ≤ 2 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [prof1_zero ht]; norm_num
  · have hi : 0 < t⁻¹ := inv_pos.mpr ht
    have he := Real.quadratic_le_exp_of_nonneg hi.le
    have hp := Real.exp_pos (-t⁻¹)
    have hm : Real.exp t⁻¹ * Real.exp (-t⁻¹) = 1 := by
      rw [← Real.exp_add]; simp
    have hv : expNegInvGlue t = Real.exp (-t⁻¹) := by
      simp [expNegInvGlue, not_le.mpr ht]
    rw [prof1_eq, hv]
    have h2 : t⁻¹ ^ 2 ≤ 2 * Real.exp t⁻¹ := by nlinarith
    calc t⁻¹ ^ 2 * Real.exp (-t⁻¹) ≤ (2 * Real.exp t⁻¹) * Real.exp (-t⁻¹) :=
          mul_le_mul_of_nonneg_right h2 hp.le
      _ = 2 := by rw [mul_assoc, hm, mul_one]

lemma prof0_le {t : ℝ} (ht : t ≤ 1) : expNegInvGlue t ≤ prof1 t := by
  rcases le_or_gt t 0 with h | h
  · rw [prof1_zero h, expNegInvGlue.zero_of_nonpos h]
  · rw [prof1_eq]
    have hi : 1 ≤ t⁻¹ := (one_le_inv₀ h).mpr ht
    have : 1 ≤ t⁻¹ ^ 2 := one_le_pow₀ hi
    exact le_mul_of_one_le_left (expNegInvGlue.nonneg t) this

lemma prof1_lower {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) :
    Real.exp (-2) ≤ prof1 t := by
  refine le_trans ?_ (prof0_le h1)
  have hv : expNegInvGlue (1 / 2) = Real.exp (-2) := by
    have : ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num
    rw [expNegInvGlue, ite_eq_right this]
    norm_num
  rw [← hv]
  exact expNegInvGlue.monotone h0

variable {d : Dim}

/-- The argument of the radial profile. -/
def arg (y : Space d) (s : ℝ) (x : Space d) : ℝ := 1 - ‖x - y‖ ^ 2 / s ^ 2

lemma arg_le (y : Space d) (s : ℝ) (x : Space d) : arg y s x ≤ 1 := by
  have : 0 ≤ ‖x - y‖ ^ 2 / s ^ 2 := by positivity
  rw [arg]; linarith

lemma arg_nonpos {y x : Space d} {s : ℝ} (hs : 0 < s) (h : s ≤ ‖x - y‖) :
    arg y s x ≤ 0 := by
  have : 1 ≤ ‖x - y‖ ^ 2 / s ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hs.le h 2
  rw [arg]; linarith

lemma arg_half {y x : Space d} {s : ℝ} (hs : 0 < s) (h : ‖x - y‖ ≤ s / 2) :
    1 / 2 ≤ arg y s x := by
  have : ‖x - y‖ ^ 2 / s ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (norm_nonneg (x - y)) h 2
    nlinarith [sq_nonneg s]
  rw [arg]; linarith

lemma arg_smooth (y : Space d) (s : ℝ) : ContDiff ℝ ∞ (arg y s) := by
  have h : ContDiff ℝ ∞ (fun x : Space d => ‖x - y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact contDiff_const.sub (h.div_const _)

lemma arg_deriv (y : Space d) (s : ℝ) (x : Space d) :
    ∃ L : Space d →L[ℝ] ℝ, HasFDerivAt (arg y s) L x ∧
      ∀ a, L (axis (d := d) a) = -2 * (x a - y a) / s ^ 2 := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq
  have h2 := (h.mul_const ((s ^ 2)⁻¹)).const_sub 1
  have he : arg y s = fun z => 1 - ‖id z - y‖ ^ 2 * (s ^ 2)⁻¹ := by
    funext z
    simp only [arg, id, div_eq_mul_inv]
  refine ⟨_, h2.congr_of_eventuallyEq (Eventually.of_forall fun z => congrFun he z), fun a => ?_⟩
  have hi : ⟪x - y, axis (d := d) a⟫_ℝ = x a - y a := by
    simp [axis, EuclideanSpace.inner_single_right]
  refine Eq.trans (b := -((s ^ 2)⁻¹ * (2 * ⟪x - y, axis (d := d) a⟫_ℝ))) ?_ ?_
  · simp [inner_sub_left]
  · rw [hi]
    ring

lemma comp_deriv {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (y : Space d) (s : ℝ) (x : Space d) :
    ∃ L : Space d →L[ℝ] ℝ, HasFDerivAt (fun z => g (arg y s z)) L x ∧
      ∀ a, L (axis (d := d) a) = g' (arg y s x) * (-2 * (x a - y a) / s ^ 2) := by
  obtain ⟨L, hL, ha⟩ := arg_deriv y s x
  refine ⟨g' (arg y s x) • L, (hg _).comp_hasFDerivAt x hL, fun a => ?_⟩
  simp only [_root_.smul_apply, smul_eq_mul, ha]

lemma compact_of_zero {f : Space d → ℝ} (y : Space d) (s : ℝ)
    (h : ∀ x, s ≤ ‖x - y‖ → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall y s) fun x hx => h x ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  exact hx.le

def tst (y : Space d) (s : ℝ) (x : Space d) : ℝ := expNegInvGlue (arg y s x)

def dtst (y : Space d) (s : ℝ) (a : Fin d.toNat) (x : Space d) : ℝ :=
  prof1 (arg y s x) * (-2 * (x a - y a) / s ^ 2)

def ddtst (y : Space d) (s : ℝ) (a : Fin d.toNat) (x : Space d) : ℝ :=
  prof2 (arg y s x) * (-2 * (x a - y a) / s ^ 2) ^ 2 + prof1 (arg y s x) * (-2 / s ^ 2)

def lap (y : Space d) (s : ℝ) (x : Space d) : ℝ :=
  4 * prof2 (arg y s x) * ‖x - y‖ ^ 2 / s ^ 4 - 2 * d.toNat * prof1 (arg y s x) / s ^ 2

def crd (a : Fin d.toNat) : Space d →L[ℝ] ℝ := EuclideanSpace.proj a

lemma crd_apply (a : Fin d.toNat) (x : Space d) : crd a x = x a := rfl

lemma coord_smooth (y : Space d) (s : ℝ) (a : Fin d.toNat) :
    ContDiff ℝ ∞ (fun x : Space d => -2 * (x a - y a) / s ^ 2) := by
  have h : ContDiff ℝ ∞ (fun x : Space d => x a) :=
    (crd a).contDiff
  exact (contDiff_const.mul (h.sub contDiff_const)).div_const _

lemma tst_smooth (y : Space d) (s : ℝ) : ContDiff ℝ ∞ (tst y s) :=
  prof0_smooth.comp (arg_smooth y s)

lemma dtst_smooth (y : Space d) (s : ℝ) (a : Fin d.toNat) :
    ContDiff ℝ ∞ (dtst y s a) :=
  (prof1_smooth.comp (arg_smooth y s)).mul (coord_smooth y s a)

lemma tst_compact (y : Space d) {s : ℝ} (hs : 0 < s) : HasCompactSupport (tst y s) :=
  compact_of_zero y s fun _ hx => expNegInvGlue.zero_of_nonpos (arg_nonpos hs hx)

lemma dtst_compact (y : Space d) {s : ℝ} (hs : 0 < s) (a : Fin d.toNat) :
    HasCompactSupport (dtst y s a) :=
  compact_of_zero y s fun x hx => by
    rw [dtst, prof1_zero (arg_nonpos hs hx), zero_mul]

lemma ddtst_compact (y : Space d) {s : ℝ} (hs : 0 < s) (a : Fin d.toNat) :
    HasCompactSupport (ddtst y s a) :=
  compact_of_zero y s fun x hx => by
    rw [ddtst, prof1_zero (arg_nonpos hs hx), prof2_zero (arg_nonpos hs hx),
      zero_mul, zero_mul, add_zero]

lemma ddtst_cont (y : Space d) (s : ℝ) (a : Fin d.toNat) :
    Continuous (ddtst y s a) :=
  ((prof2_cont.comp (arg_smooth y s).continuous).mul ((coord_smooth y s a).continuous.pow 2)).add
    ((prof1_smooth.continuous.comp (arg_smooth y s).continuous).mul continuous_const)

lemma fderiv_tst (y : Space d) (s : ℝ) (a : Fin d.toNat) (x : Space d) :
    fderiv ℝ (tst y s) x (axis (d := d) a) = dtst y s a x := by
  obtain ⟨L, hL, ha⟩ := comp_deriv prof0_deriv y s x
  have h : HasFDerivAt (tst y s) L x := hL
  rw [h.fderiv]
  exact ha a

lemma fderiv_dtst (y : Space d) (s : ℝ) (a : Fin d.toNat) (x : Space d) :
    fderiv ℝ (dtst y s a) x (axis (d := d) a) = ddtst y s a x := by
  obtain ⟨L, hL, ha⟩ := comp_deriv prof1_deriv y s x
  have hc := (((crd a).hasFDerivAt (x := x)).sub_const (y a)).const_mul (-2 / s ^ 2)
  have h := hL.mul hc
  have he : ∀ z, dtst y s a z = prof1 (arg y s z) * (-2 / s ^ 2 * (crd a z - y a)) := by
    intro z
    rw [dtst, crd_apply]
    ring
  have hf := (h.congr_of_eventuallyEq (f₁ := dtst y s a) (Eventually.of_forall he)).fderiv
  have ht : (axis (d := d) a) a = 1 := by simp [axis]
  rw [hf]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, crd_apply, ha, ht, ddtst]
  ring

lemma sum_ddtst (y : Space d) (s : ℝ) (x : Space d) :
    ∑ a, ddtst y s a x = lap y s x := by
  have hn : ‖x - y‖ ^ 2 = ∑ a, (x a - y a) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∀ a, ddtst y s a x = 4 * prof2 (arg y s x) / s ^ 4 * (x a - y a) ^ 2 +
      prof1 (arg y s x) * (-2 / s ^ 2) := by
    intro a
    rw [ddtst]
    ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hn, lap,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Smooth compactly supported functions belong to the scalar Sobolev class. -/
lemma smooth_sobolev {φ : Space d → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {dφ : Fin d.toNat → Space d → ℝ}
    (hd : ∀ a x, fderiv ℝ φ x (axis (d := d) a) = dφ a x)
    (hdc : ∀ a, Continuous (dφ a)) (hds : ∀ a, HasCompactSupport (dφ a)) :
    RealSobolev (whole d) φ dφ := by
  let : IsLocallyFiniteMeasure (whole d).vol := by unfold whole; dsimp; infer_instance
  refine ⟨hs.continuous.memLp_of_hasCompactSupport hc, fun a =>
    ⟨(hdc a).memLp_of_hasCompactSupport (hds a), fun ψ hψ hψc => ?_⟩⟩
  change (∫ x, ψ x * dφ a x) = -(∫ x, fderiv ℝ ψ x (axis (d := d) a) * φ x)
  simp_rw [← hd a]
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have c1 : Continuous (fun x => fderiv ℝ ψ x (axis (d := d) a)) :=
    (hψ.continuous_fderiv hne).clm_apply continuous_const
  have c2 : Continuous (fun x => fderiv ℝ φ x (axis (d := d) a)) :=
    (hs.continuous_fderiv hne).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hψ.differentiable hne x) (fun x _ => hs.differentiable hne x)
  · exact (c1.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hψ.continuous.mul c2).integrable_of_hasCompactSupport hψc.mul_right
  · exact (hψ.continuous.mul hs.continuous).integrable_of_hasCompactSupport hψc.mul_right

lemma prod_integrable {f u : Space d → ℝ} (hu : LocallyIntegrable u volume)
    (hf : Continuous f) (hc : HasCompactSupport f) : Integrable (fun x => f x * u x) volume := by
  simpa only [smul_eq_mul] using hu.integrable_smul_left_of_hasCompactSupport hf hc

/-- The weak inequality after a second integration by parts. -/
lemma lap_test {u : Space d → ℝ} {du : Fin d.toNat → Space d → ℝ} {Λ : ℝ}
    (hu : RealSobolev (whole d) u du) (hul : LocallyIntegrable u volume)
    (hw : ∀ φ dφ, RealSobolev (whole d) φ dφ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      (∃ K, LipschitzWith K (φ ∘ (whole d).cover)) →
      (∫ x, Variation.gradPair d dφ du x ∂(whole d).vol) ≤
        Λ * ∫ x, φ x * u x ∂(whole d).vol)
    (y : Space d) {s : ℝ} (hs : 0 < s) :
    -(∫ x, lap y s x * u x) ≤ Λ * ∫ x, tst y s x * u x := by
  have hS : RealSobolev (whole d) (tst y s) (dtst y s) :=
    smooth_sobolev (tst_smooth y s) (tst_compact y hs) (fderiv_tst y s)
      (fun a => (dtst_smooth y s a).continuous) (dtst_compact y hs)
  have h := hw _ _ hS (tst_compact y hs) (fun x => expNegInvGlue.nonneg _)
    (ContDiff.lipschitzWith_of_hasCompactSupport (tst_compact y hs) (tst_smooth y s) (by simp))
  refine le_trans (le_of_eq ?_) h
  change _ = ∫ x, ∑ a, dtst y s a x * du a x
  rw [integral_finsetSum]
  · have hp : ∀ a, (∫ x, dtst y s a x * du a x) = -(∫ x, ddtst y s a x * u x) := by
      intro a
      have := (hu.2 a).2 _ (dtst_smooth y s a) (dtst_compact y hs a)
      simp_rw [fderiv_dtst] at this
      exact this
    simp_rw [hp]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum]
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change lap y s x * u x = ∑ a, ddtst y s a x * u x
      rw [← Finset.sum_mul, sum_ddtst]
    · intro a _
      exact prod_integrable hul (ddtst_cont y s a) (ddtst_compact y hs a)
  · intro a _
    exact MemLp.integrable_mul (hS.2 a).1 (hu.2 a).1
/-- The scaled kernel. -/
def ker (y : Space d) (s : ℝ) (x : Space d) : ℝ :=
  (s ^ d.toNat)⁻¹ * prof1 (arg y s x)

lemma ker_cont (y : Space d) (s : ℝ) : Continuous (ker y s) :=
  continuous_const.mul (prof1_smooth.continuous.comp (arg_smooth y s).continuous)

lemma ker_compact (y : Space d) {s : ℝ} (hs : 0 < s) : HasCompactSupport (ker y s) :=
  compact_of_zero y s fun x hx => by rw [ker, prof1_zero (arg_nonpos hs hx), mul_zero]

lemma ker_nonneg (y : Space d) {s : ℝ} (hs : 0 < s) (x : Space d) : 0 ≤ ker y s x := by
  rw [ker]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)) (prof1_nonneg _)

def dker (y : Space d) (s : ℝ) (x : Space d) : ℝ :=
  s * (s ^ d.toNat)⁻¹ / 2 * lap y s x

lemma dker_zero {y x : Space d} {s : ℝ} (hs : 0 < s) (hx : s ≤ ‖x - y‖) :
    dker y s x = 0 := by
  rw [dker, lap, prof1_zero (arg_nonpos hs hx), prof2_zero (arg_nonpos hs hx)]
  simp

lemma ker_deriv (y x : Space d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => ker y t x) (dker y s x) s := by
  have hne : s ≠ 0 := hs.ne'
  have ha : HasDerivAt (fun t => arg y t x) (2 * ‖x - y‖ ^ 2 / s ^ 3) s := by
    have h := (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hne)).const_mul (‖x - y‖ ^ 2)).const_sub 1
    have h' := h.congr_of_eventuallyEq (f₁ := fun t => arg y t x)
      (Eventually.of_forall fun t => by simp [arg, div_eq_mul_inv])
    refine h'.congr_deriv ?_
    change -(‖x - y‖ ^ 2 * (-(((2 : ℕ) : ℝ) * s ^ (2 - 1)) / (s ^ 2) ^ 2)) = _
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
    field_simp
  have hp := ((hasDerivAt_pow d.toNat s).inv (pow_ne_zero _ hne)).mul
    ((prof1_deriv _).comp s ha)
  have h1 : 1 ≤ d.toNat := by cases d <;> simp [Dim.toNat]
  have hn : (d.toNat : ℝ) * s ^ (d.toNat - 1) = d.toNat * s ^ d.toNat / s := by
    rw [eq_div_iff hne, mul_assoc, ← pow_succ, Nat.sub_add_cancel h1]
  refine hp.congr_deriv ?_
  change -((d.toNat : ℝ) * s ^ (d.toNat - 1)) / (s ^ d.toNat) ^ 2 * prof1 (arg y s x) +
    (s ^ d.toNat)⁻¹ * (prof2 (arg y s x) * (2 * ‖x - y‖ ^ 2 / s ^ 3)) = _
  rw [hn, dker, lap]
  have hq : s ^ d.toNat ≠ 0 := pow_ne_zero _ hne
  generalize s ^ d.toNat = q at hq ⊢
  field_simp
  ring

lemma dker_bound (y : Space d) {s : ℝ} (hs : 0 < s) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Set.Icc (s / 2) (2 * s), ∀ x, ‖dker y t x‖ ≤
      (Metric.closedBall y (2 * s)).indicator (fun _ => M) x := by
  have hK : IsCompact (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hpos : ∀ p ∈ Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s), p.1 ≠ 0 := by
    intro p hp
    have := hp.1.1
    exact (by linarith : 0 < p.1).ne'
  have hc : ContinuousOn (fun p : ℝ × Space d => dker y p.1 p.2)
      (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) := by
    have c1 : ContinuousOn (fun p : ℝ × Space d => p.1)
        (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) := continuous_fst.continuousOn
    have c2 : ContinuousOn (fun p : ℝ × Space d => ‖p.2 - y‖ ^ 2)
        (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) :=
      ((continuous_snd.sub continuous_const).norm.pow 2).continuousOn
    have ca : ContinuousOn (fun p : ℝ × Space d => arg y p.1 p.2)
        (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) :=
      continuousOn_const.sub (c2.div (c1.pow 2) fun p hp => pow_ne_zero _ (hpos p hp))
    have g1 := prof1_smooth.continuous.comp_continuousOn ca
    have g2 := prof2_cont.comp_continuousOn ca
    exact ((c1.mul ((c1.pow d.toNat).inv₀ fun p hp => pow_ne_zero _ (hpos p hp))).div_const 2).mul
      ((((continuousOn_const.mul g2).mul c2).div (c1.pow 4)
          fun p hp => pow_ne_zero _ (hpos p hp)).sub
        ((continuousOn_const.mul g1).div (c1.pow 2) fun p hp => pow_ne_zero _ (hpos p hp)))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall y (2 * s)
  · rw [Set.indicator_of_mem hx]
    exact (hM (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, dker_zero (by linarith [ht.1])]
    · exact norm_zero.le
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      exact ht.2.trans hx.le

def weighted_mean (u : Space d → ℝ) (y : Space d) (s : ℝ) : ℝ := ∫ x, ker y s x * u x

lemma mean_deriv {u : Space d → ℝ} (hul : LocallyIntegrable u volume)
    (y : Space d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (weighted_mean u y) (∫ x, dker y s x * u x) s := by
  obtain ⟨M, hM0, hM⟩ := dker_bound y hs
  have hnear : Set.Icc (s / 2) (2 * s) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hum := hul.aestronglyMeasurable
  have hdc : Continuous (dker y s) := by
    have : dker y s = fun x => s * (s ^ d.toNat)⁻¹ / 2 * ∑ a, ddtst y s a x := by
      funext x
      simp only [dker, sum_ddtst]
    rw [this]
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => ddtst_cont y s a)
  have hb : Integrable (fun x => (Metric.closedBall y (2 * s)).indicator
      (fun x => M * ‖u x‖) x) volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact Integrable.const_mul (Integrable.norm
      (hul.integrableOn_isCompact (isCompact_closedBall y (2 * s)))) M
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => ker y t x * u x) (F' := fun t x => dker y t x * u x)
    hnear (Eventually.of_forall fun t => (ker_cont y t).aestronglyMeasurable.mul hum)
    (prod_integrable hul (ker_cont y s) (ker_compact y hs))
    (hdc.aestronglyMeasurable.mul hum)
    (Eventually.of_forall fun x t ht => ?_) hb
    (Eventually.of_forall fun x t ht => ?_)).2
  · have h := hM t ht x
    change ‖dker y t x * u x‖ ≤
      (Metric.closedBall y (2 * s)).indicator (fun x => M * ‖u x‖) x
    rw [norm_mul]
    by_cases hx : x ∈ Metric.closedBall y (2 * s)
    · rw [Set.indicator_of_mem hx] at h ⊢
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    · rw [Set.indicator_of_notMem hx] at h ⊢
      exact le_of_eq (by rw [le_antisymm h (norm_nonneg _), zero_mul])
  · exact (ker_deriv y x (by linarith [ht.1])).mul_const (u x)

lemma mean_nonneg {u : Space d → ℝ} (h0 : ∀ x, 0 ≤ u x) (y : Space d)
    {s : ℝ} (hs : 0 < s) : 0 ≤ weighted_mean u y s :=
  integral_nonneg fun x => mul_nonneg (ker_nonneg y hs x) (h0 x)

/-- Differential inequality for the weighted means. -/
lemma mean_deriv_ge {u : Space d → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hul : LocallyIntegrable u volume) (h0 : ∀ x, 0 ≤ u x) (y : Space d)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hl : -(∫ x, lap y s x * u x) ≤ Λ * ∫ x, tst y s x * u x) :
    -Λ * weighted_mean u y s ≤ ∫ x, dker y s x * u x := by
  have e1 : (∫ x, dker y s x * u x) = s * (s ^ d.toNat)⁻¹ / 2 * ∫ x, lap y s x * u x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change dker y s x * u x = s * (s ^ d.toNat)⁻¹ / 2 * (lap y s x * u x)
    rw [dker]
    ring
  have e2 : (s ^ d.toNat)⁻¹ * (∫ x, tst y s x * u x) ≤ weighted_mean u y s := by
    rw [← integral_const_mul]
    change _ ≤ ∫ x, ker y s x * u x
    refine integral_mono
      ((prod_integrable hul (tst_smooth y s).continuous (tst_compact y hs)).const_mul _)
      (prod_integrable hul (ker_cont y s) (ker_compact y hs)) fun x => ?_
    change (s ^ d.toNat)⁻¹ * (tst y s x * u x) ≤
      (s ^ d.toNat)⁻¹ * prof1 (arg y s x) * u x
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (prof0_le (arg_le y s x)) (h0 x)) (by positivity)
  have hA := mean_nonneg h0 y hs
  have hq : 0 < (s ^ d.toNat)⁻¹ := by positivity
  have hc : 0 ≤ s * (s ^ d.toNat)⁻¹ / 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hl hc
  have h2 : s * (s ^ d.toNat)⁻¹ / 2 * (Λ * ∫ x, tst y s x * u x) ≤
      s / 2 * Λ * weighted_mean u y s := by
    have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ s / 2 * Λ)
    calc _ = s / 2 * Λ * ((s ^ d.toNat)⁻¹ * ∫ x, tst y s x * u x) := by ring
      _ ≤ _ := this
  have h3 : s / 2 * Λ * weighted_mean u y s ≤ Λ * weighted_mean u y s := by
    have hp : 0 ≤ Λ * weighted_mean u y s := mul_nonneg hΛ hA
    nlinarith
  rw [e1]
  linarith

/-- Almost monotonicity of the weighted means. -/
lemma mean_mono {u : Space d → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hul : LocallyIntegrable u volume) (h0 : ∀ x, 0 ≤ u x) (y : Space d)
    {r : ℝ} (hl : ∀ s, 0 < s → s < r → -(∫ x, lap y s x * u x) ≤ Λ * ∫ x, tst y s x * u x)
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1) :
    weighted_mean u y s ≤ Real.exp Λ * weighted_mean u y r := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => Real.exp (Λ * t) * weighted_mean u y t)
      (Real.exp (Λ * t) * Λ * weighted_mean u y t +
        Real.exp (Λ * t) * ∫ x, dker y t x * u x) t := by
    intro t ht
    have he : HasDerivAt (fun t => Real.exp (Λ * t)) (Real.exp (Λ * t) * Λ) t := by
      simpa using ((hasDerivAt_id t).const_mul Λ).exp
    exact he.mul (mean_deriv hul y ht)
  have hm : MonotoneOn (fun t => Real.exp (Λ * t) * weighted_mean u y t) (Set.Icc s r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s r)
      (fun t ht => (hd t (hs.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hd t (hs.trans ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht0 : 0 < t := hs.trans ht.1
      rw [(hd t ht0).deriv]
      have := mean_deriv_ge hΛ hul h0 y ht0 (ht.2.le.trans hr) (hl t ht0 ht.2)
      have hE := Real.exp_pos (Λ * t)
      have h4 := mul_le_mul_of_nonneg_left this hE.le
      linarith
  have h : Real.exp (Λ * s) * weighted_mean u y s ≤ Real.exp (Λ * r) * weighted_mean u y r :=
    hm (Set.left_mem_Icc.mpr hsr) (Set.right_mem_Icc.mpr hsr) hsr
  have hAs := mean_nonneg h0 y hs
  have hAr := mean_nonneg h0 y (hs.trans_le hsr)
  have h1 : 1 ≤ Real.exp (Λ * s) := Real.one_le_exp (mul_nonneg hΛ hs.le)
  have h2 : Real.exp (Λ * r) ≤ Real.exp Λ := Real.exp_le_exp.mpr (mul_le_of_le_one_right hΛ hr)
  calc weighted_mean u y s ≤ Real.exp (Λ * s) * weighted_mean u y s :=
        le_mul_of_one_le_left hAs h1
    _ ≤ Real.exp (Λ * r) * weighted_mean u y r := h
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hAr

lemma mean_upper {u : Space d → ℝ} (hul : LocallyIntegrable u volume)
    (h0 : ∀ x, 0 ≤ u x) (y : Space d) {r : ℝ} (hr : 0 < r) :
    weighted_mean u y r ≤ 2 / r ^ d.toNat * ∫ x in Metric.ball y r, u x := by
  have hi : IntegrableOn u (Metric.ball y r) volume :=
    (hul.integrableOn_isCompact (isCompact_closedBall y r)).mono_set Metric.ball_subset_closedBall
  rw [← integral_const_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
  change (∫ x, ker y r x * u x) ≤ _
  refine integral_mono (prod_integrable hul (ker_cont y r) (ker_compact y hr))
    ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (Integrable.const_mul hi _)) fun x => ?_
  change ker y r x * u x ≤
    (Metric.ball y r).indicator (fun x => 2 / r ^ d.toNat * u x) x
  by_cases hx : x ∈ Metric.ball y r
  · rw [Set.indicator_of_mem hx]
    refine mul_le_mul_of_nonneg_right ?_ (h0 x)
    have hq : 0 ≤ (r ^ d.toNat)⁻¹ := by positivity
    calc ker y r x ≤ (r ^ d.toNat)⁻¹ * 2 := mul_le_mul_of_nonneg_left (prof1_le _) hq
      _ = 2 / r ^ d.toNat := by ring
  · rw [Set.indicator_of_notMem hx]
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact le_of_eq (by rw [ker, prof1_zero (arg_nonpos hr hx), mul_zero, zero_mul])

def unitVol (d : Dim) : ℝ := volume.real (Metric.ball (0 : Space d) 1)

lemma unitVol_pos (d : Dim) : 0 < unitVol d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma mean_lower {u : Space d → ℝ} (hul : LocallyIntegrable u volume)
    (h0 : ∀ x, 0 ≤ u x) (y : Space d) {s : ℝ} (hs : 0 < s) :
    Real.exp (-2) * unitVol d / 2 ^ d.toNat * (⨍ x in Metric.closedBall y (s / 2), u x) ≤
      weighted_mean u y s := by
  have hi : IntegrableOn u (Metric.closedBall y (s / 2)) volume :=
    hul.integrableOn_isCompact (isCompact_closedBall y _)
  have hv : volume.real (Metric.closedBall y (s / 2)) = (s / 2) ^ d.toNat * unitVol d := by
    have h := Measure.addHaar_real_closedBall (volume : Measure (Space d)) y
      (by positivity : 0 ≤ s / 2)
    rw [finrank_euclideanSpace_fin] at h
    exact h
  have hw := unitVol_pos d
  have hw' : unitVol d ≠ 0 := hw.ne'
  have e : Real.exp (-2) * unitVol d / 2 ^ d.toNat * (⨍ x in Metric.closedBall y (s / 2), u x) =
      ∫ x in Metric.closedBall y (s / 2), (s ^ d.toNat)⁻¹ * Real.exp (-2) * u x := by
    rw [integral_const_mul, setAverage_eq, hv, smul_eq_mul, div_pow]
    have hq : s ^ d.toNat ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ d.toNat ≠ 0 := by positivity
    field_simp
  rw [e, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  change _ ≤ ∫ x, ker y s x * u x
  refine integral_mono ((integrable_indicator_iff
      Metric.isClosed_closedBall.measurableSet).mpr (Integrable.const_mul hi _))
    (prod_integrable hul (ker_cont y s) (ker_compact y hs)) fun x => ?_
  change (Metric.closedBall y (s / 2)).indicator
    (fun x => (s ^ d.toNat)⁻¹ * Real.exp (-2) * u x) x ≤ ker y s x * u x
  by_cases hx : x ∈ Metric.closedBall y (s / 2)
  · rw [Set.indicator_of_mem hx]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    refine mul_le_mul_of_nonneg_right ?_ (h0 x)
    have hq : 0 ≤ (s ^ d.toNat)⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_left (prof1_lower (arg_half hs hx) (arg_le y s x)) hq
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (ker_nonneg y hs x) (h0 x)

def meanConst (d : Dim) (Λ : ℝ) : ℝ :=
  2 * Real.exp Λ / (Real.exp (-2) * unitVol d / 2 ^ d.toNat)

lemma meanConst_pos (d : Dim) (Λ : ℝ) : 0 < meanConst d Λ := by
  have := unitVol_pos d
  unfold meanConst
  positivity

/-- The mean value inequality at almost every point, for all radii at once. -/
lemma mean_ae {u : Space d → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hul : LocallyIntegrable u volume) (h0 : ∀ x, 0 ≤ u x)
    : ∀ᵐ y ∂(volume : Measure (Space d)), ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ s, 0 < s → s < r → -(∫ x, lap y s x * u x) ≤ Λ * ∫ x, tst y s x * u x) →
      u y ≤ meanConst d Λ / r ^ d.toNat * ∫ x in Metric.ball y r, u x := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hul 1] with y hy r hr hr1 hl
  have hδ : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact half_pos (Set.mem_Ioi.mp hs)
  have ht := hy (fun _ : ℝ => y) (fun s => s / 2) hδ (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : 0 < s := hs
    exact Metric.mem_closedBall_self (by linarith))
  have hw := unitVol_pos d
  have hc : 0 < Real.exp (-2) * unitVol d / 2 ^ d.toNat := by positivity
  have hb : u y ≤ Real.exp Λ * weighted_mean u y r /
      (Real.exp (-2) * unitVol d / 2 ^ d.toNat) := by
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    have h5 := (mean_lower hul h0 y hs.1).trans
      (mean_mono hΛ hul h0 y hl hs.1 hs.2.le hr1)
    exact (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le h5)
  refine hb.trans ?_
  have hu := mean_upper hul h0 y hr
  calc _ ≤ Real.exp Λ * (2 / r ^ d.toNat * ∫ x in Metric.ball y r, u x) /
        (Real.exp (-2) * unitVol d / 2 ^ d.toNat) := by
        refine div_le_div_of_nonneg_right ?_ hc.le
        exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
    _ = _ := by unfold meanConst; ring

lemma unit_mass {u : Space d → ℝ} {m : ℝ} (hu : MemLp u 2 volume)
    (hul : LocallyIntegrable u volume) (hm : (∫ x, u x ^ 2) ≤ m) (y : Space d) :
    (∫ x in Metric.ball y 1, u x) ≤ (unitVol d + m) / 2 := by
  have hi : IntegrableOn u (Metric.ball y 1) volume :=
    (hul.integrableOn_isCompact (isCompact_closedBall y 1)).mono_set Metric.ball_subset_closedBall
  have hs : Integrable (fun x => u x ^ 2) volume := hu.integrable_sq
  have h1 : IntegrableOn (fun _ : Space d => (1 : ℝ)) (Metric.ball y 1) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hv : volume.real (Metric.ball y 1) = unitVol d :=
    Measure.addHaar_real_ball_center (volume : Measure (Space d)) y 1
  have ha : (∫ x in Metric.ball y 1, (1 + u x ^ 2)) =
      unitVol d + ∫ x in Metric.ball y 1, u x ^ 2 := by
    have h := integral_add h1 (hs.integrableOn (s := Metric.ball y 1))
    rw [setIntegral_const, hv, smul_eq_mul, mul_one] at h
    exact h
  calc (∫ x in Metric.ball y 1, u x) ≤ ∫ x in Metric.ball y 1, (1 + u x ^ 2) / 2 := by
        refine integral_mono hi (Integrable.div_const
          (Integrable.add h1 hs.integrableOn) 2) fun x => ?_
        change u x ≤ (1 + u x ^ 2) / 2
        nlinarith [sq_nonneg (u x - 1)]
    _ = (unitVol d + ∫ x in Metric.ball y 1, u x ^ 2) / 2 := by
        rw [integral_div, ha]
    _ ≤ _ := by
        have := setIntegral_le_integral (s := Metric.ball y 1) hs
          (Eventually.of_forall fun x => sq_nonneg (u x))
        linarith

end Helpers

theorem weak_mean_whole (d : Dim) (m Λ : ℝ) (hm : 0 ≤ m) (hΛ : 0 ≤ Λ) :
    Variation.WeakMean (whole d) m Λ 1 := by
  classical
  have hK := meanConst_pos d Λ
  have hw := unitVol_pos d
  have hB : 0 ≤ meanConst d Λ * ((unitVol d + m) / 2) := by positivity
  refine ⟨meanConst d Λ + meanConst d Λ * ((unitVol d + m) / 2), by linarith, ?_⟩
  intro u du hu h0 hum hsub
  have hu2 : MemLp u 2 (volume : Measure (Space d)) := hu.1
  have hul : LocallyIntegrable u volume := hu2.locallyIntegrable (by norm_num)
  have hae := mean_ae hΛ hul h0
  let v : Space d → ℝ := fun y =>
    if ∀ r : ℝ, 0 < r → r ≤ 1 →
      u y ≤ meanConst d Λ / r ^ d.toNat * ∫ x in Metric.ball y r, u x then u y else 0
  have hvp : ∀ y, (∀ r : ℝ, 0 < r → r ≤ 1 →
      u y ≤ meanConst d Λ / r ^ d.toNat * ∫ x in Metric.ball y r, u x) → v y = u y :=
    fun y h => ite_eq_left h
  have hvn : ∀ y, ¬ (∀ r : ℝ, 0 < r → r ≤ 1 →
      u y ≤ meanConst d Λ / r ^ d.toNat * ∫ x in Metric.ball y r, u x) → v y = 0 :=
    fun y h => ite_eq_right h
  have hv : v =ᵐ[(volume : Measure (Space d))] u := by
    filter_upwards [hae] with y hy
    exact hvp y fun r hr hr1 => hy r hr hr1 fun _ hs _ => lap_test hu hul hsub y hs
  have hv0 : ∀ y, 0 ≤ v y := by
    intro y
    by_cases h : (∀ r : ℝ, 0 < r → r ≤ 1 →
      u y ≤ meanConst d Λ / r ^ d.toNat * ∫ x in Metric.ball y r, u x)
    · rw [hvp y h]
      exact h0 y
    · exact (hvn y h).ge
  have hint : ∀ (y : Space d) (r : ℝ), 0 ≤ ∫ x in Metric.ball y r, u x :=
    fun y r => integral_nonneg h0
  have hmean : ∀ (y : Space d) (r : ℝ), 0 < r → r ≤ 1 →
      v y ≤ meanConst d Λ / r ^ d.toNat * ∫ x in Metric.ball y r, u x := by
    intro y r hr hr1
    by_cases h : ∀ r : ℝ, 0 < r → r ≤ 1 →
        u y ≤ meanConst d Λ / r ^ d.toNat * ∫ x in Metric.ball y r, u x
    · exact (hvp y h).trans_le (h r hr hr1)
    · exact (hvn y h).trans_le (mul_nonneg (by positivity) (hint y r))
  refine ⟨v, hv, fun y => ⟨hv0 y, ?_⟩, fun y r hr hr1 => ?_⟩
  · have h1 := hmean y 1 one_pos le_rfl
    have h2 := mul_le_mul_of_nonneg_left (unit_mass hu2 hul hum y) hK.le
    rw [one_pow, div_one] at h1
    linarith
  · change v y ≤ _ * ∫ x in id '' Metric.ball y r, v x
    rw [Set.image_id, setIntegral_congr_ae Metric.isOpen_ball.measurableSet
      (hv.mono fun x hx _ => hx)]
    refine (hmean y r hr hr1).trans (mul_le_mul_of_nonneg_right ?_ (hint y r))
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Radial
end HubbardRegion
