-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Profile

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

def tst (n : ℕ) (y : Space d) (s : ℝ) (x : Space d) : ℝ := primitive n (Radial.arg y s x)

def dtst (n : ℕ) (y : Space d) (s : ℝ) (a : Fin d.toNat) (x : Space d) : ℝ :=
  approx n (Radial.arg y s x) * (-2 * (x a - y a) / s ^ 2)

def ddtst (n : ℕ) (y : Space d) (s : ℝ) (a : Fin d.toNat) (x : Space d) : ℝ :=
  approxDer n (Radial.arg y s x) * (-2 * (x a - y a) / s ^ 2) ^ 2 + approx n (Radial.arg y s x) * (-2 / s ^ 2)

def lap (n : ℕ) (y : Space d) (s : ℝ) (x : Space d) : ℝ :=
  4 * approxDer n (Radial.arg y s x) * ‖x - y‖ ^ 2 / s ^ 4 - 2 * d.toNat * approx n (Radial.arg y s x) / s ^ 2

lemma tst_smooth (n : ℕ) (y : Space d) (s : ℝ) : ContDiff ℝ ∞ (tst n y s) :=
  (primitive_smooth n).comp (Radial.arg_smooth y s)

lemma dtst_smooth (n : ℕ) (y : Space d) (s : ℝ) (a : Fin d.toNat) :
    ContDiff ℝ ∞ (dtst n y s a) :=
  ((approx_smooth n).comp (Radial.arg_smooth y s)).mul (Radial.coord_smooth y s a)

lemma tst_compact (n : ℕ) (y : Space d) {s : ℝ} (hs : 0 < s) : HasCompactSupport (tst n y s) :=
  Radial.compact_of_zero y s fun _ hx => primitive_zero n (Radial.arg_nonpos hs hx)

lemma dtst_compact (n : ℕ) (y : Space d) {s : ℝ} (hs : 0 < s) (a : Fin d.toNat) :
    HasCompactSupport (dtst n y s a) :=
  Radial.compact_of_zero y s fun x hx => by
    rw [dtst, approx_zero n (Radial.arg_nonpos hs hx), zero_mul]

lemma ddtst_compact (n : ℕ) (y : Space d) {s : ℝ} (hs : 0 < s) (a : Fin d.toNat) :
    HasCompactSupport (ddtst n y s a) :=
  Radial.compact_of_zero y s fun x hx => by
    rw [ddtst, approx_zero n (Radial.arg_nonpos hs hx), approxDer_zero n (Radial.arg_nonpos hs hx),
      zero_mul, zero_mul, add_zero]

lemma ddtst_cont (n : ℕ) (y : Space d) (s : ℝ) (a : Fin d.toNat) :
    Continuous (ddtst n y s a) :=
  (((approxDer_cont n).comp (Radial.arg_smooth y s).continuous).mul ((Radial.coord_smooth y s a).continuous.pow 2)).add
    (((approx_smooth n).continuous.comp (Radial.arg_smooth y s).continuous).mul continuous_const)

lemma fderiv_tst (n : ℕ) (y : Space d) (s : ℝ) (a : Fin d.toNat) (x : Space d) :
    fderiv ℝ (tst n y s) x (axis (d := d) a) = dtst n y s a x := by
  obtain ⟨L, hL, ha⟩ := Radial.comp_deriv (primitive_der n) y s x
  have h : HasFDerivAt (tst n y s) L x := hL
  rw [h.fderiv]
  exact ha a

lemma fderiv_dtst (n : ℕ) (y : Space d) (s : ℝ) (a : Fin d.toNat) (x : Space d) :
    fderiv ℝ (dtst n y s a) x (axis (d := d) a) = ddtst n y s a x := by
  obtain ⟨L, hL, ha⟩ := Radial.comp_deriv (approx_der n) y s x
  have hc := (((Radial.crd a).hasFDerivAt (x := x)).sub_const (y a)).const_mul (-2 / s ^ 2)
  have h := hL.mul hc
  have he : ∀ z, dtst n y s a z = approx n (Radial.arg y s z) * (-2 / s ^ 2 * (Radial.crd a z - y a)) := by
    intro z
    rw [dtst, Radial.crd_apply]
    ring
  have hf := (h.congr_of_eventuallyEq (f₁ := dtst n y s a) (Eventually.of_forall he)).fderiv
  have ht : (axis (d := d) a) a = 1 := by simp [axis]
  rw [hf]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Radial.crd_apply, ha, ht, ddtst]
  ring

lemma sum_ddtst (n : ℕ) (y : Space d) (s : ℝ) (x : Space d) :
    ∑ a, ddtst n y s a x = lap n y s x := by
  have hn : ‖x - y‖ ^ 2 = ∑ a, (x a - y a) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∀ a, ddtst n y s a x = 4 * approxDer n (Radial.arg y s x) / s ^ 4 * (x a - y a) ^ 2 +
      approx n (Radial.arg y s x) * (-2 / s ^ 2) := by
    intro a
    rw [ddtst]
    ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hn, lap,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def ker (n : ℕ) (y : Space d) (s : ℝ) (x : Space d) : ℝ :=
  (s ^ d.toNat)⁻¹ * approx n (Radial.arg y s x)

lemma ker_cont (n : ℕ) (y : Space d) (s : ℝ) : Continuous (ker n y s) :=
  continuous_const.mul ((approx_smooth n).continuous.comp (Radial.arg_smooth y s).continuous)

lemma ker_compact (n : ℕ) (y : Space d) {s : ℝ} (hs : 0 < s) : HasCompactSupport (ker n y s) :=
  Radial.compact_of_zero y s fun x hx => by rw [ker, approx_zero n (Radial.arg_nonpos hs hx), mul_zero]

lemma ker_nonneg (n : ℕ) (y : Space d) {s : ℝ} (hs : 0 < s) (x : Space d) : 0 ≤ ker n y s x := by
  rw [ker]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)) (expNegInvGlue.nonneg _)

def dker (n : ℕ) (y : Space d) (s : ℝ) (x : Space d) : ℝ :=
  s * (s ^ d.toNat)⁻¹ / 2 * lap n y s x

lemma dker_zero (n : ℕ) {y x : Space d} {s : ℝ} (hs : 0 < s) (hx : s ≤ ‖x - y‖) :
    dker n y s x = 0 := by
  rw [dker, lap, approx_zero n (Radial.arg_nonpos hs hx), approxDer_zero n (Radial.arg_nonpos hs hx)]
  simp

lemma ker_deriv (n : ℕ) (y x : Space d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => ker n y t x) (dker n y s x) s := by
  have hne : s ≠ 0 := hs.ne'
  have ha : HasDerivAt (fun t => Radial.arg y t x) (2 * ‖x - y‖ ^ 2 / s ^ 3) s := by
    have h := (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hne)).const_mul (‖x - y‖ ^ 2)).const_sub 1
    have h' := h.congr_of_eventuallyEq (f₁ := fun t => Radial.arg y t x)
      (Eventually.of_forall fun t => by simp [Radial.arg, div_eq_mul_inv])
    refine h'.congr_deriv ?_
    change -(‖x - y‖ ^ 2 * (-(((2 : ℕ) : ℝ) * s ^ (2 - 1)) / (s ^ 2) ^ 2)) = _
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
    field_simp
  have hp := ((hasDerivAt_pow d.toNat s).inv (pow_ne_zero _ hne)).mul
    ((approx_der n _).comp s ha)
  have h1 : 1 ≤ d.toNat := by cases d <;> simp [Dim.toNat]
  have hn : (d.toNat : ℝ) * s ^ (d.toNat - 1) = d.toNat * s ^ d.toNat / s := by
    rw [eq_div_iff hne, mul_assoc, ← pow_succ, Nat.sub_add_cancel h1]
  refine hp.congr_deriv ?_
  change -((d.toNat : ℝ) * s ^ (d.toNat - 1)) / (s ^ d.toNat) ^ 2 * approx n (Radial.arg y s x) +
    (s ^ d.toNat)⁻¹ * (approxDer n (Radial.arg y s x) * (2 * ‖x - y‖ ^ 2 / s ^ 3)) = _
  rw [hn, dker, lap]
  have hq : s ^ d.toNat ≠ 0 := pow_ne_zero _ hne
  generalize s ^ d.toNat = q at hq ⊢
  field_simp
  ring

lemma dker_bound (n : ℕ) (y : Space d) {s : ℝ} (hs : 0 < s) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Set.Icc (s / 2) (2 * s), ∀ x, ‖dker n y t x‖ ≤
      (Metric.closedBall y (2 * s)).indicator (fun _ => M) x := by
  have hK : IsCompact (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hpos : ∀ p ∈ Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s), p.1 ≠ 0 := by
    intro p hp
    have := hp.1.1
    exact (by linarith : 0 < p.1).ne'
  have hc : ContinuousOn (fun p : ℝ × Space d => dker n y p.1 p.2)
      (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) := by
    have c1 : ContinuousOn (fun p : ℝ × Space d => p.1)
        (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) := continuous_fst.continuousOn
    have c2 : ContinuousOn (fun p : ℝ × Space d => ‖p.2 - y‖ ^ 2)
        (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) :=
      ((continuous_snd.sub continuous_const).norm.pow 2).continuousOn
    have ca : ContinuousOn (fun p : ℝ × Space d => Radial.arg y p.1 p.2)
        (Set.Icc (s / 2) (2 * s) ×ˢ Metric.closedBall y (2 * s)) :=
      continuousOn_const.sub (c2.div (c1.pow 2) fun p hp => pow_ne_zero _ (hpos p hp))
    have g1 := (approx_smooth n).continuous.comp_continuousOn ca
    have g2 := (approxDer_cont n).comp_continuousOn ca
    exact ((c1.mul ((c1.pow d.toNat).inv₀ fun p hp => pow_ne_zero _ (hpos p hp))).div_const 2).mul
      ((((continuousOn_const.mul g2).mul c2).div (c1.pow 4)
          fun p hp => pow_ne_zero _ (hpos p hp)).sub
        ((continuousOn_const.mul g1).div (c1.pow 2) fun p hp => pow_ne_zero _ (hpos p hp)))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall y (2 * s)
  · rw [Set.indicator_of_mem hx]
    exact (hM (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, dker_zero n (by linarith [ht.1])]
    · exact norm_zero.le
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      exact ht.2.trans hx.le

def weighted_mean (n : ℕ) (u : Space d → ℝ) (y : Space d) (s : ℝ) : ℝ := ∫ x, ker n y s x * u x

lemma mean_deriv (n : ℕ) {u : Space d → ℝ} (hul : LocallyIntegrable u volume)
    (y : Space d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (weighted_mean n u y) (∫ x, dker n y s x * u x) s := by
  obtain ⟨M, hM0, hM⟩ := dker_bound n y hs
  have hnear : Set.Icc (s / 2) (2 * s) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hum := hul.aestronglyMeasurable
  have hdc : Continuous (dker n y s) := by
    have : dker n y s = fun x => s * (s ^ d.toNat)⁻¹ / 2 * ∑ a, ddtst n y s a x := by
      funext x
      simp only [dker, sum_ddtst]
    rw [this]
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => ddtst_cont n y s a)
  have hb : Integrable (fun x => (Metric.closedBall y (2 * s)).indicator
      (fun x => M * ‖u x‖) x) volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact Integrable.const_mul (Integrable.norm
      (hul.integrableOn_isCompact (isCompact_closedBall y (2 * s)))) M
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => ker n y t x * u x) (F' := fun t x => dker n y t x * u x)
    hnear (Eventually.of_forall fun t => (ker_cont n y t).aestronglyMeasurable.mul hum)
    (Radial.prod_integrable hul (ker_cont n y s) (ker_compact n y hs))
    (hdc.aestronglyMeasurable.mul hum)
    (Eventually.of_forall fun x t ht => ?_) hb
    (Eventually.of_forall fun x t ht => ?_)).2
  · have h := hM t ht x
    change ‖dker n y t x * u x‖ ≤
      (Metric.closedBall y (2 * s)).indicator (fun x => M * ‖u x‖) x
    rw [norm_mul]
    by_cases hx : x ∈ Metric.closedBall y (2 * s)
    · rw [Set.indicator_of_mem hx] at h ⊢
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    · rw [Set.indicator_of_notMem hx] at h ⊢
      exact le_of_eq (by rw [le_antisymm h (norm_nonneg _), zero_mul])
  · exact (ker_deriv n y x (by linarith [ht.1])).mul_const (u x)

end Mean

end HubbardRegion
