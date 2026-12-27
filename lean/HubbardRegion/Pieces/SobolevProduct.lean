-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Uses Sobolev calculus tools (OAI.Bernoulli, Apache 2.0, see NOTICE)
-- from `HubbardRegion/Closed/Stampacchia.lean` and torus half-cell folding tools from
-- `HubbardRegion/Pieces/RellichTorus.lean`.
module

public import HubbardRegion.Variation.Subsolution

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

section RegularizedQuotient

private def invShiftExt (ε t : ℝ) : ℝ :=
  if 0 ≤ t then 1 / (t + ε) - 1 / ε else -(t / ε ^ 2)

private def invShiftExtDeriv (ε t : ℝ) : ℝ :=
  -(1 / (max t 0 + ε) ^ 2)

private def invShiftLipConst (ε : ℝ) : NNReal :=
  ⟨1 / ε ^ 2, div_nonneg zero_le_one (sq_nonneg ε)⟩

private lemma invShiftExt_zero (ε : ℝ) : invShiftExt ε 0 = 0 := by
  unfold invShiftExt
  rw [ite_eq_left le_rfl, zero_add, sub_self]

private lemma invShiftExt_of_nonneg (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    invShiftExt ε t = 1 / (t + ε) - 1 / ε :=
  ite_eq_left ht

private lemma invShiftExt_of_nonpos (ε : ℝ) {t : ℝ} (ht : t ≤ 0) :
    invShiftExt ε t = -(t / ε ^ 2) := by
  by_cases h0 : 0 ≤ t
  · have ht0 : t = 0 := le_antisymm ht h0
    subst ht0
    rw [invShiftExt_zero, zero_div, neg_zero]
  · exact ite_eq_right h0

private lemma hasDerivAt_invShiftRight {ε t : ℝ} (hne : t + ε ≠ 0) :
    HasDerivAt (fun s => 1 / (s + ε) - 1 / ε) (-(1 / (t + ε) ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s + ε) 1 t := (hasDerivAt_id' t).add_const ε
  have h2 : HasDerivAt (fun s : ℝ => (s + ε)⁻¹) (-1 / (t + ε) ^ 2) t := h1.fun_inv hne
  have h3 : HasDerivAt (fun s : ℝ => (s + ε)⁻¹ - ε⁻¹) (-1 / (t + ε) ^ 2) t := h2.sub_const ε⁻¹
  simpa only [one_div, neg_div] using h3

private lemma hasDerivAt_invShiftLeft (ε t : ℝ) :
    HasDerivAt (fun s => -(s / ε ^ 2)) (-(1 / ε ^ 2)) t :=
  ((hasDerivAt_id' t).div_const (ε ^ 2)).fun_neg

private lemma hasDerivAt_invShiftExt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (invShiftExt ε) (invShiftExtDeriv ε t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd : invShiftExtDeriv ε t = -(1 / ε ^ 2) := by
      unfold invShiftExtDeriv
      rw [max_eq_right ht.le, zero_add]
    rw [hd]
    have heq : invShiftExt ε =ᶠ[𝓝 t] fun s => -(s / ε ^ 2) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s (hs : s < 0) =>
        invShiftExt_of_nonpos ε hs.le
    exact (hasDerivAt_invShiftLeft ε t).congr_of_eventuallyEq heq
  · have hd : invShiftExtDeriv ε 0 = -(1 / ε ^ 2) := by
      unfold invShiftExtDeriv
      rw [max_self, zero_add]
    rw [hd]
    have hleft : HasDerivWithinAt (invShiftExt ε) (-(1 / ε ^ 2)) (Set.Iic 0) 0 :=
      (hasDerivAt_invShiftLeft ε 0).hasDerivWithinAt.congr
        (fun s hs => invShiftExt_of_nonpos ε hs) (invShiftExt_of_nonpos ε le_rfl)
    have hright0 : HasDerivAt (fun s => 1 / (s + ε) - 1 / ε) (-(1 / ε ^ 2)) 0 := by
      simpa only [zero_add] using
        hasDerivAt_invShiftRight (ε := ε) (t := 0) (by simpa only [zero_add] using hε.ne')
    have hright : HasDerivWithinAt (invShiftExt ε) (-(1 / ε ^ 2)) (Set.Ici 0) 0 :=
      hright0.hasDerivWithinAt.congr
        (fun s hs => invShiftExt_of_nonneg ε hs) (invShiftExt_of_nonneg ε le_rfl)
    have hunion : HasDerivWithinAt (invShiftExt ε) (-(1 / ε ^ 2)) (Set.Iic 0 ∪ Set.Ici 0) 0 :=
      hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · have hd : invShiftExtDeriv ε t = -(1 / (t + ε) ^ 2) := by
      unfold invShiftExtDeriv
      rw [max_eq_left ht.le]
    rw [hd]
    have heq : invShiftExt ε =ᶠ[𝓝 t] fun s => 1 / (s + ε) - 1 / ε :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) =>
        invShiftExt_of_nonneg ε hs.le
    exact (hasDerivAt_invShiftRight (add_pos ht hε).ne').congr_of_eventuallyEq heq

private lemma deriv_invShiftExt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    deriv (invShiftExt ε) t = invShiftExtDeriv ε t :=
  (hasDerivAt_invShiftExt hε t).deriv

private lemma differentiable_invShiftExt {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (invShiftExt ε) :=
  fun t => (hasDerivAt_invShiftExt hε t).differentiableAt

private lemma continuous_invShiftExtDeriv {ε : ℝ} (hε : 0 < ε) :
    Continuous (invShiftExtDeriv ε) := by
  unfold invShiftExtDeriv
  refine Continuous.neg (Continuous.div continuous_const ?_ ?_)
  · exact ((continuous_id.max continuous_const).add continuous_const).pow 2
  · intro t
    exact pow_ne_zero 2 (add_pos_of_nonneg_of_pos (le_max_right t 0) hε).ne'

private lemma contDiff_invShiftExt {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (invShiftExt ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_invShiftExt hε, ?_⟩
  have hderiv : deriv (invShiftExt ε) = invShiftExtDeriv ε :=
    funext (deriv_invShiftExt hε)
  rw [hderiv]
  exact continuous_invShiftExtDeriv hε

private lemma lipschitzWith_invShiftExt {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (invShiftLipConst ε) (invShiftExt ε) := by
  refine lipschitzWith_of_nnnorm_deriv_le (differentiable_invShiftExt hε) fun t => ?_
  rw [← NNReal.coe_le_coe, deriv_invShiftExt hε]
  change ‖-(1 / (max t 0 + ε) ^ 2)‖ ≤ 1 / ε ^ 2
  have hle : ε ≤ max t 0 + ε := le_add_of_nonneg_left (le_max_right t 0)
  have hpow : ε ^ 2 ≤ (max t 0 + ε) ^ 2 := pow_le_pow_left₀ hε.le hle 2
  have hpos : 0 < (max t 0 + ε) ^ 2 := pow_pos (hε.trans_le hle) 2
  rw [norm_neg, Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le)]
  exact one_div_le_one_div_of_le (pow_pos hε 2) hpow

private lemma space_eq_sum_axis {d : Dim} (h : Space d) :
    h = ∑ a : Fin d.toNat, h a • axis (d := d) a := by
  ext b
  change h.ofLp b = (∑ a : Fin d.toNat, h a • axis (d := d) a).ofLp b
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [axis, EuclideanSpace.single]

private def CoverVecH1 {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space d → E) (df : Fin d.toNat → Space d → E) : Prop :=
  (∀ R : ℝ, MemLp f 2 (volume.restrict (Metric.ball (0 : Space d) R))) ∧
  ∀ a : Fin d.toNat,
    (∀ R : ℝ, MemLp (df a) 2 (volume.restrict (Metric.ball (0 : Space d) R))) ∧
    ∀ ψ : Space d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, ψ x • df a x) = -(∫ x, (fderiv ℝ ψ x (axis (d := d) a)) • f x)

private def vecGrad {d : Dim} (du : Fin d.toNat → Space d → ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun a => du a x)

private lemma inner_vecGrad_axis {d : Dim} (du : Fin d.toNat → Space d → ℝ)
    (x : Space d) (a : Fin d.toNat) :
    inner ℝ (vecGrad du x) (axis (d := d) a) = du a x := by
  rw [axis, EuclideanSpace.inner_single_right]
  simp [vecGrad]

private lemma coverVecH1_to_bernoulliH1 {d : Dim}
    {u : Space d → ℝ} {du : Fin d.toNat → Space d → ℝ}
    (hu : CoverVecH1 (d := d) u du) (R : ℝ) :
    OAI.Bernoulli.H1 (Metric.ball (0 : Space d) R) u (vecGrad du) := by
  let U : Set (Space d) := Metric.ball (0 : Space d) R
  have hG : MemLp (vecGrad du) 2 (volume.restrict U) :=
    MemLp.of_eval_piLp (fun a => (hu.2 a).1 R)
  refine ⟨hu.1 R, hG, ?_⟩
  intro φ hφ h
  have h_lhs_eq :
      (fun x : Space d => u x * (fderiv ℝ φ x) h) =
        fun x => ∑ a : Fin d.toNat, h a * (u x * (fderiv ℝ φ x) (axis (d := d) a)) := by
    ext x
    have hdir : (fderiv ℝ φ x) h =
        ∑ a : Fin d.toNat, h a * (fderiv ℝ φ x) (axis (d := d) a) := by
      calc (fderiv ℝ φ x) h
          = (fderiv ℝ φ x) (∑ a : Fin d.toNat, h a • axis (d := d) a) :=
              congrArg (fderiv ℝ φ x) (space_eq_sum_axis h)
        _ = ∑ a : Fin d.toNat, h a * (fderiv ℝ φ x) (axis (d := d) a) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [map_smul, smul_eq_mul]
    rw [hdir, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h_rhs_eq :
      (fun x : Space d => inner ℝ (vecGrad du x) h * φ x) =
        fun x => ∑ a : Fin d.toNat, h a * (inner ℝ (vecGrad du x) (axis (d := d) a) * φ x) := by
    ext x
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_vecGrad_axis, Real.inner_apply]
    change du a x * h a * φ x = h a * (du a x * φ x)
    ring
  rw [h_lhs_eq, h_rhs_eq,
    integral_finsetSum Finset.univ (fun a _ =>
      (OAI.Bernoulli.integrable_deriv_product (hu.1 R) hφ (axis (d := d) a)).const_mul (h a)),
    integral_finsetSum Finset.univ (fun a _ =>
      (OAI.Bernoulli.integrable_inner_test hG hφ (axis (d := d) a)).const_mul (h a)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_const_mul, ← mul_neg]
  congr 1
  have h1 : (∫ x in U, u x * (fderiv ℝ φ x) (axis (d := d) a)) =
      ∫ x, (fderiv ℝ φ x) (axis (d := d) a) * u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.fderiv_eq_zero_outside hx, zero_apply, mul_zero]]
    congr 1; ext x; exact mul_comm _ _
  have h2 : (∫ x in U, inner ℝ (vecGrad du x) (axis (d := d) a) * φ x) =
      ∫ x, φ x * du a x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.eq_zero_outside hx, mul_zero]]
    congr 1; ext x; rw [inner_vecGrad_axis]; exact mul_comm _ _
  rw [h1, h2]
  have hid := (hu.2 a).2 φ hφ.1 hφ.2.1
  simp only [smul_eq_mul] at hid
  linarith

private lemma integral_fderiv_eq_zero {d : Dim} {ψ : Space d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (v : Space d) :
    (∫ x, fderiv ℝ ψ x v) = 0 := by
  let e₀ : Spinor := EuclideanSpace.single 0 1
  have hw := (weakPartial_of_C1 (d := d) v (f := fun _ => e₀) contDiff_const).2.2 ψ hψ hcψ
  have hzero : (fun x : Space d => ψ x • fderiv ℝ (fun _ : Space d => e₀) x v) = fun _ => (0 : Spinor) := by
    ext x
    simp [fderiv_const_apply]
  rw [hzero, integral_zero, integral_smul_const] at hw
  have h0 : (-((∫ x, fderiv ℝ ψ x v) • e₀)) 0 = (0 : Spinor) 0 :=
    congrArg (fun w : Spinor => w 0) hw.symm
  rw [PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply] at h0
  have he₀ : e₀ 0 = (1 : ℂ) := by
    simp [e₀, EuclideanSpace.single]
  rw [he₀, Complex.real_smul, mul_one, neg_eq_zero, Complex.ofReal_eq_zero] at h0
  exact h0

private lemma integrable_smul_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : α → ℝ} {q : α → E} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
    Integrable (fun x => p x • q x) μ :=
  memLp_one_iff_integrable.mp (hp.smul (r := 1) hq)

private lemma norm_integral_smul_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : α → ℝ} {q : α → E} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
    ‖∫ x, p x • q x ∂μ‖ ≤ (eLpNorm p 2 μ).toReal * (eLpNorm q 2 μ).toReal := by
  calc ‖∫ x, p x • q x ∂μ‖
      ≤ ∫ x, ‖p x • q x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖inner ℝ (‖p x‖) (‖q x‖)‖ ∂μ := by
        congr 1; ext x
        rw [norm_smul, Real.inner_apply,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ (eLpNorm (fun x => ‖p x‖) 2 μ).toReal * (eLpNorm (fun x => ‖q x‖) 2 μ).toReal :=
        OAI.Bernoulli.Mollification.integral_norm_inner_bound hp.norm hq.norm
    _ = (eLpNorm p 2 μ).toReal * (eLpNorm q 2 μ).toReal := by
        rw [eLpNorm_norm p hp.aestronglyMeasurable, eLpNorm_norm q hq.aestronglyMeasurable]

private lemma tendsto_integral_smul_of_eLpNorm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℕ → α → ℝ} {p₀ : α → ℝ} {q : α → E}
    (hp : ∀ n, MemLp (p n) 2 μ) (hp₀ : MemLp p₀ 2 μ) (hq : MemLp q 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (p n - p₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, p n x • q x ∂μ) atTop (𝓝 (∫ x, p₀ x • q x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ n,
      ‖(∫ x, p n x • q x ∂μ) - (∫ x, p₀ x • q x ∂μ)‖ ≤
        (eLpNorm (p n - p₀) 2 μ).toReal * (eLpNorm q 2 μ).toReal := by
    intro n
    have hsub : (∫ x, p n x • q x ∂μ) - (∫ x, p₀ x • q x ∂μ) =
        ∫ x, (p n - p₀) x • q x ∂μ := by
      rw [← integral_sub (integrable_smul_of_memLp (hp n) hq) (integrable_smul_of_memLp hp₀ hq)]
      congr 1; ext x; rw [Pi.sub_apply, sub_smul]
    rw [hsub]
    exact norm_integral_smul_le ((hp n).sub hp₀) hq
  have htoReal : Tendsto (fun n => (eLpNorm (p n - p₀) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have hprod :
      Tendsto (fun n => (eLpNorm (p n - p₀) 2 μ).toReal * (eLpNorm q 2 μ).toReal)
        atTop (𝓝 0) := by
    simpa only [zero_mul] using htoReal.mul_const (eLpNorm q 2 μ).toReal
  exact squeeze_zero (fun _ => norm_nonneg _) hle hprod

private lemma coverVecH1_inv_add {d : Dim}
    {u : Space d → ℝ} {du : Fin d.toNat → Space d → ℝ} {ε : ℝ}
    (hu : CoverVecH1 (d := d) u du) (hu0 : ∀ x, 0 ≤ u x) (hε : 0 < ε) :
    CoverVecH1 (d := d) (fun x => 1 / (u x + ε))
      (fun a x => -(du a x / (u x + ε) ^ 2)) := by
  have hq_ball : ∀ R : ℝ,
      MemLp (fun x => 1 / (u x + ε)) 2 (volume.restrict (Metric.ball (0 : Space d) R)) := by
    intro R
    let U : Set (Space d) := Metric.ball (0 : Space d) R
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hmeas : AEStronglyMeasurable (fun x => 1 / (u x + ε)) (volume.restrict U) :=
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Space d => (1 : ℝ)) _).div₀
        ((hu.1 R).aestronglyMeasurable.add_const ε)
    refine MemLp.of_bound hmeas (1 / ε) (Eventually.of_forall fun x => ?_)
    have hle : ε ≤ u x + ε := le_add_of_nonneg_left (hu0 x)
    have hpos : 0 < u x + ε := hε.trans_le hle
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le)]
    exact one_div_le_one_div_of_le hε hle
  refine ⟨hq_ball, fun a => ⟨?_, ?_⟩⟩
  · intro R
    let U : Set (Space d) := Metric.ball (0 : Space d) R
    have hmeas : AEStronglyMeasurable (fun x => -(du a x / (u x + ε) ^ 2)) (volume.restrict U) :=
      (((hu.2 a).1 R).aestronglyMeasurable.div₀
        (((hu.1 R).aestronglyMeasurable.add_const ε).pow 2)).neg
    refine (((hu.2 a).1 R).norm.const_mul (1 / ε ^ 2)).mono' hmeas (Eventually.of_forall fun x => ?_)
    have hle : ε ≤ u x + ε := le_add_of_nonneg_left (hu0 x)
    have hpow : ε ^ 2 ≤ (u x + ε) ^ 2 := pow_le_pow_left₀ hε.le hle 2
    have hpos : 0 < (u x + ε) ^ 2 := pow_pos (hε.trans_le hle) 2
    calc ‖-(du a x / (u x + ε) ^ 2)‖
        = ‖du a x‖ / (u x + ε) ^ 2 := by
            rw [norm_neg, norm_div, Real.norm_of_nonneg hpos.le]
      _ = (1 / (u x + ε) ^ 2) * ‖du a x‖ := by
            simp only [div_eq_mul_inv]; ring
      _ ≤ (1 / ε ^ 2) * ‖du a x‖ :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (pow_pos hε 2) hpow)
              (norm_nonneg _)
  · intro ψ hψ hcψ
    rcases hcψ.isBounded.subset_ball (0 : Space d) with ⟨R, hKU⟩
    let U : Set (Space d) := Metric.ball (0 : Space d) R
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hU : IsOpen U := Metric.isOpen_ball
    have hψU : OAI.Bernoulli.Test U ψ := ⟨hψ, hcψ, hKU⟩
    rcases OAI.Bernoulli.exists_cutoff hcψ hU hKU with
      ⟨χ, hχ_smooth, hχ_cpt, hχ_sub, hχ_one, _⟩
    have hχU : OAI.Bernoulli.Test U χ := ⟨hχ_smooth, hχ_cpt, hχ_sub⟩
    have huU : OAI.Bernoulli.H1 U u (vecGrad du) := coverVecH1_to_bernoulliH1 hu R
    have hv : OAI.Bernoulli.H10 U (fun x => χ x * u x)
        (fun x => χ x • vecGrad du x + u x • gradient χ x) :=
      OAI.Bernoulli.SobolevDensity.h10_mul_test huU hU hχU
    have hw := OAI.Bernoulli.SobolevCalculus.h10_comp_C1 hU hv
      (contDiff_invShiftExt hε) (lipschitzWith_invShiftExt hε) (invShiftExt_zero ε)
    have hwg := hw.1.2.2 ψ hψU (axis (d := d) a)
    have h_lhs_pt : ∀ x : Space d,
        (invShiftExt ε ∘ fun y => χ y * u y) x * (fderiv ℝ ψ x) (axis (d := d) a) =
          (1 / (u x + ε)) * (fderiv ℝ ψ x) (axis (d := d) a) -
            (1 / ε) * (fderiv ℝ ψ x) (axis (d := d) a) := by
      intro x
      by_cases hx : x ∈ tsupport ψ
      · have hχ_nhds : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hχ_one.filter_mono (nhds_le_nhdsSet hx)
        have hχx : χ x = 1 := hχ_nhds.eq_of_nhds
        simp only [Function.comp_apply, hχx, one_mul, invShiftExt_of_nonneg ε (hu0 x), sub_mul]
      · have hf0 : (fderiv ℝ ψ x) (axis (d := d) a) = 0 :=
          by rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
        simp only [hf0, mul_zero, sub_self]
    have h_rhs_pt : ∀ x : Space d,
        inner ℝ (deriv (invShiftExt ε) (χ x * u x) •
          (χ x • vecGrad du x + u x • gradient χ x)) (axis (d := d) a) * ψ x =
          ψ x • -(du a x / (u x + ε) ^ 2) := by
      intro x
      by_cases hx : x ∈ tsupport ψ
      · have hχ_nhds : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hχ_one.filter_mono (nhds_le_nhdsSet hx)
        have hχx : χ x = 1 := hχ_nhds.eq_of_nhds
        have hgradχ : gradient χ x = 0 := by
          rw [hχ_nhds.gradient_eq]
          simp
        rw [hχx, hgradχ, one_mul, one_smul, smul_zero, add_zero,
          deriv_invShiftExt hε, inner_smul_left, inner_vecGrad_axis]
        unfold invShiftExtDeriv
        rw [max_eq_left (hu0 x)]
        simp only [starRingEnd_apply, star_trivial, smul_eq_mul, div_eq_mul_inv]
        ring
      · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp only [hψ0, mul_zero, smul_eq_mul, zero_mul]
    have h_lhs_int :
        (∫ x in U, (invShiftExt ε ∘ fun y => χ y * u y) x * (fderiv ℝ ψ x) (axis (d := d) a)) =
          ∫ x, ((fderiv ℝ ψ x) (axis (d := d) a)) • (1 / (u x + ε)) := by
      have h1 : Integrable (fun x => (1 / (u x + ε)) * (fderiv ℝ ψ x) (axis (d := d) a))
          (volume.restrict U) :=
        OAI.Bernoulli.integrable_deriv_product (hq_ball R) hψU (axis (d := d) a)
      have h2 : Integrable (fun x => (1 / ε) * (fderiv ℝ ψ x) (axis (d := d) a))
          (volume.restrict U) :=
        OAI.Bernoulli.integrable_deriv_product (memLp_const (1 / ε)) hψU (axis (d := d) a)
      simp_rw [h_lhs_pt]
      rw [integral_sub h1 h2]
      have h1_full :
          (∫ x in U, (1 / (u x + ε)) * (fderiv ℝ ψ x) (axis (d := d) a)) =
            ∫ x, ((fderiv ℝ ψ x) (axis (d := d) a)) • (1 / (u x + ε)) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hψU.fderiv_eq_zero_outside hx, zero_apply, mul_zero]]
        congr 1; ext x; simp only [smul_eq_mul]; exact mul_comm _ _
      have h2_zero :
          (∫ x in U, (1 / ε) * (fderiv ℝ ψ x) (axis (d := d) a)) = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hψU.fderiv_eq_zero_outside hx, zero_apply, mul_zero]]
        rw [integral_const_mul, integral_fderiv_eq_zero hψ hcψ (axis (d := d) a), mul_zero]
      rw [h1_full, h2_zero, sub_zero]
    have h_rhs_int :
        (∫ x in U, inner ℝ (deriv (invShiftExt ε) (χ x * u x) •
          (χ x • vecGrad du x + u x • gradient χ x)) (axis (d := d) a) * ψ x) =
          ∫ x, ψ x • -(du a x / (u x + ε) ^ 2) := by
      simp_rw [h_rhs_pt]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψU.eq_zero_outside hx, zero_smul]
    rw [h_lhs_int, h_rhs_int] at hwg
    linarith

private lemma coverVecH1_weak_smul {d : Dim} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : Space d → ℝ} {db : Fin d.toNat → Space d → ℝ}
    {f : Space d → E} {df : Fin d.toNat → Space d → E}
    (hb : CoverVecH1 (d := d) b db) (hf : CoverVecH1 (d := d) f df)
    (a : Fin d.toNat) (ψ : Space d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, ψ x • (b x • df a x + db a x • f x)) =
      -(∫ x, (fderiv ℝ ψ x (axis (d := d) a)) • (b x • f x)) := by
  rcases hcψ.isBounded.subset_ball (0 : Space d) with ⟨R, hKU⟩
  let U : Set (Space d) := Metric.ball (0 : Space d) R
  let μ : Measure (Space d) := volume.restrict U
  have hU : IsOpen U := Metric.isOpen_ball
  have hψU : OAI.Bernoulli.Test U ψ := ⟨hψ, hcψ, hKU⟩
  have hbU : OAI.Bernoulli.H1 U b (vecGrad db) := coverVecH1_to_bernoulliH1 hb R
  let Gψb : Space d → Space d := fun x => ψ x • vecGrad db x + b x • gradient ψ x
  have hψb : OAI.Bernoulli.H10 U (fun x => ψ x * b x) Gψb :=
    OAI.Bernoulli.SobolevDensity.h10_mul_test hbU hU hψU
  rcases OAI.Bernoulli.SobolevCalculus.H10_sequence hψb with
    ⟨η, hη_test, hη_L2, hgradη_L2⟩
  have h_idU : ∀ n : ℕ,
      (∫ x in U, η n x • df a x) =
        -(∫ x in U, (fderiv ℝ (η n) x (axis (d := d) a)) • f x) := by
    intro n
    have hfull := (hf.2 a).2 (η n) (hη_test n).1 (hη_test n).2.1
    have h1 : (∫ x in U, η n x • df a x) = ∫ x, η n x • df a x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hη_test n).eq_zero_outside hx, zero_smul]
    have h2 : (∫ x in U, (fderiv ℝ (η n) x (axis (d := d) a)) • f x) =
        ∫ x, (fderiv ℝ (η n) x (axis (d := d) a)) • f x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hη_test n).fderiv_eq_zero_outside hx, zero_apply, zero_smul]
    rw [h1, h2, hfull]
  have hLHS :
      Tendsto (fun n => ∫ x in U, η n x • df a x) atTop
        (𝓝 (∫ x in U, (ψ x * b x) • df a x)) :=
    tendsto_integral_smul_of_eLpNorm (μ := μ)
      (fun n => (hη_test n).memLp) hψb.1.1 ((hf.2 a).1 R) hη_L2
  let g : ℕ → Space d → ℝ := fun n x => fderiv ℝ (η n) x (axis (d := d) a)
  let g₀ : Space d → ℝ := fun x => inner ℝ (Gψb x) (axis (d := d) a)
  have hg_memLp : ∀ n, MemLp (g n) 2 μ :=
    fun n => (hη_test n).memLp_directional (axis (d := d) a)
  have hg₀_memLp : MemLp g₀ 2 μ :=
    OAI.Bernoulli.memLp_inner_const hψb.1.2.1 (axis (d := d) a)
  have hg_L2 : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (g n - g₀) 2 μ ≤ eLpNorm (gradient (η n) - Gψb) 2 μ := by
      intro n
      refine eLpNorm_mono ((hg_memLp n).sub hg₀_memLp).aestronglyMeasurable fun x => ?_
      have hdiff : (g n - g₀) x = (gradient (η n) x - Gψb x) a := by
        simp only [Pi.sub_apply, g, g₀, ← inner_gradient_left, PiLp.sub_apply,
          axis, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      rw [hdiff]
      exact PiLp.norm_apply_le (gradient (η n) x - Gψb x) a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hgradη_L2 (fun _ => zero_le) hle
  have hRHS :
      Tendsto (fun n => -(∫ x in U, (fderiv ℝ (η n) x (axis (d := d) a)) • f x)) atTop
        (𝓝 (-(∫ x in U, g₀ x • f x))) :=
    (tendsto_integral_smul_of_eLpNorm (μ := μ) hg_memLp hg₀_memLp (hf.1 R) hg_L2).neg
  have h_lim_eq :
      (∫ x in U, (ψ x * b x) • df a x) = -(∫ x in U, g₀ x • f x) :=
    tendsto_nhds_unique hLHS (hRHS.congr fun n => (h_idU n).symm)
  have hg₀_eq : ∀ x : Space d,
      g₀ x • f x = (ψ x * db a x) • f x + (b x * fderiv ℝ ψ x (axis (d := d) a)) • f x := by
    intro x
    have hsc : g₀ x = ψ x * db a x + b x * fderiv ℝ ψ x (axis (d := d) a) := by
      simp only [g₀, Gψb, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        inner_vecGrad_axis, inner_gradient_left]
    rw [hsc, add_smul]
  have hint1 : Integrable (fun x => (ψ x * b x) • df a x) μ :=
    integrable_smul_of_memLp hψb.1.1 ((hf.2 a).1 R)
  have hint2 : Integrable (fun x => (ψ x * db a x) • f x) μ :=
    integrable_smul_of_memLp (hψU.memLp_top.fun_mul ((hb.2 a).1 R)) (hf.1 R)
  have hdir_top : MemLp (fun x => fderiv ℝ ψ x (axis (d := d) a)) ∞ μ := by
    simpa only [inner_gradient_left] using
      hψU.memLp_gradient_top.inner_const (𝕜 := ℝ) (axis (d := d) a)
  have hint3 : Integrable (fun x => (b x * fderiv ℝ ψ x (axis (d := d) a)) • f x) μ :=
    integrable_smul_of_memLp ((hb.1 R).fun_mul hdir_top) (hf.1 R)
  simp_rw [hg₀_eq] at h_lim_eq
  rw [integral_add hint2 hint3] at h_lim_eq
  have h_rearr :
      (∫ x in U, (ψ x * b x) • df a x) + (∫ x in U, (ψ x * db a x) • f x) =
        -(∫ x in U, (b x * fderiv ℝ ψ x (axis (d := d) a)) • f x) := by
    rw [h_lim_eq]
    abel
  rw [← integral_add hint1 hint2] at h_rearr
  have h_lhs_full :
      (∫ x in U, ((ψ x * b x) • df a x + (ψ x * db a x) • f x)) =
        ∫ x, ψ x • (b x • df a x + db a x • f x) := by
    have hpt : (fun x : Space d => (ψ x * b x) • df a x + (ψ x * db a x) • f x) =
        fun x => ψ x • (b x • df a x + db a x • f x) := by
      ext x; rw [mul_smul, mul_smul, smul_add]
    rw [hpt]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hψU.eq_zero_outside hx, zero_smul]
  have h_rhs_full :
      (∫ x in U, (b x * fderiv ℝ ψ x (axis (d := d) a)) • f x) =
        ∫ x, (fderiv ℝ ψ x (axis (d := d) a)) • (b x • f x) := by
    have hpt : (fun x : Space d => (b x * fderiv ℝ ψ x (axis (d := d) a)) • f x) =
        fun x => (fderiv ℝ ψ x (axis (d := d) a)) • (b x • f x) := by
      ext x; rw [mul_comm, mul_smul]
    rw [hpt]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hψU.fderiv_eq_zero_outside hx, zero_apply, zero_smul]
  rw [h_lhs_full, h_rhs_full] at h_rearr
  exact h_rearr

private lemma memLp_biUnion_finset {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {p : ℝ≥0∞}
    (S : Finset ι) (A : ι → Set α)
    (hA : ∀ k ∈ S, MemLp f p (μ.restrict (A k))) :
    MemLp f p (μ.restrict (⋃ k ∈ S, A k)) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp [memLp_measure_zero]
  | cons k₀ s hk₀ ih =>
    have hset : (⋃ k ∈ Finset.cons k₀ s hk₀, A k) = A k₀ ∪ ⋃ k ∈ s, A k := by
      ext x
      simp
    rw [hset]
    have h₁ : MemLp f p (μ.restrict (A k₀)) := hA k₀ (Finset.mem_cons.mpr (Or.inl rfl))
    have h₂ : MemLp f p (μ.restrict (⋃ k ∈ s, A k)) :=
      ih (fun k hk => hA k (Finset.mem_cons.mpr (Or.inr hk)))
    exact (h₁.add_measure h₂).mono_measure (Measure.restrict_union_le _ _)

private lemma memLp_ball_comp_periodic_cover (d : Dim) (l : Period)
    {E : Type*} [NormedAddCommGroup E] {h : Torus d l → E}
    (hh : MemLp h 2 (periodic d l).vol) (R : ℝ) :
    MemLp (h ∘ (periodic d l).cover) 2 (volume.restrict (Metric.ball (0 : Space d) R)) := by
  have hK : IsCompact (Metric.closedBall (0 : Space d) R) := isCompact_closedBall (0 : Space d) R
  rcases exists_boxIdx_of_isCompact d l hK with ⟨N, hN⟩
  have hbox : MemLp (h ∘ (periodic d l).cover) 2
      (volume.restrict (⋃ k ∈ boxIdx d N, halfCell d l k)) :=
    memLp_biUnion_finset (boxIdx d N) (halfCell d l) fun k _ =>
      hh.comp_measurePreserving (measurePreserving_halfCell d l k)
  have hsub : Metric.ball (0 : Space d) R ⊆ ⋃ k ∈ boxIdx d N, halfCell d l k :=
    Metric.ball_subset_closedBall.trans hN
  exact hbox.mono_measure (Measure.restrict_mono hsub le_rfl)

private theorem productRule_of_cover {d : Dim} {X : Type} [MeasurableSpace X] (D : Geometry d X)
    (hball : ∀ {E : Type} [NormedAddCommGroup E] {h : X → E},
      MemLp h 2 D.vol → ∀ R : ℝ,
        MemLp (h ∘ D.cover) 2 (volume.restrict (Metric.ball (0 : Space d) R)))
    (hloc : ∀ {E : Type} [NormedAddCommGroup E] {h : X → E},
      MemLp h 2 D.vol → LocallyIntegrable (h ∘ D.cover) volume) :
    Variation.ProductRule D := by
  intro f df u du φ dφ hf hu hφ hfu hφb ε hε
  rcases hφb with ⟨M, hM⟩
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hM₀ : ∀ x, |φ x| ≤ M₀ := fun x => (hM x).trans (le_max_left M 0)
  have hu0 : ∀ x, 0 ≤ u x := fun x => (norm_nonneg (f x)).trans (hfu x)
  have huε_le : ∀ x, ε ≤ u x + ε := fun x => le_add_of_nonneg_left (hu0 x)
  have huε_pos : ∀ x, 0 < u x + ε := fun x => hε.trans_le (huε_le x)
  have hf_div_le : ∀ x, ‖f x‖ / (u x + ε) ≤ 1 := fun x =>
    (div_le_one (huε_pos x)).mpr ((hfu x).trans (le_add_of_nonneg_right hε.le))
  have hφ_div_le : ∀ x, ‖φ x / (u x + ε)‖ ≤ M₀ / ε := by
    intro x
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (huε_pos x).le,
      div_eq_mul_one_div, div_eq_mul_one_div M₀ ε]
    exact mul_le_mul (hM₀ x) (one_div_le_one_div_of_le hε (huε_le x))
      (div_nonneg zero_le_one (huε_pos x).le) hM₀_nonneg
  let G : X → Spinor := fun x => (φ x / (u x + ε)) • f x
  let dG : Fin d.toNat → X → Spinor := fun a x =>
    (φ x / (u x + ε)) • df a x +
      (dφ a x / (u x + ε) - φ x * du a x / (u x + ε) ^ 2) • f x
  have hG_memLp : MemLp G 2 D.vol := by
    have hG_meas : AEStronglyMeasurable G D.vol :=
      (hφ.1.aestronglyMeasurable.div₀ (hu.1.aestronglyMeasurable.add_const ε)).smul
        hf.1.aestronglyMeasurable
    refine hφ.1.norm.mono' hG_meas (Eventually.of_forall fun x => ?_)
    calc ‖(φ x / (u x + ε)) • f x‖
        = (‖φ x‖ / (u x + ε)) * ‖f x‖ := by
            rw [norm_smul, norm_div, Real.norm_of_nonneg (huε_pos x).le]
      _ = ‖φ x‖ * (‖f x‖ / (u x + ε)) := by
            simp only [div_eq_mul_inv]; ring
      _ ≤ ‖φ x‖ * 1 := mul_le_mul_of_nonneg_left (hf_div_le x) (norm_nonneg _)
      _ = ‖φ x‖ := mul_one _
  have hdG_memLp : ∀ a : Fin d.toNat, MemLp (dG a) 2 D.vol := by
    intro a
    have hdG_meas : AEStronglyMeasurable (dG a) D.vol :=
      ((hφ.1.aestronglyMeasurable.div₀ (hu.1.aestronglyMeasurable.add_const ε)).smul
        (hf.2 a).1.aestronglyMeasurable).add
        ((((hφ.2 a).1.aestronglyMeasurable.div₀ (hu.1.aestronglyMeasurable.add_const ε)).sub
          ((hφ.1.aestronglyMeasurable.mul (hu.2 a).1.aestronglyMeasurable).div₀
            ((hu.1.aestronglyMeasurable.add_const ε).pow 2))).smul
          hf.1.aestronglyMeasurable)
    have hgb : MemLp (fun x => (M₀ / ε) * ‖df a x‖ + (‖dφ a x‖ + (M₀ / ε) * ‖du a x‖)) 2 D.vol :=
      (((hf.2 a).1.norm.const_mul (M₀ / ε)).add
        ((hφ.2 a).1.norm.add ((hu.2 a).1.norm.const_mul (M₀ / ε))))
    refine hgb.mono' hdG_meas (Eventually.of_forall fun x => ?_)
    have h1 : ‖(φ x / (u x + ε)) • df a x‖ ≤ (M₀ / ε) * ‖df a x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hφ_div_le x) (norm_nonneg _)
    have h2a : ‖dφ a x / (u x + ε)‖ * ‖f x‖ ≤ ‖dφ a x‖ := by
      calc ‖dφ a x / (u x + ε)‖ * ‖f x‖
          = (‖dφ a x‖ / (u x + ε)) * ‖f x‖ := by
              rw [norm_div, Real.norm_of_nonneg (huε_pos x).le]
        _ = ‖dφ a x‖ * (‖f x‖ / (u x + ε)) := by
              simp only [div_eq_mul_inv]; ring
        _ ≤ ‖dφ a x‖ * 1 := mul_le_mul_of_nonneg_left (hf_div_le x) (norm_nonneg _)
        _ = ‖dφ a x‖ := mul_one _
    have h2b : ‖φ x * du a x / (u x + ε) ^ 2‖ * ‖f x‖ ≤ (M₀ / ε) * ‖du a x‖ := by
      calc ‖φ x * du a x / (u x + ε) ^ 2‖ * ‖f x‖
          = (‖φ x‖ * ‖du a x‖ / (u x + ε) ^ 2) * ‖f x‖ := by
              rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (huε_pos x).le]
        _ = ‖φ x / (u x + ε)‖ * (‖f x‖ / (u x + ε)) * ‖du a x‖ := by
              rw [norm_div, Real.norm_of_nonneg (huε_pos x).le]
              simp only [div_eq_mul_inv, sq, mul_inv_rev]
              ring
        _ ≤ (M₀ / ε) * 1 * ‖du a x‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact mul_le_mul (hφ_div_le x) (hf_div_le x)
                (div_nonneg (norm_nonneg _) (huε_pos x).le)
                (div_nonneg hM₀_nonneg hε.le)
        _ = (M₀ / ε) * ‖du a x‖ := by ring
    have h2 : ‖(dφ a x / (u x + ε) - φ x * du a x / (u x + ε) ^ 2) • f x‖ ≤
        ‖dφ a x‖ + (M₀ / ε) * ‖du a x‖ := by
      rw [norm_smul]
      calc ‖dφ a x / (u x + ε) - φ x * du a x / (u x + ε) ^ 2‖ * ‖f x‖
          ≤ (‖dφ a x / (u x + ε)‖ + ‖φ x * du a x / (u x + ε) ^ 2‖) * ‖f x‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ = ‖dφ a x / (u x + ε)‖ * ‖f x‖ + ‖φ x * du a x / (u x + ε) ^ 2‖ * ‖f x‖ :=
            add_mul _ _ _
        _ ≤ ‖dφ a x‖ + (M₀ / ε) * ‖du a x‖ := add_le_add h2a h2b
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hf_cov : CoverVecH1 (d := d) (f ∘ D.cover) (fun b => df b ∘ D.cover) :=
    ⟨hball hf.1, fun b => ⟨hball (hf.2 b).1, (hf.2 b).2.2.2⟩⟩
  have hu_cov : CoverVecH1 (d := d) (u ∘ D.cover) (fun b => du b ∘ D.cover) :=
    ⟨hball hu.1, fun b => ⟨hball (hu.2 b).1, fun ψ hψ hcψ => by
      simpa only [Function.comp_apply, smul_eq_mul] using (hu.2 b).2 ψ hψ hcψ⟩⟩
  have hφ_cov : CoverVecH1 (d := d) (φ ∘ D.cover) (fun b => dφ b ∘ D.cover) :=
    ⟨hball hφ.1, fun b => ⟨hball (hφ.2 b).1, fun ψ hψ hcψ => by
      simpa only [Function.comp_apply, smul_eq_mul] using (hφ.2 b).2 ψ hψ hcψ⟩⟩
  have hq_cov : CoverVecH1 (d := d)
      (fun y => 1 / (u (D.cover y) + ε))
      (fun b y => -(du b (D.cover y) / (u (D.cover y) + ε) ^ 2)) :=
    coverVecH1_inv_add hu_cov (fun y => hu0 (D.cover y)) hε
  let P : Space d → ℝ := fun y => φ (D.cover y) / (u (D.cover y) + ε)
  let dP : Fin d.toNat → Space d → ℝ := fun b y =>
    dφ b (D.cover y) / (u (D.cover y) + ε) -
      φ (D.cover y) * du b (D.cover y) / (u (D.cover y) + ε) ^ 2
  have hP_cov : CoverVecH1 (d := d) P dP := by
    refine ⟨?_, fun b => ⟨?_, ?_⟩⟩
    · intro R
      let U : Set (Space d) := Metric.ball (0 : Space d) R
      have hmeas : AEStronglyMeasurable P (volume.restrict U) :=
        (hφ_cov.1 R).aestronglyMeasurable.div₀ ((hu_cov.1 R).aestronglyMeasurable.add_const ε)
      refine ((hφ_cov.1 R).norm.const_mul (1 / ε)).mono' hmeas (Eventually.of_forall fun y => ?_)
      have hle : ε ≤ u (D.cover y) + ε := huε_le (D.cover y)
      have hpos : 0 < u (D.cover y) + ε := huε_pos (D.cover y)
      calc ‖φ (D.cover y) / (u (D.cover y) + ε)‖
          = (1 / (u (D.cover y) + ε)) * ‖φ (D.cover y)‖ := by
              rw [norm_div, Real.norm_of_nonneg hpos.le]
              simp only [div_eq_mul_inv]; ring
        _ ≤ (1 / ε) * ‖φ (D.cover y)‖ :=
              mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hε hle) (norm_nonneg _)
    · intro R
      let U : Set (Space d) := Metric.ball (0 : Space d) R
      have hmeas : AEStronglyMeasurable (dP b) (volume.restrict U) :=
        (((hφ_cov.2 b).1 R).aestronglyMeasurable.div₀
          ((hu_cov.1 R).aestronglyMeasurable.add_const ε)).sub
          (((hφ_cov.1 R).aestronglyMeasurable.mul ((hu_cov.2 b).1 R).aestronglyMeasurable).div₀
            (((hu_cov.1 R).aestronglyMeasurable.add_const ε).pow 2))
      have hgb : MemLp (fun y =>
          (1 / ε) * ‖dφ b (D.cover y)‖ + (M₀ / ε ^ 2) * ‖du b (D.cover y)‖)
          2 (volume.restrict U) :=
        ((((hφ_cov.2 b).1 R).norm.const_mul (1 / ε)).add
          (((hu_cov.2 b).1 R).norm.const_mul (M₀ / ε ^ 2)))
      refine hgb.mono' hmeas (Eventually.of_forall fun y => ?_)
      have hle : ε ≤ u (D.cover y) + ε := huε_le (D.cover y)
      have hpos : 0 < u (D.cover y) + ε := huε_pos (D.cover y)
      have h1 : ‖dφ b (D.cover y) / (u (D.cover y) + ε)‖ ≤ (1 / ε) * ‖dφ b (D.cover y)‖ := by
        calc ‖dφ b (D.cover y) / (u (D.cover y) + ε)‖
            = (1 / (u (D.cover y) + ε)) * ‖dφ b (D.cover y)‖ := by
                rw [norm_div, Real.norm_of_nonneg hpos.le]
                simp only [div_eq_mul_inv]; ring
          _ ≤ (1 / ε) * ‖dφ b (D.cover y)‖ :=
                mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hε hle) (norm_nonneg _)
      have h2 : ‖φ (D.cover y) * du b (D.cover y) / (u (D.cover y) + ε) ^ 2‖ ≤
          (M₀ / ε ^ 2) * ‖du b (D.cover y)‖ := by
        calc ‖φ (D.cover y) * du b (D.cover y) / (u (D.cover y) + ε) ^ 2‖
            = ‖φ (D.cover y) / (u (D.cover y) + ε)‖ * (1 / (u (D.cover y) + ε)) *
                ‖du b (D.cover y)‖ := by
                rw [norm_div, norm_mul, norm_pow, norm_div, Real.norm_of_nonneg hpos.le]
                simp only [div_eq_mul_inv, sq, mul_inv_rev]
                ring
          _ ≤ ((M₀ / ε) * (1 / ε)) * ‖du b (D.cover y)‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact mul_le_mul (hφ_div_le (D.cover y)) (one_div_le_one_div_of_le hε hle)
                  (div_nonneg zero_le_one hpos.le) (div_nonneg hM₀_nonneg hε.le)
          _ = (M₀ / ε ^ 2) * ‖du b (D.cover y)‖ := by
                simp only [div_eq_mul_inv, sq, mul_inv_rev]
                ring
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    · intro η hη hcη
      have hw := coverVecH1_weak_smul (E := ℝ) hφ_cov hq_cov b η hη hcη
      have hlhs : (fun y : Space d =>
          η y • (φ (D.cover y) • -(du b (D.cover y) / (u (D.cover y) + ε) ^ 2) +
            dφ b (D.cover y) • (1 / (u (D.cover y) + ε)))) =
          fun y => η y • dP b y := by
        ext y; simp only [dP, smul_eq_mul, div_eq_mul_inv]; ring
      have hrhs : (fun y : Space d =>
          (fderiv ℝ η y (axis (d := d) b)) • (φ (D.cover y) • (1 / (u (D.cover y) + ε)))) =
          fun y => (fderiv ℝ η y (axis (d := d) b)) • P y := by
        ext y; simp only [P, smul_eq_mul, div_eq_mul_inv]; ring
      simp only [Function.comp_apply] at hw
      rwa [hlhs, hrhs] at hw
  refine ⟨hG_memLp, fun a => ⟨hdG_memLp a, hloc hG_memLp, hloc (hdG_memLp a), ?_⟩⟩
  intro ψ hψ hcψ
  exact coverVecH1_weak_smul (E := Spinor) hP_cov hf_cov a ψ hψ hcψ

end RegularizedQuotient

theorem regularized_product (d : Dim) :
    Variation.ProductRule (whole d) ∧ ∀ l, Variation.ProductRule (periodic d l) := by
  refine ⟨?_, fun l => ?_⟩
  · let : IsLocallyFiniteMeasure (whole d).vol := by unfold whole; dsimp; infer_instance
    refine productRule_of_cover (whole d)
      (fun hh R => by
        exact (hh : MemLp _ 2 volume).restrict (Metric.ball (0 : Space d) R))
      (fun hh => by
        exact (hh : MemLp _ 2 volume).locallyIntegrable one_le_two)
  · exact productRule_of_cover (periodic d l)
      (fun hh R => memLp_ball_comp_periodic_cover d l hh R)
      (fun hh => locallyIntegrable_comp_cover d l hh)

end Pieces
end HubbardRegion
