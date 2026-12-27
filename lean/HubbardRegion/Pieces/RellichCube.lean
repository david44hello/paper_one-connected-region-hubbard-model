-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Portions of the scalar L² compactness proof (finite nets, smooth translation,
-- mollification bounds, and Arzelà-Ascoli covering) are adapted from
-- IsotropicDrift/Foundations/RoughDrift/Rellich/{FiniteNets,Translation,Mollification,CompactL2}.lean,
-- Copyright (c) 2026 Scott Armstrong (Authors: Scott Armstrong, Ahmed Bou-Rabee,
-- Benjamin Fehrman, Tuomo Kuusi, Amélie Loher), Apache License 2.0.
module

public import HubbardRegion.Existence.Tools
public import HubbardRegion.Closed.Charts
public import HubbardRegion.Closed.Scalar

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ContDiff Convolution NNReal

namespace Pieces

/-! ### 1. Cube geometry and finite-net helpers -/

private lemma isCompact_euclidCube (d : Dim) (M : ℝ) : IsCompact (euclidCube d M) := by
  let S : Set (Fin d.toNat → ℝ) := Set.univ.pi fun _ => Set.Icc 0 M
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hEq : WithLp.toLp 2 '' S = euclidCube d M := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ a
      exact hy a (Set.mem_univ a)
    · intro hx
      exact ⟨WithLp.ofLp x, fun a _ => hx a, by simp⟩
  rw [← hEq]
  exact hS.image (PiLp.continuous_toLp 2 _)

/-- A uniformly bounded family with a common Lipschitz bound is totally bounded
on a compact domain (adapted from Armstrong et al., Apache 2.0). -/
private lemma totallyBounded_range_of_lipschitz {ι Y : Type*} [PseudoMetricSpace Y]
    [CompactSpace Y] {f : ι → BoundedContinuousFunction Y ℝ} {C : ℝ}
    (hvalue : ∀ i x, ‖f i x‖ ≤ C)
    (hdist : ∀ i x y, dist (f i x) (f i y) ≤ C * dist x y) :
    TotallyBounded (range f) := by
  refine (BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc _ ?_ ?_)
    |>.totallyBounded.subset subset_closure
  · rintro _ x ⟨i, rfl⟩
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hvalue i x)
  · refine Metric.equicontinuous_of_continuity_modulus (fun r => C * r) ?_ _ ?_
    · have h : Continuous (fun x : ℝ => C * x) := continuous_const.mul continuous_id
      simpa only [mul_zero] using h.tendsto 0
    · rintro x y ⟨_, i, rfl⟩
      exact hdist i x y

/-- A finite net for approximating data gives a finite net for the original
family when distances are controlled up to an additive error
(adapted from Armstrong et al., Apache 2.0). -/
private lemma exists_finite_cover_of_dist_le {ι Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {f : ι → Y} {g : ι → Z} (hg : TotallyBounded (range g))
    {ε e C : ℝ} (he : e < ε) (hC : 0 ≤ C)
    (hdist : ∀ i j, dist (f i) (f j) ≤ e + C * dist (g i) (g j)) :
    ∃ t : Set Y, t.Finite ∧ range f ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  classical
  let δ := (ε - e) / (C + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr he) (by linarith)
  obtain ⟨s, hsub, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hg δ hδ
  let idx : s → ι := fun x => Classical.choose (hsub x.property)
  have hidx (x : s) : g (idx x) = x := Classical.choose_spec (hsub x.property)
  let _ := hfin.fintype
  refine ⟨range (f ∘ idx), finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, hx, hix⟩ := mem_iUnion₂.mp (hcover (mem_range_self i))
  let j : s := ⟨x, hx⟩
  refine mem_iUnion₂.mpr ⟨f (idx j), mem_range_self j, ?_⟩
  have hxle : dist (g i) (g (idx ⟨x, hx⟩)) ≤ δ := by
    rw [hidx]
    exact (Metric.mem_ball.mp hix).le
  have hδeq : (C + 1) * δ = ε - e := by
    dsimp [δ]
    field_simp
  have hh := (hdist i (idx ⟨x, hx⟩)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hxle hC) e)
  exact Metric.mem_ball.mpr (by linarith)

/-! ### 2. Smooth translation and mollification estimates on `Space d` -/

private lemma integral_mul_eq_inner_toLp {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f g : Y → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp [hfx, hgx, mul_comm]

private lemma lpNorm_integral_le {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    {ν : Measure T} {μ : Measure Y} [SFinite ν] [SFinite μ]
    {F : T → Y → ℝ} {g : Y → ℝ} {b : T → ℝ}
    (hg : MemLp g 2 μ) (hF : ∀ t, MemLp (F t) 2 μ)
    (hprod : Integrable (fun z : T × Y => g z.2 * F z.1 z.2) (ν.prod μ))
    (hgF : ∀ x, g x = ∫ t, F t x ∂ν) (hb : Integrable b ν)
    (hbound : ∀ t, lpNorm (F t) 2 μ ≤ b t) :
    lpNorm g 2 μ ≤ ∫ t, b t ∂ν := by
  have hsquare : (lpNorm g 2 μ) ^ 2 = ∫ x, g x * g x ∂μ := by
    rw [integral_mul_eq_inner_toLp hg hg, real_inner_self_eq_norm_sq, Lp.norm_toLp, toReal_eLpNorm]
  have hswap :
      (∫ x, g x * g x ∂μ) = ∫ t, ∫ x, g x * F t x ∂μ ∂ν := by
    rw [integral_integral_swap hprod]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change g x * g x = ∫ t, g x * F t x ∂ν
      rw [integral_const_mul, ← hgF]
  have hle : (lpNorm g 2 μ) ^ 2 ≤ lpNorm g 2 μ * (∫ t, b t ∂ν) := by
    rw [hsquare, hswap, ← integral_const_mul]
    refine integral_mono_ae hprod.integral_prod_left (hb.const_mul _) ?_
    exact ae_of_all _ fun t => calc
      (∫ x, g x * F t x ∂μ) = inner ℝ (hg.toLp g) ((hF t).toLp (F t)) :=
        integral_mul_eq_inner_toLp hg (hF t)
      _ ≤ ‖hg.toLp g‖ * ‖(hF t).toLp (F t)‖ := real_inner_le_norm _ _
      _ ≤ lpNorm g 2 μ * b t := by
        simpa only [Lp.norm_toLp, ← toReal_eLpNorm] using
          mul_le_mul_of_nonneg_left (hbound t) (lpNorm_nonneg (f := g) (p := 2) (μ := μ))
  by_cases hzero : lpNorm g 2 μ = 0
  · rw [hzero]
    exact integral_nonneg fun t => (lpNorm_nonneg (f := F t) (p := 2) (μ := μ)).trans (hbound t)
  · exact (mul_le_mul_iff_of_pos_left (lt_of_le_of_ne lpNorm_nonneg (Ne.symm hzero))).mp
      (by simpa only [pow_two] using hle)

private lemma lpNorm_apply_le {d : Dim} {D : Space d → (Space d →L[ℝ] ℝ)}
    (hD : MemLp D 2 volume) (y : Space d) (hDy : AEStronglyMeasurable (fun x => D x y) volume) :
    lpNorm (fun x => D x y) 2 volume ≤ ‖y‖ * lpNorm D 2 volume := by
  have hm : MemLp (‖y‖ • D) 2 volume := hD.const_smul _
  calc
    lpNorm (fun x => D x y) 2 volume ≤ lpNorm (‖y‖ • D) 2 volume := by
      simp only [← toReal_eLpNorm]
      refine ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono hDy fun x => ?_)
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg y), mul_comm]
      exact (D x).le_opNorm y
    _ = _ := by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg y)]

private lemma translate_sub_eq_integral {d : Dim} {f : Space d → ℝ} (hf : ContDiff ℝ 1 f)
    (x y : Space d) :
    f (x + y) - f x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ f (x + t • y) y := by
  let F := fun t : ℝ => fderiv ℝ f (x + t • y) y
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • y)) (F t) t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const y).const_add x)
    exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline
  have hFC : Continuous F :=
    ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hFTC := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1)
    (fun s : ℝ => f (x + s • y)) (funext fun t => (hder t).deriv)
    (fun t _ => (hder t).differentiableAt) hFC.continuousOn
  rw [intervalIntegral.integral_of_le zero_le_one] at hFTC
  simpa only [one_smul, zero_smul, add_zero] using hFTC.symm

private lemma lpNorm_fderiv_translate_apply_le {d : Dim} {f : Space d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v y : Space d) :
    lpNorm (fun x => fderiv ℝ f (x + v) y) 2 volume ≤
      ‖y‖ * lpNorm (fderiv ℝ f) 2 volume := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have htrans : MeasurePreserving (fun x : Space d => x + v) volume volume :=
    measurePreserving_add_right volume v
  have hm : MemLp (fderiv ℝ f) 2 volume :=
    hD.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hnorm :
      lpNorm (fderiv ℝ f ∘ fun x => x + v) 2 volume = lpNorm (fderiv ℝ f) 2 volume := by
    simp only [← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hD.aestronglyMeasurable htrans)
  rw [← hnorm]
  exact lpNorm_apply_le (hm.comp_measurePreserving htrans) y
    (((hD.comp (continuous_id.add continuous_const)).clm_apply continuous_const).aestronglyMeasurable)

/-- Translating a compactly supported `C¹` function costs at most the
translation length times the `L²` norm of its Fréchet derivative
(adapted from Armstrong et al., Apache 2.0). -/
private lemma lpNorm_translate_sub_le {d : Dim} {f : Space d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (y : Space d) :
    lpNorm (fun x => f (x + y) - f x) 2 volume ≤
      ‖y‖ * lpNorm (fderiv ℝ f) 2 volume := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F := fun (t : ℝ) (x : Space d) => fderiv ℝ f (x + t • y) y
  let g := fun x : Space d => f (x + y) - f x
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hDc : HasCompactSupport (fderiv ℝ f) := hc.fderiv ℝ
  have hgC : Continuous g := (hf.continuous.comp (continuous_id.add continuous_const)).sub
    hf.continuous
  have hgK : HasCompactSupport g :=
    (hc.comp_homeomorph (Homeomorph.addRight y)).sub hc
  have hgF (x : Space d) : g x = ∫ t, F t x ∂ν := translate_sub_eq_integral hf x y
  let B := ‖y‖ * lpNorm (fderiv ℝ f) 2 (volume : Measure (Space d))
  have hFbound (t : ℝ) : lpNorm (F t) 2 volume ≤ B :=
    lpNorm_fderiv_translate_apply_le hf hc (t • y) y
  obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuous hD
  have hprod : Integrable (fun z : ℝ × Space d => g z.2 * F z.1 z.2) (ν.prod volume) := by
    have hcont : Continuous (fun z : ℝ × Space d => g z.2 * F z.1 z.2) := by
      apply (hgC.comp continuous_snd).mul
      exact (hD.comp (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
        continuous_const
    have hmajor := ((hgC.integrable_of_hasCompactSupport (μ := volume) hgK).norm.const_mul
      (M * ‖y‖)).comp_snd ν
    refine hmajor.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul, mul_comm (M * ‖y‖)]
    exact mul_le_mul_of_nonneg_left
      (((fderiv ℝ f (z.2 + z.1 • y)).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg y))) (norm_nonneg _)
  have hfLp (t : ℝ) : MemLp (F t) 2 volume :=
    ((hD.comp (continuous_id.add continuous_const)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hc.fderiv_apply ℝ y).comp_homeomorph (Homeomorph.addRight (t • y)))
  refine (lpNorm_integral_le (hgC.memLp_of_hasCompactSupport hgK) hfLp hprod hgF
    (integrable_const B) hFbound).trans_eq ?_
  simp [ν, B, Measure.real, Real.volume_Ioc]

private lemma lpNorm_fderiv_eq_gradient {d : Dim} {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) :
    lpNorm (fderiv ℝ f) 2 volume = lpNorm (gradient f) 2 volume := by
  have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have h2 : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp h1
  simp only [← toReal_eLpNorm]
  congr 1
  apply le_antisymm
  · refine eLpNorm_mono h1.aestronglyMeasurable fun x => ?_
    simp [gradient]
  · refine eLpNorm_mono h2.aestronglyMeasurable fun x => ?_
    simp [gradient]

private def bumpAt (d : Dim) {a : ℝ} (ha : 0 < a) : ContDiffBump (0 : Space d) where
  rIn := a / 2
  rOut := a
  rIn_pos := half_pos ha
  rIn_lt_rOut := half_lt_self ha

private def mollify {d : Dim} {a : ℝ} (ha : 0 < a) (f : Space d → ℝ) : Space d → ℝ :=
  (bumpAt d ha).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private lemma memLp_mollify {d : Dim} {a : ℝ} (ha : 0 < a) {f : Space d → ℝ}
    (hf : MemLp f 2 volume) (hc : HasCompactSupport f) :
    MemLp (mollify ha f) 2 volume :=
  OAI.Bernoulli.Mollification.memLp_convolution (bumpAt d ha).continuous_normed
    (bumpAt d ha).hasCompactSupport_normed hf hc

private lemma continuous_mollify {d : Dim} {a : ℝ} (ha : 0 < a) {f : Space d → ℝ}
    (hf : MemLp f 2 volume) :
    Continuous (mollify ha f) :=
  (bumpAt d ha).hasCompactSupport_normed.continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (bumpAt d ha).continuous_normed
    (hf.locallyIntegrable (by norm_num))

private lemma lpNorm_mollify_sub_le {d : Dim} {f : Space d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) :
    lpNorm (mollify ha f - f) 2 volume ≤ a * lpNorm (gradient f) 2 volume := by
  let b := bumpAt d ha
  let K := b.normed (volume : Measure (Space d))
  have hfLp : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hmLp : MemLp (mollify ha f) 2 volume := memLp_mollify ha hfLp hc
  have hconv_Lp : hmLp.toLp (mollify ha f) =
      ∫ y, K y • OAI.Bernoulli.Mollification.translate (hfLp.toLp f) y :=
    OAI.Bernoulli.Mollification.convolution_toLp_eq_integral_translate
      b.continuous_normed b.hasCompactSupport_normed hfLp hc
  have hself_Lp : hfLp.toLp f = ∫ y, K y • hfLp.toLp f :=
    (b.integral_normed_smul volume (hfLp.toLp f)).symm
  have hInt1 : Integrable (fun y => K y • OAI.Bernoulli.Mollification.translate (hfLp.toLp f) y)
      volume :=
    (b.continuous_normed.smul (OAI.Bernoulli.Mollification.continuous_translate
      (hfLp.toLp f))).integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
  have hInt2 : Integrable (fun y => K y • hfLp.toLp f) volume :=
    (b.continuous_normed.smul continuous_const).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  have hK_int : Integrable K volume :=
    b.continuous_normed.integrable_of_hasCompactSupport b.hasCompactSupport_normed
  let B := a * lpNorm (fderiv ℝ f) 2 (volume : Measure (Space d))
  have heq : lpNorm (mollify ha f - f) 2 volume =
      ‖∫ y, K y • (OAI.Bernoulli.Mollification.translate (hfLp.toLp f) y - hfLp.toLp f)‖ := by
    have hsub : hmLp.toLp (mollify ha f) - hfLp.toLp f =
        (∫ y, K y • OAI.Bernoulli.Mollification.translate (hfLp.toLp f) y) -
          (∫ y, K y • hfLp.toLp f) :=
      congrArg₂ Sub.sub hconv_Lp hself_Lp
    rw [← toReal_eLpNorm, ← Lp.norm_toLp (mollify ha f - f) (hmLp.sub hfLp),
      MemLp.toLp_sub hmLp hfLp, hsub, ← integral_sub hInt1 hInt2]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun y => (smul_sub (K y) _ _).symm
  rw [heq, ← lpNorm_fderiv_eq_gradient hf]
  refine (norm_integral_le_of_norm_le (hK_int.mul_const B) (ae_of_all _ fun y => ?_)).trans_eq ?_
  · by_cases hy : y ∈ Metric.ball (0 : Space d) a
    · have hyn : ‖y‖ ≤ a := ( by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < a ).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed y)]
      refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed y)
      have htr : ‖OAI.Bernoulli.Mollification.translate (hfLp.toLp f) y - hfLp.toLp f‖ =
          lpNorm (fun x => f (x + (-y)) - f x) 2 volume := by
        rw [OAI.Bernoulli.Mollification.translate_toLp hfLp y, ← MemLp.toLp_sub,
          Lp.norm_toLp, toReal_eLpNorm]
        rfl
      rw [htr]
      calc
        lpNorm (fun x => f (x + (-y)) - f x) 2 volume ≤
            ‖-y‖ * lpNorm (fderiv ℝ f) 2 volume := lpNorm_translate_sub_le hf hc (-y)
        _ = ‖y‖ * lpNorm (fderiv ℝ f) 2 volume := by rw [norm_neg]
        _ ≤ B := mul_le_mul_of_nonneg_right hyn lpNorm_nonneg
    · have hK0 : K y = 0 := by
        have hns : y ∉ Function.support K := by
          rw [b.support_normed_eq]
          exact hy
        exact Function.notMem_support.mp hns
      simp [hK0]
  · rw [integral_mul_const, b.integral_normed, one_mul]

/-- Fixed-scale bump mollification has uniform pointwise and Lipschitz bounds on
families bounded in `L¹` (adapted from Armstrong et al., Apache 2.0). -/
private lemma exists_mollify_bounds (d : Dim) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Space d → ℝ}, Integrable f volume →
      (∀ x, ‖mollify ha f x‖ ≤ C * ∫ t, ‖f t‖) ∧
      (∀ x y, dist (mollify ha f x) (mollify ha f y) ≤
        (C * ∫ t, ‖f t‖) * dist x y) := by
  let b := bumpAt d ha
  let K := b.normed (volume : Measure (Space d))
  have hKc : HasCompactSupport K := b.hasCompactSupport_normed
  have hKs : ContDiff ℝ ∞ K := b.contDiff_normed
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuous hKs.continuous
  obtain ⟨L, hL⟩ := (hKc.fderiv ℝ).exists_bound_of_continuous
    (hKs.continuous_fderiv (by simp))
  let C : ℝ≥0 := Real.toNNReal (max M L)
  have hMC : M ≤ C := (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hLC : L ≤ C := (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hLip : LipschitzWith C K := lipschitzWith_of_nnnorm_fderiv_le
    (hKs.differentiable (by simp)) fun x => by exact_mod_cast (hL x).trans hLC
  refine ⟨C, C.coe_nonneg, fun {f} hf => ?_⟩
  have hform (x : Space d) : mollify ha f x = ∫ t, K (x - t) * f t := by
    rw [mollify, convolution_lsmul_swap]
    rfl
  have hi (x : Space d) : Integrable (fun t => K (x - t) * f t) volume :=
    hf.bdd_mul (hKs.continuous.measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun t => (hM (x - t)).trans hMC)
  constructor
  · intro x
    rw [hform, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM _).trans hMC) (norm_nonneg _)
  · intro x y
    rw [dist_eq_norm, hform x, hform y, ← integral_sub (hi x) (hi y)]
    calc
      ‖∫ t, K (x - t) * f t - K (y - t) * f t‖ ≤ ∫ t, ((C : ℝ) * dist x y) * ‖f t‖ := by
        refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (ae_of_all _ fun t => ?_)
        rw [← sub_mul, norm_mul, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right
          ((hLip.dist_le_mul (x - t) (y - t)).trans_eq (by rw [dist_sub_right]))
          (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; ring

/-! ### 3. Scalar `H¹₀` compactness and compact-support global `L²` compactness -/

private lemma dist_toLp_eq {d : Dim} {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Space d)} {f g : Space d → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = lpNorm (f - g) 2 μ := by
  rw [Lp.dist_edist, Lp.edist_toLp_toLp, toReal_eLpNorm]

private lemma lpNorm_sub_le_of_ae_bound {d : Dim} {μ : Measure (Space d)} [IsFiniteMeasure μ]
    {f g : Space d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ D) :
    dist (hf.toLp f) (hg.toLp g) ≤ D * μ.real univ ^ (1 / 2 : ℝ) := by
  rw [dist_toLp_eq]
  have hconst : MemLp (fun _ : Space d => D) 2 μ := memLp_const D
  calc
    lpNorm (f - g) 2 μ ≤ lpNorm (fun _ : Space d => D) 2 μ := by
      simp only [← toReal_eLpNorm]
      apply ENNReal.toReal_mono hconst.eLpNorm_ne_top
      exact eLpNorm_mono_ae_real (hf.sub hg).aestronglyMeasurable h
    _ = _ := by
      rw [lpNorm_const' (by norm_num) (by simp), Real.norm_of_nonneg hD]
      norm_num

private lemma lpNorm_one_le_two {d : Dim} {f : Space d → ℝ} {μ : Measure (Space d)}
    [IsFiniteMeasure μ] (hf : MemLp f 2 μ) :
    (∫ t, ‖f t‖ ∂μ) ≤ lpNorm f 2 μ * μ.real univ ^ (1 / 2 : ℝ) := by
  rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) (by norm_num) hf.aestronglyMeasurable
  have hfin : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
      (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hfin) h
  norm_num [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.toReal_rpow, Measure.real] at hreal ⊢
  exact hreal

private lemma totallyBounded_h10_seq {d : Dim} {W : Set (Space d)}
    (hW : IsOpen W) (hWB : Bornology.IsBounded W)
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d} {R M : ℝ}
    (_hR : 0 ≤ R) (hM : 0 ≤ M)
    (hu : ∀ n, OAI.Bernoulli.H10 W (u n) (G n))
    (hval : ∀ n, lpNorm (u n) 2 (volume.restrict W) ≤ R)
    (hgrad : ∀ n, lpNorm (G n) 2 (volume.restrict W) ≤ M) :
    TotallyBounded (range fun n => (hu n).1.1.toLp (u n)) := by
  let μ := (volume : Measure (Space d)).restrict W
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hWB.measure_lt_top.ne
  let K := closure W
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hWB.isCompact_closure
  let V := μ.real univ ^ (1 / 2 : ℝ)
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let p : ℕ → Lp ℝ 2 μ := fun n => (hu n).1.1.toLp (u n)
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  let δ := min (ε / 8) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  choose φ hφ hφu hφG using fun n => (hu n).2 δ hδ
  have hφLp (n : ℕ) : MemLp (φ n) 2 volume :=
    (hφ n).1.continuous.memLp_of_hasCompactSupport (hφ n).2.1
  have hφGLp (n : ℕ) : MemLp (gradient (φ n)) 2 volume :=
    (hφ n).continuous_gradient.memLp_of_hasCompactSupport (hφ n).compact_gradient
  have hφInt (n : ℕ) : Integrable (φ n) volume :=
    (hφ n).1.continuous.integrable_of_hasCompactSupport (hφ n).2.1
  have hdist_pq (n : ℕ) : dist (p n) ((hφ n).memLp.toLp (φ n)) ≤ δ := by
    rw [dist_toLp_eq]
    have hlt := (ENNReal.toReal_lt_toReal ((hu n).1.1.sub (hφ n).memLp).eLpNorm_ne_top
      ENNReal.ofReal_ne_top).mpr (hφu n)
    rw [ENNReal.toReal_ofReal hδ.le] at hlt
    exact hlt.le
  have hφ_val (n : ℕ) : lpNorm (φ n) 2 volume ≤ R + 1 := by
    have hsupp : Function.support (φ n) ⊆ W :=
      (subset_tsupport _).trans (hφ n).2.2
    have heq : lpNorm (φ n) 2 μ = lpNorm (φ n) 2 volume := by
      simp only [μ, ← toReal_eLpNorm]
      rw [eLpNorm_restrict_eq_of_support_subset (hφLp n).aestronglyMeasurable hsupp]
    rw [← heq, ← toReal_eLpNorm, ← Lp.norm_toLp (φ n) (hφ n).memLp]
    have htri : ‖(hφ n).memLp.toLp (φ n)‖ ≤ ‖p n‖ + dist (p n) ((hφ n).memLp.toLp (φ n)) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_le_insert' _ _
    have hp_norm : ‖p n‖ ≤ R := by
      simpa only [p, Lp.norm_toLp, ← toReal_eLpNorm] using hval n
    linarith [hdist_pq n]
  have hφ_grad (n : ℕ) : lpNorm (gradient (φ n)) 2 volume ≤ M + 1 := by
    have hsupp : Function.support (gradient (φ n)) ⊆ W := by
      intro x hx
      by_contra hxW
      exact hx ((hφ n).gradient_eq_zero_outside hxW)
    have heq : lpNorm (gradient (φ n)) 2 μ = lpNorm (gradient (φ n)) 2 volume := by
      simp only [μ, ← toReal_eLpNorm]
      rw [eLpNorm_restrict_eq_of_support_subset (hφGLp n).aestronglyMeasurable hsupp]
    rw [← heq, ← toReal_eLpNorm, ← Lp.norm_toLp (gradient (φ n)) (hφ n).memLp_gradient]
    have hGn : ‖(hu n).1.2.1.toLp (G n)‖ ≤ M := by
      simpa only [Lp.norm_toLp, ← toReal_eLpNorm] using hgrad n
    have hdG : dist ((hu n).1.2.1.toLp (G n)) ((hφ n).memLp_gradient.toLp (gradient (φ n))) ≤ δ := by
      rw [dist_toLp_eq]
      have hlt := (ENNReal.toReal_lt_toReal ((hu n).1.2.1.sub (hφ n).memLp_gradient).eLpNorm_ne_top
        ENNReal.ofReal_ne_top).mpr (hφG n)
      rw [ENNReal.toReal_ofReal hδ.le] at hlt
      exact hlt.le
    have htri : ‖(hφ n).memLp_gradient.toLp (gradient (φ n))‖ ≤
        ‖(hu n).1.2.1.toLp (G n)‖ +
          dist ((hu n).1.2.1.toLp (G n)) ((hφ n).memLp_gradient.toLp (gradient (φ n))) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_le_insert' _ _
    linarith
  have hL1 (n : ℕ) : (∫ t, ‖φ n t‖) ≤ (R + 1) * V := by
    have hi := lpNorm_one_le_two ((hφLp n).restrict W)
    rw [← integral_indicator hW.measurableSet] at hi
    have heq : W.indicator (fun t => ‖φ n t‖) = fun t => ‖φ n t‖ := by
      apply indicator_eq_self.mpr
      intro x hx
      by_contra hxW
      exact hx (by simp [(hφ n).eq_zero_outside hxW])
    rw [heq] at hi
    have hle : lpNorm (φ n) 2 μ ≤ lpNorm (φ n) 2 volume := by
      simp only [μ, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (hφLp n).eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact hi.trans (mul_le_mul_of_nonneg_right (hle.trans (hφ_val n)) hV)
  let M' := M + 1
  have hM' : 0 ≤ M' := by positivity
  let a := ε / (8 * (M' + 1))
  have ha : 0 < a := div_pos hε (by positivity)
  have haM : 2 * δ + 2 * (a * M') < ε := by
    have h1 : 2 * (a * M') < ε / 2 := by
      have hden : 0 < 8 * (M' + 1) := by positivity
      rw [show 2 * (a * M') = (2 * ε * M') / (8 * (M' + 1)) by dsimp [a]; ring]
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_nonneg hε.le hM']
    linarith
  obtain ⟨C, hC, hCbound⟩ := exists_mollify_bounds d ha
  let Ψ := fun n => mollify ha (φ n)
  have hΨC (n : ℕ) : Continuous (Ψ n) := continuous_mollify ha (hφLp n)
  have hΨLp (n : ℕ) : MemLp (Ψ n) 2 μ := (memLp_mollify ha (hφLp n) (hφ n).2.1).restrict W
  have hpoint (n : ℕ) (x : Space d) : ‖Ψ n x‖ ≤ C * ((R + 1) * V) :=
    ((hCbound (hφInt n)).1 x).trans (mul_le_mul_of_nonneg_left (hL1 n) hC)
  have hdist (n : ℕ) (x y : Space d) : dist (Ψ n x) (Ψ n y) ≤ (C * ((R + 1) * V)) * dist x y :=
    ((hCbound (hφInt n)).2 x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL1 n) hC) dist_nonneg)
  let b : ℕ → BoundedContinuousFunction K ℝ := fun n =>
    ⟨⟨fun x => Ψ n x, (hΨC n).comp continuous_subtype_val⟩,
      ⟨2 * (C * ((R + 1) * V)), fun x y => by
        calc
          dist (Ψ n x) (Ψ n y) ≤ ‖Ψ n x‖ + ‖Ψ n y‖ := dist_le_norm_add_norm _ _
          _ ≤ _ := by linarith [hpoint n x, hpoint n y]⟩⟩
  have hb : TotallyBounded (range b) := totallyBounded_range_of_lipschitz
    (fun n x => hpoint n x) (fun n x y => hdist n x y)
  let m : ℕ → Lp ℝ 2 μ := fun n => (hΨLp n).toLp (Ψ n)
  have herr (n : ℕ) : dist (p n) (m n) ≤ δ + a * M' := by
    have hqm : dist ((hφ n).memLp.toLp (φ n)) (m n) ≤ a * M' := by
      rw [dist_toLp_eq]
      have hm_all := memLp_mollify ha (hφLp n) (hφ n).2.1
      have hres : lpNorm (φ n - Ψ n) 2 μ ≤ lpNorm (Ψ n - φ n) 2 volume := by
        rw [lpNorm_sub_comm]
        simp only [μ, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono (hm_all.sub (hφLp n)).eLpNorm_ne_top
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
      exact hres.trans ((lpNorm_mollify_sub_le ((hφ n).1.of_le (by simp)) (hφ n).2.1 ha).trans
        (mul_le_mul_of_nonneg_left (hφ_grad n) ha.le))
    exact (dist_triangle (p n) ((hφ n).memLp.toLp (φ n)) (m n)).trans
      (add_le_add (hdist_pq n) hqm)
  have hmdiff (i j : ℕ) : dist (m i) (m j) ≤ V * dist (b i) (b j) := by
    rw [mul_comm]
    apply lpNorm_sub_le_of_ae_bound _ _ dist_nonneg
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    exact BoundedContinuousFunction.dist_coe_le_dist (f := b i) (g := b j) ⟨x, subset_closure hx⟩
  apply exists_finite_cover_of_dist_le (f := p) hb haM hV
  intro i j
  have hk := dist_triangle4 (p i) (m i) (m j) (p j)
  rw [dist_comm (m j) (p j)] at hk
  linarith [herr i, herr j, hmdiff i j]

private lemma scalar_compact_support_subseq {d : Dim} {B W : Set (Space d)}
    (hB : IsCompact B) (hW : IsOpen W) (hWB : Bornology.IsBounded W) (hBW : B ⊆ W)
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d} {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hu : ∀ n, OAI.Bernoulli.H1 univ (u n) (G n))
    (huz : ∀ n x, x ∉ B → u n x = 0)
    (hGz : ∀ n x, x ∉ B → G n x = 0)
    (hval : ∀ n, lpNorm (u n) 2 volume ≤ R)
    (hgrad : ∀ n, lpNorm (G n) 2 volume ≤ M) :
    ∃ (k : ℕ → ℕ) (w : Space d → ℝ), StrictMono k ∧ MemLp w 2 volume ∧
      Tendsto (fun n => eLpNorm (u (k n) - w) 2 volume) atTop (𝓝 0) := by
  have h10 (n : ℕ) : OAI.Bernoulli.H10 W (u n) (G n) := by
    have hcu : HasCompactSupport (u n) := HasCompactSupport.intro hB (huz n)
    have hcG : HasCompactSupport (G n) := HasCompactSupport.intro hB (hGz n)
    have hsu : tsupport (u n) ⊆ W :=
      (closure_minimal
        (fun x hx => by_contra fun hxB => (Function.mem_support.mp hx) (huz n x hxB))
        hB.isClosed).trans hBW
    exact OAI.Bernoulli.SobolevDensity.h10_of_compact_support hW (hu n) hcu hcG hsu
  have hvalW (n : ℕ) : lpNorm (u n) 2 (volume.restrict W) ≤ R := by
    have hfu : MemLp (u n) 2 volume := by simpa using (hu n).1
    have hle : lpNorm (u n) 2 (volume.restrict W) ≤ lpNorm (u n) 2 volume := by
      simp only [← toReal_eLpNorm]
      exact ENNReal.toReal_mono hfu.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact hle.trans (hval n)
  have hgradW (n : ℕ) : lpNorm (G n) 2 (volume.restrict W) ≤ M := by
    have hfG : MemLp (G n) 2 volume := by simpa using (hu n).2.1
    have hle : lpNorm (G n) 2 (volume.restrict W) ≤ lpNorm (G n) 2 volume := by
      simp only [← toReal_eLpNorm]
      exact ENNReal.toReal_mono hfG.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact hle.trans (hgrad n)
  have htb := totallyBounded_h10_seq hW hWB hR hM h10 hvalW hgradW
  have hcomp : IsCompact (closure (range fun n => (h10 n).1.1.toLp (u n))) :=
    htb.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨wLp, -, k, hk, hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let w : Space d → ℝ := W.indicator (wLp : Space d → ℝ)
  have hwW : MemLp (wLp : Space d → ℝ) 2 (volume.restrict W) := Lp.memLp wLp
  have hw : MemLp w 2 volume :=
    (memLp_indicator_iff_restrict hW.measurableSet.nullMeasurableSet).mpr hwW
  refine ⟨k, w, hk, hw, ?_⟩
  have hlim_eLp : Tendsto (fun n => eLpNorm (u (k n) - (wLp : Space d → ℝ)) 2
      (volume.restrict W)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (h10 (k n)).1.1.toLp (u (k n))) wLp).mp hlim
      |>.congr' <| Eventually.of_forall fun n => by
        apply eLpNorm_congr_ae
        filter_upwards [(h10 (k n)).1.1.coeFn_toLp] with x hx
        simp [hx]
  refine hlim_eLp.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have hu_all : MemLp (u (k n)) 2 volume := by simpa using (hu (k n)).1
  have hsupp : Function.support (u (k n) - w) ⊆ W := by
    intro x hx
    by_contra hxW
    have hxB : x ∉ B := fun h => hxW (hBW h)
    exact (Function.mem_support.mp hx) (by simp [w, hxW, huz (k n) x hxB])
  rw [← eLpNorm_restrict_eq_of_support_subset (hu_all.sub hw).aestronglyMeasurable hsupp]
  apply eLpNorm_congr_ae
  filter_upwards [indicator_ae_eq_restrict hW.measurableSet.nullMeasurableSet
    (f := (wLp : Space d → ℝ))] with x hx
  simp [w, hx]

/-! ### 4. Lifting strong `L²` compactness to Spinor fields -/

private lemma h1_congr_ae {d : Dim} {f f' : Space d → Spinor}
    {g g' : Fin d.toNat → Space d → Spinor}
    (hf : H1 (whole d) f g) (hff' : f =ᵐ[volume] f') (hgg' : ∀ a, g a =ᵐ[volume] g' a) :
    H1 (whole d) f' g' := by
  refine ⟨hf.1.ae_eq hff', fun a => ⟨(hf.2 a).1.ae_eq (hgg' a), ?_⟩⟩
  have hw := (hf.2 a).2
  refine ⟨hw.1.congr hff', hw.2.1.congr (hgg' a), fun φ hφ hc => ?_⟩
  have h1 : (∫ x, φ x • g' a x) = ∫ x, φ x • g a x := by
    apply integral_congr_ae
    filter_upwards [hgg' a] with x hx
    simp [hx]
  have h2 : (∫ x, (fderiv ℝ φ x (axis (d := d) a)) • f' x) =
      ∫ x, (fderiv ℝ φ x (axis (d := d) a)) • f x := by
    apply integral_congr_ae
    filter_upwards [hff'] with x hx
    simp [hx]
  dsimp only [whole, Function.comp_id] at hw ⊢
  rw [h1, h2]
  exact hw.2.2 φ hφ hc

private lemma lpNorm_le_sqrt_of_integral_sq_le {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure Y} {f : Y → E} {C : ℝ}
    (hf : MemLp f 2 μ) (hb : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ C) :
    lpNorm f 2 μ ≤ Real.sqrt C := by
  have heq : eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [Real.sqrt_eq_rpow]
  rw [← toReal_eLpNorm, heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hb

private lemma indicator_h1_of_zero_outside {d : Dim} {B : Set (Space d)}
    {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (hf : H1 (whole d) f g) (hsupp : ∀ᵐ x ∂volume, x ∉ B → f x = 0) :
    f =ᵐ[volume] B.indicator f ∧
    (∀ a, g a =ᵐ[volume] B.indicator (g a)) ∧
    H1 (whole d) (B.indicator f) (fun a => B.indicator (g a)) := by
  have hff' : f =ᵐ[volume] B.indicator f := by
    filter_upwards [hsupp] with x hx
    by_cases hxB : x ∈ B
    · simp [hxB]
    · simp [hxB, hx hxB]
  have hgg' (a : Fin d.toNat) : g a =ᵐ[volume] B.indicator (g a) := by
    let F : Field d (Space d) 1 := ⟨fun _ => f, fun _ => g⟩
    have hInt := Closure.lift_interior Closure.chart_whole (F := F) (fun _ => hf)
    have hz : ∀ᵐ x ∂volume, f x = 0 → g a x = 0 := by
      simpa only [Closure.lift, whole, Function.comp_id, F, Measure.restrict_univ] using
        Closure.interior_zero isOpen_univ hInt 0 a
    filter_upwards [hsupp, hz] with x hxf hxg
    by_cases hxB : x ∈ B
    · simp [hxB]
    · simp [hxB, hxg (hxf hxB)]
  exact ⟨hff', hgg', h1_congr_ae hf hff' hgg'⟩

private def scalarFieldInd {d : Dim} (B : Set (Space d)) (f : Space d → Spinor)
    (g : Fin d.toNat → Space d → Spinor) : Field d (Space d) 1 where
  value _ := B.indicator f
  grad _ a := B.indicator (g a)

private def scalarVal {d : Dim} (B : Set (Space d)) (f : Space d → Spinor)
    (z : Spinor) (x : Space d) : ℝ :=
  ⟪z, B.indicator f x⟫_ℝ

private def scalarGradInd {d : Dim} (B : Set (Space d)) (f : Space d → Spinor)
    (g : Fin d.toNat → Space d → Spinor) (z : Spinor) : Space d → Space d :=
  Closure.scalarGrad (scalarFieldInd B f g) 0 z

private lemma scalar_indicator_h1_and_bounds {d : Dim} {B : Set (Space d)}
    {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor} {C : ℝ}
    (hf : H1 (whole d) f g) (hsupp : ∀ᵐ x ∂volume, x ∉ B → f x = 0)
    (hbnd : (∫ x, ‖f x‖ ^ 2) ≤ C ∧ ∀ a, (∫ x, ‖g a x‖ ^ 2) ≤ C)
    {z : Spinor} (hz : ‖z‖ = 1) :
    OAI.Bernoulli.H1 univ (scalarVal B f z) (scalarGradInd B f g z) ∧
    (∀ x ∉ B, scalarVal B f z x = 0) ∧
    (∀ x ∉ B, scalarGradInd B f g z x = 0) ∧
    lpNorm (scalarVal B f z) 2 volume ≤ Real.sqrt C ∧
    lpNorm (scalarGradInd B f g z) 2 volume ≤ Real.sqrt ((d.toNat : ℝ) * C) := by
  obtain ⟨_, _, hf'⟩ := indicator_h1_of_zero_outside hf hsupp
  have hInt : InteriorH1 univ (scalarFieldInd B f g) := by
    simpa only [Closure.lift, whole, Function.comp_id] using
      Closure.lift_interior Closure.chart_whole (F := scalarFieldInd B f g) (fun _ => hf')
  have hsc : OAI.Bernoulli.H1 univ (scalarVal B f z) (scalarGradInd B f g z) := by
    change OAI.Bernoulli.H1 univ (fun x => ⟪z, (scalarFieldInd B f g).value 0 x⟫_ℝ)
      (Closure.scalarGrad (scalarFieldInd B f g) 0 z)
    exact Closure.scalar_h1 hInt 0 z
  have huLp : MemLp (scalarVal B f z) 2 volume := by
    have h := hsc.1
    rwa [Measure.restrict_univ] at h
  have hGLp : MemLp (scalarGradInd B f g z) 2 volume := by
    have h := hsc.2.1
    rwa [Measure.restrict_univ] at h
  have hgaLp (a : Fin d.toNat) : MemLp (g a) 2 volume := (hf.2 a).1
  refine ⟨hsc, fun x hx => by simp [scalarVal, hx], fun x hx => ?_, ?_, ?_⟩
  · ext a
    simp [scalarGradInd, Closure.scalarGrad, scalarFieldInd, hx]
  · apply lpNorm_le_sqrt_of_integral_sq_le huLp
    have hfLp : MemLp f 2 volume := hf.1
    refine (integral_mono (huLp.integrable_norm_pow (by norm_num))
      (hfLp.integrable_norm_pow (by norm_num)) fun x => ?_).trans hbnd.1
    have hle : ‖scalarVal B f z x‖ ≤ ‖f x‖ := by
      calc
        ‖scalarVal B f z x‖ ≤ ‖z‖ * ‖B.indicator f x‖ := norm_inner_le_norm z _
        _ = ‖B.indicator f x‖ := by rw [hz, one_mul]
        _ ≤ ‖f x‖ := norm_indicator_le_norm_self f x
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · apply lpNorm_le_sqrt_of_integral_sq_le hGLp
    have hsum_int : Integrable (fun x => ∑ a : Fin d.toNat, ‖g a x‖ ^ 2) volume :=
      integrable_finsetSum _ fun a _ => (hgaLp a).integrable_norm_pow (by norm_num)
    refine (integral_mono (hGLp.integrable_norm_pow (by norm_num)) hsum_int fun x => ?_).trans ?_
    · rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun a _ => ?_
      have hle : ‖scalarGradInd B f g z x a‖ ≤ ‖g a x‖ := by
        have hcomp : scalarGradInd B f g z x a = ⟪z, B.indicator (g a) x⟫_ℝ := rfl
        rw [hcomp]
        calc
          ‖⟪z, B.indicator (g a) x⟫_ℝ‖ ≤ ‖z‖ * ‖B.indicator (g a) x‖ := norm_inner_le_norm z _
          _ = ‖B.indicator (g a) x‖ := by rw [hz, one_mul]
          _ ≤ ‖g a x‖ := norm_indicator_le_norm_self (g a) x
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · rw [integral_finsetSum _ fun a _ => (hgaLp a).integrable_norm_pow (by norm_num)]
      calc
        ∑ a : Fin d.toNat, ∫ x, ‖g a x‖ ^ 2 ≤ ∑ _a : Fin d.toNat, C :=
          Finset.sum_le_sum fun a _ => hbnd.2 a
        _ = (d.toNat : ℝ) * C := by simp

private lemma spinor_strongL2_subseq {d : Dim} {B : Set (Space d)} (hB : IsCompact B)
    {f : ℕ → Space d → Spinor} {g : ℕ → Fin d.toNat → Space d → Spinor} {C : ℝ}
    (hf : ∀ n, H1 (whole d) (f n) (g n))
    (hsupp : ∀ n, ∀ᵐ x ∂volume, x ∉ B → f n x = 0)
    (hbnd : ∀ n, (∫ x, ‖f n x‖ ^ 2) ≤ C ∧ ∀ a, (∫ x, ‖g n a x‖ ^ 2) ≤ C) :
    ∃ (k : ℕ → ℕ) (u : Space d → Spinor), StrictMono k ∧ MemLp u 2 volume ∧
      StrongL2 volume (f ∘ k) u := by
  obtain ⟨R_ball, hBW⟩ := hB.isBounded.subset_ball (0 : Space d)
  let e := stdOrthonormalBasis ℝ Spinor
  have hsc (b) (n : ℕ) :=
    scalar_indicator_h1_and_bounds (hf n) (hsupp n) (hbnd n) (e.norm_eq_one b)
  have hdiag (I : Finset (Fin (Module.finrank ℝ Spinor))) :
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ b ∈ I, ∃ w : Space d → ℝ,
        MemLp w 2 volume ∧
        Tendsto (fun n => eLpNorm (scalarVal B (f (k n)) (e b) - w) 2 volume)
          atTop (𝓝 0) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ hb => by simp at hb⟩
    | @insert b I _ ih =>
      obtain ⟨k, hk, hold⟩ := ih
      obtain ⟨r, w, hr, hw, hlim⟩ := scalar_compact_support_subseq hB
        Metric.isOpen_ball Metric.isBounded_ball hBW
        (Real.sqrt_nonneg C) (Real.sqrt_nonneg ((d.toNat : ℝ) * C))
        (fun n => (hsc b (k n)).1) (fun n => (hsc b (k n)).2.1)
        (fun n => (hsc b (k n)).2.2.1) (fun n => (hsc b (k n)).2.2.2.1)
        (fun n => (hsc b (k n)).2.2.2.2)
      refine ⟨k ∘ r, hk.comp hr, fun b' hb' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact ⟨w, hw, hlim⟩
      · obtain ⟨w', hw', hlim'⟩ := hold b' hb'
        exact ⟨w', hw', hlim'.comp hr.tendsto_atTop⟩
  obtain ⟨k, hk, hcomp⟩ := hdiag Finset.univ
  choose w hw hlim using fun b => hcomp b (Finset.mem_univ b)
  let u : Space d → Spinor := fun x => ∑ b, w b x • e b
  have hw_smul (b) : MemLp (fun x => w b x • e b) 2 volume :=
    (hw b).of_le_mul (c := ‖e b‖) ((hw b).aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun x => by rw [norm_smul, mul_comm])
  have hu : MemLp u 2 volume := memLp_finsetSum Finset.univ fun b _ => hw_smul b
  refine ⟨k, u, hk, hu, ?_⟩
  unfold StrongL2
  have hsum_lim : Tendsto
      (fun n => ∑ b, eLpNorm (scalarVal B (f (k n)) (e b) - w b) 2 volume)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun b _ => hlim b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ => zero_le) fun n => ?_
  have hae : f (k n) - u =ᵐ[volume]
      fun x => ∑ b, (scalarVal B (f (k n)) (e b) x - w b x) • e b := by
    filter_upwards [(indicator_h1_of_zero_outside (hf (k n)) (hsupp (k n))).1] with x hx
    rw [Pi.sub_apply, hx]
    have hrepr := (e.sum_repr (B.indicator (f (k n)) x)).symm
    dsimp only [u, scalarVal]
    conv_lhs => rw [hrepr]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [OrthonormalBasis.repr_apply_apply, sub_smul]
  have hsum_fn :
      (fun x => ∑ b, (scalarVal B (f (k n)) (e b) x - w b x) • e b) =
        ∑ b : Fin (Module.finrank ℝ Spinor),
          fun x => (scalarVal B (f (k n)) (e b) x - w b x) • e b := by
    ext x
    simp
  change eLpNorm (f (k n) - u) 2 volume ≤ _
  rw [eLpNorm_congr_ae hae, hsum_fn]
  refine (eLpNorm_sum_le (ε' := Spinor) (p := 2) (by norm_num)).trans
    (Finset.sum_le_sum fun b _ => ?_)
  have hu_b : MemLp (scalarVal B (f (k n)) (e b)) 2 volume := by
    have h := (hsc b (k n)).1.1
    rwa [Measure.restrict_univ] at h
  have hmeas : AEStronglyMeasurable
      (fun x => (scalarVal B (f (k n)) (e b) x - w b x) • e b) volume :=
    ((hu_b.sub (hw b)).aestronglyMeasurable).smul aestronglyMeasurable_const
  refine eLpNorm_mono hmeas fun x => ?_
  rw [norm_smul, e.norm_eq_one b, mul_one, Pi.sub_apply]

/-! ### 5. Weak `L²` gradient extraction and limiting `H¹` weak identity -/

private lemma spinor_inner_toLp {d : Dim} {u v : Space d → Spinor}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ⟪hu.toLp u, hv.toLp v⟫_ℂ = ∫ x, ⟪u x, v x⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp [hx, hy]

private abbrev SpinorL2 (d : Dim) := ↥(Lp Spinor 2 (volume : Measure (Space d)))

private lemma exists_subseq_weakL2 {d : Dim} {G : ℕ → Space d → Spinor} {C : ℝ}
    (hG : ∀ n, MemLp (G n) 2 volume) (hb : ∀ n, (∫ x, ‖G n x‖ ^ 2) ≤ C) :
    ∃ (k : ℕ → ℕ) (v : Space d → Spinor), StrictMono k ∧ MemLp v 2 volume ∧
      WeakL2 volume (G ∘ k) v := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let φ : ℕ → WeakDual ℂ (SpinorL2 d) := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ (SpinorL2 d) ((hG n).toLp (G n)))
  have hball (n : ℕ) :
      φ n ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℂ (SpinorL2 d)) (Real.sqrt C) := by
    change WeakDual.toStrongDual (φ n) ∈ Metric.closedBall 0 (Real.sqrt C)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖WeakDual.toStrongDual (φ n)‖ = lpNorm (G n) 2 volume := by
      change ‖InnerProductSpace.toDual ℂ (SpinorL2 d) ((hG n).toLp (G n))‖ = _
      rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp, toReal_eLpNorm]
    rw [hnorm]
    exact lpNorm_le_sqrt_of_integral_sq_le (hG n) (hb n)
  obtain ⟨ψ, -, k, hk, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℂ (SpinorL2 d)
      (0 : StrongDual ℂ (SpinorL2 d)) (Real.sqrt C)) hball
  let vLp : SpinorL2 d := (InnerProductSpace.toDual ℂ (SpinorL2 d)).symm (WeakDual.toStrongDual ψ)
  let v : Space d → Spinor := vLp
  have hv : MemLp v 2 volume := Lp.memLp vLp
  refine ⟨k, v, hk, hv, fun g hg => ?_⟩
  let y : SpinorL2 d := hg.toLp g
  have heval : Tendsto (fun n => φ (k n) y) atTop (𝓝 (ψ y)) :=
    ((WeakDual.eval_continuous y).tendsto ψ).comp hlim
  have hstar := (continuous_star.tendsto (ψ y)).comp heval
  have hlhs (n : ℕ) : star (φ (k n) y) = ∫ x, ⟪g x, G (k n) x⟫_ℂ := by
    change (starRingEnd ℂ) ⟪(hG (k n)).toLp (G (k n)), y⟫_ℂ = _
    rw [inner_conj_symm, spinor_inner_toLp hg (hG (k n))]
  have hrhs : star (ψ y) = ∫ x, ⟪g x, v x⟫_ℂ := by
    change (starRingEnd ℂ) ((WeakDual.toStrongDual ψ) y) = _
    rw [← InnerProductSpace.toDual_symm_apply, inner_conj_symm]
    have hvEq : hv.toLp v = vLp := by
      apply Lp.ext
      exact hv.coeFn_toLp
    change ⟪y, vLp⟫_ℂ = _
    rw [← hvEq, spinor_inner_toLp hg hv]
  simpa only [Function.comp_def, hlhs, hrhs] using hstar

private lemma weakL2_of_strongL2 {d : Dim} {f : ℕ → Space d → Spinor} {u : Space d → Spinor}
    (hf : ∀ n, MemLp (f n) 2 volume) (hu : MemLp u 2 volume) (hs : StrongL2 volume f u) :
    WeakL2 volume f u := by
  intro g hg
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).mpr hs
  simpa only [spinor_inner_toLp hg hu, fun n => spinor_inner_toLp hg (hf n)] using
    (tendsto_const_nhds (x := hg.toLp g)).inner (𝕜 := ℂ) ht

private lemma inner_integral_real_smul {d : Dim} {w : Space d → Spinor} {η : Space d → ℝ}
    (hw : MemLp w 2 volume) (hηc : Continuous η) (hηk : HasCompactSupport η) (z : Spinor) :
    (∫ x, ⟪η x • z, w x⟫_ℂ) = ⟪z, ∫ x, η x • w x⟫_ℂ := by
  have hηLp : MemLp η 2 volume := hηc.memLp_of_hasCompactSupport hηk
  have hint : Integrable (fun x => η x • w x) volume := by
    refine (hηLp.norm.integrable_mul hw.norm).mono'
      (hηc.aestronglyMeasurable.smul hw.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp [norm_smul]
  rw [← integral_inner hint z]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]

private lemma weakPartial_limit {d : Dim} {v_dir : Space d}
    {f g : ℕ → Space d → Spinor} {u w : Space d → Spinor}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (hpart : ∀ n, WeakPartial v_dir (f n) (g n))
    (hfu : WeakL2 volume f u) (hgw : WeakL2 volume g w) :
    WeakPartial v_dir u w := by
  refine ⟨hu.locallyIntegrable (by norm_num), hw.locallyIntegrable (by norm_num),
    fun φ hφ hc => ?_⟩
  let ψ : Space d → ℝ := fun x => fderiv ℝ φ x v_dir
  have hψc : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψk : HasCompactSupport ψ := hc.fderiv_apply ℝ v_dir
  apply ext_inner_left ℂ
  intro z
  have hφz : MemLp (fun x => φ x • z) 2 volume :=
    (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  have hψz : MemLp (fun x => ψ x • z) 2 volume :=
    (hψc.smul continuous_const).memLp_of_hasCompactSupport hψk.smul_right
  have hlim_g := hgw (fun x => φ x • z) hφz
  simp_rw [inner_integral_real_smul hw hφ.continuous hc z,
    fun n => inner_integral_real_smul (hg n) hφ.continuous hc z] at hlim_g
  have hlim_f := (hfu (fun x => ψ x • z) hψz).neg
  simp_rw [inner_integral_real_smul hu hψc hψk z,
    fun n => inner_integral_real_smul (hf n) hψc hψk z, ← inner_neg_right] at hlim_f
  have heq (n : ℕ) : ⟪z, -(∫ x, ψ x • f n x)⟫_ℂ = ⟪z, ∫ x, φ x • g n x⟫_ℂ :=
    congrArg (fun y => ⟪z, y⟫_ℂ) ((hpart n).2.2 φ hφ hc).symm
  exact tendsto_nhds_unique hlim_g (hlim_f.congr heq)

theorem compact_rellich {d : Dim} {B : Set (Space d)} (hB : IsCompact B) :
    RellichOn (whole d) B := by
  intro f g C hf hsupp hbnd
  obtain ⟨k₁, u, hk₁, hu, hs₁⟩ := spinor_strongL2_subseq hB hf hsupp hbnd
  have hdiag_g (I : Finset (Fin d.toNat)) :
      ∃ k₂ : ℕ → ℕ, StrictMono k₂ ∧ ∀ a ∈ I, ∃ va : Space d → Spinor,
        MemLp va 2 volume ∧
        WeakL2 volume (fun n => g (k₁ (k₂ n)) a) va := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ ha => by simp at ha⟩
    | @insert a I _ ih =>
      obtain ⟨k₂, hk₂, hold⟩ := ih
      obtain ⟨r, va, hr, hva, hwa⟩ := exists_subseq_weakL2
        (fun n => ((hf (k₁ (k₂ n))).2 a).1) (fun n => (hbnd (k₁ (k₂ n))).2 a)
      refine ⟨k₂ ∘ r, hk₂.comp hr, fun a' ha' => ?_⟩
      rcases Finset.mem_insert.mp ha' with rfl | ha'
      · exact ⟨va, hva, hwa⟩
      · obtain ⟨va', hva', hwa'⟩ := hold a' ha'
        exact ⟨va', hva', fun ψ hψ => (hwa' ψ hψ).comp hr.tendsto_atTop⟩
  obtain ⟨k₂, hk₂, hg_all⟩ := hdiag_g Finset.univ
  choose v hv hw using fun a => hg_all a (Finset.mem_univ a)
  let k := k₁ ∘ k₂
  have hk : StrictMono k := hk₁.comp hk₂
  have hs : StrongL2 volume (f ∘ k) u := hs₁.comp hk₂.tendsto_atTop
  have hfu : WeakL2 volume (f ∘ k) u :=
    weakL2_of_strongL2 (fun n => (hf (k n)).1) hu hs
  have hH1 : H1 (whole d) u v :=
    ⟨hu, fun a => ⟨hv a, weakPartial_limit (fun n => (hf (k n)).1)
      (fun n => ((hf (k n)).2 a).1) hu (hv a)
      (fun n => ((hf (k n)).2 a).2) hfu (hw a)⟩⟩
  exact ⟨k, u, v, hk, hH1, hs, hw⟩

theorem cube_rellich (d : Dim) (M : ℝ) (_hM : 1 ≤ M) :
    RellichOn (whole d) (euclidCube d M) :=
  compact_rellich (isCompact_euclidCube d M)

end Pieces
end HubbardRegion
