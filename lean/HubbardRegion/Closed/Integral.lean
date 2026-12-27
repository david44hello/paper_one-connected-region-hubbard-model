-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Closed.Quadratic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Closure
open Ortho

variable {d : Dim} {j : ℕ} {X : Type}
variable [MeasurableSpace X] {μ : Measure X} {F G : Field d X j}
  {u v : X → Spinor}

structure Square (μ : Measure X) (G : Field d X j) : Prop where
  val : ∀ i, MemLp (G.value i) 2 μ
  grad : ∀ i a, MemLp (G.grad i a) 2 μ

lemma Square.phase (h : Square μ G) : NullMeasurableSet (HubbardRegion.phase G) μ := by
  have hm : AEMeasurable (density G) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (h.val i).aestronglyMeasurable.aemeasurable.norm.pow_const 2
  exact hm.nullMeasurableSet_preimage measurableSet_Ioi

lemma Square.projected (h : Square μ G) (hu : MemLp u 2 μ) :
    MemLp (fun x => project G x (u x)) 2 μ := by
  refine hu.mono ?_ (Eventually.of_forall fun x => project_contraction G x (u x))
  have hd : AEMeasurable (density G) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (h.val i).aestronglyMeasurable.aemeasurable.norm.pow_const 2
  have hm : AEMeasurable (fun x => ((density G x : ℂ))⁻¹) μ :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hd).inv
  refine hm.aestronglyMeasurable.smul ?_
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    ((h.val i).aestronglyMeasurable.inner (𝕜 := ℂ) hu.aestronglyMeasurable).smul
      (h.val i).aestronglyMeasurable

lemma Square.integrableQ (h : Square μ G) (hu : MemLp u 2 μ) :
    Integrable (fun x => Q G x (u x)) μ := by
  have hp := h.projected hu
  exact (hp.integrable_norm_pow (p := 2) (by decide)).add
    (((hu.sub hp).integrable_norm_pow (p := 2) (by decide)).const_mul (alpha d))

lemma Square.energy (h : Square μ G) : Integrable (kineticDensity G) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    h.integrableQ (h.grad i a)

lemma Square.z (h : Square μ G) (hu : MemLp u 2 μ) :
    MemLp (fun x => Z G x (u x)) 2 μ :=
  (h.projected hu).sub ((hu.sub (h.projected hu)).const_smul (alpha d))

lemma Square.test (h : Square μ G) (hu : MemLp u 2 μ) :
    MemLp (fun x => testVec G x (u x)) 2 μ :=
  (h.projected (h.z hu)).add ((hu.sub (h.projected hu)).const_smul (alpha d))

def majorant (G : Field d X j) (x : X) (u : Spinor) : ℝ :=
  4 * ‖Z G x u‖ ^ 2 / (alpha d / 4) + 4 * (‖Z G x u‖ * ‖u‖)

omit [MeasurableSpace X] in
lemma penalty_le (F G : Field d X j) (x : X) (w : Spinor) :
    ‖penalty F G x w‖ ≤ majorant G x w := by
  have ha := alpha_pos d
  have hs : ‖shift F G x w‖ ≤ 2 * ‖Z G x w‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (project_contraction G _ _) (project_contraction F _ _))
  unfold penalty majorant
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2]
  · linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg w)]

lemma Square.major (h : Square μ G) (hu : MemLp u 2 μ) :
    Integrable (fun x => majorant G x (u x)) μ := by
  have hz := h.z hu
  exact (((hz.integrable_norm_pow (p := 2) (by decide)).const_mul 4).div_const _).add
    ((hz.norm.integrable_mul hu.norm).const_mul 4)

lemma Square.error (hf : Square μ F) (hg : Square μ G) (hu : MemLp u 2 μ) :
    Integrable (fun x => penalty F G x (u x)) μ := by
  have hz := hg.z hu
  have hw : MemLp (fun x => shift F G x (u x)) 2 μ :=
    (hg.projected hz).sub (hf.projected hz)
  exact ((hw.integrable_norm_pow (p := 2) (by decide)).div_const _).add
    ((hw.norm.const_mul 2).integrable_mul hu.norm)

lemma intInner (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪u x, v x⟫_ℂ) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v)).congr
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp only [hx, hy]

lemma intReal (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪u x, v x⟫_ℝ) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp only [hx, hy]

lemma weak_real {f : ℕ → X → Spinor} (hf : ∀ n, MemLp (f n) 2 μ)
    (hu : MemLp u 2 μ) (hw : WeakL2 μ f u) (hv : MemLp v 2 μ)
    {B : Set X} (hb : NullMeasurableSet B μ) :
    Tendsto (fun n => ∫ x in B, ⟪v x, f n x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x in B, ⟪v x, u x⟫_ℝ ∂μ)) := by
  have he (g : X → Spinor) (hg : MemLp g 2 μ) :
      (∫ x in B, ⟪v x, g x⟫_ℝ ∂μ) =
        RCLike.re (∫ x, ⟪B.indicator v x, g x⟫_ℂ ∂μ) := by
    rw [← integral_re (intInner (hv.indicator hb) hg), ← integral_indicator₀ hb]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ B <;> simp [hx, inner_re]
  simp_rw [he _ hu, fun n => he _ (hf n)]
  exact (RCLike.continuous_re (K := ℂ)).continuousAt.tendsto.comp (hw _ (hv.indicator hb))

end Closure

end HubbardRegion
