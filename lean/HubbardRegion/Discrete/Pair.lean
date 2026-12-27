-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Average

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

variable [AddCommGroup X] [MeasurableAdd₂ X] [μ.IsAddRightInvariant] {K : Set X}

variable [SFinite μ]

omit [SFinite μ] in
lemma pair_shift_norm (hu : MemLp u 2 μ) (y : X) :
    (∫ x, ‖⟪u x,u (y+x)⟫_ℝ‖ ∂μ) ≤ 2 * lpNorm u 2 μ ^ 2 := by
  have hv := shift_mem hu y
  have hi := hu.integrable_norm_pow (p := 2) (by decide)
  have hj := hv.integrable_norm_pow (p := 2) (by decide)
  have he : (fun x => u (y+x)) = shift u y := funext fun x => by simp [shift,add_comm]
  simp_rw [show ∀ x, u (y+x) = shift u y x from fun x => congrFun he x]
  refine (integral_mono (intReal hu hv).norm (hi.add hj) (fun x => ?_)).trans ?_
  · refine (norm_inner_le_norm _ _).trans ?_
    change ‖u x‖ * ‖shift u y x‖ ≤ ‖u x‖^2 + ‖shift u y x‖^2
    nlinarith [sq_nonneg (‖u x‖ - ‖shift u y x‖)]
  simp only [Pi.add_apply]
  rw [integral_add hi hj, ← lp_square hu,← lp_square hv,shift_norm hu]
  exact le_of_eq (two_mul _).symm

lemma pair_shift_prod (hu : MemLp u 2 μ) (hm : Measurable u) (ht : μ B ≠ ⊤) :
    Integrable (fun z : X × X => ⟪u z.2,u (z.1+z.2)⟫_ℝ) ((μ.restrict B).prod μ) := by
  have : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact ht.lt_top⟩
  have hi : StronglyMeasurable (fun z : X × X => ⟪u z.2,u (z.1+z.2)⟫_ℝ) :=
    ((hm.comp measurable_snd).inner (𝕜 := ℝ) (hm.comp (measurable_fst.add measurable_snd))).stronglyMeasurable
  rw [integrable_prod_iff hi.aestronglyMeasurable]
  constructor
  · filter_upwards with y
    have hv := shift_mem hu y
    simpa only [shift,add_comm y] using intReal hu hv
  · refine (integrable_const (2 * lpNorm u 2 μ ^ 2)).mono'
      hi.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact pair_shift_norm hu y


omit [SFinite μ] in
lemma pair_lower (hu : MemLp u 2 μ) (y : X) :
    lpNorm u 2 μ * (lpNorm u 2 μ - shiftSize μ u y) ≤ (∫ x, ⟪u x,u (y+x)⟫_ℝ ∂μ) := by
  have hv := shift_mem hu y
  have hi := lp_pair hu (hu.sub hv)
  simp only [Pi.sub_apply,inner_sub_right,real_inner_self_eq_norm_sq] at hi
  rw [integral_sub (hu.integrable_norm_pow (p := 2) (by decide)) (intReal hu hv),
    ← lp_square hu,lpNorm_sub_comm] at hi
  simp_rw [show ∀ x, u (y+x) = shift u y x from fun x => by simp [shift,add_comm]]
  unfold shiftSize
  linarith only [hi]

omit [SFinite μ] in
lemma avg_mem (hu : MemLp u 2 μ) (hm : Measurable u) (ht : μ B ≠ ⊤)
    (hk : MeasurableSet K) (hf : μ K ≠ ⊤) : MemLp (K.indicator (avg μ B u)) 2 μ := by
  have : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact ht.lt_top⟩
  have hm' : StronglyMeasurable (avg μ B u) :=
    (hm.comp (measurable_snd.add measurable_fst)).stronglyMeasurable.integral_prod_right'
  refine (memLp_indicator_const 2 hk.nullMeasurableSet
    (μ.real B + lpNorm u 2 μ ^ 2) (.inr hf)).mono
      (hm'.indicator hk).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simp only [Set.indicator_of_mem hx]
    exact (avg_bound hu ht x).trans (le_abs_self _)
  simp [hx]

lemma avg_capture (hu : MemLp u 2 μ) (hm : Measurable u) (ht : μ B ≠ ⊤)
    (hb : MeasurableSet B) (hk : MeasurableSet K) (hf : μ K ≠ ⊤)
    (hs : ∀ x, x ∉ K → u x = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ y ∈ B, shiftSize μ u y ≤ ε) :
    μ.real B * (lpNorm u 2 μ - ε) ≤ lpNorm (K.indicator (avg μ B u)) 2 μ := by
  have : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact ht.lt_top⟩
  by_cases h0 : lpNorm u 2 μ = 0
  · rw [h0,zero_sub]
    exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (neg_nonpos.mpr hε)).trans lpNorm_nonneg
  have hprod := pair_shift_prod hu hm ht
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne lpNorm_nonneg (Ne.symm h0))
  refine le_trans ?_ (lp_pair hu (avg_mem hu hm ht hk hf))
  have he : (∫ x, ⟪u x,K.indicator (avg μ B u) x⟫_ℝ ∂μ) =
      ∫ y in B, ∫ x, ⟪u x,u (y+x)⟫_ℝ ∂μ ∂μ := by
    rw [integral_integral_swap hprod]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx,avg,integral_inner
        (show Integrable (fun y => u (y+x)) (μ.restrict B) from
          ((shift_mem hu x).restrict B |>.integrable (by norm_num)))]
    simp [hs x hx]
  rw [he,mul_left_comm,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrable_const _) hprod.integral_prod_left ?_
  filter_upwards [ae_restrict_mem hb] with y hy
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hd y hy) _) lpNorm_nonneg).trans
    (pair_lower hu y)

end Discrete
end HubbardRegion
