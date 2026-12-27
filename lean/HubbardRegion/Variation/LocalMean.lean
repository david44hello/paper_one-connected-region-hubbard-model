-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.MeanWhole
public import HubbardRegion.Contact.Subsolution
public import HubbardRegion.Contact.Weak

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Radial
open Variation Growth Contact Closure
variable {d : Dim} {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] {D : Geometry d X} [IsLocallyFiniteMeasure D.vol]
  {u : X → ℝ} {du : Fin d.toNat → X → ℝ} {s r R Λ : ℝ}

lemma support_tst {y : Space d} (hs : 0 < s) (hr : s < R) :
    InteriorTest (Metric.ball y R) (tst y s) := by
  refine ⟨tst_smooth _ _,tst_compact _ hs,?_⟩
  refine Set.Subset.trans (b := Metric.closedBall y s) (closure_minimal ?_ Metric.isClosed_closedBall)
    (Metric.closedBall_subset_ball hr)
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact le_of_not_gt fun h => hx (expNegInvGlue.zero_of_nonpos (arg_nonpos hs h.le))

lemma at_origin (hd : Atlas D R) (hu : RealSobolev D u du) (hw : WeakBound D u du Λ)
    (hul : LocallyIntegrable (u ∘ D.cover) volume) (hs : 0 < s) (hr : s < R) :
    -(∫ x, lap 0 s x * u (D.cover x)) ≤ Λ * ∫ x, tst 0 s x * u (D.cover x) := by
  obtain ⟨U,hU,hsub⟩ := hd.around 0
  have ht := support_tst (y := (0 : Space d)) hs hr
  obtain ⟨ψ,dψ,hψ,hc,hl,he,hpos⟩ := descend_test hd hU le_rfl hsub ht
  have hh := hw ψ dψ hψ hc (hpos (fun _ => expNegInvGlue.nonneg _)) hl
  have hz (x) (hx : x ∉ U) : x ∉ tsupport (tst (0 : Space d) s) :=
    fun hy => hx (hsub (ht.2.2 hy))
  have hψeq : (∫ x, ψ x * u x ∂D.vol) = (∫ x, tst 0 s x * u (D.cover x)) :=
    transport hU.chart (hψ.1.integrable_mul hu.1).aestronglyMeasurable
      (fun x hx => by rw [Pi.mul_apply,(he x hx).1])
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (hz x hx),zero_mul])
  rw [hψeq] at hh
  refine le_trans (le_of_eq ?_) hh
  have h₁ (a) : (∫ x, dψ a x * du a x ∂D.vol) = -(∫ x, ddtst 0 s a x * u (D.cover x)) := by
    have h₂ := (hu.2 a).2 _ (dtst_smooth 0 s a) (dtst_compact 0 hs a)
    simp_rw [fderiv_dtst] at h₂
    rw [← h₂]
    apply transport hU.chart ((hψ.2 a).1.integrable_mul (hu.2 a).1).aestronglyMeasurable
    · intro x hx
      rw [Pi.mul_apply,(he x hx).2,fderiv_tst]
    · intro x hx
      rw [← fderiv_tst,fderiv_of_notMem_tsupport ℝ (hz x hx),zero_apply,zero_mul]
  unfold gradPair
  have hi (a) : Integrable (fun x => dψ a x * du a x) D.vol := (hψ.2 a).1.integrable_mul (hu.2 a).1
  rw [integral_finsetSum _ (fun a _ => hi a)]
  simp_rw [h₁,Finset.sum_neg_distrib]
  have hj (a) : Integrable (fun x => ddtst 0 s a x * u (D.cover x)) volume :=
    prod_integrable hul (ddtst_cont 0 s a) (ddtst_compact 0 hs a)
  rw [← integral_finsetSum _ (fun a _ => hj a)]
  simp only [← Finset.sum_mul,sum_ddtst]

lemma on_cover (hd : Atlas D R) (hu : RealSobolev D u du) (hw : WeakBound D u du Λ)
    (hul : LocallyIntegrable (u ∘ D.cover) volume) (y : Space d) (hs : 0 < s) (hr : s < R) :
    -(∫ x, lap y s x * u (D.cover x)) ≤ Λ * ∫ x, tst y s x * u (D.cover x) := by
  have hl : LocallyIntegrable (u ∘ (center D y).cover) volume := by
    apply (locallyIntegrable_map_homeomorph (Homeomorph.addRight y) (f := u ∘ D.cover)).mp
    rwa [show Measure.map (Homeomorph.addRight y) volume = volume from
      (measurePreserving_add_right volume y).map_eq]
  let : IsLocallyFiniteMeasure (center D y).vol := ‹IsLocallyFiniteMeasure D.vol›
  have hh := at_origin (recenter_atlas hd y) (recenter_real hu y) (centered_bound hw y) hl hs hr
  rw [← integral_add_right_eq_self (fun x => lap y s x * u (D.cover x)) y,
    ← integral_add_right_eq_self (fun x => tst y s x * u (D.cover x)) y]
  simpa only [lap,arg,tst,center,sub_zero,add_sub_cancel_right] using hh

end Radial

end HubbardRegion
