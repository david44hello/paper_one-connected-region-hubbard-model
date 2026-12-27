-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Whole
public import HubbardRegion.Existence.Waves

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Density
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] {D : Geometry d X} {F : Field d X j} {U : Set (Space d)}

structure Domain (D : Geometry d X) (U : Set (Space d)) : Prop where
  chart : Chart D U
  inj : Set.InjOn D.cover U
  openMap : IsOpenMap D.cover
  locallyFinite : ∀ p r, D.vol (localBall D p r) < ⊤

lemma euclidean (d : Dim) : Domain (whole d) Set.univ := by
  refine ⟨chart_whole, Function.injective_id.injOn, fun s hs => by simpa [whole] using hs, ?_⟩
  intro p r
  rw [Slab.whole_ball]
  exact measure_ball_lt_top (μ := volume)

lemma flat (d : Dim) (l : Period) : Domain (periodic d l) (fundamental d l) := by
  refine ⟨chart_periodic d l, ?_, ?_, ?_⟩
  · intro x hx y hy he
    ext a
    have hx' : x a ∈ Set.Ioc 0 (0 + l.val) := Set.Ioo_subset_Ioc_self (hx a (Set.mem_univ a))
    have hy' : y a ∈ Set.Ioc 0 (0 + l.val) := Set.Ioo_subset_Ioc_self (hy a (Set.mem_univ a))
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx' hy').mp (congrFun he a)
  · have ho : IsOpenMap (Pi.map (fun _ : Fin d.toNat => ((↑) : ℝ → AddCircle l.val))) :=
      IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
        (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
    exact ho.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d.toNat => ℝ)).isOpenMap
  · intro p r
    exact (measure_mono (Set.subset_univ _)).trans_lt
      (by rw [volume_periodic]; finiteness)

lemma Domain.measurable (h : Domain D U) (p : Space d) (r : ℝ) :
    MeasurableSet (localBall D p r) := (h.openMap _ Metric.isOpen_ball).measurableSet

lemma Domain.on_ball (h : Domain D U) {A : Set X} (ha : NullMeasurableSet A D.vol)
    {p : Space d} {r : ℝ} (hr : Metric.ball p r ⊆ U) :
    D.vol (localBall D p r ∩ A) = volume (Metric.ball p r ∩ (D.cover ⁻¹' A ∩ U)) := by
  rw [← h.chart.2.measure_preimage ((h.measurable p r).nullMeasurableSet.inter ha),
    Measure.restrict_apply' h.chart.1.measurableSet]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨⟨y,hy,he⟩,ha'⟩,hx⟩
    exact ⟨h.inj (hr hy) hx he ▸ hy,ha',hx⟩
  · rintro ⟨hx,ha',hu⟩
    exact ⟨⟨⟨x,hx,rfl⟩,ha'⟩,hu⟩

def DensityZero (d : Dim) : Prop :=
  ∀ A : Set (Space d), NullMeasurableSet A volume → ∀ᵐ p ∂volume, p ∉ A →
    Tendsto (fun r : ℝ => (volume (Metric.ball p (2*r) ∩ A)).toReal / r ^ d.toNat)
      (𝓝[>] 0) (𝓝 0)

lemma ratio_zero (h : Domain D U) (hd : DensityZero d) {A : Set X}
    (ha : NullMeasurableSet A D.vol) :
    ∀ᵐ p ∂volume.restrict U, D.cover p ∉ A →
      Tendsto (fun r : ℝ => (D.vol (localBall D p (2*r) ∩ A)).toReal / r ^ d.toNat)
        (𝓝[>] 0) (𝓝 0) := by
  have hm : NullMeasurableSet (D.cover ⁻¹' A ∩ U) volume :=
    (nullMeasurableSet_restrict h.chart.1.measurableSet.nullMeasurableSet).mp
      (ha.preimage h.chart.2.quasiMeasurePreserving)
  filter_upwards [ae_restrict_mem h.chart.1.measurableSet, ae_restrict_of_ae (hd _ hm)]
    with p hp hx hnot
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp h.chart.1 p hp
  apply (hx (fun hu => hnot hu.1)).congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (half_pos hs))] with r hr
  have hsmall : Metric.ball p (2*r) ⊆ U :=
    (Metric.ball_subset_ball (show 2*r ≤ s by linarith)).trans hsub
  rw [h.on_ball ha hsmall]

end Density

end HubbardRegion
