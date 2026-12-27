-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Center

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

variable [TopologicalSpace X] [OpensMeasurableSpace X] {c : ℝ}

lemma chart_bound (hd : Density.Domain D U) (hs : Metric.ball 0 r ⊆ U)
    (hu : AEMeasurable u D.vol)
    (h : ∀ᵐ x ∂volume.restrict (Metric.ball 0 r), u (D.cover x) ≤ c) :
    ∀ᵐ x ∂D.vol.restrict (localBall D 0 r), u x ≤ c := by
  have hn : NullMeasurableSet {x | ¬ u x ≤ c} D.vol := by
    simpa only [Set.preimage,Set.mem_Iic,Set.compl_ofPred] using
      (hu.nullMeasurableSet_preimage (measurableSet_Iic (a := c))).compl
  rw [ae_iff,Measure.restrict_apply' (hd.measurable _ _),Set.inter_comm,hd.on_ball hn hs]
  rw [ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h
  refine measure_mono_null ?_ h
  exact fun _ hx => ⟨hx.2.1,hx.1⟩

lemma nonzero (hd : Density.Domain D U) (hs : Metric.ball 0 r ⊆ U)
    (hu : AEMeasurable (magnitude F) D.vol) (hp : D.cover 0 ∈ support D F)
    (hr : 0 < r)
    (hg : (∀ᵐ x ∂D.vol.restrict (localBall D 0 r), magnitude F x ≤ c*r) →
      ∀ᵐ x ∂D.vol.restrict (localBall D 0 (r/2)), magnitude F x = 0)
    {a : ℝ} (ha : a < c*r) :
    ∃ᵐ x ∂volume.restrict (Metric.ball 0 r), a < magnitude F (D.cover x) := by
  intro hn
  have hl := chart_bound hd hs hu (hn.mono fun _ hx => (le_of_not_gt hx).trans ha.le)
  have hz := hg hl
  have hB : localBall D 0 (r/2) ∈ 𝓝 (D.cover 0) :=
    (hd.openMap _ Metric.isOpen_ball).mem_nhds
      (Set.mem_image_of_mem _ (Metric.mem_ball_self (half_pos hr)))
  have hk := (Measure.mem_support_iff_forall _).mp hp _ hB
  rw [Measure.restrict_apply (hd.measurable _ _)] at hk
  have hh : ∀ᵐ x ∂D.vol, x ∉ localBall D 0 (r/2) ∩ phase F := by
    filter_upwards [(ae_restrict_iff' (hd.measurable _ _)).mp hz] with x hx hx'
    exact (Real.sqrt_pos.mpr (show 0 < density F x from hx'.2)).ne' (hx hx'.1)
  exact hk.ne' (by simpa using! ae_iff.mp hh)

lemma exterior_zero [HereditarilyLindelofSpace X] (hc : Chart D U) (hs : Metric.ball 0 r ⊆ U)
    {ν : Space d} {ρ : ℝ} (hdis : Disjoint (localBall D (ρ • ν) ρ) (support D F)) :
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 r ∩ Metric.ball (ρ • ν) ρ),
      magnitude F (D.cover x) = 0 := by
  have hm : MeasurableSet (support D F) := Measure.isClosed_support.measurableSet
  have h₁ : ∀ᵐ x ∂D.vol, x ∈ phase F → x ∈ support D F :=
    (ae_restrict_iff hm).mp Measure.support_mem_ae
  have h₂ := ae_restrict_of_ae_restrict_of_subset
    (s := Metric.ball 0 r ∩ Metric.ball (ρ • ν) ρ)
    (Set.Subset.trans Set.inter_subset_left hs) (hc.2.quasiMeasurePreserving.ae h₁)
  filter_upwards [h₂,ae_restrict_mem (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet]
    with x hx hb
  have hn : D.cover x ∉ phase F :=
    fun hy => Set.disjoint_left.mp hdis ⟨x,hb.2,rfl⟩ (hx hy)
  simp [magnitude,density,zero_off_phase F hn]

end Contact

end HubbardRegion
