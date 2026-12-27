-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Unroll
public import HubbardRegion.Size.Fold

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

variable {l : Period} {s : Sample} {ρ : Operators d s} {C W : ℝ}

open Closure
variable {U : Set (Space d)} {T : Field d (Torus d l) j}

lemma copy_density {x : Space d} (h : copyAt F T x) :
    density F x = density T ((periodic d l).cover x) := by simp [density,h.1]

lemma copy_kinetic {x : Space d} (h : copyAt F T x) :
    kineticDensity F x = kineticDensity T ((periodic d l).cover x) := by
  simp [kineticDensity,project,copy_density h,h.1,h.2]

lemma transport (hU : Density.Domain (periodic d l) U)
    (hF : SobolevTuple (whole d) F) (hT : Competitor (periodic d l) T)
    (hc : ∀ᵐ x ∂volume.restrict U, copyAt F T x)
    (hz : ∀ x ∉ U, (∀ i, F.value i x = 0) ∧ (∀ i a, F.grad i a x = 0)) :
    Competitor (whole d) F ∧ energy (whole d) F = energy (periodic d l) T ∧
      volume (phase F) = (periodic d l).vol (phase T) := by
  have hp := hU.chart.2
  have hv : volume (phase F) = (periodic d l).vol (phase T) := by
    have hsub : phase F ⊆ U := fun x hx => Classical.byContradiction fun hn =>
      (show ¬ 0 < density F x by simp [density,(hz x hn).1]) hx
    have he : phase F =ᵐ[volume.restrict U] (periodic d l).cover ⁻¹' phase T :=
      hc.mono fun x hx => propext (show 0 < density F x ↔ 0 < density T ((periodic d l).cover x) by
        rw [copy_density hx])
    rw [← hp.measure_preimage (Ortho.phase_nullMeasurable hT.1.1),← measure_congr he,
      Measure.restrict_apply' hU.chart.1.measurableSet,Set.inter_eq_self_of_subset_left hsub]
  have integrate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space d → E}
      {g : Torus d l → E} (hi : Integrable g (periodic d l).vol)
      (he : ∀ᵐ x ∂volume.restrict U, f x = g ((periodic d l).cover x))
      (h0 : ∀ x ∉ U, f x = 0) :
      (∫ x, f x) = ∫ y, g y ∂(periodic d l).vol := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,integral_congr_ae he]
    conv_rhs => rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)).symm
  refine ⟨Ortho.competitor_iff.mpr ⟨⟨hF,?_,?_⟩,hv.trans_ne hT.2.1⟩,?_,hv⟩
  · rw [← hT.1.2.1]
    ext i k
    exact integrate (f := fun x => ⟪F.value i x,F.value k x⟫_ℂ)
      (Ortho.pairing (hT.1.1 i).1 (hT.1.1 k).1) (hc.mono fun x hx => by simp [hx.1])
      (fun x hx => by simp [(hz x hx).1])
  · have hh : ∀ᵐ x ∂volume.restrict U, ∃ w : Spinor, ∀ i, ∃ z : ℂ, F.value i x = z • w := by
      filter_upwards [hc,hp.quasiMeasurePreserving.ae hT.1.2.2] with x hx h
      simpa only [hx.1] using h
    rw [ae_restrict_iff' hU.chart.1.measurableSet] at hh
    filter_upwards [hh] with x hx
    by_cases h : x ∈ U
    · exact hx h
    exact ⟨0,fun i => ⟨0,by simp [(hz x h).1]⟩⟩
  have he := integrate (f := kineticDensity F) (Ortho.integrable_cost hT.1.1)
    (hc.mono fun _ hx => copy_kinetic hx) (fun x hx =>
      by simp [kineticDensity,(hz x hx).2,project])
  rw [energy,energy,Direct.kinetic_eq Closure.chart_whole hF,Direct.kinetic_eq hU.chart hT.1.1]
  change (∫ x, kineticDensity F x) + exchangeDensity d.toNat * (volume (phase F)).toReal = _
  rw [he,hv]

end Size

end HubbardRegion
