-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Join
public import HubbardRegion.Translate
public import HubbardRegion.Binding

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j k : ℕ} {F : Field d (Space d) j} {G : Field d (Space d) k}

/-- Additivity holds for closed disjoint supports even when the chosen
representatives take exceptional nonzero values away from the supports. -/
theorem join_energy (hf : Competitor (whole d) F) (hg : Competitor (whole d) G)
    (hc : phase F =ᵐ[volume] support (whole d) F)
    (hd : phase G =ᵐ[volume] support (whole d) G)
    (hdis : Disjoint (support (whole d) F) (support (whole d) G)) :
    Competitor (whole d) (join F G) ∧
    energy (whole d) (join F G) = energy (whole d) F + energy (whole d) G ∧
    support (whole d) (join F G) = support (whole d) F ∪ support (whole d) G := by
  let A := support (whole d) F
  let B := support (whole d) G
  have ha : IsClosed A := Measure.isClosed_support
  have hb : IsClosed B := Measure.isClosed_support
  have hzf := zero_off_closed hf.1 ha hc
  have hzg := zero_off_closed hg.1 hb hd
  have had : Admissible (whole d) (join F G) := by
    apply join_admissible hf.1 hg.1
    filter_upwards [hzf, hzg] with x hx hy
    by_cases hxA : x ∈ A
    · exact Or.inr (hy (Set.disjoint_left.mp hdis hxA))
    · exact Or.inl (hx hxA)
  have hu : phase (join F G) =ᵐ[volume] A ∪ B := by
    rw [join_phase]
    filter_upwards [hc, hd] with x hx hy
    exact propext (or_congr (Iff.of_eq hx) (Iff.of_eq hy))
  have hm : volume.restrict (phase (join F G)) =
      volume.restrict (phase F) + volume.restrict (phase G) := by
    rw [Measure.restrict_congr_set hu, Measure.restrict_congr_set hc,
      Measure.restrict_congr_set hd, Measure.restrict_union hdis hb.measurableSet]
  have hv : volume (phase (join F G)) = volume (phase F) + volume (phase G) := by
    simpa using congrArg (fun μ : Measure (Space d) => μ Set.univ) hm
  have ha₁ : kineticDensity (join F G) =ᵐ[volume.restrict (phase F)] kineticDensity F := by
    rw [Measure.restrict_congr_set hc]
    filter_upwards [ae_restrict_mem ha.measurableSet, ae_restrict_of_ae hzg] with x hx hz
    exact join_kinetic_left F G (hz (Set.disjoint_left.mp hdis hx))
  have hb₁ : kineticDensity (join F G) =ᵐ[volume.restrict (phase G)] kineticDensity G := by
    rw [Measure.restrict_congr_set hd]
    filter_upwards [ae_restrict_mem hb.measurableSet, ae_restrict_of_ae hzf] with x hx hz
    exact join_kinetic_right F G (hz (Set.disjoint_right.mp hdis hx))
  have ha₂ : Integrable (kineticDensity (join F G)) (volume.restrict (phase F)) :=
    Integrable.congr hf.2.2 ha₁.symm
  have hb₂ : Integrable (kineticDensity (join F G)) (volume.restrict (phase G)) :=
    Integrable.congr hg.2.2 hb₁.symm
  refine ⟨⟨had, ?_, ?_⟩, ?_, ?_⟩
  · exact hv.trans_ne (ENNReal.add_ne_top.mpr ⟨hf.2.1, hg.2.1⟩)
  · change Integrable _ (volume.restrict (phase (join F G)))
    rw [hm, integrable_add_measure]
    exact ⟨ha₂, hb₂⟩
  · simp only [energy, kinetic, whole, hm, hv]
    rw [integral_add_measure ha₂ hb₂, integral_congr_ae ha₁, integral_congr_ae hb₁,
      ENNReal.toReal_add (show volume (phase F) ≠ ⊤ from hf.2.1)
        (show volume (phase G) ≠ ⊤ from hg.2.1)]
    ring
  · exact (congrArg Measure.support hm).trans (Measure.support_add _ _)

end HubbardRegion
