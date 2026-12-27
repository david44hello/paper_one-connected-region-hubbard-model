-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regions

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Mixture
open MeasurableSpace TopologicalSpace

private lemma coordinates (X : Type) [m : MeasurableSpace X] [CountablyGenerated X] :
    ∃ (c : ProbabilityMeasure X → Finset ℕ → ℝ≥0∞), Measurable c ∧ Function.Injective c := by
  let A := fun S : Finset ℕ => ⋂ i ∈ S, natGeneratingSequence X i
  have hm (S) : MeasurableSet (A S) :=
    Finset.measurableSet_biInter _ fun _ _ => measurableSet_natGeneratingSequence _
  have hg : m = MeasurableSpace.generateFrom (Set.range A) := by
    refine le_antisymm ?_ (generateFrom_le (by rintro _ ⟨S,rfl⟩; exact hm S))
    have he := generateFrom_natGeneratingSequence X
    exact he.symm.le.trans (generateFrom_mono (by
      rintro _ ⟨i,rfl⟩
      exact ⟨{i},by simp [A]⟩))
  have hpi : IsPiSystem (Set.range A) := by
    rintro _ ⟨S,rfl⟩ _ ⟨T,rfl⟩ _
    refine ⟨S ∪ T,?_⟩
    ext x
    simp [A,or_imp,forall_and]
  let c := fun P : ProbabilityMeasure X => fun S => (P : Measure X) (A S)
  refine ⟨c,Measurable.of_eval fun S => (Measure.measurable_coe (hm S)).comp measurable_subtype_coe,?_⟩
  intro P Q h
  refine Subtype.ext (ext_of_generate_finite (μ := (P : Measure X)) (ν := (Q : Measure X)) _ hg hpi ?_ (by simp))
  rintro _ ⟨S,rfl⟩
  exact congrFun h S

lemma probability_borel (X : Type) [m : MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] : BorelSpace (ProbabilityMeasure X) := by
  let Y := ProbabilityMeasure X
  let e := (inferInstance : MeasurableSpace Y)
  let b := borel Y
  have he : @Measurable Y Y b e id := by
    have ht : @Measurable Y (Measure X) b _ (fun P => (P : Measure X)) := by
      let : MeasurableSpace Y := b
      have : @BorelSpace Y _ b := ⟨rfl⟩
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        (BorelSpace.measurable_eq (α := X)) isPiSystem_isOpen ?_
      intro U hu
      apply LowerSemicontinuous.measurable
      exact lowerSemicontinuous_iff_le_liminf.mpr fun P =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μ := P)
          (μs := id) tendsto_id hu
    exact ht.subtype_mk (p := fun P => IsProbabilityMeasure P) (h := fun P => P.2)
  obtain ⟨c,hc,hci⟩ := coordinates X
  have hj : @Measurable Y (Finset ℕ → ℝ≥0∞) b _ c := hc.comp he
  have hem : @MeasurableEmbedding Y (Finset ℕ → ℝ≥0∞) b _ c := by
    let : MeasurableSpace Y := b
    have : @BorelSpace Y _ b := ⟨rfl⟩
    let _ := TopologicalSpace.metrizableSpaceMetric Y
    have : PolishSpace Y := {}
    exact hj.measurableEmbedding hci
  have hi : @Measurable Y Y e b id := hem.measurable_comp_iff.mp hc
  have heq : e = b := le_antisymm (fun _ hs => he hs) (fun _ hs => hi hs)
  exact @BorelSpace.mk Y _ e heq

lemma points_borel (d : Dim) (l : Period) (j : ℕ) : BorelSpace (Points d l j) := by
  let : BorelSpace (Torus d l) := by infer_instance
  exact Pi.borelSpace (X := fun _ : Fin j => Torus d l)

lemma law_borel (d : Dim) (l : Period) (j : ℕ) : BorelSpace (Law d l j) := by
  have := points_borel d l j
  exact probability_borel (Points d l j)

end Mixture

end HubbardRegion
