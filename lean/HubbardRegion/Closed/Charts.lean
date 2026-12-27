-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact
public import HubbardRegion.Join

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Closure

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {U : Set (Space d)}
  {D : Geometry d X} {F : Field d X j}

/-- One chart, up to a null boundary, suffices for almost-everywhere claims. -/
def Chart (D : Geometry d X) (U : Set (Space d)) : Prop :=
  IsOpen U ∧ MeasurePreserving D.cover (volume.restrict U) D.vol

def lift (D : Geometry d X) (F : Field d X j) : Field d (Space d) j where
  value i := F.value i ∘ D.cover
  grad i a := F.grad i a ∘ D.cover

lemma chart_whole : Chart (whole d) Set.univ :=
  ⟨isOpen_univ, by simp only [whole, Measure.restrict_univ]; exact MeasurePreserving.id _⟩

def fundamental (d : Dim) (l : Period) : Set (Space d) :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun _ => Set.Ioo 0 (0 + l.val))

lemma chart_periodic (d : Dim) (l : Period) : Chart (periodic d l) (fundamental d l) := by
  let I : Set (Fin d.toNat → ℝ) := Set.univ.pi (fun _ => Set.Ioo 0 (0 + l.val))
  have ho : IsOpen I := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have h := (PiLp.volume_preserving_ofLp (Fin d.toNat)).restrict_preimage ho.measurableSet
  have hc : MeasurePreserving ((↑) : ℝ → AddCircle l.val)
      (volume.restrict (Set.Ioo 0 (0 + l.val))) volume := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact AddCircle.measurePreserving_mk _ _
  have hp := measurePreserving_pi _ _ (fun _ : Fin d.toNat => hc)
  have he : (volume : Measure (Fin d.toNat → ℝ)).restrict I =
      Measure.pi (fun _ : Fin d.toNat => volume.restrict (Set.Ioo 0 (0 + l.val))) :=
    Measure.restrict_pi_pi (fun _ => volume) _
  rw [he] at h
  exact ⟨ho.preimage (PiLp.continuous_ofLp 2 _), hp.comp h⟩

lemma lift_interior (hc : Chart D U) (hf : SobolevTuple D F) : InteriorH1 U (lift D F) := by
  intro i
  refine ⟨(hf i).1.comp_measurePreserving hc.2, fun a =>
    ⟨((hf i).2 a).1.comp_measurePreserving hc.2, ?_⟩⟩
  intro φ hφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hφ.2.2 h)), zero_smul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hφ.2.2 h))]; simp)]
  exact ((hf i).2 a).2.2.2 φ hφ.1 hφ.2.1

lemma chart_zero (hc : Chart D U) {f g : X → Spinor} (hf : MemLp f 2 D.vol)
    (hg : MemLp g 2 D.vol)
    (hz : ∀ᵐ x ∂volume.restrict U, f (D.cover x) = 0 → g (D.cover x) = 0) :
    ∀ᵐ x ∂D.vol, f x = 0 → g x = 0 := by
  have hv : NullMeasurableSet {x | f x = 0} D.vol :=
    hf.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton _)
  have hw : NullMeasurableSet {x | g x = 0} D.vol :=
    hg.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton _)
  have hn : NullMeasurableSet {x | ¬ (f x = 0 → g x = 0)} D.vol := by
    simp only [not_imp]
    exact hv.inter hw.compl
  rw [ae_iff, ← hc.2.map_eq, Measure.map_apply₀ hc.2.measurable.aemeasurable
    (by rw [hc.2.map_eq]; exact hn)]
  exact ae_iff.mp hz

end Closure

end HubbardRegion
