-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

/-- Translate a competitor by minus t on the full space. -/
def shift (F : Field d (Space d) j) (t : Space d) : Field d (Space d) j where
  value i x := F.value i (x + t)
  grad i a x := F.grad i a (x + t)

lemma shift_h1 {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (h : H1 (whole d) f g) (t : Space d) :
    H1 (whole d) (fun x => f (x+t)) (fun a x => g a (x+t)) := by
  have mp := measurePreserving_add_right (volume : Measure (Space d)) t
  have hf := h.1.comp_measurePreserving mp
  refine ⟨hf, fun a => ?_⟩
  have hg := (h.2 a).1.comp_measurePreserving mp
  refine ⟨hg, hf.locallyIntegrable (by norm_num), hg.locallyIntegrable (by norm_num), ?_⟩
  intro φ hφ hc
  have hw : WeakPartial (axis (d := d) a) f (g a) := (h.2 a).2
  have hc' : HasCompactSupport (fun x => φ (x + -t)) := hc.comp_homeomorph (Homeomorph.addRight (-t))
  have he := hw.2.2 (fun x => φ (x + -t)) (hφ.comp (contDiff_id.add contDiff_const)) hc'
  rw [← integral_add_right_eq_self (fun x => φ (x + -t) • g a x) t,
      ← integral_add_right_eq_self (fun x =>
        fderiv ℝ (fun z => φ (z + -t)) x (axis (d := d) a) • f x) t] at he
  simpa only [Function.comp_apply, whole, id_eq, fderiv_comp_add_right, add_neg_cancel_right] using he

lemma shift_admissible {F : Field d (Space d) j} (h : Admissible (whole d) F) (t : Space d) :
    Admissible (whole d) (shift F t) := by
  refine ⟨fun i => shift_h1 (h.1 i) t, ?_, ?_⟩
  · rw [← h.2.1]
    ext i k
    exact integral_add_right_eq_self (μ := volume)
      (fun x => ⟪F.value i x, F.value k x⟫_ℂ) t
  · exact (measurePreserving_add_right (volume : Measure (Space d)) t).quasiMeasurePreserving.ae h.2.2

lemma shift_minimizes {F : Field d (Space d) j} (hf : Minimizes (whole d) F)
    (he : phase F =ᵐ[volume] support (whole d) F) (t : Space d) :
    Minimizes (whole d) (shift F t) := by
  let A := support (whole d) F
  let τ := fun x : Space d => x + t
  have mp := measurePreserving_add_right (volume : Measure (Space d)) t
  have emb : MeasurableEmbedding τ := (Homeomorph.addRight t).measurableEmbedding
  have ha : MeasurableSet A := Measure.isClosed_support.measurableSet
  have mp' : MeasurePreserving τ (volume.restrict (phase (shift F t))) (volume.restrict (phase F)) := by
    have he' : phase (shift F t) =ᵐ[volume] τ ⁻¹' A := mp.quasiMeasurePreserving.ae he
    rw [Measure.restrict_congr_set he', Measure.restrict_congr_set he]
    exact mp.restrict_preimage ha
  have hvol : (whole d).vol (phase (shift F t)) = (whole d).vol (phase F) :=
    measure_preimage_add_right volume t (phase F)
  have hq : kinetic (whole d) (shift F t) = kinetic (whole d) F :=
    mp'.integral_comp emb (kineticDensity F)
  refine ⟨⟨shift_admissible hf.1.1 t, hvol.trans_ne hf.1.2.1, ?_⟩, ?_⟩
  · exact (mp'.integrable_comp_emb emb).mpr hf.1.2.2
  · rw [← hf.2, energy, energy, hq, hvol]

lemma shift_support_subset {F : Field d (Space d) j}
    (he : phase F =ᵐ[volume] support (whole d) F) (t : Space d) :
    support (whole d) (shift F t) ⊆ (fun x => x + t) ⁻¹' support (whole d) F := by
  have hc : IsClosed (support (whole d) F) := Measure.isClosed_support
  have he' : phase (shift F t) =ᵐ[volume] (fun x => x + t) ⁻¹' support (whole d) F :=
    (measurePreserving_add_right (volume : Measure (Space d)) t).quasiMeasurePreserving.ae he
  unfold support
  change (volume.restrict (phase (shift F t))).support ⊆ _
  rw [Measure.restrict_congr_set he']
  have ht := hc.preimage (continuous_id.add (continuous_const (y := t)))
  exact Measure.support_subset_of_isClosed ht (ae_restrict_mem ht.measurableSet)

end HubbardRegion
