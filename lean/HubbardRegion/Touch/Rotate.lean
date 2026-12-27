-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Cut

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

abbrev Rotation := Spinor ≃ₗᵢ[ℂ] Spinor

lemma basis_at {x : Spinor} (hx : ‖x‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℂ Spinor, b 0 = x := by
  have h : Orthonormal ℂ (({0} : Set (Fin 2)).domRestrict (fun _ => x)) := by
    refine ⟨fun _ => hx, fun i k hik => ?_⟩
    exact False.elim (hik (Subtype.ext (i.property.trans k.property.symm)))
  obtain ⟨b,hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b,hb 0 rfl⟩

lemma rotate_to {x y : Spinor} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ V : Rotation, V x = y := by
  obtain ⟨b,rfl⟩ := basis_at hx
  obtain ⟨b',rfl⟩ := basis_at hy
  exact ⟨b.equiv b' (Equiv.refl _),b.equiv_apply_basis b' (Equiv.refl _) 0⟩

def transform (L : Spinor →L[ℂ] Spinor) (F : Field d X j) : Field d X j where
  value i := L ∘ F.value i
  grad i a := L ∘ F.grad i a

lemma weak_map (L : Spinor →L[ℂ] Spinor) {f g : Space d → Spinor}
    (hw : WeakPartial v f g) : WeakPartial v (L ∘ f) (L ∘ g) := by
  have hh {u : Space d → Spinor} (hu : LocallyIntegrable u volume) :
      LocallyIntegrable (L ∘ u) volume := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    exact memLp_one_iff_integrable.mp (L.comp_memLp' (memLp_one_iff_integrable.mpr
      (hu.integrableOn_isCompact hK)))
  refine ⟨hh hw.1,hh hw.2.1,fun φ hφ hc => ?_⟩
  have hd := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hel := congrArg (L.restrictScalars ℝ) (hw.2.2 φ hφ hc)
  rw [map_neg,← (L.restrictScalars ℝ).integral_comp_comm
    (hw.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hc),
    ← (L.restrictScalars ℝ).integral_comp_comm
    (hw.1.integrable_smul_left_of_hasCompactSupport hd (hc.fderiv_apply ℝ v))] at hel
  simp only [map_smul] at hel
  exact hel

lemma transform_h1 (L : Spinor →L[ℂ] Spinor) (hf : SobolevTuple D F) :
    SobolevTuple D (transform L F) :=
  fun i => ⟨L.comp_memLp' (hf i).1,fun a => ⟨L.comp_memLp' ((hf i).2 a).1,
    weak_map L ((hf i).2 a).2⟩⟩

lemma weak_translate (t : Space d) {f g : Space d → Spinor}
    (h : WeakPartial v f g) : WeakPartial v (fun x => f (x+t)) (fun x => g (x+t)) := by
  have hl {u : Space d → Spinor} (hu : LocallyIntegrable u volume) :
      LocallyIntegrable (fun x => u (x + t)) volume := by
    apply (locallyIntegrable_map_homeomorph (Homeomorph.addRight t) (f := u)).mp
    rwa [show Measure.map (Homeomorph.addRight t) volume = volume from
      (measurePreserving_add_right volume t).map_eq]
  refine ⟨hl h.1,hl h.2.1,fun φ hφ hc => ?_⟩
  have hc' : HasCompactSupport (fun x => φ (x + -t)) := hc.comp_homeomorph (Homeomorph.addRight (-t))
  have he := h.2.2 (fun x => φ (x + -t)) (hφ.comp (contDiff_id.add contDiff_const)) hc'
  rw [← integral_add_right_eq_self (fun x => φ (x + -t) • g x) t,
      ← integral_add_right_eq_self (fun x =>
        fderiv ℝ (fun z => φ (z + -t)) x v • f x) t] at he
  simpa only [fderiv_comp_add_right, add_neg_cancel_right] using he

def plus (F G : Field d X j) : Field d X j where
  value i x := F.value i x + G.value i x
  grad i a x := F.grad i a x + G.grad i a x

lemma plus_h1 (hf : SobolevTuple D F) (hg : SobolevTuple D G) :
    SobolevTuple D (plus F G) :=
  fun i => ⟨(hf i).1.add (hg i).1,fun a => ⟨((hf i).2 a).1.add ((hg i).2 a).1,
    weak_add ((hf i).2 a).2 ((hg i).2 a).2⟩⟩

variable [AddCommGroup X]
def moved (F : Field d X j) (t : X) : Field d X j where
  value i x := F.value i (x+t)
  grad i a x := F.grad i a (x+t)

lemma moved_h1 [MeasurableAdd X] [D.vol.IsAddRightInvariant] (h : Additive D)
    (t : Space d) (hf : SobolevTuple D F) : SobolevTuple D (moved F (D.cover t)) := by
  have mp := measurePreserving_add_right D.vol (D.cover t)
  intro i
  refine ⟨(hf i).1.comp_measurePreserving mp,fun a =>
    ⟨((hf i).2 a).1.comp_measurePreserving mp,?_⟩⟩
  simpa only [moved,Function.comp_def,h _ _] using weak_translate t ((hf i).2 a).2

end Touch

end HubbardRegion
