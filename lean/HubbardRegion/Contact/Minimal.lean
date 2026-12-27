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

lemma local_add {f : Space d → Spinor} (hf : LocallyIntegrable f volume) (p : Space d) :
    LocallyIntegrable (fun x => f (x+p)) volume := by
  apply (locallyIntegrable_map_homeomorph (Homeomorph.addRight p)).mp
  have hmap : Measure.map (Homeomorph.addRight p) volume = volume :=
    (measurePreserving_add_right volume p).map_eq
  rwa [hmap]

lemma center_sobolev (hf : SobolevTuple D F) (p : Space d) :
    SobolevTuple (center D p) F := by
  intro i
  refine ⟨(hf i).1,fun k => ⟨((hf i).2 k).1,?_⟩⟩
  have hw := ((hf i).2 k).2
  refine ⟨local_add hw.1 p,local_add hw.2.1 p,?_⟩
  intro φ hφ hc
  have hc' : HasCompactSupport (fun x => φ (x + -p)) :=
    hc.comp_homeomorph (Homeomorph.addRight (-p))
  have he := hw.2.2 (fun x => φ (x + -p)) (hφ.comp (contDiff_id.add contDiff_const)) hc'
  rw [← integral_add_right_eq_self (fun x => φ (x + -p) • (F.grad i k ∘ D.cover) x) p,
    ← integral_add_right_eq_self (fun x => fderiv ℝ (fun z => φ (z + -p)) x
      (axis (d := d) k) • (F.value i ∘ D.cover) x) p] at he
  simpa only [center,fderiv_comp_add_right,Function.comp_apply,add_neg_cancel_right] using he

lemma center_competitor (hf : Competitor D F) (p : Space d) : Competitor (center D p) F :=
  ⟨⟨center_sobolev hf.1.1 p,hf.1.2⟩,hf.2⟩

lemma center_minimal {Λ : ℝ} (hf : MinimalInside D F Λ) (p : Space d) :
    MinimalInside (center D p) F Λ := by
  refine ⟨center_competitor hf.1 p,hf.2.1,fun G hg hs => hf.2.2 G ?_ hs⟩
  have hh := center_competitor hg (-p)
  rwa [show center (center D p) (-p) = D by simp [center]] at hh

end Contact

end HubbardRegion
