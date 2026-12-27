-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Fast

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

def patch (F : Field d X j) (t : ℝ) := {x | 1/4 < score (t,values F x)}

def texture (F : Field d X j) (x : X) := polar (values F x)

def projected (F : Field d X j) (t : ℝ) : Field d X j where
  value i x := retract (t,values F x) i
  grad i a x := fderiv ℝ retract (t,values F x) (0,direction F a x) i

omit [MeasurableSpace X] in
lemma not_origin (v : Fibre j) {t : ℝ} (ht : 0 < t) : (t,v) ≠ (0 : Cone j) :=
  fun h => ht.ne' (congrArg Prod.fst h)

omit [MeasurableSpace X] in
lemma patch_unit {t : ℝ} {x : X} (hx : x ∈ patch F t) : ‖texture F x‖ = 1 :=
  polar_unit (moment_ne (p := (t,values F x)) hx)

omit [MeasurableSpace X] in
lemma patch_fixed {t : ℝ} {x : X} (hx : x ∈ patch F t) (i : Fin j) :
    pauliProject (texture F x) ((projected F t).value i x) = (projected F t).value i x := by
  change pauliProject (texture F x) (weight (t,values F x) •
    pauliProject (texture F x) (F.value i x)) = _
  rw [proj_real, proj_idem _ (patch_unit hx)]
  rfl

variable [TopologicalSpace X]

lemma values_smooth (hf : ClassicalField D F) :
    ContDiff ℝ ∞ (values F ∘ D.cover) := contDiff_pi.mpr fun i => (hf i).1

lemma texture_smooth (hf : ClassicalField D F) (t : ℝ) :
    ContDiffOn ℝ ∞ (texture F ∘ D.cover) (D.cover ⁻¹' patch F t) := by
  intro x hx
  have hr := moment_ne (p := (t,values F (D.cover x))) hx
  exact ((polar_smooth hr).comp x (values_smooth hf).contDiffAt).contDiffWithinAt

lemma projected_lift {t : ℝ} (ht : 0 < t) (hf : ClassicalField D F) (i : Fin j) :
    ContDiff ℝ ∞ ((projected F t).value i ∘ D.cover) ∧ ∀ a x,
      (projected F t).grad i a (D.cover x) =
        fderiv ℝ ((projected F t).value i ∘ D.cover) x (axis (d := d) a) := by
  let p := fun x => (t,values F (D.cover x))
  have hp : ContDiff ℝ ∞ p := contDiff_const.prodMk (values_smooth hf)
  have hs : ContDiff ℝ ∞ (retract ∘ p) := contDiff_iff_contDiffAt.mpr fun x =>
    (retract_smooth (not_origin _ ht)).comp x hp.contDiffAt
  refine ⟨contDiff_pi.mp hs i,fun a x => ?_⟩
  let v := axis (d := d) a
  have he : fderiv ℝ p x v = (0,direction F a (D.cover x)) := by
    have h₁ := (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk
      (((values_smooth hf).differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (fun y => (t,(values F ∘ D.cover) y)) x v = _
    rw [h₁.fderiv]
    refine Prod.ext rfl ?_
    funext k
    have hl := (hf k).2.2 a x
    change F.grad k a (D.cover x) = fderiv ℝ
      (fun y => (values F ∘ D.cover) y k) x v at hl
    rw [fderiv_apply ((values_smooth hf).differentiable (by simp) x)] at hl
    exact hl.symm
  change fderiv ℝ retract (p x) (0,direction F a (D.cover x)) i =
    fderiv ℝ (fun y => (retract ∘ p) y i) x v
  rw [fderiv_apply (hs.differentiable (by simp) x),
    fderiv_comp x ((retract_smooth (not_origin _ ht)).differentiableAt (by simp))
      (hp.differentiable (by simp) x), ← he]
  rfl

end Smooth

end HubbardRegion
