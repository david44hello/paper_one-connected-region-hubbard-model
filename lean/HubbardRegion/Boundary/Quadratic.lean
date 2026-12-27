-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Calculus

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

lemma smooth_scale (hf : ContDiff ℝ ∞ f) (b : ℝ) : ContDiff ℝ ∞ (b • f) :=
  hf.const_smul b

lemma smooth_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (f * g) :=
  hf.mul hg

def sqDist (p x : Space d) := ‖x+p‖^2
def linear (ν x : Space d) := ⟪x,ν⟫_ℝ
def curve (ν : Space d) (κ : ℝ) : Space d → ℝ := κ • sqDist 0 - linear ν
def barrier (ν : Space d) (κ m : ℝ) :=
  curve ν κ - m • (curve ν κ * curve ν κ)

lemma sqDist_smooth (p : Space d) : ContDiff ℝ ∞ (sqDist p) :=
  (contDiff_id.add contDiff_const).norm_sq ℝ

lemma linear_smooth (ν : Space d) : ContDiff ℝ ∞ (linear ν) :=
  contDiff_id.inner ℝ contDiff_const

lemma curve_smooth (ν : Space d) (κ : ℝ) : ContDiff ℝ ∞ (curve ν κ) :=
  (smooth_scale (sqDist_smooth 0) κ).sub (linear_smooth _)

lemma barrier_smooth (ν : Space d) (κ m : ℝ) : ContDiff ℝ ∞ (barrier ν κ m) :=
  (curve_smooth _ _).sub (smooth_scale (smooth_product (curve_smooth ν κ) (curve_smooth ν κ)) m)

lemma curve_eq (ν x : Space d) (κ : ℝ) :
    curve ν κ x = κ * ‖x‖^2 - ⟪x,ν⟫_ℝ := by simp [curve,sqDist,linear]

lemma barrier_eq (ν x : Space d) (κ m : ℝ) :
    barrier ν κ m x = curve ν κ x * (1 - m * curve ν κ x) := by
  simp only [barrier,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

lemma sqDist_partial (p : Space d) (a : Fin d.toNat) (x : Space d) :
    partialχ (sqDist p) a x = 2 * (x+p) a := by
  unfold partialχ sqDist
  rw [fderiv_comp_add_right (f := fun y : Space d => ‖y‖^2) p,fderiv_norm_sq_apply]
  simp [axis,EuclideanSpace.inner_single_right]
  ring

lemma partial_linear (ν : Space d) (a : Fin d.toNat) (x : Space d) :
    partialχ (linear ν) a x = ν a := by
  have he : linear ν = ⇑(innerSL ℝ ν) := by funext z; simp [linear,real_inner_comm]
  rw [partialχ,he,(innerSL ℝ ν).hasFDerivAt.fderiv]
  simp [axis,EuclideanSpace.inner_single_right]

lemma lap_linear (ν x : Space d) : lap (linear ν) x = 0 := by
  simp only [lap,funext (partial_linear ν _)]
  simp [partialχ]

lemma lap_sqDist (p x : Space d) : lap (sqDist p) x = 2 * d.toNat := by
  have h (a : Fin d.toNat) : partialχ (partialχ (sqDist p) a) a x = 2 := by
    have he : partialχ (sqDist p) a = (2:ℝ) • fun z =>
        linear (axis (d := d) a) (z+p) := by
      funext z
      simp [sqDist_partial,linear,axis,EuclideanSpace.inner_single_right]
    have hf : ContDiff ℝ ∞ (fun z => linear (axis a) (z+p)) :=
      (linear_smooth _).comp (contDiff_id.add contDiff_const)
    rw [he,partial_scale hf]
    simp only [Pi.smul_apply,smul_eq_mul,partialχ,fderiv_comp_add_right]
    change 2 * partialχ (linear (axis a)) a (x+p) = 2
    rw [partial_linear]
    simp [axis]
  simp [lap,h,mul_comm]

lemma curve_partial (ν : Space d) (κ : ℝ) (a : Fin d.toNat) (x : Space d) :
    partialχ (curve ν κ) a x = ((2*κ) • x - ν) a := by
  rw [curve,partial_sub (smooth_scale (sqDist_smooth 0) κ) (linear_smooth _),
    partial_scale (sqDist_smooth _)]
  simp [sqDist_partial,partial_linear]
  ring

lemma lap_curve (ν : Space d) (κ : ℝ) (x : Space d) :
    lap (curve ν κ) x = κ * (2 * d.toNat) := by
  rw [curve,lap_sub (smooth_scale (sqDist_smooth 0) κ) (linear_smooth _),
    lap_scale (sqDist_smooth _),lap_linear,lap_sqDist,sub_zero]

lemma lap_barrier (ν : Space d) (κ m : ℝ) (x : Space d) :
    lap (barrier ν κ m) x =
      κ * (2 * d.toNat) * (1 - 2*m*curve ν κ x) - 2*m * ‖(2*κ) • x - ν‖^2 := by
  have hf := curve_smooth ν κ
  rw [barrier,lap_sub hf (smooth_scale (smooth_product hf hf) m),lap_scale (smooth_product hf hf),lap_mul hf hf,
    lap_curve]
  simp only [curve_partial,Touch.axis_sum,real_inner_self_eq_norm_sq]
  ring

end Boundary

end HubbardRegion
