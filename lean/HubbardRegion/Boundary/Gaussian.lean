-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Quadratic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

variable {a t α : ℝ}

def gaussian (ν : Space d) (t α : ℝ) (x : Space d) :=
  Real.exp (-α * sqDist (t • ν) x)
def cutoff (ν : Space d) (t α L : ℝ) :=
  gaussian ν t α - fun _ => Real.exp (-4*L)
def shave (ν : Space d) (κ t α L : ℝ) :=
  curve ν κ * cutoff ν t α L

lemma gaussian_smooth (ν : Space d) (t α : ℝ) : ContDiff ℝ ∞ (gaussian ν t α) :=
  (smooth_scale (sqDist_smooth (t • ν)) (-α)).exp

lemma cutoff_smooth (ν : Space d) (t α L : ℝ) : ContDiff ℝ ∞ (cutoff ν t α L) :=
  (gaussian_smooth _ _ _).sub contDiff_const

lemma shave_smooth (ν : Space d) (κ t α L : ℝ) : ContDiff ℝ ∞ (shave ν κ t α L) :=
  smooth_product (curve_smooth _ _) (cutoff_smooth _ _ _ _)

lemma partial_gaussian (ν x : Space d) (t α : ℝ) (a : Fin d.toNat) :
    partialχ (gaussian ν t α) a x = (-2*α*gaussian ν t α x) * (x+t • ν) a := by
  change partialχ (fun z => Real.exp ((-α • sqDist (t • ν)) z)) a x = _
  rw [partial_exp (smooth_scale (sqDist_smooth _) _),partial_scale (sqDist_smooth _)]
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,sqDist_partial,gaussian]
  ring

lemma lap_gaussian (ν x : Space d) (t α : ℝ) :
    lap (gaussian ν t α) x =
      2 * α * gaussian ν t α x * (2 * (α * ‖x + t • ν‖^2) - d.toNat) := by
  change lap (fun z => Real.exp ((-α • sqDist (t • ν)) z)) x = _
  rw [lap_exp (smooth_scale (sqDist_smooth _) _),lap_scale (sqDist_smooth _),lap_sqDist]
  have hs (y : Space d) : (∑ a, (y a)^2) = ‖y‖^2 := by
    simpa only [pow_two,real_inner_self_eq_norm_sq] using Touch.axis_sum y y
  simp only [partial_scale (sqDist_smooth _),sqDist_partial,Pi.smul_apply,smul_eq_mul,mul_pow,
    ← Finset.mul_sum,hs,gaussian]
  ring

lemma lap_cutoff (ν x : Space d) (t α L : ℝ) :
    lap (cutoff ν t α L) x = lap (gaussian ν t α) x := by
  rw [cutoff,lap_sub (gaussian_smooth _ _ _) contDiff_const,lap_const,sub_zero]

lemma partial_cutoff (ν x : Space d) (t α L : ℝ) (a : Fin d.toNat) :
    partialχ (cutoff ν t α L) a x = (-2*α*gaussian ν t α x) * (x+t • ν) a := by
  rw [cutoff,partial_sub (gaussian_smooth _ _ _) contDiff_const,Pi.sub_apply,partial_gaussian]
  simp [partialχ]

lemma lap_shave (ν x : Space d) (κ t α L : ℝ) :
    lap (shave ν κ t α L) x =
      cutoff ν t α L x * (κ * (2 * d.toNat)) + 2*α*gaussian ν t α x *
      (curve ν κ x * (2 * (α * ‖x + t • ν‖^2) - d.toNat) -
        2 * ⟪(2*κ) • x - ν, x + t • ν⟫_ℝ) := by
  rw [shave,lap_mul (curve_smooth _ _) (cutoff_smooth _ _ _ _),lap_curve,lap_cutoff,lap_gaussian]
  have hh : (∑ a, partialχ (curve ν κ) a x * partialχ (cutoff ν t α L) a x) =
      (-2*α*gaussian ν t α x) * ⟪(2*κ) • x - ν, x + t • ν⟫_ℝ := by
    rw [← Touch.axis_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [curve_partial,partial_cutoff]; ring
  rw [hh]
  ring

end Boundary

end HubbardRegion
