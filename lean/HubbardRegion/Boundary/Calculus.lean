-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Bump

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

/-- Cartesian Laplacian. All uses on barriers are on smooth functions. -/
def lap (f : Space d → ℝ) (x : Space d) := ∑ a, partialχ (partialχ f a) a x

lemma smooth_partial (hf : ContDiff ℝ ∞ f) (a : Fin d.toNat) :
    ContDiff ℝ ∞ (partialχ f a) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma partial_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : Fin d.toNat) :
    partialχ (f - g) a = partialχ f a - partialχ g a := by
  funext z
  rw [partialχ,fderiv_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

lemma partial_scale (hf : ContDiff ℝ ∞ f) (b : ℝ) (a : Fin d.toNat) :
    partialχ (b • f) a = b • partialχ f a := by
  funext z
  rw [partialχ,fderiv_const_smul (hf.differentiable (by simp) z)]
  rfl

lemma lap_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space d) :
    lap (f - g) x = lap f x - lap g x := by
  simp only [lap,partial_sub hf hg,partial_sub (smooth_partial hf _) (smooth_partial hg _),
    Pi.sub_apply,Finset.sum_sub_distrib]

lemma lap_scale (hf : ContDiff ℝ ∞ f) (b : ℝ) (x : Space d) :
    lap (b • f) x = b * lap f x := by
  simp only [lap,partial_scale hf,partial_scale (smooth_partial hf _),Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]

lemma lap_const (c : ℝ) (x : Space d) : lap (fun _ => c) x = 0 := by
  have h (a : Fin d.toNat) : partialχ (fun _ : Space d => c) a = fun _ => 0 := by
    funext y; simp [partialχ]
  simp only [lap,h]
  simp [partialχ]

lemma partial_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : Fin d.toNat) :
    partialχ (f * g) a = f * partialχ g a + g * partialχ f a := by
  funext z
  rw [partialχ,fderiv_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp [partialχ]

lemma lap_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space d) :
    lap (f * g) x = f x * lap g x + g x * lap f x +
      2 * ∑ a, partialχ f a x * partialχ g a x := by
  unfold lap
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partial_mul hf hg]
  have df := hf.differentiable (by simp) x
  have dg := hg.differentiable (by simp) x
  have dfa := (smooth_partial hf a).differentiable (by simp) x
  have dga := (smooth_partial hg a).differentiable (by simp) x
  rw [partialχ,fderiv_add (df.mul dga) (dg.mul dfa), fderiv_mul df dga,
    fderiv_mul dg dfa]
  simp only [partialχ,add_apply,smul_apply,smul_eq_mul]
  ring

lemma partial_exp (hf : ContDiff ℝ ∞ f) (a : Fin d.toNat) :
    partialχ (fun z => Real.exp (f z)) a = (fun z => Real.exp (f z)) * partialχ f a := by
  funext z
  rw [partialχ,((hf.differentiable (by simp) z).hasFDerivAt.exp).fderiv]
  simp [partialχ]

lemma lap_exp (hf : ContDiff ℝ ∞ f) (x : Space d) :
    lap (fun z => Real.exp (f z)) x =
      Real.exp (f x) * (lap f x + ∑ a, partialχ f a x ^ 2) := by
  unfold lap
  rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partial_exp hf,partial_mul hf.exp (smooth_partial hf a)]
  simp only [partial_exp hf,Pi.mul_apply,Pi.add_apply]
  ring

end Boundary

end HubbardRegion
