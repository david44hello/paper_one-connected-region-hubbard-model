-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.RellichTorus

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces
variable {d : Dim} {l : Period} {j : ℕ}

abbrev Modes (d : Dim) := Finset (Fin d.toNat → ℤ)

def partialSum {f : Torus d l → ℂ} (hf : MemLp f 2 (periodic d l).vol)
    (s : Modes d) (y : Torus d l) : ℂ :=
  ∑ m ∈ s, (torusBasis d l).repr (hf.toLp f) m * torusMode d l m y

lemma partial_sum_limit {f : Torus d l → ℂ} (hf : MemLp f 2 (periodic d l).vol) :
    Tendsto (fun s => eLpNorm (partialSum hf s - f) 2 (periodic d l).vol) atTop (𝓝 0) := by
  let B := torusBasis d l
  let v := hf.toLp f
  let g := fun m => B.repr v m • B m
  have ht : Tendsto (fun s : Modes d => ∑ m ∈ s, g m) atTop (𝓝 v) := B.hasSum_repr v
  have hl := (ht.sub_const v).enorm
  rw [sub_self,enorm_zero] at hl
  apply hl.congr
  intro s
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  have h (m) : g m =ᵐ[(periodic d l).vol] fun x => B.repr v m * torusMode d l m x := by
    refine (Lp.coeFn_smul (B.repr v m) (B m)).trans ?_
    filter_upwards [coeFn_torusModeLp d l m] with y hy
    simp only [Pi.smul_apply,smul_eq_mul,B,coe_torusBasis,hy]
  filter_upwards [Lp.coeFn_sub (∑ m ∈ s, g m) v,Lp.coeFn_fun_finsetSum s g,
    ae_all_iff.mpr h,hf.coeFn_toLp] with x hx hx' hall hv
  rw [hx, Pi.sub_apply,hx',show v x = f x from hv]
  simp only [hall,partialSum,Pi.sub_apply,B,v]

lemma mode_cover (m : Fin d.toNat → ℤ) :
    (torusMode d l m) ∘ (periodic d l).cover =
      fun x => (torusNormFactor d l:ℂ) * expChar d l (-m) x := by
  funext x
  simp [torusMode,expChar_eq_torusChar_cover]

lemma mode_smooth (m : Fin d.toNat → ℤ) :
    ContDiff ℝ ∞ ((torusMode d l m) ∘ (periodic d l).cover) := by
  rw [mode_cover]
  exact contDiff_const.mul (contDiff_expChar _ _ _)

lemma mode_deriv (m : Fin d.toNat → ℤ) (x : Space d) (a : Fin d.toNat) :
    fderiv ℝ ((torusMode d l m) ∘ (periodic d l).cover) x (axis (d := d) a) =
      (2 * Real.pi * Complex.I * (m a) / l.val : ℂ) *
        torusMode d l m ((periodic d l).cover x) := by
  rw [mode_cover]
  have hd := (hasFDerivAt_expChar d l (-m) x).const_smul (torusNormFactor d l:ℂ)
  change fderiv ℝ ((torusNormFactor d l:ℂ) • expChar d l (-m)) x _ = _
  rw [hd.fderiv]
  change (torusNormFactor d l:ℂ) * (freqFunctional d l (-m) (axis (d := d) a) *
    expChar d l (-m) x) = _
  simp only [smul_eq_mul,freqFunctional_axis,Pi.neg_apply,Int.cast_neg,
    expChar_eq_torusChar_cover,neg_neg,torusMode,ContinuousMap.smul_apply]
  ring

lemma partial_smooth {f : Torus d l → ℂ} (hf : MemLp f 2 (periodic d l).vol) (s : Modes d) :
    ContDiff ℝ ∞ (partialSum hf s ∘ (periodic d l).cover) := by
  exact ContDiff.sum (fun m _ => (contDiff_const
    (c := (torusBasis d l).repr (hf.toLp f) m)).mul (mode_smooth m))

lemma partial_gradient {f : Torus d l → ℂ} {g : Fin d.toNat → Torus d l → ℂ}
    (h : ScalarH1 d l f g) (s : Modes d) (x : Space d) (a : Fin d.toNat) :
    partialSum (h.2 a).1 s ((periodic d l).cover x) =
      fderiv ℝ (partialSum h.1 s ∘ (periodic d l).cover) x (axis (d := d) a) := by
  let c := (torusBasis d l).repr (h.1.toLp f)
  let u := fun m => (torusMode d l m) ∘ (periodic d l).cover
  have hd (m) := ((mode_smooth (l := l) m).differentiable (by simp) x).hasFDerivAt.const_smul
    (c m)
  change _ = fderiv ℝ (fun z => ∑ m ∈ s, (c m • u m) z) x (axis (d := d) a)
  rw [(HasFDerivAt.fun_sum (fun m _ => hd m)).fderiv]
  simp only [partialSum,sum_apply,smul_apply,smul_eq_mul,mode_deriv,fourier_repr_grad d l h,c]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end Smooth

end HubbardRegion
