-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Classical
public import HubbardRegion.Existence.Approximation

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open scoped Convolution
open OAI.Bernoulli.SobolevDensity OAI.Bernoulli.Mollification
variable {d : Dim} {j : ℕ} {F : Field d (Space d) j}

def regularize (n : ℕ) (f : Space d → Spinor) :=
  (bumps d.toNat n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma regularize_grad {v : Space d} {f g : Space d → Spinor} (hw : WeakPartial v f g)
    (n : ℕ) (x : Space d) :
    regularize n g x = fderiv ℝ (regularize n f) x v := by
  let κ := (bumps d.toNat n).normed volume
  let L : ℝ →L[ℝ] Spinor →L[ℝ] Spinor := ContinuousLinearMap.lsmul ℝ ℝ
  have hκ : OAI.Bernoulli.Test Set.univ κ :=
    ⟨(bumps d.toNat n).contDiff_normed,(bumps d.toNat n).hasCompactSupport_normed,
      Set.subset_univ _⟩
  have hd := hκ.2.1.hasFDerivAt_convolution_right L.flip hw.1 (hκ.1.of_le (by simp)) x
  have he : f ⋆[L.flip,volume] κ = κ ⋆[L,volume] f := convolution_flip _
  rw [he] at hd
  change (κ ⋆[L,volume] g) x = fderiv ℝ (κ ⋆[L,volume] f) x v
  rw [hd.fderiv,convolution_precompR_apply _ hw.1 (hκ.2.1.fderiv ℝ)
      (hκ.1.continuous_fderiv (by simp)),← convolution_flip]
  have ht := test_reflected hκ x
  have h := hw.2.2 _ ht.1 ht.2.1
  simp only [fderiv_reflected hκ.1,neg_smul,integral_neg,neg_neg] at h
  exact h

def mollify (F : Field d (Space d) j) (n : ℕ) : Field d (Space d) j where
  value i := regularize n (F.value i)
  grad i a := regularize n (F.grad i a)

lemma mollified (hf : SobolevTuple (whole d) F) (hc : ∀ i, HasCompactSupport (F.value i))
    (n : ℕ) : ClassicalField (whole d) (mollify F n) := by
  intro i
  have hκ := (bumps d.toNat n).hasCompactSupport_normed (μ := volume)
  refine ⟨?_,hκ.convolution _ (hc i),fun a x => ?_⟩
  · exact hκ.contDiff_convolution_left _ (bumps d.toNat n).contDiff_normed
      ((show MemLp (F.value i) 2 volume from (hf i).1).locallyIntegrable (by norm_num))
  · exact regularize_grad (f := F.value i) (g := F.grad i a)
      (v := axis (d := d) a) ((hf i).2 a).2 n x

lemma regularize_strong {f : Space d → Spinor} (hf : MemLp f 2 volume)
    (hc : HasCompactSupport f) : StrongL2 volume (fun n => regularize n f) f :=
  eLpNorm_convolution_sub_tendsto (bumps_tendsto d.toNat) hf hc

end Smooth

end HubbardRegion
