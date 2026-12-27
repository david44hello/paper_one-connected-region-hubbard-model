-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Slab

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Slab

variable {d : Dim} {j : ℕ} {i : Fin d.toNat} {b : ℝ}

def pull (i : Fin d.toNat) (b : ℝ) (φ : Space d → ℝ) (x : Space d) : ℝ :=
  (1 - Real.smoothTransition (x i - b)) * φ x +
    Real.smoothTransition (x i - b) * φ (x + -axis (d := d) i)

lemma pull_test {φ : Space d → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin d.toNat) (b : ℝ) :
    ContDiff ℝ ∞ (pull i b φ) ∧ HasCompactSupport (pull i b φ) := by
  have hα : ContDiff ℝ ∞ (fun x : Space d => Real.smoothTransition (x i - b)) :=
    Real.smoothTransition.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)
  have ht : HasCompactSupport (fun x => φ (x + -axis (d := d) i)) :=
    hc.comp_homeomorph (Homeomorph.addRight _)
  exact ⟨((contDiff_const.sub hα).mul hs).add
    (hα.mul (hs.comp (contDiff_id.add contDiff_const))), hc.mul_left.add ht.mul_left⟩

lemma pull_left (φ : Space d → ℝ) {x : Space d} (hx : x i < b) :
    pull i b φ =ᶠ[𝓝 x] φ := by
  filter_upwards [(PiLp.continuous_apply 2 _ i).continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  simp [pull, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))]

lemma pull_right (φ : Space d → ℝ) {x : Space d} (hx : b + 1 < x i) :
    pull i b φ =ᶠ[𝓝 x] fun y => φ (y + -axis (d := d) i) := by
  filter_upwards [(PiLp.continuous_apply 2 _ i).continuousAt.eventually
    (lt_mem_nhds hx)] with y hy
  have hh : b + 1 < y i := hy
  simp [pull, Real.smoothTransition.one_of_one_le (show 1 ≤ y i - b by linarith)]

lemma pull_eq {f : Space d → Spinor} (hz : quiet i b f) {φ ψ : Space d → ℝ}
    (hl : ∀ x : Space d, x i < b → ψ x = φ x)
    (hr : ∀ x : Space d, b + 1 < x i → ψ x = φ (x + -axis (d := d) i))
    (hi : Integrable (fun x => ψ x • f x) volume) :
    (∫ x, φ x • f (close i b x)) = ∫ x, ψ x • f x := by
  have hq : ∀ᵐ x ∂volume, x i ∈ Set.Icc b (b+1) → ψ x • f x = 0 :=
    hz.mono fun x hx he => by rw [hx he, smul_zero]
  apply Eq.trans _ (integral_close hi hq)
  refine integral_congr_ae ?_
  filter_upwards [move_ae hz i b] with x hx
  by_cases h : x i < b
  · simp [close, h, hl x h]
  have he := shifted_at x i
  by_cases ht : b+1 < (x + axis (d := d) i) i
  · simp [close, h, hr _ ht]
  · have hh : (close i b x) i ∈ Set.Icc b (b+1) := by
      rw [close, ite_eq_right h]
      exact ⟨by linarith, le_of_not_gt ht⟩
    simp [hx hh]

lemma moved_h1 {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (hf : H1 (whole d) f g) (hz : quiet i b f) (hg : ∀ a, quiet i b (g a)) :
    H1 (whole d) (fun x => f (close i b x)) (fun a x => g a (close i b x)) := by
  have hv := move_L2 (show MemLp f 2 volume from hf.1) i b
  refine ⟨hv, fun a => ?_⟩
  have hw := move_L2 (show MemLp (g a) 2 volume from (hf.2 a).1) i b
  refine ⟨hw, hv.locallyIntegrable (by norm_num), hw.locallyIntegrable (by norm_num), ?_⟩
  intro φ hφ hc
  have h : WeakPartial (axis (d := d) a) f (g a) := (hf.2 a).2
  obtain ⟨ht,hu⟩ := pull_test hφ hc i b
  let v := axis (d := d) a
  have hp := pull_eq (hg a) (φ := φ) (ψ := pull i b φ)
    (fun _ hx => (pull_left φ hx).eq_of_nhds) (fun _ hx => (pull_right φ hx).eq_of_nhds)
    (h.2.1.integrable_smul_left_of_hasCompactSupport ht.continuous hu)
  have hd := pull_eq hz (φ := fun x => fderiv ℝ φ x v)
    (ψ := fun x => fderiv ℝ (pull i b φ) x v)
    (fun x hx => by rw [(pull_left φ hx).fderiv_eq])
    (fun x hx => by rw [(pull_right φ hx).fderiv_eq, fderiv_comp_add_right])
    (h.1.integrable_smul_left_of_hasCompactSupport
      ((ht.continuous_fderiv (by simp)).clm_apply continuous_const) (hu.fderiv_apply ℝ v))
  exact hp.trans ((h.2.2 _ ht hu).trans (congrArg Neg.neg hd.symm))

end Slab

end HubbardRegion
