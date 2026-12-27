-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Cover
public import HubbardRegion.Discrete.Modulus

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

open Pieces
variable {d : Dim} {D : Geometry d X} {φ : ℕ → Space d → ℝ} {ψ : Space d → ℝ}

open scoped Pointwise
variable {s : ℕ → ℝ}

def dualStep (ψ : Space d → ℝ) (v : Space d) (t : ℝ) (x : Space d) :=
  t⁻¹ * (ψ (x - t • v) - ψ x)

lemma smooth_tests (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space d)
    (hs : Tendsto s atTop (𝓝 0)) (hn : ∀ n, s n ≠ 0) :
    Tests (fun n => dualStep ψ v (s n)) (fun x => -(fderiv ℝ ψ x v)) := by
  have hd := hψ.continuous_fderiv (by simp)
  have hh := hψ.continuous
  refine ⟨fun n => by unfold dualStep; fun_prop,(hd.clm_apply continuous_const).neg,?_,?_,?_⟩
  · let S := insert (0 : Space d) (Set.range fun n => s n • v)
    have ht : Tendsto (fun n => s n • v) atTop (𝓝 (0 : Space d)) := by
      simpa using hs.smul_const v
    have hK := hc.isCompact.add (show IsCompact S from ht.isCompact_insert_range)
    have hsub : tsupport ψ ⊆ tsupport ψ + S :=
      fun x hx => ⟨x,hx,0,Set.mem_insert _ _,add_zero _⟩
    refine ⟨_,hK,?_,fun n => ?_⟩
    · apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hx'
      exact hx (by simp [fderiv_of_notMem_tsupport ℝ (f := ψ) (fun h => hx' (hsub h))])
    · apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hx'
      have he : x - s n • v ∉ tsupport ψ := fun hy =>
        hx' ⟨_,hy,s n • v,Set.mem_insert_of_mem _ (Set.mem_range_self n),sub_add_cancel _ _⟩
      exact hx (by simp [dualStep,image_eq_zero_of_notMem_tsupport he,
        image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from fun h => hx' (hsub h))])
  · obtain ⟨L,hL⟩ := hd.norm.bddAbove_range_of_hasCompactSupport (hc.fderiv ℝ).norm
    refine ⟨L * ‖v‖,fun n x => ?_⟩
    have hy := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hψ.differentiable (by simp) y) (fun y _ => hL ⟨y,rfl⟩)
      (Set.mem_univ x) (Set.mem_univ (x - s n • v))
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul] at hy
    rw [dualStep,norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (hn n))]
    linarith only [hy]
  intro x
  have hs' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall hn⟩
  have h := (((hψ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (-v)).tendsto_slope_zero).comp hs'
  simpa only [dualStep,smul_eq_mul,smul_neg,← sub_eq_add_neg,Function.comp_def,map_neg] using h

end Discrete
end HubbardRegion
