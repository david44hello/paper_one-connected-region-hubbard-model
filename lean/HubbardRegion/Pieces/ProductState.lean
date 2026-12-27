-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum
public import HubbardDoping.Spin.Defs

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Pieces

open HubbardDoping.Spin
open scoped ComplexConjugate
namespace ProductState

variable {V : Type} [Fintype V] [DecidableEq V]
def tensor (v : V → Spinor) (σ : Cfg V) : ℂ := ∏ x, v x (σ x)

lemma inner_tensor (v w : V → Spinor) :
    (∑ σ, conj (tensor v σ) * tensor w σ) = ∏ x, ⟪v x,w x⟫_ℂ := by
  have he (x : V) : ⟪v x,w x⟫_ℂ = ∑ i, conj (v x i) * w x i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  simp only [tensor,map_prod,← Finset.prod_mul_distrib,he,Fintype.prod_sum]

lemma norm_tensor {v : V → Spinor} (h : ∀ z, ‖v z‖ = 1) :
    sqn (tensor v) = 1 := by
  have hh := congrArg Complex.re (inner_tensor v v)
  simp only [Complex.conj_mul',← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re,
    inner_self_eq_norm_sq_to_K,h] at hh
  simpa [sqn] using hh

lemma phase_hop {v w : V → Spinor} (hv : ∀ z, ‖v z‖ = 1) (hw : ∀ z, ‖w z‖ = 1)
    (a b : ℂ) (x y : V) :
    sqn (fun σ => b * tensor w σ - a * tensor v (swapCfg x y σ)) =
      ‖a‖^2 + ‖b‖^2 - 2 * (conj b * a * ∏ z, ⟪w z,v (Equiv.swap x y z)⟫_ℂ).re := by
  let t := fun z => v (Equiv.swap x y z)
  have he (σ : Cfg V) : tensor v (swapCfg x y σ) = tensor t σ := by
    simpa [tensor,t,swapCfg] using
      (Equiv.prod_comp (Equiv.swap x y) fun z => t z (σ z))
  have ht : sqn (tensor t) = 1 := norm_tensor fun _ => hv _
  have hw' := norm_tensor hw
  have hx (z q : ℂ) :
      ‖b*z-a*q‖^2 = ‖b‖^2*‖z‖^2 + ‖a‖^2*‖q‖^2 - 2*(conj b*a*(conj z*q)).re := by
    simp only [norm_sub_sq (𝕜 := ℂ),norm_mul,mul_pow,RCLike.re_to_complex, RCLike.inner_apply,
      map_mul]
    ring
  change _ = _ + _ - 2 * (conj b * a * ∏ z, ⟪w z,t z⟫_ℂ).re
  rw [← inner_tensor]
  unfold sqn at *
  simp only [he,hx,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,ht,hw',mul_one,← Complex.re_sum]
  rw [Finset.mul_sum]
  simp only [Complex.re_sum,add_comm]

end ProductState
end Pieces
end HubbardRegion
