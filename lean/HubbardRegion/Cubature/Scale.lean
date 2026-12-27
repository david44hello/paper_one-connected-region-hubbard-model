-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Errors

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture
variable {d : Dim} {j k N : ℕ} {a : ℝ}

structure MeshSize (d : Dim) (k N : ℕ) (a b : ℝ) where
  β : ℝ
  positive : 0 < β
  small : β ≤ 1
  tol : 2^N * (2*β) ≤ Mixture.tol k
  room : (2:ℝ)^(N+3) * (2*β) ≤ a
  slope : b ∈ Set.Ioo 0 (alpha d)
  near : alpha d - b ≤ Mixture.tol k
  blocks : 1 ≤ N

lemma mesh_size {b : ℝ} (hk : 1 ≤ N) (ha : 0 < a)
    (hb : b ∈ Set.Ioo 0 (alpha d)) (h : alpha d - b ≤ tol k) :
    Nonempty (MeshSize d k N a b) := by
  let β := min 1 (min (tol k / (2^N * 2)) (a / (2^(N+3)*2)))
  have ht := tol_pos k
  have hp : 0 < β := by unfold β; positivity
  refine ⟨⟨β,hp,min_le_left _ _,?_,?_,hb,h,hk⟩⟩
  · have hh : β ≤ tol k / (2^N * 2) := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  have hh : β ≤ a / (2^(N+3) * 2) := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [(le_div_iff₀ (by positivity)).mp hh]

variable {b R : ℝ}

lemma MeshSize.choose (m : MeshSize d k N a b) (hR : 0 < R)
    (hr : ((k:ℝ)+1)/m.β ≤ R) {L : ℕ} (hl : a*R ≤ L) :
    ∃ c : Cut d R k, c.coeff = b ∧ c.blocks = N ∧
      m.β/R⁻¹ ≤ c.step ∧ 2^(N+3) * c.step ≤ L ∧
      R^2 ≤ (m.β⁻¹)^2*(c.step:ℝ)^2 ∧
      1/(c.step:ℝ)^2 ≤ (m.β⁻¹)^2 * (R⁻¹)^2 := by
  have hp := m.positive
  let u := ⌈m.β*R⌉₊
  have h1 : m.β*R ≤ u := Nat.le_ceil _
  have h2 : (u:ℝ) < m.β*R+1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ hp] at hr
  have h3 : (u:ℝ) ≤ 2*m.β*R := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hu : 1 ≤ u := by exact_mod_cast (show 1 ≤ (u:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h4 : R^2 ≤ (m.β⁻¹)^2*(u:ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hR.le ((le_inv_mul_iff₀ hp).mpr h1) _
  refine ⟨⟨b,N,u,⟨m.slope,hu,m.blocks⟩,m.near,?_,?_⟩,rfl,rfl,?_,?_,h4,?_⟩
  · exact_mod_cast (show (k:ℝ) ≤ u by linarith)
  · rw [div_le_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2:ℝ)^N),
      mul_le_mul_of_nonneg_right m.tol hR.le]
  · simpa using h1
  · exact_mod_cast (show (2:ℝ)^(N+3)*(u:ℝ) ≤ L by
      linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2:ℝ)^(N+3)),
        mul_le_mul_of_nonneg_right m.room hR.le,hl])
  rw [inv_pow R,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h4

end Cubature

end HubbardRegion
