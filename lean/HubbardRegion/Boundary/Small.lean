-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Exterior

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

lemma pick_small (d : Dim) (hk : 0 < κ) (hc : 0 < c) (hC : 0 < C) (hr : 0 < r) :
    ∃ m R, Small κ m R c C d ∧ R < r := by
  let m := 2 * (κ * (2 * d.toNat) + 2*C/c + 1)
  have hm : 0 < m := by unfold m; positivity
  let R := min (r/2) (min (1/(4 * κ)) (1/(4*m)))
  have hR : 0 < R := by unfold R; positivity
  have ht : R ≤ r/2 := min_le_left _ _
  have ha : R ≤ 1/(4 * κ) := (min_le_right _ _).trans (min_le_left _ _)
  have hb : R ≤ 1/(4*m) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at ha hb
  exact ⟨m,R,⟨hR,hk,hm,hc,by linarith,by linarith,by unfold m; linarith⟩,by linarith⟩

lemma Small.super (h : Small κ m R c C d) (hν : ‖ν‖ = 1) (hC : 0 < C)
    (hx : ‖x‖ ≤ R) (hn : x ∈ Root ν κ) (hb : c/2 ≤ b) :
    lap (b • barrier ν κ m) x < -C := by
  have hk := h.curve_pos
  have hm := h.margin
  have hc := h.slope
  have h₁ := norm_sub_norm_le ν ((2*κ) • x)
  rw [hν,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_sub_rev] at h₁
  have h₂ : 1/2 ≤ ‖(2*κ) • x - ν‖ := by
    linarith [mul_le_mul_of_nonneg_left hx hk.le,h.radius]
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₂ 2)
    (show 0 ≤ 2*m by positivity)
  have hz : 0 ≤ curve ν κ x := hn
  have hd : lap (barrier ν κ m) x < -(2*C/c) := by
    rw [lap_barrier]
    refine lt_of_le_of_lt ?_ h.strict
    linarith only [h₃,show 0 ≤ κ * (2 * (d.toNat : ℝ)) * (2*m*curve ν κ x) by positivity]
  rw [lap_scale (barrier_smooth _ _ _)]
  have hn' : -(2*C/c) < 0 := neg_neg_of_pos (by positivity)
  calc
    _ < b * -(2*C/c) := mul_lt_mul_of_pos_left hd ((half_pos hc).trans_le hb)
    _ ≤ c/2 * -(2*C/c) := mul_le_mul_of_nonpos_right hb hn'.le
    _ = -C := by field_simp

lemma Exterior.extend_max (h : Exterior ν κ U v) (ho : IsOpen U) (hx : x ∈ U)
    (hpos : 0 < v x) (hf : Continuous f) :
    ∀ᶠ z in 𝓝 x, z ∈ Root ν κ ∨ v z - f z ≤ v x - f x := by
  filter_upwards [ho.mem_nhds hx,(hf.tendsto x).eventually_const_lt
    (show f x - v x < f x by linarith)] with z hz hz'
  by_cases hm : z ∈ Root ν κ
  · exact Or.inl hm
  · right; rw [h.zero hz hm]; linarith

end Boundary

end HubbardRegion
