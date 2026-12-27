-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Cap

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


variable {β δ ε : ℝ}


lemma plane_bounds (hν : ‖ν‖ = 1) (hx : ‖x‖ ≤ 2) :
    0 ≤ negativePart ν x ∧ negativePart ν x ≤ 2 := by
  have hh := abs_real_inner_le_norm x ν
  rw [hν,mul_one] at hh
  exact ⟨le_max_right _ _,max_le ((neg_le_abs _).trans (hh.trans hx)) (by norm_num)⟩

lemma curve_scaled (ν x : Space d) (κ : ℝ) (hr : 0 < r) :
    curve ν κ (r • x) / r = κ*r*‖x‖^2 - ⟪x,ν⟫_ℝ := by
  rw [curve_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hr,real_inner_smul_left]
  field_simp

lemma scaled_upper (hk : 0 < κ) (hr : 0 < r) (hx : ‖x‖ ≤ 2) (hs : 4*κ*r ≤ ε) :
    curve ν κ (r • x) / r ≤ negativePart ν x + ε := by
  rw [curve_scaled _ _ _ hr]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (show 0 ≤ κ*r by positivity)
  linarith only [hm,hs,show -⟪x,ν⟫_ℝ ≤ negativePart ν x from le_max_left _ _]

lemma scaled_lower (h : Small κ m R c C d) (hν : ‖ν‖ = 1) (hr : 0 < r)
    (hx : ‖x‖ ≤ 2) (ht : 2*r ≤ R) (hs : 16*m*r ≤ ε) (hn : r • x ∈ Root ν κ) :
    negativePart ν x - ε ≤ barrier ν κ m (r • x) / r := by
  have hk := h.curve_pos
  have hm := h.margin
  have hxr : ‖r • x‖ ≤ 2*r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm]; gcongr
  have hc := (h.half hν (hxr.trans ht) hn).2.2
  have hl : negativePart ν x ≤ curve ν κ (r • x) / r := by
    refine max_le ?_ (div_nonneg hn hr.le)
    rw [curve_scaled _ _ _ hr]
    linarith only [show 0 ≤ κ*r*‖x‖^2 by positivity]
  have hp := pow_le_pow_left₀ (show 0 ≤ curve ν κ (r • x) from hn)
    (show curve ν κ (r • x) ≤ 4*r by linarith) 2
  rw [le_div_iff₀ hr] at hl
  rw [le_div_iff₀ hr,barrier_eq]
  linarith only [hl,mul_le_mul_of_nonneg_left hp hm.le,mul_le_mul_of_nonneg_right hs hr.le]

lemma point_arithmetic {l y z : ℝ} (hβ : 0 < β) (hh : β ≤ b) (hb : b ≤ β + ε)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 2) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hu : y ≤ b*(l+ε)) (hd : l ≤ ε ∨ b*(l-ε)-y ≤ z) :
    ‖y - β*l‖^2 ≤ 4*(β+1) * (3*(β+1)*ε + z) := by
  have hbe := mul_le_mul_of_nonneg_right (show b ≤ β+1 by linarith) he.le
  have h₀ : y - β*l ≤ 3*(β+1)*ε := by
    linarith only [hu,hbe,mul_le_mul_of_nonneg_right hb hl,
      mul_le_mul_of_nonneg_left hl' he.le,mul_pos hβ he]
  have h₁ : -(y - β*l) ≤ 3*(β+1)*ε + z := by
    rcases hd with hd|hd
    · linarith only [hy,hz,mul_le_mul_of_nonneg_left hd hβ.le,mul_pos hβ he,he]
    · linarith only [hd,mul_le_mul_of_nonneg_right hh hl,hbe,mul_pos hβ he,he]
  have h₂ : |y - β*l| ≤ 4*(β+1) := by
    have ha := mul_le_mul (show b ≤ β+1 by linarith) (show l+ε ≤ 3 by linarith)
      (by positivity) (by positivity)
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hl' hβ.le,mul_nonneg hβ.le hl]
  rw [Real.norm_eq_abs,pow_two]
  exact mul_le_mul h₂ (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by positivity)

end Boundary

end HubbardRegion
