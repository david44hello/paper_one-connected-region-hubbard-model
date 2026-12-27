-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Annulus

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


variable {δ : ℝ}

def comparison (ν : Space d) (κ m b δ t α L : ℝ) :=
  b • barrier ν κ m - δ • shave ν κ t α L

lemma comp_smooth (ν : Space d) (κ m b δ t α L : ℝ) :
    ContDiff ℝ ∞ (comparison ν κ m b δ t α L) :=
  (smooth_scale (barrier_smooth _ _ _) b).sub (smooth_scale (shave_smooth _ _ _ _ _) δ)

lemma comp_apply (ν x : Space d) (κ m b δ t α L : ℝ) :
    comparison ν κ m b δ t α L x = b * barrier ν κ m x - δ * (curve ν κ x * cutoff ν t α L x) :=
  rfl

lemma Small.comp_positive (h : Small κ m R c C d) (hν : ‖ν‖ = 1)
    (hb : c/2 ≤ b) (ha : 0 < α) (hδ : 0 < δ) (hδ' : δ ≤ c/4)
    (hx : ‖x‖ ≤ R) (hn : x ∈ Root ν κ) (t L : ℝ) :
    0 ≤ comparison ν κ m b δ t α L x := by
  have hm := (h.half hν hx hn).1
  have hg : 0 ≤ curve ν κ x := hn
  have ht := mul_le_of_le_one_right hg (cutoff_le ha ν x t L)
  have hh := h.slope
  rw [comp_apply,sub_nonneg]
  calc
    _ ≤ c/4 * curve ν κ x := (mul_le_mul_of_nonneg_left ht hδ.le).trans
      (mul_le_mul_of_nonneg_right hδ' hg)
    _ = c/2 * (curve ν κ x / 2) := by ring
    _ ≤ _ := mul_le_mul hb hm (by positivity) (by linarith)

lemma Small.comp_strict (h : Small κ m R c C d) (hν : ‖ν‖ = 1) (hC : 0 < C)
    (hb : c/2 ≤ b) (ht : 0 < t) (ht' : 6*t ≤ R) (ha : 0 < α) (hδ : 0 < δ)
    (he : α * t^2 = L) (hl : 3 ≤ α * ‖x + t • ν‖^2)
    (hx : ‖x+t • ν‖ ≤ 2*t) (hn : x ∈ Root ν κ) :
    lap (comparison ν κ m b δ t α L) x < -C := by
  have hk := h.curve_pos
  have hκ : 15*κ*t ≤ 1 := by linarith [h.radius,mul_le_mul_of_nonneg_left ht' hk.le]
  have hpos := shave_nonneg hν ht hk hκ ha he hl hx hn
  rw [comparison,lap_sub (smooth_scale (barrier_smooth _ _ _) _)
    (smooth_scale (shave_smooth _ _ _ _ _) _),lap_scale (shave_smooth _ _ _ _ _)]
  exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg hδ.le hpos))
    (h.super hν hC (by linarith [shifted_small hν ht hx]) hn hb)

end Boundary

end HubbardRegion
