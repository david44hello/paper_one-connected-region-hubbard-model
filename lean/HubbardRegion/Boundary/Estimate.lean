-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Scaled
public import HubbardRegion.Boundary.Point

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


variable (h : Setup ν κ m R c C M K U v)
include h

lemma Setup.point (hr : 0 < r) (hA : 2 < A) (ha : 0 < a)
    (hc : ∀ y : Space d, ‖y‖ ≤ 2 → y ∉ cap ν A a → negativePart ν y ≤ ε)
    (hβ : 0 < β) (hb : β ≤ b) (hb' : b ≤ β + ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hx : ‖x‖ ≤ 2)
    (hR : 6*(A*r) ≤ R) (hs : 4*κ*r ≤ ε) (ht : 16*m*r ≤ ε)
    (hu : Bound ν κ m v b (3*(A*r))) (hz : 0 ≤ defect ν κ m b v A a r x) :
    ‖v (r • x)/r - β*negativePart ν x‖^2 ≤
      4*(β+1) * (3*(β+1)*ε + defect ν κ m b v A a r x) := by
  have hA' : 0 < A := by linarith
  have hx' : ‖r • x‖ ≤ 2*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm]; gcongr
  have htr : 2*r ≤ 3*(A*r) := by nlinarith
  have hR' : 2*r ≤ R := by nlinarith
  have hin : r • x ∈ U := h.inside (by simpa using hx'.trans hR')
  have hh := h.upper.bound _ hin
  have hp := plane_bounds h.ext.unit hx
  have hn := hβ.le.trans hb
  refine point_arithmetic hβ hb hb' hε hε' hp.1 hp.2 (div_nonneg hh.1 hr.le) hz ?_ ?_
  · by_cases hm : r • x ∈ Root ν κ
    · have h₁ := hu _ (hx'.trans htr) hm
      have h₂ := (h.small.half h.ext.unit (hx'.trans hR') hm).2.1
      refine (div_le_div_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left h₂ hn)) hr.le).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (scaled_upper h.ext.positive hr hx hs) hn
    rw [h.ext.zero hin hm,zero_div]
    exact mul_nonneg hn (add_nonneg hp.1 hε.le)
  by_cases hxcap : x ∈ cap ν A a
  · right
    have hlow := scaled_lower h.small h.ext.unit hr hx hR' ht (h.scaled_cap hr hA' ha hxcap).2
    rw [defect,Set.indicator_of_mem hxcap,sub_div,mul_div_assoc]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hlow hn) le_rfl
  exact Or.inl (hc x hx hxcap)

end Boundary

end HubbardRegion
