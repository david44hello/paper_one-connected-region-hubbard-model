-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Improve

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


variable {δ : ℝ} (h : Setup ν κ m R c C M K U v)
include h

lemma Setup.slope_drop (ht : 0 < t) (hsmall : 6*t ≤ R)
    (ha : 0 < α) (he : α*t^2 = L) (hl : 3 ≤ α * (a*t)^2)
    (ha' : 0 < a) (hδ : 0 < δ) (hδ' : δ ≤ c/4) (hb : c/2 ≤ b)
    (hu : Bound ν κ m v b (3*t))
    (hgap : ∀ x, ‖x+t • ν‖ ≤ a*t → δ*(6*t) ≤ b*barrier ν κ m x - v x) :
    b - δ * amplitude L ∈ Slopes ν κ m R v := by
  have hL : 0 < L := by rw [← he]; positivity
  have hlower := mul_le_of_le_one_right hδ.le (amplitude_le_one L hL)
  refine ⟨by linarith [h.small.slope],t/2,⟨half_pos ht,by linarith⟩,?_⟩
  intro x hx hn
  have hx' := norm_add_le x (t • ν)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,h.ext.unit] at hx'
  have hh := h.annulus ht hsmall ha he hl ha' hδ hδ' hb hu hgap x (by linarith) hn
  refine hh.trans ?_
  rw [comp_apply,sub_mul,mul_assoc,mul_comm (amplitude L)]
  have hhalf := h.small.half h.ext.unit (show ‖x‖ ≤ R by linarith) hn
  have hn' : 0 ≤ curve ν κ x := hn
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hhalf.2.1 (cutoff_lower h.ext.unit ht ha he hx) (amplitude_pos hL).le hn')
    hδ.le) _

/-- At every sufficiently small scale the difference from an almost
optimal barrier must be small somewhere near the inward normal. -/
lemma Setup.signal {β : ℝ} (hb : ∀ b ∈ Slopes ν κ m R v, β ≤ b)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ b ∈ Slopes ν κ m R v, b < β + ε)
    (ha : 0 < a) (hδ : 0 < δ) (hδ' : δ ≤ c/4) :
    ∃ b r, 0 < r ∧ r ≤ R ∧ Bound ν κ m v b r ∧ c/2 ≤ b ∧ β ≤ b ∧ b ≤ β + δ ∧
      ∀ t : ℝ, 0 < t → 6*t ≤ r → ∃ z, ‖z + t • ν‖ ≤ a*t ∧
        b*barrier ν κ m z - v z < δ*(6*t) := by
  let L := 3 / a^2
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨b,hbs,hb'⟩ := hnear (δ * amplitude L) (mul_pos hδ (amplitude_pos hL))
  have hbc := h.slope_lower hbs
  have hβ := hb b hbs
  obtain ⟨_,r,hr,hu⟩ := hbs
  refine ⟨b,r,hr.1,hr.2,hu,hbc,hβ,hb'.le.trans
    (by linarith [mul_le_of_le_one_right hδ.le (amplitude_le_one L hL)]),?_⟩
  intro t ht htr
  let α := L/t^2
  have hα : 0 < α := by unfold α; positivity
  have he : α*t^2 = L := div_mul_cancel₀ _ (by positivity)
  have hl : 3 = α * (a*t)^2 := by unfold α L; field_simp
  by_contra! hgap
  have hu' : Bound ν κ m v b (3*t) := fun x hx => hu x (by linarith)
  have hh := h.slope_drop ht (htr.trans hr.2) hα he hl.le ha hδ hδ' hbc hu' hgap
  linarith [hb _ hh]

end Boundary

end HubbardRegion
