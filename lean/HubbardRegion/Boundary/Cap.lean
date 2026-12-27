-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Deficit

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

def cap (ν : Space d) (A a : ℝ) := Metric.ball (-(A • ν)) ((1-4*a)*A)

lemma choose_cap (hν : ‖ν‖ = 1) (hε : 0 < ε) :
    ∃ A a : ℝ, 2 < A ∧ 0 < a ∧ a < 1/4 ∧
      ∀ x : Space d, ‖x‖ ≤ 2 → x ∉ cap ν A a → negativePart ν x ≤ ε := by
  obtain ⟨A,hA⟩ := exists_gt (max 2 (4/ε))
  have hA' := (le_max_left _ _).trans_lt hA
  have hpos : 0 < A := by linarith
  have hp := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hA)
  let a := 1/(4*A^2)
  have ha : a < 1/4 := by
    unfold a
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨A,a,hA',by unfold a; positivity,ha,fun x hx hn => ?_⟩
  rw [cap,Metric.mem_ball,dist_eq_norm,sub_neg_eq_add,not_lt] at hn
  have hh := pow_le_pow_left₀ (mul_nonneg (by linarith) hpos.le) hn 2
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,hν,real_inner_smul_right] at hh
  have he : (1-4*a)*A = A - A⁻¹ := by unfold a; field_simp
  rw [he] at hh
  refine max_le ?_ hε.le
  by_contra! h
  have hl := mul_lt_mul_of_pos_left h hpos
  have hx' := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hh' : (A-A⁻¹)^2 = A^2 - 2 + (A⁻¹)^2 := by
    rw [sub_sq, mul_assoc, mul_inv_cancel₀ hpos.ne']; ring
  rw [hh'] at hh
  linarith only [hh,hx',hl,hp,sq_nonneg (A⁻¹)]

lemma cap_mem :
    x ∈ cap ν A a ↔ ‖x+A • ν‖ < (1-4*a)*A := by
  rw [cap,Metric.mem_ball,dist_eq_norm,sub_neg_eq_add]

lemma cap_scaled (hr : 0 < r) :
    r • x ∈ cap ν (A*r) a ↔ x ∈ cap ν A a := by
  rw [cap_mem,cap_mem,mul_comm A r,mul_smul,← smul_add,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,mul_left_comm (1-4*a),mul_lt_mul_iff_right₀ hr]

lemma cap_shifted (hA : 0 < A) (ha : 0 < a) (hx : x ∈ cap ν A a) :
    ‖x + A • ν‖ ≤ A := by
  rw [cap_mem] at hx
  linarith only [hx,mul_pos hA ha]

def defect (ν : Space d) (κ m b : ℝ) (v : Space d → ℝ) (A a r : ℝ) :=
  (cap ν A a).indicator (fun x => (b * barrier ν κ m (r • x) - v (r • x))/r)

lemma defect_integral (ν : Space d) (κ m b : ℝ) (v : Space d → ℝ)
    (A a : ℝ) (hr : 0 < r) :
    (∫ x, defect ν κ m b v A a r x) =
      (r^d.toNat)⁻¹ * (∫ x in cap ν (A*r) a, b * barrier ν κ m x - v x) / r := by
  let f := (cap ν (A*r) a).indicator (fun x => b * barrier ν κ m x - v x)
  have he (x) : defect ν κ m b v A a r x = f (r • x) / r := by
    by_cases hm : x ∈ cap ν A a
    · simp [defect,f,hm,(cap_scaled hr).mpr hm]
    simp [defect,f,hm,mt (cap_scaled hr).mp hm]
  simp_rw [he]
  rw [integral_div,scale_integral hr,smul_eq_mul]
  unfold f cap
  rw [integral_indicator Metric.isOpen_ball.measurableSet]

end Boundary

end HubbardRegion
