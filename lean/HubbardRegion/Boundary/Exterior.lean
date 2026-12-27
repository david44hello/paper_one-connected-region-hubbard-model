-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Quadratic
public import HubbardRegion.Boundary.Mean

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

/-- The paraboloid has strictly more curvature than the excluded ball.
On the possible support the excess curvature gives a quadratic margin. -/
structure Exterior (ν : Space d) (κ : ℝ) (U : Set (Space d)) (v : Space d → ℝ) : Prop where
  unit : ‖ν‖ = 1
  positive : 0 < κ
  clear : ∀ x ∈ U, curve ν κ x < ‖x‖^2 → v x = 0

lemma exterior (h : Upper U v C M K) (ho : IsOpen U) (hν : ‖ν‖ = 1)
    (hz : (∀ᵐ x ∂volume.restrict U, 0 ≤ ⟪x,ν⟫_ℝ → v x = 0) ∨
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᵐ x ∂volume.restrict (U ∩ Metric.ball (ρ • ν) ρ), v x = 0) :
    ∃ κ : ℝ, Exterior ν κ U v := by
  rcases hz with hz|⟨ρ,hρ,hz⟩
  · let V := U ∩ {x | 0 < ⟪x,ν⟫_ℝ}
    have hv : IsOpen V := ho.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have he : ∀ᵐ x ∂volume.restrict V, v x = 0 := by
      filter_upwards [ae_restrict_mem hv.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (show V ⊆ U from Set.inter_subset_left) hz] with x hx hx'
      exact hx' (le_of_lt hx.2)
    refine ⟨1,hν,one_pos,fun x hx hl => h.zero V Set.inter_subset_left hv he x ⟨hx,?_⟩⟩
    rw [curve_eq] at hl
    change 0 < ⟪x,ν⟫_ℝ
    linarith
  · refine ⟨1 + 1/(2*ρ),hν,by positivity,fun x hx hl => h.zero _ Set.inter_subset_left
      (ho.inter Metric.isOpen_ball) hz x ⟨hx,?_⟩⟩
    rw [curve_eq,add_mul,one_mul] at hl
    have hh : ‖x‖^2 < 2 * ρ * ⟪x,ν⟫_ℝ := by
      rw [← div_lt_iff₀' (by positivity : 0 < 2*ρ),div_eq_inv_mul]
      rw [one_div] at hl
      linarith
    rw [Metric.mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hρ.le,norm_sub_sq_real,
      real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hν]
    linarith

def Root (ν : Space d) (κ : ℝ) := {x | 0 ≤ curve ν κ x}

lemma root_closed (ν : Space d) (κ : ℝ) : IsClosed (Root ν κ) :=
  isClosed_le continuous_const (curve_smooth ν κ).continuous

lemma Exterior.zero (h : Exterior ν κ U v) (hx : x ∈ U) (hn : x ∉ Root ν κ) : v x = 0 :=
  h.clear _ hx ((lt_of_not_ge hn).trans_le (sq_nonneg _))

lemma curve_abs (hν : ‖ν‖ = 1) (hk : 0 < κ) (hsmall : κ * ‖x‖ ≤ 1) :
    |curve ν κ x| ≤ 2 * ‖x‖ := by
  have hi := abs_real_inner_le_norm x ν
  rw [hν,mul_one] at hi
  rw [curve_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ κ * ‖x‖^2)]
  nlinarith only [hi,mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)]

structure Small (κ m R c C : ℝ) (d : Dim) : Prop where
  pos : 0 < R
  curve_pos : 0 < κ
  margin : 0 < m
  slope : 0 < c
  radius : κ * R ≤ 1/4
  thin : m * (2 * R) ≤ 1/2
  strict : κ * (2 * d.toNat) - m/2 < -(2*C/c)

lemma Small.half (h : Small κ m R c C d) (hν : ‖ν‖ = 1) (hx : ‖x‖ ≤ R)
    (hn : x ∈ Root ν κ) : curve ν κ x / 2 ≤ barrier ν κ m x ∧
      barrier ν κ m x ≤ curve ν κ x ∧ curve ν κ x ≤ 2*‖x‖ := by
  have h₁ := (le_abs_self _).trans (curve_abs hν h.curve_pos
    ((mul_le_mul_of_nonneg_left hx h.curve_pos.le).trans (by linarith [h.radius])))
  have h₂ := (mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left hx (by norm_num))) h.margin.le).trans h.thin
  have hz : 0 ≤ curve ν κ x := hn
  rw [barrier_eq]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h₂ hz],
    mul_le_of_le_one_right hz (sub_le_self _ (mul_nonneg h.margin.le hz)),h₁⟩

end Boundary

end HubbardRegion
