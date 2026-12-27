-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Small

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

structure Setup (ν : Space d) (κ m R c C M K : ℝ) (U : Set (Space d))
    (v : Space d → ℝ) : Prop where
  open_set : IsOpen U
  inside : Metric.closedBall 0 R ⊆ U
  small : Small κ m R c C d
  ext : Exterior ν κ U v
  upper : Upper U v C M K
  forcing : 0 < C
  constant : 0 < K
  growth : ∀ r, 0 < r → r ≤ R → ∀ a < c*r, ∃ x ∈ Metric.ball 0 r, a < v x

def Bound (ν : Space d) (κ m : ℝ) (v : Space d → ℝ) (b r : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ r → x ∈ Root ν κ → v x ≤ b * barrier ν κ m x

def Slopes (ν : Space d) (κ m R : ℝ) (v : Space d → ℝ) :=
  {b : ℝ | 0 ≤ b ∧ ∃ r ∈ Set.Ioc (0:ℝ) R, Bound ν κ m v b r}

variable (h : Setup ν κ m R c C M K U v)
include h

lemma Setup.initial : (Slopes ν κ m R v).Nonempty := by
  have hR := h.small.pos
  have hc := h.small.slope
  obtain ⟨b,hb⟩ := exists_gt (max (c/2) (2*M/R^2))
  have hbc := (le_max_left _ _).trans hb.le
  have hb' : 0 < b := (half_pos hc).trans_le hbc
  have hm := (div_le_iff₀ (pow_pos hR 2)).mp ((le_max_right _ _).trans hb.le)
  let S := Metric.closedBall (0 : Space d) R ∩ Root ν κ
  have hk : IsCompact S := (isCompact_closedBall _ _).inter_right (root_closed ν κ)
  have hu : S ⊆ U := Set.inter_subset_left.trans h.inside
  have hq := smooth_scale (barrier_smooth ν κ m) b
  have hl : ∀ x ∈ S, v x ≤ (b • barrier ν κ m) x := by
    apply h.upper.compare hk hu hq
    intro x hx hh
    change b * barrier ν κ m x < v x at hh
    have hx' : ‖x‖ ≤ R := by simpa using hx.1
    have hbar := (h.small.half h.ext.unit hx' hx.2).1
    have hn : 0 ≤ curve ν κ x := hx.2
    have hp : 0 < v x := lt_of_le_of_lt (mul_nonneg hb'.le (by linarith)) hh
    have hs : ‖x‖^2 ≤ curve ν κ x := le_of_not_gt fun hlt =>
      hp.ne' (h.ext.clear x (hu hx) hlt)
    have hi : ‖x‖ < R := by
      apply lt_of_le_of_ne hx'
      intro he
      rw [he] at hs
      linarith only [hm,hh,(h.upper.bound x (hu hx)).2,
        mul_le_mul_of_nonneg_left (show R^2/2 ≤ barrier ν κ m x by linarith) hb'.le]
    refine ⟨h.small.super h.ext.unit h.forcing hx' hx.2 hbc,?_⟩
    filter_upwards [Metric.isOpen_ball.eventually_mem (show x ∈ Metric.ball 0 R by simpa using hi),
      h.ext.extend_max h.open_set (hu hx) hp hq.continuous] with y hy hy'
    exact hy'.imp_left fun hroot => ⟨Metric.ball_subset_closedBall hy,hroot⟩
  exact ⟨b,hb'.le,R,⟨hR,le_rfl⟩,fun x hx hn => hl x ⟨by simpa using hx,hn⟩⟩

lemma Setup.slope_lower (hb : b ∈ Slopes ν κ m R v) : c/2 ≤ b := by
  obtain ⟨hb,r,hr,hbnd⟩ := hb
  by_contra! hbad
  have hh : b * (2*r) < c*r := by nlinarith only [mul_lt_mul_of_pos_right hbad hr.1]
  obtain ⟨x,hx,hv⟩ := h.growth r hr.1 hr.2 _ hh
  have hx' : ‖x‖ < r := by simpa using hx
  have hl := hx'.le.trans hr.2
  by_cases hn : x ∈ Root ν κ
  · obtain ⟨_,hs,ht⟩ := h.small.half h.ext.unit hl hn
    exact hv.not_ge ((hbnd x hx'.le hn).trans (mul_le_mul_of_nonneg_left
      (hs.trans (ht.trans (by linarith))) hb))
  rw [h.ext.zero (h.inside (by simpa using hl)) hn] at hv
  exact hv.not_ge (mul_nonneg hb (mul_nonneg (by norm_num) hr.1.le))

lemma Setup.least :
    ∃ β : ℝ, c/2 ≤ β ∧ (∀ b ∈ Slopes ν κ m R v, β ≤ b) ∧
      ∀ ε : ℝ, 0 < ε → ∃ b ∈ Slopes ν κ m R v, b < β + ε := by
  have hb : c/2 ∈ lowerBounds (Slopes ν κ m R v) := fun _ => h.slope_lower
  exact ⟨sInf (Slopes ν κ m R v),le_csInf h.initial hb,
    fun _ h' => csInf_le ⟨_,hb⟩ h',fun _ he =>
      exists_lt_of_csInf_lt h.initial (lt_add_of_pos_right _ he)⟩

end Boundary

end HubbardRegion
