-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Nearest

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth
open scoped Pointwise
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] [AddCommGroup X]
  {D : Geometry d X} {A B : Set X} {p v : Space d} {R : ℝ}


lemma Nearest.separates (h : Additive D) (hv : Nearest D A B v)
    {p q : Space d} (hp : D.cover p ∈ A) (hq : D.cover q ∈ B) :
    ‖v‖ ≤ dist p q := by
  rw [dist_comm,dist_eq_norm]
  exact hv.2 (q-p) ⟨_,hq,_,hp,(h.sub q p).symm⟩

lemma Nearest.rev (h : Additive D) (hv : Nearest D A B v) : Nearest D B A (-v) := by
  rw [Nearest,norm_neg]
  refine ⟨hv.1,?_⟩
  rintro u ⟨a,ha,b,hb,he⟩
  rw [← norm_neg u]
  refine hv.2 _ ⟨b,hb,a,ha,?_⟩
  have hh := h.sub 0 u
  rw [zero_sub,h.zero,zero_sub,← he,neg_sub] at hh
  exact hh.symm

lemma half_gap (h : Additive D) (hv : Nearest D A B v)
    (hp : D.cover p ∈ A) (hq : D.cover (p+v) ∈ B)
    {ν : Space d} (hν : ‖ν‖ = 1) (he : ‖v‖ • ν = v) :
    Disjoint (localBall D (p + (‖v‖/4) • ν) (‖v‖/4)) (A ∪ B) := by
  set r := ‖v‖/4
  have hr : 0 < r := div_pos hv.1 (by norm_num)
  have hv' : (4*r) • ν = v := by rw [show 4*r = ‖v‖ by unfold r; ring,he]
  have h₁ : dist p (p + r • ν) = r := by
    rw [dist_eq_norm,show p - (p + r • ν) = -(r • ν) by abel, norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr,hν,mul_one]
  have h₂ : dist (p + r • ν) (p + v) = 3*r := by
    rw [dist_add_left,dist_eq_norm,← hv',← sub_smul,norm_smul,
      Real.norm_eq_abs,abs_of_neg (by linarith),hν,mul_one]
    ring
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ (ha|hb)
  · have hlen := hv.separates h ha hq
    rw [Metric.mem_ball] at hx
    have hh := dist_triangle x (p+r • ν) (p+v)
    linarith [show 4*r = ‖v‖ by unfold r; ring]
  · have hlen := hv.separates h hp hb
    rw [Metric.mem_ball,dist_comm] at hx
    have hh := dist_triangle p (p+r • ν) x
    linarith [show 4*r = ‖v‖ by unfold r; ring]

end Touch

end HubbardRegion
