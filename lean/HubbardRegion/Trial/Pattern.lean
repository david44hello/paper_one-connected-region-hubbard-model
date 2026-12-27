-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Lift
public import HubbardRegion.Trial.Gram

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V]

structure Directions (d : Dim) (V : Type) where
  base : V → Spinor
  slope : Fin d.toNat → V → Spinor
  unit : ∀ x, ‖base x‖ = 1
  perp : ∀ a z, ⟪base z,slope a z⟫_ℂ = 0

namespace Profile
variable (p : Profile d) (e : Lattice d →+ V) (h : ℝ) (u : Directions d V)

def rotation : Rotation V where
  base := u.base
  turn x z := h • ∑ a, p.lifted e a (z-x) • u.slope a z
  unit := u.unit
  perp x z := by simp [inner_sum,u.perp]

lemma missing {x z : V} (hz : z-x ∉ p.core.image e) :
    (p.rotation e h u).turn x z = 0 := by
  simp [rotation,fun a => p.vanishes e a hz]

open Classical in
lemma sites [Fintype V] (x : V) :
    (Finset.univ.filter fun z => (p.rotation e h u).turn x z ≠ 0).card ≤ p.core.card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun z => e z + x) (s := p.core))
  intro z hz
  by_contra hn
  apply (Finset.mem_filter.mp hz).2
  apply p.missing e h u
  intro hh
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hh
  exact hn (Finset.mem_image.mpr ⟨w,hw,eq_sub_iff_add_eq.mp he⟩)

def strength (a : Fin d.toNat) := ∑ z ∈ p.core, |p.q a z|

lemma lifted_le (a : Fin d.toNat) (x : V) : |p.lifted e a x| ≤ p.strength a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

def costBound (M : ℝ) := ∑ a, p.strength a * M

lemma bound {M : ℝ} (hh : 0 ≤ h) (hu : ∀ a z, ‖u.slope a z‖ ≤ M)
    (x z : V) : ‖(p.rotation e h u).turn x z‖ ≤ h * p.costBound M := by
  simp only [rotation,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)) hh
  rw [norm_smul,Real.norm_eq_abs]
  have hs := p.lifted_le e a (z-x)
  exact mul_le_mul hs (hu a z) (norm_nonneg _) ((abs_nonneg _).trans hs)

lemma counted [Fintype V] {j : ℕ} {M : ℝ} (hh : 0 ≤ h) (hu : ∀ a z, ‖u.slope a z‖ ≤ M)
    (hm : 0 ≤ M) (hs : (j:ℝ)*(h*p.costBound M) ≤ 1) :
    (p.rotation e h u).small j p.core.card ((j:ℝ)*(h*p.costBound M)) := by
  have h0 : 0 ≤ p.costBound M :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hm
  refine ⟨⟨by positivity,hs⟩,fun X hx z => ?_,p.sites e h u⟩
  unfold Rotation.correction
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul X _ (h*p.costBound M)
    (fun x _ => p.bound e h u hh hu x z)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity)

lemma endpoint (hc : p.Clean e) (x : V) (c : Fin d.toNat) :
    (p.rotation e h u).first (x+e (ez c)) x =
    u.base x + h • ∑ a, p.q a (-ez c) • u.slope a x := by
  have he : x - (x+e (ez c)) = e (-ez c) := by rw [map_neg]; abel
  simp only [Rotation.first,rotation,he,fun a => p.on_frame e hc a (p.shifts c).2]

lemma endpoint' (hc : p.Clean e) (x : V) (c : Fin d.toNat) :
    (p.rotation e h u).first x (x+e (ez c)) =
    u.base (x+e (ez c)) + h • ∑ a, p.q a (ez c) • u.slope a (x+e (ez c)) := by
  simp only [Rotation.first,rotation,add_sub_cancel_left,fun a => p.on_frame e hc a (p.shifts c).1]

end Profile

end Trial

end HubbardRegion
