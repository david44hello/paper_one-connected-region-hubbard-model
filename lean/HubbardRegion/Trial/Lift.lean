-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Profile

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V]
namespace Profile
variable (p : Profile d) (e : Lattice d →+ V)

def lifted (a : Fin d.toNat) (x : V) :=
  ∑ z ∈ p.core, if e z = x then p.q a z else 0

def Clean := Set.InjOn e (↑p.frame : Set (Lattice d))

lemma evaluation (a : Fin d.toNat) (z : Lattice d)
    (h : ∀ w ∈ p.core, e w = e z → w = z) :
    p.lifted e a (e z) = p.q a z := by
  unfold lifted
  rw [Finset.sum_eq_single z]
  · exact ite_eq_left rfl
  · intro w hw hn
    exact ite_eq_right fun he => hn (h w hw he)
  · intro hz
    have hh : p.q a z = 0 := Classical.byContradiction fun h => hz (p.inside h)
    simp [hh]

lemma on_frame (h : p.Clean e) (a : Fin d.toNat) {z : Lattice d} (hz : z ∈ p.frame) :
    p.lifted e a (e z) = p.q a z :=
  p.evaluation e a z fun _ hw => h (p.core_sub hw) hz

lemma on_previous (h : p.Clean e) (a c : Fin d.toNat) {z : Lattice d} (hz : z ∈ p.frame) :
    p.lifted e a (e z - e (ez c)) = p.q a (z - ez c) := by
  rw [← map_sub]
  refine p.evaluation e a _ fun w hw he => ?_
  have hh : w + ez c = z := h (p.translate hw c) hz
    (by rw [map_add,he,map_sub,sub_add_cancel])
  exact eq_sub_iff_add_eq.mpr hh

lemma vanishes (a : Fin d.toNat) {x : V} (hx : x ∉ p.core.image e) :
    p.lifted e a x = 0 :=
  Finset.sum_eq_zero fun w hw => ite_eq_right fun he => hx (Finset.mem_image.mpr ⟨w,hw,he⟩)

lemma difference (h : p.Clean e) (a c : Fin d.toNat) {z : Lattice d} (hz : z ∈ p.frame)
    (hz0 : z ≠ 0) (hz1 : z ≠ ez c) :
    p.lifted e a (e z - e (ez c)) - p.lifted e a (e z) = turnDiff p.q z c a := by
  rw [p.on_previous e h _ _ hz,p.on_frame e h a hz,turnDiff,
    ite_eq_right (not_or.mpr ⟨hz0,hz1⟩)]

end Profile

end Trial

end HubbardRegion
