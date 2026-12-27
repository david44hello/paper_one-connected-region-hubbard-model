-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Pattern

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]

namespace Profile
variable (p : Profile d) (e : Lattice d →+ V) (h : ℝ) (u : Directions d V)

def grad (c : Fin d.toNat) (w : Lattice d) (z : V) :=
  ∑ a, turnDiff p.q w c a • u.slope a z

lemma tail_step (hc : p.Clean e) (x : V) (c : Fin d.toNat) (w : Lattice d)
    (hw : w ∈ p.frame) (hz : x+e w ∈ common x (x+e (ez c))) :
    let U := p.rotation e h u
    U.turn (x+e (ez c)) (x+e w) - U.turn x (x+e w) =
      h • p.grad u c w (x+e w) := by
  have h0 : w ≠ 0 := by
    intro he
    apply (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    rw [he,map_zero,add_zero]
  have h1 : w ≠ ez c := fun he => (Finset.mem_erase.mp hz).1 (by rw [he])
  simp only [rotation,add_sub_add_left_eq_sub,add_sub_cancel_left,← smul_sub,
    ← Finset.sum_sub_distrib,← sub_smul,fun a => p.difference e hc a c hw h0 h1,grad]

lemma no_tail (x : V) (c : Fin d.toNat) {z : V}
    (hz : z ∉ p.frame.image (fun w => x + e w)) :
    (p.rotation e h u).turn (x+e (ez c)) z - (p.rotation e h u).turn x z = 0 := by
  have h1 : z - x ∉ p.core.image e := by
    intro hw
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hw
    exact hz (Finset.mem_image.mpr ⟨w,p.core_sub hw,by rw [he,add_sub_cancel]⟩)
  have h2 : z - (x+e (ez c)) ∉ p.core.image e := by
    intro hw
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hw
    exact hz (Finset.mem_image.mpr ⟨_,p.translate hw c,by rw [map_add,he]; abel⟩)
  rw [p.missing e h u h1,p.missing e h u h2,sub_self]

lemma tail_total (hc : p.Clean e) (x : V) (c : Fin d.toNat) :
    (p.rotation e h u).tail x (x + e (ez c)) ≤
      h^2 * ∑ w ∈ p.frame, ‖p.grad u c w (x+e w)‖^2 := by
  let U := p.rotation e h u
  let J := common x (x+e (ez c))
  let g := fun z => if z ∈ J then ‖U.turn (x+e (ez c)) z - U.turn x z‖^2 else 0
  have he : U.tail x (x+e (ez c)) = ∑ z, g z := by
    simp [g,Rotation.tail,J,← Finset.sum_filter]
  have hi : Set.InjOn (fun w => x+e w) (↑p.frame : Set (Lattice d)) :=
    fun _ hw _ hw' hh => hc hw hw' (add_left_cancel hh)
  rw [he,← Finset.sum_subset (Finset.subset_univ (p.frame.image fun w => x+e w)) ?_,
    Finset.sum_image hi, Finset.mul_sum]
  · refine Finset.sum_le_sum fun w hw => ?_
    unfold g
    split
    · rename_i hh
      unfold U
      rw [p.tail_step e h u hc x c w hw hh,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  intro z _ hz
  simp [g,U,p.no_tail e h u x c hz]
end Profile
end Trial

end HubbardRegion
