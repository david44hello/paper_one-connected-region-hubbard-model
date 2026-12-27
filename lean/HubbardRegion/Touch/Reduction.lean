-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Tangent

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

def ExcludesTangent (d : Dim) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    (D : Geometry d X) [IsLocallyFiniteMeasure D.vol] (R : ℝ), Atlas D R → 0 < R →
      ∀ j : ℕ, 1 ≤ j → ¬ Tangent D j

lemma connected [AddCommGroup X] [TopologicalSpace X] [T2Space X] [IsTopologicalAddGroup X]
    [BorelSpace X] [HereditarilyLindelofSpace X] [D.vol.IsAddRightInvariant]
    [IsLocallyFiniteMeasure D.vol] (hd : Atlas D R) (hR : 0 < R) (h : Additive D)
    (hj : 1 ≤ j) (he : Existence D j) (hc : EveryContact D j)
    (ht : ExcludesTangent d) (F : Field d X j) (hf : Minimizes D F) :
    IsConnected (support D F) := by
  let : NeZero j := ⟨by omega⟩
  obtain ⟨hk,hz⟩ := he.2 F hf
  have he' := (support_agrees D F hz).symm
  refine ⟨support_nonempty hf.1.1 he',?_⟩
  by_contra hn
  obtain ⟨A,B,ha,hb,hna,hnb,hab,hs⟩ := preconnected_split hk hn
  obtain ⟨p,hp⟩ := tangent_of_split hd hR h hc hf he' ha hb hna hnb hab hs
  let : IsLocallyFiniteMeasure (center D p).vol := ‹IsLocallyFiniteMeasure D.vol›
  exact ht X (center D p) R (recenter_atlas hd p) hR j hj hp

theorem connected_from_contact (d : Dim) (ht : ExcludesTangent d)
    (he : ∀ j : ℕ, 1 ≤ j → Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j)
    (hc : ∀ j : ℕ, 1 ≤ j → EveryContact (whole d) j ∧ ∀ l, EveryContact (periodic d l) j) :
    ConnectedTheorem d := by
  apply connected_from_support he
  intro j hj
  constructor
  · let : IsLocallyFiniteMeasure (whole d).vol := by unfold whole; dsimp; infer_instance
    let : (whole d).vol.IsAddRightInvariant := by unfold whole; dsimp; infer_instance
    exact connected (whole_atlas d) one_pos (fun _ _ => rfl) hj (he j hj).1 (hc j hj).1 ht
  · intro l
    let : IsFiniteMeasure (periodic d l).vol :=
      ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
    let : (periodic d l).vol.IsAddRightInvariant := by unfold periodic; dsimp; infer_instance
    have ha : Additive (periodic d l) := fun x y => by ext i; simp [periodic]
    exact connected (torus_atlas d l) (lt_min one_pos (div_pos l.property (by norm_num)))
      ha hj ((he j hj).2 l) ((hc j hj).2 l) ht

theorem connected_from_section_two (d : Dim) (ht : ExcludesTangent d)
    (hh : SectionTwo d) : ConnectedTheorem d :=
  connected_from_contact d ht (fun j hj => (hh.2 j hj).2.2.2.1)
    (fun j hj => contact_from_regularity d j hj (hh.2 j hj).2.1 hh.1)

end Touch

end HubbardRegion
