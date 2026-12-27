-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Separate

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j k : ℕ}

lemma disjoint_by_translation {A B : Set (Space d)} (ha : IsCompact A) (hb : IsCompact B) :
    ∃ t : Space d, Disjoint A ((fun x => x + t) ⁻¹' B) := by
  obtain ⟨a, ha'⟩ := ha.exists_bound_of_continuousOn (continuousOn_id)
  obtain ⟨b, hb'⟩ := hb.exists_bound_of_continuousOn (continuousOn_id)
  let i : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  let t : Space d := EuclideanSpace.single i (|a| + |b| + 1)
  have ht : a + b < ‖t‖ := by
    have hnorm : ‖t‖ = abs (|a| + |b| + 1) := by simp [t]
    rw [hnorm]
    linarith [le_abs_self a, le_abs_self b, le_abs_self (|a| + |b| + 1)]
  refine ⟨t, Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hnorm : ‖t‖ ≤ ‖x + t‖ + ‖x‖ := by
    simpa using norm_sub_le (x + t) x
  have hx' : ‖x‖ ≤ a := ha' x hx
  have hy' : ‖x + t‖ ≤ b := hb' (x+t) hy
  linarith

lemma disconnected_union {X : Type} [TopologicalSpace X] {A B : Set X}
    (ha : IsClosed A) (hb : IsClosed B) (hdis : Disjoint A B)
    (hna : A.Nonempty) (hnb : B.Nonempty) : ¬ IsConnected (A ∪ B) := by
  intro hc
  have h := isPreconnected_closed_iff.mp hc.2 A B ha hb Set.Subset.rfl
    (hna.mono (Set.subset_inter Set.subset_union_left Set.Subset.rfl))
    (hnb.mono (Set.subset_inter Set.subset_union_right Set.Subset.rfl))
  obtain ⟨x, _, hx, hy⟩ := h
  exact Set.disjoint_left.mp hdis hx hy

/-- Strict binding on the whole space follows from attainment at the two
smaller counts and the support assertion at all three counts. -/
theorem strict_pair (hj : Attained (whole d) j) (hk : Attained (whole d) k)
    (hcj : ConnectedMinimizers (whole d) j) (hck : ConnectedMinimizers (whole d) k)
    (hcjk : ConnectedMinimizers (whole d) (j+k)) :
    cost (whole d) (j+k) < cost (whole d) j + cost (whole d) k := by
  obtain ⟨F, hf⟩ := hj
  obtain ⟨G, hg⟩ := hk
  obtain ⟨ha, hna, hea⟩ := hcj F hf
  obtain ⟨hb, _, heb⟩ := hck G hg
  obtain ⟨t, ht⟩ := disjoint_by_translation ha hb
  have hshift := shift_minimizes hg heb.symm t
  obtain ⟨hb', hnb, heb'⟩ := hck (shift G t) hshift
  have hdis := ht.mono_right (shift_support_subset heb.symm t)
  obtain ⟨hf', he, hs⟩ := join_energy hf.1 hshift.1 hea.symm heb'.symm hdis
  refine strict_of_separated_competitor hcjk _ hf' ?_ ?_
  · rw [he, hf.2, hshift.2]
  · rw [hs]
    exact disconnected_union ha.isClosed hb'.isClosed hdis hna.1 hnb.1

theorem strict_binding_of_connected
    (ha : ∀ j : ℕ, 1 ≤ j → Attained (whole d) j)
    (hc : ∀ j : ℕ, 1 ≤ j → ConnectedMinimizers (whole d) j) :
    StrictBinding d := by
  intro j k hj hk
  exact strict_pair (ha j hj) (ha k hk) (hc j hj) (hc k hk) (hc (j+k) (by omega))

theorem binding_of_connected_and_limits (d : Dim) (h : LimitTheorem d)
    (hc : ∀ j : ℕ, 1 ≤ j → ConnectedMinimizers (whole d) j) : BindingCorollary d :=
  binding_from_energy_and_strict d (fun j hj => (h j hj).1.2)
    (strict_binding_of_connected (fun j hj => (h j hj).1.1) hc)

end HubbardRegion
