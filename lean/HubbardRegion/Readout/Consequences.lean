-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Periodic
public import HubbardRegion.Smooth.Result

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


variable {d : Dim} {j : ℕ} {l : Period}

lemma torus_lower_of_one_body (hj : 1 ≤ j) (hp : Readout.OneBody d j) :
    ProjectedLower (periodic d l) j (𝓝 l.val) := by
  have hs := projected_test_state (d := d) hj
  intro t h c hc
  obtain ⟨b, hcb, hbe⟩ := exists_between hc
  have hl := side_eventually_large (l := l) h (max j 100)
  by_contra hfail
  have hbad : ∃ᶠ n in atTop, (t n).scaledY d j ≤ c := by
    intro hgood
    apply hfail
    filter_upwards [hgood] with n hn
    exact lt_of_not_ge hn
  have hex (n : ℕ) : ∃ m, n ≤ m ∧ ∃ ρ : Operators d (t m),
      Projected d j (t m) ρ ∧ scaledState d j (t m) ρ ∈ Set.Icc (0 : ℝ) b := by
    obtain ⟨m, hm, hmL, hmn⟩ :=
      (hbad.and_eventually (hl.and (eventually_ge_atTop n))).exists
    obtain ⟨hj, h100⟩ := max_le_iff.mp hmL
    exact ⟨m, hmn, hs (t m) h100 (hj.trans ((t m).side_le_sites d)) b (hm.trans_lt hcb)⟩
  choose k hk using hex
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => (hk n).1) tendsto_id
  choose ρ hρ using fun n => (hk n).2
  let y := fun n => scaledState d j (t (k n)) (ρ n)
  obtain ⟨e, he, f, hf, hconv⟩ := isCompact_Icc.tendsto_subseq
    (x := y) (fun n => (hρ n).2)
  have h' := hk'.comp hf.tendsto_atTop
  have hmin := Readout.limit_floor (l := l) (t := fun n => t (k (f n)))
    (σ := fun n => ρ (f n)) hj hp
    ⟨h.1.comp h', h.2.comp h'⟩ (fun n => (hρ (f n)).1) hconv
  exact hbe.not_ge (hmin.trans he.2)


/-- The energy, binding and clustering claims do not require the joint spin law.
The open inputs here are the trial upper bound and the one-body estimate. -/
theorem energy_of_one_body (d : Dim)
    (hu : ∀ j : ℕ, 1 ≤ j → TrialUpper (whole d) j atTop ∧
      ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hp : ∀ j : ℕ, 1 ≤ j → Readout.OneBody d j) :
    LimitTheorem d ∧ BindingCorollary d ∧ ∀ j : ℕ, 1 ≤ j → Clustering d j := by
  have hs := (theorem_1_2 d).2
  have hb (j : ℕ) (hj : 1 ≤ j) := Boxes.box_lower hj (Readout.box_states_of_one_body hj (hp j hj))
  have hl := limit_from_variational_steps (d := d)
    (fun j hj => ⟨(lemma_2_5 d j hj).1.1,torus_attained d j⟩)
    (proposition_2_8 d) hu (fun j hj =>
      ⟨large_energy_lower hj hs hb,fun _ => torus_lower_of_one_body hj (hp j hj)⟩)
  exact ⟨hl,corollary_1_3_of_theorems d hl (theorem_1_2 d),
    fun j hj => clustering_of_boxes hj hs (hl j hj).1.2 (localization_of_box_lower hj hb)⟩

end HubbardRegion
