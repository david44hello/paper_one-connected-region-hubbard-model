-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Sampling
public import HubbardRegion.Trial.Whole
public import HubbardRegion.Trial.Periodic
public import HubbardRegion.Cubature.Result
public import HubbardRegion.Sections

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open Trial

/-- Proposition 4.2. The discrete trial states use normalized tilted spins,
with all the finite orbital data corrected by a single Gram matrix. -/
theorem proposition_4_2 (d : Dim) (j : ℕ) (hj : 1 ≤ j) :
    TrialUpper (whole d) j atTop ∧ ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val) := by
  constructor
  · intro O n G hO hs t ht c hc
    have h : Texture (whole d) O n G := ⟨hs,continuous_id,Function.surjective_id⟩
    obtain ⟨g⟩ := whole_grid hO hs.1 h.compact h.subset ht
    exact h.upper g hj c hc
  intro l O n G _ hs t ht c hc
  have ha := Growth.torus_atlas d l
  have h : Texture (periodic d l) O n G := ⟨hs,ha.cont,ha.onto⟩
  obtain ⟨g⟩ := periodic_grid hs.1 h.compact h.subset ht
  exact h.upper g hj c hc

theorem section_four (d : Dim) : SectionFour d :=
  ⟨Resistor.lemma_4_1 d,proposition_4_2 d⟩

/-- Theorem 1.1. Attainment and the ground energy limits on both geometries. -/
theorem theorem_1_1 (d : Dim) : LimitTheorem d :=
  (limits_of_trials d (proposition_4_2 d)).1

/-- Corollary 1.3. Uniform strict binding for the two Hamiltonians. -/
theorem corollary_1_3 (d : Dim) : BindingCorollary d :=
  (limits_of_trials d (proposition_4_2 d)).2.1

theorem lemma_6_1 (d : Dim) (j : ℕ) (hj : 1 ≤ j) : Clustering d j :=
  (limits_of_trials d (proposition_4_2 d)).2.2 j hj

theorem section_six (d : Dim) : SectionSix d :=
  fun j hj => ⟨lemma_6_1 d j hj,lemma_6_2 d j⟩

theorem region_of_torus_states (d : Dim)
    (hp : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, TorusStates d j l) :
    RegionTheorem d :=
  (torus_conclusions (d := d) (fun j hj => (proposition_4_2 d j hj).2) hp).2

end HubbardRegion
