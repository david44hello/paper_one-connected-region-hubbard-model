-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Represent
public import HubbardRegion.Trial.Result

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open Mixture
variable {d : Dim} {j : ℕ} {l : Period}

theorem torus (hj : 1 ≤ j) (l : Period) : TorusStates d j l := by
  intro t ρ a ht hρ ha
  refine ⟨periodic_energy d j hj l t ρ a ht hρ ha,fun he => ?_⟩
  subst a
  obtain ⟨E,hE⟩ := ha.bddAbove_range
  obtain ⟨f,hf,hp⟩ := choose_increasing _ (ensembles hj (one_body_estimate d j) ht hρ
    (le_max_left 0 E) (fun n => (hE ⟨n,rfl⟩).trans (le_max_right _ _)))
  let P := fun n => Classical.choice (hp n)
  have ht' : Scaling d (t ∘ f) (𝓝 l.val) := ⟨ht.1.comp hf.tendsto_atTop,ht.2.comp hf.tendsto_atTop⟩
  have hb := ha.comp hf.tendsto_atTop
  obtain ⟨hs,hc⟩ := sequence_bounds (t := t ∘ f) (σ := fun n => ρ (f n)) P ht' hb
  have hr := bounds_and_law (ι := Outcome P) (ρ := fun n => ρ (f n))
    (K := kernels P) (z := laws P) (p := weights P) (L := losses P) (S := tests P)
    hj ht' (fun n => hρ _) hs (fun n => (P n).data.admissible) (fun n => (P n).marginal)
    (readings P ht') (represents P ht' hb) hc
  obtain ⟨_,k,m,hk,hm,h⟩ := hr.2 rfl
  refine ⟨?_,f ∘ k,m,hf.comp hk,hm,h⟩
  simp only [fun n => prob_zero (hρ n)]
  exact tendsto_const_nhds

end Joint

/-- Proposition 5.2 with the equality case for joint continuous test functions. -/
theorem proposition_5_2 (d : Dim) (j : ℕ) (hj : 1 ≤ j) :
    BoxStates d j ∧ ∀ l : Period, TorusStates d j l :=
  ⟨proposition_5_2_a d j hj,Joint.torus hj⟩

theorem section_five (d : Dim) : SectionFive d :=
  fun j hj => ⟨lemma_5_1 d j,proposition_5_2 d j hj,corollary_5_3 d j hj⟩

/-- Theorem 1.4. Simultaneous convergence of the position and spin tests along
one subsequence, for either Hamiltonian and arbitrary ground-state mixtures. -/
theorem theorem_1_4 (d : Dim) : RegionTheorem d :=
  region_of_torus_states d fun j hj => (proposition_5_2 d j hj).2

end HubbardRegion
