-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Raw
public import HubbardRegion.Cubature.Duality

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

def classSet (d : Dim) (s : Sample) (j : ℕ) : Set (Data d s) :=
  {u | (∀ X : Finset (Sites d s), X.card ≠ j → u.1 X = 0) ∧
    (∑ X, ‖u.1 X‖^2) = 1 ∧ ∀ x, ‖u.2 x‖ = 1}

lemma compact_data (d : Dim) (s : Sample) (j : ℕ) : IsCompact (classSet d s j) := by
  have hc : IsClosed (classSet d s j) := by
    refine IsClosed.inter ?_ (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_)
    · change IsClosed {u : Data d s | ∀ X : Finset (Sites d s), X.card ≠ j → u.1 X = 0}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
    change IsClosed {u : Data d s | ∀ x, ‖u.2 x‖ = 1}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  let A := Set.univ.pi fun _ : Finset (Sites d s) => Metric.closedBall (0:ℂ) 1
  let B := Set.univ.pi fun _ : Sites d s => Metric.closedBall (0:Spinor) 1
  have ha : IsCompact A := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hb : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine (ha.prod hb).of_isClosed_subset hc fun u hu => ⟨?_,?_⟩
  · intro X _
    have hh := Finset.single_le_sum (f := fun Y => ‖u.1 Y‖^2)
      (fun Y _ => sq_nonneg _) (Finset.mem_univ X)
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith only [hh,hu.2.1]
  intro x _
  rw [Metric.mem_closedBall,dist_zero_right,hu.2.2]

def record (c : Cut d (s.R d) k) (sg : Sites d s → Sites d s → ℝ)
    (u : Data d s) : Vector (Finset (Sites d s)) :=
  (fun X => ‖u.1 X‖^2,raw (s := s) c sg u.1 u.2)

lemma compact_records (c : Cut d (s.R d) k) (sg : Sites d s → Sites d s → ℝ) (j : ℕ) :
    IsCompact (record (s := s) c sg '' classSet d s j) :=
  (compact_data d s j).image (Continuous.prodMk (by fun_prop) (raw_cont c sg))

end Cubature

end HubbardRegion
