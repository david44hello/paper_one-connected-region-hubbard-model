-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Totals

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]

namespace Profile

variable (p : Profile d) (e : Lattice d →+ V) (u : Directions d V) {M δ : ℝ}

def movingCost (h : ℝ) (φ : V → ℂ) :=
  ∑ c, ∑ x, (p.rotation e h u).moving x (x+e (ez c)) (φ x) (φ (x+e (ez c)))

def vari (M : ℝ) (h : ℝ) (j : ℕ) := (j:ℝ)*(h*p.costBound M)

def boundCost (M δ h : ℝ) (j : ℕ) (φ : V → ℂ) :=
  let m := p.core.card
  let r := p.vari M h j
  let mass := ∑ x, ‖φ x‖^2
  let err := p.oscillation e (scaled u φ)
  (1+δ)^2*p.movingCost e u h φ +
    4*(1+δ)*(1+δ⁻¹) * (d.toNat * (2*(mass*r^4 + j*((h*p.costBound M)^2 * err)))) +
    (h^2 * ((1+δ)*(p.S * ∑ x, ∑ a, ‖normal u φ a x‖^2) +
      d.toNat * (p.gradientPenalty M δ * err)) + d.toNat * (mass * Rotation.remainder m δ r))

lemma total_estimate {h : ℝ} (hh : 0 ≤ h) (j : ℕ) (φ : V → ℂ) (hc : p.Clean e)
    (hd : 0 < δ) (hu : ∀ a z, ‖u.slope a z‖ ≤ M) :
    (∑ c, ∑ x, (p.rotation e h u).singleCost j p.core.card δ (p.vari M h j) φ x (x+e (ez c))) ≤
      p.boundCost e u M δ h j φ := by
  let U := p.rotation e h u
  let r := p.vari M h j
  let f := U.singleLeak j r φ
  have h1 (c : Fin d.toNat) : (∑ x, f (x+e (ez c))) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (e (ez c))) f
  have h2 : (∑ c, ∑ x, (f x + f (x+e (ez c)))) =
      (d.toNat:ℝ)*(2*∑ x, f x) := by
    simp only [Finset.sum_add_distrib,h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    ring

  have h3 := p.leak_estimate e u hh j r φ hc hu
  unfold boundCost movingCost
  simp only [Rotation.singleCost,Finset.sum_add_distrib,← Finset.mul_sum,
    mul_add (‖_‖^2),← Finset.sum_mul]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (add_le_add (p.tail_estimate e u h φ hc hd hu) ?_)
  · simp only [Finset.sum_add_distrib] at h2
    exact h2.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 (by norm_num)) (Nat.cast_nonneg _))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)

end Profile
end Trial

end HubbardRegion
