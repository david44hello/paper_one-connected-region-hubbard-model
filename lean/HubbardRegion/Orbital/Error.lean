-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Cut

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Orbital
open Discrete HubbardDoping.Body
open scoped ComplexConjugate Matrix ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ}
  {sg : V → V → ℝ} {f : Finset V → ℂ} {χ : V → Spinor} {Ω : Finset V}

variable {a δ : ℝ} {N S : ℕ}

lemma block_affine (hn : 1 ≤ N) (hs : 1 ≤ S) (u : ℕ → ℝ) (b c : ℝ) :
    blockAverage N S (fun s => b*u s + c) = b * blockAverage N S u + c := by
  refine Eq.trans ?_ (congrArg ((b * blockAverage N S u) + ·) (block_const hn hs c))
  simp only [blockAverage, Finset.sum_div, Finset.mul_sum, mul_div_assoc,
    ← Finset.sum_add_distrib,add_div]

variable [AddCommGroup V] {d : Dim}

def shiftCost (K : Kernel V) (a : ℝ) (z : V) :=
  ∑' x, bondContribution K a x (x+z)

lemma Normal.cut_shift (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (z : V) :
    shiftCost (truncate sg f χ Ω) a z ≤
      (1+δ) * shiftCost (truncate sg f χ Finset.univ) a z +
      4 * (1+δ⁻¹) * ((j:ℝ) - particleCount (truncate sg f χ Ω)) := by
  unfold shiftCost
  rw [tsum_fintype,tsum_fintype]
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    h.cut_bond hc Ω ha hδ x (x+z)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  have he : (∑ x, missed sg f Ω (x+z)) = ∑ x, missed sg f Ω x :=
    Equiv.sum_comp (Equiv.addRight z) _
  rw [he,h.sum_missed hc]
  ring

lemma Normal.cut_dir (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (hn : 1 ≤ N) (hs : 1 ≤ S) (z : V) :
    blockAverage N S (fun s => shiftCost (truncate sg f χ Ω) a (s • z) / (s:ℝ)^2) ≤
      (1+δ) * blockAverage N S (fun s =>
        shiftCost (truncate sg f χ Finset.univ) a (s • z) / (s:ℝ)^2) +
      4 * (1+δ⁻¹) * ((j:ℝ) - particleCount (truncate sg f χ Ω)) / (S:ℝ)^2 := by
  rw [← block_affine hn hs]
  refine block_mono fun s hvalid => ?_
  refine (div_le_div_of_nonneg_right (h.cut_shift hc Ω ha hδ (s • z)) (sq_nonneg _)).trans ?_
  rw [add_div,mul_div_assoc]
  refine add_le_add le_rfl (div_le_div_of_nonneg_left
    (mul_nonneg (by positivity) (sub_nonneg.mpr (h.particle_le hc Ω))) (by positivity) ?_)
  exact pow_le_pow_left₀ (Nat.cast_nonneg S) (by exact_mod_cast hvalid.1) 2

/-- Cutting to the low-exchange cells costs only the omitted density and a relative error. -/
theorem Normal.cut_form (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (hn : 1 ≤ N) (hs : 1 ≤ S)
    (e : Fin d.toNat → V) :
    differenceForm d (truncate sg f χ Ω) a N S e ≤
      (1+δ) * differenceForm d (truncate sg f χ Finset.univ) a N S e +
      (d.toNat:ℝ) * (4 * (1+δ⁻¹) * ((j:ℝ) - particleCount (truncate sg f χ Ω)) / (S:ℝ)^2) := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    h.cut_dir hc Ω ha hδ hn hs (e i)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end Orbital
end HubbardRegion
