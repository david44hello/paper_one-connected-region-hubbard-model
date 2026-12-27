-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Energy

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

variable {a δ : ℝ}

lemma weighted (v w : Spinor) (hδ : 0 < δ) :
    ‖v+w‖^2 ≤ (1+δ)*‖v‖^2 + (1+δ⁻¹)*‖w‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans ?_
  apply le_of_mul_le_mul_left _ hδ
  rw [mul_add δ ((1+δ)*_),← mul_assoc δ (1+δ⁻¹),mul_add δ 1,mul_inv_cancel₀ hδ.ne']
  linarith only [sq_nonneg (δ*‖v‖-‖w‖)]

lemma outer_contract {u : Spinor} (hu : ‖u‖ = 1) (v : Spinor) :
    ‖act (outer u) v‖ ≤ ‖v‖ := by
  rw [act_outer,norm_smul,hu,mul_one]
  simpa only [hu,one_mul] using norm_inner_le_norm u v

lemma outer_est {u : Spinor} (hu : ‖u‖ = 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (v w : Spinor) :
    endpoint (outer u) a (v+w) ≤
      (1+δ)*endpoint (outer u) a v + (1+δ⁻¹)*‖w‖^2 := by
  have he : act (outer u) (v+w) = act (outer u) v + act (outer u) w := by
    simp only [act_outer,inner_add_right,add_smul]
  have hw := (weighted (act (outer u) v) (act (outer u) w) hδ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (outer_contract hu w) 2) (by positivity)))
  rw [endpoint,he,endpoint]
  linarith only [mul_le_mul_of_nonneg_left (weighted v w hδ) ha.1,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ha.2)]

lemma outer_cut {u : Spinor} (hu : ‖u‖ = 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (v w : Spinor) (p : Prop) [Decidable p] :
    endpoint (if p then outer u else 0) a (v+w) ≤
      (1+δ)*endpoint (outer u) a v + (1+δ⁻¹)*‖w‖^2 := by
  refine le_trans ?_ (outer_est hu ha hδ v w)
  split
  · exact le_rfl
  simpa [act,endpoint] using
    mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg ‖act (outer u) (v+w)‖)

def missed (sg : V → V → ℝ) (f : Finset V → ℂ) (Ω : Finset V) (x : V) : ℝ :=
  if x ∈ Ω then 0 else (corr sg f x x).re

lemma Normal.sum_missed (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V) :
    (∑ x, missed sg f Ω x) = (j:ℝ) - particleCount (truncate sg f χ Ω) := by
  rw [h.lost hc,← Finset.sum_add_sum_compl Ω (missed sg f Ω)]
  have he : (∑ x ∈ Ω, missed sg f Ω x) = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [missed,hx]
  rw [he,zero_add]
  exact Finset.sum_congr rfl fun x hx => by simp [missed, Finset.mem_compl.mp hx]

def residual (sg : V → V → ℝ) (f : Finset V → ℂ) (χ : V → Spinor) (Ω Y : Finset V) (x : V) :=
  wave sg f χ Ω Y x - wave sg f χ Finset.univ Y x

lemma residual_sq (sg : V → V → ℝ) (f : Finset V → ℂ) (hc : ∀ x, ‖χ x‖ = 1)
    (Ω : Finset V) (x : V) :
    (∑ Y, ‖residual sg f χ Ω Y x‖^2) = missed sg f Ω x := by
  by_cases hx : x ∈ Ω <;> simp [residual,wave,missed,hx,corr_diag,norm_smul,hc,-Complex.ofReal_pow]


lemma cut_edge (sg : V → V → ℝ) (f : Finset V → ℂ) (hc : ∀ x, ‖χ x‖ = 1)
    (Ω Y : Finset V) (ha : a ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (x y : V) :
    let K := truncate sg f χ Ω
    let U := truncate sg f χ Finset.univ
    edge (K.P x) (K.P y) a (wave sg f χ Ω Y y - wave sg f χ Ω Y x) ≤
      (1+δ) * edge (U.P x) (U.P y) a
        (wave sg f χ Finset.univ Y y - wave sg f χ Finset.univ Y x) +
      2 * (1+δ⁻¹) * (‖residual sg f χ Ω Y y‖^2 + ‖residual sg f χ Ω Y x‖^2) := by
  let v := wave sg f χ Finset.univ Y y - wave sg f χ Finset.univ Y x
  let r := residual sg f χ Ω Y
  have he : wave sg f χ Ω Y y - wave sg f χ Ω Y x = v + (r y - r x) := by
    unfold v r residual
    abel
  have hr : ‖r y - r x‖^2 ≤ 2 * (‖r y‖^2 + ‖r x‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    linarith only [sq_nonneg (‖r y‖ - ‖r x‖)]
  simp only [he,edge,truncate,compressed,Finset.mem_univ,ite_true]
  linarith only [outer_cut (hc x) ha hδ v (r y - r x) (x ∈ Ω),
    outer_cut (hc y) ha hδ v (r y - r x) (y ∈ Ω),
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1+δ⁻¹)]

theorem Normal.cut_bond (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (x y : V) :
    bondContribution (truncate sg f χ Ω) a x y ≤
      (1+δ) * bondContribution (truncate sg f χ Finset.univ) a x y +
      2 * (1+δ⁻¹) * (missed sg f Ω y + missed sg f Ω x) := by
  rw [h.bond hc,h.bond hc,← residual_sq sg f hc Ω y,← residual_sq sg f hc Ω x,
    ← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun Y _ => cut_edge sg f hc Ω Y ha hδ x y

end Orbital
end HubbardRegion
