-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Truncate
public import HubbardRegion.Discrete.Form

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

def wave (sg : V → V → ℝ) (f : Finset V → ℂ) (χ : V → Spinor) (Ω Y : Finset V) (x : V) :=
  if x ∈ Ω then amp sg f Y x • χ x else 0

lemma kernel_entry (sg : V → V → ℝ) (f : Finset V → ℂ) (χ : V → Spinor) (Ω : Finset V)
    (x y : V) (i k : Fin 2) :
    (truncate sg f χ Ω).Γ x y i k =
    ∑ Y, wave sg f χ Ω Y x i * conj (wave sg f χ Ω Y y k) := by
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω
    · simp only [wave,hx,hy,truncate,compressed,and_self,ite_true,Matrix.smul_apply,
        smul_eq_mul,Matrix.vecMulVec_apply,corr_entry,Finset.sum_mul]
      refine Finset.sum_congr rfl fun Y _ => ?_
      simp
      ring
    simp [wave,hx,hy,truncate,compressed]
  simp [wave,hx,truncate,compressed]

lemma diff (sg : V → V → ℝ) (f : Finset V → ℂ) (χ : V → Spinor) (Ω : Finset V)
    (x y : V) :
    let K := truncate sg f χ Ω
    K.Γ x x + K.Γ y y - K.Γ x y - K.Γ y x =
      ∑ Y, outer (wave sg f χ Ω Y y - wave sg f χ Ω Y x) := by
  ext a b
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,kernel_entry,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun Y _ => by
    simp [outer,Matrix.vecMulVec_apply]
    ring

lemma Normal.bond (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V)
    (a : ℝ) (x y : V) :
    let K := truncate sg f χ Ω
    bondContribution K a x y =
      ∑ Y, edge (K.P x) (K.P y) a (wave sg f χ Ω Y y - wave sg f χ Ω Y x) := by
  have hk := h.kernel hc Ω
  simp only [bondContribution,diff,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum,
    edge_trace (projection_at hk x) (projection_at hk y)]

omit [Fintype V] [DecidableEq V] in
lemma block_total {I : Type} [Fintype I] (N S : ℕ) (g : I → ℕ → ℝ) :
    blockAverage N S (fun s => ∑ i, g i s) = ∑ i, blockAverage N S (g i) := by
  simp only [blockAverage,Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]

variable [AddCommGroup V] {d : Dim}

theorem Normal.energy (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V)
    (a : ℝ) (N S : ℕ) (e : Fin d.toNat → V) :
    differenceForm d (truncate sg f χ Ω) a N S e =
      ∑ Y, costOrbital (d := d) (truncate sg f χ Ω) a (wave sg f χ Ω Y) N S e := by
  simp only [differenceForm,h.bond hc,costOrbital,costStep,tsum_fintype]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← block_total N S (fun Y s => (∑ x,
    edge ((truncate sg f χ Ω).P x) ((truncate sg f χ Ω).P (x+s • e i)) a
      (wave sg f χ Ω Y (x+s • e i) - wave sg f χ Ω Y x)) / (s:ℝ)^2)]
  congr 1
  funext s
  rw [Finset.sum_comm,Finset.sum_div]


end Orbital
end HubbardRegion
