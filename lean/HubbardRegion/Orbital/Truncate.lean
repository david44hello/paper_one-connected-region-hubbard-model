-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Compress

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

def truncate (sg : V → V → ℝ) (f : Finset V → ℂ) (χ : V → Spinor) (Ω : Finset V) :=
  compressed (corr sg f) χ Ω

theorem Normal.kernel (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V) :
    AdmissibleKernel (truncate sg f χ Ω) :=
  admissible (Matrix.posSemidef_self_mul_conjTranspose _) h.pauli hc Ω

lemma site_nonneg (sg : V → V → ℝ) (f : Finset V → ℂ) (x : V) :
    0 ≤ (corr sg f x x).re := by
  rw [corr_diag,Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma reduced_site (sg : V → V → ℝ) (f : Finset V → ℂ)
    {x : V} (hx : x ∈ Ω) :
    (truncate sg f χ Ω).Γ x x = corr sg f x x • outer (χ x) := by
  simp [truncate,compressed,outer,hx]

lemma trace_site (sg : V → V → ℝ) (f : Finset V → ℂ)
    (hc : ∀ x, ‖χ x‖ = 1) {x : V} (hx : x ∈ Ω) :
    ((truncate sg f χ Ω).Γ x x).trace.re = (corr sg f x x).re := by
  rw [reduced_site sg f hx,Matrix.trace_smul,trace_outer,hc]
  simp

lemma Normal.lost (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V) :
    (j:ℝ) - particleCount (truncate sg f χ Ω) = ∑ x ∈ Ωᶜ, (corr sg f x x).re := by
  have he : particleCount (truncate sg f χ Ω) = ∑ x ∈ Ω, (corr sg f x x).re :=
    Finset.sum_congr rfl fun _ hx => trace_site sg f hc hx
  rw [he,sub_eq_iff_eq_add',← h.trace,Finset.sum_add_sum_compl]

lemma Normal.particle_le (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V) :
    particleCount (truncate sg f χ Ω) ≤ j :=
  sub_nonneg.mp ((h.lost hc Ω).symm ▸
    (show 0 ≤ ∑ x ∈ Ωᶜ, (corr sg f x x).re from
      Finset.sum_nonneg fun x _ => site_nonneg _ _ x))


lemma Normal.omitted (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V)
    (g : V → ℝ) {M : ℝ} (hg : ∀ x, |g x| ≤ M) :
    |(∑ X : Finset V, (∑ x ∈ X, g x) * ‖f X‖^2) -
        ∑ x ∈ Ω, ((truncate sg f χ Ω).Γ x x).trace.re * g x| ≤
      M * ((j:ℝ) - particleCount (truncate sg f χ Ω)) := by
  have he : (∑ x ∈ Ω, ((truncate sg f χ Ω).Γ x x).trace.re * g x) =
      ∑ x ∈ Ω, g x * (corr sg f x x).re :=
    Finset.sum_congr rfl fun x hx => by rw [trace_site sg f hc hx,mul_comm]
  rw [he,← h.density,h.lost hc,← Finset.sum_add_sum_compl Ω
    (fun x => g x * (corr sg f x x).re),add_sub_cancel_left,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (site_nonneg sg f x)]
  exact mul_le_mul_of_nonneg_right (hg x) (site_nonneg _ _ _)

end Orbital
end HubbardRegion
