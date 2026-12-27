-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Subharmonic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}
variable {F : Field d X j}

theorem Stable.localized_energy {Λ C : ℝ}
    (hf : Stable D F Λ) (hg : SobolevTuple D (weighted F χ dχ))
    (hh : SobolevTuple D (twice F χ dχ)) (hm : AEMeasurable χ D.vol)
    (hb : ∀ x, χ x ^ 2 ≤ C)
    (hi : Integrable (fun x => gradientSq (d := d) dχ x * density F x) D.vol) :
    kinetic D (weighted F χ dχ) ≤
      Λ * (∫ x, density (weighted F χ dχ) x ∂D.vol) +
      ∫ x, gradientSq (d := d) dχ x * density F x ∂D.vol := by
  have he := Stable.first_variation hf hh
    (contract (b := fun x => χ x ^ 2) hf.valid.1.1 hh (fun _ _ => rfl)
      (hm.pow_const 2) (fun x => ⟨sq_nonneg _,hb x⟩) (density_integrable hg)
      (fun x => (scaled_density (F := F) (c := χ x) (G := weighted F χ dχ) (x := x)
        (fun _ => rfl)).ge))
  have hq : fixedK F (weighted F χ dχ) =ᵐ[D.vol.restrict (phase F)]
      fun x => mixedK F (twice F χ dχ) x + gradientSq (d := d) dχ x * density F x := by
    filter_upwards [ae_restrict_mem₀ (phase_nullMeasurable hf.valid.1.1),
      ae_restrict_of_ae hf.valid.1.2.2] with x hx hr
    exact square_formula hx hr
  refine (weighted_bound hf.valid.1.1 hg).trans ?_
  rw [integral_congr_ae hq,integral_add (mixedK_integrable hf.valid.1.1 hh).integrableOn hi.integrableOn]
  exact add_le_add he (setIntegral_le_integral hi (Eventually.of_forall fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (density_nonneg F x)))

lemma lower_cut (h : Atlas D R) (hd : Density.Domain D U) (hr : r ≤ R)
    (hs : Metric.ball p r ⊆ U) (hφ : InteriorTest (Metric.ball p r) φ) :
    ∃ ψ dψ, Multiplier D ψ dψ ∧
      (∀ y, ∃ x, D.cover x = y ∧ ψ y = φ x ∧ ∀ k, dψ k y = partialχ φ k x) ∧
      ∀ x ∈ U, ψ (D.cover x) = φ x ∧ ∀ k, dψ k (D.cover x) = partialχ φ k x := by
  obtain ⟨σ,hσ,hm,hc,he⟩ := h.descend hr hφ.1 hφ.2.1 hφ.2.2
  let ψ := φ ∘ σ
  let dψ := fun k y => fderiv ℝ φ (σ y) (axis (d := d) k)
  have hcomp : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (hφ.2.1.isCompact.image h.cont)
    exact fun x hx => image_eq_zero_of_notMem_tsupport (f := φ) (x := σ x)
      (fun hz => hx ⟨_,hz,hσ _⟩)
  have hder (k x) : dψ k (D.cover x) = fderiv ℝ (ψ ∘ D.cover) x (axis (d := d) k) :=
    congrArg (fun A : Space d →L[ℝ] ℝ => A (axis (d := d) k)) (he x).symm
  refine ⟨ψ,dψ,⟨hc,hder,hcomp⟩,fun y => ⟨σ y,hσ _,rfl,fun _ => rfl⟩,fun x hx => ?_⟩
  by_cases hmem : D.cover x ∈ localBall D p r
  · have hi := hd.inj (hs (hm _ hmem)) hx (hσ _)
    simp [ψ,dψ,hi,partialχ]
  have h₁ : x ∉ tsupport φ := fun hz => hmem ⟨x,hφ.2.2 hz,rfl⟩
  have h₂ : σ (D.cover x) ∉ tsupport φ := fun hz => hmem ⟨_,hφ.2.2 hz,hσ _⟩
  simp [ψ,dψ,partialχ,image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂,
    fderiv_of_notMem_tsupport ℝ h₁,fderiv_of_notMem_tsupport ℝ h₂]

lemma Stable.cut (h : Stable D G Λ) (hm : Multiplier D χ dχ) (hd : Atlas D R) :
    kinetic D (weighted G χ dχ) ≤ Λ * (∫ x, density (weighted G χ dχ) x ∂D.vol) +
      ∫ x, gradientSq (d := d) dχ x * density G x ∂D.vol := by
  have hc := hd.down_cont hm.smooth.continuous
  obtain ⟨B,hB⟩ := (show Continuous (fun y => χ y ^ 2) from hc.pow 2).bddAbove_range_of_hasCompactSupport
    hm.squared.compact
  exact Stable.localized_energy (C := B) h (hm.mul hd h.valid.1.1) (hm.squared.mul hd h.valid.1.1)
    hc.aemeasurable (fun x => hB (Set.mem_range_self x)) (hm.int hd h.valid.1.1)

end Size

end HubbardRegion
