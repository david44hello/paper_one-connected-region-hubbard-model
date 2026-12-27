-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.LocalCut

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]

lemma chart_cost [NeZero j] {Λ : ℝ} (h : Atlas D R) (hd : Density.Domain D U)
    (hr : r ≤ R) (hs : Metric.ball 0 r ⊆ U) (hφ : InteriorTest (Metric.ball 0 r) φ)
    (hf : MinimalInside D F Λ) :
    kinetic (whole d) (trim D F φ) ≤ Λ * (∫ x, density (trim D F φ) x) +
      ∫ x, weightSq φ x * density F (D.cover x) := by
  obtain ⟨ψ,dψ,hm,he⟩ := multiplier_chart h hd hr hs hφ
  have hl := hm.cut_bound h hf
  have hg := hm.mul h hf.1.1.1
  have ht := cut_H1 hd.chart hf.1.1.1
    (show InteriorTest U φ from ⟨hφ.1,hφ.2.1,hφ.2.2.trans hs⟩)
  let G := weighted F ψ dψ
  let H := trim D F φ
  have hz (x) (hx : x ∉ U) : x ∉ tsupport φ := fun hy => hx (hs (hφ.2.2 hy))
  have hv (x) (hx : x ∈ U) (i) : G.value i (D.cover x) = H.value i x := by
    simp [G,H,weighted,Cutoff.trim,lift,(he x hx).1]
  have hw (x) (hx : x ∈ U) (i a) : G.grad i a (D.cover x) = H.grad i a x := by
    simp [G,H,weighted,Cutoff.trim,lift,(he x hx).1,(he x hx).2,partialχ]
  have hk : kinetic D G = kinetic (whole d) H := by
    rw [Direct.kinetic_eq hd.chart hg,Direct.kinetic_eq chart_whole ht]
    refine transport hd.chart (integrable_cost hg).aestronglyMeasurable ?_
      (fun x hx => (cut_zero D F (hz x hx)).2.2.2)
    intro x hx
    change kineticDensity G (D.cover x) = kineticDensity H x
    simp only [kineticDensity,project,density,hv x hx,hw x hx]
  have hdens : (∫ x, density G x ∂D.vol) = ∫ x, density H x := by
    refine transport hd.chart (density_integrable hg).aestronglyMeasurable ?_
      (fun x hx => (cut_zero D F (hz x hx)).2.2.1)
    intro x hx
    change density G (D.cover x) = density H x
    simp only [density,hv x hx]
  have hdχ : (∫ x, gradientSq (d := d) dψ x * density F x ∂D.vol) =
      ∫ x, weightSq φ x * density F (D.cover x) := by
    refine transport hd.chart (hm.int h hf.1.1.1).aestronglyMeasurable ?_ ?_
    · intro x hx
      simp only [weightSq,gradientSq,(he x hx).2]
    · intro x hx
      simp [weightSq,gradientSq,partialχ,fderiv_of_notMem_tsupport ℝ (hz x hx)]
  rw [← hk,← hdens,← hdχ]
  exact hl

end Contact

end HubbardRegion
