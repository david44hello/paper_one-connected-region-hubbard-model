-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Multiplier
public import HubbardRegion.Size.Pressure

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

lemma copy_weight (h : Atlas D R) (hd : Density.Domain D U) (hs : Metric.ball p r ⊆ U)
    (hφ : InteriorTest (Metric.ball p r) φ) {ψ : X → ℝ} {dψ : Fin d.toNat → X → ℝ}
    (hm : Multiplier D ψ dψ)
    (he : ∀ x ∈ U, ψ (D.cover x) = φ x ∧ ∀ k, dψ k (D.cover x) = partialχ φ k x)
    {F : Field d X j} (hf : Admissible D F) :
    ∃ H : Field d (Space d) j, SobolevTuple (whole d) H ∧ RankOne (whole d) H ∧
      gram (whole d) H = gram D (weighted F ψ dψ) ∧
      kinetic (whole d) H = kinetic D (weighted F ψ dψ) ∧
      volume (phase H) = D.vol (phase (weighted F ψ dψ)) := by
  have hg := hm.mul h hf.1
  have ht := cut_H1 hd.chart hf.1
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
    refine Contact.transport hd.chart (integrable_cost hg).aestronglyMeasurable ?_
      (fun x hx => (cut_zero D F (hz x hx)).2.2.2)
    intro x hx
    change kineticDensity G (D.cover x) = kineticDensity H x
    simp only [kineticDensity,project,density,hv x hx,hw x hx]

  have htest : tsupport φ ⊆ U := hφ.2.2.trans hs
  refine ⟨H,ht,cut_rank hd.chart hf.2.2 htest,?_,hk.symm,?_⟩
  · ext i k
    symm
    refine Contact.transport hd.chart (pairing (hg i).1 (hg k).1).aestronglyMeasurable
      (g := fun x => ⟪H.value i x,H.value k x⟫_ℂ) ?_ ?_
    · intro x hx
      exact congrArg₂ (fun a b : Spinor => ⟪a,b⟫_ℂ) (hv x hx i) (hv x hx k)
    intro x hx
    rw [show H.value i x = 0 from (cut_zero D F (hz x hx)).1 i,inner_zero_left]
  have hsub : phase H ⊆ U := by
    intro x hx
    by_contra hn
    exact (show 0 < density H x from hx).ne' (cut_zero D F (hz x hn)).2.2.1
  have heq : phase H =ᵐ[volume.restrict U] D.cover ⁻¹' phase G := by
    filter_upwards [ae_restrict_mem hd.chart.1.measurableSet] with x hx
    exact propext (show 0 < density H x ↔ 0 < density G (D.cover x) by simp only [density,hv x hx])
  rw [← hd.chart.2.measure_preimage (phase_nullMeasurable hg),← measure_congr heq,
    Measure.restrict_apply' hd.chart.1.measurableSet,Set.inter_eq_self_of_subset_left hsub]

end Size

end HubbardRegion
