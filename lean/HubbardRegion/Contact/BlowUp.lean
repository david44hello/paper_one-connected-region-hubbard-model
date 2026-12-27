-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Nonzero
public import HubbardRegion.Contact.Weak
public import HubbardRegion.Contact.Subsolution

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

def ScalarProfile (D : Geometry d X) (F : Field d X j)
    (p ν : Space d) (β : ℝ) : Prop :=
  Tendsto (fun r : ℝ => eLpNorm
    (fun x => magnitude F (D.cover (p + r • x)) / r - β * negativePart ν x)
    2 (volume.restrict (Metric.ball (0 : Space d) 2))) (𝓝[>] 0) (𝓝 0)

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
  [HereditarilyLindelofSpace X] [IsLocallyFiniteMeasure D.vol]

theorem scalar_contact {family : Field d X j → Prop} {Λ ρ : ℝ} {p ν : Space d}
    (hd : Atlas D R) (hR : 0 < R) (hrule : NormRule D j)
    (hsub : SubharmonicEstimate D j family Λ R) (hlin : LinearGrowth D j family)
    (hhalf : HalfSpaceLimit d) (hf : family F) (had : Admissible D F)
    (hp : D.cover p ∈ support D F) (hν : ‖ν‖ = 1) (hρ : 0 < ρ)
    (hdis : Disjoint (localBall D (p+ρ • ν) ρ) (support D F)) :
    ∃ β, 0 < β ∧ ScalarProfile D F p ν β := by
  obtain ⟨C,hC,hsub⟩ := hsub
  obtain ⟨⟨du,hdu,hi⟩,v,he,hv,_⟩ := hsub F hf
  obtain ⟨c,r₀,hc,hr₀,hg⟩ := hlin
  let r := min r₀ R
  have hr : 0 < r := lt_min hr₀.1 hR
  let E := center D p
  let : IsLocallyFiniteMeasure E.vol := (inferInstance : IsLocallyFiniteMeasure D.vol)
  have hE : Atlas E R := recenter_atlas hd p
  obtain ⟨U,hU,hball⟩ := hE.around 0
  have hs := (Metric.ball_subset_ball (min_le_right r₀ R)).trans hball
  have hu : RealSobolev E (magnitude F) du := recenter_real hdu p
  have hw := centered_bound (weak_bound (hd.around p).choose_spec.1.chart hrule had hdu hi) p
  have hb : ∀ᵐ y ∂E.vol, magnitude F y ≤ C :=
    he.mono fun y hy => hy ▸ (hv y).2
  have hex := hhalf ν r c (|Λ| * C + 1) hν hr hc.1 (by positivity)
    (magnitude F ∘ E.cover) (derivative E du) (local_interior hU.chart hu hs)
    ⟨C, ae_restrict_of_ae_restrict_of_subset hs ((hU.chart.2.quasiMeasurePreserving.ae hb).mono
      (fun _ hy => ⟨Real.sqrt_nonneg _,hy⟩))⟩
    (fun _ hφ => subsolution_local hE hU (min_le_right _ _) hs hu hw hb hφ)
  have hh : Disjoint (localBall E (ρ • ν) ρ) (support E F) := by
    unfold E
    rw [centered_ball]
    exact hdis
  have hl (s : ℝ) (h₁ : 0 < s) (h₂ : s ≤ r) (a : ℝ) (ha : a < c*s) :
      ∃ᵐ x ∂volume.restrict (Metric.ball 0 s), a < (magnitude F ∘ E.cover) x := by
    have hp' : E.cover 0 ∈ support E F := by simpa [E,center,support] using hp
    refine nonzero hU ((Metric.ball_subset_ball h₂).trans hs) hu.1.aemeasurable hp' h₁ ?_ ha
    have hgas := hg F hf p s h₁ (h₂.trans (min_le_left _ _))
    unfold E
    rw [centered_ball,centered_ball,add_zero]
    exact hgas
  obtain ⟨β,hβ,hβ'⟩ := hex hl (Or.inr ⟨ρ,hρ,exterior_zero hU.chart hs hh⟩)
  refine ⟨β,hβ,?_⟩
  simpa only [ScalarProfile,E,center,Function.comp_apply,add_comm _ p] using hβ'

end Contact

end HubbardRegion
