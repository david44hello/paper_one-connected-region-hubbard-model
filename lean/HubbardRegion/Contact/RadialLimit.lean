-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Angular
public import HubbardRegion.Contact.Weak
public import HubbardRegion.Contact.RampEnergy
public import HubbardRegion.Contact.Strong
public import HubbardRegion.Variation.Norm

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Variation
variable {G : Field d (Space d) j} {S : ℕ → Field d (Space d) j}
  {u : Space d → ℝ} {du : Fin d.toNat → Space d → ℝ}

lemma real_congr {v : Space d → ℝ} (hu : RealSobolev (whole d) u du) (he : u =ᵐ[volume] v) :
    RealSobolev (whole d) v du := by
  refine ⟨hu.1.ae_eq he,fun a => ⟨(hu.2 a).1,?_⟩⟩
  intro φ hφ hc
  rw [(hu.2 a).2 φ hφ hc]
  congr 1
  exact integral_congr_ae (he.mono fun x hx =>
    congrArg (fun z => fderiv ℝ φ x (axis (d := d) a) * z) hx)

lemma radial_control (hg : SobolevTuple (whole d) G) (hr : RankOne (whole d) G)
    (hu : RealSobolev (whole d) u du) (he : u =ᵐ[volume] magnitude G) :
    ∀ᵐ x ∂volume, Chain G du x ∧ gradientSq (d := d) du x ≤ kineticDensity G x := by
  obtain ⟨dv,hv,hd,hz⟩ := norm_rule_whole d j G hg
  have hder := unique_derivative chart_whole (real_congr hu he) hv
  filter_upwards [hder,hd,hz,hr] with x hx hchain hz' hr'
  have hc : Chain G du x := fun a => by rw [hx a,hchain a]
  refine ⟨hc,?_⟩
  by_cases hp : x ∈ phase G
  · exact angular_nonneg hp hr' hc
  have hv' : gradientSq (d := d) du x = 0 := by simp [gradientSq,hx,hz' hp]
  rw [hv']
  exact kineticDensity_nonneg G x

lemma radial_floor (hg : SobolevTuple (whole d) G) (hr : RankOne (whole d) G)
    (hu : RealSobolev (whole d) u du) (he : u =ᵐ[volume] magnitude G) :
    (∫ x, gradientSq (d := d) du x) ≤ kinetic (whole d) G := by
  rw [Direct.kinetic_eq chart_whole hg]
  exact integral_mono_ae (gradient_integrable hu) (integrable_cost hg)
    ((radial_control hg hr hu he).mono fun _ h => h.2)

lemma radial_rigidity (hg : SobolevTuple (whole d) G) (hr : RankOne (whole d) G)
    (hu : RealSobolev (whole d) u du) (he : u =ᵐ[volume] magnitude G)
    (hcost : kinetic (whole d) G ≤ ∫ x, gradientSq (d := d) du x) :
    ∀ᵐ x ∂volume, 0 < u x → ∀ i a, G.grad i a x = (du a x / u x) • G.value i x := by
  have h₁ := radial_control hg hr hu he
  have hk : Integrable (kineticDensity G) volume := integrable_cost hg
  have heq := le_antisymm hcost (radial_floor hg hr hu he)
  rw [Direct.kinetic_eq chart_whole hg] at heq
  have ha : kineticDensity G - gradientSq (d := d) du =ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      (h₁.mono fun _ h => sub_nonneg.mpr h.2) (hk.sub (gradient_integrable hu))).mp
    rw [integral_sub hk (gradient_integrable hu),sub_eq_zero]
    exact heq
  filter_upwards [hr,h₁,he,ha] with x hr' hx hx' he' hp
  have hg' : x ∈ phase G := Real.sqrt_pos.mp (hp.trans_eq hx')
  rw [hx']
  exact angular_equality hr' hg' hx.1 (sub_eq_zero.mp he')

lemma energy_lower_tests {G : Field d X j} {S : ℕ → Field d X j}
    {U : Set (Space d)} (h : Chart D U)
    (hf : ∀ n, SobolevTuple D (S n) ∧ RankOne D (S n))
    (hg : SobolevTuple D G) (hw : weakSequence D.vol S G) :
    RankOne D G ∧ ∀ a < kinetic D G, ∀ᶠ n in atTop, a < kinetic D (S n) := by
  have he := closed_chart h S G hf hg hw
  refine ⟨he.1,?_⟩
  simpa only [kinetic,localKinetic,Set.univ_inter] using (he.2 Set.univ MeasurableSet.univ).1

lemma squeeze_energy {a c : ℕ → ℝ} {b z : ℝ}
    (hl : ∀ t < b, ∀ᶠ n in atTop, t < a n) (hb : ∀ n, a n ≤ c n)
    (hc : Tendsto c atTop (𝓝 z)) (hfloor : z ≤ b) :
    b ≤ z ∧ Tendsto a atTop (𝓝 b) := by
  constructor
  · by_contra! hh
    obtain ⟨t,ht,ht'⟩ := exists_between hh
    obtain ⟨m,hm,hm'⟩ := ((hl t ht').and (hc.eventually_lt_const ht)).exists
    exact hm.not_ge ((hb m).trans hm'.le)
  · refine tendsto_order.mpr ⟨hl,?_⟩
    intro t ht
    exact (hc.eventually_lt_const (hfloor.trans_lt ht)).mono fun n hn => (hb n).trans_lt hn

theorem sharp_limit {c : ℕ → ℝ}
    (hf : ∀ n, SobolevTuple (whole d) (S n) ∧ RankOne (whole d) (S n))
    (hg : SobolevTuple (whole d) G) (hw : weakSequence (whole d).vol S G)
    (hu : RealSobolev (whole d) u du) (he : u =ᵐ[volume] magnitude G)
    (hb : ∀ n, kinetic (whole d) (S n) ≤ c n)
    (hc : Tendsto c atTop (𝓝 (∫ x, gradientSq (d := d) du x))) :
    RankOne (whole d) G ∧
    (∀ᵐ x ∂volume, 0 < u x → ∀ i a, G.grad i a x = (du a x / u x) • G.value i x) ∧
    ∀ i a, StrongL2 (whole d).vol (fun n => (S n).grad i a) (G.grad i a) := by
  have hpair := energy_lower_tests (D := whole d) (S := S) (G := G) chart_whole hf hg hw
  have hr := hpair.1
  have hlim := squeeze_energy hpair.2 hb hc (radial_floor hg hr hu he)
  have htop := hlim.1
  have hk := hlim.2
  refine And.intro hr (And.intro (radial_rigidity hg hr hu he htop) ?_)
  exact gradients_strong (D := whole d) (S := S) (G := G)
    chart_whole (fun n => (hf n).1) hg hw hk

end Contact

end HubbardRegion
