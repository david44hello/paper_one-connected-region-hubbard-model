-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Agree
public import HubbardRegion.Contact.Recover

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Variation Growth
variable {ν p : Space d} {β Λ R : ℝ}

/-- The contact conclusion for arbitrary minimizing fields, including
ones which have not been diagonalized. -/
def AtContact (D : Geometry d X) (F : Field d X j) (p ν : Space d) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) →
    ∃ (k : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin j)) (χ : Spinor),
      StrictMono k ∧ ‖g‖ = 1 ∧ ‖χ‖ = 1 ∧
      strongH1Ball (fun n => blowUp D F p (r (k n))) (profile ν β g χ) ∧
      Tendsto (fun n => volume {x : Space d | x ∈ Metric.ball 0 1 ∧
        ⟪x,ν⟫_ℝ < 0 ∧ density (blowUp D F p (r (k n))) x = 0}) atTop (𝓝 0)

lemma recover_profile {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {χ : Space d → ℝ}
    (hχ : ∀ x ∈ unitBall d, χ x = 1) (hsm : ContDiff ℝ ∞ χ)
    (hβ : 0 < β) (hν : ‖ν‖ = 1) {G : Field d (Space d) j}
    (h : RadialProfile χ ν β G) (hl : Converges (fun n => focus (center D p) F χ (s n)) G) :
    ∃ (g : EuclideanSpace ℂ (Fin j)) (w : Spinor), ‖g‖ = 1 ∧ ‖w‖ = 1 ∧
      strongH1Ball (fun n => blowUp D F p (s n)) (profile ν β g w) := by
  obtain ⟨g,w,hg,hw,he⟩ := h.agrees hχ hβ hν
  have hm : ∀ᵐ x ∂volume.restrict (unitBall d), x ∈ unitBall d :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  refine ⟨g,w,hg,hw,fun i => ⟨?_,fun a => ?_⟩⟩
  · exact restrict_strong (hl i).1 (fun n => hm.mono fun x hx =>
      (recover (hs n) hsm hχ p hx i).1) (he.mono fun x h => (h i).1)
  · exact restrict_strong ((hl i).2 a) (fun n => hm.mono fun x hx =>
      (recover (hs n) hsm hχ p hx i).2 a) (he.mono fun x h => (h i).2 a)

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]

lemma contact_of_scalar [NeZero j] (hd : Atlas D R) (hR : 0 < R)
    (hf : MinimalInside D F Λ) (hν : ‖ν‖ = 1) (hβ : 0 < β)
    (hprof : ScalarProfile D F p ν β) : AtContact D F p ν := by
  refine ⟨β,hβ,fun r hr => ?_⟩
  obtain ⟨χ,hχ,hn,hχ'⟩ := choose_cut d
  have hh : ScalarProfile (center D p) F 0 ν β := by
    simpa only [ScalarProfile,center,zero_add,add_comm _ p] using hprof
  have hsmall : ∀ᶠ n in atTop, 0 < r n ∧ 2*r n ≤ R := by
    have ht := (tendsto_nhdsWithin_iff.mp hr).1
    filter_upwards [hr.eventually self_mem_nhdsWithin,ht.eventually_lt_const (half_pos hR)]
      with n h₁ h₂
    exact ⟨h₁,by linarith⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  let s := fun n : ℕ => r (n+N)
  have hs : Tendsto s atTop (𝓝[>] 0) := (tendsto_add_atTop_iff_nat N).mpr hr
  have hpos (n) : 0 < s n := (hN _ (Nat.le_add_left N n)).1
  have hb (n) : 2*s n ≤ R := (hN _ (Nat.le_add_left N n)).2
  obtain ⟨k,G,hk,hG,hl⟩ := extract_radial (recenter_atlas hd p) hχ hn (center_minimal hf p)
    hβ hs hpos hb hh
  obtain ⟨g,w,hg,hw,he⟩ := recover_profile (D := D) (p := p) (F := F) (s := s ∘ k)
    (fun n => hpos (k n)) hχ' hχ.1 hβ hν hG hl
  exact ⟨fun n => k n + N,g,w,fun i l hil => Nat.add_lt_add_right (hk hil) N,
    hg,hw,he,(missing_phase hβ hprof).comp (hs.comp hk.tendsto_atTop)⟩

theorem contact [HereditarilyLindelofSpace X] [IsLocallyFiniteMeasure D.vol] [NeZero j]
    {family : Field d X j → Prop} {ρ : ℝ}
    (hd : Atlas D R) (hR : 0 < R) (hrule : NormRule D j)
    (hsub : SubharmonicEstimate D j family Λ R) (hlin : LinearGrowth D j family)
    (hhalf : HalfSpaceLimit d) (hf : family F) (hm : MinimalInside D F Λ)
    (hp : D.cover p ∈ support D F) (hν : ‖ν‖ = 1) (hρ : 0 < ρ)
    (hdis : Disjoint (localBall D (p+ρ • ν) ρ) (support D F)) : AtContact D F p ν := by
  obtain ⟨_,hβ,hprof⟩ := scalar_contact hd hR hrule hsub hlin hhalf hf hm.1.1 hp hν hρ hdis
  exact contact_of_scalar hd hR hm hν hβ hprof

end Contact

end HubbardRegion
