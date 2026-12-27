-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Drop
public import HubbardRegion.Touch.Gain
public import HubbardRegion.Touch.Reduction

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

variable {H K : Field d (Space d) j} {S W : ℕ → Field d (Space d) j}

lemma strong_replace (hs : StrongField (ballVol d) S H)
    (hh : ∀ n, ∀ x ∈ unitBall d, Matches (W n) (S n) x x) :
    strongH1Ball W H := by
  have he (n) := (ae_restrict_mem
    (μ := (volume : Measure (Space d))) (show MeasurableSet (unitBall d) from
      Metric.isOpen_ball.measurableSet)).mono (hh n)
  intro k
  constructor
  · apply (hs k).1.congr
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [he n] with x hx
    simp only [Pi.sub_apply,hx.1]
  intro a
  apply ((hs k).2 a).congr
  intro n
  apply eLpNorm_congr_ae
  filter_upwards [he n] with x hx
  simp only [Pi.sub_apply,hx.2]

lemma improving_limit [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure D.vol] (hd : Atlas D R) (hs : Tendsto s atTop (𝓝[>] 0))
    (hpos : ∀ n, 0 < s n) (hb : ∀ n, s n ≤ R) (hf : Minimizes D F)
    (hl : strongH1Ball (fun n => blown D F (s n)) H)
    (hh : Square (ballVol d) H) (hp : ∀ᵐ x ∂ballVol d, x ∈ phase H) (hflat : Flat χ H)
    (hy : Along χ y) (hdrop : dirichlet (ballVol d) (plus H (testField d i y)) <
      dirichlet (ballVol d) H) : False := by
  obtain ⟨φ,hφ,he⟩ := pick_cut d
  choose W hw hm using fun n => make_change hd (hpos n) (hb n) hf.1.1 hφ he hy i
  have ha := strong_edit hflat hl hφ i y
  have hk := test_square d i y
  exact drop_impossible hd hs hpos hb hf hw hh
    (K := plus H (testField d i y)) ⟨fun k => (hh.val k).add (hk.val k),
      fun k a => (hh.grad k a).add (hk.grad k a)⟩ hl
    (strong_replace (W := fun n => blown D (W n) (s n)) ha hm) hp
    (hp.mono fun _ hx => hflat.equality hx) hdrop

theorem excludes_tangent (d : Dim) : ExcludesTangent d := by
  intro X _ _ _ _ D _ R hd hR j _
  rintro ⟨F,s,ν,u,w,χ,i,hf,hs,hν,ha,hl⟩
  obtain ⟨y,hy,hdrop⟩ := ha.improve hν
  have he : ∀ᶠ n in atTop, 0 < s n ∧ s n ≤ R := by
    filter_upwards [hs.eventually self_mem_nhdsWithin,
      (tendsto_nhdsWithin_iff.mp hs).1.eventually_lt_const hR] with n hn hn'
    exact ⟨hn,hn'.le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let t := fun n => s (n+N)
  have ht : Tendsto t atTop (𝓝[>] 0) := (tendsto_add_atTop_iff_nat N).mpr hs
  refine improving_limit hd ht (fun n => (hN _ (Nat.le_add_left N n)).1)
    (fun n => (hN _ (Nat.le_add_left N n)).2) hf (H := ridge ν u w) ?_
    (ridge_square ν u w) (ha.full hν) (ha.flat ν) hy hdrop
  exact fun k => ⟨(tendsto_add_atTop_iff_nat N).mpr (hl k).1,fun a =>
    (tendsto_add_atTop_iff_nat N).mpr ((hl k).2 a)⟩

end Touch

end HubbardRegion
