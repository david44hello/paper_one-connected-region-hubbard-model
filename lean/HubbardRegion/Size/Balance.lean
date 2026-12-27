-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.AverageSq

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

open HubbardSurface
open scoped ComplexOrder
variable {c' C' μ : ℝ}

def pressureCost (d : Dim) (μ : ℝ) := fermiL1 d * μ ^ (1+d.toReal/2)

lemma pressure_pos (d : Dim) (hm : 0 < μ) : 0 < pressureCost d μ :=
  mul_pos (fermiL1_pos d) (Real.rpow_pos_of_pos hm _)

lemma Localizer.pressure_le [NeZero j] (h : Localizer D p 1 (1/2) K χ dχ)
    (hb : Bounds d c' C') (ha : Atlas D 1) (hg : Admissible D G) (hm : 0 < μ) :
    μ * (∫ x, density (weighted G χ dχ) x ∂D.vol) ≤ kinetic D (weighted G χ dχ) +
      pressureCost d μ * unitBall d := by
  obtain ⟨H,hs,hr,hg',hk,hv⟩ := h.copy G hg
  obtain ⟨_,hd,_⟩ := ha.around p
  have hfin := (hd.locallyFinite p 1).ne
  have hle := measure_mono (μ := D.vol) (h.inside G)
  have hvol := ENNReal.toReal_mono hfin hle
  have hvol' : (D.vol (localBall D p 1)).toReal = unitBall d := by
    simpa only [measureReal_def,one_pow,mul_one,unitBall] using ha.ball_volume p one_pos le_rfl
  have hg₁ := h.smooth.mul ha hg.1
  have ht := gram_difference hg.1 hg₁ (h.shrinks ha G)
  rw [hg.2.1,← hg'] at ht
  have hl := pressure hb hs hr (hv.trans_ne (ne_top_of_le_ne_top hfin hle)) ht hm
  rw [hk,hg',trace_gram hg₁,hv] at hl
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hvol.trans_eq hvol') (pressure_pos d hm).le))

lemma local_balance [NeZero j] (h : Localizer D p 1 (1/2) K χ dχ)
    (hb : Bounds d c' C') (ha : Atlas D 1) (hg : Stable D G Λ)
    (hu : Mean D G C u) (hc : 0 < C) (hm : Λ < μ) :
    (μ-Λ) * u (D.cover p)^2 ≤ meanFactor d C *
      ((d.toNat:ℝ)*K^2 * unitBall d * peak u + pressureCost d μ * unitBall d) := by
  have hl := h.pressure_le hb ha hg.valid.1 (hg.nonneg.trans_lt hm)
  have hk := hg.cut h.smooth ha
  have hq := h.error ha hg.valid.1.1
  have hmass := mul_le_mul_of_nonneg_left (hu.unit_mass ha hg.valid.1 hc p)
    (by positivity : 0 ≤ (d.toNat:ℝ)*K^2)
  have hs := (hu.square ha hg.valid.1 p).trans
    (mul_le_mul_of_nonneg_left (h.mass ha hg.valid.1.1) (factor_pos d hc).le)
  refine (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hm.le)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (factor_pos d hc).le
  linarith only [hl,hk,hq,hmass]

def price (d : Dim) (K C Λ : ℝ) :=
  Λ + (1 + meanFactor d C * ((d.toNat:ℝ)*K^2*unitBall d))

def amplitude (d : Dim) (K C Λ : ℝ) :=
  Real.sqrt (meanFactor d C * (pressureCost d (price d K C Λ) * unitBall d))

lemma price_high (d : Dim) (K Λ : ℝ) (hc : 0 < C) : Λ < price d K C Λ := by
  have := factor_pos d hc
  have := unitBall_pos d
  unfold price
  exact lt_add_of_pos_right _ (by positivity)

lemma amplitude_pos (d : Dim) (K : ℝ) (hh : 0 ≤ Λ) (hc : 0 < C) : 0 < amplitude d K C Λ :=
  Real.sqrt_pos.mpr (mul_pos (factor_pos d hc) (mul_pos
    (pressure_pos d (hh.trans_lt (price_high d K Λ hc))) (unitBall_pos d)))

def UnitCut (d : Dim) (K : ℝ) :=
  ∀ p : Space d, ∃ φ, InteriorTest (Metric.ball p 1) φ ∧ (∀ x, φ x ∈ Set.Icc 0 1) ∧
    (∀ x ∈ Metric.ball p (1/2), φ x = 1) ∧
    ∀ x k, ‖fderiv ℝ φ x (axis (d := d) k)‖ ≤ K

lemma unit_cut (d : Dim) : ∃ K, 0 < K ∧ UnitCut d K := by
  obtain ⟨K,hK,h⟩ := ball_bump d
  refine ⟨K,hK,fun p => ?_⟩
  obtain ⟨φ,hs,hc,ht,hr,hi,hg⟩ := h p 1 one_pos
  exact ⟨φ,⟨hs,hc,ht⟩,hr,hi,by simpa using hg⟩

theorem amplitude_bound [NeZero j] (hb : Bounds d c' C') (ha : Atlas D 1)
    (hg : Stable D G Λ) (hu : Mean D G C u) (hc : 0 < C) (ht : UnitCut d K) (x : X) :
    u x ≤ amplitude d K C Λ := by
  let μ := price d K C Λ
  have hm : Λ < μ := price_high _ _ _ hc
  let Y := meanFactor d C * ((d.toNat:ℝ)*K^2 * unitBall d * peak u + pressureCost d μ * unitBall d)
  have hx : peak u ≤ Y/(μ-Λ) := by
    refine csSup_le ⟨_,Set.mem_range_self x⟩ ?_
    rintro _ ⟨y,rfl⟩
    obtain ⟨p,rfl⟩ := ha.onto y
    obtain ⟨φ,hφ,h₀,h₁,hK⟩ := ht p
    obtain ⟨χ,dχ,hχ⟩ := localizer_of_bump ha le_rfl (by norm_num) hφ h₀ h₁ hK
    exact (le_div_iff₀' (sub_pos.mpr hm)).mpr (local_balance hχ hb ha hg hu hc hm)
  have hy := (le_div_iff₀' (sub_pos.mpr hm)).mp hx
  refine Real.le_sqrt_of_sq_le ((hu.peak ha hg.valid.1 hc x).trans ?_)
  unfold Y μ price at hy
  unfold price
  linarith only [hy]

end Size

end HubbardRegion
