-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Tail

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c C M : ℝ}

lemma shift_ok (hf : Competitor (whole d) F) (y : Space d) :
    Competitor (whole d) (shift F y) ∧ energy (whole d) (shift F y) = energy (whole d) F := by
  have hs := shift_admissible hf.1 y
  have hv : (whole d).vol (phase (shift F y)) = (whole d).vol (phase F) :=
    measure_preimage_add_right volume y (phase F)
  refine ⟨competitor_iff.mpr ⟨hs,hv.trans_ne hf.2.1⟩,?_⟩
  rw [energy,energy,hv,Direct.kinetic_eq Closure.chart_whole hs.1,
    Direct.kinetic_eq Closure.chart_whole hf.1.1]
  exact congrArg (fun z => z + _) (integral_add_right_eq_self (μ := volume) (kineticDensity F) y)

lemma shift_volume (F : Field d (Space d) j) (y : Space d) (r : ℝ) :
    volume.real (phase (shift F y) \ Metric.ball 0 r) = volume.real (phase F \ Metric.ball y r) := by
  have he : phase (shift F y) \ Metric.ball 0 r = (fun z => z+y) ⁻¹' (phase F \ Metric.ball y r) := by
    ext z
    change z+y ∈ phase F ∧ z ∉ Metric.ball 0 r ↔ z+y ∈ phase F ∧ z+y ∉ Metric.ball y r
    simp [Metric.mem_ball,dist_eq_norm]
  rw [he,measureReal_def,measure_preimage_add_right,measureReal_def]

def PhaseTight (F : ℕ → Field d (Space d) j) :=
  ∀ ε > (0:ℝ), ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
    volume.real (phase (F n) \ Metric.ball 0 R) < ε

def MassTight (F : ℕ → Field d (Space d) j) :=
  ∀ ε > (0:ℝ), ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, tailMass (F n) R < ε

variable {S : ℕ → Field d (Space d) j}

theorem phase_tight (hb : Bounds d c C) (hj : 1 ≤ j)
    (hf : ∀ n, Competitor (whole d) (S n))
    (he : Tendsto (fun n => energy (whole d) (S n)) atTop (𝓝 (cost (whole d) j))) :
    ∃ p : ℕ → Space d, PhaseTight (fun n => shift (S n) (p n)) := by
  let M := cost (whole d) j + 1
  obtain ⟨F,hF⟩ := (theorem_1_1 d j hj).1.1
  have hM : 0 ≤ M := add_nonneg ((energy_nonneg _ _).trans_eq hF.2) zero_le_one
  obtain ⟨g,hg,h⟩ := cut_gap d hj M
  obtain ⟨δ,r,hd,hr,hδ⟩ := phase_center hb hj hM h hg
  have hx (n) : ∃ y, energy (whole d) (S n) ≤ M → energy (whole d) (S n) < cost (whole d) j + δ/2 →
      δ ≤ exchangeDensity d.toNat * localPhase (S n) y r := by
    by_cases hn : energy (whole d) (S n) ≤ M ∧ energy (whole d) (S n) < cost (whole d) j + δ/2
    · obtain ⟨y,hy⟩ := hδ _ (hf n) hn.1 hn.2
      exact ⟨y,fun _ _ => hy⟩
    exact ⟨0,fun h₁ h₂ => (hn ⟨h₁,h₂⟩).elim⟩
  choose p hp using hx
  refine ⟨p,fun ε hε => ?_⟩
  have ha := exchangeDensity_pos d
  let τ := min g (min δ (exchangeDensity d.toNat * ε))
  have ht : 0 < τ := lt_min hg (lt_min hd (by positivity))
  obtain ⟨R,hR,hgap⟩ := h τ ht (min_le_left _ _)
  let s := max R (2*r)
  have h₁ : τ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : τ ≤ exchangeDensity d.toNat * ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s,lt_max_of_lt_left hR,?_⟩
  filter_upwards [he.eventually_lt_const (lt_add_one _),
    he.eventually_lt_const (lt_add_of_pos_right _ (half_pos ht))] with n hn hn'
  have hl := hp n hn.le (by linarith)
  have hs : r ≤ s/2 := by unfold s; linarith [le_max_right R (2*r)]
  have hs' := h₁.trans (hl.trans (mul_le_mul_of_nonneg_left (localPhase_mono (hf n) _ hs) ha.le))
  have hu := (hgap _ (hf n) hn.le hn' s (le_max_left _ _) (p n)).resolve_left hs'.not_gt
  rw [shift_volume]
  exact lt_of_mul_lt_mul_left (hu.trans_le h₂) ha.le

theorem mass_tight [NeZero j] (hb : Bounds d c C)
    (hf : ∀ n, Competitor (whole d) (S n))
    (hm : 0 ≤ M) (he : ∀ n, energy (whole d) (S n) ≤ M)
    (ht : PhaseTight S) : MassTight S := by
  intro ε hε
  obtain ⟨L,_,hL⟩ := shell_cut d
  let K := Real.pi/2*L
  let μ := (M + slopeCost d K*j + 1)/ε
  have hn := slope_nonneg d K
  have hμ : 0 < μ := by unfold μ; positivity
  have hp := pressure_pos d hμ
  obtain ⟨R,hR,hr⟩ := ht (1/pressureCost d μ) (by positivity)
  obtain ⟨B⟩ := disk_cut hL 0 hR.le
  refine ⟨R+1,by positivity,?_⟩
  filter_upwards [hr] with n hn
  have h₁ := outside_pressure hb (hf n) B hμ
  have h₂ := (lt_div_iff₀' hp).mp hn
  apply lt_of_mul_lt_mul_left _ hμ.le
  have h₃ : μ*ε = M + slopeCost d K*j + 1 := div_mul_cancel₀ _ hε.ne'
  unfold K at h₃
  linarith only [h₁,h₂,h₃,he n]

end Size

end HubbardRegion
