-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Radius
public import HubbardRegion.Pieces.ScalarOrbit

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

open Size Ortho
variable {F : Field d (Space d) j} {y : Space d} {C δ : ℝ}

lemma tail_test (d : Dim) (j : ℕ) [NeZero j] (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (F : Field d (Space d) j) (r : ℝ), 0 < r →
      Competitor (whole d) F → energy (whole d) F ≤ M →
      volume.real (phase F \ Metric.ball 0 r) < δ → tailMass F (r+1) < ε := by
  obtain ⟨c,C,hb⟩ := energy_bounds d
  obtain ⟨L,_,hL⟩ := shell_cut d
  let K := Real.pi/2*L
  let μ := (M + slopeCost d K*j + 1)/ε
  have hn := slope_nonneg d K
  have hμ : 0 < μ := by unfold μ; positivity
  have hp := pressure_pos d hμ
  refine ⟨1/pressureCost d μ,by positivity,?_⟩
  intro F r hr hf he hv
  obtain ⟨B⟩ := disk_cut hL 0 hr.le
  have h₁ := outside_pressure hb hf B hμ
  have h₂ := (lt_div_iff₀' hp).mp hv
  apply lt_of_mul_lt_mul_left _ hμ.le
  have h₃ : μ*ε = M + slopeCost d K*j + 1 := div_mul_cancel₀ _ hε.ne'
  unfold K at h₃
  linarith only [h₁,h₂,h₃,he]

lemma shifted_tail {v : Space d → ℝ} (F : Field d (Space d) 1)
    (hd : ∀ x, density F x = v x / j) (p : Space d) (r : ℝ) :
    tailMass (shift F p) r = (∫ x in (Metric.ball p r)ᶜ, v x) / j := by
  classical
  rw [tailMass,← integral_indicator Metric.isOpen_ball.measurableSet.compl,← integral_div,
    ← integral_indicator Metric.isOpen_ball.measurableSet.compl,
    ← integral_add_right_eq_self ((Metric.ball p r)ᶜ.indicator (fun x => v x / j)) p]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Set.indicator_apply,Set.indicator_apply]
  change (if x ∈ (Metric.ball (0 : Space d) r)ᶜ then density F (x+p) else 0) = _
  simp [Metric.mem_ball,dist_eq_norm,hd]

lemma negligible {v : Space d → ℝ} (hj : 1 ≤ j) (hw : 24 ≤ W)
    (hv : Integrable v volume) (hv₀ : ∀ x, 0 ≤ v x) (hm : (∫ x, v x) = (j:ℝ))
    (F : Field d (Space d) 1) (hd : ∀ x, density F x = v x / j) (p : Space d)
    (ht : tailMass (shift F p) (W/8+1) < ε/j) :
    j - (∫ x in innerCube p W, v x) < ε := by
  rw [shifted_tail F hd] at ht
  have hle : Metric.ball p (W/8+1) ⊆ innerCube p W := by
    intro x hx a
    have hq := (PiLp.norm_apply_le (x-p) a).trans_lt (show ‖x-p‖ < _ by rwa [← dist_eq_norm])
    rw [PiLp.sub_apply,Real.norm_eq_abs] at hq
    linarith
  have h := integral_add_compl Metric.isOpen_ball.measurableSet hv (s := Metric.ball p (W/8+1))
  have h₁ := setIntegral_mono_set hv.integrableOn (Eventually.of_forall hv₀)
    (Eventually.of_forall fun _ hx => hle hx)
  have hh := (div_lt_div_iff_of_pos_right (by exact_mod_cast hj : 0 < (j:ℝ))).mp ht
  linarith only [h,hm,h₁,hh]

lemma small_excess (hj : 1 ≤ j) (h : Fits d j W) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (F : Field d (Space d) j) (A : Set (Space d)),
      Competitor (whole d) F → volume A ≠ ⊤ →
      energy (whole d) F + exchangeDensity d.toNat * volume.real (A \ phase F) <
        cost (whole d) j + η →
      ∃ p, volume.real (A \ Metric.ball p (W/8)) < δ := by
  have ha := exchangeDensity_pos d
  obtain ⟨η,hη,hu⟩ := uniform_volume hj h (half_pos hδ)
  refine ⟨min 1 (min η (exchangeDensity d.toNat * (δ/2))),by positivity, min_le_left _ _,?_⟩
  intro F A hf hA he
  have hx := he.trans_le (add_le_add le_rfl (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hn : 0 ≤ exchangeDensity d.toNat * volume.real (A \ phase F) :=
    mul_nonneg ha.le ENNReal.toReal_nonneg
  obtain ⟨p,hp⟩ := hu F hf (by linarith only [hx,hn])
  have hv : volume.real (A \ phase F) < δ/2 := by
    have hh := he.trans_le (add_le_add le_rfl (le_trans (min_le_right _ _) (min_le_right _ _)))
    exact lt_of_mul_lt_mul_left (by linarith only [hh,cost_le hf]) ha.le
  have hsub : A \ Metric.ball p (W/8) ⊆ (A \ phase F) ∪ (phase F \ Metric.ball p (W/8)) :=
    fun x hx => (em (x ∈ phase F)).elim (fun h => Or.inr ⟨h,hx.2⟩) (fun h => Or.inl ⟨hx.1,h⟩)
  have hfin : volume ((A \ phase F) ∪ (phase F \ Metric.ball p (W/8))) ≠ ⊤ :=
    measure_union_ne_top (measure_ne_top_of_subset Set.sdiff_subset hA)
      (measure_ne_top_of_subset Set.sdiff_subset hf.2.1)
  refine ⟨p,lt_of_le_of_lt ((measureReal_mono hsub hfin).trans (measureReal_union_le _ _)) ?_⟩
  linarith only [hp,hv]

end Large

end HubbardRegion
