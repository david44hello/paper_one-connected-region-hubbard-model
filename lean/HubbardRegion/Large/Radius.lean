-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Cells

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

def Fits (d : Dim) (j : ℕ) (W : ℝ) : Prop :=
  24 ≤ W ∧ ∀ H : Field d (Space d) j, Minimizes (whole d) H →
    ∃ p, support (whole d) H ⊆ Metric.ball p (W/8)

lemma fits (hc : 0 < C) (hs : ContinuumSize d C) (hj : 1 ≤ j) :
    Fits d j (spanScale d (max 24 (4*C)) j) := by
  let W := spanScale d (max 24 (4*C)) j
  let V := spanScale d C j
  have hv : 0 < V := span_pos hc hj
  have hd := dim_toReal_pos d
  have hW : 24 ≤ W := (le_max_left _ _).trans (le_mul_of_one_le_right
    (by positivity) (Real.one_le_rpow (by exact_mod_cast hj : (1:ℝ) ≤ j) (by positivity)))
  have hV : 4*V ≤ W := by
    unfold V W spanScale
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨hW,fun H hH => ?_⟩
  obtain ⟨p,hp⟩ := ((hs j hj).1 H hH).1
  refine ⟨p,fun x hx => ?_⟩
  change dist x p < W/8
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by linarith), EuclideanSpace.real_norm_sq_eq]
  have h₁ : (∑ i, ((x-p) i)^2) ≤ ∑ _i : Fin d.toNat, (V/8)^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [PiLp.sub_apply,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp x hx i) _
  refine lt_of_le_of_lt h₁ ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (d.toNat:ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (V/8)),sq_pos_of_pos hv,
    pow_le_pow_left₀ (by positivity) hV 2]

lemma translated_ball (F : Field d (Space d) j) (p z : Space d) (r : ℝ) :
    volume.real (phase (shift F p) \ Metric.ball z r) =
      volume.real (phase F \ Metric.ball (z+p) r) := by
  have he : phase (shift F p) \ Metric.ball z r =
      (fun x => x+p) ⁻¹' (phase F \ Metric.ball (z+p) r) := by
    ext x
    change x+p ∈ phase F ∧ x ∉ Metric.ball z r ↔ x+p ∈ phase F ∧ x+p ∉ Metric.ball (z+p) r
    rw [Metric.mem_ball,Metric.mem_ball,dist_add_right]
  rw [he,measureReal_def,measure_preimage_add_right,measureReal_def]

theorem uniform_volume (hj : 1 ≤ j) (h : Fits d j W) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ F : Field d (Space d) j, Competitor (whole d) F →
      energy (whole d) F < cost (whole d) j + η →
      ∃ p, volume.real (phase F \ Metric.ball p (W/8)) < δ := by
  by_contra! hn
  choose f hf he hd using fun n => hn _ (Mixture.tol_pos n)
  have ht : Tendsto (fun n => energy (whole d) (f n)) atTop (𝓝 (cost (whole d) j)) := by
    have ht := Mixture.tol_zero.const_add (cost (whole d) j)
    rw [add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => cost_le (hf n)) (fun n => (he n).le)
  obtain ⟨k,p,G,_,hg,_,hs⟩ := lemma_3_6 d j hj f hf ht
  obtain ⟨q,hq⟩ := h.2 G hg
  have hu : ∀ᵐ x ∂volume, x ∈ phase G → x ∈ Metric.ball q (W/8) :=
    (Slab.supported_phase G).mono fun _ hx hm => hq (hx hm)
  obtain ⟨n,hn'⟩ := (hs.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)).exists
  have hl : volume (phase (shift (f (k n)) (p n)) \ Metric.ball q (W/8)) < ENNReal.ofReal δ := by
    refine lt_of_le_of_lt (measure_mono_ae ?_) hn'
    filter_upwards [hu] with x hx hm
    exact Or.inl ⟨hm.1,fun h' => hm.2 (hx h')⟩
  have hv := ENNReal.toReal_lt_toReal (ne_top_of_lt hl) ENNReal.ofReal_ne_top |>.mpr hl
  rw [ENNReal.toReal_ofReal hδ.le,← measureReal_def,translated_ball] at hv
  exact hv.not_ge (hd _ _)

end Large

end HubbardRegion
