-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Bound
public import HubbardRegion.Closed.Lemma

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Direct

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : ℕ → Field d X j} {G : Field d X j} {e : ℝ}

lemma gram_pair {u v : X → Spinor} {μ : Measure X} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u,hv.toLp v⟫_ℂ = ∫ x, ⟪u x, v x⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp [hx,hy]

lemma gram_limit (hF : ∀ n, SobolevTuple D (F n)) (hG : SobolevTuple D G)
    (hs : ∀ i, StrongL2 D.vol (fun n => (F n).value i) (G.value i)) (i k : Fin j) :
    Tendsto (fun n => gram D (F n) i k) atTop (𝓝 (gram D G i k)) := by
  have ht (r : Fin j) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => (F n).value r) (fun n => (hF n r).1) _ (hG r).1).mpr (hs r)
  simpa only [gram_pair, gram, Matrix.of_apply] using (ht i).inner (𝕜 := ℂ) (ht k)

lemma vol_bound (hF : ∀ n, Competitor D (F n)) (ht : Tendsto (fun n => energy D (F n)) atTop (𝓝 e))
    (hv : D.vol (phase G) ≤ liminf (fun n => D.vol (phase (F n))) atTop) :
    D.vol (phase G) ≠ ⊤ := by
  have ha := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  have hh : ∀ᶠ n in atTop, D.vol (phase (F n)) ≤
      ENNReal.ofReal ((e + 1) / exchangeDensity d.toNat) := by
    filter_upwards [ht.eventually_lt_const (lt_add_one e)] with n hn
    rw [← ENNReal.ofReal_toReal (hF n).2.1]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ ha, mul_comm]
    exact (le_add_of_nonneg_left (integral_nonneg (μ := D.vol.restrict (phase (F n)))
      (kineticDensity_nonneg (F n)))).trans hn.le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hv.trans (liminf_le_of_frequently_le' hh.frequently))

lemma vol_lower (hF : ∀ n, Competitor D (F n)) (hf : D.vol (phase G) ≠ ⊤)
    (hv : D.vol (phase G) ≤ liminf (fun n => D.vol (phase (F n))) atTop)
    (c : ℝ) (hc : c < (D.vol (phase G)).toReal) :
    ∀ᶠ n in atTop, c < (D.vol (phase (F n))).toReal := by
  by_cases hz : c < 0
  · exact Eventually.of_forall fun _ => hz.trans_le ENNReal.toReal_nonneg
  have hh : ENNReal.ofReal c < D.vol (phase G) := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal (le_of_not_gt hz)]
    exact hc
  filter_upwards [eventually_lt_of_lt_liminf (hh.trans_le hv)] with n hn
  simpa only [ENNReal.toReal_ofReal (le_of_not_gt hz)] using
    (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hF n).2.1).mpr hn

theorem limit_lower (hcl : Closedness D j (SobolevTuple D))
    (hF : ∀ n, Competitor D (F n)) (hG : SobolevTuple D G) (hs : weakSequence D.vol F G)
    (ht : Tendsto (fun n => energy D (F n)) atTop (𝓝 e)) :
    Competitor D G ∧ energy D G ≤ e := by
  obtain ⟨hr, hh⟩ := hcl F G (fun n => ⟨(hF n).1.1, (hF n).1.2.2⟩) hG hs
  obtain ⟨hk, hv, _⟩ := hh Set.univ MeasurableSet.univ
  simp only [localKinetic, Set.univ_inter] at hk hv
  change ∀ a < kinetic D G, ∀ᶠ n in atTop, a < kinetic D (F n) at hk
  have hf := vol_bound hF ht hv
  refine ⟨Ortho.competitor_iff.mpr ⟨⟨hG, ?_, hr⟩,hf⟩, ?_⟩
  · ext i k
    have h := gram_limit (fun n => (hF n).1.1) hG (fun i => (hs i).1) i k
    simp_rw [fun n => (hF n).1.2.1] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · have ha := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
    by_contra! h
    obtain ⟨a,hea,hag⟩ := exists_between h
    let t := (energy D G - a) / 2
    have hp : 0 < t := half_pos (sub_pos.mpr hag)
    obtain ⟨n,hn,hn',hn''⟩ := ((ht.eventually_lt_const hea).and
      ((hk _ (sub_lt_self _ hp)).and (vol_lower hF hf hv _ (sub_lt_self _ (div_pos hp ha))))).exists
    have hw := mul_lt_mul_of_pos_left hn'' ha
    rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at hw
    unfold t energy at *
    linarith only [hn, hn', hw]

end Direct

end HubbardRegion
