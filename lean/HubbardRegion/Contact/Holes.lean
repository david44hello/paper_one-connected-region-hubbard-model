-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.BlowUp
public import HubbardRegion.Contact.Phase

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

lemma zero_mass {μ : Measure X} [IsFiniteMeasure μ] {ι : Type} {l : Filter ι}
    {f : ι → X → ℝ} {g : X → ℝ} (hg : Measurable g) (h : TendstoInMeasure μ f l g) :
    Tendsto (fun i => μ {x | 0 < g x ∧ f i x = 0}) l (𝓝 0) := by
  let ε := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  let A := fun n => g ⁻¹' Set.Ioo 0 (ε n)
  have ha : Antitone A := by
    intro n m hnm
    exact Set.preimage_mono (Set.Ioo_subset_Ioo le_rfl
      (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  have he : (⋂ n, A n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hp : 0 < g x := (Set.mem_iInter.mp hx 0).1
    obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hp).exists
    exact (Set.mem_iInter.mp hx k).2.not_ge hk.le
  have ht := tendsto_measure_iInter_atTop
    (s := A) (μ := μ) (fun n => (hg measurableSet_Ioo).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  refine ENNReal.tendsto_nhds_zero.mpr (fun δ hδ => ?_)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hδ).exists
  have hd := (tendstoInMeasure_iff_norm.mp h) (ε n) (by unfold ε; positivity)
  have hd' := hd.const_add (μ (A n))
  rw [add_zero] at hd'
  filter_upwards [hd'.eventually_lt_const hn] with i hi
  refine ((measure_mono ?_).trans (measure_union_le _ _)).trans hi.le
  rintro x ⟨hx,hf⟩
  by_cases hp : g x < ε n
  · exact Or.inl ⟨hx,hp⟩
  · apply Or.inr
    simp only [Set.mem_ofPred_eq,hf,zero_sub,Real.norm_eq_abs,abs_neg,abs_of_pos hx]
    exact le_of_not_gt hp

theorem missing_phase {p ν : Space d} {β : ℝ} (hb : 0 < β)
    (h : ScalarProfile D F p ν β) :
    Tendsto (fun r : ℝ => volume {x : Space d | x ∈ Metric.ball 0 1 ∧
        ⟪x,ν⟫_ℝ < 0 ∧ density (blowUp D F p r) x = 0}) (𝓝[>] 0) (𝓝 0) := by
  let μ := (volume : Measure (Space d)).restrict (Metric.ball 0 2)
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let f := fun (r : ℝ) (x : Space d) => magnitude F (D.cover (p+r • x)) / r
  let g := fun x => β * negativePart ν x
  have hc : Continuous g := by unfold g negativePart; fun_prop
  have hl : TendstoInMeasure μ f (𝓝[>] 0) g :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (zero_mass hc.measurable hl) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  dsimp only [μ]
  rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
  refine measure_mono ?_
  rintro x ⟨hx,hn,hz⟩
  refine ⟨⟨mul_pos hb (lt_max_of_lt_left (neg_pos.mpr hn)),?_⟩,
    Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hx⟩
  have he (i : Fin j) : F.value i (D.cover (p+r • x)) = 0 :=
    (smul_eq_zero.mp (show r⁻¹ • F.value i (D.cover (p+r • x)) = 0 from
      zero_off_phase (blowUp D F p r) (x := x) (not_lt_of_ge hz.le) i)).resolve_left
      (inv_ne_zero hr.ne')
  simp [f,magnitude,density,he]

end Contact

end HubbardRegion
