-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Pair

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

variable [AddCommGroup X] [MeasurableAdd₂ X] [μ.IsAddRightInvariant] {K : Set X}

lemma avg_converges (hf : ∀ n, MemLp (f n) 2 μ) (hm : ∀ n, Measurable (f n))
    (hw : WeakL2 μ f 0) (hC : ∀ n, lpNorm (f n) 2 μ ≤ C)
    (hb : MeasurableSet B) (ht : μ B ≠ ⊤) (hk : MeasurableSet K) (hK : μ K ≠ ⊤) :
    Tendsto (fun n => lpNorm (K.indicator (avg μ B (f n))) 2 μ) atTop (𝓝 0) := by
  have ha (n : ℕ) := avg_mem (hf n) (hm n) ht hk hK
  let g := fun n => K.indicator (avg μ B (f n))
  let b := K.indicator (fun _ => (μ.real B + C^2)^2)
  have hv : Tendsto (fun n => ∫ x, ‖g n x‖^2 ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence b
      (fun n => ((ha n).integrable_norm_pow (p := 2) (by decide)).aestronglyMeasurable) ?_ ?_ ?_
    · exact memLp_one_iff_integrable.mp (memLp_indicator_const _ hk.nullMeasurableSet _ (.inr hK))
    · intro n
      filter_upwards with x
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · simp only [g,b,Set.indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _) ((avg_bound (hf n) ht x).trans
          (add_le_add_right (pow_le_pow_left₀ lpNorm_nonneg (hC n) 2) _)) _
      simp [g,b,hx]
    · filter_upwards with x
      by_cases hx : x ∈ K
      · simpa [g,hx] using (avg_weak hf hw hb ht x).norm.pow 2
      simp [g,hx]
  simp only [integral_zero] at hv
  have he (n) : Real.sqrt (∫ x, ‖g n x‖^2 ∂μ) = lpNorm (g n) 2 μ := by
    rw [← lp_square (ha n),Real.sqrt_sq lpNorm_nonneg]
  simpa only [he,Real.sqrt_zero] using hv.sqrt

def SmallShifts (μ : Measure X) (f : ℕ → X → Spinor) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : Set X, MeasurableSet B ∧ μ B ≠ ⊤ ∧ 0 < μ.real B ∧
    ∀ᶠ n in atTop, ∀ y ∈ B, shiftSize μ (f n) y ≤ ε

lemma difference_size (hu : MemLp u 2 μ) (v : X → Spinor) (y : X) :
    shiftSize μ (u-v) y ≤ shiftSize μ u y + shiftSize μ v y := by
  have he : shift (u-v) y - (u-v) = (shift u y-u) - (shift v y-v) := by
    change (shift u y - shift v y) - _ = _
    abel
  rw [shiftSize,he]
  exact lpNorm_sub_le ((shift_mem hu y).sub hu) (by norm_num)

variable [SFinite μ]

lemma weak_zero_norm (hf : ∀ n, MemLp (f n) 2 μ) (hm : ∀ n, Measurable (f n))
    (hw : WeakL2 μ f 0) (hC : ∀ n, lpNorm (f n) 2 μ ≤ C)
    (hk : MeasurableSet K) (hK : μ K ≠ ⊤) (hs : ∀ n x, x ∉ K → f n x = 0)
    (hd : SmallShifts μ f) :
    Tendsto (fun n => lpNorm (f n) 2 μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B,hb,ht,hp,hl⟩ := hd (ε/2) (half_pos hε)
  have hv := avg_converges hf hm hw hC hb ht hk hK
  filter_upwards [hl,hv.eventually_lt_const (mul_pos hp (half_pos hε))] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lpNorm_nonneg]
  have hm' := (avg_capture (hf n) (hm n) ht hb hk hK (hs n) (half_pos hε).le hn).trans_lt hn'
  linarith only [(mul_lt_mul_iff_right₀ hp).mp hm']


lemma cauchy_weak (hf : ∀ n, MemLp (f n) 2 μ) (hm : ∀ n, Measurable (f n))
    (hw : WeakL2 μ f u) (hC : ∀ n, lpNorm (f n) 2 μ ≤ C)
    (hk : MeasurableSet K) (hK : μ K ≠ ⊤) (hs : ∀ n x, x ∉ K → f n x = 0)
    (hd : SmallShifts μ f) :
    CauchySeq (fun n => (hf n).toLp (f n)) := by
  rw [Metric.cauchySeq_iff']
  by_contra! h
  obtain ⟨ε,hε,hn⟩ := h
  choose k hk' hd' using hn
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk' tendsto_id
  let r := fun n => f (k n) - f n
  have hw' : WeakL2 μ r 0 := by
    intro v hv
    have hl := ((hw v hv).comp ht).sub (hw v hv)
    simp only [sub_self] at hl
    simp only [Pi.zero_apply,inner_zero_right,integral_zero]
    refine hl.congr (fun n => ?_)
    simp only [r,Pi.sub_apply,inner_sub_right,Function.comp_apply,
      integral_sub (intInner hv (hf (k n))) (intInner hv (hf n))]
  have hb (n) : lpNorm (r n) 2 μ ≤ C + C :=
    (lpNorm_sub_le (hf (k n)) (by norm_num)).trans (add_le_add (hC _) (hC _))
  have hr : SmallShifts μ r := by
    intro t hp
    obtain ⟨B,hm',hf',hp',h'⟩ := hd (t/2) (half_pos hp)
    refine ⟨B,hm',hf',hp',?_⟩
    filter_upwards [h',ht.eventually h'] with n hn₁ hn₂
    intro y hy
    refine (difference_size (hf (k n)) (f n) y).trans ?_
    linarith only [hn₁ y hy, hn₂ y hy]
  have hv := weak_zero_norm (fun n => (hf (k n)).sub (hf n))
    (fun n => (hm _).sub (hm _)) hw' hb hk hK
    (fun n x hx => by simp [hs _ x hx]) hr
  obtain ⟨n,hn⟩ := (hv.eventually_lt_const hε).exists
  have hh := hd' n
  rw [lp_dist] at hh
  exact hn.not_ge hh

theorem translate_compact [SecondCountableTopology (Lp Spinor 2 μ)]
    (hf : ∀ n, MemLp (f n) 2 μ) (hm : ∀ n, Measurable (f n))
    (hC : ∀ n, (∫ x, ‖f n x‖^2 ∂μ) ≤ C)
    (hk : MeasurableSet K) (hK : μ K ≠ ⊤) (hs : ∀ n x, x ∉ K → f n x = 0)
    (hd : SmallShifts μ f) :
    ∃ (k : ℕ → ℕ) (u : X → Spinor), StrictMono k ∧ MemLp u 2 μ ∧ StrongL2 μ (f ∘ k) u := by
  obtain ⟨k,_,hk',_,hw⟩ := weak_subseq hf hC
  have hb (n) : lpNorm ((f ∘ k) n) 2 μ ≤ Real.sqrt C := by
    rw [← Real.sqrt_sq (lpNorm_nonneg (f := (f ∘ k) n) (p := 2) (μ := μ)), Function.comp_apply,lp_square (hf (k n))]
    exact Real.sqrt_le_sqrt (hC _)
  have hh : SmallShifts μ (f ∘ k) := by
    intro ε hε
    obtain ⟨B,hm',hf',hp',h'⟩ := hd ε hε
    exact ⟨B,hm',hf',hp',hk'.tendsto_atTop.eventually h'⟩
  obtain ⟨w,hw'⟩ := cauchySeq_tendsto_of_complete (cauchy_weak (f := f ∘ k)
    (fun n => hf (k n)) (fun n => hm (k n)) hw hb hk hK (fun n => hs (k n)) hh)
  refine ⟨k, w, hk',Lp.memLp w,?_⟩
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hf (k n)) _ (Lp.memLp w)).mp ?_
  simpa using hw'

end Discrete

end HubbardRegion
