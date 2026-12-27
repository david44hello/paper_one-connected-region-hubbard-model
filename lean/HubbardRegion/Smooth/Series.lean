-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Density

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Smooth
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ι : Type} [Fintype ι]

/-- Simultaneous control of the errors after multiplication by n+1. -/
lemma fast_series {g : ℕ → X → Spinor} (hm : ∀ n, MemLp (g n) 2 μ)
    (hb : ∀ n, eLpNorm (g n) 2 μ ≤ ENNReal.ofReal ((1/2:ℝ)^n)) :
    ∃ b : X → ℝ, MemLp b 2 μ ∧ ∀ᵐ x ∂μ,
      (∀ n, ‖g n x‖ ≤ b x) ∧ Tendsto (fun n => ‖g n x‖) atTop (𝓝 0) := by
  let v := fun n => (hm n).norm.toLp (fun x => ‖g n x‖)
  have ht : ∑' n, ‖v n‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum fun n => ?_)
    unfold v
    rw [Lp.enorm_toLp,eLpNorm_norm _ (hm n).aestronglyMeasurable]
    exact hb n
  let B := ∑' n, v n
  refine ⟨B,Lp.memLp B,?_⟩
  filter_upwards [Lp.hasSum_coeFn_tsum ht,
    ae_all_iff.mpr (fun n => (hm n).norm.coeFn_toLp)] with x hx hx'
  have hs : HasSum (fun n => ‖g n x‖) (B x) := by
    convert hx using 1
    exact funext (fun n => (hx' n).symm)
  refine ⟨fun n => ?_,hs.summable.tendsto_atTop_zero⟩
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n (fun _ _ => norm_nonneg _)

lemma select_fast {g : ι → ℕ → X → Spinor}
    (hm : ∀ i n, MemLp (g i n) 2 μ)
    (hl : ∀ i, Tendsto (fun n => eLpNorm (g i n) 2 μ) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (b : X → ℝ), MemLp b 2 μ ∧ ∀ᵐ x ∂μ,
      (∀ i (n : ℕ), ((n:ℝ)+1) * ‖g i (k n) x‖ ≤ b x) ∧
      ∀ i, Tendsto (fun n : ℕ => ((n:ℝ)+1) * ‖g i (k n) x‖) atTop (𝓝 0) := by
  let v := fun (n : ℕ) m i => ((n:ℝ)+1) • g i m
  have hex (n : ℕ) : ∃ m, ∀ i, eLpNorm (v n m i) 2 μ ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
    refine Eventually.exists (f := (atTop : Filter ℕ)) (eventually_all.mpr fun i => ?_)
    have ht : Tendsto (fun m => eLpNorm (v n m i) 2 μ) atTop (𝓝 0) := by
      simp only [v,eLpNorm_const_smul]
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (a := ‖(n:ℝ)+1‖ₑ) (hl i) (Or.inr enorm_ne_top)
    exact (ht.eventually_lt_const (by positivity)).mono fun _ h => h.le
  choose k hk using hex
  choose B hB hgood using fun i => fast_series (g := fun n => v n (k n) i)
    (fun n => (hm i _).const_smul _) (fun n => hk n i)
  refine ⟨k,fun x => ∑ i, B i x,memLp_finsetSum _ (fun i _ => hB i),?_⟩
  filter_upwards [ae_all_iff.mpr hgood] with x hx
  have he (i) (n : ℕ) : ‖v n (k n) i x‖ = ((n:ℝ)+1) * ‖g i (k n) x‖ := by
    simp only [v,Pi.smul_apply,norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  constructor
  · intro i n
    rw [← he]
    exact ((hx i).1 n).trans (Finset.single_le_sum
      (f := fun i => B i x) (fun r _ => (norm_nonneg _).trans ((hx r).1 n)) (Finset.mem_univ i))
  · intro i
    simp_rw [← he]
    exact (hx i).2

end Smooth

end HubbardRegion
