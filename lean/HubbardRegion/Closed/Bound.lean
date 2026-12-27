-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Closed.Convergence

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Closure
open Ortho

variable {d : Dim} {j : ℕ} {X : Type}
variable [MeasurableSpace X] {μ : Measure X} {F G : Field d X j}
  {u v : X → Spinor}

variable {S : ℕ → Field d X j} {D : Geometry d X} {B : Set X}

def Vanish (μ : Measure X) (F : Field d X j) : Prop :=
  ∀ᵐ x ∂μ, x ∉ phase F → ∀ i a, F.grad i a x = 0

lemma kinetic_on (hf : Square μ F) (hz : Vanish μ F) (B : Set X) (hb : MeasurableSet B) :
    localKinetic μ B F = ∫ x in B, kineticDensity F x ∂μ := by
  have hi := hb.nullMeasurableSet.inter hf.phase
  unfold localKinetic
  rw [← integral_indicator₀ hi, ← integral_indicator hb]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases hx' : x ∈ phase F
  · by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem (show x ∈ B ∩ phase F from ⟨hxB,hx'⟩),
        Set.indicator_of_mem hxB]
    · rw [Set.indicator_of_notMem (show x ∉ B ∩ phase F from fun ha => hxB ha.1),
        Set.indicator_of_notMem hxB]
  · simp [Set.indicator, hx', kineticDensity, hx hx', project]

def comparison (μ : Measure X) (B : Set X) (F G : Field d X j) : ℝ :=
  ∑ i, ∑ a, lower (μ.restrict (B ∩ phase G)) F G (G.grad i a) (F.grad i a)

def loss (μ : Measure X) (B : Set X) (F G : Field d X j)
    (i : Fin j) (a : Fin d.toNat) : ℝ :=
  alpha d / 4 * ∫ x in B ∩ phase G, ‖F.grad i a x - G.grad i a x‖ ^ 2 ∂μ

lemma loss_nonneg (i : Fin j) (a : Fin d.toNat) : 0 ≤ loss μ B F G i a :=
  mul_nonneg (by have := alpha_pos d; positivity) (integral_nonneg fun _ => sq_nonneg _)

lemma split (hg : Square μ G) (B : Set X) :
    (∫ x in B, kineticDensity G x ∂μ) =
      ∑ i, ∑ a, ∫ x in B, Q G x (G.grad i a x) ∂μ := by
  change (∫ x in B, ∑ i, ∑ a, Q G x (G.grad i a x) ∂μ) = _
  have hi (i a) : Integrable (fun x => Q G x (G.grad i a x)) (μ.restrict B) :=
    (hg.integrableQ (hg.grad i a)).integrableOn
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun a _ => hi i a)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun a _ => hi i a

lemma comparison_limit (hf : ∀ n, Square D.vol (S n)) (hg : Square D.vol G)
    (hs : weakSequence D.vol S G) (hb : MeasurableSet B) :
    Tendsto (fun n => comparison D.vol B (S n) G) atTop (𝓝 (localKinetic D.vol B G)) := by
  rw [localKinetic, split hg]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ =>
    lower_limit hf hg hs (hb.nullMeasurableSet.inter hg.phase) Set.inter_subset_right i a

lemma comparison_le (hf : Square μ F) (hg : Square μ G) (hz : Vanish μ F)
    (hb : MeasurableSet B) :
    (∑ i, ∑ a, loss μ B F G i a) + comparison μ B F G ≤ localKinetic μ B F := by
  rw [kinetic_on hf hz B hb]
  apply le_trans _ (setIntegral_mono_set hf.energy.integrableOn
    (Eventually.of_forall fun x => kineticDensity_nonneg F x)
    (Eventually.of_forall (fun _ hx => (show B ∩ phase G ⊆ B from Set.inter_subset_left) hx)))
  rw [split hf, comparison, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ =>
    lower_bound hf hg (hg.grad i a) (hf.grad i a) (B ∩ phase G)

lemma integral_to_strong {f : ℕ → X → Spinor} (hf : ∀ n, MemLp (f n) 2 μ)
    (hu : MemLp u 2 μ)
    (ht : Tendsto (fun n => ∫ x, ‖f n x - u x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    StrongL2 μ f u := by
  have he (n : ℕ) : eLpNorm (f n - u) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖f n x - u x‖ ^ 2 ∂μ)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) ((hf n).sub hu)]
    simp [Real.sqrt_eq_rpow]
  unfold StrongL2
  simp_rw [he]
  simpa [Function.comp_def] using! (ENNReal.continuous_ofReal.tendsto _).comp ht.sqrt

theorem closedness (H : Field d X j → Prop)
    (data : ∀ U, H U → Square D.vol U ∧ Vanish D.vol U) :
    Closedness D j H := by
  intro S G hF hG hs
  have hf := fun n => (data _ (hF n).1).1
  have hg := (data _ hG).1
  refine ⟨rank_one_limit hs (fun n => (hF n).2), fun B hb => ?_⟩
  have ha := comparison_limit hf hg hs hb
  have hbnd (n) := comparison_le (hf n) hg (data _ (hF n).1).2 hb
  have hnn (n) (i) : 0 ≤ ∑ a, loss D.vol B (S n) G i a :=
    Finset.sum_nonneg fun _ _ => loss_nonneg _ _
  refine ⟨?_, phase_volume_limit hs B, ?_⟩
  · intro t ht
    filter_upwards [ha.eventually_const_lt ht] with n hn
    exact hn.trans_le ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hnn n i)).trans (hbnd n))
  · intro hk i a
    have hp : 0 < alpha d / 4 := by have := alpha_pos d; positivity
    apply integral_to_strong (fun n => ((hf n).grad i a).restrict _) ((hg.grad i a).restrict _)
    have hlim := (hk.sub ha).div_const (alpha d / 4)
    rw [sub_self, zero_div] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    rw [le_div_iff₀ hp, mul_comm, le_sub_iff_add_le]
    apply le_trans _ (hbnd n)
    apply add_le_add_left
    exact (Finset.single_le_sum (f := loss D.vol B (S n) G i)
      (fun r _ => loss_nonneg i r) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (fun k _ => hnn n k) (Finset.mem_univ i))

end Closure

end HubbardRegion
