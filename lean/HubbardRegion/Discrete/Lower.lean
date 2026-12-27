-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Endpoint

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

variable {d : Dim} {D : Geometry d X}

lemma lower_grad (hf : ∀ n, MemLp (f n) 2 μ)
    (hu : MemLp u 2 μ) (hw : WeakL2 μ f u) :
    ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 (∫ x, ‖u x‖^2 ∂μ)) ∧
      ∀ n, w n ≤ ∫ x, ‖f n x‖^2 ∂μ := by
  have ht := weak_real hf hu hw hu MeasurableSet.univ.nullMeasurableSet
  simp only [setIntegral_univ,real_inner_self_eq_norm_sq] at ht
  refine ⟨fun n => 2 * (∫ x, ⟪u x,f n x⟫_ℝ ∂μ) - (∫ x, ‖u x‖^2 ∂μ),?_,fun n => ?_⟩
  · have hh := (ht.const_mul 2).sub_const (∫ x, ‖u x‖^2 ∂μ)
    rwa [show (2:ℝ) * (∫ x, ‖u x‖^2 ∂μ) - (∫ x, ‖u x‖^2 ∂μ) = (∫ x, ‖u x‖^2 ∂μ) by ring] at hh
  dsimp only
  rw [← integral_const_mul,← integral_sub ((intReal hu (hf n)).const_mul 2)
    (hu.integrable_norm_pow (p := 2) (by decide))]
  refine integral_mono (((intReal hu (hf n)).const_mul 2).sub
    (hu.integrable_norm_pow (p := 2) (by decide)))
    ((hf n).integrable_norm_pow (p := 2) (by decide)) (fun x => ?_)
  linarith only [norm_sub_sq_real (u x) (f n x),sq_nonneg ‖u x - f n x‖]

lemma lower_sum {ι : Type} [Fintype ι] {w : ℕ → ι → X → Spinor} {v : ι → X → Spinor}
    (hf : ∀ n i, MemLp (w n i) 2 μ) (hu : ∀ i, MemLp (v i) 2 μ)
    (hw : ∀ i, WeakL2 μ (fun n => w n i) (v i)) {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 C)) (hb : ∀ n, (∑ i, ∫ x, ‖w n i x‖^2 ∂μ) ≤ p n) :
    (∑ i, ∫ x, ‖v i x‖^2 ∂μ) ≤ C := by
  choose z hz hle using fun i => lower_grad (fun n => hf n i) (hu i) (hw i)
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum _ (fun i _ => hz i)) hp
    (Eventually.of_forall fun n => (Finset.sum_le_sum (fun i _ => hle i n)).trans (hb n))


variable {j : ℕ} {S : ℕ → Field d X j} {G : Field d X j} {U : Set (Space d)}

lemma total_lower (hc : Chart D U) (hf : ∀ n, Square D.vol (S n)) (hg : SobolevTuple D G)
    (hs : weakSequence D.vol S G) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 C))
    (hb : ∀ n, total D (S n) ≤ p n) :
    kinetic D G ≤ C := by
  have h₂ : Square D.vol G := ⟨fun i => (hg i).1, fun i a => ((hg i).2 a).1⟩
  have hz : Vanish D.vol G := vanish_of_components (D := D) (fun i a =>
    chart_zero hc (hg i).1 ((hg i).2 a).1 (interior_zero hc.1 (lift_interior hc hg) i a))
  rw [Direct.kinetic_eq hc hg,Contact.split_total h₂]
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun k _ => Contact.lower_total hf h₂ hs hz i k) hp ?_
  filter_upwards with n
  refine le_trans ?_ (hb n)
  rw [total,Contact.split_total (hf n)]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  have ht := lower_bound (hf n) h₂ (h₂.grad i k) ((hf n).grad i k) Set.univ
  simp only [Measure.restrict_univ] at ht
  exact (le_add_of_nonneg_left (mul_nonneg (by have := alpha_pos d; positivity)
    (integral_nonneg fun _ => sq_nonneg _))).trans ht

lemma total_controls (hf : Square D.vol G) (i : Fin j) (k : Fin d.toNat) :
    (∫ x, ‖G.grad i k x‖^2 ∂D.vol) ≤ total D G / (alpha d/2) := by
  rw [le_div_iff₀ (half_pos (alpha_pos d)),mul_comm,← integral_const_mul]
  exact integral_mono (((hf.grad i k).integrable_norm_pow (p := 2) (by decide)).const_mul _)
    hf.energy (fun x => Direct.coercive G x i k)

end Discrete
end HubbardRegion
