-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Ridge

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

def flatCost (G : Field d X j) (x : X) := ∑ i, ∑ a, ‖G.grad i a x‖^2

def dirichlet (μ : Measure X) (G : Field d X j) := ∫ x, flatCost G x ∂μ

variable {μ : Measure X} {S : ℕ → Field d X j}

lemma flat_integrable (hf : Square μ F) : Integrable (flatCost F) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    (hf.grad i a).integrable_norm_pow (p := 2) (by decide)

lemma split_dirichlet (hf : Square μ F) :
    dirichlet μ F = ∑ i, ∑ a, ∫ x, ‖F.grad i a x‖^2 ∂μ := by
  unfold dirichlet flatCost
  have hi (i a) := (hf.grad i a).integrable_norm_pow (p := 2) (by decide)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun a _ => hi i a)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun a _ => hi i a

lemma dirichlet_limit (hf : Square μ F) (hm : ∀ n, Square μ (S n))
    (h : StrongField μ S F) :
    Tendsto (fun n => dirichlet μ (S n)) atTop (𝓝 (dirichlet μ F)) := by
  simp_rw [split_dirichlet hf,fun n => split_dirichlet (hm n)]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ =>
    strong_sq ((h i).2 a) (fun n => (hm n).grad i a) (hf.grad i a)

omit [MeasurableSpace X] in
lemma kinetic_le_flat {x : X} (hr : Line F x) : kineticDensity F x ≤ flatCost F x := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
  by_cases hx : x ∈ phase F
  · have he := retract_line hx hr
    have ht := term_le d (polar_unit he.1) (F.grad i a x)
    rw [term,he.2.2] at ht
    exact ht
  · have hz := zero_off_phase F hx
    simpa [project,hz] using mul_le_of_le_one_left (sq_nonneg ‖F.grad i a x‖) (alpha_le_one d)

lemma integrated_le_flat (hf : Square μ F) (hr : ∀ᵐ x ∂μ, Line F x) :
    (∫ x, kineticDensity F x ∂μ) ≤ dirichlet μ F :=
  integral_mono_ae hf.energy (flat_integrable hf) (hr.mono fun _ hx => kinetic_le_flat hx)

lemma lower_witness (hf : Square D.vol F) (hm : ∀ n, Square D.vol (S n))
    (h : StrongField D.vol S F) (hp : ∀ᵐ x ∂D.vol, x ∈ phase F)
    (he : ∀ᵐ x ∂D.vol, kineticDensity F x = flatCost F x) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (dirichlet D.vol F)) ∧
      ∀ n, b n ≤ ∫ x, kineticDensity (S n) x ∂D.vol := by
  have hz : Vanish D.vol F := hp.mono fun _ hx hn => (hn hx).elim
  have hl := strong_field_weak h hm hf
  let L := fun n i a => lower D.vol (S n) F (F.grad i a) ((S n).grad i a)
  refine ⟨fun n => ∑ i, ∑ a, L n i a,?_,fun n => ?_⟩
  · rw [dirichlet,← integral_congr_ae he,split_total hf]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => lower_total hm hf hl hz i a
  rw [split_total (hm n)]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
  have hb := lower_bound (hm n) hf (hf.grad i a) ((hm n).grad i a) Set.univ
  simp only [Measure.restrict_univ] at hb
  exact (le_add_of_nonneg_left (mul_nonneg (by have := alpha_pos d; positivity)
    (integral_nonneg fun _ => sq_nonneg _))).trans hb

lemma field_gram_limit (hf : Square D.vol F) (hm : ∀ n, Square D.vol (S n))
    (h : StrongField D.vol S F) :
    Tendsto (fun n => gram D (S n)) atTop (𝓝 (gram D F)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  have ht (i) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (hm n).val i)
    _ (hf.val i)).mpr (h i).1
  simpa only [Direct.gram_pair,gram,Matrix.of_apply] using (ht i).inner (𝕜 := ℂ) (ht k)

end Touch

end HubbardRegion
