-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Slope

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

open Pieces
variable {d : Dim} {D : Geometry d X} {φ : ℕ → Space d → ℝ} {ψ : Space d → ℝ}

lemma const_tests (hc : Continuous ψ) (hs : HasCompactSupport ψ) : Tests (fun _ => ψ) ψ := by
  obtain ⟨M,hm⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  exact ⟨fun _ => hc,hc,⟨_,hs.isCompact,Set.Subset.rfl,fun _ => Set.Subset.rfl⟩,
    ⟨M,fun _ x => hm ⟨x,rfl⟩⟩,fun _ => tendsto_const_nhds⟩

lemma TestPass.vector (h : TestPass D) (hp : Tests φ ψ)
    (hf : ∀ n, MemLp (f n) 2 D.vol) (hu : MemLp u 2 D.vol) (hw : WeakL2 D.vol f u)
    (hb : ∀ n, lpNorm (f n) 2 D.vol ≤ C) :
    Tendsto (fun n => ∫ x, φ n x • f n (D.cover x)) atTop
      (𝓝 (∫ x, ψ x • u (D.cover x))) := by
  have hi {q : Space d → ℝ} {v : X → Spinor} (hq : Continuous q) (hc : HasCompactSupport q)
      (hv : MemLp v 2 D.vol) (i : Fin 2) :
      (∫ x, q x • v (D.cover x)) i = ∫ x, (q x : ℂ) * v (D.cover x) i := by
    have hh : Integrable (fun x => q x • v (D.cover x)) volume :=
      (h.1 v hv).integrable_smul_left_of_hasCompactSupport hq hc
    change spinProj i _ = _
    rw [← (spinProj i).integral_comp_comm hh]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change (q x • v (D.cover x)) i = _
      rw [PiLp.smul_apply,Complex.real_smul])
  have he : Tendsto (fun n => (∫ x, φ n x • f n (D.cover x)).ofLp) atTop
      (𝓝 (∫ x, ψ x • u (D.cover x)).ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simp_rw [fun n => hi (hp.cont n) (hp.compact n) (hf n) i,
      hi hp.limit hp.compact_limit hu i]
    exact h.2 hp hf hu hw hb i
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).tendsto _).comp he

variable [AddCommGroup X] [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant]

lemma step_by_parts (ha : Touch.Additive D) (hd : TestPass D)
    (hu : MemLp u 2 D.vol) (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    (a : Fin d.toNat) (t : ℝ) :
    (∫ x, ψ x • delta D u t a (D.cover x)) =
      ∫ x, dualStep ψ (axis a) t x • u (D.cover x) := by
  let v : Space d := t • axis a
  have hi : Integrable (fun x => ψ x • u (D.cover x)) volume :=
    (hd.1 u hu).integrable_smul_left_of_hasCompactSupport hc hk
  have hj : Integrable (fun x => ψ x • u (D.cover x + D.cover v)) volume :=
    (hd.1 _ (shift_mem hu (D.cover v))).integrable_smul_left_of_hasCompactSupport hc hk
  have hm : HasCompactSupport (fun x => ψ (x-v)) :=
    hk.comp_homeomorph (Homeomorph.subRight v)
  have hh : Integrable (fun x => ψ (x-v) • u (D.cover x)) volume :=
    (hd.1 u hu).integrable_smul_left_of_hasCompactSupport (hc.comp (continuous_id.sub continuous_const)) hm
  have he : (∫ x, ψ (x-v) • u (D.cover x)) =
      ∫ x, ψ x • u (D.cover x + D.cover v) := by
    rw [← integral_add_right_eq_self (fun x => ψ (x-v) • u (D.cover x)) v]
    simp only [add_sub_cancel_right,ha _ _]
  change (∫ x, ψ x • t⁻¹ • (u (D.cover x + D.cover v) - u (D.cover x))) =
    ∫ x, (t⁻¹ * (ψ (x-v) - ψ x)) • u (D.cover x)
  simp_rw [smul_comm (ψ _) t⁻¹,smul_sub (ψ _),mul_smul,sub_smul]
  rw [integral_smul,integral_smul,integral_sub hj hi,integral_sub hh hi,he]

theorem weak_difference (ha : Touch.Additive D) (hd : TestPass D)
    (hf : ∀ n, MemLp (f n) 2 D.vol) (hu : MemLp u 2 D.vol)
    (hw : WeakL2 D.vol f u) (hb : ∀ n, lpNorm (f n) 2 D.vol ≤ C)
    (a : Fin d.toNat) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hn : ∀ n, s n ≠ 0)
    {L : ℝ} (hv : MemLp v 2 D.vol) (hg : WeakL2 D.vol (fun n => delta D (f n) (s n) a) v)
    (hl : ∀ n, lpNorm (delta D (f n) (s n) a) 2 D.vol ≤ L) :
    WeakPartial (axis a) (u ∘ D.cover) (v ∘ D.cover) := by
  refine ⟨hd.1 _ hu,hd.1 _ hv,?_⟩
  intro q hq hqc
  have hi := hd.vector (const_tests hq.continuous hqc)
    (fun n => delta_mem (hf n) (s n) a) hv hg hl
  have hj := hd.vector (smooth_tests hq hqc (axis a) hs hn) hf hu hw hb
  simp_rw [fun n => step_by_parts ha hd (hf n) hq.continuous hqc a (s n)] at hi
  simpa only [Function.comp_apply,neg_smul,integral_neg] using tendsto_nhds_unique hi hj

end Discrete
end HubbardRegion
