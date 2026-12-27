-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Test
public import HubbardRegion.Pieces.RellichTorus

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

structure Tests (φ : ℕ → Space d → ℝ) (ψ : Space d → ℝ) : Prop where
  cont : ∀ n, Continuous (φ n)
  limit : Continuous ψ
  support : ∃ K : Set (Space d), IsCompact K ∧ tsupport ψ ⊆ K ∧ ∀ n, tsupport (φ n) ⊆ K
  bound : ∃ M : ℝ, ∀ n x, ‖φ n x‖ ≤ M
  pt : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))

lemma Tests.compact (h : Tests φ ψ) (n : ℕ) : HasCompactSupport (φ n) := by
  obtain ⟨_,hk,_,hs⟩ := h.support
  exact hk.of_isClosed_subset (isClosed_tsupport _) (hs n)

lemma Tests.compact_limit (h : Tests φ ψ) : HasCompactSupport ψ := by
  obtain ⟨_,hk,hs,_⟩ := h.support
  exact hk.of_isClosed_subset (isClosed_tsupport _) hs

def TestPass (D : Geometry d X) : Prop :=
  (∀ u : X → Spinor, MemLp u 2 D.vol → LocallyIntegrable (u ∘ D.cover) volume) ∧
  ∀ {φ : ℕ → Space d → ℝ} {ψ : Space d → ℝ}, Tests φ ψ →
    ∀ {f : ℕ → X → Spinor} {u : X → Spinor} {C : ℝ},
    (∀ n, MemLp (f n) 2 D.vol) → MemLp u 2 D.vol → WeakL2 D.vol f u →
    (∀ n, lpNorm (f n) 2 D.vol ≤ C) → ∀ i : Fin 2,
    Tendsto (fun n => ∫ x, (φ n x : ℂ) * f n (D.cover x) i)
      atTop (𝓝 (∫ x, (ψ x : ℂ) * u (D.cover x) i))

theorem test_whole (d : Dim) : TestPass (whole d) := by
  refine ⟨fun u h => (show MemLp u 2 volume from h).locallyIntegrable (by norm_num),?_⟩
  intro φ ψ h f u C hf _ hw hb i
  obtain ⟨K,hk,_,hs⟩ := h.support
  obtain ⟨M,hm⟩ := h.bound
  refine moving_test (μ := volume) (φ := fun n x => (φ n x : ℂ)) (ψ := fun x => (ψ x : ℂ))
    (M := M) hf hw hb (fun n => ?_) ?_ hk.measurableSet hk.measure_lt_top.ne ?_ ?_ i
  · exact (Complex.continuous_ofReal.comp (h.cont n)).memLp_of_hasCompactSupport
      ((h.compact n).comp_left Complex.ofReal_zero)
  · exact (Complex.continuous_ofReal.comp h.limit).memLp_of_hasCompactSupport
      (h.compact_limit.comp_left Complex.ofReal_zero)
  · intro n x
    by_cases hx : x ∈ K
    · simpa [hx] using hm n x
    have hz := image_eq_zero_of_notMem_tsupport (f := φ n) (x := x) (fun h' => hx (hs n h'))
    simp [hz,hx]
  · intro x
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (h.pt x)

theorem test_periodic (d : Dim) (l : Period) : TestPass (periodic d l) := by
  refine ⟨fun _ h => locallyIntegrable_comp_cover d l h,?_⟩
  intro φ ψ h f u C hf hu hw hb i
  obtain ⟨K,hk,hlim,hs⟩ := h.support
  obtain ⟨M,hm⟩ := h.bound
  obtain ⟨N,hN⟩ := exists_boxIdx_of_isCompact d l hk
  let A := fun n => foldTest d l N (fun x => (φ n x : ℂ))
  let G := foldTest d l N (fun x => (ψ x : ℂ))
  have he (n) := (integral_mul_comp_cover_eq_fold d l
    (Complex.continuous_ofReal.comp (h.cont n)) ((h.compact n).comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero (φ n)).trans ((hs n).trans hN))
    (show MemLp (fun x => f n x i) 2 (periodic d l).vol from (memLp_piLp_iff.mp (hf n)) i)).2
  have ht := (integral_mul_comp_cover_eq_fold d l
    (Complex.continuous_ofReal.comp h.limit) (h.compact_limit.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero ψ).trans (hlim.trans hN))
    (show MemLp (fun x => u x i) 2 (periodic d l).vol from (memLp_piLp_iff.mp hu) i)).2
  simp only [Function.comp_def] at he ht
  simp_rw [he, ht]
  refine moving_test (φ := A) (ψ := G) (M := (boxIdx d N).card * M) hf hw hb
    (fun n => memLp_foldTest d l N (Complex.continuous_ofReal.comp (h.cont n))
      ((h.compact n).comp_left Complex.ofReal_zero))
    (memLp_foldTest d l N (Complex.continuous_ofReal.comp h.limit)
      (h.compact_limit.comp_left Complex.ofReal_zero))
    MeasurableSet.univ (by rw [volume_periodic]; finiteness) ?_ ?_ i
  · intro n x
    rw [Set.indicator_of_mem (Set.mem_univ _)]
    unfold A foldTest
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := boxIdx d N) (fun k _ =>
        show ‖(φ n (torusSec d l x + latticeShift d l k) : ℂ)‖ ≤ M by simpa using hm n _)
  intro x
  exact tendsto_finsetSum _ fun k _ =>
    Complex.continuous_ofReal.continuousAt.tendsto.comp (h.pt _)

end Discrete

end HubbardRegion
