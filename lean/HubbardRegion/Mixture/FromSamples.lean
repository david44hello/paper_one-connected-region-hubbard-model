-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Slice

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Mixture
open Discrete HubbardSurface
attribute [local instance] points_borel law_borel
variable {d : Dim} {j : ℕ} {l : Period} {t : ℕ → Sample} {ρ : ∀ n, Operators d (t n)}
  {b M C : ℝ}

lemma brackets {V : ℕ → Type} [∀ n, AddCommGroup (V n)]
    {e : ∀ n, Fin d.toNat → V n} {R y : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hy : Tendsto y atTop (𝓝 b))
    (A : ∀ n, Slice d j (V n) (e n) (R n) (y n) n) :
    Brackets (ι := fun n => Fin (A n).count) (fun n => (A n).mass)
      (fun n i => scaledFunctional d ((A n).kernel i) (A n).cut.coeff (R n)
        (A n).cut.blocks (A n).cut.step (e n))
      (fun n i => j - particleCount ((A n).kernel i)) (fun n => (A n).loss) b := by
  have ht := hy.add tol_zero
  rw [add_zero] at ht
  refine ⟨fun n => (A n).weights,?_,fun n i => sub_nonneg.mpr ((A n).trace i),
    fun n => (A n).nonneg,⟨_,ht,fun n => (A n).expense⟩,?_⟩
  · intro n i
    obtain ⟨_,_,_,h⟩ := resolve ((A n).admissible i)
    have hc := (A n).cut.valid.1
    refine add_nonneg (mul_nonneg (sq_nonneg _)
      (h.lower ((A n).admissible i) ⟨hc.1.le,hc.2.le.trans (alpha_le_one d)⟩ _ _ _)) ?_
    have hp := hR n
    have he := exchange_pos d
    positivity
  exact squeeze_zero (fun n => (A n).weights.le_mean fun i => sub_nonneg.mpr ((A n).trace i))
    (fun n => (A n).short) tol_zero

lemma sampled_box (hM : 1 ≤ M) (hr : Tendsto (fun i => (t i).R d) atTop atTop)
    (hb : Tendsto (fun n => scaledState d j (t n) (ρ n)) atTop (𝓝 b))
    (A : ∀ n, BoxSlice d j M (t n) (ρ n) n) :
    cost (whole d) j ≤ b := by
  have hp (n) := (t n).R_pos d
  have h := brackets hp hb (fun n => (A n).data)
  have hs := cut_scales hp (fun n => (A n).data.cut)
  exact h.lower (lattice_floor hs hp hr (K := fun n => (A n).data.kernel)
    (fun n => (A n).data.admissible) (M := 4*M) (by linarith) (fun n => (A n).confine))

lemma test_oscillation {X : Type} [PseudoMetricSpace X] [CompactSpace X]
    (g : C(X,ℝ)) {u : ℕ → ℝ} (hc : 0 ≤ C)
    (hu : ∀ n, ∀ δ, 0 ≤ δ → Oscillation g (tol n) δ →
      |u n| ≤ C * (tol n * ‖g‖ + δ)) :
    Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2*(C+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hlim := ((tol_zero.mul_const ‖g‖).add_const δ).const_mul C
  have he : C * (0 * ‖g‖ + δ) < ε := by
    rw [zero_mul,zero_add]
    have h := div_mul_cancel₀ ε (by positivity : 2*(C+1) ≠ 0)
    change δ * (2*(C+1)) = ε at h
    linarith [mul_nonneg hc hδ.le]
  obtain ⟨r,hr,hh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) δ hδ
  filter_upwards [tol_zero.eventually_lt_const hr,hlim.eventually_lt_const he] with n hn h'
  rw [Real.dist_eq,sub_zero]
  exact (hu n δ hδ.le fun x y h => (by simpa [Real.dist_eq] using (hh (h.trans_lt hn)).le)).trans_lt h'

theorem sampled_torus (hj : 1 ≤ j) (ht : Scaling d t (𝓝 l.val))
    (hρ : ∀ n, Projected d j (t n) (ρ n))
    (hb : Tendsto (fun n => scaledState d j (t n) (ρ n)) atTop (𝓝 b))
    (hC : 0 ≤ C) (A : ∀ n, PeriodicSlice d j l (t n) (ρ n) C n) :
    cost (periodic d l) j ≤ b ∧ (b = cost (periodic d l) j → RegionLimit d j l t ρ) := by
  have hp (n) : 0 < ((t n).L : ℝ)/l.val :=
    div_pos (Nat.cast_pos.mpr (NeZero.pos _)) l.property
  have h := brackets hp hb (fun n => (A n).data)
  have hs := cut_scales hp (fun n => (A n).data.cut)
  refine bounds_and_law (ι := fun n => Fin (A n).data.count) (K := fun n => (A n).data.kernel)
    (z := fun n => (A n).law) (S := fun n => (A n).spin) (L := fun n => (A n).data.loss)
    (p := fun n => (A n).data.mass)
    hj ht hρ hs (fun n => (A n).data.admissible) (fun n => (A n).marginal) ?_ ?_ h
  · intro g
    have hh := tol_zero.const_mul (C * ‖g‖)
    rw [mul_zero] at hh
    refine ⟨C*‖g‖,_,hh,fun n i => ?_⟩
    simpa only [mul_add] using (A n).compare i g
  refine ⟨fun g => ⟨_,fun n i => (A n).bounded i g⟩,fun G hG => ?_,fun G hG g => ?_⟩
  · have hh := tol_zero.mul_const ‖G‖
    rw [zero_mul] at hh
    exact tendsto_difference hh (Eventually.of_forall fun n => (A n).holes G hG)
  · exact test_oscillation g (mul_nonneg hC (norm_nonneg G)) fun n => (A n).joint G hG g

end Mixture

end HubbardRegion
