-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Slater

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

open Pieces.Occupation

lemma confined {sg : V → V → ℝ} {F : Finset V → ℂ} {φ : Fin j → V → ℂ}
    (h : Slater sg F φ) (hsg : ∀ x z, sg x z * sg x z = 1)
    {Ω : Finset V} (hφ : ∀ x ∉ Ω, ∀ i, φ i x = 0) (X : Finset V) (hF : F X ≠ 0) : X ⊆ Ω := by
  intro x hx
  by_contra hn
  have hz := slater_diag h x
  simp only [hφ x hn,norm_zero,zero_pow two_ne_zero,Finset.sum_const_zero] at hz
  have he := (Finset.single_le_sum (f := fun Y => ‖amp sg F Y x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (X.erase x))).trans_eq hz
  have hs : ∀ z, sg z x ≠ 0 := by
    intro z hh
    simpa [hh] using hsg z x
  have hne : amp sg F (X.erase x) x ≠ 0 := by
    rw [amp,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase hx,smul_eq_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun z _ => hs z)) hF
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)).not_ge he

variable {d : Dim} {s : Sample} {m : ℕ} {δ r : ℝ}

def estimate (d : Dim) (s : Sample) (U : Rotation (Sites d s)) (j m : ℕ) (δ r : ℝ)
    (φ : Sites d s → ℂ) :=
  (s.R d)^2 * ∑ a : Fin d.toNat, ∑ x, U.singleCost j m δ r φ x (x + Pi.single a 1)

theorem upper_slater {Ω : Finset (Sites d s)}
    (U : Rotation (Sites d s)) (hsmall : U.small j m r) (hd : 0 < δ)
    (φ : Fin j → Sites d s → ℂ) (hoff : ∀ x ∉ Ω, ∀ i, φ i x = 0)
    (hortho : ∀ i k, (∑ x, conj (φ i x) * φ k x) = if i = k then 1 else 0) :
    s.scaledY d j ≤ (∑ i, estimate d s U j m δ r (φ i)) + exterior d s Ω := by
  let σ := stdSign (Sites d s)
  obtain ⟨F,hf,hn,hl⟩ := exists_slater σ.sgn σ.sq_one σ.anti j φ hortho
  have hs : Slater σ.sgn F φ := hl
  have hΩ : ∀ X, trialSpin F U.spin X ≠ 0 → X ⊆ Ω := fun X hx =>
    confined hs σ.sq_one hoff X (fun hz => hx (by funext i; simp [trialSpin,hz]))
  refine (upper (dressed_normal U.spin_unit hf hn) hΩ).trans (add_le_add ?_ le_rfl)
  unfold estimate
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold kinSum
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hxy : x ≠ x + Pi.single a 1 := by
    intro he
    have hh := congrFun he a
    simp only [Pi.add_apply,Pi.single_eq_same,left_eq_add] at hh
    exact Crossover.one_ne_zero_zmod (by have := s.valid.1; omega) hh
  exact U.slater_sum hs hf hsmall hxy hd

end Trial

end HubbardRegion
