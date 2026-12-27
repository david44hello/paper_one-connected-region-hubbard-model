-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardSurface.CellMeas
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardRegion.Readout.Measurement
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Window
import all HubbardSurface.CellMeas
public import HubbardRegion.Joint.Pure
public import HubbardRegion.Joint.Conditional

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys
variable {D L : ℕ} [NeZero L]

lemma block_sum {m : ℕ} (p : Fin m → ℝ) (σ : Fin m → Module.End ℂ (Fock (Site D L × Fin 2)))
    (u : ℕ) (X : Finset (Site D L)) (i : Cell D L) :
    block u (∑ a, (p a:ℂ) • σ a) X i = ∑ a, p a * block u (σ a) X i := by
  unfold block
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hm : torCell u x = i ∧ torCell u y = i
  · by_cases he : (torusGraph D L).Adj x y
    · simp only [ite_eq_left hm,bond,ite_eq_left he,stateExpect_sum_real_smul,Finset.sum_div,mul_div_assoc]
    simp [hm,bond,he]
  simp [hm]

/- The same conditional bound for mixed states. Spectral decomposition
and kinetic estimates adapted from HubbardSurface.CellMeas. -/
set_option maxHeartbeats 1800000 in
theorem mixed_caps (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l q h : ℕ) [NeZero L] (η₁ : ℝ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < η₁ → η₁ < exchangeDensity d.toNat →
        ρ.IsPositive → LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 →
        LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) ρ ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L), holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) ρ) +
              C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / η₁) * (C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C / (q : ℝ) * (h : ℝ))) ∧
          Caps l (η₁+C*(1/(l:ℝ)+1/(q:ℝ))) ρ w ρs Ωs := by
  obtain ⟨C, hCpos, hpure⟩ := pure_caps d
  refine ⟨C, hCpos, fun L l q h _ η₁ ρ hL hl h100l hq hh1 hhN hη₁ hη₁a hpos htr hrange => ?_⟩
  obtain ⟨k, p, ψ, hp0, hp1, hψ, hρeq⟩ := density_spectral_decomp hpos htr hrange
  have hstep : ∀ a : Fin k,
      0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) ∧
      ∃ (M : ℕ) (w : Fin M → ℝ)
        (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
        (Ωs : Fin M → Finset (Site d.toNat L)),
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
        (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
          LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
            electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
        (∀ X : Finset (Site d.toNat L),
          holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X = ∑ s, w s * holeSetProb (ρs s) X) ∧
        (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
            C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
        (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
        (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
          (2 / η₁) * (C * (l : ℝ) ^ 2 *
            stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
            C / (q : ℝ) * (h : ℝ))) ∧
        Caps l (η₁+C*(1/(l:ℝ)+1/(q:ℝ))) (pureOp (ψ a)) w ρs Ωs :=
    fun a => hpure L l q h η₁ (ψ a) hL hl h100l hq hh1 hhN hη₁ hη₁a (hψ a).1 (hψ a).2
  let M_a : Fin k → ℕ := fun a => (hstep a).2.choose
  let w_a : ∀ a : Fin k, Fin (M_a a) → ℝ := fun a => (hstep a).2.choose_spec.choose
  let ρs_a : ∀ a : Fin k, Fin (M_a a) → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose
  let Ωs_a : ∀ a : Fin k, Fin (M_a a) → Finset (Site d.toNat L) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ a : Fin k,
      (∀ s, 0 ≤ w_a a s) ∧ (∑ s, w_a a s = 1) ∧
      (∀ s, (ρs_a a s).IsPositive ∧ LinearMap.trace ℂ _ (ρs_a a s) = 1 ∧
        LinearMap.range (ρs_a a s) ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
      (∀ X : Finset (Site d.toNat L),
        holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X = ∑ s, w_a a s * holeSetProb (ρs_a a s) X) ∧
      (∑ s, w_a a s * stateExpect (torusKOp d L h) (ρs_a a s) ≤
        (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
          C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
      (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs_a a s)) ∧
      (∑ s, w_a a s * ∑ x ∈ (Ωs_a a s)ᶜ, stateExpect (emptyOp x) (ρs_a a s) ≤
        (2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
          C / (q : ℝ) * (h : ℝ))) ∧
      Caps l (η₁+C*(1/(l:ℝ)+1/(q:ℝ))) (pureOp (ψ a)) (w_a a) (ρs_a a) (Ωs_a a) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose_spec.choose_spec
  have hKρ_eq : stateExpect (torusKOp d L h) ρ =
      ∑ a : Fin k, p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) := by
    rw [hρeq, stateExpect_sum_real_smul]
  have hKρ0 : 0 ≤ stateExpect (torusKOp d L h) ρ := by
    rw [hKρ_eq]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp0 a) (hstep a).1
  refine ⟨hKρ0, ?_⟩
  let ι := Σ a : Fin k, Fin (M_a a)
  let M_tot := Fintype.card ι
  let e : Fin M_tot ≃ ι := (Fintype.equivFin ι).symm
  let W : Fin M_tot → ℝ := fun s => p (e s).1 * w_a (e s).1 (e s).2
  let R : Fin M_tot → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun s => ρs_a (e s).1 (e s).2
  let O : Fin M_tot → Finset (Site d.toNat L) := fun s => Ωs_a (e s).1 (e s).2
  have hsum_e : ∀ g : (a : Fin k) → Fin (M_a a) → ℝ,
      ∑ s : Fin M_tot, g (e s).1 (e s).2 = ∑ a : Fin k, ∑ t : Fin (M_a a), g a t := by
    intro g
    rw [Equiv.sum_comp e (fun z : ι => g z.1 z.2), Fintype.sum_sigma]
  refine ⟨M_tot, W, R, O, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact mul_nonneg (hp0 (e s).1) ((hspec (e s).1).1 (e s).2)
  · rw [hsum_e (fun a t => p a * w_a a t)]
    have h1 : ∀ a : Fin k, ∑ t : Fin (M_a a), p a * w_a a t = p a := fun a => by
      rw [← Finset.mul_sum, (hspec a).2.1, mul_one]
    simp_rw [h1]
    exact hp1
  · intro s
    exact (hspec (e s).1).2.2.1 (e s).2
  · intro X
    rw [hρeq, holeSetProb_sum_real_smul,
        hsum_e (fun a t => (p a * w_a a t) * holeSetProb (ρs_a a t) X)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hspec a).2.2.2.1 X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  · let B : ℝ := C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)
    have hB0 : 0 ≤ B := by positivity
    rw [hsum_e (fun a t => (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t))]
    have h1 :
        ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t) ≤
        ∑ a : Fin k, p a *
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      have heq : ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t) =
          p a * ∑ t : Fin (M_a a), w_a a t * stateExpect (torusKOp d L h) (ρs_a a t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.1 (hp0 a)
    have h2 :
        ∑ a : Fin k, p a *
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 =
        stateExpect (torusKOp d L h) ρ +
          2 * B * (∑ a : Fin k, p a *
            Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
          B ^ 2 := by
      have hterm : ∀ a : Fin k,
          p a * (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 =
            p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
              2 * B * (p a *
                Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
              p a * B ^ 2 := by
        intro a
        have hsq := Real.sq_sqrt (hstep a).1
        calc p a * (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2
            = p a * Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) ^ 2 +
                2 * B * (p a *
                  Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
                p a * B ^ 2 := by ring
          _ = p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
                2 * B * (p a *
                  Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
                p a * B ^ 2 := by rw [hsq]
      simp only [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul, hKρ_eq]
    have hjensen :
        ∑ a : Fin k, p a *
          Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) ≤
        Real.sqrt (stateExpect (torusKOp d L h) ρ) := by
      rw [hKρ_eq]
      exact sum_mul_sqrt_le Finset.univ p
        (fun a => stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))
        (fun a _ => hp0 a) hp1 (fun a _ => (hstep a).1)
    have h3 : (Real.sqrt (stateExpect (torusKOp d L h) ρ) + B) ^ 2 =
        stateExpect (torusKOp d L h) ρ + 2 * B * Real.sqrt (stateExpect (torusKOp d L h) ρ) + B ^ 2 := by
      have hsq := Real.sq_sqrt hKρ0
      nlinarith
    have h4 :
        2 * B * (∑ a : Fin k, p a *
          Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) ≤
        2 * B * Real.sqrt (stateExpect (torusKOp d L h) ρ) :=
      mul_le_mul_of_nonneg_left hjensen (by positivity)
    linarith only [h1, h2, h3, h4]
  · intro s x
    exact (hspec (e s).1).2.2.2.2.2.1 (e s).2 x
  · rw [hsum_e (fun a t => (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t))]
    have h1 :
        ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) ≤
        ∑ a : Fin k, p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have heq : ∑ t : Fin (M_a a), (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) =
          p a * ∑ t : Fin (M_a a), w_a a t * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.2.1 (hp0 a)
    have h2 :
        ∑ a : Fin k, p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) =
        (2 / η₁) * (C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C / (q : ℝ) * (h : ℝ)) := by
      have hterm : ∀ a : Fin k,
          p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
            stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) =
          (2 / η₁) * (C * (l : ℝ) ^ 2) *
            (p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
          p a * ((2 / η₁) * (C / (q : ℝ) * (h : ℝ))) := fun a => by ring
      simp only [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul, ← hKρ_eq]
      ring
    linarith only [h1, h2]
  · intro X z
    rw [hρeq,block_sum,holeSetProb_sum_real_smul,
      hsum_e (fun a t => (p a * w_a a t) * outside z (Ωs_a a t) (holeSetProb (ρs_a a t) X))]
    refine (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      mul_le_mul_of_nonneg_left ((hspec a).2.2.2.2.2.2.2 X z) (hp0 a)).trans_eq ?_
    simp only [mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => by ring
    simp only [mul_assoc,mul_comm,mul_left_comm]

end Joint
end HubbardRegion
