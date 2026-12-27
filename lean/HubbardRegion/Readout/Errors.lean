-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Vacancy
public import HubbardRegion.Readout.Parameters
public import HubbardRegion.TransferSize

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Readout
open HubbardSurface HubbardSurface.CellMeas Mixture
variable {d : Dim} {j : ℕ} {s : Sample} {ρ : Operators d s}

variable {C t E A : ℝ} {L l q : ℕ}

def scaledK (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) :=
  s.R d ^ 2 * stateExpect (torusKOp d s.L j) ρ

def spill (Ω : Finset (Sites d s)) (ρ : Operators d s) :=
  ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ

def volumeCharge (d : Dim) (s : Sample) (Ω : Finset (Sites d s)) :=
  exchangeDensity d.toNat * (Ω.card:ℝ) / s.R d ^ d.toNat

structure Result (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) (ε : ℝ) where
  n : ℕ
  p : Fin n → ℝ
  hp : Weights p
  state : Fin n → Operators d s
  proj : ∀ i, Projected d j s (state i)
  cells : Fin n → Finset (Sites d s)
  law : ∀ X, holeSetProb ρ X = mean p (fun i => holeSetProb (state i) X)
  omitted : mean p (fun i => spill (d := d) (s := s) (cells i) (state i)) ≤ ε
  expense : mean p (fun i => scaledK d j s (state i)) +
    mean p (fun i => volumeCharge d s (cells i)) ≤ scaledState d j s ρ + ε

lemma scaledK_le (h : Projected d j s ρ) : scaledK d j s ρ ≤ scaledState d j s ρ :=
  mul_le_mul_of_nonneg_left
    (stateExpect_torusKOp_le_stateDopingY d _ _ _ s.valid s.positive ρ
      h.2.1 h.2.2.1 (h.2.2.2.trans inf_le_left)) (sq_nonneg _)

lemma kin_error {R K H e : ℝ} (hr : 0 < R) (hk : 0 ≤ K)
    (he : 0 ≤ e) (he' : R*e ≤ t) (hb : R^2*K ≤ E) (hh : H ≤ (Real.sqrt K + e)^2) :
    R^2 * H ≤ R^2*K + (2*Real.sqrt E*t + t^2) := by
  have h1 : R * Real.sqrt K ≤ Real.sqrt E := by
    rw [← Real.sqrt_sq hr.le,← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hb
  have he2 := pow_le_pow_left₀ (mul_nonneg hr.le he) he' 2
  have he3 := mul_le_mul h1 he' (mul_nonneg hr.le he) (Real.sqrt_nonneg E)
  have hhh := mul_le_mul_of_nonneg_left hh (sq_nonneg R)
  nlinarith only [hhh,he2,he3,congrArg (fun k => R^2*k) (Real.sq_sqrt hk)]

lemma leakage {K H : ℝ} (hc : 0 < C) (ht : 0 < t)
    (p : Parameters d s.L j (s.R d) C t) (hk : 0 ≤ K) (hb : s.R d ^ 2 * K ≤ E)
    (hh : H ≤ (2/t)*(C*(p.l:ℝ)^2*K+C/(p.q:ℝ)*j)) :
    H ≤ 2*C*t*(E+j) := by
  have he : (p.l:ℝ)^2 * K ≤ t^2*E := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) p.fraction 2) hk).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hq := mul_le_mul_of_nonneg_left p.precision hc.le
  rw [← mul_div_assoc,mul_one] at hq
  apply hh.trans
  rw [div_mul_eq_mul_div, div_le_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg j)]


lemma ratio_volume (hA : (s.L:ℝ) ≤ A * s.R d) :
    (torusSites d s.L:ℝ) / (s.R d)^d.toNat ≤ A^d.toNat := by
  rw [torusSites,Nat.cast_pow,← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (s.R_pos d).le)
    ((div_le_iff₀ (s.R_pos d)).mpr hA) _

lemma charge_error {K H B : ℝ} (hc : 0 < C) (ht : 0 < t)
    (p : Parameters d s.L j (s.R d) C t) (hA : (s.L:ℝ) ≤ A * s.R d)
    (hh : H ≤ torusSites d s.L)
    (hb : K + exchangeJ s.U * ((exchangeDensity d.toNat - t) * H -
      C * (torusSites d s.L : ℝ) * (1 / p.l + 1 / p.q)) ≤ B) :
    s.R d ^ 2 * K + exchangeDensity d.toNat * H / s.R d ^ d.toNat ≤
      s.R d ^ 2 * B + (t + C*(t^2+t^2))*A^d.toNat := by
  have hr := s.R_pos d
  have hJ : (s.R d)^2 * exchangeJ s.U = 1 / (s.R d)^d.toNat := by
    rw [exchangeJ,sample_U_eq d s,pow_add]
    field_simp
  have hu := mul_le_mul_of_nonneg_left hb (sq_nonneg (s.R d))
  rw [mul_add,← mul_assoc _ (exchangeJ s.U),hJ,one_div,inv_mul_eq_div] at hu
  have hv := mul_le_mul_of_nonneg_left (ratio_volume hA)
    (by positivity : 0 ≤ t + C*(t^2+t^2))
  have hz := mul_le_mul_of_nonneg_left (add_le_add p.cell p.precision)
    (by positivity : 0 ≤ C * (torusSites d s.L : ℝ))
  apply le_trans _ (add_le_add hu hv)
  rw [← mul_div_assoc,add_assoc,← add_div]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  linarith only [hz,mul_le_mul_of_nonneg_left hh ht.le]

end Readout

end HubbardRegion
