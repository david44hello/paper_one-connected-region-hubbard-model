-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Compare

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

variable {b m : ℕ} {w : Fin m → ℝ} {σ : Fin m → Operators d s} {Ω : Fin m → Finset (Sites d s)}
  {δ e : ℝ}

variable {A C U t : ℝ}

def charge (d : Dim) (C U t : ℝ) :=
  2*(t + C*(t^2+t^2)) + (4*d.toNat + U)*t^2

lemma allow_le (hC : 0 < C) (hU : 0 < U)
    (p : Parameters d s.L j (s.R d) C t) (he : e = t + C*(1/p.l + 1/p.q)) :
    allowance d s p.l e + U*(torusSites d s.L:ℝ)/s.L ≤ charge d C U t * torusSites d s.L := by
  have hp : 0 < (p.l:ℝ) := by exact_mod_cast p.positive
  have hl : (p.l:ℝ) ≤ s.L := by exact_mod_cast (show p.l ≤ s.L by have := p.fit; omega)
  have h1 := mul_le_mul_of_nonneg_left (add_le_add p.cell p.precision) hC.le
  have h2 := (one_div_le_one_div_of_le hp hl).trans p.cell
  have h3 := mul_le_mul_of_nonneg_left p.cell (Nat.cast_nonneg d.toNat (α := ℝ))
  have h4 := mul_le_mul_of_nonneg_left h2 hU.le
  rw [allowance,charge,he,← Nat.cast_pow,← torusSites]
  have hn := Nat.cast_nonneg (torusSites d s.L) (α := ℝ)
  simp only [div_eq_mul_inv] at h1 h3 h4 ⊢
  linarith only [mul_le_mul_of_nonneg_right h1 hn,mul_le_mul_of_nonneg_right h3 hn,
    mul_le_mul_of_nonneg_right h4 hn]

lemma charge_cost (h : Reading d j s ρ w σ Ω b e)
    (hA : 0 < A) (ha : (s.L:ℝ) ≤ A*s.R d) (hM : 0 ≤ U)
    (hF : torusF d s.L s.U 0 + exchangeDensity d.toNat *
        ((torusSites d s.L:ℝ)*exchangeJ s.U) ≤
      C*((torusSites d s.L:ℝ)*exchangeJ s.U)/(s.L:ℝ))
    (hB : allowance d s b e + C*(torusSites d s.L:ℝ)/s.L ≤ U*torusSites d s.L) :
    scaledK d j s ρ + mean w (fun i => volumeCharge d s (Ω i)) +
      gap d s ρ w Ω b e / (s.R d)^d.toNat ≤ scaledState d j s ρ + U*A^d.toNat := by
  have hr := s.R_pos d
  have hJ : (s.R d)^2 * exchangeJ s.U = 1 / (s.R d)^d.toNat := by
    rw [exchangeJ,sample_U_eq d s,pow_add]
    field_simp
  have hY : stateDopingY d s.L s.U j ρ =
      stateExpect (torusKOp d s.L j) ρ - exchangeJ s.U *
        stateExpect (exchangeOp (torusGraph d.toNat s.L)) ρ - torusF d s.L s.U 0 := by
    unfold stateDopingY
    rw [stateExpect_tJOp_eq d s.L (exchangeJ s.U) j h.state.2.2.1]
    ring
  have h1 := mul_le_mul_of_nonneg_left hF (sq_nonneg (s.R d))
  have h2 := div_le_div_of_nonneg_right hB (pow_nonneg hr.le d.toNat)
  have h3 := mul_le_mul_of_nonneg_left (ratio_volume ha) hM
  rw [scaledK,mean_charge,gap,scaledState,hY]
  unfold mean
  have h4 := hJ
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linear_combination h1 + h2 + h3 +
    (stateExpect (exchangeOp (torusGraph d.toNat s.L)) ρ -
     exchangeDensity d.toNat * torusSites d s.L + C * torusSites d s.L * (s.L:ℝ)⁻¹) * h4

end Joint

end HubbardRegion
