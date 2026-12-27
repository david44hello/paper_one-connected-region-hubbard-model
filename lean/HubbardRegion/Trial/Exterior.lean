-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Grid
public import HubbardRegion.Pieces.ExchangeAverage
public import HubbardCoexistence.Phys.OneHoleBox.State
public import HubbardCoexistence.Phys.ExchangeDensity
public import HubbardRegion.TransferSize

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {X : Type} [MeasurableSpace X] {D : Geometry d X} {O K : Set X}

open HubbardCoexistence.Phys ExDensity

def densityFinite (d : Dim) (s : Sample) := exMax (torusGraph d.toNat s.L) / (s.L:ℝ)^d.toNat

lemma density_limit (d : Dim) (ht : Tendsto (fun n => (t n).L) atTop atTop) :
    Tendsto (fun n => densityFinite d (t n)) atTop (𝓝 (exchangeDensity d.toNat)) := by
  rw [exchangeDensity_eq,tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => 4 * (d.toNat:ℝ) / (t n).L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  exact torus_density_bound _ _

lemma torus_shift (a x y : Sites d s) :
    (torusGraph d.toNat s.L).Adj (x+a) (y+a) ↔ (torusGraph d.toNat s.L).Adj x y := by
  simp only [torusGraph,ne_eq,add_right_inj,add_left_inj,add_right_comm x a,add_right_comm y a]

lemma exterior_le (Ω B : Finset (Sites d s)) (ho : Ω ⊆ B)
    (hb : ∀ x y, (torusGraph d.toNat s.L).Adj x y → y ∈ Ω → x ∈ B) :
    exterior d s Ω ≤ densityFinite d s * (B.card / s.R d ^ d.toNat) := by
  let G := torusGraph d.toNat s.L
  let H := subGraph G fun x => x ∉ Ω
  have hJ : 0 ≤ exchangeJ s.U := (div_pos (by norm_num) s.positive).le
  have hd := Pieces.exchange_average G torus_shift Ω B ho hb
  have hl : 0 < (s.L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (Fintype.card (Sites d s):ℝ) = (s.L:ℝ)^d.toNat := by
    simp only [Sites,Site,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
  rw [he] at hd
  have hr := s.R_pos d
  have hv : s.R d ^ 2 * exchangeJ s.U = (s.R d ^ d.toNat)⁻¹ := by
    change s.R d ^ 2 * (4 / s.U) = _
    rw [exchangeJ_eq_inv_pow d s.positive,← show s.R d = polaronR d s.U from rfl,pow_add]
    field_simp
  change s.R d ^ 2 * (eTJ H _ 0 - eTJ G _ 0) ≤ _
  refine (mul_le_mul_of_nonneg_left (sub_le_sub (OneHole.eTJ_zero_le H _) (BallTrial.neg_exMax_le G hJ))
    (sq_nonneg _)).trans ?_
  rw [neg_sub_neg,← mul_sub,← mul_assoc,hv,densityFinite]
  change (s.R d ^ d.toNat)⁻¹ * (exMax G - exMax H) ≤
    exMax G / (s.L:ℝ)^d.toNat * (B.card / s.R d ^ d.toNat)
  field_simp
  linarith only [hd]

end Trial

end HubbardRegion
