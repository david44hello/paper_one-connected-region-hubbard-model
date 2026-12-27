-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Measurement
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Window
import all HubbardSurface.CellMeas
public import HubbardRegion.Joint.Block

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys

open Measurement PhaseMeasure
variable {D L u q : ℕ} [NeZero L]

abbrev Reads (D L q : ℕ) := Cell D L → ZMod (q+1)
def pick (u : ℕ) (ω : Reads D L q) (φ : Amp (Site D L)) := meas (torOp D L u) ω φ

def number (u : ℕ) (i : Cell D L) (φ : Amp (Site D L)) :=
  cellSinglets u i (fun η => φ η)

lemma preserve (hq : 1 ≤ q) (i : Cell D L) (hd : 1 ≤ D) (φ : Amp (Site D L)) :
    number u i φ = ∑ ω : Reads D L q, number u i (pick u ω φ) := by
  let A := torOp D L u
  have hsa : ∀ i, IsSelfAdjoint (A i) := torOp_selfAdjoint
  have hcm : ∀ i j, Commute (A i) (A j) := torOp_comm
  have h1 := congrArg Complex.re (sum_inner_meas_comm (N := q+1) (by omega)
    hsa (hcm i) φ)
  rw [Complex.re_sum] at h1
  have h2 (χ : Amp (Site D L)) : (⟪A i χ,χ⟫_ℂ).re = (⟪χ,A i χ⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  simp_rw [h2] at h1
  unfold number pick
  simp_rw [cellSinglets_eq hd]
  rw [← Finset.mul_sum]
  exact congrArg (_ * ·) h1.symm

lemma outcome {E τ z b m r c a : ℝ} (he : 0 ≤ E) (hb : 0 ≤ b) (ht : 0 ≤ τ) (hm : 0 ≤ m)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hz : z ≤ (E+c)*b*m)
    (heq : |z-r*b*m| ≤ a) :
    z ≤ (E * (if r < τ / 2 then 0 else m) + (τ+c)*m)*b + a := by
  split
  · rename_i hr
    have h := le_of_abs_le heq
    linarith only [h,mul_le_mul_of_nonneg_right (show r ≤ τ+c by linarith)
      (mul_nonneg hb hm)]
  linarith only [hz,ha,mul_nonneg ht (mul_nonneg hm hb)]

lemma cell_cap (hd : 1 ≤ D) (hq : 1 ≤ q) (i : Cell D L) (φ : Amp (Site D L))
    {c C τ : ℝ} (hc : 0 < c) (hc' : c ≤ C) (hτ : 0 < τ)
    (h13 : (D:ℝ)*(13 / ((q+1:ℕ):ℝ)) ≤ C / q)
    (hu : 0 < (u:ℝ))
    (hcell : ∀ χ : Amp (Site D L), number u i χ ≤
        (exchangeDensity D + c/u) * cellCard D L u i * nsq (fun η => χ η)) :
    number u i φ ≤ (exchangeDensity D * (∑ ω : Reads D L q,
      if (D:ℝ) * readAngle (ω i) < τ/2 then 0 else ‖pick u ω φ‖^2) +
      (τ + C * (1/(u:ℝ) + 1/(q:ℝ))) * ‖φ‖^2) * cellCard D L u i := by
  let A := torOp D L u
  have hsa : ∀ i, IsSelfAdjoint (A i) := torOp_selfAdjoint
  have hcm : ∀ i j, Commute (A i) (A j) := torOp_comm
  let B : ℝ := cellCard D L u i
  let r (ω : Reads D L q) := (D:ℝ) * readAngle (ω i)
  let w (ω : Reads D L q) := ‖pick u ω φ‖^2
  let err (ω : Reads D L q) :=
    |(⟪pick u ω φ,A i (pick u ω φ)⟫_ℂ).re - readAngle (ω i) * w ω|
  have hb : 0 ≤ B := Nat.cast_nonneg _
  have hh : (∑ ω, err ω) ≤ 13 / ((q+1:ℕ):ℝ) * ‖φ‖^2 :=
    sum_expect_err (N := q+1) (by omega) hsa hcm i (torOp_nonneg i) (torOp_le_one i) φ
  have hw : ∑ ω, w ω = ‖φ‖^2 := sum_norm_meas (N := q+1) (by omega) hsa φ
  have hd' := (exchange_density_tendsto D hd).2.le
  have he (ω : Reads D L q) :
      number u i (pick u ω φ) ≤
        (exchangeDensity D * (if r ω < τ/2 then 0 else w ω) + (τ+c/u)*w ω)*B +
          ((D:ℝ)*B) * err ω := by
    have ha : 0 ≤ err ω := abs_nonneg _
    refine outcome hd' hb hτ.le (sq_nonneg _) (by positivity) (by positivity) ?_ ?_
    · simpa only [B,nsq,Measurement.norm_sq_eq,w] using hcell (pick u ω φ)
    unfold number
    rw [cellSinglets_eq hd]
    have h : 0 ≤ (D:ℝ) * B := by positivity
    unfold err r
    conv_rhs => rw [← abs_of_nonneg h,← abs_mul]
    exact le_of_eq (congrArg abs (by dsimp only [B,A]; ring))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun ω _ => he ω
  rw [← preserve hq i hd,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,hw,← Finset.mul_sum] at hs
  refine hs.trans ?_
  have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (D:ℝ)*B)
  have hq' := mul_le_mul_of_nonneg_right h13 (by positivity : 0 ≤ B*‖φ‖^2)
  have hl := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc' hu.le)
    (by positivity : 0 ≤ B*‖φ‖^2)
  change _ ≤ (exchangeDensity D * (∑ ω, if r ω < τ/2 then 0 else w ω) +
    (τ + C * (1/(u:ℝ)+1/(q:ℝ)))*‖φ‖^2)*B
  simp only [div_eq_mul_inv] at ht hq' hl ⊢
  linarith only [ht,hq',hl]

end Joint
end HubbardRegion
