-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Stats
public import HubbardRegion.Joint.CellSum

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

def target (d : Dim) (s : Sample) (w : Fin m → ℝ) (σ : Fin m → Operators d s)
    (Ω : Fin m → Finset (Sites d s)) (X : Finset (Sites d s)) (z : Sites d s) :=
  exchangeDensity d.toNat * mean w (fun i => outside z (Ω i) (holeSetProb (σ i) X))

def allowance (d : Dim) (s : Sample) (b : ℕ) (e : ℝ) :=
  2 * (torusSites d s.L:ℝ) * e + 2 * (2 * d.toNat * (s.L:ℝ)^d.toNat / b)

def envelope (d : Dim) (s : Sample) := (torusSites d s.L:ℝ) * (exchangeDensity d.toNat + 1)

lemma site_count (d : Dim) (s : Sample) : (Fintype.card (Sites d s):ℝ) = torusSites d s.L := by
  simp [Sites,Site,torusSites]

lemma count_out (hσ : ∀ i, Projected d j s (σ i)) (hw : Weights w)
    (Ω : Fin m → Finset (Sites d s)) :
    (∑ X, ∑ z, target d s w σ Ω X z) =
      exchangeDensity d.toNat * ((torusSites d s.L:ℝ) - mean w (fun i => ((Ω i).card:ℝ))) := by
  have hx (i : Fin m) (z : Sites d s) :
      (∑ X, outside z (Ω i) (holeSetProb (σ i) X)) = if z ∈ Ω i then (0:ℝ) else 1 := by
    unfold outside
    split_ifs <;> simp [prob_total (hσ i)]
  have hm (i : Fin m) : (∑ z, if z ∈ Ω i then (0:ℝ) else 1) =
      (torusSites d s.L:ℝ) - (Ω i).card := by
    have ha := (Ω i).card_le_univ
    have he (z : Sites d s) : (if z ∈ Ω i then (0:ℝ) else 1) =
        (if z ∉ Ω i then (1:ℝ) else 0) := by by_cases hz : z ∈ Ω i <;> simp [hz]
    simp only [he,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun z => z ∉ Ω i) = (Ω i)ᶜ by ext; simp,
      Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_compl,Nat.cast_sub ha,site_count]
  unfold target mean
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext z
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hx,hm,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.sum,one_mul]

lemma target_upper (hρ : Projected d j s ρ) (hσ : ∀ i, Projected d j s (σ i)) (hw : Weights w)
    (hlaw : ∀ X, holeSetProb ρ X = mean w (fun i => holeSetProb (σ i) X))
    (he : e ≤ 1) (Ω : Fin m → Finset (Sites d s)) (X : Finset (Sites d s)) :
    (∑ z, (target d s w σ Ω X z + e * holeSetProb ρ X)) ≤ envelope d s * holeSetProb ρ X := by
  have hp (z : Sites d s) : target d s w σ Ω X z ≤ exchangeDensity d.toNat * holeSetProb ρ X := by
    rw [target,hlaw]
    refine mul_le_mul_of_nonneg_left (hw.mono fun i => ?_) (Discrete.exchange_pos d).le
    unfold outside
    split
    · exact prob_pos (hσ i) _
    exact le_rfl
  have hh := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    add_le_add (hp z) (mul_le_mul_of_nonneg_right he (prob_pos hρ X))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,site_count] at hh
  exact hh.trans_eq (by unfold envelope; ring)

end Joint

end HubbardRegion
