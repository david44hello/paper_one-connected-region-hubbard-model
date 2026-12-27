-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Measurement
public import HubbardRegion.Orbital.Law

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Readout
open HubbardSurface HubbardSurface.CellMeas Mixture Orbital Discrete
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {ε : ℝ}

structure Label (d : Dim) (j : ℕ) (s : Sample) where
  sg : Sites d s → Sites d s → ℝ
  f : Finset (Sites d s) → ℂ
  χ : Sites d s → Spinor
  norm : Normal sg j f
  unit : ∀ x, ‖χ x‖ = 1

def Label.kernel (u : Label d j s) := truncate u.sg u.f u.χ

def Label.cost (u : Label d j s) (c : Cut d (s.R d) k) :=
  s.R d ^ 2 * differenceForm d (u.kernel Finset.univ) c.coeff c.blocks c.step
    (fun i => Pi.single i 1)

def Label.lost (u : Label d j s) (Ω : Finset (Sites d s)) :=
  (j:ℝ) - particleCount (u.kernel Ω)

structure Refine (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s)
    (c : Cut d (s.R d) k) (ε : ℝ) where
  m : ℕ
  w : Fin m → ℝ
  hw : Weights w
  data : Fin m → Label d j s
  law : ∀ X, holeSetProb ρ X = mean w (fun i => ‖(data i).f X‖^2)
  cost : mean w (fun i => (data i).cost c) ≤ (1+ε) * scaledK d j s ρ + ε

/-- The one-body estimate before the cutoff, with the full law of the hole sets. -/
def OneBody (d : Dim) (j : ℕ) : Prop :=
  ∀ k : ℕ, ∀ a ε : ℝ, 0 < a → 0 < ε → ∃ C R₀ : ℝ, 0 < C ∧
    ∀ s : Sample, R₀ ≤ s.R d → a*s.R d ≤ s.L →
      ∃ c : Cut d (s.R d) k, (s.R d)^2 ≤ C * (c.step:ℝ)^2 ∧
        ∀ ρ : Operators d s, Projected d j s ρ → Nonempty (Refine d j s ρ c ε)

variable {c : Cut d (s.R d) k}

lemma Label.site (u : Label d j s) (x : Sites d s) :
    (corr u.sg u.f x x).re =
      ∑ X : Finset (Sites d s), (if x ∈ X then 1 else 0 : ℝ) * ‖u.f X‖^2 := by
  simpa [ite_mul] using u.norm.density (fun y => if x = y then 1 else 0)

lemma Refine.site (p : Refine d j s ρ c ε) (hρ : Projected d j s ρ) (x : Sites d s) :
    mean p.w (fun i => (corr (p.data i).sg (p.data i).f x x).re) =
      stateExpect (emptyOp x) ρ := by
  rw [vacancy hρ]
  simp only [Label.site,p.law,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Refine.spill (p : Refine d j s ρ c ε) (hρ : Projected d j s ρ) (Ω : Finset (Sites d s)) :
    mean p.w (fun i => (p.data i).lost Ω) = Readout.spill (d := d) (s := s) Ω ρ := by
  simp only [Label.lost,Label.kernel,fun i => (p.data i).norm.lost (p.data i).unit,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => p.site hρ x

def penalty (d : Dim) (C δ : ℝ) := d.toNat * (4 * (1+δ⁻¹) * C)

lemma Label.cut (u : Label d j s) (Ω : Finset (Sites d s))
    {C δ : ℝ} (hδ : 0 < δ) (hc : (s.R d)^2 ≤ C * (c.step:ℝ)^2) :
    scaledFunctional d (u.kernel Ω) c.coeff (s.R d) c.blocks c.step (fun i => Pi.single i 1) ≤
      (1+δ)*u.cost c + penalty d C δ * u.lost Ω + volumeCharge d s Ω := by
  have ha : c.coeff ∈ Set.Icc (0:ℝ) 1 :=
    ⟨c.valid.1.1.le,c.valid.1.2.le.trans (alpha_le_one d)⟩
  have hs := c.valid.2.1
  have h := u.norm.cut_form (d := d) u.unit Ω ha hδ c.valid.2.2 hs (fun i => Pi.single i 1)
  refine add_le_add ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_) le_rfl
  rw [mul_add,mul_left_comm ((s.R d)^2) (1+δ)]
  apply add_le_add le_rfl
  have hn : 0 ≤ u.lost Ω := sub_nonneg.mpr (u.norm.particle_le u.unit Ω)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold penalty
  convert mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (d.toNat:ℝ)*(4*(1+δ⁻¹)*u.lost Ω)) using 1 <;>
    unfold lost kernel <;> ring

end Readout

end HubbardRegion
