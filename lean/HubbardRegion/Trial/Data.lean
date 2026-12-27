-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Rescale

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

structure Data (d : Dim) (j : ℕ) (t : ℕ → Sample) (k : ℕ → ℝ) where
  dirs : ∀ n, Directions d (Sites d (t n))
  φ : ∀ n, Fin j → Sites d (t n) → ℂ
  Ω : ∀ n, Finset (Sites d (t n))
  M : ℝ
  nonneg : 0 ≤ M
  bound : ∀ n a z, ‖(dirs n).slope a z‖ ≤ M
  outside : ∀ n x, x ∉ Ω n → ∀ i, φ n i x = 0

namespace Data
variable (b : Data d j t k)

def osc (p : Profile d) (i : Fin j) (n : ℕ) :=
  p.oscillation (wrap d (t n).L) (Profile.scaled (b.dirs n) (b.φ n i))

def move (p : Profile d) (i : Fin j) (n : ℕ) :=
  (k n)^2 * p.movingCost (wrap d (t n).L) (b.dirs n) (k n)⁻¹ (b.φ n i)

def perp (i : Fin j) (n : ℕ) :=
  ∑ x, ∑ a, ‖Profile.normal (b.dirs n) (b.φ n i) a x‖^2

def mass (i : Fin j) (n : ℕ) := ∑ x, ‖b.φ n i x‖^2

def err (n : ℕ) := ‖massMatrix (b.φ n) - 1‖

def budget (p : Profile d) (δ : ℝ) (n : ℕ) :=
  (1+2*b.err n) * ∑ i, ((t n).R d)^2 *
    p.boundCost (wrap d (t n).L) (b.dirs n) b.M δ (k n)⁻¹ j (b.φ n i)

structure Converges (A B : Fin j → ℝ) (V : ℝ) : Prop where
  K : Tendsto k atTop atTop
  L : Tendsto (fun n => (t n).L) atTop atTop
  ratio : Tendsto (fun n => (t n).R d / k n) atTop (𝓝 1)
  gram : Tendsto b.err atTop (𝓝 0)
  mass : ∀ i, ∃ m : ℝ, Tendsto (b.mass i) atTop (𝓝 m)
  perp : ∀ i, Tendsto (b.perp i) atTop (𝓝 (B i))
  osc : ∀ p i, Tendsto (b.osc p i) atTop (𝓝 0)
  move : ∀ p i, Tendsto (b.move p i) atTop (𝓝 (A i + (1-p.v)^2*B i))
  excise : ∀ c > V, ∀ᶠ n in atTop, exterior d (t n) (b.Ω n) < c

variable {b} {A B : Fin j → ℝ} {V δ : ℝ}

theorem Converges.limit (h : b.Converges A B V) (p : Profile d) (δ : ℝ) :
    Tendsto (b.budget p δ) atTop
      (𝓝 (∑ i, ((1+δ)^2*(A i + (1-p.v)^2*B i) + (1+δ)*(p.S*B i)))) := by
  have he : Tendsto (fun n => 1+2*b.err n) atTop (𝓝 1) := by
    simpa using (h.gram.const_mul 2).const_add 1
  have hi (i : Fin j) : Tendsto (fun n => ((t n).R d)^2 *
      p.boundCost (wrap d (t n).L) (b.dirs n) b.M δ (k n)⁻¹ j (b.φ n i)) atTop
      (𝓝 ((1+δ)^2*(A i + (1-p.v)^2*B i) + (1+δ)*(p.S*B i))) := by
    obtain ⟨m,hm⟩ := h.mass i
    have hh := (h.ratio.pow 2).mul (p.adjusted_limit b.M δ j h.K hm (h.move p i)
      (h.osc p i) (h.perp i))
    rw [one_pow,one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [h.K.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Data.mass,Data.move,Data.osc,Data.perp]
    rw [← p.rescale b.M δ j (b.dirs n) (b.φ n i) hn]
    field_simp
  simpa only [one_mul] using! he.mul (tendsto_finsetSum Finset.univ fun i _ => hi i)

theorem Converges.estimate (h : b.Converges A B V) (hj : 1 ≤ j)
    (p : Profile d) (hd : 0 < δ) :
    ∀ᶠ n in atTop, (t n).scaledY d j ≤ b.budget p δ n + exterior d (t n) (b.Ω n) := by
  have hs : Tendsto (fun n => p.vari b.M (k n)⁻¹ j) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,Profile.vari,Pi.inv_apply] using
      (h.K.inv_tendsto_atTop.mul_const (p.costBound b.M)).const_mul (j:ℝ)
  filter_upwards [hs.eventually_lt_const one_pos,h.L.eventually (eventually_gt_atTop p.spanSize),
    h.gram.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),h.K.eventually (eventually_gt_atTop 0)]
      with n hn hl he hk
  exact pattern_upper hj p _ _ (b.outside n) he.le (inv_nonneg.mpr hk.le) hd
    (b.bound n) b.nonneg hn.le (p.clean hl)

end Data

end Trial

end HubbardRegion
