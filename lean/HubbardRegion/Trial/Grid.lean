-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Clean
public import HubbardRegion.Discrete.Integral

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

def vec (w : Lattice d) : Space d := WithLp.toLp 2 fun a => (w a : ℝ)

lemma vec_zero : vec (d := d) 0 = 0 := by ext; simp [vec]
lemma vec_ez (a : Fin d.toNat) : vec (d := d) (ez a) = axis a := by
  ext b
  simp [vec,axis,ez,EuclideanSpace.single,Pi.single_apply]

def step (s : Sample) (w : Lattice d) (x : Sites d s) := x + wrap d s.L w

structure Grid (D : Geometry d X) (O K : Set X) (t : ℕ → Sample) (k : ℕ → ℝ) where
  pos : ∀ n, 0 < k n
  large : Tendsto k atTop atTop
  side : Tendsto (fun n => (t n).L) atTop atTop
  ratio : Tendsto (fun n => (t n).R d / k n) atTop (𝓝 1)
  loc : ∀ n, X → Sites d (t n)
  point : ∀ n, Sites d (t n) → X
  origin : ℕ → X → Space d
  center : X → Space d
  right : ∀ x ∈ O, D.cover (center x) = x
  limit : ∀ x ∈ O, Tendsto (fun n => origin n x) atTop (𝓝 (center x))
  bounded : ∃ W : Set (Space d), IsCompact W ∧ ∀ᶠ n in atTop, ∀ x ∈ O, origin n x ∈ W
  chart : ∀ w : Lattice d, ∀ᶠ n in atTop, ∀ x ∈ O,
    point n (step (t n) w (loc n x)) = D.cover (origin n x + (k n)⁻¹ • vec w)
  meas : ∀ n z, MeasurableSet {x | loc n x = z}
  cell : ∀ w : Lattice d, ∀ᶠ n in atTop, ∀ z, point n (step (t n) w z) ∈ K →
    (D.vol.restrict O) {x | loc n x = z} = ENNReal.ofReal (((k n)^d.toNat)⁻¹)

namespace Grid
variable (g : Grid D O K t k) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

lemma at_zero : ∀ᶠ n in atTop, ∀ x ∈ O,
    g.point n (g.loc n x) = D.cover (g.origin n x) := by
  simpa only [step,map_zero,add_zero,vec_zero,smul_zero] using g.chart 0

lemma inside : ∀ᶠ n in atTop, ∀ z, g.point n z ∈ K →
    (D.vol.restrict O) {x | g.loc n x = z} = ENNReal.ofReal (((k n)^d.toNat)⁻¹) := by
  simpa only [step,map_zero,add_zero] using g.cell 0

lemma integral (hO : D.vol O ≠ ⊤) (n : ℕ) (f : Sites d (t n) → E) :
    Integrable (fun x => f (g.loc n x)) (D.vol.restrict O) ∧
    (∫ x in O, f (g.loc n x) ∂D.vol) =
      ∑ z, (D.vol.restrict O).real {x | g.loc n x = z} • f z := by
  letI : IsFiniteMeasure (D.vol.restrict O) := ⟨by simpa using hO.lt_top⟩
  have hi (z : Sites d (t n)) :
      Integrable ({x | g.loc n x = z}.indicator (fun _ => f z)) (D.vol.restrict O) :=
    (integrable_const _).indicator (g.meas n z)
  rw [sum_cells (g.loc n) (show Off Finset.univ f from fun z hz => (hz (Finset.mem_univ z)).elim)]
  refine ⟨integrable_finsetSum _ fun z _ => hi z,?_⟩
  rw [integral_finsetSum _ fun z _ => hi z]
  exact Finset.sum_congr rfl fun z _ => integral_indicator_const _ (g.meas n z)

end Grid

end Trial

end HubbardRegion
