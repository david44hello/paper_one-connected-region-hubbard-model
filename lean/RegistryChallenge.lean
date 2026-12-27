-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Extracted and adapted lattice definitions from HubbardFerro.Model and HubbardSurface.Model
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import Mathlib

/-! # Strong Enough Repulsion Gathers Any Fixed Number of Holes in the Hubbard Model into One Connected Ferromagnetic Region

The five main statements of version 1, by Dave Goel. All finite models use unit hopping,
positive repulsion U, even L ≥ 4, N = L^d and R = (U/4)^(1/(d+2)). For the energy limits
the hole count j is fixed. A finite prefix may have j > L^d, in which case natural
subtraction gives zero electrons. Scaling ensures j ≤ L^d eventually. The earlier lattice
definitions are included here with the continuum problem and the observations. -/

@[expose] public section

noncomputable section

section LatticeDefinitions
attribute [-instance] CStarModule.toInner Coalgebra.IsFrobenius.instFinite Module.Invertible.instFinite
attribute [local instance high] FiniteDimensional.finiteDimensional_self

namespace HubbardCoexistence

/-! ## The model -/

section ModelPart

/-- Spatial dimension of the hypercubic lattice `Λ = (ℤ / Lℤ)^d`: `d = 2` (square) or `d = 3` (simple cubic). -/
inductive Dim where
  | d2
  | d3
  deriving DecidableEq, Repr

/-- Natural-number dimension `2` or `3`. -/
def Dim.toNat : Dim → ℕ
  | .d2 => 2
  | .d3 => 3

/-- Real-number dimension `2` or `3`. -/
def Dim.toReal : Dim → ℝ
  | .d2 => 2
  | .d3 => 3

/-- Which of the two Hamiltonians is considered: centered repulsive Hubbard or projected `t-J`. -/
inductive Model where
  | hubbard
  | tJ
  deriving DecidableEq, Repr

/-- Admissible even torus side length `L ≥ 4`. -/
def IsEvenTorusSize (L : ℕ) : Prop :=
  4 ≤ L ∧ Even L

/-- Number of lattice sites `N = L^d` on the torus `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1`. -/
def torusSites (d : Dim) (L : ℕ) : ℕ :=
  L ^ d.toNat

/-- Effective antiferromagnetic exchange coupling `J = 4 / U` in unit-hopping convention `t = 1`, for `U > 0`. -/
def exchangeJ (U : ℝ) : ℝ :=
  4 / U

/-- The length scale `R = J^{-1 / (d + 2)} = (4 / U)^{-1 / (d + 2)}`, for `U > 0`. -/
def polaronR (d : Dim) (U : ℝ) : ℝ :=
  (exchangeJ U) ^ (-(1 : ℝ) / (d.toReal + 2))

/-- Hole density `δ = h / N` on `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1` and `h ≤ N`. -/
def holeDensity (d : Dim) (L h : ℕ) : ℝ :=
  (h : ℝ) / (torusSites d L : ℝ)

/-- Hubbard excess energy `X_h = E_h - E_0 - h (U / 2 - 2 d)`. -/
def excessX (d : Dim) (E_h E_0 U : ℝ) (h : ℕ) : ℝ :=
  E_h - E_0 - (h : ℝ) * (U / 2 - 2 * d.toReal)

/-- Projected `t-J` excess energy `Y_h = F_h - F_0 + 2 d h`. -/
def excessY (d : Dim) (F_h F_0 : ℝ) (h : ℕ) : ℝ :=
  F_h - F_0 + 2 * d.toReal * (h : ℝ)

end ModelPart

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians -/

section FockPart

open scoped BigOperators InnerProductSpace

section Fermions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fermionic Fock space over the orbitals `ι`, in the occupation-number basis: the basis vector
of `S : Finset ι` has exactly the orbitals in `S` occupied. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Exchange sign of two orbitals in a fixed enumeration of `ι`. -/
def orbSign (k i : ι) : ℝ :=
  if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{number of occupied orbitals of S before i}`. -/
def jwSign (i : ι) (S : Finset ι) : ℝ := ∏ k ∈ S, orbSign k i

/-- Annihilation operator `c_i`. -/
def annihilate (i : ι) : Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S)
  map_add' ψ χ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' z ψ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Creation operator `c_i†`, the adjoint of `c_i`. -/
def create (i : ι) : Module.End ℂ (Fock ι) := LinearMap.adjoint (annihilate i)

/-- Vectors with exactly `n` electrons. -/
def electronSector (ι : Type*) [Fintype ι] (n : ℕ) : Submodule ℂ (Fock ι) where
  carrier := {ψ | ∀ S : Finset ι, S.card ≠ n → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The infimum of the real part of `⟨ψ, A ψ⟩` over unit vectors of `K`. For a self-adjoint `A`, like the
Hamiltonians below, `⟨ψ, A ψ⟩` is real, and this is the ground energy of `A` on the subspace `K`. By the
convention for `sInf ∅` the value is `0` when `K` is the zero space, which does not occur
in the theorems. -/
def groundEnergy (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}

end Fermions

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- Nearest-neighbour hopping with unit amplitude,
`V_hop = -∑_{⟨xy⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})`, written as a sum over ordered pairs. -/
def hoppingOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  -∑ x : V, ∑ y : V, if G.Adj x y then
      ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Centered Hubbard Hamiltonian `H = V_hop + (U/2) ∑_x (n_x - 1)^2`, repulsive for `U > 0`. -/
def hubbardOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + ((U / 2 : ℝ) : ℂ) • ∑ x : V, (siteNumber x - 1) ^ 2

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S^a_x = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. It vanishes on empty and on
doubly occupied sites. -/
def spinOp (a : Fin 3) (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Projection onto single occupation of `x`, as the polynomial `n_x (2 - n_x)`. -/
def singleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) := siteNumber x * (2 - siteNumber x)

/-- Singlet projection `P_{xy}` of two distinct sites: zero unless both are singly occupied, and
`1/4 - S_x · S_y` there. -/
def singletOp (x y : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (singleOp x * singleOp y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- An occupation set without doubly occupied sites. -/
def NoDouble (S : Finset (V × Fin 2)) : Prop := ∀ x : V, ¬((x, 0) ∈ S ∧ (x, 1) ∈ S)

instance : DecidablePred (NoDouble (V := V)) := fun S => by unfold NoDouble; infer_instance

/-- The projected space without double occupation. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ S : Finset (V × Fin 2), ¬NoDouble S → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The projection `Π` onto `projectedSpace`. -/
def projectionOp (V : Type*) [Fintype V] [DecidableEq V] :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if NoDouble S then ψ S else 0
  map_add' ψ χ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]
  map_smul' z ψ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]

/-- Projected `t-J` Hamiltonian `H_{tJ} = Π V_hop Π - J ∑_{⟨xy⟩} P_{xy}`. The sum over unoriented
bonds is written as half the sum over ordered pairs. -/
def tJOp (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) : Module.End ℂ (Fock (V × Fin 2)) :=
  projectionOp V * hoppingOp G * projectionOp V -
    ((J / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- Hubbard ground energy with `n` electrons on the finite graph `G`, for `n ≤ 2 |V|`. -/
def hubbardEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (hubbardOp G U) (electronSector (V × Fin 2) n)

/-- Projected `t-J` ground energy with `n` electrons on the finite graph `G`, for `n ≤ |V|`. -/
def tJEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (tJOp G J) (projectedSpace V ⊓ electronSector (V × Fin 2) n)

end Lattice

section Torus

/-- Sites of the periodic lattice `(ℤ / Lℤ)^d`, for `L ≥ 1`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbour graph of `(ℤ / Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d L : ℕ) : DecidableRel (torusGraph d L).Adj := fun x y => by
  unfold torusGraph; infer_instance

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_h` at `N - h` electrons on `(ℤ / Lℤ)^d`, for `h ≤ N`. (For `h > N` the
truncated subtraction gives zero electrons.) -/
def torusE (h : ℕ) : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L - h)

/-- Projected `t-J` ground energy `F_h` at `h` holes and `J = 4 / U` on `(ℤ / Lℤ)^d`, for `U > 0` and `h ≤ N`. -/
def torusF (h : ℕ) : ℝ := tJEnergy (torusGraph d.toNat L) (exchangeJ U) (torusSites d L - h)

/-- `X_h = E_h - E_0 - h (U/2 - 2d)`. -/
def torusX (h : ℕ) : ℝ := excessX d (torusE d L U h) (torusE d L U 0) U h

/-- `Y_h = F_h - F_0 + 2 d h`. -/
def torusY (h : ℕ) : ℝ := excessY d (torusF d L U h) (torusF d L U 0) h

end Torus

end FockPart

/-! ## The exchange density -/

section ExchangePart

open scoped BigOperators

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the singlet projections over the unoriented bonds of `G`. -/
def exchangeOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- `A(G)`: the supremum of the exchange sum over unit vectors with one electron on every site, written
as minus the ground energy of its negative. -/
def undopedMax (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -groundEnergy (-exchangeOp G)
    (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V))

end Exchange

/-- The exchange density on even tori. The library proves that this limit superior is a positive limit for both dimensions. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d)
    Filter.atTop

end ExchangePart

/-! ## Ground states -/

section StatesPart

open scoped BigOperators InnerProductSpace

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `tr (A ρ)` of a self-adjoint operator in the state with density operator `ρ`. -/
def stateExpect (A ρ : Module.End ℂ (Fock ι)) : ℝ := (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- Ground states of a self-adjoint operator `A` on `K`, pure or mixed: positive operators `ρ` of trace one that are carried by
`K` and have the lowest expectation of `A`. -/
def IsGroundState (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K

end Vectors

end StatesPart
end HubbardCoexistence

namespace HubbardFerro

open Filter Topology MeasureTheory HubbardCoexistence
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-- For U > 0 and h ≤ N, ground states, pure or mixed, of the projected `t-J` Hamiltonian `H_{tJ}` (`J = 4/U`) with `N - h` electrons. -/
def IsTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U))
    (projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ

/-- For U > 0 and h ≤ N, projected states with h holes and energy at most F_h + η. -/
def IsNearTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (η : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
    stateExpect (tJOp (torusGraph d.toNat L) (exchangeJ U)) ρ ≤ torusF d L U h + η

/-- Volume `τ_d` of the unit ball in `ℝ^d`: `τ_2 = π`, `τ_3 = 4π / 3`. -/
def unitBallVol : Dim → ℝ
  | .d2 => Real.pi
  | .d3 => 4 * Real.pi / 3

/-- The semiclassical constant `L_{1,d} = (1 / (1 + d/2)) * τ_d / (2π)^d`. -/
def fermiL1 (d : Dim) : ℝ :=
  (1 + d.toReal / 2)⁻¹ * (unitBallVol d / (2 * Real.pi) ^ d.toNat)

/-- Density `ϱ(m) = (τ_d / (2π)^d) m^{d/2}` of spinless fermions with Fermi energy `m ≥ 0` in `ℝ^d`. -/
def fermiDensity (d : Dim) (m : ℝ) : ℝ :=
  (unitBallVol d / (2 * Real.pi) ^ d.toNat) * m ^ (d.toReal / 2)

/-- The constant `κ_d > 0` satisfying `L_{1,d} κ_d^{1 + d/2} = a`. -/
def kappaConst (d : Dim) : ℝ :=
  (exchangeDensity d.toNat / fermiL1 d) ^ (2 / (d.toReal + 2))

/-- The critical scaled hole density `ρ_* = ϱ(κ_d)`. -/
def rhoStarConst (d : Dim) : ℝ :=
  fermiDensity d (kappaConst d)

/-- Probability of occupation basis configuration `S` in a density operator `ρ`. -/
def basisProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (S : Finset ι) : ℝ :=
  (⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ).re

end HubbardFerro

namespace HubbardSurface

section WindowModel
set_option backward.proofsInPublic true

-- Use the same numerical and scalar-action instances in both modules.
local instance two_neZero : NeZero (1 + 1 : ℕ) := Nat.instNeZeroSucc
local instance two_lower : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-- Set of empty sites (holes) in an occupation configuration `S`. -/
def emptySites {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (V × Fin 2)) : Finset V :=
  Finset.univ.filter fun x : V => (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S

/-- Orthogonal projection `P_X` onto the configurations whose exact set of empty sites is `X`. -/
def holeSetProj {V : Type*} [Fintype V] [DecidableEq V] (X : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if emptySites S = X then ψ S else 0
  map_add' ψ χ := by
    ext S
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' z ψ := by
    ext S
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

end WindowModel
end HubbardSurface

end LatticeDefinitions

namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! The continuum problem in physical coordinates. On a flat torus the derivatives
are those of the periodic lift. Integrals and supports live on the quotient. -/

abbrev Period := {r : ℝ // 0 < r}
instance periodPositive (l : Period) : Fact (0 < l.val) := ⟨l.property⟩
abbrev Space (d : Dim) := EuclideanSpace ℝ (Fin d.toNat)
abbrev Torus (d : Dim) (l : Period) := Fin d.toNat → AddCircle l.val
abbrev Spinor := EuclideanSpace ℂ (Fin 2)

structure Geometry (d : Dim) (X : Type) [MeasurableSpace X] where
  vol : Measure X
  cover : Space d → X

variable {d : Dim} {X : Type} [MeasurableSpace X] {j : ℕ}

def axis (i : Fin d.toNat) : Space d := EuclideanSpace.single i 1

structure Field (d : Dim) (X : Type) (j : ℕ) where
  value : Fin j → X → Spinor
  grad : Fin j → Fin d.toNat → X → Spinor

def density (F : Field d X j) (x : X) := ∑ i, ‖F.value i x‖ ^ 2

def phase (F : Field d X j) : Set X := {x | 0 < density F x}

def support [TopologicalSpace X] (D : Geometry d X) (F : Field d X j) : Set X :=
  (D.vol.restrict (phase F)).support

def RankOne (D : Geometry d X) (F : Field d X j) : Prop :=
  ∀ᵐ x ∂D.vol, ∃ χ : Spinor, ∀ i, ∃ z : ℂ, F.value i x = z • χ

/-- On a nonzero rank-one fibre the normalized sum of outer products
is the orthogonal projector onto the common line. It vanishes at zero. -/
def project (F : Field d X j) (x : X) (v : Spinor) : Spinor :=
  ((density F x : ℂ)⁻¹) • ∑ i, ⟪F.value i x, v⟫_ℂ • F.value i x

def gram (D : Geometry d X) (F : Field d X j) : Matrix (Fin j) (Fin j) ℂ :=
  Matrix.of fun i k => ∫ x, ⟪F.value i x, F.value k x⟫_ℂ ∂D.vol

end HubbardRegion

namespace HubbardRegion
open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Physical parameters at finite volume. The torus is always even and has side at least four. -/
structure Sample where
  L : ℕ
  U : ℝ
  valid : IsEvenTorusSize L
  positive : 0 < U

instance (s : Sample) : NeZero s.L := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) s.valid.1)⟩

namespace Sample

def R (s : Sample) (d : Dim) := polaronR d s.U
def ratio (s : Sample) (d : Dim) := (s.L : ℝ) / s.R d
def E (s : Sample) (d : Dim) (j : ℕ) := torusE d s.L s.U j
def F (s : Sample) (d : Dim) (j : ℕ) := torusF d s.L s.U j
def scaledX (s : Sample) (d : Dim) (j : ℕ) := s.R d ^ 2 * torusX d s.L s.U j
def scaledY (s : Sample) (d : Dim) (j : ℕ) := s.R d ^ 2 * torusY d s.L s.U j

end Sample

def Scaling (d : Dim) (s : ℕ → Sample) (target : Filter ℝ) : Prop :=
  Tendsto (fun n => (s n).R d) atTop atTop ∧
  Tendsto (fun n => (s n).ratio d) atTop target

def EnergyLimit (d : Dim) (j : ℕ) (target : Filter ℝ) (e : ℝ) : Prop :=
  ∀ s : ℕ → Sample, Scaling d s target →
    Tendsto (fun n => (s n).scaledX d j) atTop (𝓝 e) ∧
    Tendsto (fun n => (s n).scaledY d j) atTop (𝓝 e)

/-- Both energy gaps, using one strictly positive constant for both Hamiltonians. -/
def BoundHoles (d : Dim) (j k : ℕ) : Prop :=
  ∃ g R₀ : ℝ, 0 < g ∧ 0 < R₀ ∧ ∀ s : Sample, R₀ ≤ s.R d →
    R₀ * s.R d ≤ (s.L : ℝ) →
    j + k ≤ torusSites d s.L ∧
    g / s.R d ^ 2 ≤ s.E d j + s.E d k - s.E d (j+k) - s.E d 0 ∧
    g / s.R d ^ 2 ≤ s.F d j + s.F d k - s.F d (j+k) - s.F d 0

end HubbardRegion

namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

abbrev Sites (d : Dim) (s : Sample) := Site d.toNat s.L
abbrev Operators (d : Dim) (s : Sample) := Module.End ℂ (Fock (Sites d s × Fin 2))
abbrev Points (d : Dim) (l : Period) (j : ℕ) := Fin j → Torus d l
abbrev Law (d : Dim) (l : Period) (j : ℕ) := ProbabilityMeasure (Points d l j)

/-- Both the Hubbard and the projected state are allowed to be mixed. -/
def Ground (m : Model) (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) : Prop :=
  j ≤ torusSites d s.L ∧
  match m with
  | .hubbard => IsGroundState (hubbardOp (torusGraph d.toNat s.L) s.U)
      (electronSector (Sites d s × Fin 2) (torusSites d s.L - j)) ρ
  | .tJ => IsTJGround d s.L s.U j ρ

variable {d : Dim} {l : Period} {j : ℕ} {s : Sample}

/-- The torus point at a lattice site uses the exact length ratio ℓ/L. -/
def embed (l : Period) (x : Sites d s) : Torus d l :=
  fun a => ((l.val * ((x a).val : ℝ) / s.L : ℝ) : AddCircle l.val)

def symmetricTest (G : C(Points d l j, ℝ)) : Prop :=
  ∀ x (σ : Equiv.Perm (Fin j)), G (x ∘ σ) = G x

def symmetricLaw (p : Law d l j) : Prop :=
  ∀ σ : Equiv.Perm (Fin j),
    (p : Measure (Points d l j)).map (fun x => x ∘ σ) = (p : Measure (Points d l j))

def intensity (p : Law d l j) : Measure (Torus d l) :=
  ∑ i, (p : Measure (Points d l j)).map (fun x => x i)

def region (p : Law d l j) : Set (Torus d l) := (intensity p).support

/-- The order used here is immaterial for a symmetric test. Configurations
of the wrong cardinality have zero weight in the projected j-hole sector. -/
def testValue (s : Sample) (G : C(Points d l j, ℝ)) (X : Finset (Sites d s)) : ℝ :=
  if h : X.card = j then
    G (fun i => embed (s := s) (d := d) l ((X.equivFinOfCardEq h).symm i).val)
  else 0

def doubleProbability (ρ : Operators d s) : ℝ :=
  stateExpect (1 - projectionOp (Sites d s)) ρ

def testMean (G : C(Points d l j, ℝ)) (p : Law d l j) : ℝ :=
  ∫ x, G x ∂(p : Measure (Points d l j))

/-- A closed lattice cube can wrap around the torus in any coordinate. -/
def Clustered (d : Dim) (s : Sample) (w : ℝ) (X : Finset (Sites d s)) : Prop :=
  ∃ y : Sites d s, ∀ x ∈ X, ∀ a, (((x a - y a).val : ℕ) : ℝ) ≤ w

open Classical in
/-- Joint event of no double occupancy and one cube containing all empty sites. -/
def clusterProbability (d : Dim) (s : Sample) (w : ℝ) (ρ : Operators d s) : ℝ :=
  ∑ S : Finset (Sites d s × Fin 2),
    if NoDouble S ∧ Clustered d s w (emptySites S) then basisProb ρ S else 0

end HubbardRegion

namespace HubbardRegion.Paper

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

local instance two_lower : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
local instance four_lower : Nat.AtLeastTwo (3 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 3

def whole (d : Dim) : Geometry d (Space d) := ⟨volume, id⟩

def periodic (d : Dim) (l : Period) : Geometry d (Torus d l) where
  vol := Measure.pi (fun _ : Fin d.toNat => (volume : Measure (AddCircle l.val)))
  cover x i := (x i : AddCircle l.val)

/-- Difference of Green values at zero and at twice the first unit vector.
In dimension three the denominator is the discrete Laplacian symbol. -/
def gamma (d : Dim) : ℝ :=
  Dim.casesOn (motive := fun _ => ℝ) d (1 - 2 / Real.pi) (
    ∫ t : UnitAddTorus (Fin 3),
      2 * (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) t : ℂ).im ^ 2 /
        ∑ i : Fin 3, ‖(UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) t : ℂ) - 1‖ ^ 2)

def alpha (d : Dim) := (1 - gamma d) / (1 + gamma d)

variable {d : Dim} {X : Type} [MeasurableSpace X] {j : ℕ}

/-- A weak derivative on the cover, tested against every smooth compactly
supported scalar function. We require local integrability here and impose L² on the base in H1. -/
def WeakPartial (v : Space d) (f g : Space d → Spinor) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • g x) = -(∫ x, (fderiv ℝ φ x v) • f x)

def H1 (D : Geometry d X) (f : X → Spinor) (g : Fin d.toNat → X → Spinor) : Prop :=
  MemLp f 2 D.vol ∧ ∀ a, MemLp (g a) 2 D.vol ∧
    WeakPartial (axis (d := d) a) (f ∘ D.cover) (g a ∘ D.cover)

def kineticDensity (F : Field d X j) (x : X) : ℝ :=
  ∑ i, ∑ a,
    let v := F.grad i a x
    let w := project F x v
    ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2

def kinetic (D : Geometry d X) (F : Field d X j) : ℝ :=
  ∫ x in phase F, kineticDensity F x ∂D.vol

def Admissible (D : Geometry d X) (F : Field d X j) : Prop :=
  (∀ i, H1 D (F.value i) (F.grad i)) ∧ gram D F = 1 ∧ RankOne D F

/-- Restrict the real-valued infimum to finite-energy competitors. -/
def Competitor (D : Geometry d X) (F : Field d X j) : Prop :=
  Admissible D F ∧ D.vol (phase F) ≠ ⊤ ∧ IntegrableOn (kineticDensity F) (phase F) D.vol

def energy (D : Geometry d X) (F : Field d X j) : ℝ :=
  kinetic D F + exchangeDensity d.toNat * (D.vol (phase F)).toReal

def cost (D : Geometry d X) (j : ℕ) : ℝ :=
  sInf {r | ∃ F : Field d X j, Competitor D F ∧ energy D F = r}

def Minimizes (D : Geometry d X) (F : Field d X j) : Prop :=
  Competitor D F ∧ energy D F = cost D j

def Attained (D : Geometry d X) (j : ℕ) : Prop :=
  ∃ F : Field d X j, Minimizes D F

def ConnectedMinimizers [TopologicalSpace X] (D : Geometry d X) (j : ℕ) : Prop :=
  ∀ F : Field d X j, Minimizes D F →
    IsCompact (support D F) ∧ IsConnected (support D F) ∧ support D F =ᵐ[D.vol] phase F

def StrictBinding (d : Dim) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
    cost (whole d) (j+k) < cost (whole d) j + cost (whole d) k

section Observables
variable {l : Period} {s : Sample}

def positionOp (s : Sample) (G : C(Points d l j, ℝ)) : Operators d s :=
  let proj := projectionOp (Sites d s)
  proj * (∑ X : Finset (Sites d s), (testValue s G X : ℂ) • holeSetProj X) * proj

/-- Each bond occurs in both orders. The sum of the endpoint test values
has coefficient 1/(4 R^d) for each order. -/
def exchangeTest (s : Sample) (g : C(Torus d l, ℝ)) : Operators d s :=
  ∑ x : Sites d s, ∑ y : Sites d s, if (torusGraph d.toNat s.L).Adj x y then
    (( (g (embed (d := d) (s := s) l x) + g (embed (d := d) (s := s) l y)) /
      (4 * s.R d ^ d.toNat) : ℝ) : ℂ) • singletOp x y
    else 0

/-- Both sides of the joint test are restricted to the no-double-occupation sector. -/
def jointOp (s : Sample) (G : C(Points d l j, ℝ)) (g : C(Torus d l, ℝ)) : Operators d s :=
  positionOp s G * exchangeTest s g * projectionOp (Sites d s)

def Component (p : Law d l j) : Prop :=
  symmetricLaw p ∧ IsConnected (region p) ∧
  (∀ᵐ x ∂(p : Measure (Points d l j)), ∀ i, x i ∈ region p) ∧
  (∃ ρ : Torus d l → ℝ, Integrable ρ (periodic d l).vol ∧
    (∀ᵐ x ∂(periodic d l).vol, 0 ≤ ρ x) ∧
    (∫ x, ρ x ∂(periodic d l).vol) = (j : ℝ) ∧
    intensity p = (periodic d l).vol.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
    (∀ᵐ x ∂(periodic d l).vol.restrict (region p), 0 < ρ x)) ∧
  ∃ F : Field d (Torus d l) j, Minimizes (periodic d l) F ∧
    support (periodic d l) F = region p

def spinMean (G : C(Points d l j, ℝ)) (g : C(Torus d l, ℝ)) (p : Law d l j) : ℝ :=
  testMean G p * (exchangeDensity d.toNat * ∫ x in (region p)ᶜ, g x ∂(periodic d l).vol)

/-- The same subsequence and mixture work for every continuous test pair
with symmetric position test. -/
def RegionLimit (d : Dim) (j : ℕ) (l : Period) (t : ℕ → Sample)
    (ρ : ∀ n, Operators d (t n)) : Prop :=
  Tendsto (fun n => doubleProbability (d := d) (s := t n) (ρ n)) atTop (𝓝 0) ∧
  ∃ (k : ℕ → ℕ) (m : ProbabilityMeasure (Law d l j)), StrictMono k ∧
    (∀ᵐ p ∂(m : Measure (Law d l j)), Component p) ∧
    ∀ G : C(Points d l j, ℝ), symmetricTest G →
    Integrable (testMean G) (m : Measure (Law d l j)) ∧
    Tendsto (fun n => stateExpect (positionOp (t (k n)) G) (ρ (k n))) atTop
      (𝓝 (∫ p, testMean G p ∂(m : Measure (Law d l j)))) ∧
    ∀ g : C(Torus d l, ℝ), Integrable (spinMean G g) (m : Measure (Law d l j)) ∧
    Tendsto (fun n => stateExpect (jointOp (t (k n)) G g)
      (ρ (k n))) atTop (𝓝 (∫ p, spinMean G g p ∂(m : Measure (Law d l j))))

def OneRegion (d : Dim) (j : ℕ) (l : Period) : Prop :=
  ∀ (m : Model) (t : ℕ → Sample), Scaling d t (𝓝 l.val) →
    ∀ ρ : ∀ n, Operators d (t n), (∀ n, Ground m d j (t n) (ρ n)) →
      RegionLimit d j l t ρ

end Observables

def spanScale (d : Dim) (C : ℝ) (j : ℕ) := C * (j : ℝ) ^ (1 / d.toReal)

def VolumeEstimate (d : Dim) (C : ℝ) (j : ℕ) (v : ℝ≥0∞) : Prop :=
  v ≠ ⊤ ∧ |v.toReal - (rhoStarConst d)⁻¹ * j| ≤ C * (j : ℝ) ^ (1 - 1 / (2 * d.toReal))

def InCube {d : Dim} {l : Period} (A : Set (Torus d l)) (w : ℝ) : Prop :=
  ∃ y : Torus d l, ∀ x ∈ A, ∀ a, dist (x a) (y a) ≤ w / 2

def ContinuumSize (d : Dim) (C : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F →
      (∃ y : Space d, ∀ x ∈ support (whole d) F, ∀ a,
        |x a - y a| ≤ spanScale d C j / 8) ∧
      VolumeEstimate d C j (volume (support (whole d) F))) ∧
    ∀ l : Period, spanScale d C j ≤ l.val →
      cost (periodic d l) j = cost (whole d) j ∧
      ∀ F : Field d (Torus d l) j, Minimizes (periodic d l) F →
        InCube (d := d) (l := l) (support (periodic d l) F) (spanScale d C j / 4) ∧
        VolumeEstimate d C j ((periodic d l).vol (support (periodic d l) F))

def ProjectedSize (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    j ≤ torusSites d s.L → ∀ ρ : Operators d s,
      IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ →
      1 - ζ ≤ clusterProbability d s (spanScale d C j * s.R d / 2) ρ

def HubbardSize (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    (torusSites d s.L : ℝ) ≤ ε * s.U ^ 2 / s.R d ^ 2 →
    ∀ ρ : Operators d s, Ground .hubbard d j s ρ →
      1 - ζ ≤ clusterProbability d s (spanScale d C j * s.R d / 2) ρ

def SizeResult (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ContinuumSize d C ∧
    ∀ j : ℕ, 1 ≤ j → ∀ ζ : ℝ, 0 < ζ → ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧
      ProjectedSize d C j ζ R₀ ε ∧ HubbardSize d C j ζ R₀ ε

/-! The five main statements of version 1. -/

/-- Theorem 1.1. For each positive hole count, attainment in both geometries
and both scaled ground energies in each of the two scaling regimes. -/
def LimitTheorem (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (Attained (whole d) j ∧ EnergyLimit d j atTop (cost (whole d) j)) ∧
    ∀ l : Period, Attained (periodic d l) j ∧ EnergyLimit d j (𝓝 l.val) (cost (periodic d l) j)

/-- Theorem 1.2. Compact connected essential support, agreement with the
positive set almost everywhere, and strict binding in the whole space. -/
def ConnectedTheorem (d : Dim) : Prop :=
  (∀ j : ℕ, 1 ≤ j → ConnectedMinimizers (whole d) j ∧
    ∀ l : Period, ConnectedMinimizers (periodic d l) j) ∧ StrictBinding d

/-- Corollary 1.3. For each positive pair, uniform binding in both models
on even tori for sufficiently large R and L/R. -/
def BindingCorollary (d : Dim) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → BoundHoles d j k

/-- Theorem 1.4. In dimension 2 or 3, take U > 0, even L ≥ 4, fixed j ≥ 1 and j ≤ N.
As R tends to infinity and L/R tends to ℓ > 0, the joint limits hold along a subsequence
for ground states with N−j electrons. -/
def RegionTheorem (d : Dim) : Prop := ∀ j : ℕ, 1 ≤ j → ∀ l : Period, OneRegion d j l

/-- Theorem 1.5. One dimension-dependent constant for the continuum estimates,
near-minimizing projected states and Hubbard ground states under the volume bound. -/
def SizeTheorem (d : Dim) : Prop := SizeResult d

/-- Theorem 1.1. In dimension 2 or 3, for fixed j ≥ 1, the infima are attained on Euclidean
space and on every torus of side ℓ > 0. The H¹ spinors are orthonormal in L², with rank at most
one almost everywhere, finite phase volume and integrable kinetic density. On even
lattices L ≥ 4 with U > 0 as R tends to infinity, the two
scaled energies converge to the corresponding infimum when L/R tends to infinity or to ℓ > 0. -/
theorem theorem_1_1 (d : Dim) : LimitTheorem d := by
  sorry

/-- Theorem 1.2. In dimension 2 or 3 and for each j ≥ 1, every minimizing tuple in Euclidean
space or on a torus of positive side has compact connected essential support equal almost
everywhere to its phase. The Euclidean costs bind strictly for every pair of positive counts. -/
theorem theorem_1_2 (d : Dim) : ConnectedTheorem d := by
  sorry

/-- Corollary 1.3. For dimension 2 or 3, U > 0 and fixed j,k ≥ 1, both models have a common positive
gap coefficient g and threshold R₀. For R ≥ R₀ and even L ≥ 4 with L ≥ R₀ R the energy
difference at counts j,k versus j+k,0 is at least g/R². -/
theorem corollary_1_3 (d : Dim) : BindingCorollary d := by
  sorry

/-- Theorem 1.4. In dimension 2 or 3, fix j ≥ 1 and ℓ > 0. On even tori L ≥ 4 with U > 0 and j ≤ N take
pure or mixed ground states with N−j electrons in either model. As R tends to infinity and L/R
tends to ℓ, double occupation vanishes in probability. One subsequence and one mixture give the
position and joint exchange limits for all real-valued continuous test pairs with symmetric
position test.
Almost every component has one connected region. -/
theorem theorem_1_4 (d : Dim) : RegionTheorem d := by
  sorry

/-- Theorem 1.5. For dimension 2 or 3, one C > 0 works for all j ≥ 1. Put D = C j^(1/d). The
continuum bounds hold on Euclidean space and on tori with ℓ ≥ D. For each j ≥ 1 and ζ > 0 there
are R₀, ε > 0. Take U > 0, R ≥ R₀, even L ≥ 4, L ≥ D R and j ≤ N. Cubes are closed and parallel
to the axes, with wraparound allowed on a torus. For projected states with j holes and
energy at most F_j + ε/R², with probability at least 1−ζ there exists a cube of side D R/2
containing all j holes. For Hubbard ground states with N−j electrons require also L^d ≤ ε U²/R².
Then no double occupation and such containment hold jointly with probability at least 1−ζ. -/
theorem theorem_1_5 (d : Dim) : SizeTheorem d := by
  sorry

end HubbardRegion.Paper
