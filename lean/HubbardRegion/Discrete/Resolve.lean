-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Spectral
public import HubbardRegion.Discrete.Choose

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

open Classical in
def fibreMatrix (K : Kernel V) : Matrix (↥K.sites × Fin 2) (↥K.sites × Fin 2) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then K.P x.1.val x.2 y.2 else 0

def restricted (K : Kernel V) : Matrix (↥K.sites × Fin 2) (↥K.sites × Fin 2) ℂ :=
  Matrix.of fun x y => K.Γ x.1.val y.1.val x.2 y.2

lemma fibre_mul (K : Kernel V) (v : ↥K.sites × Fin 2 → ℂ) (x : ↥K.sites) (a : Fin 2) :
    (fibreMatrix K *ᵥ v) (x,a) = (K.P x.val *ᵥ fun b => v (x,b)) a := by
  classical
  simp [fibreMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ite_mul]

lemma fibre_orthogonal (h : AdmissibleKernel K) :
    (fibreMatrix K).IsHermitian ∧ fibreMatrix K * fibreMatrix K = fibreMatrix K := by
  classical
  constructor
  · ext ⟨x,a⟩ ⟨y,b⟩
    by_cases hx : x = y
    · subst y
      simpa [fibreMatrix] using congrArg (fun Q : SpinMatrix => Q a b) (h.1 x x.2).1.eq
    simp [fibreMatrix,hx,Ne.symm hx]
  rw [Matrix.ext_iff_mulVec]
  intro v
  funext ⟨x,a⟩
  rw [← Matrix.mulVec_mulVec,fibre_mul]
  simp only [fibre_mul,Matrix.mulVec_mulVec,(h.1 x x.2).2.1]

open Classical in
def extend (K : Kernel V) (v : EuclideanSpace ℂ (↥K.sites × Fin 2)) (x : V) : Spinor :=
  if hx : x ∈ K.sites then WithLp.toLp 2 (fun a => v (⟨x,hx⟩,a)) else 0

theorem resolve (h : AdmissibleKernel K) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (u : Fin m → V → Spinor), Resolution K p u := by
  classical
  have ha : (restricted K).PosSemidef ∧ (fibreMatrix K - restricted K).PosSemidef := h.2.2
  obtain ⟨hh,hid⟩ := fibre_orthogonal h
  obtain ⟨n,q,v,hq,ho,hv,he⟩ := select_spectrum ha.1 ha.2 hh hid
  refine ⟨n,q,fun i => extend K (v i),hq,fun i x hx => by simp [extend,hx],?_,?_,?_⟩
  · intro i k
    rw [← ho, ← Finset.sum_coe_sort]
    simp [extend, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  · intro i x
    by_cases hx : x ∈ K.sites
    · funext a
      have h' := congrFun (hv i) (⟨x,hx⟩,a)
      rw [fibre_mul] at h'
      simpa only [extend,dite_eq_left hx,WithLp.ofLp_toLp] using h'
    simp [extend,hx]
  · intro x y a b
    by_cases hx : x ∈ K.sites
    · by_cases hy : y ∈ K.sites
      · simpa only [extend,dite_eq_left hx,dite_eq_left hy,WithLp.ofLp_toLp,restricted,Matrix.of_apply] using
          he (⟨x,hx⟩,a) (⟨y,hy⟩,b)
      simp [extend,hy,(h.2.1 y hy).2 x |>.2]
    simp [extend,hx,(h.2.1 x hx).2 y |>.1]

end Discrete

end HubbardRegion
