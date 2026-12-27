-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Error

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Relocate
open Discrete Orbital
open scoped Matrix ComplexOrder
variable {V W : Type} [DecidableEq W] {K : Kernel V}

structure Chart (V W : Type) where
  place : V → W
  back : W → V
  inverse : Function.LeftInverse back place

variable (c : Chart V W)

def move (K : Kernel V) : Kernel W where
  sites := K.sites.image c.place
  P w := if c.place (c.back w) = w then K.P (c.back w) else 0
  Γ w u := if c.place (c.back w) = w ∧ c.place (c.back u) = u then
    K.Γ (c.back w) (c.back u) else 0

lemma move_P (K : Kernel V) (x : V) :
    (move c K).P (c.place x) = K.P x := by simp [move,c.inverse x]

lemma move_Γ (K : Kernel V) (x y : V) :
    (move c K).Γ (c.place x) (c.place y) = K.Γ x y := by simp [move,c.inverse x,c.inverse y]

lemma move_count (K : Kernel V) : particleCount (move c K) = particleCount K := by
  rw [particleCount,show (move c K).sites = K.sites.image c.place by rfl,
    Finset.sum_image c.inverse.injective.injOn]
  simp only [move_Γ,particleCount]

lemma move_card (K : Kernel V) : (move c K).sites.card = K.sites.card :=
  Finset.card_image_of_injective _ c.inverse.injective

def original (K : Kernel V) (x : ↥(move c K).sites) : ↥K.sites :=
  ⟨c.back x.val,by
    obtain ⟨y,hy,hye⟩ := Finset.mem_image.mp x.property
    rw [← hye,c.inverse]
    exact hy⟩

lemma original_val (x : ↥(move c K).sites) : c.place (original c K x).val = x.val := by
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp x.property
  change c.place (c.back x.val) = _
  rw [← he,c.inverse]

lemma original_inj : Function.Injective (original c K) := by
  intro x y he
  apply Subtype.ext
  rw [← original_val c x,← original_val c y,he]

theorem admissible_move (hk : AdmissibleKernel K) : AdmissibleKernel (move c K) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    rw [move_P]
    exact hk.1 _ hx
  · intro w hw
    by_cases he : c.place (c.back w) = w
    · have hn : c.back w ∉ K.sites := fun h => hw (Finset.mem_image.mpr ⟨_,h,he⟩)
      obtain ⟨hp,hg⟩ := hk.2.1 _ hn
      exact ⟨by simp [move,hp],fun y => by simp [move,(hg (c.back y)).1,(hg (c.back y)).2]⟩
    simp [move,he]
  let F : ↥(move c K).sites × Fin 2 → ↥K.sites × Fin 2 := fun x => (original c K x.1,x.2)
  have he : restricted (move c K) = (restricted K).submatrix F F := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change (move c K).Γ x.val y.val a b = K.Γ (original c K x).val (original c K y).val a b
    rw [← original_val c x,← original_val c y,move_Γ]
  have hp : fibreMatrix (move c K) = (fibreMatrix K).submatrix F F := by
    ext ⟨x,a⟩ ⟨y,b⟩
    simp only [fibreMatrix,Matrix.of_apply,Matrix.submatrix_apply,F,(original_inj c).eq_iff]
    rw [← original_val c x,move_P]
  have hs : (restricted K).PosSemidef ∧ (fibreMatrix K - restricted K).PosSemidef := hk.2.2
  change (restricted (move c K)).PosSemidef ∧
    (fibreMatrix (move c K) - restricted (move c K)).PosSemidef
  rw [he,hp]
  exact ⟨hs.1.submatrix F,hs.2.submatrix F⟩

end Relocate
end HubbardRegion
