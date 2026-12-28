module
public import Mathlib

/-! Independent manuscript statements under construction. This is not an accepted package. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace PTZ.R564R566

def elemSym {d : ℕ} {K : Type*} [CommRing K] (k : ℕ) (x : Fin d → K) : K :=
  ∑ U ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ i ∈ U, x i

def elemGrad {d : ℕ} {K : Type*} [CommRing K] (k : ℕ) (x : Fin d → K) (i : Fin d) : K :=
  ∑ U ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
    if i ∈ U then ∏ j ∈ U.erase i, x j else 0

def axis {d : ℕ} (i : Fin d) : Fin d → ℤ := fun j => if j = i then 1 else 0

def diagonal (d : ℕ) : Fin d → ℤ := fun _ => 1

def labelQ (p : ℕ) (x : Fin (2*p-2) → ℤ) : ZMod p :=
  elemSym p (fun i => (x i : ZMod p))

def labelGrad (p : ℕ) (x : Fin (2*p-2) → ℤ) (i : Fin (2*p-2)) : ZMod p :=
  elemGrad p (fun j => (x j : ZMod p)) i

def circularA (p : ℕ) [NeZero p] (x y : Fin (2*p-2) → ℤ) : UnitAddCircle :=
  ZMod.toAddCircle (labelQ p x)

def circularB (p : ℕ) [NeZero p] (x y : Fin (2*p-2) → ℤ) : UnitAddCircle :=
  -ZMod.toAddCircle (∑ i, labelGrad p x i * (y i : ZMod p))

end PTZ.R564R566
