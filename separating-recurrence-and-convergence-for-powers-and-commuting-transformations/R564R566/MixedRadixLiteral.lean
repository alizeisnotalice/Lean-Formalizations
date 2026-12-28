module
public import R564R566.MixedRadixEmbedding
@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PTZ.R564R566

def planeProbabilityAction {K:Type*} [MeasurableSpace K] (ν:ProbabilityMeasure (PlaneShiftSpace K))
    (hInv:∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure (PlaneShiftSpace K)) ν) :
    ProbabilityAction (ℤ×ℤ) (PlaneShiftSpace K) ν where
  shift:=planeShift
  shift_zero:=planeShift_zero
  shift_add:=planeShift_add
  preserving:=hInv

theorem prescribed_radix_gap (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (b:ℕ→ℕ) (P₀:ℕ)
    (hP:0<P₀) (hb:∀i,4*universalDigitBound m S i+1<b i)
    (N M:ℕ) (h g:∀j,Fin (m j)→ℤ) (hh:allowedBlockPrefix m S N h) (hg:allowedBlockPrefix m S M g)
    (j:ℕ) (i:Fin (m j)) (hgt:g j i<h j i)
    (hAbove:∀k (l:Fin (m k)),blockIndex m j i<blockIndex m k l→h k l=g k l)
    (D L:ℕ) (hL:L≤blockIndex m j i) (hGap:2*D≤radixPos b P₀ L) :
    (D:ℤ)<blockPrefixCode m (radixPos b P₀) N h-blockPrefixCode m (radixPos b P₀) M g := by
  have hpos:∀i,0<b i := fun i=>by have h:=hb i; omega
  have H := block_prefix_highest_order m S b P₀ hP hb N M h g hh hg j i hgt hAbove
  have h1 : 2*D≤radixPos b P₀ (blockIndex m j i) := hGap.trans (radixPos_mono hpos hL)
  have h2 : (2:ℤ)*(D:ℤ)≤radixPos b P₀ (blockIndex m j i) := by exact_mod_cast h1
  omega

end PTZ.R564R566
