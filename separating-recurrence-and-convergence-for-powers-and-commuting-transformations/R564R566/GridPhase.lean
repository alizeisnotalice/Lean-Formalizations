module
public import R564R566.BlockGrid
public import R564R566.PeriodicLaw
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal BoundedContinuousFunction
open Finset Set MeasureTheory
namespace PTZ.R564R566

def circleCharacter (x:UnitAddCircle) : ℂ := (AddCircle.toCircle x:Circle)

theorem circleCharacter_norm (x:UnitAddCircle) : ‖circleCharacter x‖=1 := Circle.norm_coe _

theorem circleCharacter_add (x y:UnitAddCircle) : circleCharacter (x+y)=circleCharacter x*circleCharacter y := by
  simp [circleCharacter,AddCircle.toCircle_add]

theorem circleCharacter_continuous : Continuous circleCharacter := continuous_subtype_val.comp AddCircle.continuous_toCircle

def gridPattern {m b:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,0<b i) (A B:CircleBlockFunctions m)
    (x:ZMod (radixPos b P₀ (blockOffset m N))×ZMod (radixPos b P₀ (blockOffset m N))) : UnitAddCircle×UnitAddCircle :=
  (finiteGridA hP hb A x.1 x.2,finiteGridA hP hb B x.1 x.2)

def gridGoodSet {m b H:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,0<b i) :
    Finset (ZMod (radixPos b P₀ (blockOffset m N))×ZMod (radixPos b P₀ (blockOffset m N))) := by
  classical
  letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hb _).ne'⟩
  exact univ.filter (fun x=>finiteGridGood (H:=H) hP hb x.1 x.2)

theorem gridGoodSet_card {m b H:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,0<b i) :
    (gridGoodSet (H:=H) (m:=m) (N:=N) hP hb).card =
    (goodRadixSet (b:=b) (P₀:=P₀) (L:=blockOffset m N) H ×ˢ goodRadixSet (b:=b) (P₀:=P₀) (L:=blockOffset m N) H).card := by
  classical
  letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hb _).ne'⟩
  let equiv := (blockGridEquiv (L:=blockOffset m N) hP hb).prodCongr (blockGridEquiv (L:=blockOffset m N) hP hb)
  have he : gridGoodSet (H:=H) (m:=m) (N:=N) hP hb =
      (goodRadixSet (b:=b) (P₀:=P₀) (L:=blockOffset m N) H ×ˢ goodRadixSet (b:=b) (P₀:=P₀) (L:=blockOffset m N) H).map equiv.toEmbedding := by
    ext x
    rw [gridGoodSet,mem_filter,mem_map]
    constructor
    · intro hx
      refine ⟨equiv.symm x,?_,equiv.apply_symm_apply _⟩
      rw [mem_product]
      simpa [equiv,goodRadixSet,finiteGridGood] using hx.2
    · rintro ⟨y,hy,rfl⟩
      refine ⟨Finset.mem_univ _,?_⟩
      rw [mem_product] at hy
      simpa [equiv,goodRadixSet,finiteGridGood] using hy
  rw [he,card_map]

theorem gridGoodSet_mass {m b H:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,4*H i+1<b i) :
    let hpos:∀i,0<b i := fun i=>by have h:=hb i; omega
    1-(∑ i:Fin (blockOffset m N),(4*H i:ℝ)/b i) ≤
      ((gridGoodSet (m:=m) (H:=H) (N:=N) hP hpos).card:ℝ)/(radixPos b P₀ (blockOffset m N):ℝ)^2 := by
  dsimp only
  rw [gridGoodSet_card]
  exact radix_good_pair_mass hP hb

abbrev PhaseSymbolSpace := PlaneShiftSpace (UnitAddCircle×UnitAddCircle)

theorem phaseCircleNormal : (AddSubgroup.zmultiples (1:ℝ)).Normal := inferInstance

def phaseOrigin₀ (ω:PhaseSymbolSpace) : ℂ :=
  letI : (AddSubgroup.zmultiples (1:ℝ)).Normal := phaseCircleNormal
  circleCharacter (-(ω (0,0)).1-(ω (0,0)).2)

theorem phaseOrigin₀_literal (ω:PhaseSymbolSpace) :
    phaseOrigin₀ ω = circleCharacter (-(ω (0,0)).1-(ω (0,0)).2) := rfl

def phaseOrigin₁ (ω:PhaseSymbolSpace) : ℂ := circleCharacter (ω (0,0)).1

def phaseOrigin₂ (ω:PhaseSymbolSpace) : ℂ := circleCharacter (ω (0,0)).2

def phaseTestAt (n:ℤ) (ω:PhaseSymbolSpace) : ℂ := phaseOrigin₀ ω*phaseOrigin₁ (planeShift (n,0) ω)*phaseOrigin₂ (planeShift (0,n) ω)

theorem phaseTestAt_norm (n:ℤ) (ω:PhaseSymbolSpace) : ‖phaseTestAt n ω‖=1 := by
  simp [phaseTestAt,phaseOrigin₀,phaseOrigin₁,phaseOrigin₂,norm_mul,circleCharacter_norm]

theorem phaseTestAt_continuous (n:ℤ) : Continuous (phaseTestAt n) := by
  unfold phaseTestAt phaseOrigin₀ phaseOrigin₁ phaseOrigin₂ planeShift
  apply Continuous.mul
  · apply Continuous.mul
    · exact circleCharacter_continuous.comp (((continuous_apply _).fst.neg).sub ((continuous_apply _).snd))
    · exact circleCharacter_continuous.comp (continuous_apply _).fst
  · exact circleCharacter_continuous.comp (continuous_apply _).snd

def phaseTestBCF (n:ℤ) : PhaseSymbolSpace→ᵇℂ where
  toFun:=phaseTestAt n
  continuous_toFun:=phaseTestAt_continuous n
  map_bounded':=⟨2,fun x y=>by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans_eq (by rw [phaseTestAt_norm,phaseTestAt_norm]; norm_num)⟩

theorem phaseTest_periodic {M:ℕ} (α:ZMod M×ZMod M→UnitAddCircle×UnitAddCircle) (x y:ZMod M) (n:ℤ) :
    phaseTestAt n (periodicConfiguration α (x,y))=
      circleCharacter (-(α (x,y)).1-(α (x,y)).2)*circleCharacter (α (x+(n:ZMod M),y)).1*circleCharacter (α (x,y+(n:ZMod M))).2 := by
  simp [phaseTestAt,phaseOrigin₀,phaseOrigin₁,phaseOrigin₂,planeShift,periodicConfiguration]

set_option maxHeartbeats 1000000 in
theorem finiteGrid_phase_exact {m b:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,0<b i)
    (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (h:∀j,Fin (m j)→ℤ) (hh:∀j,h j∈S j) (x y:ZMod (radixPos b P₀ (blockOffset m N)))
    (hg:finiteGridGood (H:=universalDigitBound m S) hP hb x y) :
    phaseTestAt (blockPrefixCode m (radixPos b P₀) N h) (periodicConfiguration (gridPattern hP hb A B) (x,y)) =
      circleCharacter (blockPrefixLabel m q N h) := by
  rw [phaseTest_periodic]
  simp only [gridPattern]
  rw [←circleCharacter_add,←circleCharacter_add]
  apply congrArg circleCharacter
  have hcircuit := finite_grid_circuit hP hb S A B q hC h hh x y hg
  dsimp only at hcircuit
  rw [←hcircuit]
  abel

end PTZ.R564R566
