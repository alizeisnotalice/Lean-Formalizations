module
public import R564R566.GridHexEvent
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal BoundedContinuousFunction
open Finset Set MeasureTheory
namespace PTZ.R564R566

abbrev EventSymbolSpace := PlaneShiftSpace Bool

def boolValue (b:Bool) : ℝ := if b then 1 else 0

theorem boolValue_continuous : Continuous boolValue := continuous_of_discreteTopology

def originEvent : Set EventSymbolSpace := {ω|ω (0,0)=true}

def cornerEvent (n:ℤ) : Set EventSymbolSpace := {ω|ω (0,0)=true ∧ ω (n,0)=true ∧ ω (0,n)=true}

def cornerTest (n:ℤ) (ω:EventSymbolSpace) : ℝ := boolValue (ω (0,0))*boolValue (ω (n,0))*boolValue (ω (0,n))

theorem cornerTest_continuous (n:ℤ) : Continuous (cornerTest n) :=
  ((boolValue_continuous.comp (continuous_apply _)).mul (boolValue_continuous.comp (continuous_apply _))).mul (boolValue_continuous.comp (continuous_apply _))

theorem cornerTest_indicator (n:ℤ) (ω:EventSymbolSpace) : cornerTest n ω=eventIndicator (cornerEvent n) ω := by
  classical
  unfold cornerTest boolValue eventIndicator cornerEvent
  cases h₀:ω (0,0) <;> cases h₁:ω (n,0) <;> cases h₂:ω (0,n) <;> simp [h₀,h₁,h₂]

theorem cornerEvent_measurable (n:ℤ) : MeasurableSet (cornerEvent n) := by
  have he (z:ℤ×ℤ) : MeasurableSet {ω:EventSymbolSpace|ω z=true} := by
    have hm : Measurable (fun ω:EventSymbolSpace=>ω z) := measurable_pi_apply z
    exact hm (measurableSet_singleton true)
  exact (he (0,0)).inter ((he (n,0)).inter (he (0,n)))

theorem originEvent_eq : originEvent=cornerEvent 0 := by ext ω; simp [originEvent,cornerEvent]

theorem cornerTest_nonneg (n:ℤ) (ω:EventSymbolSpace) : 0≤cornerTest n ω := by rw [cornerTest_indicator]; exact eventIndicator_nonneg _ _

theorem cornerTest_le_one (n:ℤ) (ω:EventSymbolSpace) : cornerTest n ω≤1 := by rw [cornerTest_indicator]; exact eventIndicator_le_one _ _

def cornerTestBCF (n:ℤ) : EventSymbolSpace→ᵇℝ where
  toFun:=cornerTest n
  continuous_toFun:=cornerTest_continuous n
  map_bounded':=⟨1,fun x y=>by rw [Real.dist_eq,abs_le]; constructor <;> linarith [cornerTest_nonneg n x,cornerTest_nonneg n y,cornerTest_le_one n x,cornerTest_le_one n y]⟩

def boolPattern {I:Type*} (E:Finset I) (x:I) : Bool := by classical exact decide (x∈E)

theorem boolPattern_true {I:Type*} (E:Finset I) (x:I) : boolPattern E x=true ↔ x∈E := by simp [boolPattern]

theorem cornerTest_periodic {M:ℕ} (E:Finset (ZMod M×ZMod M)) (x y:ZMod M) (n:ℤ) :
    cornerTest n (periodicConfiguration (boolPattern E) (x,y))=
      if (x,y)∈E ∧ (x+(n:ZMod M),y)∈E ∧ (x,y+(n:ZMod M))∈E then 1 else 0 := by
  classical
  unfold cornerTest boolValue periodicConfiguration
  simp only [zero_add,Int.cast_zero,Prod.mk_zero_zero,add_zero,Prod.fst_add,Prod.snd_add,boolPattern_true]
  split_ifs <;> simp_all

theorem finiteGrid_corner_forbidden {m b:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hpos:∀i,0<b i)
    (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (h:∀j,Fin (m j)→ℤ) (hh:∀j,h j∈S j) (w:ℝ) (c:CirclePair)
    (x y:ZMod (radixPos b P₀ (blockOffset m N))) (hForbidden:3*w/2≤‖blockPrefixLabel m q N h‖) :
    letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hpos _).ne'⟩
    cornerTest (blockPrefixCode m (radixPos b P₀) N h) (periodicConfiguration (boolPattern
      (translatedGoodSet (gridGoodSet (H:=universalDigitBound m S) (m:=m) (N:=N) hP hpos) (gridPattern hP hpos A B) w c)) (x,y))=0 := by
  classical
  letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hpos _).ne'⟩
  rw [cornerTest_periodic]
  split_ifs with hE
  · have h0:= (mem_filter.mp hE.1).2
    have h1:= (mem_filter.mp hE.2.1).2
    have h2:= (mem_filter.mp hE.2.2).2
    have hg : finiteGridGood (H:=universalDigitBound m S) hP hpos x y := by
      have hg' := (mem_filter.mp hE.1).1
      unfold gridGoodSet at hg'
      exact (mem_filter.mp hg').2
    have hc:=finite_grid_circuit hP hpos S A B q hC h hh x y hg
    have hn0 := (centeredHexagon_membership w _ _).mp h0
    have hn1 := (centeredHexagon_membership w _ _).mp h1
    have hn2 := (centeredHexagon_membership w _ _).mp h2
    simp only [gridPattern] at hn0 hn1 hn2
    have he : blockPrefixLabel m q N h =
      (finiteGridA hP hpos A (x+(blockPrefixCode m (radixPos b P₀) N h:ZMod _)) y-c.1)+
      (finiteGridA hP hpos B x (y+(blockPrefixCode m (radixPos b P₀) N h:ZMod _))-c.2)-
      ((finiteGridA hP hpos A x y+finiteGridA hP hpos B x y)-(c.1+c.2)) := by
      rw [←hc]; abel
    rw [he] at hForbidden
    let a0 := finiteGridA hP hpos A (x+(blockPrefixCode m (radixPos b P₀) N h:ZMod _)) y-c.1
    let b0 := finiteGridA hP hpos B x (y+(blockPrefixCode m (radixPos b P₀) N h:ZMod _))-c.2
    let d0 := ((finiteGridA hP hpos A x y+finiteGridA hP hpos B x y)-(c.1+c.2))
    change 3*w/2≤‖a0+b0-d0‖ at hForbidden
    have hh : ‖a0+b0-d0‖≤‖a0‖+‖b0‖+‖d0‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have ha : ‖a0‖<w/2 := hn1.1
    have hb : ‖b0‖<w/2 := hn2.2.1
    have hd : ‖d0‖<w/2 := hn0.2.2
    exfalso
    linarith
  · rfl

end PTZ.R564R566
