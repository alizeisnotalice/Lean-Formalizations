module
public import R532.ActualCFJLZLowDimSquare
public import R532.ActualCFJLZMeasureLower

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def BetaFrequencyTree.decouplingTree (T:BetaFrequencyTree):R532.Decoupling.CFJLZTree:=
  ⟨T.branching,T.branching_ge,T.depth⟩

def d32Key (T:BetaFrequencyTree)(i:R532.Decoupling.TubeIndex):ℕ:=
  (i.1+2*(T.Hnat:ℤ)).toNat

def d32Index (T:BetaFrequencyTree)(t:SelectionTubeIndex T):R532.Decoupling.TubeIndex:=
  ((t.1.val:ℤ)-2*(T.Hnat:ℤ),t.2)

def d32Valid (T:BetaFrequencyTree)(i:R532.Decoupling.TubeIndex):Prop:=
  0 ≤ i.1+2*(T.Hnat:ℤ)∧d32Key T i∈T.freqKeys

theorem d32Index_valid (T:BetaFrequencyTree)(t:SelectionTubeIndex T):d32Valid T (d32Index T t):=by
  unfold d32Valid d32Index d32Key
  dsimp only
  have H:((t.1.val:ℤ)-2*(T.Hnat:ℤ))+2*(T.Hnat:ℤ)=(t.1.val:ℤ):=by ring
  rw [H]
  exact ⟨Int.natCast_nonneg _,by simpa using t.1.property⟩

theorem d32Index_key (T:BetaFrequencyTree)(t:SelectionTubeIndex T):
    d32Key T (d32Index T t)=t.1.val:=by
  unfold d32Key d32Index
  simp

theorem d32Index_injective (T:BetaFrequencyTree):Function.Injective (d32Index T):=by
  intro t u h
  apply Prod.ext
  · apply Subtype.ext
    have H:=congrArg (d32Key T) h
    simpa only [d32Index_key] using H
  · exact congrArg (fun a:R532.Decoupling.TubeIndex=>a.2) h

theorem d32Valid_inverse (T:BetaFrequencyTree)(i:R532.Decoupling.TubeIndex)(hi:d32Valid T i):
    d32Index T (⟨d32Key T i,hi.2⟩,i.2)=i:=by
  apply Prod.ext
  · unfold d32Index d32Key
    dsimp only
    rw [Int.toNat_of_nonneg hi.1]
    ring
  · rfl

theorem d32Freq_eq (T:BetaFrequencyTree)(i:R532.Decoupling.TubeIndex)(hi:d32Valid T i):
    R532.Decoupling.literalTubeFreq T.decouplingTree i=T.freq (d32Key T i):=by
  unfold R532.Decoupling.literalTubeFreq BetaFrequencyTree.freq
  change (i.1:ℝ)/T.H= -2+((d32Key T i:ℕ):ℝ)/T.H
  have hInt:((d32Key T i:ℕ):ℤ)=i.1+2*(T.Hnat:ℤ):=Int.toNat_of_nonneg hi.1
  have hCast:((d32Key T i:ℕ):ℝ)=(i.1:ℝ)+2*T.H:=by
    rw [←T.Hnat_cast]
    exact_mod_cast hInt
  rw [hCast]
  field_simp [T.H_pos.ne']
  <;> ring

theorem d32MeasureGrowth (μ:Measure Plane)[IsFiniteMeasure μ]
    (hMu:∀x s,1≤s→μ.real (closedSquare x s)≤s):
    ∀y:R532.Decoupling.Plane,∀r:ℝ,1≤r→
      (Measure.map R532.Decoupling.planeChart.symm μ) (Metric.closedBall y r)≤
        2*ENNReal.ofReal r:=by
  intro y r hr
  have hpre:R532.Decoupling.planeChart.symm ⁻¹' Metric.closedBall y r⊆closedSquare (y 0-r,y 1-r) (2*r):=by
    intro z hz
    change R532.Decoupling.planeChart.symm z∈Metric.closedBall y r at hz
    have hN:‖R532.Decoupling.planeChart.symm z-y‖≤r:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have h0:=PiLp.norm_apply_le (p:=2) (R532.Decoupling.planeChart.symm z-y) (0:Fin 2)
    have h1:=PiLp.norm_apply_le (p:=2) (R532.Decoupling.planeChart.symm z-y) (1:Fin 2)
    simp only [PiLp.sub_apply,R532.Decoupling.planeChart_symm_apply,R532.Decoupling.planePair_zero,R532.Decoupling.planePair_one,Real.norm_eq_abs] at h0 h1
    have hA:=abs_le.mp (h0.trans hN)
    have hB:=abs_le.mp (h1.trans hN)
    change (y 0-r≤z.1∧z.1≤y 0-r+2*r)∧(y 1-r≤z.2∧z.2≤y 1-r+2*r)
    constructor <;> constructor <;> linarith
  rw [Measure.map_apply R532.Decoupling.planeChart.symm.measurable measurableSet_closedBall]
  have hM:=hMu (y 0-r,y 1-r) (2*r) (by linarith)
  calc
    _≤μ (closedSquare (y 0-r,y 1-r) (2*r)):=measure_mono hpre
    _=ENNReal.ofReal (μ.real (closedSquare (y 0-r,y 1-r) (2*r))):=by rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _≤ENNReal.ofReal (2*r):=ENNReal.ofReal_le_ofReal hM
    _=_:=by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]; norm_num

end R532.CFJLZSelection
