module
public import R604.ActualMarkerLinearLabelCount
public import R604.ActualSamplingGoodMonotone
public import R604.ActualSamplingDescent

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

structure MarkerComparisonExpansion (n s m:ℕ)(v:Fin s→Ambient n)(B:ℝ)(bad:Set (Ambient n)) where
  U:Fin s→Fin m→Ambient n
  A:Fin s→Fin m→ℝ
  expansion:∀i,v i=∑j:Fin m,A i j • U i j
  good:∀ξ:Ambient n,ξ∉bad→∀i j,|A i j*⟪ξ,U i j⟫_ℝ|≤B*|⟪ξ,v i⟫_ℝ|

def markerBlockEmbed {s m:ℕ}(i:Fin s):Fin m↪Fin (s*m) where
  toFun j:=finProdFinEquiv (i,j)
  inj' :=by intro j k h;exact congrArg Prod.snd (finProdFinEquiv.injective h)

def markerComparisonI (s m:ℕ)(i:Fin s):Finset (Fin (s*m)):=Finset.univ.map (markerBlockEmbed i)

/-- The exact single-alternative Fourier comparison family generated
by the actual marker expansions. All original independent rational
radius coordinates are retained and enter only as scalar multipliers;
the same w is used for every radius. -/
def actualMarkerComparisonFamily {α:Type*}{n s m:ℕ}{v:α→Fin s→Ambient n}{B:ℝ}(hB:1≤B)
    (bad:α→Set (Ambient n))(hBad:∀z,MeasurableSet (bad z))
    (F:∀z,MarkerComparisonExpansion n s m (v z) B (bad z)):
    ActualComparisonFamily n s (s*m) 1 α v where
  w z j:=(F z).U (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  I z σ i:=markerComparisonI s m i
  J z j:=0
  coeff z r j:=(r (finProdFinEquiv.symm j).1:ℝ)*(F z).A (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  B:=B
  hB:=hB
  bad:=bad
  bad_meas:=hBad
  part:=by intro z σ i j hj;exact Subsingleton.elim _ _
  expansion:=by
    intro z r σ i
    unfold markerComparisonI
    rw [Finset.sum_map,(F z).expansion i,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [markerBlockEmbed,smul_smul]
  good:=by
    intro z r
    filter_upwards [] with ξ hξ
    refine ⟨0,fun j hj=>?_⟩
    let i:Fin s:=(finProdFinEquiv.symm j).1
    let k:Fin m:=(finProdFinEquiv.symm j).2
    refine ⟨i,?_⟩
    change |((r i:ℝ)*(F z).A i k)*⟪ξ,(F z).U i k⟫_ℝ|≤B*|(r i:ℝ)*⟪ξ,v z i⟫_ℝ|
    rw [mul_assoc,abs_mul (r i:ℝ),abs_mul (r i:ℝ)]
    have H:=mul_le_mul_of_nonneg_left ((F z).good ξ hξ i k) (abs_nonneg (r i:ℝ))
    exact H.trans_eq (by ring)

end
end R604
