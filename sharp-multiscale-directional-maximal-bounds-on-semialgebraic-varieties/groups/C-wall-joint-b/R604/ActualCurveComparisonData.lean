module
public import R604.PublicPaperVocabulary
public import R604.ActualSmoothMaximal
public import R604.ActualChainExact

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: curvePatternCount

def curvePatternEquiv (s m:ℕ):Fin (curvePatternCount s m)≃(Fin s→Fin m→Bool):=
  (Fintype.equivFinOfCardEq (by simp [curvePatternCount,Fintype.card_fun])).symm

-- Source declaration relocated unchanged to PublicPaperVocabulary: curveFlatCount

def curveFlatEquiv (s m:ℕ):Fin (curveFlatCount s m)≃(Fin (curvePatternCount s m)×(Fin s×Fin m)):=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

def curveEndpointPattern (s m:ℕ) (u v:ℝ) (σ:Fin (curvePatternCount s m)) (i:Fin s) (j:ℕ):ℝ:=
  if h:j<m then if curvePatternEquiv s m σ i ⟨j,h⟩ then v else u else u

def curveBlockEmbed {s m:ℕ} (σ:Fin (curvePatternCount s m)) (i:Fin s):Fin m↪Fin (curveFlatCount s m) where
  toFun j:=(curveFlatEquiv s m).symm (σ,i,j)
  inj' :=by
    intro x y h
    have H: (σ,i,x)=(σ,i,y):=(curveFlatEquiv s m).symm.injective h
    exact congrArg (fun y:Fin (curvePatternCount s m)×(Fin s×Fin m)=>y.2.2) H

def curveComparisonI (s m:ℕ) (σ:Fin (curvePatternCount s m)) (i:Fin s):Finset (Fin (curveFlatCount s m)):=
  Finset.univ.map (curveBlockEmbed σ i)

def curveComparisonJ (s m:ℕ) (j:Fin (curveFlatCount s m)):Fin (curvePatternCount s m):=
  (curveFlatEquiv s m j).1

theorem curveComparison_part (s m:ℕ) (σ:Fin (curvePatternCount s m)) (i:Fin s)
    (j:Fin (curveFlatCount s m)) (hj:j∈curveComparisonI s m σ i):
    curveComparisonJ s m j=σ:=by
  obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp hj
  simp [curveComparisonJ,curveBlockEmbed]

def curveComparisonVectors {n s m:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (u v:ℝ)
    (j:Fin (curveFlatCount s m)):Ambient n:=
  let p:=curveFlatEquiv s m j
  chainExtended (D p.2.1) p.2.2.val (curveEndpointPattern s m u v p.1 p.2.1 p.2.2.val)

def curveComparisonCoeffs {n s m:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (u v t:ℝ)
    (r:Fin s→ℝ) (j:Fin (curveFlatCount s m)):ℝ:=
  let p:=curveFlatEquiv s m j
  if p.2.2.val≤(D p.2.1).b then
    r p.2.1*chainCoefficient (D p.2.1) (curveEndpointPattern s m u v p.1 p.2.1) p.2.2.val 0 t
  else 0

theorem curveComparison_expansion {n s m:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (hac:a<c)
    (hm:∀i,(D i).b<m) (u v t:ℝ) (r:Fin s→ℝ) (σ:Fin (curvePatternCount s m)) (i:Fin s):
    r i • chainExtended (D i) 0 t=
    ∑j∈curveComparisonI s m σ i,curveComparisonCoeffs D u v t r j • curveComparisonVectors D u v j:=by
  let e:=curveEndpointPattern s m u v σ i
  have H:=chainEndpoint_expansion (D i) hac e (D i).b 0 (by omega) t
  simp only [Nat.zero_add] at H
  rw [H,Finset.smul_sum]
  unfold curveComparisonI
  rw [Finset.sum_map]
  have hEq:∀j:Fin m,curveComparisonCoeffs D u v t r ((curveBlockEmbed σ i) j) •
      curveComparisonVectors D u v ((curveBlockEmbed σ i) j)=
      if j.val≤(D i).b then r i • (chainCoefficient (D i) e j.val 0 t • chainExtended (D i) j.val (e j.val)) else 0:=by
    intro j
    simp only [curveComparisonCoeffs,curveComparisonVectors,curveBlockEmbed,Function.Embedding.coeFn_mk,Equiv.apply_symm_apply]
    split <;> simp [e,smul_smul]
  simp_rw [hEq]
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>if j≤(D i).b then r i • (chainCoefficient (D i) e j 0 t • chainExtended (D i) j (e j)) else 0)]
  symm
  rw [←Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _=>rfl)
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor <;> intro h <;> have := hm i <;> omega

theorem chainCoefficient_endpoint_congr {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (e e':ℕ→ℝ) (d j:ℕ) (H:∀k, j≤k→k<j+d→e k=e' k) (t:ℝ):
    chainCoefficient D e d j t=chainCoefficient D e' d j t:=by
  induction d generalizing j t with
  | zero=>rfl
  | succ d ih=>
    rw [chainCoefficient,chainCoefficient,H j (le_refl _) (by omega)]
    congr 1
    funext u
    rw [ih (j+1) (fun k hk hk' =>H k (by omega) (by omega)) u]

end
end R604
