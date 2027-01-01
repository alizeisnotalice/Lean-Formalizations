module
public import R604.ActualPolynomialCriticalSystem

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def polynomialAbsCoeffSum {n:ℕ}(P:MvPolynomial (Fin n) ℝ):ℝ:=
  ∑u∈P.support, |P.coeff u|

theorem polynomialAbsCoeffSum_nonneg {n:ℕ}(P:MvPolynomial (Fin n) ℝ):
    0≤polynomialAbsCoeffSum P:=Finset.sum_nonneg (fun u _=>abs_nonneg _)

theorem actual_wall_eval_box_bound {n L:ℕ}(P:MvPolynomial (Fin n) ℝ)
    (hP:P.totalDegree≤L)(R:ℝ)(hR:1≤R)(x:Ambient n)(hx:∀i,|x i|≤R):
    |saEval P x|≤polynomialAbsCoeffSum P*R^L:=by
  have hm:∀u∈P.support,|saEval (MvPolynomial.monomial u (P.coeff u)) x|≤|P.coeff u| * R^L:=by
    intro u hu
    unfold saEval
    rw [MvPolynomial.eval_monomial,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    change |∏j∈u.support,x j ^ u j|≤R^L
    rw [Finset.abs_prod]
    simp only [abs_pow]
    calc
      _≤∏j∈u.support,R^u j:=Finset.prod_le_prod₀ (fun j _=>by positivity)
        (fun j _=>pow_le_pow_left₀ (abs_nonneg _) (hx j) _)
      _=R^(u.sum (fun _ j=>j)):=Finset.prod_pow_eq_pow_sum _ _ _
      _≤R^L:=pow_le_pow_right₀ hR ((MvPolynomial.le_totalDegree hu).trans hP)
  calc
    |saEval P x|=|∑u∈P.support,saEval (MvPolynomial.monomial u (P.coeff u)) x|:=by
      unfold saEval
      rw [←map_sum,←P.as_sum]
    _≤∑u∈P.support,|saEval (MvPolynomial.monomial u (P.coeff u)) x|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑u∈P.support,|P.coeff u| * R^L:=Finset.sum_le_sum hm
    _=polynomialAbsCoeffSum P*R^L:=by unfold polynomialAbsCoeffSum;rw [Finset.sum_mul]

def criticalClosedBox (n:ℕ)(R:ℝ):Set (Ambient n):={x|∀i,|x i|≤R}
def criticalOpenBox (n:ℕ)(R:ℝ):Set (Ambient n):={x|∀i,|x i|<R}

theorem criticalClosedBox_compact (n:ℕ)(R:ℝ):
    IsCompact (criticalClosedBox n R):=by
  let E:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n=>ℝ)
  have H:IsCompact (Set.pi Set.univ (fun _ : Fin n=>Icc (-R) R)):=
    isCompact_univ_pi (fun _=>isCompact_Icc)
  have H':=H.image E.symm.continuous
  convert H' using 1
  ext x
  constructor
  · intro hx
    refine ⟨E x,?_,E.symm_apply_apply x⟩
    intro i _
    exact abs_le.mp (hx i)
  · rintro ⟨y,hy,rfl⟩
    intro i
    exact abs_le.mpr (hy i (Set.mem_univ _))

theorem criticalOpenBox_open (n:ℕ)(R:ℝ):IsOpen (criticalOpenBox n R):=by
  have H:criticalOpenBox n R=⋂i:Fin n,{x:Ambient n | |x i|<R}:=by ext x;simp [criticalOpenBox]
  rw [H]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt (ambientCoordCLM i).continuous.abs continuous_const)

theorem criticalOpenBox_subset (n:ℕ)(R:ℝ):criticalOpenBox n R⊆criticalClosedBox n R:=
  fun _ hx i=>(hx i).le

theorem pureEvenPenalty_nonneg {n:ℕ}(L:ℕ)(x:Ambient n):
    0≤∑i:Fin n,x i^(2*L+2):=by
  apply Finset.sum_nonneg
  intro i _
  exact Even.pow_nonneg ⟨L+1,by omega⟩ _

theorem critical_penalty_boundary_negative {n L:ℕ}(P:MvPolynomial (Fin n) ℝ)
    (hP:P.totalDegree≤L)(ε R:ℝ)(hε:0<ε)(hR:1≤R)
    (hDom:(polynomialAbsCoeffSum P)^2<ε*R^2)
    (x:Ambient n)(hx:x∈criticalClosedBox n R)(hbd:x∉criticalOpenBox n R):
    saEval (penalizedWallPolynomial P L ε) x<0:=by
  rw [penalizedWallPolynomial_eval]
  obtain ⟨i,hi⟩:=not_forall.mp hbd
  have hEq:|x i|=R:=le_antisymm (hx i) (le_of_not_gt hi)
  have h1:=actual_wall_eval_box_bound P hP R hR x hx
  have hCoeff:=polynomialAbsCoeffSum_nonneg P
  have hSq:(saEval P x)^2≤(polynomialAbsCoeffSum P)^2*R^(2*L):=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [←abs_pow,abs_of_nonneg (sq_nonneg _),mul_pow,←pow_mul,mul_comm L 2] at H
    exact H
  have hPow:x i^(2*L+2)=R^(2*L+2):=by
    rw [←hEq,←abs_pow]
    exact (abs_of_nonneg (Even.pow_nonneg ⟨L+1,by omega⟩ _)).symm
  have hSum:R^(2*L+2)≤∑j:Fin n,x j^(2*L+2):=by
    rw [←hPow]
    exact Finset.single_le_sum (f:=fun j:Fin n=>x j^(2*L+2))
      (fun j _=>Even.pow_nonneg ⟨L+1,by omega⟩ _) (Finset.mem_univ i)
  have hRpos:0<R:=lt_of_lt_of_le zero_lt_one hR
  have hlt:(polynomialAbsCoeffSum P)^2*R^(2*L)<ε*R^(2*L+2):=by
    rw [pow_add]
    calc
      _<(ε*R^2)*R^(2*L):=mul_lt_mul_of_pos_right hDom (pow_pos hRpos _)
      _=ε*(R^(2*L)*R^2):=by ring
  linarith [mul_le_mul_of_nonneg_left hSum hε.le]

theorem actualClosureComponent_mem {X:Type*}[TopologicalSpace X]{U:Set X}{x z:X}
    (hx:x∈U)(hzU:z∈U)(hz:z∈closure (connectedComponentIn U x)):
    z∈connectedComponentIn U x:=by
  rw [connectedComponentIn_eq_image hx] at hz ⊢
  have H:(⟨z,hzU⟩:U)∈closure (connectedComponent (⟨x,hx⟩:U)):=
    closure_subtype.mpr hz
  rw [isClosed_connectedComponent.closure_eq] at H
  exact ⟨⟨z,hzU⟩,H,rfl⟩

/-- Actual critical point in each selected open complement component when
the chosen coercive polynomial penalty preserves a positive witness and
is negative on the common outer box boundary. -/
theorem actual_wall_component_critical {n L:ℕ}(P:MvPolynomial (Fin n) ℝ)
    (hP:P.totalDegree≤L)(ε R:ℝ)(hε:0<ε)(hR:1≤R)
    (hDom:(polynomialAbsCoeffSum P)^2<ε*R^2)
    (x:Ambient n)(hx:saEval P x≠0)(hxBox:x∈criticalClosedBox n R)
    (hxPos:0<saEval (penalizedWallPolynomial P L ε) x):
    ∃y∈connectedComponentIn {z:Ambient n|saEval P z≠0} x,
      IsLocalMax (saEval (penalizedWallPolynomial P L ε)) y:=by
  let U: Set (Ambient n):={z|saEval P z≠0}
  let C:=connectedComponentIn U x
  let K:=criticalClosedBox n R∩closure C
  let f:=saEval (penalizedWallPolynomial P L ε)
  have hUOpen:IsOpen U:=isOpen_ne.preimage (saEval_continuous P)
  have hCOpen:IsOpen C:=hUOpen.connectedComponentIn
  have hK:IsCompact K:=(criticalClosedBox_compact n R).inter_right isClosed_closure
  have hxK:x∈K:=⟨hxBox,subset_closure (mem_connectedComponentIn hx)⟩
  obtain ⟨y,hy,hMax⟩:=hK.exists_isMaxOn ⟨x,hxK⟩ (saEval_continuous _).continuousOn
  have hPos:0<f y:=hxPos.trans_le (hMax hxK)
  have hyU:y∈U:=by
    intro h0
    change 0<saEval (penalizedWallPolynomial P L ε) y at hPos
    rw [penalizedWallPolynomial_eval,h0,zero_pow (by decide),zero_sub] at hPos
    exact (not_lt_of_ge (neg_nonpos.mpr (mul_nonneg hε.le (pureEvenPenalty_nonneg L y)))) hPos
  have hyC:y∈C:=actualClosureComponent_mem hx hyU hy.2
  have hyBox:y∈criticalOpenBox n R:=by
    by_contra H
    exact (not_lt_of_ge hPos.le) (critical_penalty_boundary_negative P hP ε R hε hR hDom y hy.1 H)
  have hOpen:IsOpen (criticalOpenBox n R∩C):=(criticalOpenBox_open n R).inter hCOpen
  have hNh:criticalOpenBox n R∩C∈𝓝 y:=hOpen.mem_nhds ⟨hyBox,hyC⟩
  refine ⟨y,hyC,?_⟩
  filter_upwards [hNh] with z hz
  exact hMax ⟨criticalOpenBox_subset n R hz.1,subset_closure hz.2⟩

end
end R604
