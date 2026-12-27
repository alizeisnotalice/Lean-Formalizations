module

public import R407.ActualFiniteBlock
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import R407.ActualCornerWitness
public import R407.ActualDisintegration
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.UniformSpace.Dini

/-! ## R407.ActualBlockTraceP -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 400000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (E:Set (RealMat d)) (hE:MeasurableSet E)
variable {I:Type*} [Fintype I] (ι:I↪Γ)

lemma actual_bicomm_sum_smul {J:Type*} (F:Finset J) (a:J→ℂ) (B:J→OrbitOp (Γ:=Γ) D)
    (hB:∀j∈F,B j∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    ∑j∈F,a j • B j∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  simp only [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Set.mem_centralizer_iff.mp (hB j hj) T hT]

lemma finiteBlockOp_mem (A:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι A∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  unfold finiteBlockOp
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  simp only [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Set.mem_centralizer_iff.mp (localizedMatrixUnit_mem D hD E hE (ι i) (ι j)) T hT]

lemma finiteBlockOp_diagonal (b:I→ℝ) :
    finiteBlockOp D hD E hE ι (Matrix.diagonal (fun i=>(b i:ℂ)))=
      ∑i:I,(b i:ℂ) • orbitCornerProj D hD E hE (ι i) := by
  unfold finiteBlockOp
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    rfl
  · intro j hj hji
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    exact zero_smul ℂ (localizedMatrixUnit D hD E hE (ι i) (ι j))
  · simp

lemma localizedTraceWeight_zero : localizedTraceWeight D hD (0:OrbitOp (Γ:=Γ) D)=0 := by
  simp [localizedTraceWeight]

lemma actual_trace_diagonal_sum (b:I→ℝ) (hb:∀i,0≤b i)
    (hED:E⊆D) (hEf:volume E<∞) :
    localizedTraceWeight D hD (finiteBlockOp D hD E hE ι (Matrix.diagonal (fun i=>(b i:ℂ)))) =
      (∑i:I,ENNReal.ofReal (b i))*volume E := by
  rw [finiteBlockOp_diagonal]
  rw [Finset.sum_mul]
  have hsum (F:Finset I):localizedTraceWeight D hD (∑i∈F,(b i:ℂ) • orbitCornerProj D hD E hE (ι i)) =
      ∑i∈F,ENNReal.ofReal (b i)*volume E := by
    let V:=fun i:I=>(b i:ℂ) • orbitCornerProj D hD E hE (ι i)
    have hMem (i:I):orbitCornerProj D hD E hE (ι i)∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      localizedMatrixUnit_mem D hD E hE (ι i) (ι i)
    have hPos (i:I):orbitNonnegative D (V i) := by
      intro v
      let P:=orbitCornerProj D hD E hE (ι i)
      have hP:=orbitCornerProj_projection D hD E hE (ι i)
      have hP2:star P*P=P:=by
        change star P*P=P
        rw [hP.2.star_eq]
        exact hP.1
      change 0≤Complex.re ⟪v,((b i:ℂ) • P) v⟫_ℂ
      rw [_root_.smul_apply,inner_smul_right,Complex.re_ofReal_mul,←hP2,actual_square_inner]
      exact mul_nonneg (hb i) (sq_nonneg _)
    have hPosSum(F:Finset I):orbitNonnegative D (∑i∈F,V i) := by
      intro x
      simp only [_root_.sum_apply,inner_sum,Complex.re_sum]
      exact Finset.sum_nonneg (fun i hi=>hPos i x)
    change localizedTraceWeight D hD (∑i∈F,V i)=_
    induction F using Finset.induction_on with
    | empty => simp [localizedTraceWeight_zero]
    | @insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      have hVi:V i∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
        apply Set.mem_centralizer_iff.mpr
        intro T hT
        unfold V
        rw [mul_smul_comm,smul_mul_assoc,Set.mem_centralizer_iff.mp (hMem i) T hT]
      rw [localizedTraceWeight_add D hD _ _ hVi
        (actual_bicomm_sum_smul D hD F (fun j=>(b j:ℂ)) (fun j=>orbitCornerProj D hD E hE (ι j)) (fun j _=>hMem j))
        (hPos i) (hPosSum F),ih]
      unfold V
      rw [actual_real_smul_trace D hD (b i) (hb i),localizedTraceWeight_corner D hD E hE hED hEf]
  exact hsum Finset.univ

/-- Functional calculus genuinely intertwines through the matrix unit
embedding, for arbitrary continuous real functions vanishing at zero. -/
lemma finiteBlockOp_cfc (A:Matrix I I ℂ) (hA:IsSelfAdjoint A) (f:ℝ→ℝ)
    (hf:Continuous f) (hf0:f 0=0) :
    finiteBlockOp D hD E hE ι (cfc f A)=cfc f (finiteBlockOp D hD E hE ι A) := by
  let φ:=finiteBlockHom D hD E hE ι
  let L:Matrix I I ℂ →ₗ[ℂ] OrbitOp (Γ:=Γ) D :=
    {toFun:=φ, map_add':=fun A B=>map_add φ A B, map_smul':=fun c A=>map_smul φ c A}
  have hφ:Continuous φ:=L.continuous_of_finiteDimensional
  have hφA:IsSelfAdjoint (φ A):=hA.map φ
  have hh:=φ.map_cfcₙ f A hf.continuousOn hf0 hφ hA hφA
  rw [cfcₙ_eq_cfc hf.continuousOn hf0,cfcₙ_eq_cfc hf.continuousOn hf0] at hh
  exact hh

include ρ hDX hU hdis in
/-- Genuine all-p trace of the p/2 functional calculus of the square of a
single finite spatial matrix block (unnormalized trace). This is an actual
operator equality, not just the abstract finite matrix formula. -/
theorem finiteBlock_actual_trace_pow (A:Matrix I I ℂ) {p:ℝ} (hp:0<p)
    (hED:E⊆D) (hEf:volume E<∞) :
    localizedTraceWeight D hD
      (cfc (fun t:ℝ=>t^(p/2)) (star (finiteBlockOp D hD E hE ι A)*finiteBlockOp D hD E hE ι A))
      = ENNReal.ofReal (∑i:I,Real.rpow
        ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i) (p/2))*volume E := by
  let φ:=finiteBlockHom D hD E hE ι
  let B:=star A*A
  have hB:Matrix.PosSemidef B:=Matrix.posSemidef_conjTranspose_mul_self A
  let U:Matrix I I ℂ:=hB.1.eigenvectorUnitary
  let b:I→ℝ:=fun i=>Real.rpow (hB.1.eigenvalues i) (p/2)
  let C:Matrix I I ℂ:=Matrix.diagonal (fun i=>(Real.sqrt (b i):ℂ))
  have hb(i:I):0≤b i:=Real.rpow_nonneg (hB.eigenvalues_nonneg i) _
  have hφB:finiteBlockOp D hD E hE ι B=star (finiteBlockOp D hD E hE ι A)*finiteBlockOp D hD E hE ι A := by
    unfold B
    rw [finiteBlockOp_mul,finiteBlockOp_star]
  rw [←hφB,←finiteBlockOp_cfc D hD E hE ι B (show IsSelfAdjoint B from hB.1) (fun t:ℝ=>t^(p/2))
    (Real.continuous_rpow_const (by positivity)) (Real.zero_rpow (by positivity))]
  rw [hB.1.cfc_eq]
  change localizedTraceWeight D hD (φ (U*Matrix.diagonal (fun i=>(b i:ℂ))*star U))=_
  have hCs:star C=C:=by
    unfold C
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext i
    simp
  have hC2:C*C=Matrix.diagonal (fun i=>(b i:ℂ)) := by
    unfold C
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (hb i)]
  have hUU:star U*U=1:=Unitary.star_mul_self_of_mem (SetLike.coe_mem hB.1.eigenvectorUnitary)
  let W:=φ (C*star U)
  have hW:W∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    finiteBlockOp_mem D hD E hE ι _
  have h1:star W*W=φ (U*Matrix.diagonal (fun i=>(b i:ℂ))*star U) := by
    unfold W
    rw [←map_star,←map_mul,StarMul.star_mul,star_star,hCs]
    congr 1
    rw [mul_assoc U C (C*star U),←mul_assoc C C (star U),hC2,←mul_assoc]
  have h2:W*star W=φ (Matrix.diagonal (fun i=>(b i:ℂ))) := by
    unfold W
    rw [←map_star,←map_mul,StarMul.star_mul,star_star,hCs]
    congr 1
    rw [mul_assoc C (star U) (U*C),←mul_assoc (star U) U C,hUU,one_mul,hC2]
  rw [←h1,localizedTraceWeight_tracial ρ D hD hDX hU hdis W hW,h2]
  change localizedTraceWeight D hD (finiteBlockOp D hD E hE ι (Matrix.diagonal (fun i=>(b i:ℂ))))=_
  rw [actual_trace_diagonal_sum D hD E hE ι b hb hED hEf,ENNReal.ofReal_sum_of_nonneg (fun i _=>hb i)]

end
end R407

end

/-! ## R407.ActualHermitianNorm -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
variable {I:Type*} [Fintype I]

/-- Ordinary finite real l^p norm, using actual scalar powers. -/
def finiteRealPNorm (p:ℝ) (x:I→ℝ) : ℝ := (∑i:I,|x i|^p)^(1/p)

lemma finiteRealPNorm_triangle {p:ℝ} (hp:1≤p) (x y:I→ℝ) :
    finiteRealPNorm p (x+y)≤finiteRealPNorm p x+finiteRealPNorm p y := by
  let q:=ENNReal.ofReal p
  have hp0:0<p:=lt_of_lt_of_le zero_lt_one hp
  have hq:q.toReal=p:=ENNReal.toReal_ofReal hp0.le
  letI:Fact (1≤q):=⟨by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hp⟩
  let X:lp (fun _ : I=>ℝ) q:=⟨x,memℓp_gen ((hasSum_fintype _).summable)⟩
  let Y:lp (fun _ : I=>ℝ) q:=⟨y,memℓp_gen ((hasSum_fintype _).summable)⟩
  have h : ‖X+Y‖≤‖X‖+‖Y‖:=norm_add_le _ _
  simp only [lp.norm_eq_tsum_rpow (by rw [hq];exact hp0),hq,tsum_fintype,Real.norm_eq_abs] at h
  exact h

/-- Scalar convexity/Jensen for signed data and stochastic weights. -/
lemma weighted_abs_rpow_le {p:ℝ}(hp:1≤p) (w x:I→ℝ)
    (hw:∀i,0≤w i) (ht:∑i:I,w i=1) :
    |∑i:I,w i*x i|^p≤∑i:I,w i*|x i|^p := by
  have hAbs:|∑i:I,w i*x i|≤∑i:I,w i*|x i| := by
    have hh:=Finset.abs_sum_le_sum_abs (fun i:I=>w i*x i) Finset.univ
    simpa only [abs_mul,abs_of_nonneg (hw _)] using hh
  apply (Real.rpow_le_rpow (abs_nonneg _) hAbs (zero_le_one.trans hp)).trans
  exact (convexOn_rpow hp).map_sum_le (fun i _=>hw i) ht (fun i _=>abs_nonneg (x i))

lemma unitary_weight_col (W:Matrix I I ℂ) (hW:star W*W=1) (i:I) :
    ∑j:I,Complex.normSq (W j i)=1 := by
  have hh:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i)) hW
  simp only [Matrix.mul_apply,Complex.re_sum,Matrix.one_apply_eq,Complex.one_re,Matrix.star_apply] at hh
  simpa [Complex.mul_re,Complex.normSq,Complex.star_def] using hh

lemma unitary_weight_row (W:Matrix I I ℂ) (hW:W*star W=1) (i:I) :
    ∑j:I,Complex.normSq (W i j)=1 := by
  have hh:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i)) hW
  simp only [Matrix.mul_apply,Complex.re_sum,Matrix.one_apply_eq,Complex.one_re,Matrix.star_apply] at hh
  simpa [Complex.mul_re,Complex.normSq,Complex.star_def] using hh

lemma diag_unitary_weight (W:Matrix I I ℂ) (x:I→ℝ) (i:I) :
    Complex.re ((star W*Matrix.diagonal (fun j=>(x j:ℂ))*W) i i)
      =∑j:I,Complex.normSq (W j i)*x j := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.mul_diagonal,Matrix.star_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq,Complex.star_def]
  ring

/-- Diagonal of any unitary conjugate obeys the spectral p-moment bound,
including negative eigenvalues. -/
theorem hermitian_diag_p_budget (H:Matrix I I ℂ) (hH:H.IsHermitian)
    (U:Matrix I I ℂ) (hU:star U*U=1) (hU':U*star U=1)
    {p:ℝ} (hp:1≤p) :
    (∑i:I,|Complex.re ((star U*H*U) i i)|^p)≤∑j:I,|hH.eigenvalues j|^p := by
  let V:Matrix I I ℂ:=hH.eigenvectorUnitary
  let W:=star V*U
  have hV:star V*V=1:=Unitary.star_mul_self_of_mem (SetLike.coe_mem hH.eigenvectorUnitary)
  have hV':V*star V=1:=Unitary.mul_star_self_of_mem (SetLike.coe_mem hH.eigenvectorUnitary)
  have hW:star W*W=1:=by unfold W;rw [StarMul.star_mul,star_star,mul_assoc (star U),
    ←mul_assoc V (star V) U,hV',one_mul,hU]
  have hW':W*star W=1:=by unfold W;rw [StarMul.star_mul,star_star,mul_assoc (star V),
    ←mul_assoc U (star U) V,hU',one_mul,hV]
  have hDiag:star U*H*U=star W*Matrix.diagonal (fun j=>(hH.eigenvalues j:ℂ))*W := by
    nth_rw 1 [hH.spectral_theorem]
    unfold W
    simp only [StarMul.star_mul,star_star,V,Unitary.conjStarAlgAut_apply,mul_assoc];rfl
  rw [hDiag]
  simp_rw [diag_unitary_weight]
  calc
    _≤∑i:I,∑j:I,Complex.normSq (W j i)*|hH.eigenvalues j|^p:=by
      apply Finset.sum_le_sum
      intro i hi
      exact weighted_abs_rpow_le hp (fun j=>Complex.normSq (W j i)) _ (fun j=>Complex.normSq_nonneg _) (unitary_weight_col W hW i)
    _=∑j:I,|hH.eigenvalues j|^p:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_mul,unitary_weight_row W hW',one_mul]

def hermitianPNorm (p:ℝ) (H:Matrix I I ℂ) (hH:H.IsHermitian) : ℝ :=
  finiteRealPNorm p hH.eigenvalues

theorem hermitianPNorm_triangle (A B:Matrix I I ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian)
    {p:ℝ} (hp:1≤p) :
    hermitianPNorm p (A+B) (hA.add hB)≤hermitianPNorm p A hA+hermitianPNorm p B hB := by
  let h:=hA.add hB
  let U:Matrix I I ℂ:=h.eigenvectorUnitary
  have hU:star U*U=1:=Unitary.star_mul_self_of_mem (SetLike.coe_mem h.eigenvectorUnitary)
  have hU':U*star U=1:=Unitary.mul_star_self_of_mem (SetLike.coe_mem h.eigenvectorUnitary)
  let x:I→ℝ:=fun i=>Complex.re ((star U*A*U) i i)
  let y:I→ℝ:=fun i=>Complex.re ((star U*B*U) i i)
  have hDiag:star U*(A+B)*U=Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ)) := by
    nth_rw 1 [h.spectral_theorem]
    change star U*(U*Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ))*star U)*U=_
    rw [←mul_assoc (star U),←mul_assoc (star U),hU,one_mul,mul_assoc,hU,mul_one]
  have hAdd:x+y=h.eigenvalues := by
    funext i
    have he:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i)) hDiag
    simp only [mul_add,add_mul,Matrix.add_apply,Complex.add_re,Matrix.diagonal_apply_eq,Complex.ofReal_re] at he
    exact he
  have hx:finiteRealPNorm p x≤hermitianPNorm p A hA:=by
    unfold finiteRealPNorm hermitianPNorm
    exact Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi=>Real.rpow_nonneg (abs_nonneg _) _))
      (hermitian_diag_p_budget A hA U hU hU' hp) (by positivity :0≤1/p)
  have hy:finiteRealPNorm p y≤hermitianPNorm p B hB:=by
    unfold finiteRealPNorm hermitianPNorm
    exact Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi=>Real.rpow_nonneg (abs_nonneg _) _))
      (hermitian_diag_p_budget B hB U hU hU' hp) (by positivity :0≤1/p)
  change finiteRealPNorm p h.eigenvalues≤_
  rw [←hAdd]
  exact (finiteRealPNorm_triangle hp x y).trans (add_le_add hx hy)

end
end R407

end

/-! ## R407.ActualSimpleSchur -/

@[expose] public section
namespace R407
open MeasureTheory Matrix Set
open scoped ENNReal ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma finiteSchatten_nonneg {I:Type*} [Fintype I] [DecidableEq I]
    (p:ℝ) (A:Matrix I I ℂ) : 0≤finiteSchatten p A := by
  unfold finiteSchatten
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _)) _

lemma finiteSchatten_zero {I:Type*} [Fintype I] [DecidableEq I]
    {p:ℝ} (hp:0<p) : finiteSchatten p (0:Matrix I I ℂ)=0 := by
  unfold finiteSchatten
  have hz (i:I) :
    ((Matrix.posSemidef_conjTranspose_mul_self (0:Matrix I I ℂ)).1.eigenvalues i)=0 := by
    rw [Matrix.IsHermitian.eigenvalues_eq]
    simp
  simp_rw [hz]
  have hz1 : Real.rpow 0 (p/2)=0 := Real.zero_rpow (by positivity)
  have hz2 : Real.rpow 0 (1/p)=0 := Real.zero_rpow (by positivity)
  rw [hz1,Finset.sum_const_zero,hz2]

section SimpleFields
variable {X I K:Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
variable [Fintype K] [DecidableEq K]
variable (μ:Measure X) (S:K→Set X) (A:K→Matrix I I ℂ)

def actualSimpleMatrix (x:X) : Matrix I I ℂ :=
  ∑ k, (S k).indicator (fun _=>A k) x

lemma simpleMatrix_on (hS:Pairwise (fun a b => Disjoint (S a) (S b))) (k:K) {x:X} (hx:x∈S k) :
    actualSimpleMatrix S A x=A k := by
  unfold actualSimpleMatrix
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hx _
  · intro j hj hjk
    exact Set.indicator_of_notMem (fun hxj=>(Set.disjoint_left.mp (hS hjk)) hxj hx) _
  · simp

lemma simpleMatrix_off {x:X} (hx:∀k,x∉S k) :
    actualSimpleMatrix S A x=0 := by
  unfold actualSimpleMatrix
  simp only [Set.indicator_of_notMem (hx _),Finset.sum_const_zero]

/-- The actual integral of the p-th power of the finite, genuinely
spectral Schatten norm on a simple matrix field. -/
theorem actualSimpleMatrix_integral {p:ℝ} (hp:0<p)
    (hS:Pairwise (fun a b => Disjoint (S a) (S b))) (hm:∀k,MeasurableSet (S k)) (hf:∀k,μ (S k)<∞) :
    (∫ x, (finiteSchatten p (actualSimpleMatrix S A x))^p ∂μ) =
      ∑ k, (μ (S k)).toReal * (finiteSchatten p (A k))^p := by
  have hfun : (fun x=> (finiteSchatten p (actualSimpleMatrix S A x))^p) =
      fun x=>∑k,(S k).indicator (fun _=>(finiteSchatten p (A k))^p) x := by
    funext x
    by_cases hx:∃k,x∈S k
    · obtain ⟨k,hk⟩:=hx
      rw [simpleMatrix_on S A hS k hk,Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem hk]
      · intro j hj hjk
        exact Set.indicator_of_notMem (fun hxj=>(Set.disjoint_left.mp (hS hjk)) hxj hk) _
      · simp
    · push_neg at hx
      rw [simpleMatrix_off S A hx,finiteSchatten_zero hp,Real.zero_rpow hp.ne']
      simp only [Set.indicator_of_notMem (hx _),Finset.sum_const_zero]
  rw [hfun,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_indicator (hm k),integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  · intro k hk
    rw [integrable_indicator_iff (hm k)]
    exact integrableOn_const (hs:=(hf k).ne)

def actualSimpleSchatten (p:ℝ) : ℝ :=
  (∫ x, (finiteSchatten p (actualSimpleMatrix S A x))^p ∂μ)^(1/p)

theorem actualSimpleSchatten_eq {p:ℝ} (hp:0<p) (hS:Pairwise (fun a b => Disjoint (S a) (S b)))
    (hm:∀k,MeasurableSet (S k)) (hf:∀k,μ (S k)<∞) :
    actualSimpleSchatten μ S A p=
      (∑k,(μ (S k)).toReal*(finiteSchatten p (A k))^p)^(1/p) := by
  unfold actualSimpleSchatten
  rw [actualSimpleMatrix_integral μ S A hp hS hm hf]

end SimpleFields

variable {Γ:Type*} [Group Γ]
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)

theorem simple_field_Schur_bound_iff {p C:ℝ} (hp:0<p) (hC:0≤C)
    (E:Set X) (hE:MeasurableSet E) (hEpos:0<μ E) (hEfin:μ E<∞)
    (m:Γ→ℂ) :
    (∀ (n l:ℕ) (ι:Fin n ↪ Γ) (M:Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
      finiteSchatten p (schurAmplify m ι M)≤C*finiteSchatten p M) ↔
    (∀ (n l N:ℕ) (ι:Fin n ↪ Γ) (S:Fin N→Set X)
       (M:Fin N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
       Pairwise (fun a b => Disjoint (S a) (S b)) → (∀k,MeasurableSet (S k)) →
       (∀k,μ (S k)<∞) →
       actualSimpleSchatten μ S (fun k=>schurAmplify m ι (M k)) p ≤
         C * actualSimpleSchatten μ S M p) := by
  constructor
  · intro H n l N ι S M hS hm hf
    rw [actualSimpleSchatten_eq μ S _ hp hS hm hf,actualSimpleSchatten_eq μ S _ hp hS hm hf]
    have hpow : ∑k,(μ (S k)).toReal*(finiteSchatten p (schurAmplify m ι (M k)))^p ≤
      C^p * ∑k,(μ (S k)).toReal*(finiteSchatten p (M k))^p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have h1 := Real.rpow_le_rpow (finiteSchatten_nonneg p _) (H n l ι (M k)) hp.le
      rw [Real.mul_rpow hC (finiteSchatten_nonneg p _)] at h1
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
    have hsum : 0≤∑k,(μ (S k)).toReal*(finiteSchatten p (M k))^p := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _)
    have h0 : 0≤∑k,(μ (S k)).toReal*(finiteSchatten p (schurAmplify m ι (M k)))^p := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _)
    have h2 := Real.rpow_le_rpow h0 hpow (by positivity : 0≤1/p)
    rw [Real.mul_rpow (Real.rpow_nonneg hC _) hsum,←Real.rpow_mul hC,
      show p*(1/p)=1 by field_simp,Real.rpow_one] at h2
    exact h2
  · intro H n l ι M
    let S:Fin 1→Set X:=fun _=>E
    let A:Fin 1→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ:=fun _=>M
    have hs : Pairwise (fun a b => Disjoint (S a) (S b)) := fun x y h=>False.elim (h (Subsingleton.elim x y))
    have hh := H n l 1 ι S A hs (fun _=>hE) (fun _=>hEfin)
    rw [actualSimpleSchatten_eq μ S _ hp hs (fun _=>hE) (fun _=>hEfin),
      actualSimpleSchatten_eq μ S _ hp hs (fun _=>hE) (fun _=>hEfin)] at hh
    simp only [Fin.sum_univ_one,S,A] at hh
    have hw:0<(μ E).toReal:=ENNReal.toReal_pos hEpos.ne' hEfin.ne
    rw [Real.mul_rpow hw.le (Real.rpow_nonneg (finiteSchatten_nonneg p _) _),
      Real.mul_rpow hw.le (Real.rpow_nonneg (finiteSchatten_nonneg p _) _),
      ←Real.rpow_mul (finiteSchatten_nonneg p _),←Real.rpow_mul (finiteSchatten_nonneg p _),
      show p*(1/p)=1 by field_simp,Real.rpow_one,Real.rpow_one,mul_left_comm C] at hh
    exact (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hw _)).mp hh

/-- All amplified finite simple-field norm bounds over any actual positive
Borel transversal are exactly the bounds on genuine finite Schatten matrices. -/
theorem simple_field_Schur_bound_on_domain {p C:ℝ} (hp:0<p) (hC:0≤C)
    [SigmaFinite μ] (D:Set X) (hD:MeasurableSet D) (hDpos:0<μ D)
    (m:Γ→ℂ) :
    (∀ (n l:ℕ) (ι:Fin n ↪ Γ) (M:Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
      finiteSchatten p (schurAmplify m ι M)≤C*finiteSchatten p M) ↔
    (∀ (n l N:ℕ) (ι:Fin n ↪ Γ) (S:Fin N→Set X)
       (M:Fin N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
       Pairwise (fun a b=>Disjoint (S a) (S b)) → (∀k,MeasurableSet (S k)) →
       (∀k,(μ.restrict D) (S k)<∞) →
       actualSimpleSchatten (μ.restrict D) S (fun k=>schurAmplify m ι (M k)) p ≤
         C * actualSimpleSchatten (μ.restrict D) S M p) := by
  obtain ⟨E,hE,hED,hEpos,hEfin⟩:=Measure.exists_subset_measure_lt_top hD hDpos
  have hμE : (μ.restrict D) E=μ E := by rw [Measure.restrict_apply hE,Set.inter_eq_left.mpr hED]
  exact simple_field_Schur_bound_iff (μ.restrict D) hp hC E hE (by rwa [hμE]) (by rwa [hμE]) m

end
end R407

end

/-! ## R407.ActualSchattenTriangle -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 350000
variable {I:Type*} [Fintype I]
local instance : DecidableEq (I⊕I) := Classical.decEq _
local instance matrixCStarAll {J:Type*} [Fintype J] : CStarAlgebra (Matrix J J ℂ) where

lemma matrix_trace_cfc (B:Matrix I I ℂ) (hB:B.IsHermitian) (f:ℝ→ℝ) :
    Matrix.trace (cfc f B)=∑i:I,(f (hB.eigenvalues i):ℂ) := by
  rw [hB.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  let U:Matrix I I ℂ:=hB.eigenvectorUnitary
  have hU:star U*U=1:=Unitary.star_mul_self_of_mem (SetLike.coe_mem hB.eigenvectorUnitary)
  change Matrix.trace (U*Matrix.diagonal (fun i=>(f (hB.eigenvalues i):ℂ))*star U)=_
  rw [Matrix.trace_mul_comm,←mul_assoc,hU,one_mul,Matrix.trace_diagonal]

/-- Arbitrary finite-dimensional spectral functions intertwine across an
actual matrix intertwiner, proved by common-spectrum Stone-Weierstrass. -/
theorem matrix_cfc_intertwine (A B C:Matrix I I ℂ)
    (hB:B.IsHermitian) (hC:C.IsHermitian) (hABC:A*B=C*A) (g:ℝ→ℝ) :
    A*cfc g B=cfc g C*A := by
  let S:=spectrum ℝ B∪spectrum ℝ C
  have hS:S.Finite:=(Matrix.finite_real_spectrum (A:=B)).union (Matrix.finite_real_spectrum (A:=C))
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp hS.isCompact
  let hBS:spectrum ℝ B⊆S:=subset_union_left
  let hCS:spectrum ℝ C⊆S:=subset_union_right
  let φ:=cfcHomSuperset (show IsSelfAdjoint B from hB) hBS
  let ψ:=cfcHomSuperset (show IsSelfAdjoint C from hC) hCS
  let P:C(S,ℝ)→Prop:=fun f=>A*φ f=ψ f*A
  have hClosed:IsClosed {f:C(S,ℝ)|P f}:=by
    change IsClosed {f:C(S,ℝ)|A*φ f=ψ f*A}
    exact isClosed_eq (continuous_const.mul (cfcHomSuperset_continuous _ hBS))
      ((cfcHomSuperset_continuous _ hCS).mul continuous_const)
  have hAll(f:C(S,ℝ)):P f := by
    refine ContinuousMap.induction_on_of_compact (p:=P) ?_ ?_ ?_ ?_ ?_ ?_ f
    · intro r
      have he:ContinuousMap.const S r=algebraMap ℝ C(S,ℝ) r:=rfl
      change A*φ (ContinuousMap.const S r)=ψ (ContinuousMap.const S r)*A
      rw [he,AlgHomClass.commutes,AlgHomClass.commutes]
      exact (Algebra.commutes r A).symm
    · change A*φ ((ContinuousMap.id ℝ).restrict S)=ψ ((ContinuousMap.id ℝ).restrict S)*A
      rw [show φ ((ContinuousMap.id ℝ).restrict S)=B from cfcHomSuperset_id _ hBS,
        show ψ ((ContinuousMap.id ℝ).restrict S)=C from cfcHomSuperset_id _ hCS]
      exact hABC
    · change A*φ (star ((ContinuousMap.id ℝ).restrict S))=ψ (star ((ContinuousMap.id ℝ).restrict S))*A
      rw [map_star,map_star,show φ ((ContinuousMap.id ℝ).restrict S)=B from cfcHomSuperset_id _ hBS,
        show ψ ((ContinuousMap.id ℝ).restrict S)=C from cfcHomSuperset_id _ hCS]
      rw [show star B=B from hB,show star C=C from hC]
      exact hABC
    · intro f h hf hh
      change A*φ (f+h)=ψ (f+h)*A
      change A*φ f=ψ f*A at hf
      change A*φ h=ψ h*A at hh
      rw [map_add,map_add,mul_add,add_mul,hf,hh]
    · intro f h hf hh
      change A*φ (f*h)=ψ (f*h)*A
      change A*φ f=ψ f*A at hf
      change A*φ h=ψ h*A at hh
      rw [map_mul,map_mul,←mul_assoc,hf,mul_assoc,hh,←mul_assoc]
    · intro f hf
      exact hClosed.mem_of_frequently_of_tendsto hf tendsto_id
  let G:C(S,ℝ):=⟨_,(hS.continuousOn g).restrict⟩
  have hφ:φ G=cfc g B:=by rw [cfc_apply g B _ (hS.continuousOn g |>.mono hBS)];rfl
  have hψ:ψ G=cfc g C:=by rw [cfc_apply g C _ (hS.continuousOn g |>.mono hCS)];rfl
  have hh:=hAll G
  change A*φ G=ψ G*A at hh
  rwa [hφ,hψ] at hh

/-- Trace equality of arbitrary zero-preserving functions of A* A and AA*.
Uses exact finite real spectra and intertwiners, not a claimed SVD theorem. -/
theorem matrix_trace_cfc_squares (A:Matrix I I ℂ) (f:ℝ→ℝ) (hf:f 0=0) :
    Matrix.trace (cfc f (star A*A))=Matrix.trace (cfc f (A*star A)) := by
  let B:=star A*A
  let C:=A*star A
  let hB:Matrix.IsHermitian B:=IsSelfAdjoint.star_mul_self A
  let hC:Matrix.IsHermitian C:=IsSelfAdjoint.mul_star_self A
  let g:ℝ→ℝ:=fun t=>f t/t
  have hABC:A*B=C*A:=by simp [B,C,mul_assoc]
  have hInt:=matrix_cfc_intertwine A B C hB hC hABC g
  have heq (t:ℝ):f t=t*g t := by
    unfold g
    by_cases h:t=0
    · simp [h,hf]
    · field_simp
  have hb:cfc f B=B*cfc g B := by
    calc
      _=cfc (fun x=>x*g x) B:=by apply cfc_congr;exact fun t _=>heq t
      _=cfc (fun x:ℝ=>x) B*cfc g B:=by
        exact cfc_mul (fun x:ℝ=>x) g B continuous_id.continuousOn ((Matrix.finite_real_spectrum (A:=B)).continuousOn g)
      _=_:=by rw [cfc_id' ℝ B (show IsSelfAdjoint B from hB)]
  have hc:cfc f C=C*cfc g C := by
    calc
      _=cfc (fun x=>x*g x) C:=by apply cfc_congr;exact fun t _=>heq t
      _=cfc (fun x:ℝ=>x) C*cfc g C:=by
        exact cfc_mul (fun x:ℝ=>x) g C continuous_id.continuousOn ((Matrix.finite_real_spectrum (A:=C)).continuousOn g)
      _=_:=by rw [cfc_id' ℝ C (show IsSelfAdjoint C from hC)]
  change Matrix.trace (cfc f B)=Matrix.trace (cfc f C)
  rw [hb,hc]
  calc
    _=Matrix.trace (star A*(A*cfc g B)):=by simp only [B,mul_assoc]
    _=Matrix.trace (star A*(cfc g C*A)):=by rw [hInt]
    _=Matrix.trace ((star A*cfc g C)*A):=by rw [mul_assoc]
    _=Matrix.trace (A*(star A*cfc g C)):=Matrix.trace_mul_comm _ _
    _=Matrix.trace (C*cfc g C):=by simp only [C,mul_assoc]

def pairBlockHom : (Matrix I I ℂ×Matrix I I ℂ)→⋆ₐ[ℂ] Matrix (I⊕I) (I⊕I) ℂ where
  toFun A:=Matrix.fromBlocks A.1 0 0 A.2
  map_one':=by ext i j;rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.fromBlocks,Matrix.one_apply]
  map_mul':=by intro A B;rw [Matrix.fromBlocks_multiply];simp
  map_zero':=Matrix.fromBlocks_zero
  map_add':=by intro A B;rw [Matrix.fromBlocks_add];simp
  commutes':=by intro r;ext i j;rcases i with i|i <;> rcases j with j|j <;> simp [Algebra.algebraMap_eq_smul_one,Matrix.fromBlocks,Matrix.one_apply]
  map_star':=by intro A;rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose];simp [Matrix.star_eq_conjTranspose]

lemma pairBlock_cfc (B C:Matrix I I ℂ) (hB:IsSelfAdjoint B) (hC:IsSelfAdjoint C)
    (f:ℝ→ℝ) (hf:Continuous f) :
    cfc f (Matrix.fromBlocks B 0 0 C)=Matrix.fromBlocks (cfc f B) 0 0 (cfc f C) := by
  let φ:=(pairBlockHom (I:=I))
  let L:(Matrix I I ℂ×Matrix I I ℂ)→ₗ[ℂ]Matrix (I⊕I) (I⊕I) ℂ:=φ.toAlgHom.toLinearMap
  have hφ:Continuous φ:=L.continuous_of_finiteDimensional
  have hBC:IsSelfAdjoint (B,C):=Prod.ext hB.star_eq hC.star_eq
  have hφBC:=hBC.map φ
  have he:=φ.map_cfc f (B,C) hf.continuousOn hφ hBC hφBC
  rw [cfc_map_prod (S:=ℂ) f B C hf.continuousOn hBC hB hC] at he
  change Matrix.fromBlocks (cfc f B) 0 0 (cfc f C)=cfc f (Matrix.fromBlocks B 0 0 C) at he
  exact he.symm

lemma trace_pairBlock (B C:Matrix I I ℂ) :
    Matrix.trace (Matrix.fromBlocks B 0 0 C)=Matrix.trace B+Matrix.trace C := by
  unfold Matrix.trace
  rw [Fintype.sum_sum_type]
  simp [Matrix.fromBlocks]

def hermitianDilation (A:Matrix I I ℂ) : Matrix (I⊕I) (I⊕I) ℂ :=
  Matrix.fromBlocks 0 A (star A) 0

lemma hermitianDilation_self (A:Matrix I I ℂ) : (hermitianDilation A).IsHermitian := by
  unfold hermitianDilation
  change star (Matrix.fromBlocks 0 A (star A) 0)=_
  rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose]
  simp [←Matrix.star_eq_conjTranspose]

lemma hermitianDilation_add (A B:Matrix I I ℂ) :
    hermitianDilation (A+B)=hermitianDilation A+hermitianDilation B := by
  unfold hermitianDilation
  rw [Matrix.fromBlocks_add,star_add]
  simp

lemma hermitianDilation_square (A:Matrix I I ℂ) :
    (hermitianDilation A)^2=Matrix.fromBlocks (A*star A) 0 0 (star A*A) := by
  rw [pow_two]
  unfold hermitianDilation
  rw [Matrix.fromBlocks_multiply]
  simp

/-- Hermitian dilation converts the true finite Schatten p norm to a
Hermitian eigenvalue l^p norm with exact factor 2^(1/p). -/
theorem hermitianDilation_norm (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    hermitianPNorm p (hermitianDilation A) (hermitianDilation_self A)=
      (2:ℝ)^(1/p)*finiteSchatten p A := by
  let H:=hermitianDilation A
  let hH:=hermitianDilation_self A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf0:f 0=0:=Real.zero_rpow (by positivity)
  have heq(t:ℝ):f (t^2)=|t|^p:=by
    change (t^2)^(p/2)=|t|^p
    have ht:t^2=|t|^2:=(sq_abs t).symm
    rw [ht,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    norm_num
    ring
  have hfc:cfc (fun t:ℝ=>|t|^p) H=cfc f (H^2) := by
    simp_rw [←heq]
    exact cfc_comp_pow f 2 H hf.continuousOn hH
  rw [show H^2=Matrix.fromBlocks (A*star A) 0 0 (star A*A) from hermitianDilation_square A] at hfc
  rw [pairBlock_cfc (A*star A) (star A*A) (IsSelfAdjoint.mul_star_self A) (IsSelfAdjoint.star_mul_self A) f hf] at hfc
  have ht:=congrArg Matrix.trace hfc
  rw [trace_pairBlock,matrix_trace_cfc_squares A f hf0 |>.symm] at ht
  have hleft:=matrix_trace_cfc (I:=I⊕I) H hH (fun t:ℝ=>|t|^p)
  have hright:=matrix_trace_cfc (star A*A) (Matrix.posSemidef_conjTranspose_mul_self A).1 f
  have ht':(∑i:I⊕I,((|hH.eigenvalues i|^p:ℝ):ℂ))=
      (∑i:I,(f ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i):ℂ)) +
      (∑i:I,(f ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i):ℂ)) := by
    exact hleft.symm.trans (ht.trans (congrArg₂ (·+·) hright hright))
  have hh:=congrArg Complex.re ht'
  simp only [Complex.re_sum,Complex.add_re,Complex.ofReal_re] at hh
  change (∑i:I⊕I,|hH.eigenvalues i|^p)=
    (∑i:I,f ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i))+
    (∑i:I,f ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i)) at hh
  unfold hermitianPNorm finiteRealPNorm finiteSchatten
  change (∑i:I⊕I,|hH.eigenvalues i|^p)^(1/p)=_
  rw [hh,←two_mul,Real.mul_rpow (by norm_num:0≤(2:ℝ)) (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _))]
  rfl

/-- The genuine finite Schatten p triangle inequality, p≥1, derived from
scalar Jensen on Hermitian spectral data (no assumed Schatten norm). -/
theorem finiteSchatten_triangle (A B:Matrix I I ℂ) {p:ℝ} (hp:1≤p) :
    finiteSchatten p (A+B)≤finiteSchatten p A+finiteSchatten p B := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hh:=hermitianPNorm_triangle (hermitianDilation A) (hermitianDilation B)
    (hermitianDilation_self A) (hermitianDilation_self B) hp
  have he:hermitianPNorm p (hermitianDilation A+hermitianDilation B)
    ((hermitianDilation_self A).add (hermitianDilation_self B))=
    hermitianPNorm p (hermitianDilation (A+B)) (hermitianDilation_self (A+B)) := by
    congr 1
    exact (hermitianDilation_add A B).symm
  rw [he,hermitianDilation_norm _ hp0,hermitianDilation_norm _ hp0,hermitianDilation_norm _ hp0,←mul_add] at hh
  exact (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos (by norm_num:0<(2:ℝ)) _)).mp hh
end
end R407

end

/-! ## R407.ActualSchattenNorm -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]

lemma finiteSchatten_pow_trace (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    (finiteSchatten p A)^p=Complex.re (Matrix.trace (cfc (fun t:ℝ=>t^(p/2)) (star A*A))) := by
  rw [matrix_trace_cfc (star A*A) (Matrix.posSemidef_conjTranspose_mul_self A).1]
  simp only [Complex.re_sum,Complex.ofReal_re]
  let w:ℝ:=∑i:I,Real.rpow ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i) (p/2)
  have hw:0≤w:=Finset.sum_nonneg (fun i _=>Real.rpow_nonneg ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _)
  change (w^(1/p))^p=w
  rw [←Real.rpow_mul hw,show (1/p)*p=1 by field_simp,Real.rpow_one]

lemma finiteSchatten_eq_of_pow_eq {p:ℝ}(hp:0<p)(A B:Matrix I I ℂ)
    (h:(finiteSchatten p A)^p=(finiteSchatten p B)^p) :
    finiteSchatten p A=finiteSchatten p B := by
  apply (Real.rpow_left_inj (finiteSchatten_nonneg p A) (finiteSchatten_nonneg p B) hp.ne').mp h

theorem finiteSchatten_definite (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    finiteSchatten p A=0 ↔ A=0 := by
  constructor
  · intro h
    let B:=star A*A
    let hB:Matrix.IsHermitian B:=(Matrix.posSemidef_conjTranspose_mul_self A).1
    let w:ℝ:=∑i:I,Real.rpow (hB.eigenvalues i) (p/2)
    have hw:∀i:I,0≤Real.rpow (hB.eigenvalues i) (p/2):=fun i=>Real.rpow_nonneg
      ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _
    have hsum:0≤w:=Finset.sum_nonneg (fun i _=>hw i)
    change w^(1/p)=0 at h
    have hz:w=0:=(Real.rpow_eq_zero hsum (by positivity:1/p≠0)).mp h
    have hzero:∀i:I,hB.eigenvalues i=0:=by
      intro i
      have hterm:Real.rpow (hB.eigenvalues i) (p/2)=0:=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hw j)).mp hz i (Finset.mem_univ i)
      exact (Real.rpow_eq_zero ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) (by positivity)).mp hterm
    have hBz:B=0 := by
      rw [hB.spectral_theorem]
      simp [Unitary.conjStarAlgAut_apply,Function.comp_def,hzero,RCLike.ofReal_zero,Matrix.diagonal_zero,mul_zero,zero_mul]
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hBz
  · rintro rfl
    exact finiteSchatten_zero hp

theorem finiteSchatten_star_eq (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    finiteSchatten p (star A)=finiteSchatten p A := by
  apply finiteSchatten_eq_of_pow_eq hp
  rw [finiteSchatten_pow_trace (star A) hp,finiteSchatten_pow_trace A hp,star_star,
    ←matrix_trace_cfc_squares A (fun t:ℝ=>t^(p/2)) (Real.zero_rpow (by positivity))]

theorem finiteSchatten_unitary_left (A U:Matrix I I ℂ) (hU:star U*U=1) {p:ℝ}(hp:0<p):
    finiteSchatten p (U*A)=finiteSchatten p A := by
  apply finiteSchatten_eq_of_pow_eq hp
  rw [finiteSchatten_pow_trace (U*A) hp,finiteSchatten_pow_trace A hp,
    StarMul.star_mul,mul_assoc (star A),←mul_assoc (star U),hU,one_mul]

theorem finiteSchatten_unitary_right (A U:Matrix I I ℂ) (hU:U*star U=1) {p:ℝ}(hp:0<p):
    finiteSchatten p (A*U)=finiteSchatten p A := by
  rw [←finiteSchatten_star_eq (A*U) hp,StarMul.star_mul,
    finiteSchatten_unitary_left (star A) (star U) (by rw [star_star,hU]) hp,
    finiteSchatten_star_eq A hp]

theorem finiteSchatten_smul (c:ℂ) (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    finiteSchatten p (c•A)=‖c‖*finiteSchatten p A := by
  let B:=star A*A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hB:IsSelfAdjoint B:=IsSelfAdjoint.star_mul_self A
  have hBps:Matrix.PosSemidef B:=Matrix.posSemidef_conjTranspose_mul_self A
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hScale:star (c•A)*(c•A)=((‖c‖^2:ℝ):ℂ) • B := by
    rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    have he:star c*c=((‖c‖^2:ℝ):ℂ):=by
      rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    rw [he]
  have hCfc:cfc f (((‖c‖^2:ℝ):ℂ) • B)=((‖c‖^p:ℝ):ℂ) • cfc f B := by
    have hS:cfc (fun t:ℝ=>‖c‖^2*t) B= (‖c‖^2:ℝ) • B:=cfc_const_mul_id _ B hB
    change cfc (fun t:ℝ=>‖c‖^2*t) B=((‖c‖^2:ℝ):ℂ) • B at hS
    rw [←hS,←cfc_comp' f (fun t:ℝ=>‖c‖^2*t) B hf.continuousOn (by fun_prop) hB]
    have hfun:cfc (fun t:ℝ=>f (‖c‖^2*t)) B=cfc (fun t=>‖c‖^p*f t) B:=by
      apply cfc_congr
      intro t ht
      have ht0:0≤t:=by
        rw [hBps.1.spectrum_real_eq_range_eigenvalues] at ht
        obtain ⟨i,rfl⟩:=ht
        exact hBps.eigenvalues_nonneg i
      change (‖c‖^2*t)^(p/2)=‖c‖^p*t^(p/2)
      rw [Real.mul_rpow (sq_nonneg _) ht0,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg c)]
      congr 1
      norm_num <;> ring
    rw [hfun,cfc_const_mul _ _ _ hf.continuousOn]
    rfl
  have hpw:(finiteSchatten p (c•A))^p=(‖c‖*finiteSchatten p A)^p := by
    rw [finiteSchatten_pow_trace (c•A) hp,hScale,hCfc,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
      Real.mul_rpow (norm_nonneg _) (finiteSchatten_nonneg p _),←finiteSchatten_pow_trace A hp]
  exact (Real.rpow_left_inj (finiteSchatten_nonneg p _) (mul_nonneg (norm_nonneg _) (finiteSchatten_nonneg p _))
    hp.ne').mp hpw

end
end R407

end

/-! ## R407.ActualHermitianCompression -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I:Type*} [Fintype I]

/-- Genuine matrix compression to the specified vectors. -/
def matrixCompression (v:I→H) (T:HOp H) : Matrix I I ℂ :=
  fun i j=>⟪v i,T (v j)⟫_ℂ

lemma matrixCompression_hermitian (v:I→H) (T:HOp H) (hT:IsSelfAdjoint T) :
    (matrixCompression v T).IsHermitian := by
  ext i j
  change star ⟪v j,T (v i)⟫_ℂ=⟪v i,T (v j)⟫_ℂ
  change (starRingEnd ℂ) ⟪v j,T (v i)⟫_ℂ= _
  rw [inner_conj_symm]
  have he:=ContinuousLinearMap.adjoint_inner_left T (v j) (v i)
  change ⟪star T (v i),v j⟫_ℂ=⟪v i,T (v j)⟫_ℂ at he
  rw [hT.star_eq] at he
  exact he

def mixVectors (v:I→H) (U:Matrix I I ℂ) (j:I) : H :=
  ∑i:I,U i j • v i

lemma matrixCompression_mix (v:I→H) (T:HOp H) (U:Matrix I I ℂ) :
    matrixCompression (mixVectors v U) T=star U*matrixCompression v T*U := by
  ext i j
  unfold matrixCompression mixVectors
  rw [map_sum,sum_inner,Matrix.mul_apply]
  simp_rw [inner_smul_left,inner_sum,map_smul,inner_smul_right,Matrix.mul_apply,Matrix.star_apply]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  change (starRingEnd ℂ) (U l i) * (U k j * ⟪v l,T (v k)⟫_ℂ)=(starRingEnd ℂ) (U l i) * ⟪v l,T (v k)⟫_ℂ * U k j
  ring

lemma mixVectors_unit_norm (v:I→H) (hv:Orthonormal ℂ v)
    (U:Matrix I I ℂ) (hU:star U*U=1) (i:I) :
    ‖mixVectors v U i‖=1 := by
  have he:matrixCompression v (1:HOp H)=1:=by
    ext i j
    simp only [matrixCompression,_root_.one_apply_eq_self,orthonormal_iff_ite.mp hv,Matrix.one_apply]
  have hh:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i))
    (matrixCompression_mix v (1:HOp H) U)
  rw [he,mul_one,hU] at hh
  change Complex.re ⟪mixVectors v U i,((1:HOp H) (mixVectors v U i))⟫_ℂ=Complex.re ((1:Matrix I I ℂ) i i) at hh
  rw [Matrix.one_apply_eq,Complex.one_re,_root_.one_apply_eq_self] at hh
  rw [show Complex.re ⟪mixVectors v U i,mixVectors v U i⟫_ℂ=‖mixVectors v U i‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at hh
  nlinarith [norm_nonneg (mixVectors v U i)]

lemma matrixCompression_trace_mix (v:I→H) (T:HOp H) (U:Matrix I I ℂ)
    (hU:U*star U=1) :
    Matrix.trace (matrixCompression (mixVectors v U) T)=Matrix.trace (matrixCompression v T) := by
  rw [matrixCompression_mix,Matrix.trace_mul_comm,←mul_assoc,hU,one_mul]

/-- Actual Schatten p moment of ANY finite orthonormal compression of a
bounded selfadjoint Hilbert operator is dominated by the sum of the true
operator |T|^p quadratic forms on that orthonormal family. -/
theorem actual_hermitian_compression_budget (v:I→H) (hv:Orthonormal ℂ v)
    (T:HOp H) (hT:IsSelfAdjoint T) {p:ℝ}(hp:1≤p) :
    (∑i:I,|(matrixCompression_hermitian v T hT).eigenvalues i|^p)≤
      ∑i:I,Complex.re ⟪v i,cfc (fun t:ℝ=>|t|^p) T (v i)⟫_ℂ := by
  let A:=matrixCompression v T
  let hA:=matrixCompression_hermitian v T hT
  let U:Matrix I I ℂ:=hA.eigenvectorUnitary
  have hU:star U*U=1:=Unitary.star_mul_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  have hU':U*star U=1:=Unitary.mul_star_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  have hd:star U*A*U=Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ)) := by
    calc
      star U*A*U = star U*(U*Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ))*star U)*U :=
        congrArg (fun X:Matrix I I ℂ=>star U*X*U) hA.spectral_theorem
      _ = _ := by rw [←mul_assoc (star U),←mul_assoc (star U),hU,one_mul,mul_assoc,hU,mul_one]
  let w:=mixVectors v U
  have hdiag (i:I) : Complex.re ⟪w i,T (w i)⟫_ℂ=hA.eigenvalues i := by
    have he:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i)) (matrixCompression_mix v T U)
    change Complex.re ⟪w i,T (w i)⟫_ℂ=Complex.re ((star U*A*U) i i) at he
    simpa only [hd,Matrix.diagonal_apply_eq,Complex.ofReal_re] using he
  let B:=cfc (fun t:ℝ=>|t|^p) T
  calc
    _≤∑i:I,Complex.re ⟪w i,B (w i)⟫_ℂ:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [←hdiag i]
      exact actual_vector_Jensen T hT (w i) (mixVectors_unit_norm v hv U hU i) hp
    _ = _ := by
      have he:=congrArg Complex.re (matrixCompression_trace_mix v B U hU')
      simpa only [Matrix.trace,Matrix.diag,matrixCompression,Complex.re_sum] using he
end
end R407

end

/-! ## R407.ActualLocalCompression -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

lemma orbitLocalBasis_pairing (t s:Γ):
    ⟪orbitLocalBasis D hD E hE hEf t,orbitLocalBasis D hD E hE hEf s⟫_ℂ=
      if t=s then ((volume (D∩E)).toReal:ℂ) else 0 := by
  rw [L2.inner_def]
  let a:=orbitLocalBasis D hD E hE hEf t
  let b:=orbitLocalBasis D hD E hE hEf s
  by_cases h:t=s
  · subst s
    rw [if_pos rfl]
    have he := integral_congr_ae (μ:=orbitProductMeasure (Γ:=Γ) D)
      (f:=fun q=>⟪orbitLocalBasis D hD E hE hEf t q,orbitLocalBasis D hD E hE hEf t q⟫_ℂ)
      (g:=(localizedBasisSet D E t).indicator (fun _=>(1:ℂ))) (by
        filter_upwards [orbitLocalBasis_ae D hD E hE hEf t] with q hq
        rw [hq]
        by_cases hh:q∈localizedBasisSet D E t <;> simp [hh,RCLike.inner_apply])
    rw [he,integral_indicator (localizedBasisSet_measurable D hE t),integral_const,Measure.real,
      Measure.restrict_apply_univ,localizedBasisSet_measure D hD]
    simp
  · rw [if_neg h]
    have he := integral_congr_ae (μ:=orbitProductMeasure (Γ:=Γ) D)
      (f:=fun q=>⟪a q,b q⟫_ℂ) (g:=fun _=>0) (by
        filter_upwards [orbitLocalBasis_ae D hD E hE hEf t,orbitLocalBasis_ae D hD E hE hEf s] with q hq hq'
        change a q=_ at hq
        change b q=_ at hq'
        rw [hq,hq']
        by_cases ht:q∈localizedBasisSet D E t
        · have hs:q∉localizedBasisSet D E s:=by
            intro hs
            exact h (ht.1.2.symm.trans hs.1.2)
          simp [ht,hs]
        · simp [ht])
    simpa using he

def normalizedOrbitLocalBasis (t:Γ) : orbitHilbert (Γ:=Γ) D :=
  ((Real.sqrt (volume (D∩E)).toReal)⁻¹:ℂ) • orbitLocalBasis D hD E hE hEf t

lemma normalizedOrbitLocalBasis_pairing (hE0:volume (D∩E)≠0) (t s:Γ):
    ⟪normalizedOrbitLocalBasis D hD E hE hEf t,normalizedOrbitLocalBasis D hD E hE hEf s⟫_ℂ=
      if t=s then 1 else 0 := by
  unfold normalizedOrbitLocalBasis
  rw [inner_smul_left,inner_smul_right,orbitLocalBasis_pairing]
  have hf:(volume (D∩E):ℝ≥0∞)≠∞:=((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 hf
  have hq:0<Real.sqrt (volume (D∩E)).toReal:=Real.sqrt_pos.mpr hv
  have hq2:Real.sqrt (volume (D∩E)).toReal ^2=(volume (D∩E)).toReal:=Real.sq_sqrt hv.le
  by_cases h:t=s
  · rw [if_pos h,if_pos h]
    change ((star ((↑(Real.sqrt (volume (D∩E)).toReal):ℂ)⁻¹))*
      ((↑(Real.sqrt (volume (D∩E)).toReal):ℂ)⁻¹*(↑(volume (D∩E)).toReal:ℂ)))=1
    rw [show star (((Real.sqrt (volume (D∩E)).toReal:ℂ))⁻¹)=((Real.sqrt (volume (D∩E)).toReal:ℂ))⁻¹ by simp [Complex.star_def]]
    simp only [←Complex.ofReal_inv,←Complex.ofReal_mul]
    congr 1
    field_simp
    exact hq2.symm
  · simp [h]

lemma normalizedOrbitLocalBasis_orthonormal {I:Type*}(ι:I↪Γ)
    (hE0:volume (D∩E)≠0) :
    Orthonormal ℂ (fun i=>normalizedOrbitLocalBasis D hD E hE hEf (ι i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [normalizedOrbitLocalBasis_pairing D hD E hE hEf hE0]
  simp only [ι.injective.eq_iff]

def localAverageCompression {I:Type*} (ι:I↪Γ) (T:OrbitOp (Γ:=Γ) D):Matrix I I ℂ :=
  matrixCompression (fun i=>normalizedOrbitLocalBasis D hD E hE hEf (ι i)) T

lemma normalized_local_quad (T:OrbitOp (Γ:=Γ) D) (hE0:volume (D∩E)≠0) (t:Γ):
    (volume (D∩E)).toReal*Complex.re ⟪normalizedOrbitLocalBasis D hD E hE hEf t,
      T (normalizedOrbitLocalBasis D hD E hE hEf t)⟫_ℂ=
      Complex.re ⟪orbitLocalBasis D hD E hE hEf t,T (orbitLocalBasis D hD E hE hEf t)⟫_ℂ := by
  let v:=orbitLocalBasis D hD E hE hEf t
  let a:=Real.sqrt (volume (D∩E)).toReal
  have hf:(volume (D∩E):ℝ≥0∞)≠∞:=((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 hf
  have ha:0<a:=Real.sqrt_pos.mpr hv
  have ha2:a^2=(volume (D∩E)).toReal:=Real.sq_sqrt hv.le
  change (volume (D∩E)).toReal*Complex.re ⟪((a:ℂ)⁻¹)•v,T (((a:ℂ)⁻¹)•v)⟫_ℂ=_
  rw [map_smul,inner_smul_left,inner_smul_right]
  change (volume (D∩E)).toReal*Complex.re ((star ((↑a:ℂ)⁻¹))*((↑a:ℂ)⁻¹*⟪v,T v⟫_ℂ))=_
  rw [show star ((a:ℂ)⁻¹)=(a:ℂ)⁻¹ by simp [Complex.star_def]]
  simp only [←Complex.ofReal_inv,Complex.re_ofReal_mul]
  rw [←ha2]
  change _=Complex.re ⟪v,T v⟫_ℂ
  field_simp <;> ring

/-- Actual local finite matrix average p-moment budget for any selfadjoint
operator, in terms of the genuine global Plancherel trace expression. -/
theorem actual_local_hermitian_compression_trace_budget {I:Type*}[Fintype I]
    (ι:I↪Γ) (T:OrbitOp (Γ:=Γ) D)(hT:IsSelfAdjoint T) {p:ℝ}(hp:1≤p)
    (hE0:volume (D∩E)≠0):
    ENNReal.ofReal ((volume (D∩E)).toReal *
      ∑i:I,|(matrixCompression_hermitian (fun i=>normalizedOrbitLocalBasis D hD E hE hEf (ι i)) T hT).eigenvalues i|^p)
      ≤localizedTraceWeight D hD (cfc (fun t:ℝ=>|t|^p) T) := by
  let A:=cfc (fun t:ℝ=>|t|^p) T
  have hh:=actual_hermitian_compression_budget _ (normalizedOrbitLocalBasis_orthonormal D hD E hE hEf ι hE0) T hT hp
  change _≤∑i:I,Complex.re ⟪normalizedOrbitLocalBasis D hD E hE hEf (ι i),A (normalizedOrbitLocalBasis D hD E hE hEf (ι i))⟫_ℂ at hh
  have hA:0≤A:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (abs_nonneg _) _)
  let S:localizedE d:=⟨E,hE,hEf⟩
  apply le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg))
  rw [Finset.mul_sum]
  simp_rw [normalized_local_quad D hD E hE hEf A hE0]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>actual_positive_quad A hA _)]
  let f:Γ→ℝ≥0∞:=fun t=>ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD E hE hEf t,A (orbitLocalBasis D hD E hE hEf t)⟫_ℂ)
  change (∑i:I,f (ι i))≤_
  rw [←Finset.sum_map Finset.univ ι f]
  change localTraceSum D hD A S (Finset.univ.map ι)≤_
  exact (le_iSup (localTraceSum D hD A S) _).trans (le_iSup (fun S=>⨆F,localTraceSum D hD A S F) S)

end
end R407

end

/-! ## R407.ActualOperatorDilation -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev HilbertPair (H:Type*) := WithLp 2 (H×H)

def hilbertPairBlock (A B:HOp H) : HOp (HilbertPair H) :=
  let e:=WithLp.prodContinuousLinearEquiv (p:=2) (𝕜:=ℂ) (α:=H) (β:=H)
  e.symm.toContinuousLinearMap.comp
    (((A.comp (ContinuousLinearMap.fst ℂ H H)).prod (B.comp (ContinuousLinearMap.snd ℂ H H))).comp e.toContinuousLinearMap)

@[simp] lemma hilbertPairBlock_fst (A B:HOp H) (v:HilbertPair H):
    (hilbertPairBlock A B v).fst=A v.fst:=rfl
@[simp] lemma hilbertPairBlock_snd (A B:HOp H) (v:HilbertPair H):
    (hilbertPairBlock A B v).snd=B v.snd:=rfl

lemma hilbertPair_ext {a b:HilbertPair H} (h1:a.fst=b.fst)(h2:a.snd=b.snd):a=b:=WithLp.ofLp_injective 2 (Prod.ext h1 h2)

def hilbertPairHom : (HOp H×HOp H)→⋆ₐ[ℂ]HOp (HilbertPair H) where
  toFun A:=hilbertPairBlock A.1 A.2
  map_one':=by ext v; apply hilbertPair_ext <;> simp
  map_zero':=by ext v; apply hilbertPair_ext <;> simp
  map_add':=by intro A B; ext v;apply hilbertPair_ext <;> simp
  map_mul':=by intro A B; ext v;apply hilbertPair_ext <;> simp
  commutes':=by intro r;ext v;apply hilbertPair_ext <;> simp [Algebra.algebraMap_eq_smul_one]
  map_star':=by
    intro A
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    change ⟪w,hilbertPairBlock (star A.1) (star A.2) v⟫_ℂ=⟪w,star (hilbertPairBlock A.1 A.2) v⟫_ℂ
    rw [show ⟪w,star (hilbertPairBlock A.1 A.2) v⟫_ℂ=⟪hilbertPairBlock A.1 A.2 w,v⟫_ℂ from
      ContinuousLinearMap.adjoint_inner_right _ _ _]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪w.fst,star A.1 v.fst⟫_ℂ + ⟪w.snd,star A.2 v.snd⟫_ℂ =
      ⟪A.1 w.fst,v.fst⟫_ℂ + ⟪A.2 w.snd,v.snd⟫_ℂ
    rw [show ⟪w.fst,star A.1 v.fst⟫_ℂ=⟪A.1 w.fst,v.fst⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _,
      show ⟪w.snd,star A.2 v.snd⟫_ℂ=⟪A.2 w.snd,v.snd⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _]

lemma hilbertPairBlock_norm (A B:HOp H):‖hilbertPairBlock A B‖≤ max ‖A‖ ‖B‖ := by
  let r:=max ‖A‖ ‖B‖
  have hr:0≤r:=(norm_nonneg A).trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro v
  have hA:‖A v.fst‖≤r*‖v.fst‖:=(A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hB:‖B v.snd‖≤r*‖v.snd‖:=(B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hs:‖hilbertPairBlock A B v‖^2≤(r*‖v‖)^2:=by
    rw [WithLp.prod_norm_sq_eq_of_L2,hilbertPairBlock_fst,hilbertPairBlock_snd,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add]
    nlinarith [sq_le_sq' (by linarith [mul_nonneg hr (norm_nonneg v.fst),norm_nonneg (A v.fst)]) hA,
      sq_le_sq' (by linarith [mul_nonneg hr (norm_nonneg v.snd),norm_nonneg (B v.snd)]) hB]
  exact le_of_sq_le_sq hs (mul_nonneg hr (norm_nonneg v))

lemma hilbertPairBlock_cfc (A B:HOp H)(hA:IsSelfAdjoint A)(hB:IsSelfAdjoint B)
    (f:ℝ→ℝ)(hf:Continuous f):
    cfc f (hilbertPairBlock A B)=hilbertPairBlock (cfc f A) (cfc f B) := by
  let φ:=(hilbertPairHom (H:=H))
  have hφ:Continuous φ:=by
    let L:=φ.toAlgHom.toLinearMap
    have hL (x : HOp H × HOp H) : ‖L x‖ ≤ 1 * ‖x‖ := by
      have hh := hilbertPairBlock_norm x.1 x.2
      change ‖hilbertPairBlock x.1 x.2‖≤1*‖x‖
      rw [one_mul]
      exact hh
    exact (L.mkContinuous 1 hL).continuous
  have hAB:IsSelfAdjoint (A,B):=Prod.ext hA.star_eq hB.star_eq
  have he:=φ.map_cfc f (A,B) hf.continuousOn hφ hAB (hAB.map φ)
  rw [cfc_map_prod (S:=ℂ) f A B hf.continuousOn hAB hA hB] at he
  exact he.symm

/-- Actual offdiagonal selfadjoint Hilbert operator, not a formal matrix on
a finite surrogate. -/
def operatorDilation (T:HOp H):HOp (HilbertPair H) :=
  let e:=WithLp.prodContinuousLinearEquiv (p:=2) (𝕜:=ℂ) (α:=H) (β:=H)
  e.symm.toContinuousLinearMap.comp
    (((T.comp (ContinuousLinearMap.snd ℂ H H)).prod ((star T).comp (ContinuousLinearMap.fst ℂ H H))).comp e.toContinuousLinearMap)

@[simp] lemma operatorDilation_fst (T:HOp H) (v:HilbertPair H):
    (operatorDilation T v).fst=T v.snd:=rfl
@[simp] lemma operatorDilation_snd (T:HOp H) (v:HilbertPair H):
    (operatorDilation T v).snd=star T v.fst:=rfl

lemma operatorDilation_self (T:HOp H):IsSelfAdjoint (operatorDilation T) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  change ⟪w,star (operatorDilation T) v⟫_ℂ=⟪w,operatorDilation T v⟫_ℂ
  rw [show ⟪w,star (operatorDilation T) v⟫_ℂ=⟪operatorDilation T w,v⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _]
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪T w.snd,v.fst⟫_ℂ + ⟪star T w.fst,v.snd⟫_ℂ =
    ⟪w.fst,T v.snd⟫_ℂ + ⟪w.snd,star T v.fst⟫_ℂ
  rw [show ⟪star T w.fst,v.snd⟫_ℂ=⟪w.fst,T v.snd⟫_ℂ from ContinuousLinearMap.adjoint_inner_left _ _ _,
    ←show ⟪w.snd,star T v.fst⟫_ℂ=⟪T w.snd,v.fst⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _]
  ring

lemma operatorDilation_square (T:HOp H):
    operatorDilation T*operatorDilation T=hilbertPairBlock (T*star T) (star T*T) := by
  ext v
  apply hilbertPair_ext <;> simp

/-- Actual continuous functional calculus of the doubled selfadjoint
operator separates into the powers of TT* and T*T. -/
theorem operatorDilation_abs_power (T:HOp H){p:ℝ}(hp:0<p):
    cfc (fun t:ℝ=>|t|^p) (operatorDilation T)=
      hilbertPairBlock (cfc (fun t:ℝ=>t^(p/2)) (T*star T))
        (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) := by
  let g:ℝ→ℝ:=fun t=>t^(p/2)
  let W:=operatorDilation T
  have hW:=operatorDilation_self T
  have hg:Continuous g:=Real.continuous_rpow_const (by positivity)
  have h1:cfc (fun t:ℝ=>|t|^p) W=cfc (fun t:ℝ=>g (t^2)) W:=by
    apply cfc_congr
    intro t ht
    change |t|^p=(t^2)^(p/2)
    rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg t)]
    congr 1
    norm_num <;> ring
  rw [h1,cfc_comp' g (fun t:ℝ=>t^2) W hg.continuousOn (by fun_prop) hW,cfc_pow_id W 2 hW]
  change cfc g ((operatorDilation T)^2)=_
  rw [pow_two,operatorDilation_square,hilbertPairBlock_cfc _ _ (IsSelfAdjoint.mul_star_self T) (IsSelfAdjoint.star_mul_self T) _ hg]

end
end R407

end

/-! ## R407.ActualGeneralCompression -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I:Type*} [Fintype I]
local instance : DecidableEq (I⊕I) := Classical.decEq _

def pairedVectors (v:I→H):I⊕I→HilbertPair H :=
  Sum.elim (fun i=>(WithLp.equiv 2 (H×H)).symm (v i,0))
    (fun i=>(WithLp.equiv 2 (H×H)).symm (0,v i))

lemma pairedVectors_orthonormal (v:I→H)(hv:Orthonormal ℂ v):
    Orthonormal ℂ (pairedVectors v) := by
  rw [orthonormal_iff_ite]
  rintro (i|i) (j|j) <;>
    simp [pairedVectors,orthonormal_iff_ite.mp hv]

lemma matrixCompression_star (v:I→H)(T:HOp H):
    matrixCompression v (star T)=star (matrixCompression v T) := by
  ext i j
  change ⟪v i,star T (v j)⟫_ℂ=star ⟪v j,T (v i)⟫_ℂ
  rw [show ⟪v i,star T (v j)⟫_ℂ=⟪T (v i),v j⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _]
  exact (inner_conj_symm _ _).symm

lemma compression_operatorDilation (v:I→H)(T:HOp H):
    matrixCompression (pairedVectors v) (operatorDilation T)=hermitianDilation (matrixCompression v T) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [pairedVectors,matrixCompression,hermitianDilation,Matrix.fromBlocks,←matrixCompression_star]

lemma hermitianPNorm_pow_trace (A:Matrix I I ℂ)(hA:A.IsHermitian) {p:ℝ}(hp:0<p):
    (hermitianPNorm p A hA)^p=
      Complex.re (Matrix.trace (cfc (fun t:ℝ=>|t|^p) A)) := by
  rw [matrix_trace_cfc A hA]
  simp only [Complex.re_sum,Complex.ofReal_re]
  unfold hermitianPNorm finiteRealPNorm
  rw [←Real.rpow_mul (Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)),
    show (1/p)*p=1 by field_simp,Real.rpow_one]

lemma hermitianDilation_trace_moment (A:Matrix I I ℂ){p:ℝ}(hp:0<p):
    Complex.re (Matrix.trace (cfc (fun t:ℝ=>|t|^p) (hermitianDilation A)))=
      2*(finiteSchatten p A)^p := by
  rw [←hermitianPNorm_pow_trace _ (hermitianDilation_self A) hp,hermitianDilation_norm A hp,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (finiteSchatten_nonneg p A),
    ←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show (1/p)*p=1 by field_simp,Real.rpow_one]

/-- General actual operator finite compression estimate, no selfadjoint
assumption and no missing p<2 argument. Doubling transports the already
proved actual scalar vector Jensen inequality. -/
theorem actual_general_compression_budget (v:I→H)(hv:Orthonormal ℂ v)
    (T:HOp H){p:ℝ}(hp:1≤p):
    2*(finiteSchatten p (matrixCompression v T))^p≤
      (∑i:I,Complex.re ⟪v i,cfc (fun t:ℝ=>t^(p/2)) (T*star T) (v i)⟫_ℂ)+
      (∑i:I,Complex.re ⟪v i,cfc (fun t:ℝ=>t^(p/2)) (star T*T) (v i)⟫_ℂ) := by
  let w:=pairedVectors v
  let W:=operatorDilation T
  let hW:=operatorDilation_self T
  let C:=matrixCompression w W
  let hC:=matrixCompression_hermitian w W hW
  have hh:=actual_hermitian_compression_budget w (pairedVectors_orthonormal v hv) W hW hp
  change (∑i:I⊕I,|hC.eigenvalues i|^p)≤_ at hh
  have he:Complex.re (Matrix.trace (cfc (fun t:ℝ=>|t|^p) C))=
      ∑i:I⊕I,|hC.eigenvalues i|^p:=by
    rw [matrix_trace_cfc C hC];simp only [Complex.re_sum,Complex.ofReal_re]
  rw [←he] at hh
  have hM:C=hermitianDilation (matrixCompression v T):=compression_operatorDilation v T
  rw [hM,hermitianDilation_trace_moment _ (zero_lt_one.trans_le hp)] at hh
  change _≤∑i:I⊕I,Complex.re ⟪w i,cfc (fun t:ℝ=>|t|^p) (operatorDilation T) (w i)⟫_ℂ at hh
  rw [operatorDilation_abs_power T (zero_lt_one.trans_le hp),Fintype.sum_sum_type] at hh
  simpa [w,pairedVectors,WithLp.prod_inner_apply] using hh
end
end R407

end

/-! ## R407.ActualTensorStar -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Actual adjoints of every measurable bounded weighted matrix unit, without
the existence of any underlying free determinant-one matrix group action.
This is needed for literal matrix amplifications of a given orbit algebra. -/
lemma orbitMatrixUnit_star_weighted (a:D→ℂ) (ha:Measurable a) {C:ℝ}
    (hC0:0≤C)(hC:∀x,‖a x‖≤C) (t s:Γ) :
    star (orbitMatrixUnit D hD a ha hC0 hC t s)=
      orbitMatrixUnit D hD (fun x=>star (a x)) (continuous_star.measurable.comp ha) hC0
        (fun x=>by rw [norm_star];exact hC x) s t := by
  let U:=orbitMatrixUnit D hD a ha hC0 hC t s
  let V:=orbitMatrixUnit D hD (fun x=>star (a x)) (continuous_star.measurable.comp ha) hC0
        (fun x=>by rw [norm_star];exact hC x) s t
  change ContinuousLinearMap.adjoint U=V
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  let R:=orbitShiftMap D (s*t⁻¹)
  have hR:=orbitShiftMap_preserving D hD (s*t⁻¹)
  let Q:((D×Γ)×Γ)≃ᵐ((D×Γ)×Γ):=
    {toFun:=R,invFun:=orbitShiftMap D (s*t⁻¹)⁻¹,
     left_inv:=by intro p;ext <;> simp [R,orbitShiftMap,mul_assoc],
     right_inv:=by intro p;ext <;> simp [R,orbitShiftMap,mul_assoc],
     measurable_toFun:=hR.measurable,
     measurable_invFun:=(orbitShiftMap_preserving D hD (s*t⁻¹)⁻¹).measurable}
  have hEmb:MeasurableEmbedding R:=Q.measurableEmbedding
  rw [←hR.integral_comp hEmb (fun p=>⟪U f p,g p⟫_ℂ)]
  apply integral_congr_ae
  have hU:=hR.quasiMeasurePreserving.ae (orbitMatrixUnit_ae D hD a ha hC0 hC t s f)
  filter_upwards [hU,orbitMatrixUnit_ae D hD (fun x=>star (a x)) (continuous_star.measurable.comp ha) hC0
        (fun x=>by rw [norm_star];exact hC x) s t g] with p hp hq
  change ⟪U f (R p),g (R p)⟫_ℂ=⟪f p,V g p⟫_ℂ
  rw [hp,hq]
  have hts:(s*t⁻¹)⁻¹*s=t:=by group
  have hlabel:((s*t⁻¹)⁻¹*p.1.2=t)↔p.1.2=s := by
    constructor
    · intro h
      have hh:=congrArg (fun a:Γ=>(s*t⁻¹)*a) h
      simpa [mul_assoc] using hh
    · rintro rfl
      exact hts
  change ⟪(if (s*t⁻¹)⁻¹*p.1.2=t then a p.1.1*f ((p.1.1,s),p.2) else 0),
    g ((p.1.1,(s*t⁻¹)⁻¹*p.1.2),p.2)⟫_ℂ=
    ⟪f p,(if p.1.2=s then star (a p.1.1)*g ((p.1.1,t),p.2) else 0)⟫_ℂ
  rw [hlabel]
  by_cases hx:p.1.2=s
  · rw [if_pos hx,if_pos hx,hx,hts]
    have he:((p.1.1,s),p.2)=p:=Prod.ext (Prod.ext rfl hx.symm) rfl
    rw [he]
    change ⟪a p.1.1 • f p,g ((p.1.1,t),p.2)⟫_ℂ=⟪f p,star (a p.1.1) • g ((p.1.1,t),p.2)⟫_ℂ
    rw [inner_smul_left,inner_smul_right];rfl
  · simp only [if_neg hx,inner_zero_right,inner_zero_left]

theorem tensorUnitSet_star_closed (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈tensorUnitSet (Γ:=Γ) D hD) :
    star T∈tensorUnitSet (Γ:=Γ) D hD := by
  obtain ⟨a,ha,C,hC0,hC,t,s,rfl⟩:=hT
  rw [orbitMatrixUnit_star_weighted D hD a ha hC0 hC t s]
  exact ⟨fun x=>star (a x),continuous_star.measurable.comp ha,C,hC0,
    (fun x=>by rw [norm_star];exact hC x),s,t,rfl⟩

lemma star_mem_centralizer_of_star_closed {R:Type*} [Mul R] [StarMul R] (S:Set R)
    (hS:∀r∈S,star r∈S) {T:R} (hT:T∈Set.centralizer S) : star T∈Set.centralizer S := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  have h:=congrArg star (Set.mem_centralizer_iff.mp hT (star B) (hS B hB))
  simpa only [StarMul.star_mul,star_star] using h.symm

/-- The spatial double commutant is star-closed for ALL countable groups of
orbit labels, so no extra group realization is required at amplified level. -/
theorem tensorVN_star_mem_general (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    star T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  exact star_mem_centralizer_of_star_closed _ (fun B hB=>star_mem_centralizer_of_star_closed _
    (tensorUnitSet_star_closed D hD) hB) hT

end
end R407

end

/-! ## R407.ActualTraceTracialGeneral -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
/-- Adjoint entries are complex conjugate transposes on any actual finite
physical localization; derived from projection commutation and testing all
measurable subsets, not assumed as a matrix-field representation theorem. -/
theorem actual_local_adjoint_slice_general (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (t s:Γ) :
    orbitSlice D (T (orbitLocalBasis D hD E hE hEf s)) t 1
      =ᵐ[(orbitDomainMeasure D).restrict (((↑):D→RealMat d)⁻¹' E)]
      fun x=>star (orbitSlice D (star T (orbitLocalBasis D hD E hE hEf t)) s 1 x) := by
  let μ:=orbitDomainMeasure D
  let E':Set D:=((↑):D→RealMat d)⁻¹' E
  let vs:=orbitLocalBasis D hD E hE hEf s
  let vt:=orbitLocalBasis D hD E hE hEf t
  let u:D→ℂ:=orbitSlice D (T vs) t 1
  let w:D→ℂ:=orbitSlice D (star T vt) s 1
  have hu:Integrable u (μ.restrict E'):=orbitSlice_integrableOn D hD E hE hEf t (T vs)
  have hw:Integrable w (μ.restrict E'):=orbitSlice_integrableOn D hD E hE hEf s (star T vt)
  have hw':Integrable (fun x=>star (w x)) (μ.restrict E') := by
    apply hw.norm.mono' ((continuous_star.measurable.comp (orbitSlice_measurable D (star T vt) s 1)).aestronglyMeasurable)
    filter_upwards with x
    change ‖star (w x)‖≤‖w x‖
    rw [norm_star]
  apply Integrable.ae_eq_of_forall_setIntegral_eq u (fun x=>star (w x)) hu hw'
  intro A hA hAfin
  let S:Set (RealMat d):=((↑):D→RealMat d) '' A
  have hS:MeasurableSet S:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hA
  let W:=E∩S
  let hW:=hE.inter hS
  let hWf:volume W<∞:=(measure_mono inter_subset_left).trans_lt hEf
  let ws:=orbitLocalBasis D hD W hW hWf s
  let wt:=orbitLocalBasis D hD W hW hWf t
  have hpre : ((↑):D→RealMat d)⁻¹' W = A∩E' := by
    rw [show W=E∩S from rfl,preimage_inter,show S=((↑):D→RealMat d) '' A from rfl,
      preimage_image_eq _ Subtype.val_injective]
    exact inter_comm _ _
  have hP:=tensorVN_star_mem_general D hD T hT
  have hcomm:=congrArg (fun B:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>B vt)
    (xProjection_commutes_VN D hD (star T) hP S hS)
  have hpvt : xProjection D S hS vt=wt:=xProjection_localBasis D hD S E hS hE hEf t
  have hpvs : xProjection D S hS vs=ws:=xProjection_localBasis D hD S E hS hE hEf s
  change xProjection D S hS (star T vt)=star T (xProjection D S hS vt) at hcomm
  rw [hpvt] at hcomm
  have hI : ⟪wt,T vs⟫_ℂ=star ⟪ws,star T vt⟫_ℂ := calc
    _=⟪star T wt,vs⟫_ℂ:=(ContinuousLinearMap.adjoint_inner_left T vs wt).symm
    _=⟪xProjection D S hS (star T vt),vs⟫_ℂ:=by rw [hcomm]
    _=⟪star T vt,xProjection D S hS vs⟫_ℂ:=by
      have hself:star (xProjection (Γ:=Γ) D S hS)=xProjection D S hS:=(xProjection_selfAdjoint D S hS).star_eq
      have hh:=ContinuousLinearMap.adjoint_inner_left
        (xProjection (Γ:=Γ) D S hS) vs (star T vt)
      change ⟪star (xProjection D S hS) (star T vt),vs⟫_ℂ=⟪star T vt,xProjection D S hS vs⟫_ℂ at hh
      rwa [hself] at hh
    _=star ⟪ws,star T vt⟫_ℂ:=by rw [hpvs];exact (inner_conj_symm _ _).symm
  have hL:=orbitLocalBasis_inner D hD W hW hWf t (T vs)
  have hR:=orbitLocalBasis_inner D hD W hW hWf s (star T vt)
  change ⟪wt,T vs⟫_ℂ=∫ x in ((↑):D→RealMat d)⁻¹' W,u x ∂μ at hL
  change ⟪ws,star T vt⟫_ℂ=∫ x in ((↑):D→RealMat d)⁻¹' W,w x ∂μ at hR
  rw [hL,hR] at hI
  change (∫ x in ((↑):D→RealMat d)⁻¹' W,u x ∂μ)=
    (starRingEnd ℂ) (∫ x in ((↑):D→RealMat d)⁻¹' W,w x ∂μ) at hI
  rw [←integral_conj,hpre] at hI
  change (∫x in A,u x ∂μ.restrict E')=∫x in A,star (w x) ∂μ.restrict E'
  rw [Measure.restrict_restrict hA]
  exact hI

/-- Tracial square identity for the whole actual spatial VN algebra,
including arbitrary (not merely finite-label or simple) bounded operators. -/
theorem localizedTraceWeight_tracial_general (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    localizedTraceWeight D hD (star T*T)=localizedTraceWeight D hD (T*star T) := by
  have hP:=tensorVN_star_mem_general D hD T hT
  have hSq (A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) (f:orbitHilbert (Γ:=Γ) D) :
      Complex.re ⟪f,(star A*A) f⟫_ℂ=‖A f‖^2 := by
    change Complex.re ⟪f,ContinuousLinearMap.adjoint A (A f)⟫_ℂ=_
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change Complex.re ((↑(‖A f‖:ℝ):ℂ)^(2:ℕ))=_
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have hstar : T*star T=star (star T)*star T:=by simp only [star_star]
  rw [hstar]
  unfold localizedTraceWeight
  simp_rw [hSq,←ENNReal.tsum_eq_iSup_sum]
  congr 1
  funext E
  simp_rw [orbitLocal_output_energy D hD T hT,orbitLocal_output_energy D hD (star T) hP]
  have h1 (s:Γ) : Measurable (fun x:D=>∑'t:Γ,‖orbitSlice D (T (orbitLocalBasis D hD E.val E.property.1 E.property.2 s)) t 1 x‖ₑ^2) :=
    Measurable.tsum (fun t=>(orbitSlice_measurable D _ t 1).enorm.pow_const 2)
  have h2 (s:Γ) : Measurable (fun x:D=>∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 s)) t 1 x‖ₑ^2) :=
    Measurable.tsum (fun t=>(orbitSlice_measurable D _ t 1).enorm.pow_const 2)
  rw [←lintegral_tsum (fun s=>(h1 s).aemeasurable),←lintegral_tsum (fun s=>(h2 s).aemeasurable)]
  apply lintegral_congr_ae
  have h := ae_all_iff.mpr (fun t:Γ=>ae_all_iff.mpr (fun s:Γ=>actual_local_adjoint_slice_general D hD T hT E.val E.property.1 E.property.2 t s))
  filter_upwards [h] with x hx
  have hSwap : (∑'s:Γ,∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2)
      =∑'t:Γ,∑'s:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2:=ENNReal.tsum_comm
  have hn (z:ℂ):‖star z‖ₑ=‖z‖ₑ:=by simp only [←ofReal_norm,norm_star]
  calc
    _=∑'s:Γ,∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2:=by simp_rw [hx,hn]
    _=_:=hSwap

end
end R407

end

/-! ## R407.ActualTracePowerCycle -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000

section Generic
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual bounded Hilbert operators intertwine every continuous real
spectral function, with no finite-dimensional spectrum assumption. -/
theorem actual_cfc_intertwine (A B C:HOp H) (hB:IsSelfAdjoint B)(hC:IsSelfAdjoint C)
    (hABC:A*B=C*A) (g:ℝ→ℝ)(hg:Continuous g) :
    A*cfc g B=cfc g C*A := by
  let S:=spectrum ℝ B∪spectrum ℝ C
  have hS:IsCompact S:=(spectrum.isCompact ℝ B).union (spectrum.isCompact ℝ C)
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp hS
  let hBS:spectrum ℝ B⊆S:=subset_union_left
  let hCS:spectrum ℝ C⊆S:=subset_union_right
  let φ:=cfcHomSuperset hB hBS
  let ψ:=cfcHomSuperset hC hCS
  let P:C(S,ℝ)→Prop:=fun f=>A*φ f=ψ f*A
  have hClosed:IsClosed {f:C(S,ℝ)|P f}:=by
    change IsClosed {f:C(S,ℝ)|A*φ f=ψ f*A}
    exact isClosed_eq (continuous_const.mul (cfcHomSuperset_continuous _ hBS))
      ((cfcHomSuperset_continuous _ hCS).mul continuous_const)
  have hAll(f:C(S,ℝ)):P f := by
    refine ContinuousMap.induction_on_of_compact (p:=P) ?_ ?_ ?_ ?_ ?_ ?_ f
    · intro r
      change A*φ (ContinuousMap.const S r)=ψ (ContinuousMap.const S r)*A
      rw [show ContinuousMap.const S r=algebraMap ℝ C(S,ℝ) r from rfl,AlgHomClass.commutes,AlgHomClass.commutes]
      exact (Algebra.commutes r A).symm
    · change A*φ ((ContinuousMap.id ℝ).restrict S)=ψ ((ContinuousMap.id ℝ).restrict S)*A
      rw [show φ ((ContinuousMap.id ℝ).restrict S)=B from cfcHomSuperset_id _ hBS,
        show ψ ((ContinuousMap.id ℝ).restrict S)=C from cfcHomSuperset_id _ hCS]
      exact hABC
    · change A*φ (star ((ContinuousMap.id ℝ).restrict S))=ψ (star ((ContinuousMap.id ℝ).restrict S))*A
      rw [map_star,map_star,show φ ((ContinuousMap.id ℝ).restrict S)=B from cfcHomSuperset_id _ hBS,
        show ψ ((ContinuousMap.id ℝ).restrict S)=C from cfcHomSuperset_id _ hCS,hB.star_eq,hC.star_eq]
      exact hABC
    · intro f h hf hh
      change A*φ (f+h)=ψ (f+h)*A
      change A*φ f=ψ f*A at hf
      change A*φ h=ψ h*A at hh
      rw [map_add,map_add,mul_add,add_mul,hf,hh]
    · intro f h hf hh
      change A*φ (f*h)=ψ (f*h)*A
      change A*φ f=ψ f*A at hf
      change A*φ h=ψ h*A at hh
      rw [map_mul,map_mul,←mul_assoc,hf,mul_assoc,hh,←mul_assoc]
    · intro f hf
      exact hClosed.mem_of_frequently_of_tendsto hf tendsto_id
  let G:C(S,ℝ):=⟨_,hg.continuousOn.restrict⟩
  have hφ:φ G=cfc g B:=by rw [cfc_apply g B _ hg.continuousOn];rfl
  have hψ:ψ G=cfc g C:=by rw [cfc_apply g C _ hg.continuousOn];rfl
  have hh:=hAll G
  change A*φ G=ψ G*A at hh
  rwa [hφ,hψ] at hh

def cycleRegularizer (r:ℝ)(n:ℕ)(t:ℝ):ℝ :=
  (max t 0)^r/(max t 0+1/((n:ℝ)+1))

lemma cycleRegularizer_nonneg (r:ℝ)(n:ℕ)(t:ℝ):0≤cycleRegularizer r n t := by
  unfold cycleRegularizer
  apply div_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
  positivity

lemma cycleRegularizer_continuous {r:ℝ}(hr:0<r)(n:ℕ):
    Continuous (cycleRegularizer r n) := by
  unfold cycleRegularizer
  exact ((Real.continuous_rpow_const hr.le).comp (continuous_id.max continuous_const)).div
    (by fun_prop) (fun x=>by have h:0≤ max x 0:=le_max_right _ _;positivity)

lemma cycleRegularized_cfc_tendsto (A:HOp H)(hA:0≤A) {r:ℝ}(hr:0<r):
    Tendsto (fun n:ℕ=>cfc (fun t:ℝ=>t*cycleRegularizer r n t) A) atTop
      (𝓝 (cfc (fun t:ℝ=>t^r) A)) := by
  let hS:=IsSelfAdjoint.of_nonneg hA
  let F (n:ℕ):C(spectrum ℝ A,ℝ):=
    ⟨fun t=>t.val*cycleRegularizer r n t.val,
      (continuous_id.mul (cycleRegularizer_continuous hr n)).comp continuous_subtype_val⟩
  let f:C(spectrum ℝ A,ℝ):=⟨fun t=>t.val^r,(Real.continuous_rpow_const hr.le).comp continuous_subtype_val⟩
  have hMono:Monotone F:=by
    intro n m hnm t
    have ht:0≤t.val:=spectrum_nonneg_of_nonneg hA t.property
    change t.val*cycleRegularizer r n t.val≤t.val*cycleRegularizer r m t.val
    apply mul_le_mul_of_nonneg_left _ ht
    unfold cycleRegularizer
    rw [max_eq_left ht]
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg ht _)
    · positivity
    · apply add_le_add_right
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  have hPt (t:spectrum ℝ A):Tendsto (fun n=>F n t) atTop (𝓝 (f t)) := by
    have ht:0≤t.val:=spectrum_nonneg_of_nonneg hA t.property
    change Tendsto (fun n:ℕ=>t.val*cycleRegularizer r n t.val) atTop (𝓝 (t.val^r))
    by_cases hz:t.val=0
    · simp [hz,Real.zero_rpow hr.ne']
    · unfold cycleRegularizer
      rw [max_eq_left ht]
      have he:Tendsto (fun n:ℕ=>t.val+1/((n:ℝ)+1)) atTop (𝓝 (t.val+0)):=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at he
      have hh:Tendsto (fun n:ℕ=>t.val*(t.val^r/(t.val+1/((n:ℝ)+1)))) atTop (𝓝 (t.val*(t.val^r/t.val))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.div he hz)
      convert hh using 1
      field_simp
  have hLim:=ContinuousMap.tendsto_of_monotone_of_pointwise hMono hPt
  have h: Tendsto (fun n=>(cfcHom (R:=ℝ) hS) (F n)) atTop (𝓝 ((cfcHom (R:=ℝ) hS) f)):=
    (cfcHom_continuous hS).continuousAt.tendsto.comp hLim
  have hE (n:ℕ):cfc (fun t:ℝ=>t*cycleRegularizer r n t) A=(cfcHom (R:=ℝ) hS) (F n):=
    cfc_apply _ _ hS (continuous_id.mul (cycleRegularizer_continuous hr n)).continuousOn
  have hf:cfc (fun t:ℝ=>t^r) A=(cfcHom (R:=ℝ) hS) f:=
    cfc_apply _ _ hS (Real.continuous_rpow_const hr.le).continuousOn
  simpa only [←hE,←hf] using h

lemma cycleRegularized_le (A:HOp H)(hA:0≤A) {r:ℝ}(hr:0<r)(n:ℕ):
    cfc (fun t:ℝ=>t*cycleRegularizer r n t) A≤cfc (fun t:ℝ=>t^r) A := by
  apply (cfc_le_iff _ _ A (continuous_id.mul (cycleRegularizer_continuous hr n)).continuousOn
    (Real.continuous_rpow_const hr.le).continuousOn (IsSelfAdjoint.of_nonneg hA)).mpr
  intro t ht
  have ht0:0≤t:=spectrum_nonneg_of_nonneg hA ht
  change t * (max t 0 ^ r / (max t 0 + 1 / ((n:ℝ)+1))) ≤ t^r
  rw [max_eq_left ht0,←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  change t*t^r≤t^r*(t+1/((n:ℝ)+1))
  rw [mul_add,mul_comm t]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg ht0 r) (by positivity))
end Generic

section Trace
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- True trace cyclic equality for each strictly positive spectral power,
on every bounded member of the actual spatial group VN. The regularized
powers are obtained from W*W and WW* and normality; p<2 is included. -/
theorem localizedTraceWeight_power_cycle (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) {r:ℝ}(hr:0<r):
    localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) (star T*T))=
      localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) (T*star T)) := by
  let B:=star T*T
  let C:=T*star T
  have hB:0≤B:=star_mul_self_nonneg T
  have hC:0≤C:=mul_star_self_nonneg T
  have hBm:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT
  have hCm:C∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ hT (tensorVN_star_mem_general D hD T hT)
  let Bn(n:ℕ):=cfc (fun t:ℝ=>t*cycleRegularizer r n t) B
  let Cn(n:ℕ):=cfc (fun t:ℝ=>t*cycleRegularizer r n t) C
  have hEq (n:ℕ):localizedTraceWeight D hD (Bn n)=localizedTraceWeight D hD (Cn n) := by
    let g:=cycleRegularizer r n
    let q:ℝ→ℝ:=fun t=>Real.sqrt (g t)
    have hg:Continuous g:=cycleRegularizer_continuous hr n
    have hq:Continuous q:=Real.continuous_sqrt.comp hg
    let W:=T*cfc q B
    have hW:W∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      actual_bicomm_mul _ hT (tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) q hq)
    have hQ:IsSelfAdjoint (cfc q B):=cfc_predicate _ _
    have hQQ:cfc q B*cfc q B=cfc g B:=by
      rw [←cfc_mul q q B hq.continuousOn hq.continuousOn]
      exact cfc_congr (fun t ht=>Real.mul_self_sqrt (cycleRegularizer_nonneg _ _ _))
    have hComm:Commute (cfc q B) B:=(commute_real_cfc B B (IsSelfAdjoint.of_nonneg hB) (Commute.refl _) q hq).symm
    have hInt:T*cfc g B=cfc g C*T:=actual_cfc_intertwine T B C (IsSelfAdjoint.of_nonneg hB)
      (IsSelfAdjoint.of_nonneg hC) (by simp [B,C,mul_assoc]) g hg
    have hWB:star W*W=Bn n:=by
      change star (T*cfc q B)*(T*cfc q B)=_
      rw [StarMul.star_mul,hQ.star_eq,←mul_assoc (cfc q B*star T),mul_assoc (cfc q B) (star T) T]
      change (cfc q B*B)*cfc q B=_
      rw [hComm.eq,mul_assoc,hQQ]
      calc
        B*cfc g B=cfc (fun t:ℝ=>t) B*cfc g B:=by rw [cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB)]
        _=Bn n:=(cfc_mul (fun t:ℝ=>t) g B continuous_id.continuousOn hg.continuousOn).symm
    have hWC:W*star W=Cn n:=by
      change (T*cfc q B)*star (T*cfc q B)=_
      rw [StarMul.star_mul,hQ.star_eq,mul_assoc T,←mul_assoc (cfc q B),hQQ,
        ←mul_assoc T,hInt,mul_assoc]
      change cfc g C*C=_
      calc
        cfc g C*C=cfc g C*cfc (fun t:ℝ=>t) C:=by rw [cfc_id' ℝ C (IsSelfAdjoint.of_nonneg hC)]
        _=cfc (fun t:ℝ=>g t*t) C:=(cfc_mul g (fun t:ℝ=>t) C hg.continuousOn continuous_id.continuousOn).symm
        _=Cn n:=cfc_congr (fun t ht=>mul_comm _ _)
    rw [←hWB,←hWC]
    exact localizedTraceWeight_tracial_general D hD W hW
  have hBn:Tendsto Bn atTop (𝓝 (cfc (fun t:ℝ=>t^r) B)):=cycleRegularized_cfc_tendsto B hB hr
  have hCn:Tendsto Cn atTop (𝓝 (cfc (fun t:ℝ=>t^r) C)):=cycleRegularized_cfc_tendsto C hC hr
  have hEval (v:orbitHilbert (Γ:=Γ) D):Continuous (fun A:OrbitOp (Γ:=Γ) D=>A v):=
    (ContinuousLinearMap.apply ℂ (orbitHilbert (Γ:=Γ) D) v).continuous
  have hDom (A A':OrbitOp (Γ:=Γ) D)(h:A≤A')(v:orbitHilbert (Γ:=Γ) D):
      Complex.re ⟪v,A v⟫_ℂ≤Complex.re ⟪v,A' v⟫_ℂ:=by
    have hh:=actual_positive_quad (A'-A) (sub_nonneg.mpr h) v
    rw [_root_.sub_apply,inner_sub_right,Complex.sub_re] at hh
    exact sub_nonneg.mp hh
  have hL:=localizedTraceWeight_normal D hD atTop Bn _ (fun n v=>hDom _ _ (cycleRegularized_le B hB hr n) v)
    (fun v=>(hEval v).continuousAt.tendsto.comp hBn)
  have hR:=localizedTraceWeight_normal D hD atTop Cn _ (fun n v=>hDom _ _ (cycleRegularized_le C hC hr n) v)
    (fun v=>(hEval v).continuousAt.tendsto.comp hCn)
  change localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) B)=localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) C)
  rw [hL,hR]
  simp_rw [hEq]
end Trace
end
end R407

end

/-! ## R407.ActualLocalGeneralCompression -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

lemma normalized_local_sum_le_trace {I:Type*}[Fintype I] (ι:I↪Γ)
    (A:OrbitOp (Γ:=Γ) D)(hA:0≤A)(hE0:volume (D∩E)≠0):
    ENNReal.ofReal ((volume (D∩E)).toReal *
      ∑i:I,Complex.re ⟪normalizedOrbitLocalBasis D hD E hE hEf (ι i),A (normalizedOrbitLocalBasis D hD E hE hEf (ι i))⟫_ℂ)
      ≤localizedTraceWeight D hD A := by
  let S:localizedE d:=⟨E,hE,hEf⟩
  rw [Finset.mul_sum]
  simp_rw [normalized_local_quad D hD E hE hEf A hE0]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>actual_positive_quad A hA _)]
  let f:Γ→ℝ≥0∞:=fun t=>ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD E hE hEf t,A (orbitLocalBasis D hD E hE hEf t)⟫_ℂ)
  change (∑i:I,f (ι i))≤_
  rw [←Finset.sum_map Finset.univ ι f]
  change localTraceSum D hD A S (Finset.univ.map ι)≤_
  exact (le_iSup (localTraceSum D hD A S) _).trans (le_iSup (fun S=>⨆F,localTraceSum D hD A S F) S)

/-- Actual all-p≥1 finite average compression bound, for ALL bounded
operators in the true spatial VN. Both nonselfadjoint sides are genuine
CFC trace powers; equality follows from the proved trace cycle. -/
theorem actual_local_compression_trace_budget {I:Type*}[Fintype I] (ι:I↪Γ)
    (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:1≤p)(hE0:volume (D∩E)≠0):
    ENNReal.ofReal ((volume (D∩E)).toReal*(finiteSchatten p (localAverageCompression D hD E hE hEf ι T))^p)≤
      localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) := by
  let v:=fun i=>normalizedOrbitLocalBasis D hD E hE hEf (ι i)
  let B:=cfc (fun t:ℝ=>t^(p/2)) (star T*T)
  let C:=cfc (fun t:ℝ=>t^(p/2)) (T*star T)
  have hB:0≤B:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) ht) _)
  have hC:0≤C:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (mul_star_self_nonneg T) ht) _)
  let a:= (volume (D∩E)).toReal*(finiteSchatten p (localAverageCompression D hD E hE hEf ι T))^p
  let b:= (volume (D∩E)).toReal*∑i:I,Complex.re ⟪v i,B (v i)⟫_ℂ
  let c:= (volume (D∩E)).toReal*∑i:I,Complex.re ⟪v i,C (v i)⟫_ℂ
  have ha:0≤a:=mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _)
  have hb:0≤b:=mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun i _=>actual_positive_quad B hB _))
  have hc:0≤c:=mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun i _=>actual_positive_quad C hC _))
  have h:=actual_general_compression_budget v (normalizedOrbitLocalBasis_orthonormal D hD E hE hEf ι hE0) T hp
  change 2*(finiteSchatten p (localAverageCompression D hD E hE hEf ι T))^p≤
    (∑i:I,Complex.re ⟪v i,C (v i)⟫_ℂ)+(∑i:I,Complex.re ⟪v i,B (v i)⟫_ℂ) at h
  have h2:2*a≤b+c:=by
    have he:=mul_le_mul_of_nonneg_left h (ENNReal.toReal_nonneg (a:=volume (D∩E)))
    unfold a b c
    linarith only [he]
  have h3:(2:ℝ≥0∞)*ENNReal.ofReal a≤localizedTraceWeight D hD B+localizedTraceWeight D hD C := by
    have ht:=ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add hb hc] at ht
    exact ht.trans (add_le_add (normalized_local_sum_le_trace D hD E hE hEf ι B hB hE0)
      (normalized_local_sum_le_trace D hD E hE hEf ι C hC hE0))
  have h4:localizedTraceWeight D hD B=localizedTraceWeight D hD C :=
    localizedTraceWeight_power_cycle D hD T hT (show 0<p/2 by linarith)
  rw [←h4,←two_mul] at h3
  have hInv : (2:ℝ≥0∞)⁻¹ * 2 = 1 := by
    rw [mul_comm,ENNReal.mul_inv_cancel]
    all_goals norm_num
  change ENNReal.ofReal a ≤ localizedTraceWeight D hD B
  calc ENNReal.ofReal a = ((2:ℝ≥0∞)⁻¹ * 2) * ENNReal.ofReal a := by rw [hInv,one_mul]
    _ = (2:ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal a) := mul_assoc _ _ _
    _ ≤ (2:ℝ≥0∞)⁻¹ * (2 * localizedTraceWeight D hD B) := by gcongr
    _ = localizedTraceWeight D hD B := by rw [←mul_assoc,hInv,one_mul]
end
end R407

end

/-! ## R407.ActualL2Intertwine -/

@[expose] public section
namespace R407
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ}

def productLabelMul (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C) :
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) →L[ℂ]
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) :=
  boundedMulOp (fun p:RealMat d×Γ=>m p.2)
    ((measurable_of_countable m).comp measurable_snd) (fun p=>hm p.2)

lemma productLabelMul_ae (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    (productLabelMul m hm f:RealMat d×Γ → ℂ)=ᵐ[volume.prod Measure.count] fun p=>m p.2*f p :=
  boundedMulOp_ae _ _ _ f

lemma fiberLp_labelMul (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) (g:Γ) :
    fiberLp volume (productLabelMul m hm f) g=m g • fiberLp volume f g := by
  have h := (counted_ae_eq volume (Lp.stronglyMeasurable (productLabelMul m hm f)).measurable
    (((measurable_of_countable m).comp measurable_snd).mul (Lp.stronglyMeasurable f).measurable)).mp
    (productLabelMul_ae m hm f) g
  apply Lp.ext
  filter_upwards [fiberLp_ae volume (productLabelMul m hm f) g,fiberLp_ae volume f g,
    Lp.coeFn_smul (m g) (fiberLp volume f g),h] with x h1 h2 h3 h4
  change fiberLp volume (productLabelMul m hm f) g x=(m g • fiberLp volume f g) x
  rw [h1,h3]
  change productLabelMul m hm f (x,g)=m g * fiberLp volume f g x
  rw [h4,h2]
  rfl

lemma partialCoefficients_LabelMul (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) (g:Γ) :
    partialCoefficients d (productLabelMul m hm f) g=m g • partialCoefficients d f g := by
  unfold partialCoefficients
  rw [fiberLp_labelMul m hm f g,LinearIsometryEquiv.map_smul]

variable (ρ:Γ →* Matrix.SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- The actual physical multiplication by the continuous constant-in-vector
symbol, on all Haar L² convolution vectors. -/
def haarLabelMul (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C) :
    HaarHilbert (actualHaar ρ) →L[ℂ] HaarHilbert (actualHaar ρ) :=
  (actualHaarToProduct ρ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((productLabelMul m hm).comp (actualHaarToProduct ρ).toContinuousLinearEquiv.toContinuousLinearMap)

lemma haarLabelMul_coords (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:HaarHilbert (actualHaar ρ)) :
    actualHaarToProduct ρ (haarLabelMul ρ m hm f)=productLabelMul m hm (actualHaarToProduct ρ f) := by
  change actualHaarToProduct ρ ((actualHaarToProduct ρ).symm _)=_
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem haarLabelMul_ae (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:HaarHilbert (actualHaar ρ)) :
    (haarLabelMul ρ m hm f:ActualG ρ→ℂ)=ᵐ[actualHaar ρ]
      fun x=>m (actualGCoords ρ x).2*f x := by
  let e:=actualGMeasEquiv ρ
  have he:=actualHaar_coords ρ
  have h1:=lpPullbackEquiv_ae e he (productLabelMul m hm (actualHaarToProduct ρ f))
  have h2:=he.quasiMeasurePreserving.ae (productLabelMul_ae m hm (actualHaarToProduct ρ f))
  have h3:=lpPullbackEquiv_ae e he (actualHaarToProduct ρ f)
  have hf:lpPullbackEquiv e he (actualHaarToProduct ρ f)=f :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [hf] at h3
  filter_upwards [h1,h2,h3] with x hx1 hx2 hx3
  change lpPullbackEquiv e he (productLabelMul m hm (actualHaarToProduct ρ f)) x=m (e x).2*f x
  rw [hx1,hx2,←hx3]

theorem haarLabelMul_phase_isometry (m:Γ→ℂ) (hm:∀g,‖m g‖=1)
    (f:HaarHilbert (actualHaar ρ)) :
    ‖haarLabelMul ρ m (fun g=>(hm g).le) f‖=‖f‖ := by
  rw [←(actualHaarToProduct ρ).norm_map,haarLabelMul_coords]
  have h:=boundedMulOp_norm (μ:=((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)))
    (fun p:RealMat d×Γ=>m p.2) ((measurable_of_countable m).comp measurable_snd)
    (fun p=>(hm p.2).le) (fun p=>hm p.2) (actualHaarToProduct ρ f)
  change ‖boundedMulOp _ _ _ (actualHaarToProduct ρ f)‖=‖f‖
  rw [h,LinearIsometryEquiv.norm_map]

/-- Genuine L² version of the intertwining in §4 on every Haar vector.
The actual physical coefficient multiplication becomes the Schur product
in every pair of countable orbit indices, almost everywhere over all V*. -/
theorem actual_L2_Schur_intertwine (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:HaarHilbert (actualHaar ρ)) (t s:Γ) :
    (fun x=>actualField ρ (fun g=>partialCoefficients d
      (actualHaarToProduct ρ (haarLabelMul ρ m hm f)) g) x t s)
    =ᵐ[volume] fun x=>m (t*s⁻¹)*actualField ρ
      (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s := by
  rw [haarLabelMul_coords]
  have h := Lp.coeFn_smul (m (t*s⁻¹)) (partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹))
  rw [←partialCoefficients_LabelMul m hm (actualHaarToProduct ρ f) (t*s⁻¹)] at h
  have hp:MeasurePreserving (realDualAct ρ t) volume volume:=betaAct_measurePreserving (ρ t)
  exact hp.quasiMeasurePreserving.ae h

end
end R407

end

/-! ## R407.ActualBlockCoefficient -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (E:Set (RealMat d)) (hE:MeasurableSet E)
variable {I:Type*} [Fintype I] (ι:I↪Γ)

def finiteBlockField (A:Matrix I I ℂ) (x:RealMat d) (t s:Γ) : ℂ :=
  ∑i:I,∑j:I, if x∈E∧t=ι i∧s=ι j then A i j else 0

include hE in
lemma finiteBlockField_measurable (A:Matrix I I ℂ) (t s:Γ) :
    Measurable (fun x=>finiteBlockField E ι A x t s) := by
  unfold finiteBlockField
  apply Finset.measurable_sum
  intro i hi
  apply Finset.measurable_sum
  intro j hj
  by_cases ht:t=ι i∧s=ι j
  · simpa [ht,Set.indicator] using! (measurable_const.indicator hE : Measurable (E.indicator (fun _=>A i j)))
  · simp [ht,measurable_const]

lemma finiteBlockField_inside (A:Matrix I I ℂ) (x:RealMat d) (hx:x∈E) (i j:I) :
    finiteBlockField E ι A x (ι i) (ι j)=A i j := by
  unfold finiteBlockField
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hx]
    · intro k hk hne; simp [ι.injective.eq_iff,Ne.symm hne]
    · simp
  · intro k hk hne; simp [ι.injective.eq_iff,Ne.symm hne]
  · simp

lemma finiteBlockField_outside (A:Matrix I I ℂ) (x:RealMat d) (t s:Γ)
    (h:x∉E∨t∉Set.range ι∨s∉Set.range ι) : finiteBlockField E ι A x t s=0 := by
  unfold finiteBlockField
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [if_neg]
  intro hp
  rcases h with hx|ht|hs
  · exact hx hp.1
  · exact ht ⟨i,hp.2.1.symm⟩
  · exact hs ⟨j,hp.2.2.symm⟩

lemma finiteBlockField_norm (A:Matrix I I ℂ) (x:RealMat d) (t s:Γ) :
    ‖finiteBlockField E ι A x t s‖≤∑i:I,∑j:I,‖A i j‖ := by
  unfold finiteBlockField
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  by_cases h:x∈E∧t=ι i∧s=ι j <;> simp [h]

lemma finiteBlockField_energy (A:Matrix I I ℂ) (x:RealMat d) :
    (∑'t:Γ,∑'s:Γ,‖finiteBlockField E ι A x t s‖ₑ^2)=
      E.indicator (fun _=>∑i:I,∑j:I,‖A i j‖ₑ^2) x := by
  by_cases hx:x∈E
  · let F:Finset Γ:=Finset.univ.map ι
    have hrow(t:Γ)(ht:t∉F): (∑'s:Γ,‖finiteBlockField E ι A x t s‖ₑ^2)=0 := by
      have ht':t∉Set.range ι:=by simpa [F] using ht
      simp_rw [finiteBlockField_outside E ι A x t _ (Or.inr (Or.inl ht')),enorm_zero,zero_pow (by norm_num:2≠0),tsum_zero]
    rw [tsum_eq_sum hrow,indicator_of_mem hx]
    rw [show F=Finset.univ.map ι from rfl,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    have hcol(s:Γ)(hs:s∉F):‖finiteBlockField E ι A x (ι i) s‖ₑ^2=0 := by
      have hs':s∉Set.range ι:=by simpa [F] using hs
      simp [finiteBlockField_outside E ι A x (ι i) s (Or.inr (Or.inr hs'))]
    rw [tsum_eq_sum hcol,show F=Finset.univ.map ι from rfl,Finset.sum_map]
    simp_rw [finiteBlockField_inside E ι A x hx]
  · simp_rw [finiteBlockField_outside E ι A x _ _ (Or.inl hx),enorm_zero,zero_pow (by norm_num:2≠0),tsum_zero]
    exact (indicator_of_notMem hx _).symm

lemma orbitOp_sum_ae {J:Type*} (F:Finset J) (B:J→OrbitOp (Γ:=Γ) D) (f:orbitHilbert (Γ:=Γ) D) :
    (((∑j∈F,B j) f):((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>∑j∈F,(B j f) p := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,_root_.zero_apply];exact Lp.coeFn_zero ℂ 2 _
  | @insert j F hj ih =>
    rw [Finset.sum_insert hj,_root_.add_apply]
    filter_upwards [ih,Lp.coeFn_add (B j f) ((∑i∈F,B i) f)] with p hp he
    change ((B j f)+((∑i∈F,B i) f)) p=_
    rw [he,Finset.sum_insert hj]
    change B j f p+((∑i∈F,B i) f) p=_
    rw [hp]

lemma localizedMatrixUnit_localBasis_ae (W:Set (RealMat d)) (hW:MeasurableSet W) (hWf:volume W<∞)
    (s t u:Γ) :
    (localizedMatrixUnit D hD E hE t u (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈W∧p.2=1 then
        (if p.1.1.val∈E∧p.1.2=t∧s=u then 1 else 0) else 0 := by
  let f:=orbitLocalBasis D hD W hW hWf s
  have hb:∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,p.1.2=t→
        f ((p.1.1,u),p.2)=(localizedBasisSet D W s).indicator (fun _=>1) ((p.1.1,u),p.2) := by
    have h:= (orbitShiftMap_preserving D hD (t*u⁻¹)).quasiMeasurePreserving.ae (orbitLocalBasis_ae D hD W hW hWf s)
    filter_upwards [h] with p hp hpt
    have htu:(t*u⁻¹)⁻¹*t=u:=by group
    simpa only [orbitShiftMap,hpt,htu] using hp
  filter_upwards [localizedMatrixUnit_ae D hD E hE t u f,hb] with p hp hb
  change localizedMatrixUnit D hD E hE t u f p=_
  rw [hp]
  by_cases h1:p.1.1.val∈E∧p.1.2=t
  · rw [if_pos h1,hb h1.2]
    by_cases h2:p.1.1.val∈W <;> by_cases h3:p.2=1 <;>
      by_cases h4:s=u <;> simp [localizedBasisSet,h1.1,h1.2,h2,h3,h4,eq_comm]
  · rw [if_neg h1]
    by_cases h2:p.1.1.val∈W∧p.2=1
    · rw [if_pos h2,if_neg (fun h=>h1 ⟨h.1,h.2.1⟩)]
    · simp [h2]

lemma finiteBlockOp_localBasis_ae (A:Matrix I I ℂ) (W:Set (RealMat d)) (hW:MeasurableSet W)
    (hWf:volume W<∞) (s:Γ) :
    (finiteBlockOp D hD E hE ι A (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈W∧p.2=1 then finiteBlockField E ι A p.1.1.val p.1.2 s else 0 := by
  let f:=orbitLocalBasis D hD W hW hWf s
  let U:=fun i j:I=>localizedMatrixUnit D hD E hE (ι i) (ι j)
  let B:=fun i j:I=>A i j • U i j
  have hs(i:I):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      ((∑j:I,B i j) f) p=∑j:I,(B i j f) p := orbitOp_sum_ae D Finset.univ (B i) f
  have hsm(i j:I):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      (B i j f) p=A i j*((U i j) f) p := by
    exact Lp.coeFn_smul (A i j) (U i j f)
  have hu(i j:I):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      (U i j f) p=if p.1.1.val∈W∧p.2=1 then
        (if p.1.1.val∈E∧p.1.2=ι i∧s=ι j then 1 else 0) else 0 :=
    localizedMatrixUnit_localBasis_ae D hD E hE W hW hWf s (ι i) (ι j)
  filter_upwards [orbitOp_sum_ae D Finset.univ (fun i=>∑j:I,B i j) f,
    ae_all_iff.mpr hs,ae_all_iff.mpr (fun i=>ae_all_iff.mpr (hsm i)),
    ae_all_iff.mpr (fun i=>ae_all_iff.mpr (hu i))] with p h1 h2 h3 h4
  change ((∑i:I,∑j:I,B i j) f) p=_
  rw [h1]
  simp_rw [h2,h3,h4]
  by_cases hx:p.1.1.val∈W∧p.2=1
  · simp only [hx,if_pos]
    unfold finiteBlockField
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:p.1.1.val∈E∧p.1.2=ι i∧s=ι j <;> simp [h]
  · simp [hx]

/-- The true finite spatial block coincides with the actual finite-label
coefficient convolution operator whenever its Fourier entries are the
recovered field. Equality uses faithfulness of the true localized trace. -/
theorem finiteBlock_actual_coeff_operator (A:Matrix I I ℂ)
    (a:Γ→RealMat d→ℂ) (ha:∀g,Measurable (a g)) (C:Γ→ℝ) (hC:∀g x,‖a g x‖≤C g)
    (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0)
    (hProof:∀x∈D,∀t s,actualField ρ a x t s=finiteBlockField E ι A x t s) :
    finiteOrbitOp ρ D hD a ha C hC F=finiteBlockOp D hD E hE ι A := by
  let T:=finiteOrbitOp ρ D hD a ha C hC F
  let S:=finiteBlockOp D hD E hE ι A
  have hT:=finiteOrbitOp_mem_tensor ρ D hD a ha C hC F
  have hS:=finiteBlockOp_mem D hD E hE ι A
  have hDiff:T-S∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    apply Set.mem_centralizer_iff.mpr
    intro B hB
    rw [mul_sub,sub_mul,Set.mem_centralizer_iff.mp hT B hB,Set.mem_centralizer_iff.mp hS B hB]
  have hBasis(W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
      (T-S) (orbitLocalBasis D hD W hW hWf s)=0 := by
    rw [_root_.sub_apply,sub_eq_zero]
    apply Lp.ext
    filter_upwards [finiteOrbitOp_localBasis_ae ρ D hD a ha C hC F hF W hW hWf s,
      finiteBlockOp_localBasis_ae D hD E hE ι A W hW hWf s] with p hp hq
    change T (orbitLocalBasis D hD W hW hWf s) p=S (orbitLocalBasis D hD W hW hWf s) p
    rw [hp,hq,hProof p.1.1.val p.1.1.property]
  have hZero:localizedTraceWeight D hD (star (T-S)*(T-S))=0 := by
    unfold localizedTraceWeight
    simp_rw [actual_square_inner,hBasis,norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero,Finset.sum_const_zero,iSup_const]
    exact le_antisymm (iSup_le (fun _=>le_rfl)) (zero_le)
  exact sub_eq_zero.mp (localizedTraceWeight_faithful D hD (T-S) hDiff hZero)


def finiteBlockLabels : Finset Γ :=
  (Finset.univ.product (Finset.univ:Finset I)).image (fun p:I×I=>ι p.1*(ι p.2)⁻¹)

lemma finiteBlock_recovered_support (A:Matrix I I ℂ) (e:D×Γ≃ᵐnonsingular d)
    (g:Γ) (hg:g∉finiteBlockLabels ι) (ξ:RealMat d) :
    recoveredCoeff e (finiteBlockField E ι A) g ξ=0 := by
  unfold recoveredCoeff
  split
  · rename_i hx
    let p:=e.symm ⟨ξ,hx⟩
    change finiteBlockField E ι A p.1.val p.2 (g⁻¹*p.2)=0
    unfold finiteBlockField
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    intro h
    apply hg
    apply Finset.mem_image.mpr
    refine ⟨(i,j),by simp,?_⟩
    change ι i*(ι j)⁻¹=g
    have hh:g⁻¹*ι i=ι j:=by simpa only [h.2.1] using h.2.2
    rw [←hh]
    group
  · rfl

lemma finiteBlock_recovered_bound (A:Matrix I I ℂ) (e:D×Γ≃ᵐnonsingular d)
    (g:Γ) (ξ:RealMat d) :
    ‖recoveredCoeff e (finiteBlockField E ι A) g ξ‖≤∑i:I,∑j:I,‖A i j‖ := by
  unfold recoveredCoeff
  split
  · exact finiteBlockField_norm E ι A _ _ _
  · simp only [norm_zero];positivity

variable (e:D×Γ≃ᵐnonsingular d)
variable (he:∀p:D×Γ,(e p).val=realDualAct ρ p.2 p.1.val)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

include he hdis in
/-- Actual finite block recovered coefficients are finite-label, uniformly
bounded, and in true Haar L². Their Fourier-side operator is literally the
genuine finite matrix unit operator, with no change to trace semantics. -/
theorem finiteBlock_true_Haar_witness (A:Matrix I I ℂ) (hED:E⊆D) (hEf:volume E<∞) :
    ∃ f:HaarHilbert (actualHaar ρ),
      (∀t s:Γ,(fun x=>actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s)
        =ᵐ[volume.restrict D] (fun x=>finiteBlockField E ι A x t s)) ∧
      finiteOrbitOp ρ D hD (recoveredCoeff e (finiteBlockField E ι A))
        (recoveredCoeff_measurable e _ (finiteBlockField_measurable E hE ι A))
        (fun _=>∑i:I,∑j:I,‖A i j‖)
        (fun g ξ=>finiteBlock_recovered_bound D E ι A e g ξ) (finiteBlockLabels ι)
      =finiteBlockOp D hD E hE ι A := by
  have hEfield:∫⁻x in D,∑'t:Γ,∑'s:Γ,‖finiteBlockField E ι A x t s‖ₑ^2 ∂volume<∞ := by
    simp_rw [finiteBlockField_energy E ι A]
    rw [lintegral_indicator hE,lintegral_const,Measure.restrict_restrict hE,Measure.restrict_apply_univ,inter_eq_left.mpr hED]
    apply ENNReal.mul_lt_top _ hEf
    exact ENNReal.sum_lt_top.mpr (fun i hi=>ENNReal.sum_lt_top.mpr (fun j hj=>ENNReal.pow_lt_top enorm_lt_top))
  obtain ⟨f,hf⟩:=actual_coefficient_recovery ρ hD e he hdis (finiteBlockField E ι A)
    (finiteBlockField_measurable E hE ι A) hEfield
  refine ⟨f,hf,?_⟩
  apply finiteBlock_actual_coeff_operator
  · exact fun g hg x=>finiteBlock_recovered_support D E ι A e g hg x
  · exact fun x hx t s=>recoveredCoeff_exact ρ e he (finiteBlockField E ι A) ⟨x,hx⟩ t s

end
end R407

end
