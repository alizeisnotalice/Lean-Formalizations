module

public import R407.ActualBlockCoefficient
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Data.ZMod.Basic
public import R407.ActualCornerWitness
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import R407.GPPWResolventBounds
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! ## R407.ActualSimpleBlockP -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable {I K:Type*} [Fintype I] [Fintype K] (ι:I↪Γ)
local instance : CStarAlgebra (Matrix I I ℂ) where

lemma localizedMatrixUnit_disjoint (E S:Set (RealMat d)) (hE:MeasurableSet E)
    (hS:MeasurableSet S) (hES:Disjoint E S) (t s u v:Γ) :
    localizedMatrixUnit D hD E hE t s*localizedMatrixUnit D hD S hS u v=0 := by
  ext f
  let U:=localizedMatrixUnit D hD S hS u v
  let V:=localizedMatrixUnit D hD E hE t s
  have hs:∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      p.1.2=t → U f ((p.1.1,s),p.2)=
        if p.1.1.val∈S∧s=u then f ((p.1.1,v),p.2) else 0 := by
    have h:=(orbitShiftMap_preserving D hD (t*s⁻¹)).quasiMeasurePreserving.ae (localizedMatrixUnit_ae D hD S hS u v f)
    filter_upwards [h] with p hp hpt
    have hts:(t*s⁻¹)⁻¹*t=s:=by group
    simpa only [orbitShiftMap,hpt,hts] using hp
  filter_upwards [localizedMatrixUnit_ae D hD E hE t s (U f),hs,
    Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p h1 h2 hz
  change V (U f) p=(0:orbitHilbert (Γ:=Γ) D) p
  rw [h1,hz]
  by_cases hp:p.1.1.val∈E∧p.1.2=t
  · rw [if_pos hp,h2 hp.2,if_neg (fun h=>Set.disjoint_left.mp hES hp.1 h.1)]
    rfl
  · simp [hp]

lemma finiteBlockOp_disjoint (E S:Set (RealMat d)) (hE:MeasurableSet E)
    (hS:MeasurableSet S) (hES:Disjoint E S) (A B:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι A*finiteBlockOp D hD S hS ι B=0 := by
  simp [finiteBlockOp,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    localizedMatrixUnit_disjoint D hD E S hE hS hES]
  have hz (c:ℂ) : c • (0:OrbitOp (Γ:=Γ) D)=0 := smul_zero (A := OrbitOp (Γ:=Γ) D) c
  simp_rw [hz,Finset.sum_const_zero]
  simp_rw [hz,Finset.sum_const_zero]

variable (S:K→Set (RealMat d)) (hm:∀k,MeasurableSet (S k))
variable (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))

def simpleBlockOp (A:K→Matrix I I ℂ) : OrbitOp (Γ:=Γ) D :=
  ∑k:K,finiteBlockOp D hD (S k) (hm k) ι (A k)

include hS in
lemma simpleBlockOp_mul (A B:K→Matrix I I ℂ) :
    simpleBlockOp D hD ι S hm (A*B)=simpleBlockOp D hD ι S hm A*simpleBlockOp D hD ι S hm B := by
  classical
  symm
  calc
    _=∑i:K,∑j:K,finiteBlockOp D hD (S i) (hm i) ι (A i)*finiteBlockOp D hD (S j) (hm j) ι (B j):=by
      unfold simpleBlockOp
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _=simpleBlockOp D hD ι S hm (A*B):=by
      unfold simpleBlockOp
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · exact (finiteBlockOp_mul D hD (S i) (hm i) ι (A i) (B i)).symm
      · intro j hj hji
        exact finiteBlockOp_disjoint D hD ι (S i) (S j) (hm i) (hm j) (hS (Ne.symm hji)) (A i) (B j)
      · simp

include hS in
def simpleBlockHom : (K→Matrix I I ℂ)→⋆ₙₐ[ℂ] OrbitOp (Γ:=Γ) D where
  toFun:=simpleBlockOp D hD ι S hm
  map_zero':=by simp [simpleBlockOp,finiteBlockOp_zero]
  map_add':=by intro A B;simp [simpleBlockOp,finiteBlockOp_add,Finset.sum_add_distrib]
  map_mul':=simpleBlockOp_mul D hD ι S hm hS
  map_smul':=by intro c A;simp [simpleBlockOp,finiteBlockOp_smul,Finset.smul_sum]
  map_star':=by
    intro A
    simp [simpleBlockOp,finiteBlockOp_star]
    exact (star_sum Finset.univ (fun k:K=>finiteBlockOp D hD (S k) (hm k) ι (A k))).symm

include hS in
lemma simpleBlockOp_cfc (A:K→Matrix I I ℂ) (hA:∀k,IsSelfAdjoint (A k)) (f:ℝ→ℝ)
    (hf:Continuous f) (hf0:f 0=0) :
    simpleBlockOp D hD ι S hm (fun k=>cfc f (A k))=
      cfc f (simpleBlockOp D hD ι S hm A) := by
  let φ:=simpleBlockHom D hD ι S hm hS
  let L:(K→Matrix I I ℂ)→ₗ[ℂ] OrbitOp (Γ:=Γ) D :=
    {toFun:=φ,map_add':=fun A B=>map_add φ A B,map_smul':=fun c A=>map_smul φ c A}
  have hφ:Continuous φ:=L.continuous_of_finiteDimensional
  have hA':IsSelfAdjoint A:=by
    change star A=A
    funext k
    exact (hA k).star_eq
  have hφA:IsSelfAdjoint (φ A):=hA'.map φ
  have hh:=φ.map_cfcₙ f A hf.continuousOn hf0 hφ hA' hφA
  rw [cfcₙ_map_pi (S:=ℂ) f A hf.continuousOn hA' hA] at hh
  simp_rw [cfcₙ_eq_cfc hf.continuousOn hf0] at hh
  exact hh

lemma actual_trace_nonnegative_sum {J:Type*} (F:Finset J) (B:J→OrbitOp (Γ:=Γ) D)
    (hMem:∀j∈F,B j∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hPos:∀j∈F,orbitNonnegative D (B j)):
    localizedTraceWeight D hD (∑j∈F,B j)=∑j∈F,localizedTraceWeight D hD (B j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [localizedTraceWeight_zero]
  | @insert j F hj ih =>
    simp only [Finset.sum_insert hj]
    have hmF(k: J)(hk:k∈F):B k∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      hMem k (Finset.mem_insert_of_mem hk)
    have hpF(k:J)(hk:k∈F):orbitNonnegative D (B k):=hPos k (Finset.mem_insert_of_mem hk)
    have hsumMem:(∑k∈F,B k)∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
      simpa only [one_smul] using actual_bicomm_sum_smul D hD F (fun _=>(1:ℂ)) B hmF
    have hsumPos:orbitNonnegative D (∑k∈F,B k):=by
      intro v
      simp only [_root_.sum_apply,inner_sum,Complex.re_sum]
      exact Finset.sum_nonneg (fun k hk=>hpF k hk v)
    rw [localizedTraceWeight_add D hD _ _ (hMem j (Finset.mem_insert_self _ _)) hsumMem
       (hPos j (Finset.mem_insert_self _ _)) hsumPos,ih hmF hpF]

/-- Real-valued p norm expression on the finite-trace core only. The
full weight remains ENNReal; this is never used for infinite-trace inputs. -/
def finiteOrbitTracePNorm (p:ℝ) (A:OrbitOp (Γ:=Γ) D) : ℝ :=
  (localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star A*A))).toReal^(1/p)

include ρ hDX hU hdis hS in
/-- The full actual operator trace norm on every finite disjoint simple
matrix field, all p>0, equals the integrated Schatten expression. -/
theorem actual_simpleBlock_pnorm (A:K→Matrix I I ℂ) {p:ℝ} (hp:0<p)
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    finiteOrbitTracePNorm D hD p (simpleBlockOp D hD ι S hm A)=
      actualSimpleSchatten (volume:Measure (RealMat d)) S A p := by
  let φ:=simpleBlockHom D hD ι S hm hS
  let B:K→Matrix I I ℂ:=star A*A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf0:f 0=0:=Real.zero_rpow (by positivity)
  have hB(k:K):IsSelfAdjoint (B k):=IsSelfAdjoint.star_mul_self (A k)
  have hφB:φ B=star (φ A)*φ A:=by rw [show B=star A*A from rfl,map_mul,map_star]
  have he:cfc f (star (φ A)*φ A)=∑k:K,cfc f
      (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k)) := by
    rw [←hφB]
    change cfc f (simpleBlockOp D hD ι S hm B)=_
    rw [←simpleBlockOp_cfc D hD ι S hm hS B hB f hf hf0]
    unfold simpleBlockOp
    apply Finset.sum_congr rfl
    intro k hk
    rw [finiteBlockOp_cfc D hD (S k) (hm k) ι (B k) (hB k) f hf hf0]
    change cfc f (finiteBlockOp D hD (S k) (hm k) ι (star (A k)*A k))=_
    rw [finiteBlockOp_mul,finiteBlockOp_star]
  let V:=fun k:K=>cfc f (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k))
  have hVMem(k:K):V k∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    have hM:=finiteBlockOp_mem D hD (S k) (hm k) ι (A k)
    apply tensor_cfc_mem_of_bicommutant
    · exact actual_bicomm_mul _ (tensorVN_star_mem D hD ρ hDX hU hdis _ hM) hM
    · exact IsSelfAdjoint.star_mul_self _
    · exact hf
  have hVPos(k:K):0≤V k := by
    apply cfc_nonneg
    intro x hx
    exact Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg _) hx) _
  change ((localizedTraceWeight D hD (cfc f (star (φ A)*φ A))).toReal)^(1/p)=_
  rw [he,actual_trace_nonnegative_sum D hD Finset.univ V (fun k _=>hVMem k)
    (fun k _ v=>actual_positive_quad (V k) (hVPos k) v)]
  simp_rw [V,show f=(fun t:ℝ=>t^(p/2)) from rfl,finiteBlock_actual_trace_pow ρ D hD hDX hU hdis _ _ ι _ hp (hSD _) (hSf _)]
  rw [actualSimpleSchatten_eq volume S A hp hS hm hSf]
  congr 1
  rw [ENNReal.toReal_sum (fun k hk=>ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSf k).ne)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ENNReal.toReal_mul]
  let w:ℝ:=∑i:I,Real.rpow ((Matrix.posSemidef_conjTranspose_mul_self (A k)).1.eigenvalues i) (p/2)
  have hw:0≤w:=Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self (A k)).eigenvalues_nonneg i) _)
  change (ENNReal.ofReal w).toReal*(volume (S k)).toReal=(volume (S k)).toReal*(w^(1/p))^p
  rw [ENNReal.toReal_ofReal hw,←Real.rpow_mul hw,show (1/p)*p=1 by field_simp,Real.rpow_one,mul_comm]


end
end R407

end

/-! ## R407.ActualBlockTracePGeneral -/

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
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E)
variable {I:Type*} [Fintype I] (ι:I↪Γ)
/-- Genuine all-p trace of the p/2 functional calculus of the square of a
single finite spatial matrix block (unnormalized trace). This is an actual
operator equality, not just the abstract finite matrix formula. -/
theorem finiteBlock_actual_trace_pow_general (A:Matrix I I ℂ) {p:ℝ} (hp:0<p)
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
  rw [←h1,localizedTraceWeight_tracial_general D hD W hW,h2]
  change localizedTraceWeight D hD (finiteBlockOp D hD E hE ι (Matrix.diagonal (fun i=>(b i:ℂ))))=_
  rw [actual_trace_diagonal_sum D hD E hE ι b hb hED hEf,ENNReal.ofReal_sum_of_nonneg (fun i _=>hb i)]

end
end R407

end

/-! ## R407.ActualSimpleBlockPGeneral -/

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
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable {I K:Type*} [Fintype I] [Fintype K] (ι:I↪Γ)
variable (S:K→Set (RealMat d)) (hm:∀k,MeasurableSet (S k))
variable (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))
include hS in
/-- The full actual operator trace norm on every finite disjoint simple
matrix field, all p>0, equals the integrated Schatten expression. -/
theorem actual_simpleBlock_pnorm_general (A:K→Matrix I I ℂ) {p:ℝ} (hp:0<p)
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    finiteOrbitTracePNorm D hD p (simpleBlockOp D hD ι S hm A)=
      actualSimpleSchatten (volume:Measure (RealMat d)) S A p := by
  let φ:=simpleBlockHom D hD ι S hm hS
  let B:K→Matrix I I ℂ:=star A*A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf0:f 0=0:=Real.zero_rpow (by positivity)
  have hB(k:K):IsSelfAdjoint (B k):=IsSelfAdjoint.star_mul_self (A k)
  have hφB:φ B=star (φ A)*φ A:=by rw [show B=star A*A from rfl,map_mul,map_star]
  have he:cfc f (star (φ A)*φ A)=∑k:K,cfc f
      (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k)) := by
    rw [←hφB]
    change cfc f (simpleBlockOp D hD ι S hm B)=_
    rw [←simpleBlockOp_cfc D hD ι S hm hS B hB f hf hf0]
    unfold simpleBlockOp
    apply Finset.sum_congr rfl
    intro k hk
    rw [finiteBlockOp_cfc D hD (S k) (hm k) ι (B k) (hB k) f hf hf0]
    change cfc f (finiteBlockOp D hD (S k) (hm k) ι (star (A k)*A k))=_
    rw [finiteBlockOp_mul,finiteBlockOp_star]
  let V:=fun k:K=>cfc f (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k))
  have hVMem(k:K):V k∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    have hM:=finiteBlockOp_mem D hD (S k) (hm k) ι (A k)
    apply tensor_cfc_mem_of_bicommutant
    · exact actual_bicomm_mul _ (tensorVN_star_mem_general D hD _ hM) hM
    · exact IsSelfAdjoint.star_mul_self _
    · exact hf
  have hVPos(k:K):0≤V k := by
    apply cfc_nonneg
    intro x hx
    exact Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg _) hx) _
  change ((localizedTraceWeight D hD (cfc f (star (φ A)*φ A))).toReal)^(1/p)=_
  rw [he,actual_trace_nonnegative_sum D hD Finset.univ V (fun k _=>hVMem k)
    (fun k _ v=>actual_positive_quad (V k) (hVPos k) v)]
  simp_rw [V,show f=(fun t:ℝ=>t^(p/2)) from rfl,finiteBlock_actual_trace_pow_general D hD _ _ ι _ hp (hSD _) (hSf _)]
  rw [actualSimpleSchatten_eq volume S A hp hS hm hSf]
  congr 1
  rw [ENNReal.toReal_sum (fun k hk=>ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSf k).ne)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ENNReal.toReal_mul]
  let w:ℝ:=∑i:I,Real.rpow ((Matrix.posSemidef_conjTranspose_mul_self (A k)).1.eigenvalues i) (p/2)
  have hw:0≤w:=Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self (A k)).eigenvalues_nonneg i) _)
  change (ENNReal.ofReal w).toReal*(volume (S k)).toReal=(volume (S k)).toReal*(w^(1/p))^p
  rw [ENNReal.toReal_ofReal hw,←Real.rpow_mul hw,show (1/p)*p=1 by field_simp,Real.rpow_one,mul_comm]


end
end R407

end

/-! ## R407.ActualAmplifiedOrbit -/

@[expose] public section
namespace R407
open MeasureTheory Set Filter Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {Γ K:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]

lemma actual_count_prod :
    (Measure.count:Measure Γ).prod (Measure.count:Measure K)=Measure.count := by
  apply Measure.ext_of_singleton
  intro p
  rw [←Set.singleton_prod_singleton,Measure.prod_prod]
  simp

/-- The explicit Hilbert space for a matrix amplification with a redundant
multiplicity copy of its finite index set. The last coordinate is untouched
by the amplified algebra and its trace fixes that coordinate at identity. -/
abbrev AmpTotal (D:Set (RealMat d)) (Γ K:Type*) := ((((D×Γ)×Γ)×K)×K)

def ampCountMeasure : Measure (AmpTotal D Γ K) :=
  ((orbitProductMeasure (Γ:=Γ) D).prod (Measure.count:Measure K)).prod Measure.count

def ampReassoc : ((D×(Γ×K))×(Γ×K))≃ᵐ AmpTotal D Γ K where
  toFun p:=((((p.1.1,p.1.2.1),p.2.1),p.1.2.2),p.2.2)
  invFun p:=((p.1.1.1.1,(p.1.1.1.2,p.1.2)),(p.1.1.2,p.2))
  left_inv:=by intro p;rcases p with ⟨⟨x,t,k⟩,r,l⟩;rfl
  right_inv:=by intro p;rcases p with ⟨⟨⟨⟨x,t⟩,r⟩,k⟩,l⟩;rfl
  measurable_toFun:=by
    change Measurable (fun p:((D×(Γ×K))×(Γ×K))=>((((p.1.1,p.1.2.1),p.2.1),p.1.2.2),p.2.2))
    fun_prop
  measurable_invFun:=by
    change Measurable (fun p:AmpTotal D Γ K=>((p.1.1.1.1,(p.1.1.1.2,p.1.2)),(p.1.1.2,p.2)))
    fun_prop

include hD in
theorem ampReassoc_preserving : MeasurePreserving (ampReassoc (Γ:=Γ) (K:=K) D)
    (orbitProductMeasure (Γ:=Γ×K) D) (ampCountMeasure (Γ:=Γ) (K:=K) D) := by
  let μ:=orbitDomainMeasure D
  let ν:Measure Γ:=Measure.count
  let κ:Measure K:=Measure.count
  letI:=orbitDomain_sigmaFinite D hD
  have hcount:ν.prod κ=(Measure.count:Measure (Γ×K)):=actual_count_prod
  have e1:=((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc).prod
    (MeasurePreserving.id (ν.prod κ))
  have e2:=measurePreserving_prodAssoc (μ.prod ν) κ (ν.prod κ)
  have e3:=(MeasurePreserving.id (μ.prod ν)).prod
    ((measurePreserving_prodAssoc κ ν κ).symm MeasurableEquiv.prodAssoc)
  have e4:=(MeasurePreserving.id (μ.prod ν)).prod
    ((Measure.measurePreserving_swap (μ:=κ) (ν:=ν)).prod (MeasurePreserving.id κ))
  have e5:=(measurePreserving_prodAssoc (μ.prod ν) (ν.prod κ) κ).symm MeasurableEquiv.prodAssoc
  have e6:=((measurePreserving_prodAssoc (μ.prod ν) ν κ).symm MeasurableEquiv.prodAssoc).prod (MeasurePreserving.id κ)
  have h:=e6.comp (e5.comp (e4.comp (e3.comp (e2.comp e1))))
  change MeasurePreserving (ampReassoc D) ((μ.prod (Measure.count:Measure (Γ×K))).prod Measure.count) (((μ.prod ν).prod ν).prod κ |>.prod κ)
  rw [←hcount]
  exact h

abbrev ampHilbert : Type _ := Lp ℂ 2 (ampCountMeasure (Γ:=Γ) (K:=K) D)

def ampCoordinateIso : ampHilbert (Γ:=Γ) (K:=K) D ≃ₗᵢ[ℂ] orbitHilbert (Γ:=Γ×K) D :=
  lpPullbackEquiv (ampReassoc D) (ampReassoc_preserving D hD)

/-- In genuine amplified Hilbert coordinates the actual product-label
matrix unit is precisely the original spatial row/column matrix unit
together with the extra finite matrix row/column; independent orbit and
finite multiplicity labels are unchanged. -/
theorem amp_matrixUnit_action (t s:Γ) (i j:K) (E:Set (RealMat d)) (hE:MeasurableSet E)
    (f:ampHilbert (Γ:=Γ) (K:=K) D) :
    ((ampCoordinateIso D hD).symm
      (localizedMatrixUnit D hD E hE (t,i) (s,j) (ampCoordinateIso D hD f)) :
      AmpTotal D Γ K→ℂ) =ᵐ[ampCountMeasure (Γ:=Γ) (K:=K) D]
      fun p=> if p.1.1.1.1.val∈E∧p.1.1.1.2=t∧p.1.2=i
        then f ((((p.1.1.1.1,s),p.1.1.2),j),p.2) else 0 := by
  let e:=ampReassoc (Γ:=Γ) (K:=K) D
  let h:=ampReassoc_preserving (Γ:=Γ) (K:=K) D hD
  let U:=ampCoordinateIso (Γ:=Γ) (K:=K) D hD
  let V:=localizedMatrixUnit D hD E hE (t,i) (s,j)
  have hBack:((U.symm (V (U f))):AmpTotal D Γ K→ℂ)=ᵐ[ampCountMeasure (Γ:=Γ) (K:=K) D]fun p=>V (U f) (e.symm p) := by
    have h0:=lpPullbackEquiv_ae e h (U.symm (V (U f)))
    change ((U (U.symm (V (U f)))):((D×(Γ×K))×(Γ×K))→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ×K) D] fun q=>U.symm (V (U f)) (e q) at h0
    rw [LinearIsometryEquiv.apply_symm_apply] at h0
    filter_upwards [(h.symm e).quasiMeasurePreserving.ae h0] with p hp
    simpa only [MeasurableEquiv.apply_symm_apply] using hp.symm
  have h1:=(h.symm e).quasiMeasurePreserving.ae (localizedMatrixUnit_ae D hD E hE (t,i) (s,j) (U f))
  have hf:=lpPullbackEquiv_ae e h f
  have hd:∀ᵐ q∂orbitProductMeasure (Γ:=Γ×K) D,
      q.1.2=(t,i) → U f ((q.1.1,(s,j)),q.2)=f (e ((q.1.1,(s,j)),q.2)) := by
    have hh:=(orbitShiftMap_preserving D hD ((t,i)*(s,j)⁻¹)).quasiMeasurePreserving.ae hf
    filter_upwards [hh] with q hq ht
    have hts:((t,i)*(s,j)⁻¹)⁻¹*(t,i)=(s,j):=by group
    simpa only [orbitShiftMap,ht,hts,U] using! hq
  have h2:=(h.symm e).quasiMeasurePreserving.ae hd
  filter_upwards [hBack,h1,h2] with p hb hu hf
  rw [hb,hu]
  have hpcoord:e.symm p=((p.1.1.1.1,(p.1.1.1.2,p.1.2)),(p.1.1.2,p.2)):=rfl
  rw [hpcoord] at hf ⊢
  by_cases hp:p.1.1.1.1.val∈E∧p.1.1.1.2=t∧p.1.2=i
  · have heq:(p.1.1.1.2,p.1.2)=(t,i):=Prod.ext hp.2.1 hp.2.2
    rw [if_pos ⟨hp.1,heq⟩,if_pos hp]
    exact hf heq
  · rw [if_neg (fun hh=>hp ⟨hh.1,congrArg Prod.fst hh.2,congrArg Prod.snd hh.2⟩),if_neg hp]

end
end R407

end

/-! ## R407.ActualAmplifiedNorm -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {Γ K:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]
variable {N:Type*} [Fintype N] {n l:ℕ}
variable (ι:Fin n↪Γ) (κ:Fin l↪K) (S:N→Set (RealMat d))
variable (hm:∀k,MeasurableSet (S k))

def amplifiedSimpleOp (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ) :
    ampHilbert (Γ:=Γ) (K:=K) D→L[ℂ]ampHilbert (Γ:=Γ) (K:=K) D :=
  conjugateOperator (ampCoordinateIso (Γ:=Γ) (K:=K) D hD).symm
    (simpleBlockOp D hD (ι.prodMap κ) S hm A)

def amplifiedSimpleTraceNorm (p:ℝ) (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ) : ℝ :=
  finiteOrbitTracePNorm (Γ:=Γ×K) D hD p
    (conjugateOperator (ampCoordinateIso (Γ:=Γ) (K:=K) D hD) (amplifiedSimpleOp D hD ι κ S hm A))

/-- The preceding actual product-label representation is, after true
measure-preserving Hilbert coordinate rearrangement, exactly the ordinary
finite matrix amplification with an untouched multiplicity label. Its
unnormalized actual trace norm on finite fields is therefore precisely
the amplified Schatten integral, with no multiplicity factor. -/
theorem amplifiedSimpleTraceNorm_eq (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ)
    {p:ℝ}(hp:0<p) (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    amplifiedSimpleTraceNorm D hD ι κ S hm p A=actualSimpleSchatten volume S A p := by
  unfold amplifiedSimpleTraceNorm amplifiedSimpleOp
  rw [conjugate_symm]
  exact actual_simpleBlock_pnorm_general D hD (ι.prodMap κ) S hm hS A hp hSD hSf

theorem actual_amplified_simple_schur_bound (m:Γ→ℂ) {p C:ℝ} (hp:0<p) (hC:0≤C)
    (hSchur:∀(A:Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤C*finiteSchatten p A)
    (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ)
    (hS:Pairwise (fun a b=>Disjoint (S a) (S b))) (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    amplifiedSimpleTraceNorm D hD ι κ S hm p (fun k=>schurAmplify m ι (A k))≤
      C*amplifiedSimpleTraceNorm D hD ι κ S hm p A := by
  rw [amplifiedSimpleTraceNorm_eq D hD ι κ S hm _ hp hS hSD hSf,
    amplifiedSimpleTraceNorm_eq D hD ι κ S hm _ hp hS hSD hSf]
  rw [actualSimpleSchatten_eq volume S _ hp hS hm hSf,actualSimpleSchatten_eq volume S _ hp hS hm hSf]
  have hpow : ∑k,(volume (S k)).toReal*(finiteSchatten p (schurAmplify m ι (A k)))^p ≤
      C^p * ∑k,(volume (S k)).toReal*(finiteSchatten p (A k))^p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have h1:=Real.rpow_le_rpow (finiteSchatten_nonneg p _) (hSchur (A k)) hp.le
    rw [Real.mul_rpow hC (finiteSchatten_nonneg p _)] at h1
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
  have hsum:0≤∑k,(volume (S k)).toReal*(finiteSchatten p (A k))^p :=
    Finset.sum_nonneg (fun k _=>mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))
  have h0:0≤∑k,(volume (S k)).toReal*(finiteSchatten p (schurAmplify m ι (A k)))^p :=
    Finset.sum_nonneg (fun k _=>mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))
  have h2:=Real.rpow_le_rpow h0 hpow (by positivity :0≤1/p)
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) hsum,←Real.rpow_mul hC,
    show p*(1/p)=1 by field_simp,Real.rpow_one] at h2
  exact h2

end
end R407

end

/-! ## R407.ActualEveryAmplification -/

@[expose] public section
namespace R407
open MeasureTheory Matrix Set
open scoped ENNReal ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable {N:Type*} [Fintype N] {n l:ℕ} [NeZero l]
variable (ι:Fin n↪Γ) (S:N→Set (RealMat d)) (hm:∀k,MeasurableSet (S k))

abbrev AmpCyclic (l:ℕ) := Multiplicative (ZMod l)
local instance : MeasurableSpace (AmpCyclic l) := ⊤
local instance : MeasurableSingletonClass (AmpCyclic l) := ⟨fun _=>trivial⟩
local instance : TopologicalSpace (AmpCyclic l) := ⊥
local instance : DiscreteTopology (AmpCyclic l) := ⟨rfl⟩
local instance : BorelSpace (AmpCyclic l) := ⟨borel_eq_top_of_discrete.symm⟩

def ampCyclicEquiv : Fin l≃AmpCyclic l := (ZMod.finEquiv l).toEquiv.trans Multiplicative.ofAdd

/-- Literal actual operator norm in each positive finite matrix dimension.
The cyclic labeling is only a bookkeeping permutation of its l indices. -/
def everyAmplifiedSimplePNorm (p:ℝ) (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ) : ℝ :=
  amplifiedSimpleTraceNorm D hD ι (ampCyclicEquiv (l:=l)).toEmbedding S hm p A

theorem everyAmplifiedSimplePNorm_eq (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ)
    {p:ℝ}(hp:0<p) (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    everyAmplifiedSimplePNorm D hD ι S hm p A=actualSimpleSchatten volume S A p :=
  amplifiedSimpleTraceNorm_eq D hD ι (ampCyclicEquiv (l:=l)).toEmbedding S hm A hp hS hSD hSf

theorem everyAmplifiedSimplePNorm_schur (m:Γ→ℂ) {p C:ℝ}(hp:0<p)(hC:0≤C)
    (hSchur:∀A:Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ,
      finiteSchatten p (schurAmplify m ι A)≤C*finiteSchatten p A)
    (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ)
    (hS:Pairwise (fun a b=>Disjoint (S a) (S b))) (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    everyAmplifiedSimplePNorm D hD ι S hm p (fun k=>schurAmplify m ι (A k))≤
      C*everyAmplifiedSimplePNorm D hD ι S hm p A :=
  actual_amplified_simple_schur_bound D hD ι (ampCyclicEquiv (l:=l)).toEmbedding S hm m hp hC hSchur A hS hSD hSf

end
end R407

end

/-! ## R407.ActualMatDilation -/

@[expose] public section
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology SchwartzMap
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
variable {d:ℕ}

def scaleVol (d:ℕ)(r:ℝ):ℝ:=r^(Module.finrank ℝ (RealMat d))
lemma scaleVol_pos {r:ℝ}(hr:0<r):0<scaleVol d r:=pow_pos hr _
lemma scaleVol_inv (r:ℝ):scaleVol d r⁻¹=(scaleVol d r)⁻¹:=inv_pow _ _
lemma scaleMap_volume {r:ℝ}(hr:0<r):Measure.map (fun x:RealMat d=>r•x) volume=
    ENNReal.ofReal ((scaleVol d r)⁻¹)•(volume:Measure (RealMat d)):=by
  rw [map_addHaar_smul volume hr.ne']
  congr 2
  exact abs_of_pos (inv_pos.mpr (scaleVol_pos (d:=d) hr))
lemma scaleQuasiPreserving {r:ℝ}(hr:0<r):QuasiMeasurePreserving (fun x:RealMat d=>r•x) volume volume:=by
  refine ⟨continuous_const_smul r|>.measurable.aemeasurable,?_⟩
  rw [scaleMap_volume hr]
  exact Measure.smul_absolutelyContinuous

lemma matRawScale_energy {r:ℝ}(hr:0<r)(f:MatL2 d):
    ∫⁻x:RealMat d,‖f (r•x)‖ₑ^2 ∂volume=
      ENNReal.ofReal ((scaleVol d r)⁻¹)*ENNReal.ofReal (‖f‖^2):=by
  have hm:Measurable (fun x:RealMat d=>‖f x‖ₑ^2):=(Lp.stronglyMeasurable f).measurable.enorm.pow_const 2
  rw [←lintegral_map hm (continuous_const_smul r).measurable,scaleMap_volume hr,lintegral_smul_measure,actualLp2_energy]
  rfl

/-- Actual scalar physical/frequency pullback on the full Lebesgue L²
space, with the exact Euclidean Jacobian in its norm. -/
def matRawScale (r:ℝ)(hr:0<r)(f:MatL2 d):MatL2 d:=
  (memLp2_of_energy ((Lp.stronglyMeasurable f).measurable.comp (continuous_const_smul r).measurable)
    (by change (∫⁻x:RealMat d,‖f (r•x)‖ₑ^2∂volume)<∞;rw [matRawScale_energy hr f];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).toLp (fun x=>f (r•x))
lemma matRawScale_ae (r:ℝ)(hr:0<r)(f:MatL2 d):(matRawScale r hr f:RealMat d→ℂ)=ᵐ[volume] fun x=>f (r•x):=
  MemLp.coeFn_toLp _
lemma matRawScale_norm (r:ℝ)(hr:0<r)(f:MatL2 d):
    ‖matRawScale r hr f‖=Real.sqrt ((scaleVol d r)⁻¹)*‖f‖:=by
  have he:=actualLp2_energy (matRawScale r hr f)
  have hE:(fun x:RealMat d=>‖matRawScale r hr f x‖ₑ^2)=ᵐ[volume]fun x=>‖f (r•x)‖ₑ^2:=(matRawScale_ae r hr f).fun_comp (fun z:ℂ=>‖z‖ₑ^2)
  rw [lintegral_congr_ae hE,matRawScale_energy hr f] at he
  have hh:=congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have hroot:=congrArg Real.sqrt hh
  rw [Real.sqrt_mul (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_sq_eq_abs,abs_norm] at hroot
  exact hroot

lemma matRawScale_add (r:ℝ)(hr:0<r)(f g:MatL2 d):matRawScale r hr (f+g)=matRawScale r hr f+matRawScale r hr g:=by
  apply Lp.ext
  filter_upwards [matRawScale_ae r hr (f+g),matRawScale_ae r hr f,matRawScale_ae r hr g,
    Lp.coeFn_add (matRawScale r hr f) (matRawScale r hr g),
    (scaleQuasiPreserving (d:=d) hr).ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
  rw [h1,h4]
  change (f+g) (r•x)=matRawScale r hr f x+matRawScale r hr g x
  rw [h2,h3,h5]
  rfl
lemma matRawScale_smul (r:ℝ)(hr:0<r)(c:ℂ)(f:MatL2 d):matRawScale r hr (c•f)=c•matRawScale r hr f:=by
  apply Lp.ext
  filter_upwards [matRawScale_ae r hr (c•f),matRawScale_ae r hr f,Lp.coeFn_smul c (matRawScale r hr f),
    (scaleQuasiPreserving (d:=d) hr).ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
  rw [h1,h3]
  change (c•f) (r•x)=c•matRawScale r hr f x
  rw [h2,h4]
  rfl

def matRawScaleLinear (r:ℝ)(hr:0<r):MatL2 d→ₗ[ℂ]MatL2 d where
  toFun:=matRawScale r hr
  map_add':=matRawScale_add r hr
  map_smul':=matRawScale_smul r hr
def matRawScaleL (r:ℝ)(hr:0<r):MatL2 d→L[ℂ]MatL2 d:=
  (matRawScaleLinear r hr).mkContinuous (Real.sqrt ((scaleVol d r)⁻¹)) (fun f=>(matRawScale_norm r hr f).le)

lemma matPairing_scale_cancel (r:ℝ)(hr:0<r)(x ξ:RealMat d):
    matPairing (r•x) (r⁻¹•ξ)=matPairing x ξ:=by
  unfold matPairing
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

lemma matFourierIntegral_scale (r:ℝ)(hr:0<r)(f:RealMat d→ℂ)(ξ:RealMat d):
    matFourierIntegral (fun x=>f (r•x)) ξ=((scaleVol d r)⁻¹:ℂ)*matFourierIntegral f (r⁻¹•ξ):=by
  unfold matFourierIntegral
  let g:=fun x:RealMat d=>Complex.exp ((-2*Real.pi*matPairing x (r⁻¹•ξ):ℝ)*Complex.I)*f x
  have he:(fun x:RealMat d=>Complex.exp ((-2*Real.pi*matPairing x ξ:ℝ)*Complex.I)*f (r•x))=fun x=>g (r•x):=by
    funext x
    unfold g
    rw [matPairing_scale_cancel r hr x ξ]
  rw [he,integral_comp_smul_of_nonneg volume g r (hR:=hr.le),RCLike.real_smul_eq_coe_mul]
  change (((scaleVol d r)⁻¹:ℝ):ℂ)*(∫ x,g x)=((scaleVol d r:ℝ):ℂ)⁻¹*(∫ x,g x)
  rw [Complex.ofReal_inv]
end
end R407

end

/-! ## R407.ActualDilationCovariance -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology SchwartzMap
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {d:ℕ}

def matScaleSchwartz (r:ℝ)(hr:0<r)(f:𝓢(R493.DVec (d*d),ℂ)):𝓢(R493.DVec (d*d),ℂ):=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ((LinearEquiv.smulOfNeZero (K:=ℝ) (M:=R493.DVec (d*d)) r hr.ne').toContinuousLinearEquiv) f
lemma matScaleSchwartz_apply (r:ℝ)(hr:0<r)(f:𝓢(R493.DVec (d*d),ℂ))(x:RealMat d):
    matScaleSchwartz r hr f (matEuclidean d x)=f (matEuclidean d (r•x)):=by
  change f (r•matEuclidean d x)=_
  rw [(matEuclidean d).map_smul]

lemma matRawScale_on_schwartz (r:ℝ)(hr:0<r)(f:𝓢(R493.DVec (d*d),ℂ)):
    matRawScale r hr (matSchwartzEmbed f)=matSchwartzEmbed (matScaleSchwartz r hr f):=by
  apply Lp.ext
  filter_upwards [matRawScale_ae r hr (matSchwartzEmbed f),
    (scaleQuasiPreserving (d:=d) hr).ae (matSchwartzEmbed_ae f),matSchwartzEmbed_ae (matScaleSchwartz r hr f)] with x h1 h2 h3
  rw [h1,h2,h3,matScaleSchwartz_apply]

lemma matDilation_covariance_schwartz (r:ℝ)(hr:0<r)(f:𝓢(R493.DVec (d*d),ℂ)):
    matFourierL2 d (matRawScale r hr (matSchwartzEmbed f))=
      ((scaleVol d r)⁻¹:ℂ)•matRawScale r⁻¹ (inv_pos.mpr hr) (matFourierL2 d (matSchwartzEmbed f)):=by
  rw [matRawScale_on_schwartz]
  let a:=matFourierL2 d (matSchwartzEmbed f)
  apply Lp.ext
  filter_upwards [matFourierL2_on_schwartz (matScaleSchwartz r hr f),
    Lp.coeFn_smul ((scaleVol d r)⁻¹:ℂ) (matRawScale r⁻¹ (inv_pos.mpr hr) a),matRawScale_ae r⁻¹ (inv_pos.mpr hr) a,
    (scaleQuasiPreserving (d:=d) (inv_pos.mpr hr)).ae (matFourierL2_on_schwartz f)] with x h1 h2 h3 h4
  change matFourierL2 d (matSchwartzEmbed (matScaleSchwartz r hr f)) x=(((scaleVol d r)⁻¹:ℂ)•matRawScale r⁻¹ (inv_pos.mpr hr) a) x
  rw [h1,h2]
  change matFourierIntegral _ x=((scaleVol d r)⁻¹:ℂ)*matRawScale r⁻¹ (inv_pos.mpr hr) a x
  rw [h3,h4]
  simp_rw [matScaleSchwartz_apply]
  exact matFourierIntegral_scale r hr (fun y:RealMat d=>f (matEuclidean d y)) x

/-- Actual unitary Fourier transform conjugates physical pullback by
positive r to frequency pullback by 1/r with the exact Lebesgue Jacobian. -/
theorem matDilation_covariance (r:ℝ)(hr:0<r)(f:MatL2 d):
    matFourierL2 d (matRawScale r hr f)=((scaleVol d r)⁻¹:ℂ)•matRawScale r⁻¹ (inv_pos.mpr hr) (matFourierL2 d f):=by
  let S:=matRawScaleL (d:=d) r hr
  let U:=matRawScaleL (d:=d) r⁻¹ (inv_pos.mpr hr)
  have h := matSchwartzEmbed_dense (d:=d)
  exact congrFun (h.equalizer ((matFourierL2 d).continuous.comp S.continuous)
    (continuous_const_smul ((scaleVol d r)⁻¹:ℂ) |>.comp (U.continuous.comp (matFourierL2 d).continuous))
    (funext (fun s=>matDilation_covariance_schwartz r hr s))) f
end
end R407

end

/-! ## R407.ActualStrongCFC -/

@[expose] public section
namespace R407
open Filter Set MeasureTheory Polynomial
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus Polynomial
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {J:Type*}(l:Filter J)

lemma actual_strong_mul (A B:J→HOp H)(A0 B0:HOp H){C:ℝ}(hC:0≤C)
    (hA:∀ᶠ j in l,‖A j‖≤C)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v)))
    (hb:∀v,Tendsto (fun j=>B j v) l (𝓝 (B0 v))) (v:H):
    Tendsto (fun j=>(A j*B j) v) l (𝓝 ((A0*B0) v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hA,Metric.tendsto_nhds.mp (ha (B0 v)) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (hb v) (ε/(2*(C+1))) (by positivity)] with j hc h1 h2
  rw [dist_eq_norm] at h1 h2 ⊢
  change ‖A j (B j v)-A0 (B0 v)‖<ε
  have he:A j (B j v)-A0 (B0 v)=A j (B j v-B0 v)+(A j (B0 v)-A0 (B0 v)):=by
    rw [map_sub];abel
  rw [he]
  apply (norm_add_le _ _).trans_lt
  have h3:‖A j (B j v-B0 v)‖≤C*‖B j v-B0 v‖:=
    ((A j).le_opNorm _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have h4:‖A j (B j v-B0 v)‖<ε/2:=by
    apply h3.trans_lt
    have hn:‖B j v-B0 v‖≥0:=norm_nonneg _
    have hd:= (lt_div_iff₀ (show 0<2*(C+1) by positivity)).mp h2
    nlinarith
  linarith

lemma actual_strong_pow (A:J→HOp H)(A0:HOp H){C:ℝ}(hC:0≤C)(hA:∀ᶠ j in l,‖A j‖≤C)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v))) (k:ℕ)(v:H):
    Tendsto (fun j=>(A j^k) v) l (𝓝 ((A0^k) v)) := by
  induction k generalizing v with
  | zero=>simp [tendsto_const_nhds]
  | succ k ih=>
    simp_rw [pow_succ']
    exact actual_strong_mul l A (fun j=>A j^k) A0 (A0^k) hC hA ha ih v

lemma actual_strong_polynomial (A:J→HOp H)(A0:HOp H){C:ℝ}(hC:0≤C)(hA:∀ᶠ j in l,‖A j‖≤C)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v))) (q:ℝ[X])(v:H):
    Tendsto (fun j=>(aeval (A j) q) v) l (𝓝 ((aeval A0 q) v)) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr=>
    simpa only [map_add,_root_.add_apply] using hq.add hr
  | monomial n r=>
    simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,_root_.smul_apply]
    exact (actual_strong_pow l A A0 hC hA ha n v).const_smul r

lemma actual_cfc_poly_near (A:HOp H)(hA:IsSelfAdjoint A)(C:ℝ)(hC:‖A‖≤C)
    (f:ℝ→ℝ)(hf:Continuous f)(q:ℝ[X]) {η:ℝ}(hη:0≤η)
    (hq:∀x∈Icc (-C) C,|q.eval x-f x|<η):
    ‖aeval A q-cfc f A‖≤η := by
  by_cases hn:Nontrivial H
  · letI:=hn
    rw [←cfc_polynomial q A hA,←cfc_sub q.eval f A q.continuous.continuousOn hf.continuousOn]
    apply norm_cfc_le hη
    intro x hx
    have hnorm:‖x‖≤C:=(spectrum.norm_le_norm_of_mem hx).trans hC
    change |x|≤C at hnorm
    have hmem:x∈Icc (-C) C:=abs_le.mp hnorm
    exact (hq x hmem).le
  · letI:Subsingleton H:=not_nontrivial_iff_subsingleton.mp hn
    have he:aeval A q=cfc f A:=ContinuousLinearMap.ext (fun x=>Subsingleton.elim _ _)
    rw [he,sub_self,norm_zero]
    exact hη

/-- Genuine strong bounded selfadjoint CFC continuity, proved from
Weierstrass approximations, not from a falsely assumed operator norm
limit or a postulated measurable field model. -/
theorem actual_strong_real_cfc (A:J→HOp H)(A0:HOp H)(C:ℝ)(hC:0≤C)
    (hA:∀ᶠ j in l,‖A j‖≤C)(hA0:‖A0‖≤C)
    (hself:∀j,IsSelfAdjoint (A j))(hself0:IsSelfAdjoint A0)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v))) (f:ℝ→ℝ)(hf:Continuous f)(v:H):
    Tendsto (fun j=>cfc f (A j) v) l (𝓝 (cfc f A0 v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η:=ε/(3*(‖v‖+1))
  have hη:0<η:=by unfold η;positivity
  obtain ⟨q,hq⟩:=exists_polynomial_near_of_continuousOn (-C) C f hf.continuousOn η hη
  have h0:=actual_cfc_poly_near A0 hself0 C hA0 f hf q hη.le hq
  have hpoly:=actual_strong_polynomial l A A0 hC hA ha q v
  filter_upwards [hA,Metric.tendsto_nhds.mp hpoly (ε/3) (by positivity)] with j hj hj'
  have h1:=actual_cfc_poly_near (A j) (hself j) C hj f hf q hη.le hq
  have hd (Z:HOp H)(h:‖aeval Z q-cfc f Z‖≤η):
      dist (cfc f Z v) ((aeval Z q) v)≤η*‖v‖:=by
    rw [dist_comm,dist_eq_norm,←_root_.sub_apply]
    exact ((aeval Z q-cfc f Z).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have he1:=hd (A j) h1
  have he0:=hd A0 h0
  have hdη:η*‖v‖<ε/3:=by
    unfold η
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hh:=dist_triangle (cfc f (A j) v) ((aeval (A j) q) v) (cfc f A0 v)
  have hh2:=dist_triangle ((aeval (A j) q) v) ((aeval A0 q) v) (cfc f A0 v)
  rw [dist_comm ((aeval A0 q) v)] at hh2
  linarith

section Trace
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Lower semicontinuity of the actual trace for arbitrary strong
convergence. No domination or monotonicity assumption is needed. -/
theorem localizedTraceWeight_le_iSup_strong [l.NeBot]
    (Y:J→OrbitOp (Γ:=Γ) D)(B:OrbitOp (Γ:=Γ) D)
    (hStrong:∀v,Tendsto (fun j=>Y j v) l (𝓝 (B v))):
    localizedTraceWeight D hD B≤⨆j,localizedTraceWeight D hD (Y j) := by
  rw [localizedTraceWeight_eq]
  apply iSup_le
  intro S
  apply iSup_le
  intro F
  have hlim:Tendsto (fun j=>localTraceSum D hD (Y j) S F) l
      (𝓝 (localTraceSum D hD B S F)) := by
    unfold localTraceSum
    apply tendsto_finsetSum
    intro t ht
    let v:=orbitLocalBasis D hD S.val S.property.1 S.property.2 t
    exact (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_const.inner continuous_id))).continuousAt.tendsto.comp (hStrong v)
  apply le_of_tendsto' hlim
  intro i
  apply le_trans _ (le_iSup (fun i=>localizedTraceWeight D hD (Y i)) i)
  rw [localizedTraceWeight_eq]
  exact le_iSup_of_le S (le_iSup (localTraceSum D hD (Y i) S) F)
end Trace
end
end R407

end

/-! ## R407.ActualSpectralSupport -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
section Generic
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

lemma actual_commuting_positive_mul (A B:HOp H)(hA:0≤A)(hB:0≤B)(hAB:Commute A B):0≤A*B := by
  let Q:=cfc Real.sqrt A
  have hQ:IsSelfAdjoint Q:=cfc_predicate _ _
  have hQQ:Q*Q=A:=by
    unfold Q
    rw [←cfc_mul ..]
    have he:cfc (fun t:ℝ=>Real.sqrt t*Real.sqrt t) A=cfc (fun t:ℝ=>t) A:=
      cfc_congr (fun t ht=>Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA ht))
    rw [he,cfc_id' ℝ A (IsSelfAdjoint.of_nonneg hA)]
  have hQB:Commute Q B:=(commute_real_cfc A B (IsSelfAdjoint.of_nonneg hA) hAB.symm Real.sqrt Real.continuous_sqrt).symm
  have he:A*B=star Q*B*Q:=by
    calc
      A*B=Q*(Q*B):=by rw [←hQQ,mul_assoc]
      _=Q*(B*Q):=by rw [hQB.eq]
      _=star Q*B*Q:=by rw [hQ.star_eq,mul_assoc]
  rw [he]
  exact star_left_conjugate_nonneg hB Q

/-- Support transport by continuous functional calculus, including
nonprojection positive support carriers. -/
lemma actual_cfc_support (B Q:HOp H)(hB:IsSelfAdjoint B)(hQB:Q*B=B)
    (f:ℝ→ℝ)(hf:Continuous f)(hf0:f 0=0):
    Q*cfc f B=cfc f B := by
  have hh:(1-Q)*B=0*(1-Q):=by rw [sub_mul,one_mul,hQB,sub_self,zero_mul]
  have he:=actual_cfc_intertwine (1-Q) B 0 hB (IsSelfAdjoint.zero _) hh f hf
  rw [cfc_apply_zero,hf0,map_zero,zero_mul,sub_mul,one_mul,sub_eq_zero] at he
  exact he.symm

lemma actual_cfc_support_bound (B Q:HOp H)(hB:0≤B)(hQ:0≤Q)(hQB:Q*B=B)
    (f:ℝ→ℝ)(hf:Continuous f)(hf0:f 0=0){C:ℝ}
    (hF:∀t∈spectrum ℝ B,f t≤C):
    cfc f B≤(C:ℂ)•Q := by
  let A:=cfc f B
  have hQA:Q*A=A:=actual_cfc_support B Q (IsSelfAdjoint.of_nonneg hB) hQB f hf hf0
  have hSA:IsSelfAdjoint A:=cfc_predicate _ _
  have hComm:Commute Q A:=by
    change Q*A=A*Q
    rw [hQA]
    have he:=congrArg star hQA
    rw [StarMul.star_mul,hSA.star_eq,(IsSelfAdjoint.of_nonneg hQ).star_eq] at he
    exact he.symm
  have hb:C•(1:HOp H)-A≥0 := by
    have hc:cfc (fun _:ℝ=>C) B=(C:ℝ)•(1:HOp H):=by
      rw [cfc_const C B (IsSelfAdjoint.of_nonneg hB)]
      exact Algebra.algebraMap_eq_smul_one _
    apply sub_nonneg.mpr
    rw [←hc]
    exact (cfc_le_iff _ _ B hf.continuousOn continuous_const.continuousOn (IsSelfAdjoint.of_nonneg hB)).mpr hF
  have hComm':Commute Q (C•(1:HOp H)-A):=by
    change Q*(C•(1:HOp H)-A)=(C•(1:HOp H)-A)*Q
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hComm.eq]
  have h:=actual_commuting_positive_mul Q _ hQ hb hComm'
  rw [mul_sub,mul_smul_comm,mul_one,hQA] at h
  change 0≤(C:ℂ)•Q-A at h
  exact sub_nonneg.mp h

/-- General monotone spectral convergence from Dini on the actual
compact spectrum. -/
theorem actual_cfc_monotone_limit (B:HOp H)(hB:IsSelfAdjoint B)
    (f:ℕ→ℝ→ℝ)(g:ℝ→ℝ)(hf:∀n,Continuous (f n))(hg:Continuous g)
    (hm:∀i j,i≤j→∀t∈spectrum ℝ B,f i t≤f j t)
    (ht:∀t∈spectrum ℝ B,Tendsto (fun n=>f n t) atTop (𝓝 (g t))):
    Tendsto (fun n=>cfc (f n) B) atTop (𝓝 (cfc g B)) := by
  let F(n:ℕ):C(spectrum ℝ B,ℝ):=⟨fun t=>f n t.val,(hf n).comp continuous_subtype_val⟩
  let G:C(spectrum ℝ B,ℝ):=⟨fun t=>g t.val,hg.comp continuous_subtype_val⟩
  have hMono:Monotone F:=fun i j hij t=>hm i j hij t.val t.property
  have hPt(t:spectrum ℝ B):Tendsto (fun n=>F n t) atTop (𝓝 (G t)):=ht t.val t.property
  have hLim:=ContinuousMap.tendsto_of_monotone_of_pointwise hMono hPt
  have h:Tendsto (fun n=>cfcHom (R:=ℝ) hB (F n)) atTop (𝓝 (cfcHom (R:=ℝ) hB G)):=
    (cfcHom_continuous hB).continuousAt.tendsto.comp hLim
  have hE(n:ℕ):cfc (f n) B=cfcHom (R:=ℝ) hB (F n):=cfc_apply _ _ hB (hf n).continuousOn
  have hG:cfc g B=cfcHom (R:=ℝ) hB G:=cfc_apply _ _ hB hg.continuousOn
  simpa only [←hE,←hG] using h
end Generic

section Trace
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
lemma actual_trace_mono_order (A B:OrbitOp (Γ:=Γ) D)(h:A≤B):
    localizedTraceWeight D hD A≤localizedTraceWeight D hD B := by
  apply localizedTraceWeight_mono
  intro v
  have he:=actual_positive_quad (B-A) (sub_nonneg.mpr h) v
  rw [_root_.sub_apply,inner_sub_right,Complex.sub_re] at he
  exact sub_nonneg.mp he

theorem actual_trace_cfc_monotone_limit (B:OrbitOp (Γ:=Γ) D)(hB:IsSelfAdjoint B)
    (f:ℕ→ℝ→ℝ)(g:ℝ→ℝ)(hf:∀n,Continuous (f n))(hg:Continuous g)
    (hm:∀i j,i≤j→∀t∈spectrum ℝ B,f i t≤f j t)
    (ht:∀t∈spectrum ℝ B,Tendsto (fun n=>f n t) atTop (𝓝 (g t))):
    Tendsto (fun n=>localizedTraceWeight D hD (cfc (f n) B)) atTop
      (𝓝 (localizedTraceWeight D hD (cfc g B))) := by
  have hLe(n:ℕ):cfc (f n) B≤cfc g B:=by
    apply (cfc_le_iff _ _ B (hf n).continuousOn hg.continuousOn hB).mpr
    intro t ht'
    exact ge_of_tendsto (ht t ht') (eventually_ge_atTop n |>.mono (fun j hj=>hm n j hj t ht'))
  have hMono:Monotone (fun n=>localizedTraceWeight D hD (cfc (f n) B)) := by
    intro i j hij
    apply actual_trace_mono_order D hD
    exact (cfc_le_iff _ _ B (hf i).continuousOn (hf j).continuousOn hB).mpr (fun t ht'=>hm i j hij t ht')
  have hc:=actual_cfc_monotone_limit B hB f g hf hg hm ht
  have hi:localizedTraceWeight D hD (cfc g B)≤⨆n,localizedTraceWeight D hD (cfc (f n) B):=
    localizedTraceWeight_le_iSup_strong atTop D hD _ _ (fun v=>
      ((ContinuousLinearMap.apply ℂ (orbitHilbert (Γ:=Γ) D) v).continuous.continuousAt.tendsto.comp hc))
  have he:localizedTraceWeight D hD (cfc g B)=⨆n,localizedTraceWeight D hD (cfc (f n) B):=
    le_antisymm hi (iSup_le fun n=>actual_trace_mono_order D hD _ _ (hLe n))
  rw [he]
  exact tendsto_atTop_iSup hMono

end Trace
end
end R407

end

/-! ## R407.ActualFiniteCornerField -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

def boundedLocalEntry (T:OrbitOp (Γ:=Γ) D)(t s:Γ)(x:D):ℂ :=
  if x.val∈E ∧ ‖extractedLocalField D hD E hE hEf T t s x‖≤‖T‖
    then extractedLocalField D hD E hE hEf T t s x else 0

lemma boundedLocalEntry_measurable (T:OrbitOp (Γ:=Γ) D)(t s:Γ):
    Measurable (boundedLocalEntry D hD E hE hEf T t s):=by
  unfold boundedLocalEntry
  exact Measurable.ite ((measurable_subtype_coe hE).inter
    (measurableSet_le (extractedLocalField_measurable D hD E hE hEf T t s).norm measurable_const))
    (extractedLocalField_measurable D hD E hE hEf T t s) measurable_const

lemma boundedLocalEntry_bound (T:OrbitOp (Γ:=Γ) D)(t s:Γ)(x:D):
    ‖boundedLocalEntry D hD E hE hEf T t s x‖≤‖T‖ := by
  unfold boundedLocalEntry
  split
  · rename_i hh;exact hh.2
  · simp [norm_nonneg T]

theorem boundedLocalEntry_ae (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(t s:Γ):
    boundedLocalEntry D hD E hE hEf T t s=ᵐ[orbitDomainMeasure D] extractedLocalField D hD E hE hEf T t s := by
  filter_upwards [extractedLocalField_ae_bound D hD E hE hEf T hT t s,
    extractedLocalField_zero_outside D hD E hE hEf T hT t s] with x hb hz
  change boundedLocalEntry D hD E hE hEf T t s x=extractedLocalField D hD E hE hEf T t s x
  unfold boundedLocalEntry
  by_cases hh:x.val∈E <;> simp [hh,hb,hz]

lemma finiteOrbitProjection_localBasis_general (F:Finset Γ)(W:Set (RealMat d))(hW:MeasurableSet W)
    (hWf:volume W<∞)(s:Γ):
    finiteOrbitProjection D E hE F (orbitLocalBasis D hD W hW hWf s)=
      if s∈F then orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s else 0 := by
  by_cases hs:s∈F
  · rw [if_pos hs]
    apply Lp.ext
    filter_upwards [finiteOrbitProjection_ae D E hE F (orbitLocalBasis D hD W hW hWf s),
      orbitLocalBasis_ae D hD W hW hWf s,
      orbitLocalBasis_ae D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s] with p h1 h2 h3
    rw [h1,h2,h3]
    by_cases h1:p.1.1.val∈E <;> by_cases h2:p.1.1.val∈W <;> by_cases h3:p.1.2=s <;>
      by_cases h4:p.2=1 <;> simp [localizedBasisSet,h1,h2,h3,h4,hs]
  · rw [if_neg hs]
    apply Lp.ext
    filter_upwards [finiteOrbitProjection_ae D E hE F (orbitLocalBasis D hD W hW hWf s),
      orbitLocalBasis_ae D hD W hW hWf s,Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p h1 h2 h3
    rw [h1,h2,show (0:orbitHilbert (Γ:=Γ) D) p=0 from h3]
    by_cases h3:p.1.2=s <;> simp [localizedBasisSet,h3,hs]

def weightedFiniteCorner (T:OrbitOp (Γ:=Γ) D)(F:Finset Γ):OrbitOp (Γ:=Γ) D :=
  ∑t∈F,∑s∈F,orbitMatrixUnit D hD (boundedLocalEntry D hD E hE hEf T t s)
    (boundedLocalEntry_measurable D hD E hE hEf T t s) (norm_nonneg T)
    (boundedLocalEntry_bound D hD E hE hEf T t s) t s

lemma weightedFiniteCorner_mem (T:OrbitOp (Γ:=Γ) D)(F:Finset Γ):
    weightedFiniteCorner D hD E hE hEf T F∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  unfold weightedFiniteCorner
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro s hs
  exact (Set.mem_centralizer_iff.mp hB _ ⟨_,_,_,_,_,t,s,rfl⟩).symm

lemma weightedMatrixUnit_localBasis_ae (a:D→ℂ)(ha:Measurable a){C:ℝ}(hC0:0≤C)(hC:∀x,‖a x‖≤C)
    (W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s t u:Γ):
    (orbitMatrixUnit D hD a ha hC0 hC t u (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>
      if p.1.1.val∈W∧p.2=1∧p.1.2=t∧s=u then a p.1.1 else 0 := by
  let f:=orbitLocalBasis D hD W hW hWf s
  have hb:∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,p.1.2=t→
        f ((p.1.1,u),p.2)=(localizedBasisSet D W s).indicator (fun _=>1) ((p.1.1,u),p.2) := by
    have h:= (orbitShiftMap_preserving D hD (t*u⁻¹)).quasiMeasurePreserving.ae (orbitLocalBasis_ae D hD W hW hWf s)
    filter_upwards [h] with p hp hpt
    have htu:(t*u⁻¹)⁻¹*t=u:=by group
    simpa only [orbitShiftMap,hpt,htu] using hp
  filter_upwards [orbitMatrixUnit_ae D hD a ha hC0 hC t u f,hb] with p hp hb
  change orbitMatrixUnit D hD a ha hC0 hC t u f p=_
  rw [hp]
  by_cases ht:p.1.2=t
  · rw [if_pos ht,hb ht]
    by_cases hw:p.1.1.val∈W <;> by_cases hr:p.2=1 <;> by_cases hu:s=u <;>
      simp [localizedBasisSet,ht,hw,hr,hu,eq_comm]
  · simp [ht]

lemma weightedFiniteCorner_basis_ae (T:OrbitOp (Γ:=Γ) D)(F:Finset Γ)
    (W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
    (weightedFiniteCorner D hD E hE hEf T F (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>
      if p.1.1.val∈W∧p.2=1∧p.1.2∈F∧s∈F then boundedLocalEntry D hD E hE hEf T p.1.2 s p.1.1 else 0 := by
  let f:=orbitLocalBasis D hD W hW hWf s
  let B(t u:Γ):=orbitMatrixUnit D hD (boundedLocalEntry D hD E hE hEf T t u)
    (boundedLocalEntry_measurable D hD E hE hEf T t u) (norm_nonneg T)
    (boundedLocalEntry_bound D hD E hE hEf T t u) t u
  have hB(t u:Γ):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      B t u f p=if p.1.1.val∈W∧p.2=1∧p.1.2=t∧s=u then boundedLocalEntry D hD E hE hEf T t u p.1.1 else 0:=
    weightedMatrixUnit_localBasis_ae D hD _ _ _ _ W hW hWf s t u
  have hsum(t:Γ):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,((∑u∈F,B t u) f) p=∑u∈F,B t u f p:=
    orbitOp_sum_ae D F (B t) f
  filter_upwards [orbitOp_sum_ae D F (fun t=>∑u∈F,B t u) f,
    ae_all_iff.mpr hsum,ae_all_iff.mpr (fun t=>ae_all_iff.mpr (hB t))] with p h1 h2 h3
  change ((∑t∈F,∑u∈F,B t u) f) p=_
  rw [h1]
  simp_rw [h2,h3]
  by_cases hw:p.1.1.val∈W
  · by_cases hr:p.2=1
    · simp only [hw,hr,true_and]
      by_cases ht:p.1.2∈F
      · by_cases hs:s∈F
        · rw [if_pos ⟨ht,hs⟩,Finset.sum_eq_single_of_mem p.1.2 ht]
          · simp only [true_and]
            rw [Finset.sum_eq_single_of_mem s hs]
            · simp
            · intro u hu hne; simp [Ne.symm hne]
          · intro t ht' hne; simp [Ne.symm hne]
        · rw [if_neg (not_and_of_not_right _ hs)]
          apply Finset.sum_eq_zero
          intro t ht'
          apply Finset.sum_eq_zero
          intro u hu
          have hne:s≠u:=fun h=>hs (h▸hu)
          simp [hne]
      · rw [if_neg (not_and_of_not_left _ ht)]
        apply Finset.sum_eq_zero
        intro t ht'
        have hne:p.1.2≠t:=fun h=>ht (h▸ht')
        simp [hne]
    · simp [hr]
  · simp [hw]

end
end R407

end

/-! ## R407.ActualFiniteCornerIdentification -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

lemma restrictedLocalField_output_ae (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (W:Set (RealMat d))(hW:MeasurableSet W)(s:Γ):
    (T (orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>
      if p.1.1.val∈W∧p.2=1 then boundedLocalEntry D hD E hE hEf T p.1.2 s p.1.1 else 0 := by
  letI:=orbitDomain_sigmaFinite D hD
  let X:=E∩W
  let hX:=hE.inter hW
  let hXf:volume X<∞:=(measure_mono inter_subset_left).trans_lt hEf
  let f:=T (orbitLocalBasis D hD X hX hXf s)
  let g:((D×Γ)×Γ)→ℂ:=fun p=>if p.1.1.val∈W∧p.2=1 then boundedLocalEntry D hD E hE hEf T p.1.2 s p.1.1 else 0
  have hf:Measurable (⇑f):=(Lp.stronglyMeasurable f).measurable
  have hg:Measurable g:=by
    apply measurable_from_prod_countable_left
    intro r
    apply measurable_from_prod_countable_left
    intro t
    change Measurable (fun x:D=>if x.val∈W∧r=1 then boundedLocalEntry D hD E hE hEf T t s x else 0)
    by_cases hr:r=1
    · simp only [hr,and_true]
      exact Measurable.ite (measurable_subtype_coe hW) (boundedLocalEntry_measurable D hD E hE hEf T t s) measurable_const
    · simp [hr,measurable_const]
  have hFr:f=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>if p.2=1 then f p else 0:=by
    filter_upwards [tensor_localBasis_support D hD T hT X hX hXf s] with p hp
    by_cases hr:p.2=1
    · simp [hr]
    · rw [if_neg hr];exact hp (Or.inr hr)
  have hm:Measurable (fun p:((D×Γ)×Γ)=>if p.2=1 then f p else 0):=
    Measurable.ite ((measurableSet_singleton (1:Γ)).preimage measurable_snd) hf measurable_const
  change f=ᵐ[orbitProductMeasure (Γ:=Γ) D] g
  apply (counted_ae_eq _ hf hg).mpr
  intro r
  apply (counted_ae_eq _ (hf.comp measurable_prodMk_right) (hg.comp measurable_prodMk_right)).mpr
  intro t
  by_cases hr:r=1
  · subst r
    filter_upwards [extractedLocalField_restrict D hD E hE hEf T hT W hW t s,
      boundedLocalEntry_ae D hD E hE hEf T hT t s] with x h1 h2
    change f ((x,t),1)=if x.val∈W then extractedLocalField D hD E hE hEf T t s x else 0 at h1
    change f ((x,t),1)=g ((x,t),1)
    rw [h1]
    simp [g,h2]
  · filter_upwards [orbitSlice_ae_eq D hD hf hm hFr t r] with x hx
    change f ((x,t),r)=if r=1 then f ((x,t),r) else 0 at hx
    change f ((x,t),r)=g ((x,t),r)
    simpa [g,hr] using hx

/-- Exact genuine measurable matrix unit representation of EVERY finite
spatial corner of ANY actual bounded von Neumann operator. Entries are
constructed through its local action, clipped only on a null set. -/
theorem actual_finiteCorner_weighted_representation (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(F:Finset Γ):
    finiteOrbitProjection D E hE F*T*finiteOrbitProjection D E hE F =
      weightedFiniteCorner D hD E hE hEf T F := by
  let P:=finiteOrbitProjection D E hE F
  let A:=P*T*P
  let B:=weightedFiniteCorner D hD E hE hEf T F
  have hP:=finiteOrbitProjection_mem D hD E hE F
  have hA:=actual_bicomm_mul _ (actual_bicomm_mul _ hP hT) hP
  have hB:=weightedFiniteCorner_mem D hD E hE hEf T F
  have hDiff:A-B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    apply Set.mem_centralizer_iff.mpr
    intro Y hY
    rw [mul_sub,sub_mul,Set.mem_centralizer_iff.mp hA Y hY,Set.mem_centralizer_iff.mp hB Y hY]
  have hb(W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
      (A-B) (orbitLocalBasis D hD W hW hWf s)=0 := by
    rw [_root_.sub_apply,sub_eq_zero]
    let v:=orbitLocalBasis D hD W hW hWf s
    have hPv:=finiteOrbitProjection_localBasis_general D hD E hE hEf F W hW hWf s
    have hBv:=weightedFiniteCorner_basis_ae D hD E hE hEf T F W hW hWf s
    change A v=B v
    by_cases hs:s∈F
    · rw [if_pos hs] at hPv
      have hAv:A v=P (T (orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s)):=by
        change P (T (P v))=_
        rw [hPv]
      rw [hAv]
      apply Lp.ext
      filter_upwards [finiteOrbitProjection_ae D E hE F (T (orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s)),
        restrictedLocalField_output_ae D hD E hE hEf T hT W hW s,hBv] with p h1 h2 h3
      change P _ p=B v p
      rw [h1,h2,h3]
      by_cases h1:p.1.1.val∈E <;> by_cases h2:p.1.1.val∈W <;> by_cases h3:p.2=1 <;>
        by_cases h4:p.1.2∈F <;> simp [h1,h2,h3,h4,hs,boundedLocalEntry]
    · rw [if_neg hs] at hPv
      have hAv:A v=0:=by change P (T (P v))=0;rw [hPv,map_zero,map_zero]
      rw [hAv]
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D),hBv] with p hz hh
      change (0:orbitHilbert (Γ:=Γ) D) p=B v p
      rw [hh]
      simp only [hs,and_false,if_false]; exact hz
  have hZero:localizedTraceWeight D hD (star (A-B)*(A-B))=0 := by
    unfold localizedTraceWeight
    simp_rw [actual_square_inner,hb,norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero,Finset.sum_const_zero,iSup_const]
    exact le_antisymm (iSup_le (fun _=>le_rfl)) (zero_le)
  exact sub_eq_zero.mp (localizedTraceWeight_faithful D hD (A-B) hDiff hZero)
end
end R407

end

/-! ## R407.ActualSimpleUniformApprox -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

/-- Any measurable bounded function into a proper normed group has
finite-valued measurable uniform approximants. Constructed from an actual
finite compact ball cover and mathlib's nearest-point simple functions. -/
theorem bounded_measurable_uniform_simple {X V:Type*}[MeasurableSpace X]
    [NormedAddCommGroup V][ProperSpace V][MeasurableSpace V][BorelSpace V]
    (f:X→V)(hf:Measurable f){C ε:ℝ}(hC:∀x,‖f x‖≤C)(hε:0<ε):
    ∃q:SimpleFunc X V,∀x,‖q x-f x‖<ε := by
  obtain ⟨S,hS,hFin,hCover⟩:=
    (isCompact_closedBall (0:V) C).finite_cover_balls hε
  letI:Fintype S:=hFin.fintype
  let e:ℕ→V:=fun n=>if hn:n<Fintype.card S then ((Fintype.equivFin S).symm ⟨n,hn⟩).val else 0
  let q:SimpleFunc X V:=(SimpleFunc.nearestPt e (Fintype.card S)).comp f hf
  refine ⟨q,fun x=>?_⟩
  have hx:f x∈Metric.closedBall (0:V) C:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hC x
  obtain ⟨y,hy,hxy⟩:=Set.mem_iUnion₂.mp (hCover hx)
  let z:S:=⟨y,hy⟩
  let k:Fin (Fintype.card S):=Fintype.equivFin S z
  have hk:e k.val=y:=by
    change (if hn:k.val<Fintype.card S then ((Fintype.equivFin S).symm ⟨k.val,hn⟩).val else 0)=y
    rw [dif_pos k.isLt]
    exact congrArg Subtype.val ((Fintype.equivFin S).symm_apply_apply z)
  have hdist:=SimpleFunc.edist_nearestPt_le e (f x) k.isLt.le
  change edist (q x) (f x)≤edist (e k.val) (f x) at hdist
  rw [hk,edist_dist,edist_dist] at hdist
  have hd:dist (q x) (f x)≤dist y (f x):=
    (ENNReal.ofReal_le_ofReal_iff (dist_nonneg :0≤dist y (f x))).mp hdist
  rw [←dist_eq_norm]
  exact hd.trans_lt (by simpa only [dist_comm] using Metric.mem_ball.mp hxy)

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

lemma orbitMatrixUnit_norm_le (a:D→ℂ)(ha:Measurable a){C:ℝ}(hC0:0≤C)(hC:∀x,‖a x‖≤C)(t s:Γ):
    ‖orbitMatrixUnit D hD a ha hC0 hC t s‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro f
  unfold orbitMatrixUnit orbitDiagonal
  rw [ContinuousLinearMap.comp_apply]
  apply (boundedMul_norm (weightedCorner D a t ∘ Prod.fst) ((weightedCorner_measurable D a ha t).comp measurable_fst)
    (fun p=>weightedCorner_bound D a hC0 hC t p.1) (orbitShiftOp D hD (t*s⁻¹) f)).trans
  have h:‖orbitShiftOp D hD (t*s⁻¹) f‖=‖f‖:=(Lp.compMeasurePreservingₗᵢ ℂ (orbitShiftMap D (t*s⁻¹))
    (orbitShiftMap_preserving D hD (t*s⁻¹)) (p:=2) (E:=ℂ)).norm_map f
  rw [h]

lemma orbitMatrixUnit_sub_coeff (a b:D→ℂ)(ha:Measurable a)(hb:Measurable b)
    {C C' δ:ℝ}(hC:0≤C)(hC':0≤C')(hδ:0≤δ)
    (hA:∀x,‖a x‖≤C)(hB:∀x,‖b x‖≤C')(hAB:∀x,‖a x-b x‖≤δ)(t s:Γ):
    orbitMatrixUnit D hD a ha hC hA t s-orbitMatrixUnit D hD b hb hC' hB t s=
      orbitMatrixUnit D hD (fun x=>a x-b x) (ha.sub hb) hδ hAB t s := by
  ext f
  filter_upwards [orbitMatrixUnit_ae D hD a ha hC hA t s f,
    orbitMatrixUnit_ae D hD b hb hC' hB t s f,
    orbitMatrixUnit_ae D hD (fun x=>a x-b x) (ha.sub hb) hδ hAB t s f,
    Lp.coeFn_sub (orbitMatrixUnit D hD a ha hC hA t s f) (orbitMatrixUnit D hD b hb hC' hB t s f)] with p h1 h2 h3 h4
  change ((orbitMatrixUnit D hD a ha hC hA t s f)-(orbitMatrixUnit D hD b hb hC' hB t s f)) p=_
  rw [h4]
  change orbitMatrixUnit D hD a ha hC hA t s f p-orbitMatrixUnit D hD b hb hC' hB t s f p=_
  rw [h1,h2,h3]
  by_cases ht:p.1.2=t
  · simp only [ht,if_pos];ring
  · simp [ht]

/-- Uniform change in every finite coefficient changes the actual block
operator norm by at most the total entry error. This deliberately uses the
honest operator norm, with no unproved direct-integral representation. -/
theorem weightedBlock_uniform_diff {I:Type*}[Fintype I](ι:I↪Γ)
    (a b:I→I→D→ℂ)(ha:∀i j,Measurable (a i j))(hb:∀i j,Measurable (b i j))
    {C C' δ:ℝ}(hC:0≤C)(hC':0≤C')(hδ:0≤δ)
    (hA:∀i j x,‖a i j x‖≤C)(hB:∀i j x,‖b i j x‖≤C')
    (hAB:∀i j x,‖a i j x-b i j x‖≤δ):
    ‖(∑i:I,∑j:I,orbitMatrixUnit D hD (a i j) (ha i j) hC (hA i j) (ι i) (ι j))-
      (∑i:I,∑j:I,orbitMatrixUnit D hD (b i j) (hb i j) hC' (hB i j) (ι i) (ι j))‖≤
      (Fintype.card I:ℝ)^2*δ := by
  rw [←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib,orbitMatrixUnit_sub_coeff D hD _ _ _ _ hC hC' hδ _ _ (hAB _ _)]
  calc
    _≤∑i:I,‖∑j:I,orbitMatrixUnit D hD (fun x=>a i j x-b i j x) ((ha i j).sub (hb i j)) hδ (hAB i j) (ι i) (ι j)‖:=
      norm_sum_le _ _
    _≤∑i:I,∑j:I,δ:=by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun j _=>orbitMatrixUnit_norm_le D hD _ _ hδ (hAB i j) (ι i) (ι j))
    _=_:=by simp [pow_two,mul_assoc]
end
end R407

end

/-! ## R407.ActualSimpleCornerApprox -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)
variable {I:Type*}[Fintype I]

def simpleCornerCell (q:SimpleFunc D (I×I→ℂ))(k:q.range):Set (RealMat d) :=
  ((↑):D→RealMat d) '' {x:D|x.val∈E∧q x=k.val}

lemma simpleCornerCell_mem (q:SimpleFunc D (I×I→ℂ))(k:q.range)(x:D):
    x.val∈simpleCornerCell D E q k↔x.val∈E∧q x=k.val := by
  unfold simpleCornerCell
  constructor
  · rintro ⟨y,hy,he⟩
    cases Subtype.ext he
    exact hy
  · exact fun h=>⟨x,h,rfl⟩

include hD hE in
lemma simpleCornerCell_measurable (q:SimpleFunc D (I×I→ℂ))(k:q.range):
    MeasurableSet (simpleCornerCell D E q k) :=
  (MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr
    ((measurable_subtype_coe hE).inter (measurableSet_eq_fun q.measurable measurable_const))

lemma simpleCornerCell_sub (q:SimpleFunc D (I×I→ℂ))(k:q.range):
    simpleCornerCell D E q k⊆D∩E := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.property,hx.1⟩

lemma simpleCornerCell_disjoint (q:SimpleFunc D (I×I→ℂ)):
    Pairwise (fun a b:q.range=>Disjoint (simpleCornerCell D E q a) (simpleCornerCell D E q b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  rintro x ⟨y,hy,rfl⟩ hz
  have he: y.val∈E∧q y=b.val:=(simpleCornerCell_mem D E q b y).mp hz
  exact hab (Subtype.ext (hy.2.symm.trans he.2))

def simpleCornerEntry (q:SimpleFunc D (I×I→ℂ))(i j:I)(x:D):ℂ :=
  if x.val∈E then q x (i,j) else 0

include hE in
lemma simpleCornerEntry_measurable (q:SimpleFunc D (I×I→ℂ))(i j:I):
    Measurable (simpleCornerEntry D E q i j):=
  Measurable.ite (measurable_subtype_coe hE)
    ((measurable_pi_apply (i,j)).comp q.measurable) measurable_const

lemma simpleCornerEntry_as_units (q:SimpleFunc D (I×I→ℂ))(ι:I↪Γ)(i j:I)
    {C:ℝ}(hC:0≤C)(hB:∀x,‖simpleCornerEntry D E q i j x‖≤C):
    orbitMatrixUnit D hD (simpleCornerEntry D E q i j) (simpleCornerEntry_measurable D E hE q i j)
      hC hB (ι i) (ι j)=
      ∑k:q.range,k.val (i,j) • localizedMatrixUnit D hD (simpleCornerCell D E q k)
        (simpleCornerCell_measurable D hD E hE q k) (ι i) (ι j) := by
  ext f
  let U(k:q.range):=localizedMatrixUnit D hD (simpleCornerCell D E q k)
    (simpleCornerCell_measurable D hD E hE q k) (ι i) (ι j)
  let L(k:q.range):=k.val (i,j) • U k
  have hU(k:q.range):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,U k f p=
      if p.1.1.val∈simpleCornerCell D E q k∧p.1.2=ι i then f ((p.1.1,ι j),p.2) else 0 :=
    localizedMatrixUnit_ae D hD _ _ _ _ f
  have hL(k:q.range):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,L k f p=k.val (i,j)*U k f p:=
    Lp.coeFn_smul _ _
  filter_upwards [orbitMatrixUnit_ae D hD (simpleCornerEntry D E q i j) (simpleCornerEntry_measurable D E hE q i j)
    hC hB (ι i) (ι j) f,orbitOp_sum_ae D Finset.univ L f,
    ae_all_iff.mpr hL,ae_all_iff.mpr hU] with p h1 h2 h3 h4
  change orbitMatrixUnit D hD _ _ _ _ _ _ f p=((∑k:q.range,L k) f) p
  rw [h1,h2]
  simp_rw [h3,h4,simpleCornerCell_mem D E q]
  by_cases hx:p.1.1.val∈E
  · by_cases ht:p.1.2=ι i
    · simp only [hx,ht,true_and,and_true,if_pos,simpleCornerEntry]
      let k:q.range:=⟨q p.1.1,q.mem_range_self p.1.1⟩
      rw [Finset.sum_eq_single k]
      · simp [k,simpleCornerEntry,hx]
      · intro b hb hne
        have he:q p.1.1≠b.val:=fun h=>hne (Subtype.ext h.symm)
        simp [he]
      · simp
    · simp [ht]
  · simp [hx,simpleCornerEntry]

lemma simpleCornerBlock_eq_weighted (q:SimpleFunc D (I×I→ℂ))(ι:I↪Γ)
    {C:ℝ}(hC:0≤C)(hb:∀i j x,‖simpleCornerEntry D E q i j x‖≤C):
    simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q)
      (fun k=>fun i j=>k.val (i,j))=
      ∑i:I,∑j:I,orbitMatrixUnit D hD (simpleCornerEntry D E q i j)
        (simpleCornerEntry_measurable D E hE q i j) hC (hb i j) (ι i) (ι j) := by
  simp_rw [simpleCornerEntry_as_units D hD E hE q ι _ _ hC (hb _ _)]
  unfold simpleBlockOp finiteBlockOp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

include hEf in
/-- Arbitrary finite spatial corners of genuine bounded VN operators can
be approximated in actual operator norm by finite true simple matrix
fields on disjoint finite measure cells contained in E. -/
theorem actual_finiteCorner_uniform_simple (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (F:Finset Γ) {δ:ℝ}(hδ:0<δ):
    ∃q:SimpleFunc D (F×F→ℂ),
      ‖finiteOrbitProjection D E hE F*T*finiteOrbitProjection D E hE F-
        simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈F)) (simpleCornerCell D E q)
          (simpleCornerCell_measurable D hD E hE q) (fun k=>fun i j=>k.val (i,j))‖≤δ := by
  let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
  let a(i j:F):D→ℂ:=boundedLocalEntry D hD E hE hEf T i.val j.val
  let f:D→(F×F→ℂ):=fun x z=>a z.1 z.2 x
  have hf:Measurable f:=Measurable.of_eval (fun z=>boundedLocalEntry_measurable D hD E hE hEf T z.1.val z.2.val)
  have hfC:∀x,‖f x‖≤‖T‖:=fun x=>(pi_norm_le_iff_of_nonneg (norm_nonneg T)).mpr
    (fun z=>boundedLocalEntry_bound D hD E hE hEf T z.1.val z.2.val x)
  let ε:=δ/((Fintype.card F:ℝ)^2+1)
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨q,hq⟩:=bounded_measurable_uniform_simple f hf hfC hε
  let b(i j:F):D→ℂ:=simpleCornerEntry D E q i j
  have hAB(i j:F)(x:D):‖a i j x-b i j x‖≤ε:=by
    by_cases hx:x.val∈E
    · change ‖a i j x-(if x.val∈E then q x (i,j) else 0)‖≤ε
      rw [if_pos hx,←norm_sub_rev]
      exact (norm_le_pi_norm (q x-f x) (i,j)).trans (hq x).le
    · simp [a,b,simpleCornerEntry,boundedLocalEntry,hx,hε.le]
  have hB(i j:F)(x:D):‖b i j x‖≤‖T‖+ε:=by
    have ha:=boundedLocalEntry_bound D hD E hE hEf T i.val j.val x
    change ‖a i j x‖≤‖T‖ at ha
    have hb:=norm_sub_le (b i j x) (a i j x)
    have hsub:‖b i j x-a i j x‖≤ε:=by rw [norm_sub_rev];exact hAB i j x
    have he: b i j x=(b i j x-a i j x)+a i j x:=by ring
    rw [he]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨q,?_⟩
  rw [actual_finiteCorner_weighted_representation D hD E hE hEf T hT F,
    simpleCornerBlock_eq_weighted D hD E hE q ι (add_nonneg (norm_nonneg T) hε.le) hB]
  have h1:weightedFiniteCorner D hD E hE hEf T F=
      ∑i:F,∑j:F,orbitMatrixUnit D hD (a i j)
        (boundedLocalEntry_measurable D hD E hE hEf T i.val j.val) (norm_nonneg T)
        (boundedLocalEntry_bound D hD E hE hEf T i.val j.val) (ι i) (ι j) := by
    unfold weightedFiniteCorner
    rw [←Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Finset.sum_attach]
    rfl
  rw [h1]
  apply (weightedBlock_uniform_diff D hD ι a b (fun i j=>boundedLocalEntry_measurable D hD E hE hEf T _ _)
    (fun i j=>simpleCornerEntry_measurable D E hE q _ _)
    (norm_nonneg T) (add_nonneg (norm_nonneg T) hε.le) hε.le
    (fun i j x=>boundedLocalEntry_bound D hD E hE hEf T _ _ _) hB hAB).trans
  unfold ε
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith
end
end R407

end

/-! ## R407.ActualAverageEntry -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)
variable (W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)
variable (hWE:W⊆E)(hWD:W⊆D)

include hD hWD in
lemma orbitDomain_cell_measure:
    orbitDomainMeasure D (((↑):D→RealMat d)⁻¹' W)=volume W := by
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact hy
  · intro hx;exact ⟨⟨x,hWD hx⟩,hx,rfl⟩

include hD hWD in
lemma normalizedLocalEntry_integral (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hW0:volume W≠0)(t s:Γ):
    ⟪normalizedOrbitLocalBasis D hD W hW hWf t,T (normalizedOrbitLocalBasis D hD W hW hWf s)⟫_ℂ=
      ((volume W).toReal:ℂ)⁻¹ * ∫x in (((↑):D→RealMat d)⁻¹' W),extractedLocalField D hD W hW hWf T t s x ∂orbitDomainMeasure D := by
  let a:=Real.sqrt (volume W).toReal
  have ha:0<a:=Real.sqrt_pos.mpr (ENNReal.toReal_pos hW0 hWf.ne)
  have ha2:a^2=(volume W).toReal:=Real.sq_sqrt ENNReal.toReal_nonneg
  have hDW:D∩W=W:=inter_eq_right.mpr hWD
  unfold normalizedOrbitLocalBasis
  rw [hDW,map_smul,inner_smul_left,inner_smul_right,orbitLocalBasis_inner D hD W hW hWf t]
  change ((star ((a:ℂ)⁻¹))*((a:ℂ)⁻¹*∫x in (((↑):D→RealMat d)⁻¹' W),extractedLocalField D hD W hW hWf T t s x ∂orbitDomainMeasure D))=_
  rw [show star ((a:ℂ)⁻¹)=(a:ℂ)⁻¹ by simp [Complex.star_def]]
  have he:(a:ℂ)⁻¹*(a:ℂ)⁻¹=((volume W).toReal:ℂ)⁻¹:=by
    rw [←ha2,Complex.ofReal_pow,pow_two,_root_.mul_inv_rev]
  rw [←mul_assoc,he]

include hWE in
lemma extractedLocalField_on_subcell (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(t s:Γ):
    ∫x in (((↑):D→RealMat d)⁻¹' W),extractedLocalField D hD W hW hWf T t s x ∂orbitDomainMeasure D=
      ∫x in (((↑):D→RealMat d)⁻¹' W),boundedLocalEntry D hD E hE hEf T t s x ∂orbitDomainMeasure D := by
  have hI:E∩W=W:=inter_eq_right.mpr hWE
  have he:=extractedLocalField_restrict D hD E hE hEf T hT W hW t s
  have hChange (X Y:Set (RealMat d))(hXY:X=Y)(hX:MeasurableSet X)(hY:MeasurableSet Y)
      (hXf:volume X<∞)(hYf:volume Y<∞):
      extractedLocalField D hD X hX hXf T t s=extractedLocalField D hD Y hY hYf T t s:=by
    subst Y;rfl
  rw [hChange _ _ hI (hE.inter hW) hW ((measure_mono inter_subset_left).trans_lt hEf) hWf] at he
  change ∀ᵐ x∂orbitDomainMeasure D,extractedLocalField D hD W hW hWf T t s x=(if x.val∈W then extractedLocalField D hD E hE hEf T t s x else 0) at he
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae (boundedLocalEntry_ae D hD E hE hEf T hT t s),
    ae_restrict_mem (measurable_subtype_coe hW)] with x h1 h2 hx
  change x.val∈W at hx
  rw [h1,if_pos hx,h2]

include hWE hWD in
/-- Exact average entry and uniform comparison to any constant c on
the actual cell, for finite matrix compressions extracted from true VN
operators. The complex average is the normalized Hilbert pairing. -/
theorem actual_averageEntry_close (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hW0:volume W≠0)(t s:Γ)(c:ℂ){δ:ℝ}(hδ:0≤δ)
    (hc:∀x:D,x.val∈W→‖boundedLocalEntry D hD E hE hEf T t s x-c‖≤δ):
    ‖⟪normalizedOrbitLocalBasis D hD W hW hWf t,T (normalizedOrbitLocalBasis D hD W hW hWf s)⟫_ℂ-c‖≤δ := by
  let r:ℝ:=(volume W).toReal
  let w:Set D:=((↑):D→RealMat d)⁻¹' W
  let μ:=orbitDomainMeasure D
  let a:=boundedLocalEntry D hD E hE hEf T t s
  have hμ:μ w=volume W:=orbitDomain_cell_measure D hD W hWD
  have hr:0<r:=ENNReal.toReal_pos hW0 hWf.ne
  have hwf:μ w<∞:=by rwa [hμ]
  have hi:IntegrableOn a w μ:=Measure.integrableOn_of_bounded hwf.ne
    (boundedLocalEntry_measurable D hD E hE hEf T t s).aestronglyMeasurable
    (Eventually.of_forall (boundedLocalEntry_bound D hD E hE hEf T t s))
  have hci:IntegrableOn (fun _:D=>c) w μ:=integrableOn_const hwf.ne
  rw [normalizedLocalEntry_integral D hD W hW hWf hWD T hT hW0 t s,
    extractedLocalField_on_subcell D hD E hE hEf W hW hWf hWE T hT t s]
  change ‖(r:ℂ)⁻¹*(∫x in w,a x ∂μ)-c‖≤δ
  have he:(∫x in w,(a x-c) ∂μ)=(∫x in w,a x ∂μ)-(r:ℂ)*c := by
    rw [integral_sub hi hci,integral_const,Measure.real,Measure.restrict_apply_univ,hμ]
    rfl
  have hc' : ‖∫x in w,(a x-c) ∂μ‖≤δ*r:=by
    have hh:=norm_setIntegral_le_of_norm_le_const_ae' hwf (Eventually.of_forall hc)
    simpa only [Measure.real,hμ] using hh
  have hrC:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  have eqn:(r:ℂ)⁻¹*(∫x in w,a x ∂μ)-c=(r:ℂ)⁻¹*∫x in w,(a x-c) ∂μ:=by rw [he];field_simp
  rw [eqn,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left hc' (inv_nonneg.mpr hr.le)).trans
  field_simp <;> exact le_rfl
end
end R407

end

/-! ## R407.ActualRemappedSimpleCorner -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)
variable {I:Type*}[Fintype I]

def remappedCornerEntry (q:SimpleFunc D (I×I→ℂ))(A:q.range→Matrix I I ℂ)(i j:I)(x:D):ℂ :=
  if x.val∈E then A ⟨q x,q.mem_range_self x⟩ i j else 0

include hE in
lemma remappedCornerEntry_measurable (q:SimpleFunc D (I×I→ℂ))(A:q.range→Matrix I I ℂ)(i j:I):
    Measurable (remappedCornerEntry D E q A i j):=
  by
    let r:(I×I→ℂ)→ℂ:=fun z=>if h:z∈q.range then A ⟨z,h⟩ i j else 0
    have hQ:Measurable (fun x:D=>A ⟨q x,q.mem_range_self x⟩ i j):=by
      convert (q.map r).measurable using 1
      funext x
      rw [SimpleFunc.map_apply]
      unfold r
      rw [dif_pos (q.mem_range_self x)]
    exact Measurable.ite (measurable_subtype_coe hE) hQ measurable_const

lemma remappedCornerEntry_as_units (q:SimpleFunc D (I×I→ℂ))(A:q.range→Matrix I I ℂ)(ι:I↪Γ)(i j:I)
    {C:ℝ}(hC:0≤C)(hB:∀x,‖remappedCornerEntry D E q A i j x‖≤C):
    orbitMatrixUnit D hD (remappedCornerEntry D E q A i j) (remappedCornerEntry_measurable D E hE q A i j)
      hC hB (ι i) (ι j)=
      ∑k:q.range,A k i j • localizedMatrixUnit D hD (simpleCornerCell D E q k)
        (simpleCornerCell_measurable D hD E hE q k) (ι i) (ι j) := by
  ext f
  let U(k:q.range):=localizedMatrixUnit D hD (simpleCornerCell D E q k)
    (simpleCornerCell_measurable D hD E hE q k) (ι i) (ι j)
  let L(k:q.range):=A k i j • U k
  have hU(k:q.range):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,U k f p=
      if p.1.1.val∈simpleCornerCell D E q k∧p.1.2=ι i then f ((p.1.1,ι j),p.2) else 0 :=
    localizedMatrixUnit_ae D hD _ _ _ _ f
  have hL(k:q.range):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,L k f p=A k i j*U k f p:=
    Lp.coeFn_smul _ _
  filter_upwards [orbitMatrixUnit_ae D hD (remappedCornerEntry D E q A i j) (remappedCornerEntry_measurable D E hE q A i j)
    hC hB (ι i) (ι j) f,orbitOp_sum_ae D Finset.univ L f,
    ae_all_iff.mpr hL,ae_all_iff.mpr hU] with p h1 h2 h3 h4
  change orbitMatrixUnit D hD _ _ _ _ _ _ f p=((∑k:q.range,L k) f) p
  rw [h1,h2]
  simp_rw [h3,h4,simpleCornerCell_mem D E q]
  by_cases hx:p.1.1.val∈E
  · by_cases ht:p.1.2=ι i
    · simp only [hx,ht,true_and,and_true,if_pos,remappedCornerEntry]
      let k:q.range:=⟨q p.1.1,q.mem_range_self p.1.1⟩
      rw [Finset.sum_eq_single k]
      · simp [k,remappedCornerEntry,hx]
      · intro b hb hne
        have he:q p.1.1≠b.val:=fun h=>hne (Subtype.ext h.symm)
        simp [he]
      · simp
    · simp [ht]
  · simp [hx,remappedCornerEntry]

lemma remappedCornerBlock_eq_weighted (q:SimpleFunc D (I×I→ℂ))(A:q.range→Matrix I I ℂ)(ι:I↪Γ)
    {C:ℝ}(hC:0≤C)(hb:∀i j x,‖remappedCornerEntry D E q A i j x‖≤C):
    simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q)
      A=
      ∑i:I,∑j:I,orbitMatrixUnit D hD (remappedCornerEntry D E q A i j)
        (remappedCornerEntry_measurable D E hE q A i j) hC (hb i j) (ι i) (ι j) := by
  simp_rw [remappedCornerEntry_as_units D hD E hE q A ι _ _ hC (hb _ _)]
  unfold simpleBlockOp finiteBlockOp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

end
end R407

end

/-! ## R407.ActualTracePartition -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def localCellUnion (S T:localizedE d):localizedE d:=
  ⟨S.val∪T.val,S.property.1.union T.property.1,
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨S.property.2,T.property.2⟩)⟩

lemma localBasis_union_disjoint (S T:localizedE d)(hST:Disjoint S.val T.val)(t:Γ):
    orbitLocalBasis D hD (localCellUnion S T).val (localCellUnion S T).property.1 (localCellUnion S T).property.2 t=
      orbitLocalBasis D hD S.val S.property.1 S.property.2 t+
      orbitLocalBasis D hD T.val T.property.1 T.property.2 t := by
  apply Lp.ext
  filter_upwards [orbitLocalBasis_ae D hD (localCellUnion S T).val (localCellUnion S T).property.1 (localCellUnion S T).property.2 t,
    orbitLocalBasis_ae D hD S.val S.property.1 S.property.2 t,
    orbitLocalBasis_ae D hD T.val T.property.1 T.property.2 t,
    Lp.coeFn_add (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)
      (orbitLocalBasis D hD T.val T.property.1 T.property.2 t)] with p h1 h2 h3 h4
  rw [h1,h4]
  change _=orbitLocalBasis D hD S.val S.property.1 S.property.2 t p+orbitLocalBasis D hD T.val T.property.1 T.property.2 t p
  rw [h2,h3]
  by_cases hS:p.1.1.val∈S.val <;> by_cases hT:p.1.1.val∈T.val <;>
    by_cases ht:p.1.2=t <;> by_cases hr:p.2=1 <;>
      simp [localizedBasisSet,localCellUnion,hS,hT,ht,hr]
  all_goals exact False.elim (Set.disjoint_left.mp hST hS hT)

lemma localBasis_empty (hE:MeasurableSet (∅:Set (RealMat d)))(hEf:volume (∅:Set (RealMat d))<∞)(t:Γ):
    orbitLocalBasis D hD ∅ hE hEf t=0 := by
  apply Lp.ext
  filter_upwards [orbitLocalBasis_ae D hD ∅ hE hEf t,Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p h1 h2
  rw [h1]
  simp only [localizedBasisSet,preimage_empty,empty_prod,indicator_empty',Pi.zero_apply]
  exact h2.symm

lemma localBasis_cross_zero (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (S T:localizedE d)(hST:Disjoint S.val T.val)(t s:Γ):
    ⟪orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
      Y (orbitLocalBasis D hD T.val T.property.1 T.property.2 s)⟫_ℂ=0 := by
  let P:=xProjection (Γ:=Γ) D S.val S.property.1
  let v:=orbitLocalBasis D hD S.val S.property.1 S.property.2 t
  let w:=orbitLocalBasis D hD T.val T.property.1 T.property.2 s
  have hv:P v=v:=by
    change xProjection D S.val S.property.1 (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)=_
    rw [xProjection_localBasis];simp only [inter_self];rfl
  have hw:P w=0:=by
    change xProjection D S.val S.property.1 (orbitLocalBasis D hD T.val T.property.1 T.property.2 s)=_
    rw [xProjection_localBasis]
    have he:T.val∩S.val=∅:=Set.disjoint_iff_inter_eq_empty.mp hST.symm
    simp only [he,localBasis_empty]
  have hP:=xProjection_selfAdjoint (Γ:=Γ) D S.val S.property.1
  change IsSelfAdjoint P at hP
  have hC:P (Y w)=Y (P w):=congrArg (fun A:OrbitOp (Γ:=Γ) D=>A w) (xProjection_commutes_VN D hD Y hY S.val S.property.1)
  change ⟪v,Y w⟫_ℂ=0
  calc
    ⟪v,Y w⟫_ℂ=⟪P v,Y w⟫_ℂ:=by rw [hv]
    _=⟪v,P (Y w)⟫_ℂ:=by
      have h:=ContinuousLinearMap.adjoint_inner_left P (Y w) v
      change ⟪star P v,Y w⟫_ℂ=_ at h
      simpa only [hP.star_eq] using h
    _=0:=by rw [hC,hw,map_zero,inner_zero_right]

/-- Local trace is exactly additive across disjoint physical cells; the
commutation property is that of the actual genuine spatial VN. -/
lemma localTraceSum_disjoint_union (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(hpos:0≤Y)
    (S T:localizedE d)(hST:Disjoint S.val T.val)(F:Finset Γ):
    localTraceSum D hD Y (localCellUnion S T) F=
      localTraceSum D hD Y S F+localTraceSum D hD Y T F := by
  unfold localTraceSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [localBasis_union_disjoint D hD S T hST t,map_add,inner_add_right,inner_add_left,inner_add_left,
    localBasis_cross_zero D hD Y hY S T hST t t,localBasis_cross_zero D hD Y hY T S hST.symm t t,
    add_zero,zero_add,Complex.add_re,ENNReal.ofReal_add (actual_positive_quad Y hpos _) (actual_positive_quad Y hpos _)]

def localCellFinUnion {K:Type*}(J:Finset K)(S:K→localizedE d):localizedE d :=
  ⟨⋃k∈J,(S k).val,Finset.measurableSet_biUnion J (fun k hk=>(S k).property.1),
    (measure_biUnion_finset_le J (fun k=>(S k).val)).trans_lt
      (ENNReal.sum_lt_top.mpr (fun k _=>(S k).property.2))⟩

theorem localTraceSum_partition {K:Type*}(J:Finset K)(S:K→localizedE d)
    (hS:Pairwise (fun a b=>Disjoint (S a).val (S b).val))
    (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(hY0:0≤Y)(F:Finset Γ):
    ∑k∈J,localTraceSum D hD Y (S k) F=
      localTraceSum D hD Y (localCellFinUnion J S) F := by
  classical
  induction J using Finset.induction_on with
  | empty=>
    rw [Finset.sum_empty]
    have he:localCellFinUnion (∅:Finset K) S=⟨∅,MeasurableSet.empty,by simp⟩:=by
      apply Subtype.ext
      simp [localCellFinUnion]
    rw [he]
    unfold localTraceSum
    simp [localBasis_empty,map_zero]
  | insert k J hk ih=>
    have hd:Disjoint (S k).val (localCellFinUnion J S).val:=by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨j,hj,hxj⟩:=Set.mem_iUnion₂.mp hx'
      exact Set.disjoint_left.mp (hS (show k≠j from fun h=>hk (h.symm▸hj))) hx hxj
    have he:localCellFinUnion (insert k J) S=localCellUnion (S k) (localCellFinUnion J S):=by
      apply Subtype.ext
      simp [localCellFinUnion,localCellUnion]
    rw [Finset.sum_insert hk,ih,he,localTraceSum_disjoint_union D hD Y hY hY0 _ _ hd F]

theorem localTraceSum_partition_le {K:Type*}(J:Finset K)(S:K→localizedE d)
    (hS:Pairwise (fun a b=>Disjoint (S a).val (S b).val))
    (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(hY0:0≤Y)(F:Finset Γ):
    ∑k∈J,localTraceSum D hD Y (S k) F≤localizedTraceWeight D hD Y := by
  rw [localTraceSum_partition D hD J S hS Y hY hY0 F]
  rw [localizedTraceWeight_eq]
  exact le_iSup_of_le (localCellFinUnion J S) (le_iSup (localTraceSum D hD Y (localCellFinUnion J S)) F)
end
end R407

end

/-! ## R407.ActualPartitionCompression -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable {I:Type*}[Fintype I](ι:I↪Γ)

lemma normalized_local_sum_eq_traceSum (A:OrbitOp (Γ:=Γ) D)(hA:0≤A)(S:localizedE d)
    (hS0:volume (D∩S.val)≠0):
    ENNReal.ofReal ((volume (D∩S.val)).toReal*∑i:I,
      Complex.re ⟪normalizedOrbitLocalBasis D hD S.val S.property.1 S.property.2 (ι i),
      A (normalizedOrbitLocalBasis D hD S.val S.property.1 S.property.2 (ι i))⟫_ℂ)=
      localTraceSum D hD A S (Finset.univ.map ι) := by
  rw [Finset.mul_sum]
  simp_rw [normalized_local_quad D hD S.val S.property.1 S.property.2 A hS0]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>actual_positive_quad A hA _)]
  let f:Γ→ℝ≥0∞:=fun t=>ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
    A (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ)
  change (∑i:I,f (ι i))=∑t∈Finset.univ.map ι,f t
  rw [Finset.sum_map]

/-- Local trace budget for general finite matrix compression, using the
actual cell trace sum rather than the whole global trace twice. -/
theorem localAverage_double_budget (T:OrbitOp (Γ:=Γ) D)(S:localizedE d)
    (hS0:volume (D∩S.val)≠0){p:ℝ}(hp:1≤p):
    (2:ℝ≥0∞)*ENNReal.ofReal ((volume (D∩S.val)).toReal*
      (finiteSchatten p (localAverageCompression D hD S.val S.property.1 S.property.2 ι T))^p)≤
      localTraceSum D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) S (Finset.univ.map ι)+
      localTraceSum D hD (cfc (fun t:ℝ=>t^(p/2)) (T*star T)) S (Finset.univ.map ι) := by
  let v:=fun i=>normalizedOrbitLocalBasis D hD S.val S.property.1 S.property.2 (ι i)
  let B:=cfc (fun t:ℝ=>t^(p/2)) (star T*T)
  let C:=cfc (fun t:ℝ=>t^(p/2)) (T*star T)
  have hB:0≤B:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) ht) _)
  have hC:0≤C:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (mul_star_self_nonneg T) ht) _)
  let a:= (volume (D∩S.val)).toReal*(finiteSchatten p (localAverageCompression D hD S.val S.property.1 S.property.2 ι T))^p
  let b:= (volume (D∩S.val)).toReal*∑i:I,Complex.re ⟪v i,B (v i)⟫_ℂ
  let c:= (volume (D∩S.val)).toReal*∑i:I,Complex.re ⟪v i,C (v i)⟫_ℂ
  have hb:0≤b:=mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun i _=>actual_positive_quad B hB _))
  have hc:0≤c:=mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun i _=>actual_positive_quad C hC _))
  have hh:=actual_general_compression_budget v (normalizedOrbitLocalBasis_orthonormal D hD _ _ _ ι hS0) T hp
  change 2*(finiteSchatten p (localAverageCompression D hD S.val S.property.1 S.property.2 ι T))^p≤
    (∑i:I,Complex.re ⟪v i,C (v i)⟫_ℂ)+(∑i:I,Complex.re ⟪v i,B (v i)⟫_ℂ) at hh
  have h2:2*a≤b+c:=by
    have he:=mul_le_mul_of_nonneg_left hh (ENNReal.toReal_nonneg (a:=volume (D∩S.val)))
    unfold a b c
    linarith only [he]
  have ht:=ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add hb hc] at ht
  change (2:ℝ≥0∞)*ENNReal.ofReal a≤ENNReal.ofReal b+ENNReal.ofReal c at ht
  rw [show ENNReal.ofReal b=localTraceSum D hD B S (Finset.univ.map ι) from normalized_local_sum_eq_traceSum D hD ι B hB S hS0,
    show ENNReal.ofReal c=localTraceSum D hD C S (Finset.univ.map ι) from normalized_local_sum_eq_traceSum D hD ι C hC S hS0] at ht
  exact ht

/-- Complete p-power budget for any actual averaging matrix field on
finitely many disjoint physical cells. Null cells can carry arbitrary
matrices, since their true measure contribution is zero. -/
theorem partitionAverage_trace_budget {K:Type*}(J:Finset K)(S:K→localizedE d)
    (hS:Pairwise (fun a b=>Disjoint (S a).val (S b).val))(hSD:∀k,(S k).val⊆D)
    (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (A:K→Matrix I I ℂ)
    (hA:∀k∈J,volume (S k).val≠0→A k=localAverageCompression D hD (S k).val (S k).property.1 (S k).property.2 ι T)
    {p:ℝ}(hp:1≤p):
    (∑k∈J,volume (S k).val*ENNReal.ofReal ((finiteSchatten p (A k))^p))≤
      localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) := by
  let B:=cfc (fun t:ℝ=>t^(p/2)) (star T*T)
  let C:=cfc (fun t:ℝ=>t^(p/2)) (T*star T)
  have hB:0≤B:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) ht) _)
  have hC:0≤C:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (mul_star_self_nonneg T) ht) _)
  have hBm:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    tensor_cfc_mem_of_bicommutant _ _ (actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT)
      (IsSelfAdjoint.star_mul_self T) _ (Real.continuous_rpow_const (by linarith))
  have hCm:C∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    tensor_cfc_mem_of_bicommutant _ _ (actual_bicomm_mul _ hT (tensorVN_star_mem_general D hD T hT))
      (IsSelfAdjoint.mul_star_self T) _ (Real.continuous_rpow_const (by linarith))
  let f k:=volume (S k).val*ENNReal.ofReal ((finiteSchatten p (A k))^p)
  have h1:∀k∈J,(2:ℝ≥0∞)*f k≤localTraceSum D hD B (S k) (Finset.univ.map ι)+
      localTraceSum D hD C (S k) (Finset.univ.map ι) := by
    intro k hk
    by_cases h0:volume (S k).val=0
    · unfold f
      rw [h0,zero_mul,mul_zero]
      exact zero_le
    · have he:D∩(S k).val=(S k).val:=inter_eq_right.mpr (hSD k)
      have hh:=localAverage_double_budget D hD ι T (S k) (by rwa [he]) hp
      rw [he,←hA k hk h0,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (S k).property.2.ne] at hh
      exact hh
  have h2:(2:ℝ≥0∞)*(∑k∈J,f k)≤localizedTraceWeight D hD B+localizedTraceWeight D hD C := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum h1).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add (localTraceSum_partition_le D hD J S hS B hBm hB _)
      (localTraceSum_partition_le D hD J S hS C hCm hC _)
  have h3:localizedTraceWeight D hD B=localizedTraceWeight D hD C:=
    localizedTraceWeight_power_cycle D hD T hT (show 0<p/2 by linarith)
  rw [←h3,←two_mul] at h2
  have hInv : (2:ℝ≥0∞)⁻¹ * 2 = 1 := by
    rw [mul_comm,ENNReal.mul_inv_cancel]
    all_goals norm_num
  change (∑ k∈J,f k) ≤ localizedTraceWeight D hD B
  calc (∑ k∈J,f k) = ((2:ℝ≥0∞)⁻¹*2)*(∑ k∈J,f k) := by rw [hInv,one_mul]
    _ = (2:ℝ≥0∞)⁻¹*(2*(∑ k∈J,f k)) := mul_assoc _ _ _
    _ ≤ (2:ℝ≥0∞)⁻¹*(2*localizedTraceWeight D hD B) := by gcongr
    _ = localizedTraceWeight D hD B := by rw [←mul_assoc,hInv,one_mul]
end
end R407

end

/-! ## R407.ActualSimpleTraceMoment -/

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
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable {I K:Type*} [Fintype I] [Fintype K] (ι:I↪Γ)
variable (S:K→Set (RealMat d)) (hm:∀k,MeasurableSet (S k))
variable (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))
include hS in
/-- The full actual operator trace norm on every finite disjoint simple
matrix field, all p>0, equals the integrated Schatten expression. -/
theorem actual_simpleBlock_traceMoment (A:K→Matrix I I ℂ) {p:ℝ} (hp:0<p)
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    localizedTraceWeight D hD
      (cfc (fun t:ℝ=>t^(p/2)) (star (simpleBlockOp D hD ι S hm A)*simpleBlockOp D hD ι S hm A))=
      ∑k:K,volume (S k)*ENNReal.ofReal ((finiteSchatten p (A k))^p) := by
  let φ:=simpleBlockHom D hD ι S hm hS
  let B:K→Matrix I I ℂ:=star A*A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf0:f 0=0:=Real.zero_rpow (by positivity)
  have hB(k:K):IsSelfAdjoint (B k):=IsSelfAdjoint.star_mul_self (A k)
  have hφB:φ B=star (φ A)*φ A:=by rw [show B=star A*A from rfl,map_mul,map_star]
  have he:cfc f (star (φ A)*φ A)=∑k:K,cfc f
      (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k)) := by
    rw [←hφB]
    change cfc f (simpleBlockOp D hD ι S hm B)=_
    rw [←simpleBlockOp_cfc D hD ι S hm hS B hB f hf hf0]
    unfold simpleBlockOp
    apply Finset.sum_congr rfl
    intro k hk
    rw [finiteBlockOp_cfc D hD (S k) (hm k) ι (B k) (hB k) f hf hf0]
    change cfc f (finiteBlockOp D hD (S k) (hm k) ι (star (A k)*A k))=_
    rw [finiteBlockOp_mul,finiteBlockOp_star]
  let V:=fun k:K=>cfc f (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k))
  have hVMem(k:K):V k∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    have hM:=finiteBlockOp_mem D hD (S k) (hm k) ι (A k)
    apply tensor_cfc_mem_of_bicommutant
    · exact actual_bicomm_mul _ (tensorVN_star_mem_general D hD _ hM) hM
    · exact IsSelfAdjoint.star_mul_self _
    · exact hf
  have hVPos(k:K):0≤V k := by
    apply cfc_nonneg
    intro x hx
    exact Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg _) hx) _
  change localizedTraceWeight D hD (cfc f (star (φ A)*φ A))=_
  rw [he,actual_trace_nonnegative_sum D hD Finset.univ V (fun k _=>hVMem k)
    (fun k _ v=>actual_positive_quad (V k) (hVPos k) v)]
  simp_rw [V,show f=(fun t:ℝ=>t^(p/2)) from rfl,finiteBlock_actual_trace_pow_general D hD _ _ ι _ hp (hSD _) (hSf _)]
  apply Finset.sum_congr rfl
  intro k hk
  unfold finiteSchatten
  let w:ℝ:=∑i:I,Real.rpow ((Matrix.posSemidef_conjTranspose_mul_self (A k)).1.eigenvalues i) (p/2)
  have hw:0≤w:=Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self (A k)).eigenvalues_nonneg i) _)
  change ENNReal.ofReal w*volume (S k)=volume (S k)*ENNReal.ofReal ((w^(1/p))^p)
  rw [←Real.rpow_mul hw,show (1/p)*p=1 by field_simp,Real.rpow_one,mul_comm]
end
end R407

end

/-! ## R407.ActualFiniteAverageApprox -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)

def cornerCellLocalized {I:Type*}[Fintype I](q:SimpleFunc D (I×I→ℂ))(k:q.range):localizedE d :=
  ⟨simpleCornerCell D E q k,simpleCornerCell_measurable D hD E hE q k,
    (measure_mono (fun _ hx=>(simpleCornerCell_sub D E q k hx).2)).trans_lt hEf⟩

def averagingMatrixField {I:Type*}[Fintype I](ι:I↪Γ)(T:OrbitOp (Γ:=Γ) D)
    (q:SimpleFunc D (I×I→ℂ))(k:q.range):Matrix I I ℂ :=
  let S:=cornerCellLocalized D hD E hE hEf q k
  if volume S.val≠0 then localAverageCompression D hD S.val S.property.1 S.property.2 ι T
    else fun i j=>k.val (i,j)

/-- Simultaneously approximates a true finite corner in ordinary
operator norm by a genuine finite simple field AND controls the complete
p-trace moment by the original actual VN operator, p≥1. No assumed
global field identity. -/
theorem actual_finiteCorner_average_approx (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (F:Finset Γ){δ:ℝ}(hδ:0<δ):
    ∃q:SimpleFunc D (F×F→ℂ),
      let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
      let S:=simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q)
        (averagingMatrixField D hD E hE hEf ι T q)
      ‖finiteOrbitProjection D E hE F*T*finiteOrbitProjection D E hE F-S‖≤δ ∧
      ∀p:ℝ,1≤p→localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star S*S))≤
        localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) := by
  let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
  let a(i j:F):D→ℂ:=boundedLocalEntry D hD E hE hEf T i.val j.val
  let f:D→(F×F→ℂ):=fun x z=>a z.1 z.2 x
  have hf:Measurable f:=Measurable.of_eval (fun z=>boundedLocalEntry_measurable D hD E hE hEf T z.1.val z.2.val)
  have hfC:∀x,‖f x‖≤‖T‖:=fun x=>(pi_norm_le_iff_of_nonneg (norm_nonneg T)).mpr
    (fun z=>boundedLocalEntry_bound D hD E hE hEf T z.1.val z.2.val x)
  let ε:=δ/(2*((Fintype.card F:ℝ)^2+1))
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨q,hq⟩:=bounded_measurable_uniform_simple f hf hfC hε
  let W:=cornerCellLocalized D hD E hE hEf q
  let A:=averagingMatrixField D hD E hE hEf ι T q
  have hA(k:q.range)(h0:volume (W k).val≠0):
      A k=localAverageCompression D hD (W k).val (W k).property.1 (W k).property.2 ι T:=by
    unfold A averagingMatrixField
    rw [if_pos h0]
  have hAclose(k:q.range)(i j:F):‖A k i j-k.val (i,j)‖≤ε:=by
    by_cases h0:volume (W k).val=0
    · unfold A averagingMatrixField
      rw [if_neg (not_not.mpr h0)]
      simp [hε.le]
    · rw [hA k h0]
      change ‖⟪normalizedOrbitLocalBasis D hD (W k).val (W k).property.1 (W k).property.2 (ι i),
        T (normalizedOrbitLocalBasis D hD (W k).val (W k).property.1 (W k).property.2 (ι j))⟫_ℂ-k.val (i,j)‖≤ε
      apply actual_averageEntry_close D hD E hE hEf (W k).val (W k).property.1 (W k).property.2
        (fun _ hx=>(simpleCornerCell_sub D E q k hx).2) (fun _ hx=>(simpleCornerCell_sub D E q k hx).1)
        T hT h0 (ι i) (ι j) _ hε.le
      intro x hx
      have hx':q x=k.val:=((simpleCornerCell_mem D E q k x).mp hx).2
      rw [←hx']
      change ‖a i j x-q x (i,j)‖≤ε
      rw [norm_sub_rev]
      exact (norm_le_pi_norm (q x-f x) (i,j)).trans (hq x).le
  let b(i j:F):D→ℂ:=remappedCornerEntry D E q A i j
  have hAB(i j:F)(x:D):‖a i j x-b i j x‖≤2*ε:=by
    by_cases hx:x.val∈E
    · let k:q.range:=⟨q x,q.mem_range_self x⟩
      have h1:‖a i j x-k.val (i,j)‖≤ε:=by
        change ‖a i j x-q x (i,j)‖≤ε
        rw [norm_sub_rev]
        exact (norm_le_pi_norm (q x-f x) (i,j)).trans (hq x).le
      have h2:=hAclose k i j
      change ‖a i j x-(if x.val∈E then A ⟨q x,q.mem_range_self x⟩ i j else 0)‖≤_
      rw [if_pos hx]
      change ‖a i j x-A k i j‖≤_
      have he:a i j x-A k i j=(a i j x-k.val (i,j))+(k.val (i,j)-A k i j):=by ring
      rw [he]
      exact (norm_add_le _ _).trans (by rw [norm_sub_rev (k.val (i,j))];linarith)
    · simp [a,b,remappedCornerEntry,boundedLocalEntry,hx,hε.le]
  have hB(i j:F)(x:D):‖b i j x‖≤‖T‖+2*ε:=by
    have ha:=boundedLocalEntry_bound D hD E hE hEf T i.val j.val x
    change ‖a i j x‖≤‖T‖ at ha
    have hsub:‖b i j x-a i j x‖≤2*ε:=by rw [norm_sub_rev];exact hAB i j x
    have he:b i j x=(b i j x-a i j x)+a i j x:=by ring
    rw [he]
    exact (norm_add_le _ _).trans (by linarith)
  let S:=simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q) A
  refine ⟨q,?_⟩
  change ‖finiteOrbitProjection D E hE F*T*finiteOrbitProjection D E hE F-S‖≤δ ∧ _
  constructor
  · unfold S
    rw [actual_finiteCorner_weighted_representation D hD E hE hEf T hT F,
      remappedCornerBlock_eq_weighted D hD E hE q A ι (by positivity:0≤‖T‖+2*ε) hB]
    have h1:weightedFiniteCorner D hD E hE hEf T F=
        ∑i:F,∑j:F,orbitMatrixUnit D hD (a i j)
          (boundedLocalEntry_measurable D hD E hE hEf T i.val j.val) (norm_nonneg T)
          (boundedLocalEntry_bound D hD E hE hEf T i.val j.val) (ι i) (ι j) := by
      unfold weightedFiniteCorner
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_attach]
      rfl
    rw [h1]
    apply (weightedBlock_uniform_diff D hD ι a b (fun i j=>boundedLocalEntry_measurable D hD E hE hEf T _ _)
      (fun i j=>remappedCornerEntry_measurable D E hE q A _ _)
      (norm_nonneg T) (by positivity:0≤‖T‖+2*ε) (by positivity:0≤2*ε)
      (fun i j x=>boundedLocalEntry_bound D hD E hE hEf T _ _ _) hB hAB).trans
    unfold ε
    simp only [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  · intro p hp
    change localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star S*S))≤_
    unfold S
    have hWsub(k:q.range):(W k).val⊆D:=fun _ hx=>(simpleCornerCell_sub D E q k hx).1
    have hWdis:Pairwise (fun a b=>Disjoint (W a).val (W b).val):=simpleCornerCell_disjoint D E q
    have ht:=actual_simpleBlock_traceMoment D hD ι (simpleCornerCell D E q)
      (simpleCornerCell_measurable D hD E hE q) (simpleCornerCell_disjoint D E q) A
      (zero_lt_one.trans_le hp) hWsub (fun k=>(W k).property.2)
    rw [ht]
    exact partitionAverage_trace_budget D hD ι Finset.univ W hWdis hWsub T hT A (fun k hk=>hA k) hp
end
end R407

end
