module

public import R529.RadialGeometry
public import R529.Isotropy

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Matrix
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {n d:ℕ}

def stepCov (M:RadialMatrix n d):RadialMatrix n d:=
  (1/2:ℝ) • (1+(monoCount n d:ℝ) • M)

def stepEigen {M:RadialMatrix n d}(hM:M.PosSemidef)(i:Mono n d):ℝ:=
  (1+(monoCount n d:ℝ)*hM.isHermitian.eigenvalues i)/2

lemma stepEigen_pos {M:RadialMatrix n d}(hM:M.PosSemidef)(i:Mono n d):0<stepEigen hM i:=by
  unfold stepEigen
  have h:=hM.eigenvalues_nonneg i
  positivity

def eigenConj {M:RadialMatrix n d}(hM:M.PosSemidef)(b:Mono n d→ℝ):RadialMatrix n d:=
  (hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)*Matrix.diagonal b*
    (hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)ᴴ

lemma eigenConj_mul {M:RadialMatrix n d}(hM:M.PosSemidef)(a b:Mono n d→ℝ):
    eigenConj hM a*eigenConj hM b=eigenConj hM (fun i=>a i*b i):=by
  let U:RadialMatrix n d:=hM.isHermitian.eigenvectorUnitary
  have hU:Uᴴ*U=1:=by
    rw [←Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  change (U*Matrix.diagonal a*Uᴴ)*(U*Matrix.diagonal b*Uᴴ)=U*Matrix.diagonal (fun i=>a i*b i)*Uᴴ
  calc
    _=U*Matrix.diagonal a*(Uᴴ*U)*Matrix.diagonal b*Uᴴ:=by simp only [mul_assoc]
    _=U*(Matrix.diagonal a*Matrix.diagonal b)*Uᴴ:=by rw [hU,mul_one,mul_assoc U]
    _=_:=by rw [Matrix.diagonal_mul_diagonal]

lemma eigenConj_one {M:RadialMatrix n d}(hM:M.PosSemidef):eigenConj hM (fun _=>1)=1:=by
  unfold eigenConj
  rw [Matrix.diagonal_one,mul_one]
  exact Unitary.coe_mul_star_self _

lemma eigenConj_psd {M:RadialMatrix n d}(hM:M.PosSemidef)(a:Mono n d→ℝ)(ha:∀i,0≤a i):
    (eigenConj hM a).PosSemidef:=by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  exact Matrix.posSemidef_diagonal_iff.mpr ha

lemma eigenConj_hermitian {M:RadialMatrix n d}(hM:M.PosSemidef)(a:Mono n d→ℝ):
    (eigenConj hM a)ᴴ=eigenConj hM a:=by
  have he:(Matrix.diagonal a)ᴴ=Matrix.diagonal a:=by
    ext i j; by_cases h:i=j
    · subst j; simp
    · simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm h]
  simp only [eigenConj,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,he,Matrix.mul_assoc]

lemma stepCov_spectral {M:RadialMatrix n d}(hM:M.PosSemidef):
    stepCov M=eigenConj hM (stepEigen hM):=by
  unfold stepCov eigenConj stepEigen
  have hU:(hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)*
      (hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)ᴴ=1:=Unitary.coe_mul_star_self _
  have hSpec:M=(hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)*Matrix.diagonal hM.isHermitian.eigenvalues*
      (hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)ᴴ:=by
    simpa [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using hM.isHermitian.spectral_theorem
  have he:Matrix.diagonal (fun i=>(1+(monoCount n d:ℝ)*hM.isHermitian.eigenvalues i)/2)=
      (1/2:ℝ) • (1+(monoCount n d:ℝ) • Matrix.diagonal hM.isHermitian.eigenvalues):=by
    ext i j
    by_cases h:i=j
    · subst j; simp [div_eq_mul_inv];ring
    · simp [Matrix.diagonal_apply,h,Matrix.one_apply]
  rw [he,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,mul_smul_comm,smul_mul_assoc,hU,←hSpec]

def stepRoot {M:RadialMatrix n d}(hM:M.PosSemidef):RadialMatrix n d:=
  eigenConj hM (fun i=>√(stepEigen hM i))

def stepInverseRoot {M:RadialMatrix n d}(hM:M.PosSemidef):RadialMatrix n d:=
  eigenConj hM (fun i=>(√(stepEigen hM i))⁻¹)

lemma stepRoot_square {M:RadialMatrix n d}(hM:M.PosSemidef):
    stepRoot hM*stepRoot hM=stepCov M:=by
  rw [stepRoot,eigenConj_mul,stepCov_spectral hM]
  congr 1
  funext i
  exact Real.mul_self_sqrt (stepEigen_pos hM i).le

lemma stepRoot_eq_sqrt {M:RadialMatrix n d}(hM:M.PosSemidef):
    stepRoot hM=R450.msqrt (stepCov M):=
  (R450.msqrt_unique (eigenConj_psd hM _ (fun i=>Real.sqrt_nonneg _)) (stepRoot_square hM)).symm

lemma stepInverseRoot_mul_root {M:RadialMatrix n d}(hM:M.PosSemidef):
    stepInverseRoot hM*stepRoot hM=1:=by
  rw [stepInverseRoot,stepRoot,eigenConj_mul,←eigenConj_one hM]
  congr 1
  funext i
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (stepEigen_pos hM i)).ne'

lemma stepInverseRoot_posDef {M:RadialMatrix n d}(hM:M.PosSemidef):
    (stepInverseRoot hM).PosDef:=
  (eigenConj_psd hM _ (fun _=>by positivity)).posDef_iff_isUnit.mpr
    (isUnit_iff_exists_inv.mpr ⟨stepRoot hM,stepInverseRoot_mul_root hM⟩)

lemma stepInverseRoot_eq {M:RadialMatrix n d}(hM:M.PosSemidef):
    stepInverseRoot hM=(R450.msqrt (stepCov M))⁻¹:=by
  have he:=stepInverseRoot_mul_root hM
  rw [stepRoot_eq_sqrt] at he
  exact (Matrix.inv_eq_left_inv he).symm

lemma eigenConj_det {M:RadialMatrix n d}(hM:M.PosSemidef)(a:Mono n d→ℝ):
    (eigenConj hM a).det=∏i,a i:=by
  unfold eigenConj
  have hU:(hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)*
      (hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)ᴴ=1:=Unitary.coe_mul_star_self _
  have hD:=congrArg Matrix.det hU
  rw [Matrix.det_mul,Matrix.det_one] at hD
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  calc
    _=(hM.isHermitian.eigenvectorUnitary:RadialMatrix n d).det*
      (hM.isHermitian.eigenvectorUnitary:RadialMatrix n d)ᴴ.det*(∏i,a i):=by ring
    _=_:=by rw [hD,one_mul]

lemma stepInverseRoot_logdet {M:RadialMatrix n d}(hM:M.PosSemidef):
    Real.log |(stepInverseRoot hM).det|=-(∑i,Real.log (stepEigen hM i))/2:=by
  rw [stepInverseRoot,eigenConj_det,abs_of_pos (Finset.prod_pos (fun i _=>inv_pos.mpr (Real.sqrt_pos.mpr (stepEigen_pos hM i))))]
  rw [Real.log_prod (fun i _=>(inv_pos.mpr (Real.sqrt_pos.mpr (stepEigen_pos hM i))).ne')]
  have he(i:Mono n d):Real.log (√(stepEigen hM i))=Real.log (stepEigen hM i)/2:=Real.log_sqrt (stepEigen_pos hM i).le
  simp_rw [Real.log_inv,he]
  rw [Finset.sum_neg_distrib,←Finset.sum_div,neg_div]

end
end R529
