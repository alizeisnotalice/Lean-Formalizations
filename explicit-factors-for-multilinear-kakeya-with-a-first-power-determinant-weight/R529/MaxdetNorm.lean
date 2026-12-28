module
public import R529.ProjectedDeterminant

@[expose] public section
namespace R529
open Set Finset Matrix
open scoped BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

variable {n:ℕ}

def columnMatrix (v:Fin n→Space n):Matrix (Fin n) (Fin n) ℝ:=columns (fun i=>(v i).ofLp)

lemma columnMatrix_apply (v:Fin n→Space n)(i j:Fin n):columnMatrix v i j=v j i:=rfl

lemma columnMatrix_continuous (n:ℕ):Continuous (columnMatrix (n:=n)):=by
  apply continuous_matrix
  intro i j
  exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply j))

lemma coordinateColumn_identity (n:ℕ):columnMatrix (coordinateUnit (n:=n))=1:=by
  ext i j
  rw [columnMatrix_apply]
  simp [coordinateUnit,Matrix.one_apply,Pi.single_apply,eq_comm]

lemma columnMatrix_smul (v:Fin n→Space n)(c:ℝ):columnMatrix (fun i=>c•v i)=c•columnMatrix v:=by
  ext i j
  rfl

lemma columnMatrix_apply_vec (v:Fin n→Space n)(w:Space n):
    R450.matCLM (columnMatrix v) w=∑i:Fin n,w i•v i:=by
  apply WithLp.ofLp_injective
  funext j
  rw [R450.matCLM_mulVec]
  simp [Matrix.mulVec,dotProduct,columnMatrix_apply,WithLp.ofLp_sum,WithLp.ofLp_smul,mul_comm]

lemma columnMatrix_update (v:Fin n→Space n)(j:Fin n)(u:Space n):
    columnMatrix (Function.update v j u)=(columnMatrix v).updateCol j u.ofLp:=by
  ext i k
  by_cases hk:k=j
  · subst k;simp [columnMatrix_apply,Matrix.updateCol_self]
  · simp [columnMatrix_apply,Function.update_of_ne hk,Matrix.updateCol_ne hk]

lemma columnMatrix_det_update_linear (v:Fin n→Space n)(j:Fin n)(w:Space n):
    (columnMatrix (Function.update v j (R450.matCLM (columnMatrix v) w))).det=w j*(columnMatrix v).det:=by
  rw [columnMatrix_update]
  have he:(R450.matCLM (columnMatrix v) w).ofLp=(fun k=>∑i:Fin n,w i•columnMatrix v k i):=by
    funext k
    rw [columnMatrix_apply_vec]
    simp [WithLp.ofLp_sum,WithLp.ofLp_smul,columnMatrix_apply]
  rw [he,Matrix.det_updateCol_sum,smul_eq_mul]

lemma columnMatrix_det_update_smul (v:Fin n→Space n)(j:Fin n)(u:Space n)(c:ℝ):
    (columnMatrix (Function.update v j (c•u))).det=c*(columnMatrix (Function.update v j u)).det:=by
  rw [columnMatrix_update,columnMatrix_update,WithLp.ofLp_smul,Matrix.det_updateCol_smul]

/-- Maximal determinant columns in a compact homogeneous gauge ball.
The last inequality is the exact replacement argument, rather than
a condition imposed on the maximizing matrix. -/
theorem actual_maxdet_gauge (N:Space n→ℝ)(hN:Continuous N)(h0:∀v,0≤N v)
    (hsmul:∀c:ℝ,∀v,N (c•v)=|c| *N v)(hpos:∀v,v≠0→0<N v)
    (hcompact:IsCompact {v:Space n|N v≤1}):
    ∃v:Fin n→Space n,(∀i,N (v i)≤1)∧IsUnit (columnMatrix v)∧
      (∀w:Space n,∀i,|w i|≤N (R450.matCLM (columnMatrix v) w)):=by
  let K: Set (Space n):={v|N v≤1}
  let S:Set (Fin n→Space n):=Set.pi univ (fun _=>K)
  let H: (Fin n→Space n)→ℝ:=fun v=>|(columnMatrix v).det|
  have hS:IsCompact S:=isCompact_univ_pi fun _=>hcompact
  have hH:Continuous H:=((continuous_id.matrix_det:Continuous (fun A:Matrix (Fin n) (Fin n) ℝ=>A.det)).comp
    (columnMatrix_continuous n)).abs
  have hN0:N 0=0:=by simpa using hsmul 0 (0:Space n)
  have hSne:S.Nonempty:=⟨fun _=>0,fun i _=>by simpa [K,hN0]⟩
  obtain ⟨v,hv,hmax⟩:=hS.exists_isMaxOn hSne hH.continuousOn
  have hunit(i:Fin n):N (v i)≤1:=hv i (mem_univ _)
  let c:ℝ:=(1+∑i:Fin n,N (coordinateUnit i))⁻¹
  have hsum0:0≤∑i:Fin n,N (coordinateUnit i):=Finset.sum_nonneg fun i _=>h0 _
  have hc:0<c:=inv_pos.mpr (by linarith)
  have hcUnit(i:Fin n):N (c•coordinateUnit i)≤1:=by
    rw [hsmul,abs_of_nonneg hc.le]
    dsimp [c]
    rw [←div_eq_inv_mul,div_le_iff₀ (by linarith),one_mul]
    have hsum:=Finset.single_le_sum (f:=fun j:Fin n=>N (coordinateUnit j)) (fun j _=>h0 _) (Finset.mem_univ i)
    linarith
  have hp:0<H v:=by
    have hcv:(fun i:Fin n=>c•coordinateUnit i)∈S:=fun i hi=>hcUnit i
    have hdet:H (fun i:Fin n=>c•coordinateUnit i)>0:=by
      unfold H
      rw [columnMatrix_smul,coordinateColumn_identity,Matrix.det_smul,Matrix.det_one,mul_one,abs_of_nonneg (by positivity)]
      positivity
    exact hdet.trans_le (hmax hcv)
  have hdet:(columnMatrix v).det≠0:=abs_pos.mp hp
  have hT:IsUnit (columnMatrix v):=(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨v,hunit,hT,?_⟩
  intro w j
  by_cases hw:R450.matCLM (columnMatrix v) w=0
  · have hV:w=0:=by
      have hb := congrArg (R450.matCLM (columnMatrix v)⁻¹) hw
      rw [←radial_matCLM_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hT),radial_matCLM_one,map_zero] at hb
      exact hb
    subst w;simp [hN0]
  · let u:=R450.matCLM (columnMatrix v) w
    have hNu:0<N u:=hpos u hw
    let t:Space n:=(N u)⁻¹•u
    have ht:N t=1:=by
      dsimp [t];rw [hsmul,abs_of_nonneg (inv_nonneg.mpr hNu.le),inv_mul_cancel₀ hNu.ne']
    have hmem:Function.update v j t∈S:=by
      intro i hi
      by_cases hij:i=j
      · subst i;rw [Function.update_self];exact ht.le
      · rw [Function.update_of_ne hij];exact hunit i
    have HH:=hmax hmem
    change |(columnMatrix (Function.update v j t)).det|≤|(columnMatrix v).det| at HH
    rw [show t=(N u)⁻¹•u from rfl,columnMatrix_det_update_smul,columnMatrix_det_update_linear,abs_mul,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hNu.le)] at HH
    have H1:((N u)⁻¹*|w j|)*|(columnMatrix v).det|≤1*|(columnMatrix v).det|:=by simpa only [mul_assoc,one_mul] using HH
    have H2: (N u)⁻¹*|w j|≤1:=(mul_le_mul_iff_left₀ hp).mp H1
    rw [←div_eq_inv_mul,div_le_iff₀ hNu,one_mul] at H2
    exact H2

end
end R529
