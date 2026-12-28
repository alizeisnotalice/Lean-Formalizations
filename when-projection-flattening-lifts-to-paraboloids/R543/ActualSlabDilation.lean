module

public import R543.ActualGroupedLocal
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def slabDilation {d:ℕ}(θ:EVec d)(r c:ℝ):EVec d →L[ℝ] EVec d :=
  c•(ContinuousLinearMap.id ℝ _+(r⁻¹-1)•InnerProductSpace.rankOne ℝ θ θ)

theorem slabDilation_apply {d:ℕ}(θ x:EVec d)(r c:ℝ):
    slabDilation θ r c x=c•(x+((r⁻¹-1)*⟪θ,x⟫)•θ) :=by
  simp [slabDilation,smul_smul,mul_assoc]

theorem normal_orthonormal_basis {n:ℕ}(θ:EVec (n+1))(hθ:‖θ‖=1):
    ∃b:OrthonormalBasis (Fin (n+1)) ℝ (EVec (n+1)),b 0=θ :=by
  let s: Set (Fin (n+1)):={0}
  let v:Fin (n+1)→EVec (n+1):=fun _=>θ
  have hO:Orthonormal ℝ (s.domRestrict v):=by
    rw [orthonormal_iff_ite]
    intro i j
    have hij:i=j:=Subtype.ext ((show i.val=0 from i.property).trans (show j.val=0 from j.property).symm)
    rw [hij,if_pos rfl]
    change ⟪θ,θ⟫=1
    rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  obtain ⟨b,hb⟩:=hO.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b,hb 0 (mem_singleton _)⟩

theorem slabDilation_det {n:ℕ}(θ:EVec (n+1))(hθ:‖θ‖=1){r c:ℝ}(hr:0< r):
    LinearMap.det (slabDilation θ r c).toLinearMap=c^(n+1)/r :=by
  obtain ⟨b,hb⟩:=normal_orthonormal_basis θ hθ
  let w(i:Fin (n+1)):ℝ:=if i=0 then c/r else c
  have hEig(i:Fin (n+1)):slabDilation θ r c (b i)=w i•b i :=by
    rw [slabDilation_apply]
    by_cases hi:i=0
    · subst i
      rw [hb,real_inner_self_eq_norm_sq,hθ,one_pow,mul_one]
      calc
        _ = c•((1+(r⁻¹-1))•θ):=by rw [add_smul,one_smul]
        _ = _:=by rw [show 1+(r⁻¹-1)=r⁻¹ by ring,smul_smul];simp [w,div_eq_mul_inv]
    · have hh:⟪θ,b i⟫=0:=by rw [←hb];exact b.orthonormal.2 (Ne.symm hi)
      rw [hh,mul_zero,zero_smul,add_zero]
      simp [w,hi]
  have hmat:LinearMap.toMatrix b.toBasis b.toBasis (slabDilation θ r c).toLinearMap=Matrix.diagonal w :=by
    ext i j
    rw [LinearMap.toMatrix_apply,show (slabDilation θ r c).toLinearMap (b.toBasis j)=slabDilation θ r c (b j) from rfl,
      hEig, map_smul]
    simp [Matrix.diagonal_apply,smul_eq_mul]
    split <;> simp_all
  rw [←LinearMap.det_toMatrix b.toBasis,hmat,Matrix.det_diagonal,Fin.prod_univ_succ]
  simp [w,Finset.prod_const,div_eq_mul_inv,pow_succ]
  ring

theorem slabDilation_symmetry {d:ℕ}(θ x y:EVec d)(r c:ℝ):
    ⟪x,slabDilation θ r c y⟫=⟪slabDilation θ r c x,y⟫ :=by
  rw [slabDilation_apply,slabDilation_apply,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm x θ]
  ring

theorem slabDilation_norm_bound {d:ℕ}(θ x:EVec d)(hθ:‖θ‖=1){r c:ℝ}(hr:0< r)(hr1:r ≤ 1)(hc:0≤ c):
    ‖slabDilation θ r c x‖ ≤ (c/r)*‖x‖ :=by
  have hri:1≤ r⁻¹:=(one_le_inv₀ hr).mpr hr1
  have hri':0≤ r⁻¹-1:=sub_nonneg.mpr hri
  rw [slabDilation_apply,norm_smul,Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hri',hθ,mul_one]
  have h:=abs_real_inner_le_norm θ x
  rw [hθ,one_mul] at h
  have hh:=mul_le_mul_of_nonneg_left h hri'
  rw [div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left hh hc]

theorem slabDilation_small {d:ℕ}(θ x:EVec d)(hθ:‖θ‖=1){r c A M:ℝ}
    (hr:0< r)(hr1:r ≤ 1)(hc:0≤ c)(hA:‖x‖ ≤ A)(hM:|⟪θ,x⟫| ≤ M*r):
    ‖slabDilation θ r c x‖ ≤ c*(A+M) :=by
  have hri:1≤ r⁻¹:=(one_le_inv₀ hr).mpr hr1
  rw [slabDilation_apply,norm_smul,Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hri),hθ,mul_one]
  have h1:(r⁻¹-1)*|⟪θ,x⟫| ≤ r⁻¹*(M*r):=mul_le_mul (by linarith) hM (abs_nonneg _) (inv_nonneg.mpr hr.le)
  have he:r⁻¹*(M*r)=M:=by field_simp [hr.ne'] <;> ring
  rw [he] at h1
  exact mul_le_mul_of_nonneg_left (add_le_add hA h1) hc

end
end R543.Actual
