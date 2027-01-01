module
public import R587.ActualSubgroupCosetCoordinates
@[expose] public section
noncomputable section
namespace R587
open scoped ENNReal InnerProductSpace
open Filter Set
variable {Γ Δ:Type*}[Group Γ][Group Δ][DecidableEq Γ][DecidableEq Δ]
variable (i:Γ→*Δ)(hi:Function.Injective i)

theorem groupHilbert_sum_sq {G:Type*}(x:GroupHilbert G):
    Summable (fun g:G=>‖x g‖^2):=by
  have H:Summable (fun g:G=>‖x g‖^(2:ENNReal).toReal):=(lp.memℓp x).summable (by norm_num)
  simpa [Real.rpow_natCast] using H

theorem groupHilbert_norm_sq {G:Type*}(x:GroupHilbert G):
    ‖x‖^2=∑'g:G,‖x g‖^2:=by
  have H:=lp.norm_rpow_eq_tsum (by norm_num:0<(2:ENNReal).toReal) x
  simpa [Real.rpow_natCast] using H

def subgroupFiber (x:GroupHilbert Δ)(c:SubgroupRightCoset i):GroupHilbert Γ:=
  ⟨fun g=>x (i g*subgroupRep i c),by
    apply memℓp_gen
    have hInj:Function.Injective (fun g:Γ=>i g*subgroupRep i c):=fun a b h=>hi (mul_right_cancel h)
    have H:= (groupHilbert_sum_sq x).comp_injective hInj
    simpa [Real.rpow_natCast,Function.comp_def] using H⟩

theorem subgroupFiber_apply (x:GroupHilbert Δ)(c:SubgroupRightCoset i)(g:Γ):
    subgroupFiber i hi x c g=x (i g*subgroupRep i c):=rfl

theorem subgroupFiber_sum (x:GroupHilbert Δ):
    HasSum (fun c:SubgroupRightCoset i=>‖subgroupFiber i hi x c‖^2) (‖x‖^2):=by
  let E:=subgroupCosetEquiv i hi
  have hSum:Summable (fun cg:SubgroupRightCoset i×Γ=>‖x (E.symm cg)‖^2):=
    E.symm.summable_iff.mpr (groupHilbert_sum_sq x)
  have hF:∀c:SubgroupRightCoset i,Summable (fun g:Γ=>‖x (E.symm (c,g))‖^2):=hSum.prod_factor
  have hS:Summable (fun c:SubgroupRightCoset i=>∑'g:Γ,‖x (E.symm (c,g))‖^2):=
    (summable_prod_of_nonneg (fun _=>sq_nonneg _)).mp hSum |>.2
  have he:∀c:SubgroupRightCoset i,‖subgroupFiber i hi x c‖^2=∑'g:Γ,‖x (E.symm (c,g))‖^2:=by
    intro c
    rw [groupHilbert_norm_sq]
    rfl
  simp_rw [he]
  have hEq:(∑'cg:SubgroupRightCoset i×Γ,‖x (E.symm cg)‖^2)=(∑'g:Δ,‖x g‖^2):=E.symm.tsum_eq (fun g:Δ=>‖x g‖^2)
  have heq:(∑'c:SubgroupRightCoset i,∑'g:Γ,‖x (E.symm (c,g))‖^2)=‖x‖^2:=by
    rw [←hSum.tsum_prod,hEq,groupHilbert_norm_sq]
  rw [←heq]
  exact hS.hasSum

def subgroupFiberProjection (c:SubgroupRightCoset i):GroupHilbert Δ→L[ℂ]GroupHilbert Γ:=
  LinearMap.mkContinuous
    {toFun:=fun x=>subgroupFiber i hi x c
     map_add':=by intro x y;apply lp.ext;funext g;rfl
     map_smul':=by intro a x;apply lp.ext;funext g;rfl} 1 (fun x=>by
       rw [one_mul]
       have H:=subgroupFiber_sum i hi x
       have h:=H.summable.le_tsum c (fun _ _=>sq_nonneg _)
       change ‖subgroupFiber i hi x c‖≤‖x‖
       rw [H.tsum_eq] at h
       exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h)

def subgroupAssemble (v:SubgroupRightCoset i→GroupHilbert Γ)
    (hv:Summable (fun c=>‖v c‖^2)):GroupHilbert Δ:=
  ⟨fun x=>v (subgroupCoset i x) (subgroupCoordinate i x),by
    apply memℓp_gen
    let E:=subgroupCosetEquiv i hi
    have H:Summable (fun cg:SubgroupRightCoset i×Γ=>‖v cg.1 cg.2‖^2):=by
      apply (summable_prod_of_nonneg (fun _=>sq_nonneg _)).mpr
      refine ⟨fun c=>groupHilbert_sum_sq (v c),?_⟩
      simp_rw [←groupHilbert_norm_sq]
      exact hv
    have h:=E.summable_iff.mpr H
    simpa [Real.rpow_natCast,E,subgroupCosetEquiv,Function.comp_def] using h⟩

theorem subgroupFiber_assemble (v:SubgroupRightCoset i→GroupHilbert Γ)(hv:Summable (fun c=>‖v c‖^2))(c:SubgroupRightCoset i):
    subgroupFiber i hi (subgroupAssemble i hi v hv) c=v c:=by
  apply lp.ext
  funext g
  change v (subgroupCoset i (i g*subgroupRep i c)) (subgroupCoordinate i (i g*subgroupRep i c))=v c g
  have H:subgroupCosetEquiv i hi (i g*subgroupRep i c)=(c,g):=by
    change subgroupCosetEquiv i hi ((subgroupCosetEquiv i hi).symm (c,g))=(c,g)
    exact (subgroupCosetEquiv i hi).apply_symm_apply (c,g)
  exact congrArg (fun x:SubgroupRightCoset i×Γ=>v x.1 x.2) H

theorem subgroupFiber_ext {x y:GroupHilbert Δ}(h:∀c,subgroupFiber i hi x c=subgroupFiber i hi y c):x=y:=by
  apply lp.ext;funext g
  have H:=congrArg (fun x:GroupHilbert Γ=>x (subgroupCoordinate i g)) (h (subgroupCoset i g))
  change x ((subgroupCosetEquiv i hi).symm ((subgroupCosetEquiv i hi) g))=
    y ((subgroupCosetEquiv i hi).symm ((subgroupCosetEquiv i hi) g)) at H
  simpa using H

theorem subgroupAssemble_norm_sq (v:SubgroupRightCoset i→GroupHilbert Γ)(hv:Summable (fun c=>‖v c‖^2)):
    ‖subgroupAssemble i hi v hv‖^2=∑'c,‖v c‖^2:=by
  have H:=subgroupFiber_sum i hi (subgroupAssemble i hi v hv)
  simp_rw [subgroupFiber_assemble] at H
  exact H.tsum_eq.symm

end R587
