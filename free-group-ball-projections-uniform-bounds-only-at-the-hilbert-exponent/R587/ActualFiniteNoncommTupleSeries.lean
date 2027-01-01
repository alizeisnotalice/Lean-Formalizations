module
public import R587.ActualCornerDegreeProducts
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A]

def finiteDegreeProd (V:ℕ→ℕ→A):(n:ℕ)→(Fin n→ℕ)→A
  | 0,_=>1
  | n+1,m=>finiteDegreeProd V n (fun i=>m i.castSucc)*V n (m (Fin.last n))

theorem freePrefixProduct_congr {V W:ℕ→A}(n:ℕ)(h:∀i<n,V i=W i):
    freePrefixProduct V n=freePrefixProduct W n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [freePrefixProduct,freePrefixProduct,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem finiteDegreeProd_eq_prefix (V:ℕ→ℕ→A){n:ℕ}(m:Fin n→ℕ){l:ℕ}(hl:l≤n):
    finiteDegreeProd V l (fun i=>m ⟨i.val,i.isLt.trans_le hl⟩)=
      freePrefixProduct (fun i=>if hi:i<n then V i (m ⟨i,hi⟩) else 1) l:=by
  induction l with
  | zero=>rfl
  | succ l ih=>
    rw [finiteDegreeProd,freePrefixProduct]
    congr 1
    · exact ih (by omega)
    · rw [dif_pos (by omega:l<n)]
      rfl

def degreeSnocEquiv (n:ℕ):(Fin n→ℕ)×ℕ≃(Fin (n+1)→ℕ):=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _=>ℕ))

theorem finiteDegreeProd_snoc (V:ℕ→ℕ→A)(n:ℕ)(m:(Fin n→ℕ)×ℕ):
    finiteDegreeProd V (n+1) (degreeSnocEquiv n m)=finiteDegreeProd V n m.1*V n m.2:=by
  unfold degreeSnocEquiv
  simp [finiteDegreeProd,Fin.snocEquiv_apply]

theorem finiteDegreeProd_abs (V:ℕ→ℕ→A)(n:ℕ)(hV:∀i<n,Summable (fun j:ℕ=>‖V i j‖)):
    Summable (fun m:Fin n→ℕ=>‖finiteDegreeProd V n m‖):=by
  induction n with
  | zero=>exact (hasSum_fintype _).summable
  | succ n ih=>
    have h₁:=ih (fun i hi=>hV i (by omega))
    have h₂:=hV n (by omega)
    have H:Summable (fun m:(Fin n→ℕ)×ℕ=>‖finiteDegreeProd V n m.1‖*‖V n m.2‖):=
      summable_mul_of_summable_norm (f:=fun m=>‖finiteDegreeProd V n m‖) (g:=fun j=>‖V n j‖)
        (by simpa only [norm_norm] using h₁) (by simpa only [norm_norm] using h₂)
    have hSum:Summable (fun m:(Fin n→ℕ)×ℕ=>‖finiteDegreeProd V n m.1*V n m.2‖):=
      H.of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_mul_le _ _)
    apply (degreeSnocEquiv n).summable_iff.mp
    simpa only [Function.comp_def,finiteDegreeProd_snoc] using hSum

theorem finiteDegreeProd_hasSum (V:ℕ→ℕ→A)(X:ℕ→A)(n:ℕ)
    (hV:∀i<n,Summable (fun j:ℕ=>‖V i j‖))(hX:∀i<n,HasSum (V i) (X i)):
    HasSum (finiteDegreeProd V n) (freePrefixProduct X n):=by
  induction n with
  | zero=>simpa [finiteDegreeProd,freePrefixProduct] using (hasSum_fintype (fun _ :Fin 0→ℕ=>(1:A)))
  | succ n ih=>
    have h₁:=ih (fun i hi=>hV i (by omega)) (fun i hi=>hX i (by omega))
    have h₂:=hX n (by omega)
    have hAbs:=finiteDegreeProd_abs V (n+1) hV
    have H:Summable (fun m:(Fin n→ℕ)×ℕ=>finiteDegreeProd V n m.1*V n m.2):=by
      have hh:Summable (fun m:(Fin n→ℕ)×ℕ=>‖finiteDegreeProd V n m.1*V n m.2‖):=by
        simpa only [Function.comp_def,finiteDegreeProd_snoc] using ((degreeSnocEquiv n).summable_iff.mpr hAbs)
      exact hh.of_norm
    have h:=h₁.mul h₂ H
    apply (degreeSnocEquiv n).hasSum_iff.mp
    simpa only [Function.comp_def,finiteDegreeProd_snoc,freePrefixProduct] using h

end R587
