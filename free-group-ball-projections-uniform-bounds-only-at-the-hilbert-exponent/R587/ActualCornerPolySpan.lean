module
public import R587.ActualCornerScalarMeasure
@[expose] public section
noncomputable section
namespace R587
open Polynomial Set
open Polynomial.Chebyshev

theorem cornerScalarPoly_span_U {σ:ℝ}(hσ:0≤σ)(n:ℕ):
    U ℝ (n:ℤ)∈Submodule.span ℝ (range (cornerScalarPoly σ)):=by
  let S:=Submodule.span ℝ (range (cornerScalarPoly σ))
  have hd:0<Real.sqrt (1+σ):=by positivity
  induction n using Nat.twoStepInduction with
  | zero=>change U ℝ 0∈S;rw [U_zero];exact Submodule.subset_span ⟨0,rfl⟩
  | one=>
    have H:cornerScalarPoly σ 1∈S:=Submodule.subset_span (mem_range_self _)
    rw [cornerScalarPoly_one] at H
    have H' :=S.smul_mem (Real.sqrt (1+σ)) H
    rw [←C_mul',←mul_assoc,←map_mul,mul_inv_cancel₀ hd.ne',map_one,one_mul] at H'
    exact H'
  | more n h₀ h₁=>
    have H:cornerScalarPoly σ (n+2)∈S:=Submodule.subset_span (mem_range_self _)
    have he:cornerScalarPoly σ (n+2)=C ((Real.sqrt (1+σ))⁻¹)*(U ℝ ((n+2:ℕ):ℤ)-C σ*U ℝ (n:ℤ)):=by
      rw [show n+2=n+1+1 by omega,cornerScalarPoly]
      rw [show ((n+1+1:ℕ):ℤ)-2=(n:ℤ) by omega]
    rw [he] at H
    have H' :=S.smul_mem (Real.sqrt (1+σ)) H
    rw [←C_mul',←mul_assoc,←map_mul,mul_inv_cancel₀ hd.ne',map_one,one_mul] at H'
    have H'' :=S.add_mem H' (S.smul_mem σ h₀)
    rw [←C_mul',sub_add_cancel] at H''
    exact H''

theorem cornerU_span_mulX {P:Polynomial ℝ}(hP:P∈Submodule.span ℝ (range fun n:ℕ=>U ℝ (n:ℤ))):
    X*P∈Submodule.span ℝ (range fun n:ℕ=>U ℝ (n:ℤ)):=by
  let S:=Submodule.span ℝ (range fun n:ℕ=>U ℝ (n:ℤ))
  induction hP using Submodule.span_induction with
  | mem P hP=>
    obtain ⟨n,rfl⟩:=hP
    cases n with
    | zero=>
      have H:S = S:=rfl
      have h1:U ℝ 1∈S:=Submodule.subset_span ⟨1,rfl⟩
      have H:=S.smul_mem (1/2:ℝ) h1
      change X*U ℝ 0∈S
      rw [U_zero,mul_one]
      rw [U_one,←C_mul',←mul_assoc] at H
      have he:C (1/2:ℝ)*2=(1:Polynomial ℝ):=by
        rw [←map_ofNat (Polynomial.C (R:=ℝ)) 2,←map_mul];norm_num
      rwa [he,one_mul] at H
    | succ n=>
      have H₀:U ℝ (n:ℤ)∈S:=Submodule.subset_span (mem_range_self n)
      have H₁:U ℝ ((n+2:ℕ):ℤ)∈S:=Submodule.subset_span (mem_range_self (n+2))
      have H:=S.smul_mem (1/2:ℝ) (S.add_mem H₁ H₀)
      have he:U ℝ ((n+2:ℕ):ℤ)=2*X*U ℝ ((n+1:ℕ):ℤ)-U ℝ (n:ℤ):=by
        push_cast;exact U_add_two ℝ _
      rw [he,sub_add_cancel,←C_mul',←mul_assoc,←mul_assoc] at H
      have hTwo:C (1/2:ℝ)*2=(1:Polynomial ℝ):=by
        rw [←map_ofNat (Polynomial.C (R:=ℝ)) 2,←map_mul];norm_num
      rw [hTwo,one_mul] at H
      exact H
  | zero=>simp
  | add x y _ _ hx hy=>rw [mul_add];exact S.add_mem hx hy
  | smul c x _ hx=>rw [mul_smul_comm];exact S.smul_mem c hx

theorem cornerU_span_all (P:Polynomial ℝ):P∈Submodule.span ℝ (range fun n:ℕ=>U ℝ (n:ℤ)):=by
  let S:=Submodule.span ℝ (range fun n:ℕ=>U ℝ (n:ℤ))
  have hPow:∀n:ℕ,X^n∈S:=by
    intro n
    induction n with
    | zero=>rw [pow_zero,←U_zero ℝ];exact Submodule.subset_span ⟨0,rfl⟩
    | succ n ih=>rw [pow_succ'];exact cornerU_span_mulX ih
  induction P using Polynomial.induction_on' with
  | add p q hp hq=>exact S.add_mem hp hq
  | monomial n c=>rw [←C_mul_X_pow_eq_monomial,C_mul'];exact S.smul_mem c (hPow n)

theorem cornerScalarPoly_span_all {σ:ℝ}(hσ:0≤σ)(P:Polynomial ℝ):
    P∈Submodule.span ℝ (range (cornerScalarPoly σ)):=by
  have H:Submodule.span ℝ (range fun n:ℕ=>U ℝ (n:ℤ))≤Submodule.span ℝ (range (cornerScalarPoly σ)):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact cornerScalarPoly_span_U hσ n
  exact H (cornerU_span_all P)

end R587
