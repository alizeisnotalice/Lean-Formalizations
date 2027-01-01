module
public import R587.PublicPaperVocabulary
public import R587.ActualFreeResolvent
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder Ring
open Set

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- R587.freeSqrt is defined in the literal public mathematical vocabulary.

-- R587.freeSqrt_nonneg is defined in the literal public mathematical vocabulary.

-- R587.freeSqrt_sq is defined in the literal public mathematical vocabulary.

theorem freeSqrt_mem (P:StarSubalgebra ℂ A)(hP:IsClosed (P:Set A)){D:A}(hDP:D∈P):
    freeSqrt D∈P:=by
  letI:=hP
  exact cfc_mem _ hDP

theorem freeSqrt_resolvent_commute {D:A}(hD:0≤D){s:ℝ}(hs:0 ≤ s):
    Commute (freeSqrt D) (freeResolvent D s):=by
  rw [freeResolvent_cfc hD hs]
  exact ((Commute.refl D).cfc_real (fun x:ℝ=>(1+s*x)⁻¹)).symm.cfc_real Real.sqrt

theorem freeSqrt_sandwich {D B:A}(hD:0≤D)(hB:0≤B){K:ℝ}(hBD:B≤K•1):
    0≤freeSqrt D*B*freeSqrt D ∧ freeSqrt D*B*freeSqrt D≤K•D:=by
  let C:=freeSqrt D
  have hC:star C=C:=(freeSqrt_nonneg hD).isSelfAdjoint
  have h₀:=star_left_conjugate_le_conjugate hB C
  have h₁:=star_left_conjugate_le_conjugate hBD C
  rw [hC, mul_zero,zero_mul] at h₀
  rw [hC,mul_smul_comm,mul_one,smul_mul_assoc,freeSqrt_sq hD] at h₁
  exact ⟨h₀,h₁⟩

theorem freeSqrt_sandwich_trace (τ:RealTracialState A){D B:A}(hD:0≤D):
    τ (freeSqrt D*B*freeSqrt D)=τ (D*B):=by
  rw [τ.tracial (freeSqrt D*B) (freeSqrt D),←mul_assoc,freeSqrt_sq hD]

/-- The actual operator resolvent inequality in Lemma 2.1.  The
two centered-factor identities are genuine algebraic consequences
of the centered alternating words (established separately), with
all actual resolvent/sqrt/CFC terms in the preceding closed algebra. -/
theorem free_resolvent_trace_step (τ:RealTracialState A){P Q:StarSubalgebra ℂ A}
    (hP:IsClosed (P:Set A))(H:CenteredPairRelations τ P Q)
    {D B:A}(hDP:D∈P)(hBQ:B∈Q)(hD:0≤D)(hB:0≤B)(hBmean:τ B=1)
    {K s:ℝ}(hK:1≤K)(hBK:B≤K•1)(hs:0 ≤ s):
    let E:=freeSqrt D*B*freeSqrt D
    τ (freeResolvent E s)-τ (freeResolvent D s)≥
      (τ ((B-1)^2)/K)*τ (s•(D*freeResolvent D s))*
        τ (s•(D*freeResolvent D s^2)):=by
  dsimp only
  let C:=freeSqrt D
  let R:=freeResolvent D s
  let E:=C*B*C
  let Rplus:=freeResolvent E s
  let h:=B-1
  let T:=s•(C*h*C)
  have hCstar:star C=C:=(freeSqrt_nonneg hD).isSelfAdjoint
  have hCC:C*C=D:=freeSqrt_sq hD
  have hCmem:C∈P:=freeSqrt_mem P hP hDP
  have hRmem:R∈P:=freeResolvent_mem hD hs P hP hDP
  have hRstar:star R=R:=freeResolvent_selfAdjoint hD hs
  have hHmem:h∈Q:=Q.sub_mem hBQ Q.one_mem
  have hHmean:τ h=0:=by dsimp [h];rw [τ.map_sub,hBmean,τ.normalized,sub_self]
  have hHstar:star h=h:=by dsimp [h];rw [star_sub,show star B=B from hB.isSelfAdjoint,star_one]
  have hCR:C*R=R*C:=(freeSqrt_resolvent_commute hD hs).eq
  have hCRC:C*R*C=D*R:=by rw [mul_assoc,←hCR,←mul_assoc,hCC]
  have hCRRC:C*R*R*C=D*R^2:=by
    calc
      _=C*R*(R*C):=by noncomm_ring
      _=C*R*(C*R):=by rw [←hCR]
      _=C*R*C*R:=by noncomm_ring
      _=D*R^2:=by rw [hCRC,mul_assoc,pow_two]
  have hDRS:IsSelfAdjoint (D*R):=by
    change star (D*R)=D*R
    rw [←hCRC]
    simp [star_mul,hCstar,hRstar,mul_assoc]
  have hDRRS:IsSelfAdjoint (D*R^2):=by
    change star (D*R^2)=D*R^2
    rw [←hCRRC]
    simp [star_mul,hCstar,hRstar,mul_assoc]
  have hE₀:0≤E:=(freeSqrt_sandwich hD hB hBK).1
  have hEupper:E≤K•D:=(freeSqrt_sandwich hD hB hBK).2
  have hRorder:K⁻¹•R≤Rplus:=freeResolvent_order hD hE₀ hs hK hEupper
  have hU:1+s•D+T=1+s•E:=by
    dsimp [T,h,E]
    simp only [mul_sub,sub_mul,mul_one,smul_sub,hCC]
    abel
  have hRes:Rplus=R-R*T*R+R*T*Rplus*T*R:=by
    have HH:=resolvent_two_step (1+s•D) T (freeResolvent_unit hD hs)
      (by rw [hU];exact freeResolvent_unit hE₀ hs)
    rw [hU] at HH
    exact HH
  have hTstar:star T=T:=by
    dsimp [T]
    simp only [star_smul,star_trivial,star_mul,hCstar,hHstar,mul_assoc]
  have hlinear:τ (R*T*R)=0:=by
    dsimp only [T]
    rw [mul_smul_comm,smul_mul_assoc,τ.map_smul]
    have he:R*(C*h*C)*R=(R*C)*h*(C*R):=by noncomm_ring
    rw [he,τ.tracial ((R*C)*h) (C*R)]
    have he':C*R*(R*C*h)=(C*R*R*C)*h:=by noncomm_ring
    rw [he',hCRRC,centeredPair_single τ H _ _ (P.mul_mem hDP (P.pow_mem hRmem 2)) hHmem hDRRS hHstar hHmean,mul_zero]
  have hquad:τ (R*T*R*T*R)=(s*s)*τ (h*h)*τ (D*R^2)*τ (D*R):=by
    dsimp only [T]
    have he:R*(s•(C*h*C))*R*(s•(C*h*C))*R=
        (s*s)•((R*C)*h*(C*R*C)*h*(C*R)):=by
      simp only [mul_smul_comm,smul_mul_assoc,smul_smul]
      congr 1
      noncomm_ring
    rw [he,τ.map_smul,τ.tracial ((R*C)*h*(C*R*C)*h) (C*R)]
    have he':(C*R)*((R*C)*h*(C*R*C)*h)=(C*R*R*C)*h*(C*R*C)*h:=by noncomm_ring
    rw [he',hCRRC,hCRC,centeredPair_double τ H _ _ _ (P.mul_mem hDP (P.pow_mem hRmem 2))
      (P.mul_mem hDP hRmem) hHmem hDRRS hDRS hHstar hHmean]
    ring
  have hmono:=τ.monotone (star_left_conjugate_le_conjugate hRorder (T*R))
  simp only [star_mul,hTstar,hRstar] at hmono
  have he₁:R*T*(K⁻¹•R)*(T*R)=K⁻¹•(R*T*R*T*R):=by
    simp only [mul_smul_comm,smul_mul_assoc]
    congr 1
    noncomm_ring
  have he₂:R*T*Rplus*(T*R)=R*T*Rplus*T*R:=by noncomm_ring
  rw [he₁,he₂,τ.map_smul,hquad] at hmono
  change τ Rplus-τ R≥τ (h^2)/K*τ (s•(D*R))*τ (s•(D*R^2))
  rw [hRes,τ.map_add,τ.map_sub,hlinear,sub_zero,τ.map_smul,τ.map_smul,pow_two,div_eq_mul_inv]
  nlinarith only [hmono]

end R587
