module
public import Gap.Recovery.ActualPhaseP31RoughCurrentIntegral
public import Gap.Recovery.ActualPhaseP31RoughAngle
public import Gap.Recovery.ActualPhaseP31WeakRoughGraph
public import Gap.Recovery.ActualPhaseP31WeakTransferCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ G b w W J p : Amb n→ℝ}
  {A U : Amb n→End n} {dG db dw dP : Amb n→Amb n} {s δ M : ℝ}

set_option maxHeartbeats 3800000 in
/-- M22 before log time integration on the real weak marker, with
independent resolvent scale δ and actual source support. The right
side is a linear combination of the physical costs, so they may be
summed before using their uniform actual common-weight budgets. -/
theorem weak_round_M22_rough_at (hn : 0<n) (pair : SmoothPair ρ A)
    (hs : 0<s) (hδ : 0<δ) (hM : 0≤M) (u v : RoundDomain n)
    (hu : ∀ᵐ x∂round n,|roundH2Value u x|≤M)
    (hv : ∀ᵐ x∂round n,|roundH2Value v x|≤M)
    (hG : VolumeHOne G dG) (hb : VolumeHOne b db) (hw : VolumeHOne w dw)
    (hGB : ∀ᵐ x∂round n,|G x|≤M) (hbB : ∀ᵐ x∂round n,|b x|≤M)
    (hwB : ∀ᵐ x∂round n,|w x|≤M)
    (hWB : ∀ᵐ x∂round n,W x∈Icc 0 M) (hWm : MemLp W 2 (round n))
    (hU : MemLp (fun x=>Geometry.tensorCoordinates (U x)) 2 (round n)) (hp : MemLp p 2 (round n))
    (hP : AEStronglyMeasurable (projected U p) (round n))
    {BP Bθ : ℝ}
    (hPB : ∀ᵐ x∂round n,‖projected U p x‖≤BP)
    (hDP : MemLp dP 2 (round n))
    (hθ : AEStronglyMeasurable (fun x=>ρ x*angle A U p x) (round n))
    (hθB : ∀ᵐ x∂round n,‖ρ x*angle A U p x‖≤Bθ)
    (hGreen :
      let P:=projected U p
      (∫ x,roundH2Value u x*⟪Geometry.tensorCoordinates (P x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
        -(∫ x,roundH2Value u x*⟪dP x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫ x,⟪P x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n)
    (hCharge : ∀ᵐ x∂round n,s*roundH2D n u x=ρ x*b x)
    (heq : ∀ᵐ x∂round n,δ*b x=G x-roundH2Value u x)
    (hdEq : ∀ᵐ x∂round n,δ • db x=dG x-roundH2Gradient u x)
    (hSup : ∀ᵐ x∂round n,(G x=0 ∧ dG x=0)∨1≤M*W x)
    (hGW : ∀ᵐ x∂round n,(G x)^2≤M*W x)
    (hAng : ∀ᵐ x∂round n,0≤angle A U p x)
    (hFish : ActualWeakFisher (projected U p) dP J) (hJi : Integrable J (round n)) :
    let F:=roundH2Value u
    let L:=roundH2Value v
    let dF:=roundH2Gradient u
    let dL:=roundH2Gradient v
    let Z:=roundGraphCorrectedTensor A pair.2.1.continuous s u
    let Zo x:=Geometry.tensorCoordinates (s • roundH2Hess v x+(ρ x*w x) • complement A x-U x)
    let E (V : Amb n→Amb n) x:=ρ x*⟪A x (V x),V x⟫_ℝ
    let costZ:=(∫ x,‖Zo x‖^2∂round n)+(∫ x,‖Z x‖^2∂round n)+
      (∫ x,(ρ x*w x)^2*(1-hsSq (complement A x))∂round n)+
      (∫ x,(ρ x*b x)^2*(1-hsSq (complement A x))∂round n)
    let costV:=(∫ x,‖dL x‖^2∂round n)+(∫ x,‖dF x‖^2∂round n)
    let costA:=∫ x,W x*ρ x*angle A U p x∂round n
    let costC:=2*M*((∫ x,E dw x∂round n)+(∫ x,E dF x∂round n))+
      (M^2/2)*(∫ x,J x∂round n)+δ⁻¹*M*((∫ x,E dG x∂round n)+(∫ x,E dF x∂round n)+
        2*M*(∫ x,W x*E dL x∂round n))+M*((∫ x,E db x∂round n)+(∫ x,E dF x∂round n))
    (∫ x,⟪projected U p x (dF x),dF x⟫_ℝ∂round n)+
      δ⁻¹*s⁻¹*(∫ x,F x^2*ρ x*angle A U p x∂round n)≤
      4*M*s⁻¹*costZ+4*M*s*costV+M*δ⁻¹*s⁻¹*costA+2*costC := by
  let μ:=round n
  let F:=roundH2Value u
  let L:=roundH2Value v
  let dF:=roundH2Gradient u
  let dL:=roundH2Gradient v
  let Z:=roundGraphCorrectedTensor A pair.2.1.continuous s u
  let Zo x:=Geometry.tensorCoordinates (s • roundH2Hess v x+(ρ x*w x) • complement A x-U x)
  let E (V : Amb n→Amb n) x:=ρ x*⟪A x (V x),V x⟫_ℝ
  let Y x:=F x • dL x-L x • dF x
  let de x:=w x • dF x+F x • dw x-(b x • dL x+L x • db x)
  let P:=projected U p
  let t:=∫ x,⟪Z x,F x • Zo x-L x • Z x⟫_ℝ∂μ
  let N:=∫ x,ρ x^2*b x*(F x*w x-L x*b x)*(1-hsSq (complement A x))∂μ
  let B:=∫ x,F x*ρ x*b x*angle A U p x∂μ
  let V:=∫ x,⟪dF x,Y x⟫_ℝ∂μ
  let R:=∫ x,⟪ρ x • A x (db x),Y x⟫_ℝ∂μ
  let D:=∫ x,⟪ρ x • A x (de x),dF x⟫_ℝ∂μ
  let C:=∫ x,F x*⟪dP x,dF x⟫_ℝ∂μ
  let H:=∫ x,⟪P x (dF x),dF x⟫_ℝ∂μ
  let I:=∫ x,F x^2*ρ x*angle A U p x∂μ
  let cT:=(∫ x,‖Zo x‖^2∂μ)+(∫ x,‖Z x‖^2∂μ)
  let cN:=(∫ x,(ρ x*w x)^2*(1-hsSq (complement A x))∂μ)+
      (∫ x,(ρ x*b x)^2*(1-hsSq (complement A x))∂μ)
  let cV:=(∫ x,‖dL x‖^2∂μ)+(∫ x,‖dF x‖^2∂μ)
  let cA:=∫ x,W x*ρ x*angle A U p x∂μ
  let cC:=2*M*((∫ x,E dw x∂μ)+(∫ x,E dF x∂μ))+
      (M^2/2)*(∫ x,J x∂μ)+δ⁻¹*M*((∫ x,E dG x∂μ)+(∫ x,E dF x∂μ)+
        2*M*(∫ x,W x*E dL x∂μ))+M*((∫ x,E db x∂μ)+(∫ x,E dF x∂μ))
  have hZo : MemLp Zo 2 μ := by
    let hρ:=norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
    have hρw := memLp_round_bdd_smul pair.1.continuous.aestronglyMeasurable hw.1 hρ.choose_spec
    have hP := phase_memLp_fiber hρw (roundComplementColumn_continuous pair.2.1.continuous)
    have hH := (Lp.memLp (roundHessCoordinateLp n v)).ae_eq (roundHessCoordinateLp_ae v)
    apply (((hH.const_smul s).add hP).sub hU).ae_eq
    exact Eventually.of_forall fun x=>by
      change s • Geometry.tensorCoordinates (roundH2Hess v x)+(ρ x*w x) • Geometry.tensorCoordinates (complement A x)-
        Geometry.tensorCoordinates (U x)=Zo x
      unfold Zo
      rw [map_sub,map_add,map_smul,map_smul]
  have hT : |t|≤2*M*cT := weak_transfer_tensor_skew (Lp.memLp Z) hZo hu hv
  have hN : |N|≤2*M*cN := weak_transfer_normal_skew hn pair hb.1 hw.1 hu hv
  have hV : |V|≤2*M*cV := weak_transfer_gradient_skew (Lp.memLp dF) (Lp.memLp dL) hu hv
  have hB : δ*B+(1/2)*I≤M/2*cA := weak_transfer_rough_angle_absorb pair hθ hθB hδ hM
    (Lp.memLp F) hG.1 hb.1 hWm heq hGW hAng
  have hC : R+D-C-(1/2)*H≤cC := weak_transfer_rough_current_integral hn pair hδ hM hP hPB hDP
    (roundDomain_volumeHOne_bounded u hu) (roundDomain_volumeHOne_bounded v hv) hG hb hw
    hu hv hGB hbB hwB hWB hWm.aestronglyMeasurable heq hdEq hSup hFish hJi
  have hEq : 0= -s⁻¹*t-s⁻¹*N+s⁻¹*B-s*V+R+D-C-H :=
    weak_round_two_stress_rough_graph hn pair hs hM u v hu hv hb hw hbB hwB hU hp hGreen hCharge
  have hT' := mul_le_mul_of_nonneg_left (abs_le.mp hT).1 (inv_nonneg.mpr hs.le)
  have hN' := mul_le_mul_of_nonneg_left (abs_le.mp hN).1 (inv_nonneg.mpr hs.le)
  have hV' := mul_le_mul_of_nonneg_left (abs_le.mp hV).1 hs.le
  have hB' := mul_le_mul_of_nonneg_left hB (mul_nonneg (inv_nonneg.mpr hδ.le) (inv_nonneg.mpr hs.le))
  have heδ : δ⁻¹*δ=1 := inv_mul_cancel₀ hδ.ne'
  have hBA : δ⁻¹*s⁻¹*(δ*B)=s⁻¹*B := by rw [show δ⁻¹*s⁻¹*(δ*B)=δ⁻¹*δ*(s⁻¹*B) by ring,heδ,one_mul]
  have hBB : s⁻¹*B+δ⁻¹*s⁻¹*(I/2)≤δ⁻¹*s⁻¹*(M/2*cA) := by
    rw [mul_add,hBA] at hB'
    convert hB' using 1 <;> ring
  let cZ:=cT+(∫ x,(ρ x*w x)^2*(1-hsSq (complement A x))∂μ)+(∫ x,(ρ x*b x)^2*(1-hsSq (complement A x))∂μ)
  have hZeq : cZ=cT+cN := by unfold cZ cN;ring
  change H+δ⁻¹*s⁻¹*I≤4*M*s⁻¹*cZ+4*M*s*cV+M*δ⁻¹*s⁻¹*cA+2*cC
  rw [hZeq]
  nlinarith only [hT',hN',hV',hBB,hC,hEq]

end YauGap.Recovery
