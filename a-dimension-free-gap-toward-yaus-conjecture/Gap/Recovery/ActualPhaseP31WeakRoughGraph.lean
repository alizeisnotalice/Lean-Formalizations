module
public import Gap.Recovery.ActualPhaseP31AntisymmetricPairing
public import Gap.Recovery.ActualPhaseP31GreenReadout
public import Gap.Core.Transfer.Current
public import Gap.Recovery.ActualPhaseP31BorelProjection

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ b w p : Amb n→ℝ} {A U : Amb n→End n} {db dw dP : Amb n→Amb n}

set_option maxHeartbeats 3500000 in
/-- The actual weak graph M3 identity for an L² tensor and trace with the genuine weak Green current. -/
theorem weak_round_two_stress_rough_graph (hn : 0<n) (pair : SmoothPair ρ A)
    {s M : ℝ} (hs : 0<s) (hM : 0≤M)
    (u v : RoundDomain n) (hu : ∀ᵐ x ∂round n,|roundH2Value u x|≤M)
    (hv : ∀ᵐ x ∂round n,|roundH2Value v x|≤M)
    (hb : VolumeHOne b db) (hw : VolumeHOne w dw)
    (hbB : ∀ᵐ x ∂round n,|b x|≤M) (hwB : ∀ᵐ x ∂round n,|w x|≤M)
    (hU : MemLp (fun x=>Geometry.tensorCoordinates (U x)) 2 (round n)) (hp : MemLp p 2 (round n))
    (hGreen :
      let P:=YauGap.Transfer.projected U p
      (∫ x,roundH2Value u x*⟪Geometry.tensorCoordinates (P x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
        -(∫ x,roundH2Value u x*⟪dP x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫ x,⟪P x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n)
    (hCharge : ∀ᵐ x ∂round n,s*roundH2D n u x=ρ x*b x)
 :
    let F:=roundH2Value u
    let L:=roundH2Value v
    let G:=roundH2Gradient u
    let H:=roundH2Gradient v
    let Z:=roundGraphCorrectedTensor A pair.2.1.continuous s u
    let Zo x:=Geometry.tensorCoordinates (s • roundH2Hess v x + (ρ x*w x) • complement A x-U x)
    let Y x:=F x • H x-L x • G x
    let e x:=F x*w x-L x*b x
    let de x:=w x • G x+F x • dw x-(b x • H x+L x • db x)
    let P:=YauGap.Transfer.projected U p
    0 = -s⁻¹*(∫ x,⟪Z x,F x • Zo x-L x • Z x⟫_ℝ∂round n)
      -s⁻¹*(∫ x,ρ x^2*b x*e x*(1-hsSq (complement A x))∂round n)
      +s⁻¹*(∫ x,F x*ρ x*b x*(p x-⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (U x)⟫_ℝ)∂round n)
      -s*(∫ x,⟪G x,Y x⟫_ℝ∂round n)
      +(∫ x,⟪ρ x • A x (db x),Y x⟫_ℝ∂round n)
      +(∫ x,⟪ρ x • A x (de x),G x⟫_ℝ∂round n)
      -(∫ x,F x*⟪dP x,G x⟫_ℝ∂round n)
      -(∫ x,⟪P x (G x),G x⟫_ℝ∂round n) := by
  let μ:=round n
  let F:=roundH2Value u
  let L:=roundH2Value v
  let G:=roundH2Gradient u
  let H:=roundH2Gradient v
  let Z:=roundGraphCorrectedTensor A pair.2.1.continuous s u
  let Zo x:=Geometry.tensorCoordinates (s • roundH2Hess v x + (ρ x*w x) • complement A x-U x)
  let Y x:=F x • H x-L x • G x
  let e x:=F x*w x-L x*b x
  let de x:=w x • G x+F x • dw x-(b x • H x+L x • db x)
  let P:=YauGap.Transfer.projected U p
  let J x:=F x • Geometry.tensorCoordinates (roundH2Hess v x)-L x • Geometry.tensorCoordinates (roundH2Hess u x)
  let N x:=ρ x^2*b x*e x*(1-hsSq (complement A x))
  let B x:=F x*ρ x*b x*(p x-⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (U x)⟫_ℝ)
  let R x:=Geometry.tensorCoordinates ((ρ x*e x) • A x)
  let K x:=Geometry.tensorCoordinates (roundH2Hess u x)
  let C x:=F x*⟪Geometry.tensorCoordinates (P x),K x⟫_ℝ
  have hF:=roundDomain_volumeHOne_bounded u hu
  have hL:=roundDomain_volumeHOne_bounded v hv
  have hE : VolumeHOne e de:=phase_volumeHOne_sub
    (volumeHOne_mul_bounded hF hw hM hM hu hwB)
    (volumeHOne_mul_bounded hL hb hM hM hv hbB)
  have hJ1 := memLp_round_bdd_smul (Lp.aestronglyMeasurable F)
    ((Lp.memLp (roundHessCoordinateLp n v)).ae_eq (roundHessCoordinateLp_ae v)) hu
  have hJ2 := memLp_round_bdd_smul (Lp.aestronglyMeasurable L)
    ((Lp.memLp (roundHessCoordinateLp n u)).ae_eq (roundHessCoordinateLp_ae u)) hv
  have hJ : MemLp J 2 μ := hJ1.sub hJ2
  have hI := phase_memLp_inner_integrable (Lp.memLp Z) hJ
  have hK : MemLp K 2 μ := (Lp.memLp (roundHessCoordinateLp n u)).ae_eq (roundHessCoordinateLp_ae u)
  have hRρ := memLp_round_bdd_smul pair.1.continuous.aestronglyMeasurable hE.1
    (norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn).choose_spec
  have hR : MemLp R 2 μ := by
    apply (phase_memLp_fiber hRρ (skewStressColumn_continuous pair.2.1.continuous)).ae_eq
    exact Eventually.of_forall fun x=>by change (ρ x*e x) • Geometry.tensorCoordinates (A x)=Geometry.tensorCoordinates ((ρ x*e x) • A x); rw [map_smul]
  have hRI := phase_memLp_inner_integrable hR hK
  have hPm : MemLp (fun x=>Geometry.tensorCoordinates (P x)) 2 μ := by
    apply ((actual_scalar_charge_tensor_memLp continuous_proj hp).sub hU).ae_eq
    exact ae_of_all _ fun x=>by change Geometry.tensorCoordinates (p x • proj x)-Geometry.tensorCoordinates (U x)=Geometry.tensorCoordinates (P x);unfold P YauGap.Transfer.projected;rw [map_sub]
  have hP' := memLp_round_bdd_smul (Lp.aestronglyMeasurable F) hPm hu
  have hCI : Integrable C μ := (phase_memLp_inner_integrable hP' hK).congr
    (Eventually.of_forall fun x=>by change ⟪F x • Geometry.tensorCoordinates (P x),K x⟫_ℝ=C x; rw [real_inner_smul_left])
  let hPB := norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
  have hρb : MemLp (fun x=>ρ x*b x) 2 μ := memLp_round_bdd_smul pair.1.continuous.aestronglyMeasurable hb.1 hPB.choose_spec
  have hρe : MemLp (fun x=>ρ x*e x) 2 μ := hRρ
  have hN0 : Integrable (fun x=>(ρ x*b x)*(ρ x*e x)) μ := hρb.integrable_mul hρe
  have hNr : Continuous (fun x=>1-hsSq (complement A x)) :=
    continuous_const.sub (((tensorCoordinatesCLM n).continuous.comp (continuous_proj.sub pair.2.1.continuous)).norm.pow 2)
  have hNI : Integrable N μ := (hN0.mul_bdd hNr.aestronglyMeasurable
      (norm_ae_bounded_round (round_support n) hNr.continuousOn).choose_spec).congr
    (Eventually.of_forall fun x=>by change (ρ x*b x)*(ρ x*e x)*(1-hsSq (complement A x))=N x;unfold N;ring)
  have hComp : Continuous (fun x=>innerSL ℝ (Geometry.tensorCoordinates (complement A x))) :=
    (innerSL ℝ).continuous.comp ((tensorCoordinatesCLM n).continuous.comp
      (continuous_complement pair.2.1.continuous))
  have hBA : MemLp (fun x=>p x-⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (U x)⟫_ℝ) 2 μ :=
    hp.sub (phase_memLp_fiber hU hComp)
  have hB0 : MemLp (fun x=>F x*(ρ x*b x)) 2 μ :=
    memLp_round_bdd_smul (Lp.aestronglyMeasurable F) hρb hu
  have hBI : Integrable B μ := (hB0.integrable_mul hBA).congr
    (Eventually.of_forall fun x=>by change F x*(ρ x*b x)*(p x-⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (U x)⟫_ℝ)=B x;unfold B;ring)
  have hPoint : ∀ᵐ x ∂μ,
    ⟪Z x,F x • Zo x-L x • Z x⟫_ℝ=s*⟪Z x,J x⟫_ℝ-N x+B x-s*⟪R x,K x⟫_ℝ+s*C x := by
    filter_upwards [roundGraphCorrectedTensor_ae pair.2.1.continuous s u,hCharge,weak_round_hessian_metric hn u] with x hz hx hMetric
    let r:=ρ x*b x
    let q:=F x*(ρ x*w x-p x)-L x*r
    let B₀:=complement A x
    let J₀:=Geometry.tensorCoordinates (B₀)
    let A₀:=Geometry.tensorCoordinates (A x)
    let P₀:=Geometry.tensorCoordinates (proj x)
    let U₀:=Geometry.tensorCoordinates (U x)
    let K₀:=K x
    have hP₀ : P₀=J₀+A₀ := by
      unfold P₀ J₀ A₀ B₀ complement
      rw [map_sub,sub_add_cancel]
    have hMet : ⟪K₀,P₀⟫_ℝ= -roundH2D n u x := hMetric
    have hZ : Z x=s • K₀+r • J₀ := by
      rw [hz,hx,map_add,map_smul,map_smul]
    have hZL : F x • Zo x-L x • Z x=s • J x+(ρ x*e x) • J₀-F x • U₀ := by
      rw [hZ]
      unfold Zo J e r J₀ B₀ U₀ K₀ K
      simp only [map_sub,map_add,map_smul,smul_add,smul_sub,smul_smul,mul_sub,sub_smul]
      module
    have hQ : (ρ x*e x)=q+F x*p x := by unfold e q r;ring
    have hProj : Geometry.tensorCoordinates (P x)=p x • P₀-U₀ := by
      unfold P YauGap.Transfer.projected P₀ U₀;rw [map_sub,map_smul]
    have hMix : ⟪K₀,J₀⟫_ℝ+⟪A₀,K₀⟫_ℝ= -roundH2D n u x := by
      rw [real_inner_comm K₀ A₀,←inner_add_right,←hP₀]
      exact hMet
    have hMix' := congrArg (fun z : ℝ=>s*(ρ x*e x)*z) hMix
    have hCharge' := congrArg (fun z : ℝ=>ρ x*e x*z) hx
    have hPmet : ⟪P₀,K₀⟫_ℝ= -roundH2D n u x := (real_inner_comm K₀ P₀).trans hMet
    rw [hZL,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,hZ]
    simp only [inner_add_left,real_inner_smul_left]
    unfold N B R C
    rw [map_smul,hProj,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    change s*(s*⟪K₀,J x⟫_ℝ+r*⟪J₀,J x⟫_ℝ)+(ρ x*e x)*(s*⟪K₀,J₀⟫_ℝ+r*⟪J₀,J₀⟫_ℝ)-
      F x*(s*⟪K₀,U₀⟫_ℝ+r*⟪J₀,U₀⟫_ℝ)=
      s*(s*⟪K₀,J x⟫_ℝ+r*⟪J₀,J x⟫_ℝ)-ρ x^2*b x*e x*(1-hsSq B₀)+
      F x*ρ x*b x*(p x-⟪J₀,U₀⟫_ℝ)-s*(ρ x*e x*⟪A₀,K₀⟫_ℝ)+
      s*(F x*(p x*⟪P₀,K₀⟫_ℝ-⟪U₀,K₀⟫_ℝ))
    rw [real_inner_self_eq_norm_sq,←show hsSq B₀=‖J₀‖^2 from rfl,hPmet,real_inner_comm K₀ U₀]
    have hPCharge:=congrArg (fun z:ℝ=>F x*p x*z) hx
    dsimp only [r]
    nlinarith only [hMix',hCharge',hPCharge]
  have hCore : (∫ x,⟪Z x,F x • Zo x-L x • Z x⟫_ℝ∂μ)=
    s*(∫ x,⟪Z x,J x⟫_ℝ∂μ)-(∫ x,N x∂μ)+(∫ x,B x∂μ)-s*(∫ x,⟪R x,K x⟫_ℝ∂μ)+
      s*(∫ x,C x∂μ) := by
    have hA:=hI.const_mul s
    have hB:=hA.sub hNI
    have hD:=hB.add hBI
    have hE:=hD.sub (hRI.const_mul s)
    rw [integral_congr_ae hPoint]
    have e₁:=integral_add hE (hCI.const_mul s)
    have e₂:=integral_sub hD (hRI.const_mul s)
    have e₃:=integral_add hB hBI
    have e₄:=integral_sub hA hNI
    simp only [Pi.add_apply,Pi.sub_apply] at e₁ e₂ e₃ e₄
    rw [e₁,e₂,e₃,e₄,integral_const_mul,integral_const_mul,integral_const_mul]
  have hA := weak_round_antisymmetric_corrected_pair hn pair u v (s:=s) hM hM hu hv hb hCharge
  have hD := weak_round_hessian_stress_integral hn pair u hE
  have hT := hGreen
  change (∫ x,⟪ρ x • A x (db x),Y x⟫_ℝ∂μ)=
    (∫ x,⟪Z x,J x⟫_ℝ∂μ)+s*(∫ x,⟪G x,Y x⟫_ℝ∂μ) at hA
  change (∫ x,⟪R x,K x⟫_ℝ∂μ)=-(∫ x,⟪ρ x • A x (de x),G x⟫_ℝ∂μ) at hD
  change (∫ x,C x∂μ)=-(∫ x,F x*⟪dP x,G x⟫_ℝ∂μ)-
    ∫ x,⟪P x (G x),G x⟫_ℝ∂μ at hT
  change 0= -s⁻¹*(∫ x,⟪Z x,F x • Zo x-L x • Z x⟫_ℝ∂μ)
      -s⁻¹*(∫ x,N x∂μ)+s⁻¹*(∫ x,B x∂μ)-s*(∫ x,⟪G x,Y x⟫_ℝ∂μ)
      +(∫ x,⟪ρ x • A x (db x),Y x⟫_ℝ∂μ)+(∫ x,⟪ρ x • A x (de x),G x⟫_ℝ∂μ)
      -(∫ x,F x*⟪dP x,G x⟫_ℝ∂μ)-(∫ x,⟪P x (G x),G x⟫_ℝ∂μ)
  rw [hCore,hD,hT,hA]
  field_simp
  ring

end YauGap.Recovery
