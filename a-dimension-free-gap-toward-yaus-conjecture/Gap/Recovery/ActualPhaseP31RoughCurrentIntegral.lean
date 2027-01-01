module
public import Gap.Recovery.ActualPhaseP31WeakTransferCurrent
public import Gap.Recovery.ActualPhaseP31BorelFisher

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ F L G b w W J p : Amb n→ℝ}
  {A P : Amb n→End n} {dF dL dG db dw dP : Amb n→Amb n} {δ M : ℝ}

set_option maxHeartbeats 2200000 in
/-- Actual weak M22 current and intrinsic cross absorption integrated
on the fixed physical sphere. The positive scale-free Fisher input is
a real source density, not a replacement raw law. -/
theorem weak_transfer_rough_current_integral (hn : 0<n) (pair : SmoothPair ρ A)
    (hδ : 0<δ) (hM : 0≤M)
    (hP : AEStronglyMeasurable P (round n))
    {BP : ℝ} (hPB : ∀ᵐ x∂round n,‖P x‖≤BP) (hDP : MemLp dP 2 (round n))
    (hF : VolumeHOne F dF) (hL : VolumeHOne L dL) (hG : VolumeHOne G dG)
    (hb : VolumeHOne b db) (hw : VolumeHOne w dw)
    (hFB : ∀ᵐ x∂round n,|F x|≤M) (hLB : ∀ᵐ x∂round n,|L x|≤M)
    (hGB : ∀ᵐ x∂round n,|G x|≤M) (hbB : ∀ᵐ x∂round n,|b x|≤M)
    (hwB : ∀ᵐ x∂round n,|w x|≤M)
    (hWB : ∀ᵐ x∂round n, W x∈Icc 0 M) (hWm : AEStronglyMeasurable W (round n))
    (heq : ∀ᵐ x∂round n,δ*b x=G x-F x) (hdEq : ∀ᵐ x∂round n,δ • db x=dG x-dF x)
    (hSup : ∀ᵐ x∂round n,(G x=0 ∧ dG x=0)∨1≤M*W x)
    (hFish : ActualWeakFisher P dP J) (hJi : Integrable J (round n)) :
    let Y x:=F x • dL x-L x • dF x
    let de x:=w x • dF x+F x • dw x-(b x • dL x+L x • db x)
    let E (v : Amb n→Amb n) x:=ρ x*⟪A x (v x),v x⟫_ℝ
    (∫ x,⟪ρ x • A x (db x),Y x⟫_ℝ∂round n)+
      (∫ x,⟪ρ x • A x (de x),dF x⟫_ℝ∂round n)-
      (∫ x,F x*⟪dP x,dF x⟫_ℝ∂round n)-
      (1/2)*(∫ x,⟪P x (dF x),dF x⟫_ℝ∂round n)≤
      2*M*((∫ x,E dw x∂round n)+(∫ x,E dF x∂round n))+(M^2/2)*(∫ x,J x∂round n)+
      δ⁻¹*M*((∫ x,E dG x∂round n)+(∫ x,E dF x∂round n)+2*M*(∫ x,W x*E dL x∂round n))+
      M*((∫ x,E db x∂round n)+(∫ x,E dF x∂round n)) := by
  let μ:=round n
  let Y x:=F x • dL x-L x • dF x
  let de x:=w x • dF x+F x • dw x-(b x • dL x+L x • db x)
  let E (v : Amb n→Amb n) x:=ρ x*⟪A x (v x),v x⟫_ℝ
  let B x:=2*M*(E dw x+E dF x)+(M^2/2)*J x+
      δ⁻¹*M*(E dG x+E dF x+2*M*(W x*E dL x))+M*(E db x+E dF x)
  let T x:=⟪ρ x • A x (db x),Y x⟫_ℝ
  let R x:=⟪ρ x • A x (de x),dF x⟫_ℝ
  let V x:=F x*⟪dP x,dF x⟫_ℝ
  let H x:=⟪P x (dF x),dF x⟫_ℝ
  have hY : MemLp Y 2 μ := (memLp_round_bdd_smul hF.1.aestronglyMeasurable hL.2.1 hFB).sub
    (memLp_round_bdd_smul hL.1.aestronglyMeasurable hF.2.1 hLB)
  have hd : MemLp de 2 μ := ((memLp_round_bdd_smul hw.1.aestronglyMeasurable hF.2.1 hwB).add
    (memLp_round_bdd_smul hF.1.aestronglyMeasurable hw.2.1 hFB)).sub
    ((memLp_round_bdd_smul hb.1.aestronglyMeasurable hL.2.1 hbB).add
      (memLp_round_bdd_smul hL.1.aestronglyMeasurable hb.2.1 hLB))
  have hA := pair.1.continuous.smul pair.2.1.continuous
  have hTI : Integrable T μ := phase_memLp_inner_integrable (phase_memLp_fiber hb.2.1 hA) hY
  have hRI : Integrable R μ := phase_memLp_inner_integrable (phase_memLp_fiber hd hA) hF.2.1
  have hVI : Integrable V μ :=
    (phase_memLp_inner_integrable (memLp_round_bdd_smul hF.1.aestronglyMeasurable
      hDP hFB) hF.2.1).congr
        (Eventually.of_forall fun x=>by change ⟪F x • dP x,dF x⟫_ℝ=V x; rw [real_inner_smul_left])
  let Z := lpFiber P hP BP hPB (hF.2.1.toLp dF)
  have hZ : Z=ᵐ[μ] fun x=>P x (dF x) := by
    filter_upwards [lpFiber_ae P hP BP hPB (hF.2.1.toLp dF),hF.2.1.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hHI : Integrable H μ := phase_memLp_inner_integrable ((Lp.memLp Z).ae_eq hZ) hF.2.1
  have hE {v : Amb n→Amb n} (hv : MemLp v 2 μ) : Integrable (E v) μ :=
    (phase_memLp_inner_integrable (phase_memLp_fiber hv hA) hv).congr
      (Eventually.of_forall fun x=>by change ⟪ρ x • A x (v x),v x⟫_ℝ=E v x; rw [real_inner_smul_left])
  have hF' := hE hF.2.1
  have hW' : Integrable (fun x=>W x*E dL x) μ := (hE hL.2.1).bdd_mul hWm
    (hWB.mono fun x hx=>by rw [Real.norm_of_nonneg hx.1];exact hx.2)
  have h1:=((hE hw.2.1).add hF').const_mul (2*M)
  have h2:=hJi.const_mul (M^2/2)
  have h3:=(((hE hG.2.1).add hF').add (hW'.const_mul (2*M))).const_mul (δ⁻¹*M)
  have h4:=((hE hb.2.1).add hF').const_mul M
  have hBI : Integrable B μ := ((h1.add h2).add h3).add h4
  have hPt : ∀ᵐ x ∂μ,T x+R x-V x-(1/2)*H x≤B x := by
    filter_upwards [round_support n,hFB,hLB,hGB,hwB,hWB,heq,hdEq,hSup,hFish.nonneg,hFish.positive,hFish.bound] with
      x hx hF hL hG hw hW he hd hS hJ hP hFish
    have h:=weak_transfer_current_point (dL:=dL x) (dw:=dw x) (pair.2.2.2 x hx).2.1 (pair.2.2.2 x hx).1.le hδ hM hW.1 hF hL hG hw
      he hd hS hJ (hP (dF x)) (hFish (dF x))
    change T x+R x-V x-H x+(1/2)*H x≤_ at h
    unfold B E
    nlinarith only [h]
  have hLHS:=((hTI.add hRI).sub hVI).sub (hHI.const_mul (1/2))
  have hBound:=integral_mono_ae hLHS hBI hPt
  have e₁:=integral_sub ((hTI.add hRI).sub hVI) (hHI.const_mul (1/2))
  have e₂:=integral_sub (hTI.add hRI) hVI
  have e₃:=integral_add hTI hRI
  have e₄:=integral_add ((h1.add h2).add h3) h4
  have e₅:=integral_add (h1.add h2) h3
  have e₆:=integral_add h1 h2
  simp only [Pi.add_apply,Pi.sub_apply] at e₁ e₂ e₃ e₄ e₅ e₆
  change (∫ x,T x+R x-V x-(1/2)*H x∂μ)≤∫ x,B x∂μ at hBound
  rw [e₁,e₂,e₃,integral_const_mul] at hBound
  unfold B at hBound
  have e₇:=integral_add ((hE hG.2.1).add hF') (hW'.const_mul (2*M))
  have e₈:=integral_add (hE hG.2.1) hF'
  have e₉:=integral_add (hE hb.2.1) hF'
  simp only [Pi.add_apply] at e₇ e₈ e₉
  rw [e₄,e₅,e₆,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add (hE hw.2.1) hF',e₇,e₈,integral_const_mul,e₉] at hBound
  exact hBound

end YauGap.Recovery
