module
public import Gap.Recovery.Section8.ActualM23BeforeMarkerSplitFromCosts
public import Gap.Recovery.Section8.ActualM23BeforeMarkerFromCosts
public import Gap.Recovery.Section8.ActualM23FixedM22Costs
public import Gap.Recovery.Section8.ActualM23DynamicM22Readout
public import Gap.Recovery.Section8.ActualM23DynamicMarkerBorel
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
set_option maxHeartbeats 4000000 in
theorem actual_M23_fixed_before_split_from_M22 {c C M₀ M B₀ δ D:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M)(hD:0≤D):
    ∃ E≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
      (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K₁ K₂ P:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK₁:0≤K₁)(hK₂:0≤K₂)(hP:0≤P)
      {Y₁ Y₂:ℝ→Amb n→RoundBivector n}
      (hY₁:Measurable (Function.uncurry Y₁))(hY₂:Measurable (Function.uncurry Y₂))
      (hB₁:centralSource Q c C T Y₁)(hB₂:centralSource Q c C T Y₂)
      (hF₁:sourceCost Q T Y₁≠⊤)(hF₂:sourceCost Q T Y₂≠⊤)
      (hSplit:∀ᵐt∂logTime T,M23GeneralDerivative A dg t=ᵐ[weighted ρ]Y₁ t+Y₂ t)
      (hCost:sourceCost Q T Y₁≤ENNReal.ofReal K₁)
      {L₀:ℝ}(hL₀:0≤L₀)(B':Transport.Range Q (c*Real.exp (-L₀)) (C*Real.exp L₀) T)
      (N:(Fin (Module.finrank ℝ (RoundBivector n)))→ℝ→ℝ)
      (hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))
      (hDual:∀j,∀ᵐt∂logTime T,0≤N j t∧DualBound t (ρ*M20Component (stdOrthonormalBasis ℝ (RoundBivector n)) Y₂ j t) (N j t))
      (Wg:Lp ℝ 2 (weighted ρ))(G:Amb n→ℝ)(dG:Amb n→Amb n)
      (hWg:Wg=ᵐ[weighted ρ]G)(hG:VolumeHOne G dG)
      (hGB:∀ᵐx∂round n,|G x|≤B₀)
      (hGW:∀ᵐx∂round n,(G x)^2≤M*Q.weight x)
      (hInput:‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)≤K₂)
      (hM22:let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
        (⨆ r:{r:ℝ//r∈Ioc 0 1},spatial (round n) T (projectedMass hn (fun _=>roundH2Gradient u) r.val ρ A W profile)+
        ENNReal.ofReal s⁻¹*(mixedTime T r.val (RoundNormal.angularI n hn ρ A) (actualM22Target u M) W profile+
          mixedTime T r.val (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile))≤ENNReal.ofReal P),
      let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      let L t:=roundH2Gradient (J.graph B h t)
      (∫⁻t,∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L t x),L t x⟫_ℝ)∂weighted ρ∂logTime T)+
      ENNReal.ofReal s*(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient u x) (L t x)‖^2)∂round n∂logTime T)≤
      ENNReal.ofReal (2*E*h^(49/100:ℝ)*(P+K₁+K₂))+
        16*(1+ENNReal.ofReal δ⁻¹)*
        (ENNReal.ofReal (M*(4*massConstant (C*Real.exp L₀)/(1-Real.exp (-1)))+16*δ*B₀^2)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L₀^2)))*sourceCost Q T Y₂):=by
  obtain ⟨E,hE,hMain⟩:=actual_M23_before_marker_split_from_costs hc hcc hM₀ hM hB₀ hδ hBM
  let H:=3072*restrictedCoeff D C*residence c C*δ⁻¹
  have hH:0≤H:=by
    unfold H restrictedCoeff
    have hC:=hc.trans_le hcc
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hD (by positivity))) (residence_nonneg hc hcc)) (inv_nonneg.mpr hδ.le)
  let E₀:=E*(2+H)
  refine ⟨E₀,by positivity,?_⟩
  intro n hn ρ A s T p pair ι Q B J W hW hLaw profile m hV dg hdg hWeak hBand hFin hSmall hT h K₁ K₂ P hh hU hK₁ hK₂ hP Y₁ Y₂ hY₁ hY₂ hB₁ hB₂ hF₁ hF₂ hSplit hCost L₀ hL₀ B' N hN hDual Wg G dG hWg hG hGB hGW hInput hM22 u L
  let τ:=weighted ρ
  let μ:=logTime T
  obtain ⟨F,Z,hF,hZ,hFB,hRep,hFC⟩:=actual_M23_dynamic_marker_borel (pair:=pair) B.hs hδ hB₀ (fun _=>Wg) stronglyMeasurable_const (fun _=>G) (fun _=>dG) (fun _ _=>hWg) (fun _ _=>hG) (fun _ _=>hGB)
  obtain ⟨hK,hAngle₀,hWedge⟩:=actual_M23_fixed_M22_costs B J hW hLaw m hV hD hδ hB₀ Wg hWg hG hGB hK₂ hP hInput hM22
  have hGB':∀ᵐt∂μ,∀ᵐx∂τ,|Wg x|≤B₀:=by
    apply ae_of_all;intro t
    filter_upwards [hWg,(withDensity_absolutelyContinuous _ _).ae_le hGB] with x hx hy;rw [hx];exact hy
  have hGW':∀ᵐt∂μ,∀ᵐx∂τ,(Wg x)^2≤M*Q.weight x:=by
    apply ae_of_all;intro t
    filter_upwards [hWg,(withDensity_absolutelyContinuous _ _).ae_le hGW] with x hx hy;rw [hx];exact hy
  have hRep':∀ᵐt∂μ,(roundH2Value u : Amb n→ℝ)=ᵐ[round n]F t∧(roundH2Gradient u : Amb n→Amb n)=ᵐ[round n]Z t:=(Comparison.ae_time T).mono fun t ht=>hRep t ht
  have hFe:(fun x=>(roundH2Value u x)^2)=ᵐ[τ]actualM22Target u M:=
    (withDensity_absolutelyContinuous _ _).ae_le (actual_M22_target_exact (hn:=hn) (p:=p) (pair:=pair) B.hs hδ hB₀ hBM Wg hWg hG hGB).symm
  have hAngle:∀r∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*commonM21AnglePoint (A:=A) (ρ:=ρ) J.v r t x)∂τ∂μ)≤ENNReal.ofReal (s*(2*P+3072*restrictedCoeff D C*residence c C*(δ⁻¹*K₂))):=by
    intro r hr
    have hEq:∀ᵐt∂μ,(∫⁻x,ENNReal.ofReal ((F t x)^2*commonM21AnglePoint (A:=A) (ρ:=ρ) J.v r t x)∂τ)=
        ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r*t) (actualM22Target u M∘radial n) ((W*profile t)∘radial n)):=by
      filter_upwards [Comparison.ae_time T] with t ht
      have hFe':(fun x=>(F t x)^2)=ᵐ[τ]actualM22Target u M:=by
        filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (hRep t ht).1,hFe] with x hx hy
        rw [←hx];exact hy
      exact actual_M23_dynamic_angle_readout_at B J hW (actualM22Target_charge u M) hFe' m ht hr (hV t ht)
    rw [lintegral_congr_ae hEq]
    have hA:=hAngle₀ r hr
    rw [actual_M23_fixed_angle_readout B J hW (actualM22Target_charge u M) m hV hr] at hA
    exact hA
  have hWedge':∀r∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (r*t) ρ A (J.v t) x (Z t x))∂round n∂μ)≤ENNReal.ofReal (2*P+3072*restrictedCoeff D C*residence c C*(δ⁻¹*K₂)):=by
    intro r hr
    refine le_trans (le_of_eq ?_) (hWedge r hr)
    apply lintegral_congr_ae
    filter_upwards [hRep'] with t ht
    apply lintegral_congr_ae
    filter_upwards [ht.2] with x hx
    rw [←hx]
  have hFinal:=hMain hn Q B J hdg hWeak hBand hFin hSmall hT hh hU hK hK₁ hY₁ hY₂ hB₁ hB₂ hF₁ hF₂ hSplit hCost hL₀ B' N hN hDual (fun _=>Wg) hGB' hGW' F Z hF hZ (ae_of_all _ hFC) hRep' hAngle hWedge'
  have he₁:(∫⁻t,∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L t x),L t x⟫_ℝ)∂τ∂μ)=
      ∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*⟪A x (L t x),L t x⟫_ℝ)∂τ∂μ:=by
    apply lintegral_congr_ae
    filter_upwards [hRep'] with t ht
    apply lintegral_congr_ae
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le ht.1] with x hx;rw [hx]
  have he₂:(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient u x) (L t x)‖^2)∂round n∂μ)=
      ∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (L t x)‖^2)∂round n∂μ:=by
    apply lintegral_congr_ae
    filter_upwards [hRep'] with t ht
    apply lintegral_congr_ae
    filter_upwards [ht.2] with x hx;rw [hx]
  rw [he₁,he₂]
  refine hFinal.trans (add_le_add_left ?_ _)
  apply ENNReal.ofReal_le_ofReal
  have hw:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh.1.le _
  unfold E₀
  have hK':2*P+3072*restrictedCoeff D C*residence c C*(δ⁻¹*K₂)+K₁≤(2+H)*(P+K₁+K₂):=by
    have he:3072*restrictedCoeff D C*residence c C*(δ⁻¹*K₂)=H*K₂:=by unfold H;ring
    rw [he]
    nlinarith only [mul_nonneg hH hP,mul_nonneg hH hK₁,hK₁,hK₂]
  calc
    _≤2*E*h^(49/100:ℝ)*((2+H)*(P+K₁+K₂)):=mul_le_mul_of_nonneg_left hK' (mul_nonneg (mul_nonneg (by norm_num) hE) hw)
    _=_:=by ring
end YauGap.Recovery
