module
public import Gap.Recovery.ActualPhaseP28SmallAlgebra
public import Gap.Recovery.ActualPhaseP28OfReal
public import Gap.Recovery.ActualPhaseP28FiniteMajorant
public import Gap.Recovery.ActualPhaseP28CurrentMeasurableTail
public import Gap.Recovery.ActualPhaseOscillatingCurlTail
public import Gap.Recovery.ActualPhaseOscillatingDefect
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 6500000 in
/-- Original P28 with a stronger nonnegative outer bracket, a single
small-h threshold, and the explicit δ≤ζ⁴ approximation parameter.
The leading constant is independent of phase frequency and cutoff.
The bound is on the same actual P29 phaseScaledGraph. -/
theorem actual_phase_P28_selected_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hZero:∀k j l,(Q.row k).O.N j≤l→(Q.row k).O.up j l=0∧(Q.row k).O.un j l=0)
    (hj:2≤j)(hK:0<K)(hV:0≤V)(hPg:0≤Pg)(hPv:0≤Pv)(hL:LipschitzWith L dyadicAmplitudeCutoff)
    {Pang:ℝ}(hPa:0≤Pang)
    (hAngle:∀k,∀ε∈Ioc (0:ℝ) (1/2),∀W:ℕ→Amb (I (k+Q.offset)).dim→ℝ,
      (∀i,Charge (W i))→(∀i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
      (∀i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset)))
    {C:ℝ}(hC:0≤C)(N₀:∀k,PhaseNormalSampling (I (k+Q.offset)).A):
    ∃ R≥1,∃ A>0,∃ G≥0,
      ∀ {φ ψ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hψ:ContDiff ℝ ∞ ψ)(hφB:∀v,|φ v|≤1)(hψB:∀v,|ψ v|≤1)
      (hψ1:∀v∈Icc (1/2:ℝ) 3,ψ v=1)
      {N M U₀ ℓ:ℝ}(hN:0≤N)(hM:0≤M)(hU₀:0≤U₀)(hℓ:2*K≤ℓ)
      (hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M)
      (hψφD:∀v,|deriv (ψ*φ) v|≤U₀),
      ∃ B₁≥0,∀ η>0,∀ᶠ k in atTop,
      ∀ {b δ ζ:ℝ}(hb:b∈Ioc 0 1)(hδ:0<δ)(hζ:ζ∈Ioc 0 1)(hδζ:δ≤ζ^4)
        (hδb:δ≤b^(49/100:ℝ))(hδR:R*δ≤1)(hSmall:2*A*b^(49/100:ℝ)≤1)
        (S:ActualPhaseP18Data (Q.row k) δ C hδ),
        let l:=k+Q.offset
        let P:=Q.row k
        recoveryBracket P.indices P.list.weight (T l)
        (fun i t=>ENNReal.ofReal (2*|∫x,⟪(I l).A x (S.localizedHD (ψ*φ) ℓ i t x),
          roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB b i t-
          phaseScaledGraph (P:=P) hφ.continuous.measurable hφB (b/2) i t) x⟫_ℝ∂weighted (I l).ρ|))≤
        ENNReal.ofReal (G*b^(49/200:ℝ))+ENNReal.ofReal η+ENNReal.ofReal (B₁*ζ):=by
  obtain ⟨R,hR,M₀,hM₀,hRow⟩:=selected_phase_P28_row L j hj c hc hK
  obtain ⟨U,hU,hAlg⟩:=phase_P28_small_algebra hR hM₀
  obtain ⟨A,hA,Gang,hGang,hAng⟩:=actual_phase_P28_angle_majorant_tail Q hj hK hC
  obtain ⟨Ge,hGe,hCur⟩:=actual_phase_P28_current_measurable_tail Q hj hK hC
  obtain ⟨Gf,hGf,hCurl⟩:=actual_phase_P26_oscillating_curl_tail Q hZero hj hK hV hPg hPv hL hPa hAngle hC N₀
  let G:=U*(Ge+Gf+Gang+C)
  have hG:0≤G:=by unfold G;positivity
  refine ⟨R,hR,A,hA,G,hG,?_⟩
  intro φ ψ hφ hψ hφB hψB hψ1 N M U₀ ℓ hN hM hU₀ hℓ hφD hφDD hψφD
  have hℓ₀:0<ℓ:=by linarith only [hK,hℓ]
  have hψφ:=hψ.mul hφ
  have hψφB:∀v,|(ψ*φ) v|≤1:=fun v=>by rw [Pi.mul_apply,abs_mul];exact
    (mul_le_mul (hψB v) (hφB v) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  obtain ⟨Rres,hRres,hRes⟩:=selected_phase_localized_residual_dual L j hj c hc hK hψφ hU₀ hℓ₀ hψφB hψφD
  obtain ⟨V₀,hV₀,hInt⟩:=selected_phase_localized_intrinsic hU₀ hℓ₀ hψφB hψφD
  let P₀:=V₀*(C+phaseExteriorOverlapBound*(V+4))
  have hOv:0≤phaseExteriorOverlapBound:=by unfold phaseExteriorOverlapBound;positivity
  have hP₀:0≤P₀:=by unfold P₀;positivity
  let B₁:=U*(C+P₀+2*C+Rres*(C+P₀))
  have hB₁:0≤B₁:=by unfold B₁;positivity
  refine ⟨B₁,hB₁,?_⟩
  intro η hη
  let e:=η/(4*(1+U))
  have he:0<e:=by unfold e;positivity
  let Ncost k:=16*ENNReal.ofReal ((r.s (k+Q.offset))⁻¹)*recoveryBracket (Q.row k).indices
    (Q.row k).list.weight (T (k+Q.offset)) (p27NL (P:=Q.row k))
  let Nbase k:=ENNReal.ofReal ((r.s (k+Q.offset))⁻¹)*recoveryBracket (Q.row k).indices
    (Q.row k).list.weight (T (k+Q.offset)) (p27NL (P:=Q.row k))
  have hNt:Tendsto Ncost atTop (𝓝 0):=by
    have h:Tendsto Nbase atTop (𝓝 0):=(selected_phase_predecessor_occupied_vanish Q).2.1
    have h':Tendsto (fun k=>(16:ℝ≥0∞)*Nbase k) atTop (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=16) h (Or.inr (by norm_num))
    simpa only [Ncost,Nbase,mul_assoc] using h'
  have hNear:∀ᶠ k in atTop,Ncost k≤ENNReal.ofReal e:=
    ((tendsto_order.1 hNt).2 _ (ENNReal.ofReal_pos.mpr he)).mono fun _ h=>h.le
  filter_upwards [hNear,hAng e he,hCur hφ hφB hN hM hφD hφDD e he,hCurl hφ hφB hN hM hφD hφDD e he] with k hNear hAng hCur hCurl
  intro b δ ζ hb hδ hζ hδζ hδb hδR hSmall S l P
  let n:=(I l).dim
  let hn:0<n:=zero_lt_two.trans_le (I l).dim_ge
  let s:=r.s l
  let τ:=weighted (I l).ρ
  let _ : IsProbabilityMeasure τ:=(I l).pair.2.2.1.1
  have hs:0<s:=r.scale_pos l
  have hδ₁:δ≤1:=hδb.trans (Real.rpow_le_one hb.1.le hb.2 (by norm_num))
  obtain ⟨J₀,hJ₀m,hJ₀,hJ₀B⟩:=hCur hδ S hb
  obtain ⟨J₁,hJ₁,hJ₁B⟩:=hCurl hδ S hb
  obtain ⟨AG,hAGm,hAG,hAGB⟩:=hAng hb hδ hδb hSmall S
  have hAGfinite:recoveryBracket P.indices P.list.weight (T l) AG<⊤:=hAGB.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)
  let ND i t:=16*ENNReal.ofReal (s⁻¹)*p27NL (P:=P) i t
  let CE i t:=ENNReal.ofReal (s⁻¹)*ENNReal.ofReal (J₀ i t)
  let CF i t:=ENNReal.ofReal (s⁻¹)*ENNReal.ofReal (J₁ i t)
  let Vmass i t:=∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x)∂τ
  let X i t:=ENNReal.ofReal (phaseStressCost (I:=I) (k:=l) (S.localizedHD (ψ*φ) ℓ) i t)
  let Y i t:=2*(S.wJets.formCost i t+S.second.formCost i t)
  let Jres i t:=ENNReal.ofReal Rres*ENNReal.ofReal (S.localizedResidualJ (ψ*φ) ℓ i t)
  let Total i t:=ENNReal.ofReal U*(ND i t+CE i t+CF i t+AG i t+
    ENNReal.ofReal (b^(49/100:ℝ))*Vmass i t+ENNReal.ofReal ζ*(Vmass i t+X i t+Y i t+Jres i t))
  have hNDm i hi:Measurable (ND i):=((S.p27_cost_measurable i hi).2.2.1).const_mul _
  have hCEm i hi:Measurable (CE i):=(hJ₀m i hi).ennreal_ofReal.const_mul _
  have hVm (i:ℕ)(hi:i∈P.indices):Measurable (Vmass i):=(S.second.enlarged_value_measurable i hi).ennreal_ofReal.lintegral_prod_right'
  have hXm i hi:Measurable (X i):=(phaseStressCost_measurable (S.localizedHD (ψ*φ) ℓ) i (S.localizedHD_measurable hψφ ℓ i hi)).ennreal_ofReal
  have hYm i hi:Measurable (Y i):=(((S.phase_formCosts_measurable i hi).1).add ((S.phase_formCosts_measurable i hi).2)).const_mul _
  have hJRm i hi:Measurable (Jres i):=(S.localizedResidualJ_measurable hψφ ℓ i hi).ennreal_ofReal.const_mul _
  refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=Total) ?_).trans ?_
  · intro i hi
    have hw (i:ℕ)(_hi:i∈P.indices):P.list.weight i≠0:=by
      change (ENNReal.ofReal (amplitudeLevel i))^2≠0
      exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (amplitudeLevel_pos i))
    filter_upwards [Comparison.ae_time (T l),recoveryBracket_ae_finite P.indices P.list.weight (T l) AG hAGm hw hAGfinite i hi] with t ht hAGfin
    let Nreal:=16*p27Normal (P:=P) i t
    let Qreal:=Rres*δ*s*S.localizedResidualJ (ψ*φ) ℓ i t
    let AReal:=(AG i t).toReal
    let mass:=∫x,S.second.enlargedValue i t x∂τ
    let xcost:=phaseStressCost (I:=I) (k:=l) (S.localizedHD (ψ*φ) ℓ) i t
    let ycost:=∫x,⟪(I l).A x (S.localizedErrorD i t x),S.localizedErrorD i t x⟫_ℝ∂τ
    let jcost:=Rres*S.localizedResidualJ (ψ*φ) ℓ i t
    have hNr:0≤Nreal:=by
      unfold Nreal
      refine mul_nonneg (by norm_num) (integral_nonneg_of_ae (ae_restrict_of_ae ((round_support n).mono fun x hx=>?_)))
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (complement_hsSq_le_one hn hx ((I l).pair.2.2.2 x hx).2.1))
    have hJr:0≤jcost:=mul_nonneg hRres (S.localizedResidualJ_nonneg _ _ _ _)
    have hQr:0≤Qreal:=by unfold Qreal;exact mul_nonneg (mul_nonneg (mul_nonneg hRres hδ.le) hs.le) (S.localizedResidualJ_nonneg _ _ _ _)
    have hMass:0≤mass:=integral_nonneg fun x=>(S.localizedV_bound i hi t x).1
    have hX:0≤xcost:=phaseStressCost_nonneg (S.localizedHD (ψ*φ) ℓ) i t
    have hY:0≤ycost:=integral_nonneg_of_ae ((I l).pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)
    obtain ⟨hDq,hCq,hq,hKq⟩:=hRes I r p Nmin (Q.hJ k) P (Q.normal k) hδ₁ S i hi ht (ht.2.trans ((Q.hT k).2.trans (by norm_num)))
    obtain ⟨hE₀,hCE⟩:=hJ₀ i hi t ht
    obtain ⟨hF₀,hg,hCF⟩:=hJ₁ i hi t ht
    have hAngR (a:ℝ)(ha:a∈Ioc 0 b):s⁻¹*RoundNormal.angularI n hn (I l).ρ (I l).A (a*t)
      (S.second.enlargedValue i t∘radial n) (S.second.enlargedValue i t∘radial n)≤AReal:=by
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      rw [ENNReal.ofReal_toReal hAGfin.ne]
      exact hAG i hi t ht a ha
    have hRow₀:=hRow I r p Nmin (Q.hJ k) P (Q.normal k) S hδ₁ hδR hφ hψ hφB hψB hψ1 hℓ i hi ht hb
      (ht.2.trans ((Q.hT k).2.trans (by norm_num))) hNr hE₀ hF₀ hQr ENNReal.toReal_nonneg hζ.1
      (phase_oscillating_normal_defect hK hφ.continuous hφB i hi ht) hDq hCE hCq hg hq hCF hKq hAngR
    have hQeq:Qreal=δ*s*jcost:=by unfold Qreal jcost;ring
    rw [hQeq] at hRow₀
    have hR:=hRow₀.trans (hAlg hs hb hδ hζ hδζ hδb hNr hE₀ hF₀ hJr ENNReal.toReal_nonneg hMass hX hY)
    have hN' : ENNReal.ofReal (s⁻¹*Nreal)≤ND i t:=by
      have hCost:ENNReal.ofReal (p27Normal (P:=P) i t)=p27NL (P:=P) i t:=
        (S.p27_cost_ofReal hK (Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩) i hi ht).2.2.1
      unfold Nreal ND
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),ENNReal.ofReal_mul (by norm_num),hCost,
        show ENNReal.ofReal 16=(16:ℝ≥0∞) by norm_num]
      exact le_of_eq (calc
        ENNReal.ofReal s⁻¹*(16*p27NL (P:=P) i t)=(ENNReal.ofReal s⁻¹*16)*p27NL (P:=P) i t:=(mul_assoc _ _ _).symm
        _=(16*ENNReal.ofReal s⁻¹)*p27NL (P:=P) i t:=congrArg (fun z:ℝ≥0∞=>z*p27NL (P:=P) i t) (mul_comm _ _))
    have hE':ENNReal.ofReal (s⁻¹*J₀ i t)≤CE i t:=by rw [ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
    have hF':ENNReal.ofReal (s⁻¹*J₁ i t)≤CF i t:=by rw [ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
    have hA':ENNReal.ofReal AReal≤AG i t:=by unfold AReal;rw [ENNReal.ofReal_toReal hAGfin.ne]
    have hV':ENNReal.ofReal mass≤Vmass i t:=by
      unfold mass Vmass
      have hM:= (S.second.enlarged_weak_fisher_slice S.ψJets i hi t ht).1.1
      rw [ofReal_integral_eq_lintegral_ofReal (((hM.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p l).weighted_le).integrable (by norm_num))
        (Eventually.of_forall fun x=>(S.localizedV_bound i hi t x).1)]
    have hY':ENNReal.ofReal ycost≤Y i t:=S.localizedErrorD_form_row i hi ht
    have hJ':ENNReal.ofReal jcost≤Jres i t:=by unfold jcost Jres;rw [ENNReal.ofReal_mul hRres]
    exact phase_P28_ofReal_majorant hU (Real.rpow_nonneg hb.1.le _) hζ.1.le
      (mul_nonneg (inv_nonneg.mpr hs.le) hNr) (mul_nonneg (inv_nonneg.mpr hs.le) hE₀)
      (mul_nonneg (inv_nonneg.mpr hs.le) hF₀) ENNReal.toReal_nonneg hMass hX hY hJr
      hN' hE' hF' hA' hV' le_rfl hY' hJ' hR
  · unfold Total
    rw [phase_P28_aggregate P.indices P.list.weight (T l) ND CE CF AG Vmass X Y Jres _ _ _
      ENNReal.ofReal_ne_top hNDm hCEm hAGm hVm hXm hYm hJRm]
    have hN:recoveryBracket P.indices P.list.weight (T l) ND≤ENNReal.ofReal e:=by
      unfold ND
      rw [recoveryBracket_const_mul _ _ _ (fun i hi=>(S.p27_cost_measurable i hi).2.2.1)]
      exact hNear
    have hE:recoveryBracket P.indices P.list.weight (T l) CE≤ENNReal.ofReal (Ge*b^(49/100:ℝ))+ENNReal.ofReal e:=by
      unfold CE
      rw [recoveryBracket_const_mul _ _ _ (fun i hi=>(hJ₀m i hi).ennreal_ofReal)]
      exact hJ₀B
    have hF:recoveryBracket P.indices P.list.weight (T l) CF≤ENNReal.ofReal (Gf*b^(49/100:ℝ))+ENNReal.ofReal e:=by
      unfold CF
      rw [phase_recoveryBracket_mul_finite _ _ _ _ ENNReal.ofReal_ne_top]
      exact hJ₁B
    have hVMassBound:recoveryBracket P.indices P.list.weight (T l) Vmass≤ENNReal.ofReal C:=
      (le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans S.combinedBudget)
    have hI:=hInt I r p L Nmin P S hV (Q.hNorm k) (Q.hM k)
    have hP₀E:ENNReal.ofReal V₀*(ENNReal.ofReal C+ENNReal.ofReal phaseExteriorOverlapBound*(ENNReal.ofReal V+4))=ENNReal.ofReal P₀:=by
      unfold P₀
      rw [ENNReal.ofReal_mul hV₀,ENNReal.ofReal_add hC (mul_nonneg hOv (by positivity)),
        ENNReal.ofReal_mul hOv,ENNReal.ofReal_add hV (by norm_num),show ENNReal.ofReal 4=(4:ℝ≥0∞) by norm_num]
    have hX:recoveryBracket P.indices P.list.weight (T l) X≤ENNReal.ofReal P₀:=
      S.localizedStress_form_sum hψφ hℓ₀ (g:=S.localizedHD (ψ*φ) ℓ) (Or.inr rfl) ((hI (S.localizedHD (ψ*φ) ℓ) (Or.inr rfl)).trans_eq hP₀E)
    have hY:recoveryBracket P.indices P.list.weight (T l) Y≤2*ENNReal.ofReal C:=by
      unfold Y
      rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>S.wJets.formCost i t+S.second.formCost i t) (fun i hi=>((S.phase_formCosts_measurable i hi).1).add ((S.phase_formCosts_measurable i hi).2)),
        recoveryBracket_add _ _ _ (fun i hi=>(S.phase_formCosts_measurable i hi).1)]
      exact mul_le_mul' le_rfl ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans S.combinedBudget)))
    have hJ:recoveryBracket P.indices P.list.weight (T l) Jres≤ENNReal.ofReal Rres*(ENNReal.ofReal C+ENNReal.ofReal P₀):=by
      unfold Jres
      rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>ENNReal.ofReal (S.localizedResidualJ (ψ*φ) ℓ i t)) (fun i hi=>(S.localizedResidualJ_measurable hψφ ℓ i hi).ennreal_ofReal)]
      exact mul_le_mul' le_rfl (S.localizedResidualJ_form_sum hψφ hℓ₀ ((hI (S.localizedXiD (ψ*φ) ℓ) (Or.inl rfl)).trans_eq hP₀E))
    have hpow:b^(49/100:ℝ)≤b^(49/200:ℝ):=Real.rpow_le_rpow_of_exponent_ge hb.1 hb.2 (by norm_num)
    refine (mul_le_mul' le_rfl (add_le_add
      (add_le_add (add_le_add (add_le_add (add_le_add hN hE) hF) hAGB) (mul_le_mul' le_rfl hVMassBound))
      (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add hVMassBound hX) hY) hJ)))).trans ?_
    -- all real leading costs may now be combined before passage to ENNReal.
    have heq:ENNReal.ofReal U*(ENNReal.ofReal e+(ENNReal.ofReal (Ge*b^(49/100:ℝ))+ENNReal.ofReal e)+
      (ENNReal.ofReal (Gf*b^(49/100:ℝ))+ENNReal.ofReal e)+(ENNReal.ofReal (Gang*b^(49/200:ℝ))+ENNReal.ofReal e)+
      ENNReal.ofReal (b^(49/100:ℝ))*ENNReal.ofReal C+ENNReal.ofReal ζ*(ENNReal.ofReal C+ENNReal.ofReal P₀+
      2*ENNReal.ofReal C+ENNReal.ofReal Rres*(ENNReal.ofReal C+ENNReal.ofReal P₀)))=
      ENNReal.ofReal (U*(4*e+(Ge+Gf+C)*b^(49/100:ℝ)+Gang*b^(49/200:ℝ)+ζ*(C+P₀+2*C+Rres*(C+P₀)))):=by
      rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
      have hp₁:0≤b^(49/100:ℝ):=Real.rpow_nonneg hb.1.le _
      have hp₂:0≤b^(49/200:ℝ):=Real.rpow_nonneg hb.1.le _
      have hz₀:0≤ζ:=hζ.1.le
      have he₀:0≤e:=he.le
      have h1:0≤Ge*b^(49/100:ℝ):=mul_nonneg hGe hp₁
      have h2:0≤Gf*b^(49/100:ℝ):=mul_nonneg hGf hp₁
      have h3:0≤Gang*b^(49/200:ℝ):=mul_nonneg hGang hp₂
      rw [←ENNReal.ofReal_add h1 he₀,←ENNReal.ofReal_add h2 he₀,←ENNReal.ofReal_add h3 he₀,
        ←ENNReal.ofReal_mul hp₁,←ENNReal.ofReal_add hC hP₀,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
        ←ENNReal.ofReal_mul hRres,
        ←ENNReal.ofReal_add (add_nonneg hC hP₀) (mul_nonneg (by norm_num) hC),
        ←ENNReal.ofReal_add (add_nonneg (add_nonneg hC hP₀) (mul_nonneg (by norm_num) hC)) (mul_nonneg hRres (add_nonneg hC hP₀)),
        ←ENNReal.ofReal_mul hz₀,
        ←ENNReal.ofReal_add he₀ (add_nonneg h1 he₀),
        ←ENNReal.ofReal_add (add_nonneg he₀ (add_nonneg h1 he₀)) (add_nonneg h2 he₀),
        ←ENNReal.ofReal_add (add_nonneg (add_nonneg he₀ (add_nonneg h1 he₀)) (add_nonneg h2 he₀)) (add_nonneg h3 he₀),
        ←ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg he₀ (add_nonneg h1 he₀)) (add_nonneg h2 he₀)) (add_nonneg h3 he₀)) (mul_nonneg hp₁ hC),
        ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul hU]
      congr 1
      ring
    rw [heq]
    rw [←ENNReal.ofReal_add (mul_nonneg hG (Real.rpow_nonneg hb.1.le _)) hη.le,
      ←ENNReal.ofReal_add (add_nonneg (mul_nonneg hG (Real.rpow_nonneg hb.1.le _)) hη.le) (mul_nonneg hB₁ hζ.1.le)]
    apply ENNReal.ofReal_le_ofReal
    have hηU:U*(4*e)≤η:=by
      unfold e
      have hU1:0<1+U:=by positivity
      have heq:U*(4*(η/(4*(1+U))))=(U*η)/(1+U):=by field_simp
      rw [heq]
      exact (div_le_iff₀ hU1).mpr (by nlinarith only [hU,hη])
    have hL:=mul_le_mul_of_nonneg_left hpow (by positivity:0≤U*(Ge+Gf+C))
    unfold G B₁
    linarith only [hηU,hL]
end YauGap.Recovery
