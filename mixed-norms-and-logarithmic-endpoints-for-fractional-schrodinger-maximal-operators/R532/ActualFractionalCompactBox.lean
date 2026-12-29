module
public import R532.ActualUniformCompactRays

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Every admissible parameter pair admits a genuine small box with
common nonstationary exponent margins. -/
theorem actualFractional_small_parameter_box {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2):
    ∃d ε h:ℝ,0<d∧0<α-d∧α+d<1∧0<s-d∧0<ε∧ε<s-d∧
      s+d-(s-d)<ε∧s+d+ε+(α-d)/2<1∧0<h∧h<(α-d)/2∧
      s+d+ε+(α+d)≤1+h:=by
  let ε:=min (s/2) ((1-s-α/2)/2)
  have hε:0<ε:=lt_min (by positivity) (by linarith)
  have hεs:ε<s:=by dsimp[ε];linarith [min_le_left (s/2) ((1-s-α/2)/2)]
  have hS:s+ε+α/2<1:=by dsimp[ε];linarith [min_le_right (s/2) ((1-s-α/2)/2)]
  let m:=max 0 (s+ε+α-1)
  have hm:0≤m:=le_max_left _ _
  have hm':m<α/2:=max_lt_iff.mpr ⟨by positivity,by linarith⟩
  let h:=(m+α/2)/2
  have hh:0<h:=by dsimp[h];positivity
  have hha:h<α/2:=by dsimp[h];linarith
  have hE:s+ε+α<1+h:=by dsimp[h];linarith [(le_max_right 0 (s+ε+α-1))]
  let D:=min α (min (1-α) (min (s-ε) (min ε (min (1-s-ε-α/2) (min (α/2-h) (1+h-s-ε-α))))))
  have hD:0<D:=lt_min hα (lt_min (by linarith) (lt_min (by linarith) (lt_min hε (lt_min (by linarith) (lt_min (by linarith) (by linarith))))))
  let d:=D/4
  have hd:0<d:=by positivity
  have H1:D≤α:=min_le_left _ _
  have H2:D≤1-α:=(min_le_right _ _).trans (min_le_left _ _)
  have H3:D≤s-ε:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have H4:D≤ε:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have H5:D≤1-s-ε-α/2:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have H6:D≤α/2-h:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have H7:D≤1+h-s-ε-α:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨d,ε,h,hd,?_,?_,?_,hε,?_,?_,?_,hh,?_,?_⟩ <;> dsimp only [d] <;> linarith

abbrev FractionalStationaryParameters:=ℝ×ℝ×ℝ×ℝ×ℝ

def actualFractionalParameterBox (a b slo D:ℝ):Set FractionalStationaryParameters:=
  Icc a b ×ˢ (Icc slo (1/2) ×ˢ (Icc (-D) D ×ˢ (Icc (-D) D ×ˢ Icc (-D) D)))

def actualFractionalParameterValue (p:FractionalStationaryParameters):ℂ:=
  (Real.sqrt (p.1*(1-p.1)/2):ℂ)⁻¹*actualFresnelConstant

def actualFractionalParameterRay (L N:ℝ)(p:FractionalStationaryParameters):ℂ:=
  actualFractionalDephase p.1 L*((L:ℂ)*
      (actualFullOscillationRay p.1 1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 N (L^2)+
       actualFullOscillationRay p.1 (-1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 N (L^2)))

theorem actualFractionalParameterBox_compact (a b slo D:ℝ):IsCompact (actualFractionalParameterBox a b slo D):=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

theorem actualFractionalParameterValue_continuousOn {a b slo D:ℝ}(ha:0<a)(hb:b<1):
    ContinuousOn actualFractionalParameterValue (actualFractionalParameterBox a b slo D):=by
  intro p hp
  have hα:0<p.1:=ha.trans_le hp.1.1
  have hα1:p.1<1:=hp.1.2.trans_lt hb
  have H:ContinuousAt (fun q:FractionalStationaryParameters=>(Real.sqrt (q.1*(1-q.1)/2):ℂ)) p:=by fun_prop
  have H':(Real.sqrt (p.1*(1-p.1)/2):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ((H.inv₀ H').mul continuousAt_const).continuousWithinAt

theorem actualFractionalParameterRay_varying {a b slo D:ℝ}(ha:0<a)(hb:b<1)(hslo:0<slo)
    {p:FractionalStationaryParameters}(hp:p∈actualFractionalParameterBox a b slo D)
    (P:ℝ→FractionalStationaryParameters)(hP:∀L≥1,P L∈actualFractionalParameterBox a b slo D)
    (hPT:Tendsto P atTop (𝓝 p))
    (N:ℝ→ℝ)(hN:∀L≥1,1≤N L)(hNinf:Tendsto N atTop atTop):
    Tendsto (fun L=>actualFractionalParameterRay L (N L) (P L)) atTop (𝓝 (actualFractionalParameterValue p)):=by
  have hα:0<p.1:=ha.trans_le hp.1.1
  have hα1:p.1<1:=hp.1.2.trans_lt hb
  have hs:0<p.2.1:=hslo.trans_le hp.2.1.1
  have hs1:p.2.1≤1/2:=hp.2.1.2
  have hD:0≤D:=by linarith [hp.2.2.1.1,hp.2.2.1.2]
  obtain ⟨d,ε,h,hd,ha',hb',hs',hε,hεs,hwidth,hS,hh,hha,hExp⟩:=
    actualFractional_small_parameter_box hα hα1 hs hs1
  have hA:Tendsto (fun L=>(P L).1) atTop (𝓝 p.1):=continuous_fst.continuousAt.tendsto.comp hPT
  have hB:Tendsto (fun L=>(P L).2.1) atTop (𝓝 p.2.1):=continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hPT)
  have hClose:∀ᶠL in atTop,(P L).1∈Icc (p.1-d) (p.1+d)∧(P L).2.1∈Icc (p.2.1-d) (p.2.1+d):=by
    filter_upwards [hA.eventually (Icc_mem_nhds (by linarith : p.1-d<p.1) (by linarith : p.1<p.1+d)),
      hB.eventually (Icc_mem_nhds (by linarith : p.2.1-d<p.2.1) (by linarith : p.2.1<p.2.1+d))] with L hL hL'
    exact ⟨hL,hL'⟩
  let Q:ℝ→FractionalStationaryParameters:=fun L=>if (P L).1∈Icc (p.1-d) (p.1+d)∧(P L).2.1∈Icc (p.2.1-d) (p.2.1+d) then P L else p
  have hPQ:Q=ᶠ[atTop] P:=by filter_upwards [hClose] with L hL; unfold Q; rw [if_pos hL]
  have hQT:Tendsto Q atTop (𝓝 p):=hPT.congr' hPQ.symm
  have hQA(L:ℝ): (Q L).1∈Icc (p.1-d) (p.1+d)∧(Q L).2.1∈Icc (p.2.1-d) (p.2.1+d):=by
    unfold Q
    split_ifs with h
    · exact h
    · exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hQK(L:ℝ)(hL:1≤L):Q L∈actualFractionalParameterBox a b slo D:=by unfold Q;split_ifs;exact hP L hL;exact hp
  let α:=fun L=>(Q L).1
  let s:=fun L=>(Q L).2.1
  let γ:=fun L=>(Q L).2.2.1
  let κ:=fun L=>(Q L).2.2.2.1
  let τ:=fun L=>(Q L).2.2.2.2
  have hαT:Tendsto α atTop (𝓝 p.1):=continuous_fst.continuousAt.tendsto.comp hQT
  have hsT:Tendsto s atTop (𝓝 p.2.1):=continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hQT)
  have hγT:Tendsto γ atTop (𝓝 p.2.2.1):=continuous_fst.continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hQT))
  have hκT:Tendsto κ atTop (𝓝 p.2.2.2.1):=continuous_fst.continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hQT)))
  have hτT:Tendsto τ atTop (𝓝 p.2.2.2.2):=continuous_snd.continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hQT)))
  have hDB(L:ℝ)(hL:1≤L):|s L|+|γ L|+|κ L|+|τ L|≤1+3*D:=by
    have H:=hQK L hL
    have hqS:0≤s L:=hslo.le.trans H.2.1.1
    have hqS':s L≤1/2:=H.2.1.2
    have hqγ:|γ L|≤D:=abs_le.mpr H.2.2.1
    have hqκ:|κ L|≤D:=abs_le.mpr H.2.2.2.1
    have hqτ:|τ L|≤D:=abs_le.mpr H.2.2.2.2
    rw [abs_of_nonneg hqS];linarith
  have H:=actual_fractional_full_varying_stationary ha' hb' hs' (show p.2.1-d≤p.2.1+d by linarith)
    hε hεs hwidth hS hh hha hExp (show 0≤1+3*D by positivity)
    (show p.1∈Icc (p.1-d) (p.1+d) from ⟨by linarith,by linarith⟩)
    α s γ κ τ N hαT hsT hγT hκT hτT (fun L _=>(hQA L).1) (fun L _=>(hQA L).2) hDB hN hNinf
  change Tendsto (fun L=>actualFractionalParameterRay L (N L) (Q L)) atTop (𝓝 (actualFractionalParameterValue p)) at H
  apply H.congr'
  filter_upwards [hPQ] with L hL
  change actualFractionalParameterRay L (N L) (Q L)=_
  rw [hL]

theorem actualFractional_normalized_compact_uniform {a b slo D:ℝ}(ha:0<a)(hb:b<1)(hslo:0<slo):
    ∀e>0,∃A:ℝ,1≤A∧∀L≥A,∀N≥L,∀p∈actualFractionalParameterBox a b slo D,
      dist (actualFractionalParameterRay L N p) (actualFractionalParameterValue p)<e:=
  actualUniformAlongCompactRays (actualFractionalParameterBox_compact a b slo D) _ _
    (actualFractionalParameterValue_continuousOn ha hb)
    (fun _ hp P hP hPT N hN hNT=>actualFractionalParameterRay_varying ha hb hslo hp P hP hPT N hN hNT)

end
end R532
