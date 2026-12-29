module
public import R532.ActualCFJLZBadSelectionBudgets

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
set_option maxHeartbeats 1000000

def prop26BadSet (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)(E:Set Plane)
    (D:Plane → Finset FrequencyNode)(φ:ℝ → ℝ)(h:ℝ → ℂ)(v lam:ℝ):Set Plane:=
  E∩{z|K^(-v)*lam<∑I ∈ T.uncoveredBad (θ:=θ) (η:=η) hK J (D z) (fun I=>T.intervalScore φ h I z) (K^(-20:ℝ)),
    T.intervalScore φ h I z}

theorem prop26BadSet_measurable (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)(E:Set Plane)
    (hE:MeasurableSet E)(D:Plane → Finset FrequencyNode)(hD:∀z,D z⊆T.nodes)
    (hDM:∀I ∈ T.nodes,MeasurableSet {z|I ∈ D z})
    (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)(v lam:ℝ):
    MeasurableSet (prop26BadSet T (θ:=θ) (η:=η) hK J E D φ h v lam):=
  hE.inter (measurableSet_lt measurable_const (uncoveredBad_sum_measurable T hK J D hD hDM
    (T.intervalScore φ h) (T.intervalScore_measurable φ h hφ hh hLp) (K^(-20:ℝ))))

/-- The bad set of (2.16) with true measure at least M/log²(2K)
produces a concrete common-length selection carrying every needed
estimate. This is the literal finite Borel group and dyadic
pigeonholing of (2.17)--(2.18). -/
theorem exists_prop26_bad_selection (a β τ b₀ L C₀ C₁ θ η v γ e:ℝ)
    (ha:0<a)(ha':a<5/4)(hβ:0 ≤ β)(hβ2:β ≤ 1/2)(hτ:0<τ)(hb₀:0<b₀)(hL:0<L)
    (hC₀:0<C₀)(hC₁:0<C₁)(hv:v<14)(hγ:0<γ)(hγ1:4*γ<1/2)
    (hGap:20<100*(1/2-4*γ))(hGap':100*(4*γ)<e):
    ∃Cd:ℝ,0<Cd ∧ ∀ᶠK:ℝ in atTop,∀(hK:0<K)(T:BetaFrequencyTree)(hHK:T.H ≤ K)(hHlb:K^b₀/L ≤ T.H)
      (μ:Measure Plane)[IsFiniteMeasure μ](E₀ E:Set Plane)(hE:MeasurableSet E)(hEE:E⊆E₀)(hM:0<μ.real E₀)
      (D:Plane → Finset FrequencyNode)(hD:∀z,D z⊆T.nodes)(hDM:∀I ∈ T.nodes,MeasurableSet {z|I ∈ D z})
      (hCount:∀z  ∈  E,∀r  ≤  T.depth,((D z).filter (fun I=>I.1=r)).card ≤ C₁*T.H^(-τ/2)*(T.scale r)^β)
      (hAnc:∀z  ∈  E,∀r  ≤  T.depth,∀J,T.validNode J → r ≤ J.1 → 
        (((D z).filter (fun I=>I.1=r ∧ T.ancestor I J)).card:ℝ) ≤ C₀*T.H^(τ/100)*(T.scale r/T.scale J.1)^β)
      (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
      (hEn:(∫ξ,‖h ξ‖^2) ≤ 1)(hSupp:∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a ∨ h ξ=0)
      (lam:ℝ)(hLam:K^(-5:ℝ) ≤ lam)(J Nsize:ℕ)(hJ:0<J)(hNsize:0<Nsize)
      (hJtop:12<K^(-20:ℝ)*2^J)(hNtop:K<(2:ℝ)^Nsize)
      (hJlog:(J:ℝ) ≤ prop26AmpBinsConst*Real.log K)(hNlog:(Nsize:ℝ) ≤ prop26SizeBinsConst*Real.log K)
      (hBad:μ.real E₀/(Real.log (2*K))^2 ≤ μ.real (prop26BadSet T (θ:=θ) (η:=η) hK J E D φ h v lam)),
      Nonempty (CFJLZBadSelection K T.H lam β τ θ η v γ e C₀ C₁ Cd prop26LossConst prop26AmplitudeConst prop26RadiusConst
        (b₀*τ/4) 6 2 T μ E₀ φ h):=by
  obtain ⟨Cd,hCd,hDyadic⟩:=exists_selected_dyadic_codes (4*γ) e (by positivity) hγ1 hGap hGap'
  refine ⟨Cd,hCd,?_⟩
  have hLow:=prop26_low_discard v hv
  have hScale:=prop26_nonempty_scale_large β τ b₀ L C₁ hβ hβ2 hτ hb₀ hL hC₁
  filter_upwards [hDyadic,hLow,hScale,eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (96:ℝ)] with K hDyadic hLow hScale hKlog hK96 hK T hHK hHlb μ _ E₀ E hE hEE hM D hD hDM hCount hAnc φ h hφ hh hLp hEn hSupp lam hLam J Nsize hJ hNsize hJtop hNtop hJlog hNlog hBad
  let B₀:=prop26BadSet T (θ:=θ) (η:=η) hK J E D φ h v lam
  let q:=K^(-20:ℝ)
  let X:=fun I z=>T.intervalScore φ h I z
  have hql:0<q:=Real.rpow_pos_of_pos hK _
  have hLam0:0<lam:=(Real.rpow_pos_of_pos hK _).trans_le hLam
  have hK1:1 ≤ K:=by linarith
  have hLog:1 ≤ Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hKlog
  have hLog₂:0<Real.log (2*K):=Real.log_pos (by linarith)
  have hB₀:MeasurableSet B₀:=prop26BadSet_measurable T hK J E hE D hD hDM φ h hφ hh hLp v lam
  have hB₀mass:0<μ.real B₀:=(div_pos hM (sq_pos_of_pos hLog₂)).trans_le hBad
  have hB₀E:B₀⊆E:=inter_subset_left
  have hNtop':T.Hnat<2^Nsize:=by
    have H:((T.Hnat:ℕ):ℝ)<(2:ℝ)^Nsize:=by rw [T.Hnat_cast];exact hHK.trans_lt hNtop
    exact_mod_cast H
  have hXM:=T.intervalScore_measurable φ h hφ hh hLp
  have hXpos:∀I z,0 ≤ X I z:=fun I z=>(T.intervalScore_upper φ h hφ hh hLp hEn I z).1
  have hXup:∀z ∈ B₀,∀I ∈ D z,X I z<q*2^J:=fun z _ I _=>(T.intervalScore_upper φ h hφ hh hLp hEn I z).2.trans_lt hJtop
  let R:=K^(-v)*lam/2
  have hR:0<R:=by unfold R;positivity
  have hSum:∀z ∈ B₀,((D z).card:ℝ)*q+R ≤ ∑I ∈ T.uncoveredBad (θ:=θ) (η:=η) hK J (D z) (fun I=>X I z) q,X I z:=by
    intro z hz
    have H:=hLow T hHK (D z) (hD z) lam hLam
    change ((D z).card:ℝ)*q ≤ lam*K^(-v)/2 at H
    have H':K^(-v)*lam<∑I ∈ T.uncoveredBad (θ:=θ) (η:=η) hK J (D z) (fun I=>X I z) q,X I z:=hz.2
    unfold R
    linarith only [H,H',show lam*K^(-v)=K^(-v)*lam by ring]
  obtain ⟨g,hg,l,hl,B,hBB,hBM,hBmass,hAmp,hCount',hGroup,hGM⟩:=
    survivor_group_cardinality_class T (θ:=θ) (η:=η) hK μ B₀ hB₀ hB₀mass D hD hDM X hXM hXpos hql hR J Nsize hNtop' hXup hSum
  let U:ℝ:=2^l
  let a₁:=q*2^g.2.1
  let G:=fun z=>T.survivingGroup (θ:=θ) (η:=η) hK (D z) (fun I=>X I z) q g
  let Gc:ℝ:=(T.groupRoster J).card
  have hGc:0<Gc:=by unfold Gc;exact_mod_cast (Finset.card_pos.mpr ⟨_,hg⟩)
  have hNs:0<(Nsize:ℝ):=by exact_mod_cast hNsize
  have hB0:0<μ.real B:=(div_pos hB₀mass (mul_pos hGc hNs)).trans_le hBmass
  have hBnonempty:B.Nonempty:=by
    by_contra! H
    rw [H] at hB0
    simp at hB0
  have hBE:B⊆E:=hBB.trans hB₀E
  let F:=T.nodes.filter (fun I=>I.1=g.1 ∧ I.2%25=g.2.2)
  have hF:∀I ∈ F,I.1=g.1 ∧ I.2%25=g.2.2:=fun I hi=>(Finset.mem_filter.mp hi).2
  have hG:∀z ∈ B,G z⊆F:=by
    intro z hz I hi
    have H:=hGroup z I hi
    exact Finset.mem_filter.mpr ⟨hD z H.1,H.2.1,H.2.2.1⟩
  have hGvalid:∀z ∈ B,∀I ∈ G z,T.validNode I ∧ I.1=g.1:=fun z hz I hi=>
    ⟨(T.nodes_mem_iff I).mp (hD z (hGroup z I hi).1),(hGroup z I hi).2.1⟩
  have hgdepth:g.1 ≤ T.depth:=by
    have H:=Finset.mem_range.mp (Finset.mem_product.mp hg).1
    omega
  have hU:0<U:=by unfold U;positivity
  have ha₁:q ≤ a₁:=by
    unfold a₁
    exact le_mul_of_one_le_right hql.le (one_le_pow₀ (by norm_num))
  have ha₁0:0<a₁:=hql.trans_le ha₁
  let A:=T.scale g.1
  have hA:0<A:=T.scale_pos _
  have hA1:1 ≤ A:=T.scale_one_le _
  have hUcount:U ≤ C₁*T.H^(-τ/2)*A^β:=by
    obtain ⟨z,hz⟩:=hBnonempty
    have hsub:G z⊆(D z).filter (fun I=>I.1=g.1):=fun I hi=>Finset.mem_filter.mpr ⟨(hGroup z I hi).1,(hGroup z I hi).2.1⟩
    exact (hCount' z hz).1.trans ((show ((G z).card:ℝ) ≤ (((D z).filter (fun I=>I.1=g.1)).card:ℝ) by exact_mod_cast Finset.card_le_card hsub).trans
      (hCount z (hBE hz) g.1 hgdepth))
  have hOneU:1 ≤ U:=one_le_pow₀ (by norm_num)
  have hLargeA:=hScale T.H A T.H_pos hHlb hA1 (hOneU.trans hUcount)
  have hA96:96 ≤ A:=hLargeA.2
  have hA₀:=hLargeA.1
  have hAK:A ≤ K:=(T.scale_le_H _).trans hHK
  obtain ⟨code,hCode,hSelect⟩:=hDyadic T φ h hφ hh hLp hEn
  obtain ⟨Ndepth,hNdepth,hDepthLog,hDepth⟩:=commonDyadicDepth_bound K hKlog
  have hCodeBounds:∀z ∈ B,∀I ∈ G z,(Nat.unpair (code I z)).1<Ndepth ∧ 
      (Nat.unpair (code I z)).2<2^(Nat.unpair (code I z)).1:=by
    intro z hz I hi
    have H:=hSelect I z
    dsimp at H
    have H':=H.2 a₁ ha₁ (hGroup z I hi).2.2.2.1
    have hW:=H'.1
    rw [T.plusCell_width,(hGvalid z hz I hi).2] at hW
    exact ⟨hDepth A hA1 _ hW,H.1⟩
  obtain ⟨n,hn,hMassLower,hMassUpper⟩:=selected_common_length_mass μ F B hBM G hGM code hCode hG Ndepth hNdepth hCodeBounds U hU
    (fun z hz=>(hCount' z hz).1) (fun z hz=>(hCount' z hz).2)
  let P:= (selectedPairRoster F n).filter (fun i=>(selectedPairSets B G code n i).Nonempty)
  have hP:P⊆selectedPairRoster F n:=Finset.filter_subset _ _
  have hMassEq:∑i ∈ P,μ.real (selectedPairSets B G code n i)=∑i ∈ selectedPairRoster F n,μ.real (selectedPairSets B G code n i):=by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases he:(selectedPairSets B G code n i).Nonempty
    · simp [he]
    · simp [he,Set.not_nonempty_iff_eq_empty.mp he]
  have hPN:∀i ∈ P,∃z,z ∈ selectedPairSets B G code n i:=fun i hi=>(Finset.mem_filter.mp hi).2
  let S:=min (1/(12/(A*(2:ℝ)^n))) K
  have hW:0<12/(A*(2:ℝ)^n):=by positivity
  have hWle:12/(A*(2:ℝ)^n) ≤ 12/A:=div_le_div_of_nonneg_left (by norm_num) hA
    (by nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ (2:ℝ)^n from one_le_pow₀ (by norm_num)) hA.le])
  have hSupper:S ≤ K:=min_le_right _ _
  have hAS:A ≤ 12*S:=by
    have hS':A/12 ≤ S:=by
      apply le_min
      · apply (le_div_iff₀ hW).mpr
        have H:=mul_le_mul_of_nonneg_left hWle (by positivity:A/12≥0)
        rw [show A/12*(12/A)=1 by field_simp] at H
        exact H
      · linarith
    linarith
  have hS8:8 ≤ S:=by linarith
  have hS1:1 ≤ S:=by linarith
  obtain ⟨N,hNR,hNRlog⟩:=prop26_radius_roster K S hKlog hS1 hSupper
  have hSelected:∀i ∈ P,∀z ∈ selectedPairSets B G code n i,
      a₁*K^(-e) ≤ physicalIntervalAmplitude φ h z (T.plusCellLo i.1 n i.2) (T.plusCellHi i.1 n i.2) ∧ 
      (∀p' q',T.plusCellLo i.1 n i.2 ≤ p' → p' ≤ q' → q' ≤ T.plusCellHi i.1 n i.2 → 
      physicalIntervalAmplitude φ h z p' q' ≤ Cd*(q'-p')^(4*γ)*
        physicalIntervalAmplitude φ h z (T.plusCellLo i.1 n i.2) (T.plusCellHi i.1 n i.2)/
          (T.plusCellHi i.1 n i.2-T.plusCellLo i.1 n i.2)^(4*γ)):=by
    intro i hi z hz
    have H:=hSelect i.1 z
    dsimp at H
    rw [hz.2.2,Nat.unpair_pair] at H
    have H':=H.2 a₁ ha₁ (hGroup z i.1 hz.2.1).2.2.2.1
    exact ⟨H'.2.1,H'.2.2⟩
  have hν:∀i ∈ P,|T.plusMidpoint n i| ≤ 2:=by
    intro i hi
    obtain ⟨z,hz⟩:=hPN i hi
    have hPpos:0<physicalIntervalAmplitude φ h z (T.plusCellLo i.1 n i.2) (T.plusCellHi i.1 n i.2):=
      (mul_pos ha₁0 (Real.rpow_pos_of_pos hK _)).trans_le (hSelected i hi z hz).1
    obtain ⟨x,hx,hxa⟩:=positive_interval_meets_frequency_support φ h z hSupp hPpos
    have hWidth:T.plusCellHi i.1 n i.2-T.plusCellLo i.1 n i.2=12/(A*(2:ℝ)^n):=by
      rw [T.plusCell_width,(hF _ (Finset.mem_product.mp (hP hi)).1).1]
    have hNear:|T.plusMidpoint n i-x| ≤ (T.plusCellHi i.1 n i.2-T.plusCellLo i.1 n i.2)/2:=by
      unfold BetaFrequencyTree.plusMidpoint
      exact abs_le.mpr ⟨by linarith [hx.2.le],by linarith [hx.1]⟩
    have hSmall:12/A ≤ 1:=by rw [div_le_iff₀ hA];linarith
    calc
      _=|T.plusMidpoint n i-x+x|:=by congr 1;ring
      _ ≤ |T.plusMidpoint n i-x|+|x|:=abs_add_le _ _
      _ ≤ (T.plusCellHi i.1 n i.2-T.plusCellLo i.1 n i.2)/2+a:=add_le_add hNear (abs_le.mpr hxa)
      _ ≤ 2:=by rw [hWidth];linarith only [hWle,hSmall,ha']
  let Dloss:ℝ:=(Real.log (2*K))^2*Gc*Nsize*Ndepth
  let Lamp:=8*Gc
  have hNd:0<(Ndepth:ℝ):=by exact_mod_cast hNdepth
  have hDL:0<Dloss:=by unfold Dloss;positivity
  have hLamp:0 ≤ Lamp:=by unfold Lamp;positivity
  have hGcBound:=prop26_groups_count T hKlog hHK J hJlog
  have hDLlog:Dloss ≤ prop26LossConst*(Real.log K)^(6:ℝ):=by
    have hL2:Real.log (2*K) ≤ 2*Real.log K:=by
      rw [Real.log_mul (by norm_num) hK.ne']
      have H:=Real.log_le_log (by norm_num:0<(2:ℝ)) (by linarith:2 ≤ K)
      linarith
    have hgPos:=prop26Constants_pos.2.2.2.1
    have hsPos:=prop26Constants_pos.2.2.1
    have hdPos:=prop26Constants_pos.2.2.2.2.1
    have hdLog:Ndepth≤prop26DyadicConst*Real.log K:=hDepthLog
    have hL2sq:=pow_le_pow_left₀ hLog₂.le hL2 2
    unfold Dloss prop26LossConst
    rw [show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast]
    calc
      _ ≤  (2*Real.log K)^2*(prop26GroupsConst*(Real.log K)^2)*
            (prop26SizeBinsConst*Real.log K)*(prop26DyadicConst*Real.log K):=by gcongr <;> positivity
      _=_:=by ring
  have hLampLog:Lamp ≤ prop26AmplitudeConst*(Real.log K)^(2:ℝ):=by
    unfold Lamp prop26AmplitudeConst
    rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
    nlinarith only [hGcBound]
  have hAmpFinal:lam ≤ Lamp*K^v*U*a₁:=by
    have H:K^(-v)*lam/2 ≤ 4*Gc*U*a₁:=hAmp
    have H':K^(-v)*lam ≤ Lamp*U*a₁:=by unfold Lamp;linarith only [H]
    have HH:=mul_le_mul_of_nonneg_right H' (Real.rpow_nonneg hK.le v)
    rw [show K^(-v)*lam*K^v=lam*(K^(-v)*K^v) by ring,←Real.rpow_add hK,neg_add_cancel,Real.rpow_zero,mul_one] at HH
    convert HH using 1 <;> ring
  have hMassFinal:U*μ.real E₀/Dloss ≤ ∑i ∈ P,μ.real (selectedPairSets B G code n i):=by
    rw [hMassEq]
    apply le_trans _ hMassLower
    have H:μ.real E₀/(Real.log (2*K))^2/(Gc*Nsize) ≤ μ.real B:=
      (div_le_div_of_nonneg_right hBad (by positivity:0 ≤ Gc*Nsize)).trans hBmass
    have HH:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hU.le) hNd.le
    convert HH using 1 <;> unfold Dloss <;> field_simp <;> ring
  have hMassUp:∑i ∈ P,μ.real (selectedPairSets B G code n i) ≤ 2*U*μ.real E₀:=by
    rw [hMassEq]
    exact hMassUpper.trans (mul_le_mul_of_nonneg_left (measureReal_mono (hBE.trans hEE)) (by positivity))
  refine ⟨{
    B:=B,B_meas:=hBM,B_sub:=hBE.trans hEE,F:=F,g:=g,F_group:=hF,g_depth:=hgdepth,
    G:=G,G_meas:=hGM,G_sub:=hG,G_valid:=hGvalid,G_mod:=fun z hz I hi=>(hGroup z I hi).2.2.1,
    code:=code,code_meas:=hCode,n:=n,pairs:=P,pairs_sub:=hP,A:=A,A_eq:=rfl,A_large:=hA₀,
    S:=S,S_eq:=rfl,S_lower:=hS8,S_upper:=hSupper,A_S:=hAS,U:=U,U_pos:=hU,U_count:=hUcount,
    a₁:=a₁,a₁_lower:=ha₁,ν_bound:=hν,N:=N,N_log:=hNRlog,N_top:=hNR,
    Dloss:=Dloss,Dloss_pos:=hDL,Dloss_log:=hDLlog,Lamp:=Lamp,Lamp_nonneg:=hLamp,Lamp_log:=hLampLog,
    amp:=hAmpFinal,cap1:=?_,cap2:=?_,count_upper:=fun z hz=>(hCount' z hz).2,
    mass_upper:=hMassUp,mass_lower:=hMassFinal,P_low:=fun i hi z hz=>(hSelected i hi z hz).1,
    P_max:=fun i hi z hz=>(hSelected i hi z hz).2 }⟩
  · intro z hz Q hQ hQL
    have hSub:(G z).filter (fun I=>T.ancestor I Q)⊆(D z).filter (fun I=>I.1=g.1 ∧ T.ancestor I Q):=by
      intro I hi
      have H:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(hGroup z I H.1).1,(hGroup z I H.1).2.1,H.2⟩
    exact (show (((G z).filter (fun I=>T.ancestor I Q)).card:ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hSub).trans
      (hAnc z (hBE hz) g.1 hgdepth Q hQ hQL)
  · intro z hz Q hQ hQL
    have H:=T.deleteGroup_spec (θ:=θ) (η:=η) hK (actualFrequencyGroup (D z) (fun I=>X I z) q g)
      (fun I hi=>(T.nodes_mem_iff I).mp (hD z (Finset.mem_filter.mp hi).1))
    have HH:=H.2.2.1 Q hQ
    change (((G z).filter (fun I=>T.ancestor I Q)).card:ℝ) ≤ K^θ*(1/T.scale Q.1)^η*((G z).card:ℝ) at HH
    exact HH.trans (by
      calc
        _ ≤  K^θ*(1/T.scale Q.1)^η*(2*U):=mul_le_mul_of_nonneg_left (hCount' z hz).2 (by positivity [T.scale_pos Q.1])
        _=_:=by ring)

end R532.CFJLZSelection
