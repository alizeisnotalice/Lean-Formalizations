module
public import R532.ActualAnnularForwardBounds

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection R532.AnnularGraph
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

/-- Weighted local broad estimate for the actual graph, original
frequency L² vector and arbitrary bounded measurable nonnegative
weight. This single statement gives both localbroad and the broad
piece of the separated mass gain. -/
theorem weighted_local_broad (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (Cphase Ctest:ℕ→ℝ)(hC:∀n,0<Ctest n)(hφ:Measurable P.phi)
    (D γ b Cb c ζ:ℝ)(hD:0≤D)(hCb:0<Cb)(hζ:0<ζ)(hγ:0<γ)(hγζ:γ<ζ)
    (hγ1:γ≤1)(hb:0<b)(hb1:b<1)(hPhase:ActualCFJLZPhaseClass Cphase c P.phi)
    (hBroad:ActualBroadBound (9/8) D γ b Cb Cphase Ctest c):
    ∃K₀≥2,∀K≥K₀,∀χ dA:ℝ→ℂ,∀B Dχ:ℝ,0≤B→0<Dχ→Measurable χ→
      ContinuousOn (cutoffSquare χ) (Icc (-2:ℝ) 2)→ContinuousOn dA (Icc (-2:ℝ) 2)→
      (∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare χ) (dA x) x)→
      (∀ξ,‖χ ξ‖≤Dχ)→(∀x∈Icc (-2:ℝ) 2,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)→
      (∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)→0<volume.real E→
      ∀g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)),‖g‖≤1→
      ∃N:ℕ,(∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→annularFreqWidth j≤K^(-(b/2))→
        (j,k)∈broadAdmissibleMenu K (b/2) N)∧
      ∀W:ℝ→ℝ,∀Wmax≥0,Measurable W→(∀u,0≤W u∧W u≤Wmax)→
      let A:=2*Real.pi*(2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*Dχ
      let m:=volume.real E
      let C:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B/K)
      (∫u in E,‖P.fullForward G χ g u‖*W u)≤
        9*Real.sqrt (A^2*m^(1/3:ℝ)*(4+C*m^2))*Real.sqrt (∫u in E,W u^2)+
        (∫u in E,P.broadNarrowSum G χ g K (b/2) ζ N u*W u)+
        9*(1+K^(100*ζ))*Wmax*(1+C*m^2):=by
  classical
  obtain ⟨K₀,hK₀,hLarge⟩:=P.color_localized_moments G hE hVol Cphase Ctest hC hφ D γ b Cb c ζ hD hCb hζ hγ hγζ hγ1 hb hb1 hPhase hBroad
  refine ⟨K₀,hK₀,?_⟩
  intro K hK χ dA B Dχ hB hDχ hχ hA hdA hDA hχB hSup hχSupp hm g hg
  have hK1:1≤K:=by linarith[hK₀.trans hK]
  have hKpos:0<K:=by linarith
  have hWpos:0<G.W:=by linarith[G.hW]
  obtain ⟨N,hN⟩:=broadAdmissibleMenu_exists K (b/2) hK1
  refine ⟨N,hN,?_⟩
  intro W Wmax hWmax hWm hW
  let ν:=volume.restrict (Ioc (-2:ℝ) 2)
  let m:=volume.real E
  let A:=2*Real.pi*(2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*Dχ
  let C:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B/K)
  let F:=fun u=>‖P.fullForward G χ g u‖
  let narrow:=P.broadNarrowSum G χ g K (b/2) ζ N
  let H:=4+C*m^2
  let k:=1+K^(100*ζ)
  let Eμ:=volume.restrict E
  have hC0:0≤C:=by dsimp[C];positivity
  have hH:0≤H:=by dsimp[H];positivity
  have hk:0≤k:=by dsimp[k];positivity
  haveI:IsFiniteMeasure Eμ:=⟨by dsimp[Eμ];rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hFmeas:Measurable F:=(P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const g).norm
  have hNmeas:Measurable narrow:=P.broadNarrowSum_measurable G χ hχ hφ g _ _ _ _
  have hW2:MemLp W 2 Eμ:=(memLp_const Wmax).mono' hWm.aestronglyMeasurable
    (ae_of_all _ fun u=>by rw[Real.norm_eq_abs,abs_of_nonneg (hW u).1];exact (hW u).2)
  have hFW:IntegrableOn (fun u=>F u*W u) E:=
    (P.fullForward_norm_memLp G χ hχ hφ Dχ hDχ.le hχB g Eμ 2).integrable_mul hW2
  have hNW:IntegrableOn (fun u=>narrow u*W u) E:=by
    apply Integrable.of_bound (hNmeas.mul hWm).aestronglyMeasurable
      (((∑j∈(Finset.range N).filter (fun j=>K^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤K^(-(b/2))),
          (annularFreqWidth j)^(-ζ))*(Dχ*(∫ξ in Ioc (-2:ℝ) 2,‖g ξ‖)))*Wmax)
    exact ae_of_all _ fun u=>by
      change ‖narrow u*W u‖≤_
      rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (P.broadNarrowSum_nonneg G χ g _ _ _ _ u) (hW u).1)]
      exact mul_le_mul (P.broadNarrowSum_bound G χ hχ hφ Dχ hDχ.le hχB g _ _ _ _ u)
        (hW u).2 (hW u).1 (le_trans (P.broadNarrowSum_nonneg G χ g _ _ _ _ u)
          (P.broadNarrowSum_bound G χ hχ hφ Dχ hDχ.le hχB g _ _ _ _ u))
  have hWint:IntegrableOn (fun u=>W u^2) E:=hW2.integrable_sq
  have hCore(ιColor:ℤ×ℤ):
      ∫u in G.positiveColorUnion (K^2) ιColor,F u*W u≤
        Real.sqrt (A^2*m^(1/3:ℝ)*H)*Real.sqrt (∫u in E,W u^2)
        +(∫u in G.positiveColorUnion (K^2) ιColor,narrow u*W u)+k*Wmax*(1+C*m^2):=by
    let s:=G.positiveColorCell (K^2) ιColor
    obtain ⟨L,err,hL,hErrM,hErr0,hErrInt,hErrS,hErrSum,hPoint⟩:=P.color_broad_decomposition_integrable
      G hE hVol χ dA hχ hφ hA hdA hDA B Dχ K (b/2) ζ hB hDχ hK1 hζ.le hm hχB hSup ιColor g hg N hN
    let S:Finset s:=(L.map AnnularProjectionPiece.label).toFinset
    let U(i:s):Set ℝ:=G.gridCell (K^2) i
    let V(i:s):Set ℝ:=P.cellBroadSet G χ (annularGroupedValue L i) K (b/2) ζ i
    let Q(i:s)(u:ℝ):ℝ:=‖P.fullForward G χ (annularGroupedValue L i) u‖
    have hVU(i:s):V i⊆U i:=inter_subset_left
    have hUE(i:s):U i⊆E:=G.gridCell_subset _ _
    have hVE(i:s):V i⊆E:=(hVU i).trans (hUE i)
    have hUM(i:s):MeasurableSet (U i):=G.gridCell_measurable hE _ _
    have hVM(i:s):MeasurableSet (V i):=P.cellBroadSet_measurable G hE χ Dχ hDχ.le hχ hφ hχB hχSupp _ _ _ _ _
    have hQ(i:s):Measurable (Q i):=(P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const (annularGroupedValue L i)).norm
    have hQ0(i:s)(u:ℝ):0≤Q i u:=norm_nonneg _
    have hZ:∀i∉S,∀u,Q i u=0:=by
      intro i hi u;unfold Q;rw[groupedValue_zero_off L i hi,P.fullForward_zero G χ,norm_zero]
    have hQ2(i:s):MemLp (Q i) 2 (volume.restrict (V i)):=by
      haveI:IsFiniteMeasure (volume.restrict (V i)):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hVol (measure_mono (hVE i)))⟩
      exact P.fullForward_norm_memLp G χ hχ hφ Dχ hDχ.le hχB _ _ _
    have hUW(i:s):MemLp W 2 (volume.restrict (U i)):=hW2.mono_measure (Measure.restrict_mono (hUE i) le_rfl)
    have hVW(i:s):MemLp W 2 (volume.restrict (V i)):=(hUW i).mono_measure (Measure.restrict_mono (hVU i) le_rfl)
    have hQW(i:s):IntegrableOn (fun u=>Q i u*W u) (V i):=(hQ2 i).integrable_mul (hVW i)
    have hMom:=(hLarge K hK χ Dχ hDχ.le hχ hχB hχSupp ιColor L H hH hL).2.2
    have hOff:∀i∉S,∫u in V i,(Q i u)^2=0:=by
      intro i hi;simp_rw[hZ i hi];simp
    have hSumQ:∑i∈S,∫u in V i,(Q i u)^2≤A^2*m^(1/3:ℝ)*H:=by
      have he:(∑'i:s,∫u in V i,(Q i u)^2)=∑i∈S,∫u in V i,(Q i u)^2:=tsum_eq_sum hOff
      exact he.symm.trans_le hMom
    have hWU:=G.positiveColorUnion_integral (K^2) ιColor (by positivity) hE _ hWint
    have hSumW:∑i∈S,∫u in U i,W u^2≤∫u in E,W u^2:=
      (hWU.summable.sum_le_tsum S (fun _ _=>integral_nonneg fun _=>sq_nonneg _)).trans
        (hWU.tsum_eq.le.trans (setIntegral_mono_set hWint (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all _ (G.positiveColorUnion_subset _ _))))
    have hQsum:=annular_weighted_cell_sum S U V hUM hVM hVU Q W hQ hWm hQ0 (fun u=>(hW u).1) hZ hQ2 hUW
      (A^2*m^(1/3:ℝ)*H) (∫u in E,W u^2) (by positivity) (integral_nonneg fun _=>sq_nonneg _) hSumQ hSumW
    have hR:=annular_weighted_receiver U V hUM hVM hVU
      (fun i j hij=>G.gridCell_disjoint (K^2) (by positivity) i j (fun he=>hij (Subtype.ext he)))
      F narrow W Q err (hFW.mono_set (G.positiveColorUnion_subset _ _)) (hNW.mono_set (G.positiveColorUnion_subset _ _))
      hWm (fun u=>(hW u).1) Wmax k hWmax (fun u=>(hW u).2) hk hErrInt hErr0 hQW hErrS hQsum.1 hPoint
    refine hR.trans ?_
    change ((∑'i:s,∫u in V i,Q i u*W u)+(∫u in G.positiveColorUnion (K^2) ιColor,narrow u*W u))+k*Wmax*(∑'i:s,∫u in U i,err i u)≤_
    exact add_le_add (add_le_add_left hQsum.2 _) (mul_le_mul_of_nonneg_left hErrSum (mul_nonneg hk hWmax))
  rw[G.gridColorUnion_integral (K^2) (by positivity) hE hVol _ hFW]
  calc
    _≤∑i∈gridColors,(Real.sqrt (A^2*m^(1/3:ℝ)*H)*Real.sqrt (∫u in E,W u^2)
       +(∫u in G.positiveColorUnion (K^2) i,narrow u*W u)+k*Wmax*(1+C*m^2)):=Finset.sum_le_sum (fun i _=>hCore i)
    _=9*Real.sqrt (A^2*m^(1/3:ℝ)*H)*Real.sqrt (∫u in E,W u^2)+(∫u in E,narrow u*W u)+9*k*Wmax*(1+C*m^2):=by
      rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,gridColors_card,
        ←G.gridColorUnion_integral (K^2) (by positivity) hE hVol _ hNW]
      simp[nsmul_eq_mul];ring
end
end R532.AnnularPhase
