module
public import R532.ActualOtherEdgeLinearity
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def otherEdgeAdjMagnitude (α v:ℝ)(J:Finset ℤ)(T:ℝ→ℝ)(g:ℝ→ℂ)(x:ℝ):ℝ:=
    Real.sqrt (∑j∈J,((2:ℝ)^(-(j:ℝ)*v)*‖otherEdgeAdj α (2^(j:ℝ)) T g x‖)^2)

theorem otherEdgeMagnitude_measurable (α v:ℝ)(J:Finset ℤ)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g):
    Measurable (otherEdgeAdjMagnitude α v J T g):=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _=>
    ((otherEdgeAdj_measurable α _ (by positivity) T hT g hg hI).norm.const_mul _).pow_const 2)

theorem otherEdgeMagnitude_power_integrable {r:ℝ}(hr:2≤r)(α v:ℝ)(J:Finset ℤ)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g):
    Integrable (fun x=>otherEdgeAdjMagnitude α v J T g x^r):=by
  let G:=otherEdgeAdjMagnitude α v J T g
  have hGm:Measurable G:=otherEdgeMagnitude_measurable α v J T hT g hg hI
  have hG(x:ℝ):0≤G x:=Real.sqrt_nonneg _
  have hI2:Integrable (fun x=>G x^2):=by
    have he:∀x,G x^2=∑j∈J,((2:ℝ)^(-(j:ℝ)*v))^2*‖otherEdgeAdj α (2^(j:ℝ)) T g x‖^2:=by
      intro x;unfold G otherEdgeAdjMagnitude
      rw[Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
      simp_rw[mul_pow]
    simp_rw[he]
    exact integrable_finsetSum _ fun j _=>(otherEdgeAdj_two α _ (by positivity) T hT g hg hI).1.const_mul _
  have hBound(j:ℤ):∃B≥0,∀x,‖otherEdgeAdj α ((2:ℝ)^(j:ℝ)) T g x‖≤B:=by
    obtain ⟨B,hB,hBd⟩:=otherEdgeKernel_uniform α ((2:ℝ)^(j:ℝ)) (by positivity)
    refine ⟨B*(∫y,‖g y‖),mul_nonneg hB (integral_nonneg fun _=>norm_nonneg _),?_⟩
    intro x
    unfold otherEdgeAdj
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _≤∫y,B*‖g y‖:=integral_mono_ae (otherEdgeAdj_integrand_integrable α _ (by positivity) T hT g hg hI x).norm
        (hI.norm.const_mul B) (ae_of_all _ fun y=>by dsimp only;rw[norm_mul];exact mul_le_mul_of_nonneg_right (hBd _ _) (norm_nonneg _))
      _=_:=integral_const_mul _ _
  choose B hB hBd using hBound
  let D:=Real.sqrt (∑j∈J,((2:ℝ)^(-(j:ℝ)*v)*B j)^2)
  have hD(x:ℝ):G x≤D:=by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro j hj
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hBd j x) (by positivity)) 2
  apply (hI2.mul_const (D^(r-2))).mono'
  · exact (hGm.pow_const r).aestronglyMeasurable
  · exact ae_of_all _ fun x=>by
      rw[Real.norm_of_nonneg (Real.rpow_nonneg (hG x) _)]
      calc
        _=G x^2*(G x)^(r-2):=by rw[←Real.rpow_two,←Real.rpow_add_of_nonneg (hG x) (by norm_num:0≤(2:ℝ)) (by linarith),add_sub_cancel]
        _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hG x) (hD x) (by linarith)) (sq_nonneg _)

theorem otherEdgeAdj_square_restricted_of_energy {α D:ℝ}(hD:0≤D)(hEnergy:OtherEdgeRestrictedEnergy α D):
    ∀J:Finset ℤ,(∀j∈J,0≤j)→∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→
      ∀g:ℝ→ℂ,Measurable g→Integrable g→∀E:Set ℝ,MeasurableSet E→volume E≠⊤→
      (∀y,‖g y‖≤1)→(∀y∉E,g y=0)→
      (∑j∈J,((2:ℝ)^(-(j:ℝ)/2))*(∫x,‖otherEdgeAdj α (2^(j:ℝ)) T g x‖^2))≤120*D*(volume.real E)^(3/2:ℝ):=by
  intro J hJ T hT hTime g hg hI E hE hEV hB hOff
  have H:=(otherEdgeAdj_square_energy J hJ α T hT g hg hI).trans
    (mul_le_mul_right (otherEdge_restricted_all_times hD hEnergy T hT hTime g hg hI E hE hEV hB hOff) 15)
  rw[show (15:ℝ≥0∞)=ENNReal.ofReal 15 by norm_num,←ENNReal.ofReal_mul (by norm_num)] at H
  have hEq(j:ℤ):(∫⁻x,‖otherEdgeAdj α (2^(j:ℝ)) T g x‖ₑ^(2:ℝ))=
      ENNReal.ofReal (∫x,‖otherEdgeAdj α (2^(j:ℝ)) T g x‖^2):=by
    rw[ofReal_integral_eq_lintegral_ofReal (otherEdgeAdj_two α _ (by positivity) T hT g hg hI).1 (ae_of_all _ fun _=>sq_nonneg _)]
    apply lintegral_congr
    intro x
    rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ)),Real.rpow_two]
  have hLHS:(∑j∈J,ENNReal.ofReal ((2:ℝ)^(-(j:ℝ)/2))*(∫⁻x,‖otherEdgeAdj α (2^(j:ℝ)) T g x‖ₑ^(2:ℝ)))=
      ENNReal.ofReal (∑j∈J,((2:ℝ)^(-(j:ℝ)/2))*(∫x,‖otherEdgeAdj α (2^(j:ℝ)) T g x‖^2)):=by
    rw[ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (by positivity) (integral_nonneg fun _=>sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro j hj
    rw[hEq,ENNReal.ofReal_mul (by positivity)]
  rw[hLHS] at H
  have HH:0≤120*D*(volume.real E)^(3/2:ℝ):=by positivity
  rw[show (15:ℝ)*(8*D*(volume.real E)^(3/2:ℝ))=120*D*(volume.real E)^(3/2:ℝ) by ring] at H
  exact (ENNReal.ofReal_le_ofReal_iff HH).mp H

theorem otherEdgeAdj_rank_actual {α v D:ℝ}(hα:0<α)(hα1:α<1)(hv:1/4<v)(hv1:v<1/2)
    (hD:0≤D)(hEnergy:OtherEdgeRestrictedEnergy α D):
    ∃C≥0,∀J:Finset ℤ,(∀j∈J,0≤j)→∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→
      ∀h:ℝ→ℂ,Measurable h→Integrable h→Integrable (fun x=>‖h x‖^(1/(1-v):ℝ))→
      (∫⁻x,ENNReal.ofReal (otherEdgeAdjMagnitude α v J T h x)^(1/(1-2*v):ℝ))≤
        ENNReal.ofReal C*(∫⁻x,‖h x‖ₑ^(1/(1-v):ℝ))^((1/(1-2*v))/(1/(1-v))):=by
  let r:=1/(1-2*v)
  let q:=1/(1-v)
  have hr:0<r:=one_div_pos.mpr (by linarith)
  have hr2:2≤r:=by unfold r;apply (le_div_iff₀ (by linarith)).mpr;linarith
  have hq:0<q:=one_div_pos.mpr (by linarith)
  obtain ⟨C,hC,hRank⟩:=otherEdge_rank_bound hv hv1
  obtain ⟨B,hB,hSup⟩:=otherEdgeAdj_restricted_sup hα hα1
  let B₁:=Real.sqrt (120*D)
  let C':=C*B^((1-2/r)*r)*B₁^2*(2^q)^(r/q)
  have hC':0≤C':=by dsimp[C'];positivity
  refine ⟨C',hC',?_⟩
  intro J hJ T hT hTime h hh hI hIq
  let K:=fun n:ℕ=>(Finset.Icc (-(n:ℤ)) (n:ℤ)).filter (fun k=>volume (otherEdgeLevel h k)≠0)
  have hK:∀k,volume (otherEdgeLevel h k)≠0→∀ᶠ n in atTop,k∈K n:=by
    intro k hk
    filter_upwards[eventually_ge_atTop k.natAbs] with n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hk⟩
  let g:=fun n=>otherEdgeLevelTruncation h (K n)
  let A:=fun n x=>otherEdgeAdjMagnitude α v J T (g n) x
  have hg(n:ℕ):Measurable (g n):=by
    rw[show g n=(⋃k∈K n,otherEdgeLevel h k).indicator h from funext (otherEdgeLevelTruncation_eq h (K n))]
    exact hh.indicator (MeasurableSet.biUnion (K n).countable_toSet (fun k _=>otherEdgeLevel_measurable hh k))
  have hgI(n:ℕ):Integrable (g n):=hI.norm.mono' (hg n).aestronglyMeasurable (ae_of_all _ (otherEdgeLevelTruncation_norm h (K n)))
  have hBound(n:ℕ):(∫x,(A n x)^r)≤C'*(∫x,‖h x‖^q)^(r/q):=by
    let E:=otherEdgeLevel h
    let M:=fun k=>volume.real (E k)
    let F:=fun (j k:ℤ)=>otherEdgeAdj α ((2:ℝ)^(j:ℝ)) T (otherEdgeLevelPiece h k)
    have hM(k:ℤ)(hk:k∈K n):0<M k:=ENNReal.toReal_pos (Finset.mem_filter.mp hk).2 (otherEdgeLevel_finite hh hI k)
    have hFmem(j:ℤ)(k:ℤ):Measurable (F j k):=otherEdgeAdj_measurable α _ (by positivity) T hT _ (otherEdgeLevelPiece_measurable hh k) (otherEdgeLevelPiece_integrable hh hI k)
    have hFin(j:ℤ)(k:ℤ):Integrable (fun x=>‖F j k x‖^2):=(otherEdgeAdj_two α _ (by positivity) T hT _ (otherEdgeLevelPiece_measurable hh k) (otherEdgeLevelPiece_integrable hh hI k)).1
    have hOff(k:ℤ)(y:ℝ)(hy:y∉E k):otherEdgeLevelPiece h k y=0:=indicator_of_notMem hy _
    have hSup'(j:ℤ)(k:ℤ)(hk:k∈K n)(x:ℝ):‖F j k x‖≤B*(2:ℝ)^((j:ℝ)/2)*(M k)^(1/2:ℝ):=by
      have H:=hSup ((2:ℝ)^(j:ℝ)) (by positivity) T hT (otherEdgeLevelPiece h k) (E k)
        (otherEdgeLevel_measurable hh k) (otherEdgeLevel_finite hh hI k) (hM k hk) (otherEdgeLevelPiece_bound h k) (hOff k) x
      rw[Real.sqrt_eq_rpow,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),mul_one_div,Real.sqrt_eq_rpow] at H
      exact H
    have hEn(k:ℤ)(hk:k∈K n):(∑j∈J,(2:ℝ)^(-(j:ℝ)/2)*(∫x,‖F j k x‖^2))≤B₁^2*(M k)^(3/2:ℝ):=by
      unfold B₁
      rw[Real.sq_sqrt (by positivity)]
      exact otherEdgeAdj_square_restricted_of_energy hD hEnergy J hJ T hT hTime _ (otherEdgeLevelPiece_measurable hh k)
        (otherEdgeLevelPiece_integrable hh hI k) (E k) (otherEdgeLevel_measurable hh k) (otherEdgeLevel_finite hh hI k)
        (otherEdgeLevelPiece_bound h k) (hOff k)
    have H:=hRank J (K n) M F hB (Real.sqrt_nonneg _) hM (fun j hj k hk=>hFmem j k)
      (fun j hj k hk=>hSup' j k hk) (fun j hj k hk=>hFin j k) hEn
    have he:∀x,A n x=Real.sqrt (∑j∈J,((2:ℝ)^(-(j:ℝ)*v)*‖∑k∈K n,((2:ℝ)^(k:ℝ):ℝ)•F j k x‖)^2):=by
      intro x;unfold A otherEdgeAdjMagnitude g
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg (fun z:ℂ=>((2:ℝ)^(-(j:ℝ)*v)*‖z‖)^2)
        (otherEdgeAdj_add_levels α ((2:ℝ)^(j:ℝ)) (by positivity) T hT h hh hI (K n) x)
    simp_rw[he]
    refine H.trans ?_
    change C*B^((1-2/r)*r)*B₁^2*(∑k∈K n,((2:ℝ)^(k:ℝ))^q*volume.real (E k))^(r/q)≤_
    have Hm:=otherEdgeLevel_mass_budget hq h hh hIq (K n)
    have Hm0:0≤∑k∈K n,((2:ℝ)^(k:ℝ))^q*volume.real (E k):=Finset.sum_nonneg fun _ _=>by positivity
    calc
      _≤C*B^((1-2/r)*r)*B₁^2*(2^q*(∫x,‖h x‖^q))^(r/q):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow Hm0 Hm (by positivity)) (by positivity)
      _=_:=by rw[Real.mul_rpow (by positivity) (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _)];unfold C';ring
  have hAm(n:ℕ):Measurable (A n):=otherEdgeMagnitude_measurable α v J T hT _ (hg n) (hgI n)
  have hLim(x:ℝ):Tendsto (fun n=>A n x) atTop (𝓝 (otherEdgeAdjMagnitude α v J T h x)):=by
    unfold A otherEdgeAdjMagnitude g
    apply (Real.continuous_sqrt.tendsto _).comp
    apply tendsto_finsetSum
    intro j hj
    exact ((otherEdgeAdj_truncated_limit α _ (by positivity) T hT h hh hI x K hK).norm.const_mul _).pow 2
  have hLim'(x:ℝ):Tendsto (fun n=>ENNReal.ofReal (A n x)^r) atTop (𝓝 (ENNReal.ofReal (otherEdgeAdjMagnitude α v J T h x)^r)):=
    ((ENNReal.continuous_rpow_const (y:=r)).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp (hLim x))
  have H:=lintegral_liminf_le (μ:=volume) (u:=atTop) (fun n=>(hAm n).ennreal_ofReal.pow_const r)
  simp_rw[fun x=>(hLim' x).liminf_eq] at H
  refine H.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n=>?_))
  have hIn:Integrable (fun x=>(A n x)^r):=otherEdgeMagnitude_power_integrable hr2 α v J T hT _ (hg n) (hgI n)
  have hAq:∀x,0≤A n x:=fun _=>Real.sqrt_nonneg _
  have he:(∫⁻x,ENNReal.ofReal (A n x)^r)=ENNReal.ofReal (∫x,(A n x)^r):=by
    rw[ofReal_integral_eq_lintegral_ofReal hIn (ae_of_all _ fun x=>Real.rpow_nonneg (hAq x) _)]
    apply lintegral_congr;intro x
    rw[ENNReal.ofReal_rpow_of_nonneg (hAq x) hr.le]
  have hqEq:(∫⁻x,‖h x‖ₑ^q)=ENNReal.ofReal (∫x,‖h x‖^q):=by
    rw[ofReal_integral_eq_lintegral_ofReal hIq (ae_of_all _ fun x=>Real.rpow_nonneg (norm_nonneg _) _)]
    apply lintegral_congr;intro x
    rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw[he,hqEq,ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ←ENNReal.ofReal_mul hC']
  exact ENNReal.ofReal_le_ofReal (hBound n)
end
end R532
