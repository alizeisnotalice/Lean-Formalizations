module
public import R532.Gliding.RecurrenceBudget
public import Mathlib.Probability.ProductMeasure

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def glideJitterOffsets (m:ℕ)(n:ℤ):Finset ℤ:=Finset.Icc (n-(m:ℤ)) (n+(m:ℤ))

theorem glideJitterOffsets_card (m:ℕ)(n:ℤ):(glideJitterOffsets m n).card=2*m+1:=by
  have h:=Int.card_Icc_of_le (a:=n-(m:ℤ)) (b:=n+(m:ℤ)) (by omega)
  unfold glideJitterOffsets
  exact_mod_cast (show ((Finset.Icc (n-(m:ℤ)) (n+(m:ℤ))).card:ℤ)=((2*m+1:ℕ):ℤ) by push_cast;omega)

theorem glideJitterOffsets_bound {m:ℕ}{n i:ℤ}(hi:i∈glideJitterOffsets m n):|i-n|≤m:=by
  have h:=Finset.mem_Icc.mp hi
  rw [abs_le]
  omega

def glideGlobalJitterLaw:Measure (ℤ→ℝ):=Measure.infinitePi (fun _=>glideJitterLaw)

instance glideGlobalJitterLaw_probability:IsProbabilityMeasure glideGlobalJitterLaw:=by unfold glideGlobalJitterLaw;infer_instance

theorem glideGlobalJitterLaw_restrict (I:Finset ℤ):
    MeasurePreserving I.restrict glideGlobalJitterLaw (glideJitterProductLaw I):=by
  refine ⟨measurable_restrict I,?_⟩
  exact Measure.infinitePi_map_restrict (fun _:ℤ=>glideJitterLaw)

theorem glideGlobalJitterLaw_ae:∀ᵐ z∂glideGlobalJitterLaw,∀i:ℤ,z i∈glideJitterInterval:=by
  rw [ae_all_iff]
  intro i
  have hMP:MeasurePreserving (fun z:ℤ→ℝ=>z i) glideGlobalJitterLaw glideJitterLaw:=
    ⟨measurable_pi_apply i,Measure.infinitePi_map_eval _ _⟩
  have h:∀ᵐ x∂glideJitterLaw,x∈glideJitterInterval:=by
    have H:=glideJitterProduct_ae (Fin 1)
    have hMP':MeasurePreserving (fun x:ℝ=>fun _:Fin 1=>x) glideJitterLaw (glideJitterProductLaw (Fin 1)):=by
      exact ⟨by fun_prop,(measurePreserving_piUnique (fun _:Fin 1=>glideJitterLaw)).symm.map_eq⟩
    filter_upwards [hMP'.quasiMeasurePreserving.ae H] with x hx
    exact hx 0
  exact hMP.quasiMeasurePreserving.ae h

def glideCellTest (β:ℝ)(m:ℕ)(n:ℤ)(y U:ℝ)(z:ℤ→ℝ):ℝ:=
  glideJitterRandomTest β y (fun i:glideJitterOffsets m n=>i.val-n) U ((glideJitterOffsets m n).restrict z)

def glideCellBad (β:ℝ)(m:ℕ)(n:ℤ)(y:ℝ)(T:Finset ℚ)(U:ℚ→ℝ):Set (ℤ→ℝ):=
  {z|∀t∈T,glideCellTest β m n y (U t) z=0}

theorem glideCellBad_measurable (β:ℝ)(m:ℕ)(n:ℤ)(y:ℝ)(T:Finset ℚ)(U:ℚ→ℝ):
    MeasurableSet (glideCellBad β m n y T U):=by
  have hE:glideCellBad β m n y T U=⋂t:T,{z|glideCellTest β m n y (U t) z=0}:=by
    ext z;simp [glideCellBad]
  rw [hE]
  apply MeasurableSet.iInter
  intro t
  apply (measurableSet_singleton (0:ℝ)).preimage
  unfold glideCellTest
  exact (glideJitterRandomTest_measurable β y _ _).comp (Finset.measurable_restrict _)

theorem glideCell_good_phases {β:ℝ}{m:ℕ}{n:ℤ}{y U:ℝ}{z:ℤ→ℝ}
    (h:glideCellTest β m n y U z≠0):
    ∀i∈glideJitterOffsets m n,3/4<Real.cos (U*|y-((i-n:ℤ):ℝ)-z i| ^(-β)):=by
  intro i hi
  unfold glideCellTest glideJitterRandomTest at h
  have H:glideJitterRealTest β y (i-n) U (z i)≠0:=by
    intro h0
    apply h
    let j:glideJitterOffsets m n:=⟨i,hi⟩
    let f:glideJitterOffsets m n→ℝ:=fun j=>glideJitterRealTest β y (j.val-n) U (z j.val)
    have hj:f j=0:=h0
    change (∏j,f j)=0
    exact Finset.prod_eq_zero (s:=Finset.univ) (f:=f) (i:=j) (Finset.mem_univ j) hj
  have hp:0<glideJitterRealTest β y (i-n) U (z i):=
    lt_of_le_of_ne (glideJitterRealTest_bounds β y (i-n) U (z i)).1 (Ne.symm H)
  exact glideRecurrenceTest_support hp

theorem glideCellBad_bound {β G:ℝ}(hβ:0<β)(hG:0<G){m:ℕ}(hm:0<m)
    (n:ℤ){y:ℝ}(hy:y∈Set.Icc (1/4:ℝ) (3/4))
    (T:Finset ℚ)(hT:0<T.card)(U:ℚ→ℝ)
    (hGap₁:∀t∈T,∀k∈glideTimeFreqs m,k≠0→G≤ |(k:ℝ)*U t|)
    (hGap₂:∀t∈T,∀q∈T,t≠q→∀k∈glideTimeFreqs m,∀j∈glideTimeFreqs m,(k,j)≠(0,0)→G≤ |(k:ℝ)*U t+(j:ℝ)*U q|)
    (hs:glideOneError β G m≤glideRecurrenceMean)
    (hSmall:(2*(m:ℝ)+1)*glideOneError β G m/glideRecurrenceMean<1):
    let L:=2*m+1
    let q:=glideRecurrenceMean
    let x:ℝ:=(L:ℝ)*glideOneError β G m/q
    let z:ℝ:=(L:ℝ)*glidePairError β G m/q^2
    (glideGlobalJitterLaw (glideCellBad β m n y T U)).toReal ≤
       Real.exp x/((T.card:ℝ)*q^L*(1-x)^2)+Real.exp z/(1-x)^2-1:=by
  dsimp only
  let I:=glideJitterOffsets m n
  have hIc:Fintype.card I=2*m+1:=by rw [Fintype.card_coe,glideJitterOffsets_card]
  have hTc:Fintype.card T=T.card:=Fintype.card_coe T
  have hSmall':(Fintype.card I:ℝ)*glideOneError β G m/glideRecurrenceMean<1:=by
    rw [hIc];push_cast;exact hSmall
  have H:=glideJitter_success_bound (ι:=I) (J:=T) hβ hG hy hm
    (fun i=>i.val-n) (fun i=>glideJitterOffsets_bound i.2) (fun t=>U t.val)
    (by rwa [hTc]) (fun t=>hGap₁ t t.2)
    (fun t q hne=>hGap₂ t t.2 q q.2 (fun h=>hne (Subtype.ext h))) hs hSmall'
  dsimp only at H
  rw [hIc,hTc] at H
  let E:Set (I→ℝ):={a|∀j:T,glideJitterRandomTest β y (fun i:I=>i.val-n) (U j.val) a=0}
  have hEM:MeasurableSet E:=by
    have hE:E=⋂j:T,{a|glideJitterRandomTest β y (fun i:I=>i.val-n) (U j.val) a=0}:=by ext a;simp [E]
    rw [hE];exact MeasurableSet.iInter (fun j=>(measurableSet_singleton (0:ℝ)).preimage (glideJitterRandomTest_measurable β y _ _))
  have hPre:I.restrict ⁻¹' E=glideCellBad β m n y T U:=by
    ext a;simp [E,glideCellBad,glideCellTest,I]
  have hMP:=glideGlobalJitterLaw_restrict I
  rw [← hPre, hMP.measure_preimage hEM.nullMeasurableSet]
  exact H

/-- The literal uniform probabilistic recurrence at the original scales:
the same finite family of positive rational times works for every cell
and every y in its central half, with failure probability o(1). -/
theorem glide_original_recurrence {α a:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a):
    ∃c:ℝ,0<c ∧ c≤1 ∧ ∀ε>0,∀ᶠ N:ℝ in atTop,
      ∃T:Finset ℚ,T.card=glideRecurrenceH α N ∧ (∀t∈T,(t:ℝ)∈Ioo a (2*a)) ∧
        ∀n:ℤ,∀y∈Set.Icc (1/4:ℝ) (3/4),
          (glideGlobalJitterLaw (glideCellBad (α/(1-α)) (glideRecurrenceM c N) n y T
            (fun t=>glideRecurrenceU α N t))).toReal≤ε:=by
  obtain ⟨c,hc,hc₁,hPow⟩:=glideRecurrence_mean_power hα
  refine ⟨c,hc,hc₁,?_⟩
  intro ε hε
  let β:=α/(1-α)
  have hβ:0<β:=by unfold β;positivity
  have hM:=glideRecurrenceM_tends hc
  have hH:=glideRecurrenceH_tends hα
  obtain ⟨hx,hz⟩:=glideRecurrence_error_tends hα hβ hc hc₁
  have hBud:=glideRecurrence_budget hα hβ hc hc₁ hPow
  dsimp only at hBud
  filter_upwards [glideTime_original_scale hα hα₁ ha hc hc₁,hM.eventually_ge_atTop 1,
    hH.eventually_ge_atTop 2,hx.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)),
    hBud.eventually (eventually_lt_nhds hε),eventually_gt_atTop (0:ℝ)] with N hTimes hm hH hSmall hBud hN
  obtain ⟨T,hTc,hTi,hGap⟩:=hTimes
  change T.card=glideRecurrenceH α N at hTc
  let m:=glideRecurrenceM c N
  let G:=N^(α/2)
  let U:=fun t:ℚ=>glideRecurrenceU α N t
  have hG:0<G:=Real.rpow_pos_of_pos hN _
  have hT:0<T.card:=by rw [hTc];omega
  have hG₂:∀t∈T,∀q∈T,t≠q→∀k∈glideTimeFreqs m,∀j∈glideTimeFreqs m,(k,j)≠(0,0)→G≤ |(k:ℝ)*U t+(j:ℝ)*U q|:=
    fun t ht q hq hne k hk j hj hNZ=>(hGap t ht q hq hne k hk j hj hNZ).le
  have hT₂:1<T.card:=by rw [hTc];omega
  have hG₁:∀t∈T,∀k∈glideTimeFreqs m,k≠0→G≤ |(k:ℝ)*U t|:=by
    intro t ht k hk hNZ
    have hne:(T.erase t).Nonempty:=by rw [← Finset.card_pos,Finset.card_erase_of_mem ht];omega
    obtain ⟨q,hq⟩:=hne
    have hZero:(0:ℤ)∈glideTimeFreqs m:=by simp [glideTimeFreqs,Finset.mem_Icc]
    have H:=hG₂ t ht q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm k hk 0 hZero (by simp [hNZ])
    simpa only [Int.cast_zero,zero_mul,add_zero] using H
  have hs:glideOneError β G m≤glideRecurrenceMean:=by
    have hq:=glideRecurrenceMean_pos
    have hE:0≤glideOneError β G m:=glideOneError_nonneg hβ hG _
    have hL:1≤(glideRecurrenceL c N:ℝ):=by unfold glideRecurrenceL;push_cast;linarith [show 0≤(glideRecurrenceM c N:ℝ) by positivity]
    have H:((glideRecurrenceL c N:ℝ)*glideOneError β G m)<glideRecurrenceMean:=by
      simpa only [one_mul] using (div_lt_iff₀ hq).mp hSmall
    exact (le_mul_of_one_le_left hE hL).trans H.le
  refine ⟨T,hTc,hTi,?_⟩
  intro n y hy
  have hS:(2*(m:ℝ)+1)*glideOneError β G m/glideRecurrenceMean<1:=by
    simpa only [glideRecurrenceL,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hSmall
  have H:=glideCellBad_bound hβ hG (show 0<m from Nat.zero_lt_of_lt hm) n hy T hT U hG₁ hG₂ hs hS
  dsimp only at H
  rw [hTc] at H
  exact H.trans hBud.le

end
end R532
