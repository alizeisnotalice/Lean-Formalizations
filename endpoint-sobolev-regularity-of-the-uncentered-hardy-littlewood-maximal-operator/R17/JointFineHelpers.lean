module

public import R17.WhitneyDeepBall
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import R17.ActualWeakGradient
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! ## R17.ActualWhitneyStrictGap -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

lemma exceptional_distance_bound {O:Set (X d)}(hO:IsOpen O){R:ℝ}(hR:0<R)
    (hvol:volume O<volume (ball (0:X d) R)):
    Oᶜ.Nonempty ∧ ∀x∈O,0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R:=by
  have hn:Oᶜ.Nonempty:=by
    by_contra h
    have he:Oᶜ=∅:=not_nonempty_iff_eq_empty.mp h
    have hOeq:O=univ:=by rw [←compl_compl O,he,compl_empty]
    exact (not_le_of_gt hvol) (measure_mono (by rw [hOeq];exact subset_univ _))
  refine ⟨hn,?_⟩
  intro x hx
  refine ⟨(hO.isClosed_compl.notMem_iff_infDist_pos hn).mp (by simpa using hx),?_⟩
  apply le_of_not_gt
  intro h
  have hB:ball x R⊆O:=by
    intro y hy
    by_contra hy'
    have hh:infDist x Oᶜ ≤ dist x y:=infDist_le_dist_of_mem hy'
    have hy'':dist y x<R:=hy
    rw [dist_comm x y] at hh
    linarith
  have hVol:volume (ball x R)=volume (ball (0:X d) R):=by rw [volume_ball_scale x hR,volume_ball_scale (0:X d) hR]
  exact (not_le_of_gt hvol) (hVol.symm.trans_le (measure_mono hB))

lemma exceptional_deep_distance {O:Set (X d)}(hn:Oᶜ.Nonempty)(x:X d){r:ℝ}
    (hB:ball x r⊆O):r≤ infDist x Oᶜ:=by
  apply (le_infDist hn).mpr
  intro y hy
  by_contra h
  have hh:y∈ball x r:=by
    rw [mem_ball,dist_comm]
    exact lt_of_not_ge h
  exact hy (hB hh)

/-- Exact strict-gap local concentration estimate for a single datum:
if the maximal value exceeds the local reference level uniformly on a
cube, then output variation on the true small-radius-dominance set
is paid by input variation inside the genuine weak-max exceptional
set in the triple cube. The only premise not proved here is the
separate actual maximizing-sample differential/selection theorem. -/
theorem actual_whitney_strict_gap_charge (hd:2≤ d)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃C:ℝ,0<C ∧ ∃ L:ℝ,0<L ∧
    ∀α:ℝ,a≤α→α≤ A→∀g:X d→ℝ,Integrable g volume→(∀x,0≤ g x)→
    ∀G:PolarGradient univ g,∀H:X d→X d,Measurable H→
    ∀U:PolarGradient univ (actualMaxReal α g),LocallyIntegrable (actualMaxReal α g) volume→
    (∀E:Set (X d),MeasurableSet E→U.mass E=∫⁻x in E,ENNReal.ofReal ‖H x‖)→
    ActualTailMaximizerData α g H→∀c:X d,∀R:ℝ,0<R→
    ∀t:ℝ,0<t→(1+A)*t≤ R→∀m ε:ℝ,0<ε→
    (∀x∈openCube c R,m+2*ε<actualMaxReal α g x)→
    volume (whitneyExceptional g c R m ε L A)<volume (ball (0:X d) R)→
    U.mass ((openCube c R)∩{x|largeMax α t g x<actualMaxReal α g x})≤
      ENNReal.ofReal C*G.mass ((whitneyExceptional g c R m ε L A)∩openCube c (3*R)):=by
  obtain ⟨C,hC,HC⟩:=actual_whitney_contact_charge hd a A ha hA
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hAp:0<A:=ha.trans_le hA
  have hAp0:0≤ A:=hAp.le
  let L:=32*(d:ℝ)*(1+A)
  have hL:0<L:=by unfold L;positivity
  refine ⟨C,hC,L,hL,?_⟩
  intro α hα hαA g hg hN G H hHm U hUloc hUden hSel c R hR t ht htr m ε hε hGap hvol
  let u:=actualMaxReal α g
  let O:=whitneyExceptional g c R m ε L A
  let Q:=openCube c R
  let E:Set (X d):=Q∩{x|largeMax α t g x<u x}
  let E1:Set (X d):=E∩{x|H x≠0}
  let E2:Set (X d):=E1∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}
  have hα0:0≤α:=ha.le.trans hα
  have hO:IsOpen O:=whitneyExceptional_open g c R m ε L A
  obtain ⟨hOne,hDist⟩:=exceptional_distance_bound hO hR hvol
  have hu:Measurable u:=(posMax_measurable hα0 _).ennreal_toReal
  have hLarge:Measurable (largeMax α t g):=(largeMax_lipschitz ht hα0 hg G).continuous.measurable
  have hE:MeasurableSet E:=(openCube_measurable c R).inter (measurableSet_lt hLarge hu)
  have hE1:MeasurableSet E1:=hE.inter ((measurableSet_eq_fun hHm measurable_const).compl)
  have hE2:MeasurableSet E2:=hE1.inter ((measurableSet_lt measurable_const (continuous_infDist_pt _).measurable).inter
    (measurableSet_le (continuous_infDist_pt _).measurable measurable_const))
  have hUac:U.mass≪volume:=by
    intro S hS
    let T:=toMeasurable volume S
    have hT:MeasurableSet T:=measurableSet_toMeasurable _ _
    have hT0:volume T=0:=by rw [measure_toMeasurable,hS]
    apply measure_mono_null (subset_toMeasurable _ _)
    rw [hUden T hT,Measure.restrict_eq_zero.mpr hT0,lintegral_zero_measure]
  have hEq:U.mass E=U.mass E1:=by
    have hZero:U.mass (E\E1)=0:=by
      rw [hUden _ (hE.diff hE1)]
      have hZ:∀ᵐx ∂(volume:Measure (X d)).restrict (E\E1),ENNReal.ofReal ‖H x‖=0:=by
        filter_upwards [ae_restrict_mem (μ:=volume) (hE.diff hE1)] with x hx
        have he:H x=0:=by
          by_cases h:H x=0
          · exact h
          · exact (hx.2 ⟨hx.1,h⟩).elim
        simp [he]
      rw [lintegral_congr_ae hZ,lintegral_zero]
    have he:E=ᵐ[U.mass]E1:=by
      have hh:∀ᵐ x ∂U.mass,x∉E\E1:=by
        rw [ae_iff]
        change U.mass {x | ¬ ¬ x ∈ E\E1} = 0
        simpa only [not_not,Set.setOf_mem_eq] using hZero
      filter_upwards [hh] with x hx
      change x∈E↔x∈E1
      exact ⟨fun h=>by_contra (fun hn=>hx ⟨h,hn⟩),fun h=>h.1⟩
    exact measure_congr he
  have hFin:∀ᵐx ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    apertureMax_ae_finite (by omega) hα0 _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  have hDeep:∀ᵐx ∂volume, x∈E1→∃rr:ℝ,0<rr∧rr≤ t∧∃z:X d,‖z‖≤1∧
      ballAvg g (x+(α*rr) • z) rr=u x ∧ L*rr≤ infDist x Oᶜ ∧ x∈O:=by
    filter_upwards [hSel] with x hs hx
    obtain hz|⟨rr,hrr,z,hz,hMax,hOpt,q,hDiff⟩:=hs
    · exact (hx.2 hz).elim
    have hSmall:rr≤ t:=by
      apply le_of_not_gt
      intro h
      have hNorm:‖(α*rr) • z‖≤α*rr:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (mul_one _)
      have HH:=largeMax_ge_avg ht hg x ((α*rr) • z) h.le hNorm
      rw [hMax] at HH
      exact (not_lt_of_ge HH) hx.1.2
    have HGap:m+ε<ballAvg g (x+(α*rr) • z) rr:=by rw [hMax];linarith [hGap x hx.1.1]
    have hB:=actual_whitney_deep_ball hg.locallyIntegrable c x z hR hrr hSmall htr hε hL hα0 hαA hx.1.1 hz HGap
    have hxO:x∈O:=hB (mem_ball_self (mul_pos hL hrr))
    exact ⟨rr,hrr,hSmall,z,hz,hMax,exceptional_deep_distance hOne x hB,hxO⟩
  have hEq2:U.mass E1=U.mass E2:=by
    have he:E1=ᵐ[(volume:Measure (X d))]E2:=by
      filter_upwards [hDeep] with x hx
      change x∈E1↔x∈E2
      constructor
      · intro hx1
        obtain ⟨rr,hrr,hrrt,z,hz,hMax,hDepth,hOx⟩:=hx hx1
        exact ⟨hx1,(hDist x hOx)⟩
      · exact fun h=>h.1
    exact measure_congr (hUac.ae_le he)
  have hSub:E2⊆closedCube c R∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}:=by
    intro x hx
    exact ⟨openCube_subset_closedCube c R hx.1.1.1,hx.2⟩
  have hContact(k:ℕ):∀ᵐx ∂(volume:Measure (X d)).restrict (E2∩whitneyLayer O (closedCube c R) R k),
      actualMaxReal α g x=signedBand (Ioc 0 (whitneyBandRadius d A R k)) α g x:=by
    filter_upwards [ae_restrict_of_ae hDeep,ae_restrict_of_ae hFin,
      ae_restrict_mem (μ:=volume) (hE2.inter (whitneyLayer_compact (O:=O) (closedCube_isCompact c hR.le) R k).measurableSet)] with x hD hF hx
    obtain ⟨rr,hrr,hrrt,z,hz,hMax,hDepth,hOx⟩:=hD hx.1.1
    have hp:0<whitneyBandRadius d A R k:=by
      unfold whitneyBandRadius whitneyMeshRadius
      have h:=whitneyRadius_pos hR k
      positivity
    have hr:rr≤ whitneyBandRadius d A R k:=by
      have hh:rr≤ whitneyRadius R k/L:=(le_div_iff₀ hL).mpr ((mul_comm rr L).le.trans (hDepth.trans hx.2.2.2))
      have he:whitneyRadius R k/L=whitneyBandRadius d A R k:=by unfold L whitneyBandRadius whitneyMeshRadius;field_simp <;> ring
      exact hh.trans_eq he
    exact (actual_max_smallBand_contact hg hN hα0 hp hrr hr x z hz hF hMax).symm
  change U.mass E≤ _
  rw [hEq,hEq2]
  exact HC α hα hαA g hg G U hUloc hUac O E2 hO hE2 c R hR hSub hContact


theorem actual_whitney_strict_gap_charge_ae (hd:2≤ d)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃C:ℝ,0<C ∧ ∃ L:ℝ,0<L ∧
    ∀α:ℝ,a≤α→α≤ A→∀g:X d→ℝ,Integrable g volume→(∀x,0≤ g x)→
    ∀G:PolarGradient univ g,∀H:X d→X d,Measurable H→
    ∀U:PolarGradient univ (actualMaxReal α g),LocallyIntegrable (actualMaxReal α g) volume→
    (∀E:Set (X d),MeasurableSet E→U.mass E=∫⁻x in E,ENNReal.ofReal ‖H x‖)→
    ActualTailMaximizerData α g H→∀c:X d,∀R:ℝ,0<R→
    ∀t:ℝ,0<t→(1+A)*t≤ R→∀m ε:ℝ,0<ε→
    (∀ᵐx ∂(volume:Measure (X d)),x∈openCube c R→m+2*ε<actualMaxReal α g x)→
    volume (whitneyExceptional g c R m ε L A)<volume (ball (0:X d) R)→
    U.mass ((openCube c R)∩{x|largeMax α t g x<actualMaxReal α g x})≤
      ENNReal.ofReal C*G.mass ((whitneyExceptional g c R m ε L A)∩openCube c (3*R)):=by
  obtain ⟨C,hC,HC⟩:=actual_whitney_contact_charge hd a A ha hA
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hAp:0<A:=ha.trans_le hA
  have hAp0:0≤ A:=hAp.le
  let L:=32*(d:ℝ)*(1+A)
  have hL:0<L:=by unfold L;positivity
  refine ⟨C,hC,L,hL,?_⟩
  intro α hα hαA g hg hN G H hHm U hUloc hUden hSel c R hR t ht htr m ε hε hGap hvol
  let u:=actualMaxReal α g
  let O:=whitneyExceptional g c R m ε L A
  let Q:=openCube c R
  let E:Set (X d):=Q∩{x|largeMax α t g x<u x}
  let E1:Set (X d):=E∩{x|H x≠0}
  let E2:Set (X d):=E1∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}
  have hα0:0≤α:=ha.le.trans hα
  have hO:IsOpen O:=whitneyExceptional_open g c R m ε L A
  obtain ⟨hOne,hDist⟩:=exceptional_distance_bound hO hR hvol
  have hu:Measurable u:=(posMax_measurable hα0 _).ennreal_toReal
  have hLarge:Measurable (largeMax α t g):=(largeMax_lipschitz ht hα0 hg G).continuous.measurable
  have hE:MeasurableSet E:=(openCube_measurable c R).inter (measurableSet_lt hLarge hu)
  have hE1:MeasurableSet E1:=hE.inter ((measurableSet_eq_fun hHm measurable_const).compl)
  have hE2:MeasurableSet E2:=hE1.inter ((measurableSet_lt measurable_const (continuous_infDist_pt _).measurable).inter
    (measurableSet_le (continuous_infDist_pt _).measurable measurable_const))
  have hUac:U.mass≪volume:=by
    intro S hS
    let T:=toMeasurable volume S
    have hT:MeasurableSet T:=measurableSet_toMeasurable _ _
    have hT0:volume T=0:=by rw [measure_toMeasurable,hS]
    apply measure_mono_null (subset_toMeasurable _ _)
    rw [hUden T hT,Measure.restrict_eq_zero.mpr hT0,lintegral_zero_measure]
  have hEq:U.mass E=U.mass E1:=by
    have hZero:U.mass (E\E1)=0:=by
      rw [hUden _ (hE.diff hE1)]
      have hZ:∀ᵐx ∂(volume:Measure (X d)).restrict (E\E1),ENNReal.ofReal ‖H x‖=0:=by
        filter_upwards [ae_restrict_mem (μ:=volume) (hE.diff hE1)] with x hx
        have he:H x=0:=by
          by_cases h:H x=0
          · exact h
          · exact (hx.2 ⟨hx.1,h⟩).elim
        simp [he]
      rw [lintegral_congr_ae hZ,lintegral_zero]
    have he:E=ᵐ[U.mass]E1:=by
      have hh:∀ᵐ x ∂U.mass,x∉E\E1:=by
        rw [ae_iff]
        change U.mass {x | ¬ ¬ x ∈ E\E1} = 0
        simpa only [not_not,Set.setOf_mem_eq] using hZero
      filter_upwards [hh] with x hx
      change x∈E↔x∈E1
      exact ⟨fun h=>by_contra (fun hn=>hx ⟨h,hn⟩),fun h=>h.1⟩
    exact measure_congr he
  have hFin:∀ᵐx ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    apertureMax_ae_finite (by omega) hα0 _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  have hDeep:∀ᵐx ∂volume, x∈E1→∃rr:ℝ,0<rr∧rr≤ t∧∃z:X d,‖z‖≤1∧
      ballAvg g (x+(α*rr) • z) rr=u x ∧ L*rr≤ infDist x Oᶜ ∧ x∈O:=by
    filter_upwards [hSel,hGap] with x hs hGapp hx
    obtain hz|⟨rr,hrr,z,hz,hMax,hOpt,q,hDiff⟩:=hs
    · exact (hx.2 hz).elim
    have hSmall:rr≤ t:=by
      apply le_of_not_gt
      intro h
      have hNorm:‖(α*rr) • z‖≤α*rr:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (mul_one _)
      have HH:=largeMax_ge_avg ht hg x ((α*rr) • z) h.le hNorm
      rw [hMax] at HH
      exact (not_lt_of_ge HH) hx.1.2
    have HGap:m+ε<ballAvg g (x+(α*rr) • z) rr:=by rw [hMax];linarith [hGapp hx.1.1]
    have hB:=actual_whitney_deep_ball hg.locallyIntegrable c x z hR hrr hSmall htr hε hL hα0 hαA hx.1.1 hz HGap
    have hxO:x∈O:=hB (mem_ball_self (mul_pos hL hrr))
    exact ⟨rr,hrr,hSmall,z,hz,hMax,exceptional_deep_distance hOne x hB,hxO⟩
  have hEq2:U.mass E1=U.mass E2:=by
    have he:E1=ᵐ[(volume:Measure (X d))]E2:=by
      filter_upwards [hDeep] with x hx
      change x∈E1↔x∈E2
      constructor
      · intro hx1
        obtain ⟨rr,hrr,hrrt,z,hz,hMax,hDepth,hOx⟩:=hx hx1
        exact ⟨hx1,(hDist x hOx)⟩
      · exact fun h=>h.1
    exact measure_congr (hUac.ae_le he)
  have hSub:E2⊆closedCube c R∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}:=by
    intro x hx
    exact ⟨openCube_subset_closedCube c R hx.1.1.1,hx.2⟩
  have hContact(k:ℕ):∀ᵐx ∂(volume:Measure (X d)).restrict (E2∩whitneyLayer O (closedCube c R) R k),
      actualMaxReal α g x=signedBand (Ioc 0 (whitneyBandRadius d A R k)) α g x:=by
    filter_upwards [ae_restrict_of_ae hDeep,ae_restrict_of_ae hFin,
      ae_restrict_mem (μ:=volume) (hE2.inter (whitneyLayer_compact (O:=O) (closedCube_isCompact c hR.le) R k).measurableSet)] with x hD hF hx
    obtain ⟨rr,hrr,hrrt,z,hz,hMax,hDepth,hOx⟩:=hD hx.1.1
    have hp:0<whitneyBandRadius d A R k:=by
      unfold whitneyBandRadius whitneyMeshRadius
      have h:=whitneyRadius_pos hR k
      positivity
    have hr:rr≤ whitneyBandRadius d A R k:=by
      have hh:rr≤ whitneyRadius R k/L:=(le_div_iff₀ hL).mpr ((mul_comm rr L).le.trans (hDepth.trans hx.2.2.2))
      have he:whitneyRadius R k/L=whitneyBandRadius d A R k:=by unfold L whitneyBandRadius whitneyMeshRadius;field_simp <;> ring
      exact hh.trans_eq he
    exact (actual_max_smallBand_contact hg hN hα0 hp hrr hr x z hz hF hMax).symm
  change U.mass E≤ _
  rw [hEq,hEq2]
  exact HC α hα hαA g hg G U hUloc hUac O E2 hO hE2 c R hR hSub hContact

end
end R17

end

/-! ## R17.DeterministicConcentration -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Deterministic concentration exclusion, with no auxiliary weak-* limit.
Uniform eventual compact bounds by a finite Lebesgue-a.c. measure and
arbitrarily fine small eventual ball bounds at almost every point for
that measure imply vanishing on each compact. The proof uses actual
Besicovitch disjoint closed balls, Lebesgue-null boundaries, compact
inner regularity and a finite open subcover. -/
theorem deterministic_local_concentration (μ:Measure (X d))[IsFiniteMeasure μ]
    (hμ:μ≪volume)(ν:ℕ→Measure (X d)){C:ℝ}(hC:0≤ C)
    (hCompact:∀K:Set (X d),IsCompact K→∀η:ℝ,0<η→
      ∀ᶠn:ℕ in atTop,ν n K≤ ENNReal.ofReal C*μ K+ENNReal.ofReal η)
    (hFine:∀ᵐ x ∂μ,∀ε:ℝ,0<ε→∀δ:ℝ,0<δ→∃r:ℝ,0<r∧r<δ∧
      ∀ᶠn:ℕ in atTop,ν n (closedBall x r)≤ ENNReal.ofReal ε*volume (closedBall x r)):
    ∀K:Set (X d),IsCompact K→Tendsto (fun n=>ν n K) atTop (𝓝 0):=by
  intro K hK
  obtain ⟨R,hR⟩:∃R:ℝ,K⊆closedBall 0 R:=(Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  let W:=closedBall (0:X d) (R+1)
  have hW:volume W≠⊤:=measure_closedBall_lt_top.ne
  have hEvent:∀ε:ℝ,0<ε→∀ᶠn:ℕ in atTop,ν n K≤ ENNReal.ofReal ε:=by
    intro ε hε
    let η:=ε/(4*(C+1))
    let ζ:=ε/(4*((volume W).toReal+1))
    have hC1:0<C+1:=by linarith
    have hη:0<η:=by unfold η;positivity
    have hζ:0<ζ:=by unfold ζ;positivity
    let S:Set (X d):=K∩{x|∀δ:ℝ,0<δ→∃r:ℝ,0<r∧r<δ∧
      ∀ᶠn:ℕ in atTop,ν n (closedBall x r)≤ ENNReal.ofReal ζ*volume (closedBall x r)}
    have hS:μ (K\S)=0:=by
      have H:∀ᵐ x ∂μ,x∉K\S:=by
        filter_upwards [hFine] with x hx
        intro h
        exact h.2 ⟨h.1,hx ζ hζ⟩
      rwa [ae_iff,show {x|¬x∉K\S}=K\S by ext x;simp] at H
    let f:=fun x:X d=>{r:ℝ|∀ᶠn:ℕ in atTop,ν n (closedBall x r)≤ ENNReal.ofReal ζ*volume (closedBall x r)}
    have hf:∀x∈S,∀δ>0,(f x∩Ioo 0 δ).Nonempty:=by
      intro x hx δ hδ
      obtain ⟨r,hr,hr',hrr⟩:=hx.2 δ hδ
      exact ⟨r,hrr,hr,hr'⟩
    obtain ⟨T,r,hTc,hTS,hr,hCov,hDisj⟩:=
      Besicovitch.exists_disjoint_closedBall_covering_ae μ f S hf (fun _=>1) (by intro;norm_num)
    let O:=⋃x∈T,ball x (r x)
    have hO:IsOpen O:=isOpen_biUnion (fun _ _=>isOpen_ball)
    have hBound(x:X d)(hx:x∈T):closedBall x (r x)⊆W:=by
      intro y hy
      have hX:‖x‖≤ R:=by simpa using hR ((hTS hx).1)
      have hY:dist y x≤ r x:=hy
      have hRy:r x<1:=(hr x hx).2.2
      change dist y 0≤ R+1
      have H:=dist_triangle y x 0
      simp only [dist_zero_right] at H ⊢
      linarith
    have hBoundary(x:X d):μ (closedBall x (r x)\ball x (r x))=0:=by
      apply hμ
      have H:=Measure.addHaar_closedBall_eq_addHaar_ball (volume:Measure (X d)) x (r x)
      rw [measure_diff ball_subset_closedBall measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,H,tsub_self]
    have hDiff:μ ((⋃x∈T,closedBall x (r x))\O)=0:=by
      apply measure_mono_null (show (⋃x∈T,closedBall x (r x))\O⊆⋃x∈T,(closedBall x (r x)\ball x (r x)) from by
        intro y hy
        obtain ⟨x,hx⟩:=mem_iUnion.mp hy.1
        obtain ⟨hxT,hxy⟩:=mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxT,hxy,fun H=>hy.2 (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxT,H⟩⟩)⟩⟩)
      exact (measure_biUnion_null_iff hTc).mpr (fun x _=>hBoundary x)
    have hKO:μ (K\O)=0:=by
      apply measure_mono_null (show K\O⊆(K\S)∪(S\⋃x∈T,closedBall x (r x))∪((⋃x∈T,closedBall x (r x))\O) from by
        intro x hx
        by_cases hxs:x∈S
        · by_cases hxT:x∈⋃x∈T,closedBall x (r x)
          · exact Or.inr ⟨hxT,hx.2⟩
          · exact Or.inl (Or.inr ⟨hxs,hxT⟩)
        · exact Or.inl (Or.inl ⟨hx.1,hxs⟩))
      exact measure_union_null (measure_union_null hS hCov) hDiff
    obtain ⟨K',hK's,hK',hK'diff⟩:=(hK.measurableSet.inter hO.measurableSet).exists_isCompact_diff_lt
      (μ:=μ) (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hη)
    have hK'O:K'⊆⋃x:T,ball (x:X d) (r x):=by
      intro x hx
      obtain ⟨z,hz⟩:=mem_iUnion.mp (hK's hx).2
      obtain ⟨hzT,hzx⟩:=mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨⟨z,hzT⟩,hzx⟩
    obtain ⟨P,hP⟩:=hK'.elim_finite_subcover (fun x:T=>ball (x:X d) (r x)) (fun _=>isOpen_ball) hK'O
    let V:Set (X d):=⋃x∈P,ball (x:X d) (r x)
    let M:=K\V
    have hV:IsOpen V:=isOpen_biUnion (fun _ _=>isOpen_ball)
    have hM:IsCompact M:=hK.diff hV
    have hMμ:μ M≤ ENNReal.ofReal η:=by
      have hSub:M⊆(K\O)∪((K∩O)\K'):=by
        intro x hx
        by_cases hox:x∈O
        · exact Or.inr ⟨⟨hx.1,hox⟩,fun h=>hx.2 (hP h)⟩
        · exact Or.inl ⟨hx.1,hox⟩
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans (by rw [hKO,zero_add];exact hK'diff.le))
    have hPmass(n:ℕ):ν n K≤ν n M+∑x∈P,ν n (closedBall (x:X d) (r x)):=by
      have hSub:K⊆M∪⋃x∈P,closedBall (x:X d) (r x):=by
        intro y hy
        by_cases hyV:y∈V
        · obtain ⟨x,hx⟩:=mem_iUnion.mp hyV
          obtain ⟨hxP,hyx⟩:=mem_iUnion.mp hx
          exact Or.inr (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxP,ball_subset_closedBall hyx⟩⟩)
        · exact Or.inl ⟨hy,hyV⟩
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans
        (add_le_add_right (measure_biUnion_finset_le _ _) _))
    have hVol:∑x∈P,volume (closedBall (x:X d) (r x))≤ volume W:=by
      rw [←measure_biUnion_finset (show (↑P:Set T).PairwiseDisjoint (fun x=>closedBall (x:X d) (r x)) from by
        intro x hx y hy hne
        exact hDisj x.2 y.2 (fun he=>hne (Subtype.ext he))) (fun _ _=>measurableSet_closedBall)]
      apply measure_mono
      intro y hy
      obtain ⟨x,hx⟩:=mem_iUnion.mp hy
      obtain ⟨_,hyx⟩:=mem_iUnion.mp hx
      exact hBound x x.2 hyx
    have hEvt:∀ᶠ n:ℕ in atTop,∀x∈P,ν n (closedBall (x:X d) (r x))≤ ENNReal.ofReal ζ*volume (closedBall (x:X d) (r x)):=
      ((Filter.eventually_all_finset P).mpr fun x _=>(hr x x.2).1)
    filter_upwards [hCompact M hM (ε/4) (by positivity),hEvt] with n hn hnP
    calc
      _≤ν n M+∑x∈P,ν n (closedBall (x:X d) (r x)):=hPmass n
      _≤(ENNReal.ofReal C*μ M+ENNReal.ofReal (ε/4))+
        ∑x∈P,ENNReal.ofReal ζ*volume (closedBall (x:X d) (r x)):=add_le_add hn (Finset.sum_le_sum hnP)
      _≤(ENNReal.ofReal C*ENNReal.ofReal η+ENNReal.ofReal (ε/4))+ENNReal.ofReal ζ*volume W:=by
        rw [←Finset.mul_sum]
        exact add_le_add (add_le_add_left (mul_le_mul_right hMμ _) _) (mul_le_mul_right hVol _)
      _≤ ENNReal.ofReal ε:=by
        rw [←ENNReal.ofReal_toReal hW,←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul hζ.le,
          ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1:C*η≤ε/4:=by
          unfold η
          rw [mul_div]
          apply (div_le_iff₀ (by positivity:0<4*(C+1))).mpr
          linarith [hε]
        have h2:ζ*(volume W).toReal≤ε/4:=by
          unfold ζ
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ (by positivity:0<4*((volume W).toReal+1))).mpr
          linarith [hε]
        linarith
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases hTop:ε=⊤
  · filter_upwards [hEvent 1 zero_lt_one] with n hn
    rw [hTop]
    exact le_top
  · have hε':0<ε.toReal:=ENNReal.toReal_pos hε.ne' hTop
    filter_upwards [hEvent (ε.toReal/2) (by positivity)] with n hn
    exact hn.trans ((ENNReal.ofReal_le_ofReal (show ε.toReal/2≤ε.toReal by linarith)).trans_eq (ENNReal.ofReal_toReal hTop))

end
end R17

end

/-! ## R17.CompactConcentrationBudget -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Fixed-radius small-band estimates imply the compact concentration
budget, with no weak-* measure compactness. An arbitrary finite inner
neighborhood is covered by actual finite grid cubes with bounded
overlap; input measure stability allows its size to tend to K. -/
theorem compact_concentration_budget (μ:Measure (X d))[IsFiniteMeasure μ]
    (μj ν:ℕ→Measure (X d)){D:ℝ}(hD:0<D)
    (hStable:∀ε:ℝ,0<ε→∀ᶠj:ℕ in atTop,∀E:Set (X d),μj j E≤μ E+ENNReal.ofReal ε)
    (hSmall:∀s:ℝ,0<s→∃ V:ℕ→Measure (X d),
      (∀j:ℕ,∀c:X d,V j (openCube c s)≤ ENNReal.ofReal D*μj j (openCube c (3*s)))∧
      (∀K:Set (X d),IsCompact K→∀η:ℝ,0<η→∀ᶠj:ℕ in atTop,ν j K≤ V j K+ENNReal.ofReal η)):
    ∀K:Set (X d),IsCompact K→∀η:ℝ,0<η→
      ∀ᶠj:ℕ in atTop,ν j K≤ ENNReal.ofReal (D*(9:ℝ)^d)*μ K+ENNReal.ofReal η:=by
  intro K hK η hη
  let C:=D*(9:ℝ)^d
  have hC:0<C:=by unfold C;positivity
  let ε:=η/(4*(C+1))
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨O,hKO,hO,hOμ⟩:=K.exists_isOpen_lt_add (μ:=μ) (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hε)
  obtain ⟨r,hr,hSub⟩:=hK.exists_cthickening_subset_open hO hKO
  let s:=r/(4*(d:ℝ))
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  have hs:0<s:=by unfold s;positivity
  have hR:4*(d:ℝ)*s=r:=by unfold s;field_simp
  obtain ⟨V,hLocal,hRem⟩:=hSmall s hs
  have hMesh(j:ℕ):V j K≤ ENNReal.ofReal C*μj j O:=by
    apply measure_small_cover_estimate (V j) (μj j) hD.le hs hK hO
    · rw [hR]
      exact hSub
    · exact hLocal j
  filter_upwards [hStable ε hε,hRem K hK (η/2) (by positivity)] with j hSt hRj
  calc
    _≤ V j K+ENNReal.ofReal (η/2):=hRj
    _≤ ENNReal.ofReal C*(μj j O)+ENNReal.ofReal (η/2):=add_le_add_left (hMesh j) _
    _≤ ENNReal.ofReal C*(μ K+ENNReal.ofReal ε+ENNReal.ofReal ε)+ENNReal.ofReal (η/2):=
      add_le_add_left (mul_le_mul_right ((hSt O).trans (add_le_add_left hOμ.le _)) _) _
    _≤ ENNReal.ofReal C*μ K+ENNReal.ofReal η:=by
      rw [mul_add,mul_add]
      have hEq:ENNReal.ofReal C*μ K+ENNReal.ofReal C*ENNReal.ofReal ε+ENNReal.ofReal C*ENNReal.ofReal ε+ENNReal.ofReal (η/2)=
          ENNReal.ofReal C*μ K+(ENNReal.ofReal C*ENNReal.ofReal ε+ENNReal.ofReal C*ENNReal.ofReal ε+ENNReal.ofReal (η/2)):=by ac_rfl
      rw [hEq]
      apply add_le_add_right
      rw [←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh:C*ε≤η/4:=by
        unfold ε
        rw [mul_div]
        apply (div_le_iff₀ (by positivity:0<4*(C+1))).mpr
        linarith
      linarith

end
end R17

end

/-! ## R17.JointConcentrationData -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Data for the extracted actual Sobolev subsequence. The only
convergence supplied here is input W11 convergence and the independently
proved almost-everywhere convergence of the actual output gradients. -/
structure JointConcentrationData (a A:ℝ) where
  α:ℝ
  αj:ℕ→ℝ
  haα:a≤α
  hαA:α≤ A
  haj:∀j,a≤αj j
  hAj:∀j,αj j≤ A
  hαT:Tendsto αj atTop (𝓝 α)
  g:X d→ℝ
  gj:ℕ→X d→ℝ
  F:X d→X d
  Fj:ℕ→X d→X d
  H:X d→X d
  Hj:ℕ→X d→X d
  hg:Integrable g volume
  hgj:∀j,Integrable (gj j) volume
  hm:Measurable g
  hmj:∀j,Measurable (gj j)
  hN:∀x,0≤ g x
  hNj:∀j x,0≤ gj j x
  hF:WeakGradient g F
  hFj:∀j,WeakGradient (gj j) (Fj j)
  hmF:Measurable F
  hmFj:∀j,Measurable (Fj j)
  hUloc:LocallyIntegrable (actualMaxReal α g) volume
  hUlocj:∀j,LocallyIntegrable (actualMaxReal (αj j) (gj j)) volume
  hH:WeakGradient (actualMaxReal α g) H
  hHj:∀j,WeakGradient (actualMaxReal (αj j) (gj j)) (Hj j)
  hmH:Measurable H
  hmHj:∀j,Measurable (Hj j)
  hgT:Tendsto (fun j=>∫x,|gj j x-g x| ∂volume) atTop (𝓝 0)
  hFT:Tendsto (fun j=>∫x,‖Fj j x-F x‖ ∂volume) atTop (𝓝 0)
  hHT:∀ᵐx ∂(volume:Measure (X d)),Tendsto (fun j=>Hj j x) atTop (𝓝 (H x))

namespace JointConcentrationData
variable {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

def inputPolar:PolarGradient univ P.g:=densityPolar volume P.F P.hmF P.hF.1 P.hF.2
def inputPolarj (j:ℕ):PolarGradient univ (P.gj j):=
  densityPolar volume (P.Fj j) (P.hmFj j) (P.hFj j).1 (P.hFj j).2
def outputPolar:PolarGradient univ (actualMaxReal P.α P.g):=densityPolar volume P.H P.hmH P.hH.1 P.hH.2
def outputPolarj (j:ℕ):PolarGradient univ (actualMaxReal (P.αj j) (P.gj j)):=
  densityPolar volume (P.Hj j) (P.hmHj j) (P.hHj j).1 (P.hHj j).2
def inputMass:Measure (X d):=P.inputPolar.mass
def inputMassj(j:ℕ):Measure (X d):=(P.inputPolarj j).mass
def outputMassj(j:ℕ):Measure (X d):=(P.outputPolarj j).mass
def errorMass(j:ℕ):Measure (X d):=vectorDensity volume (fun x=>P.Hj j x-P.H x)
def smallerSet (j k:ℕ):Set (X d):={x|largeMax (P.αj j) (R136.dyadicRadius k) (P.gj j) x<actualMaxReal (P.αj j) (P.gj j) x}
lemma inputMass_finite:IsFiniteMeasure P.inputMass:=⟨P.inputPolar.finite⟩
lemma inputMass_ac:P.inputMass≪volume:=withDensity_absolutelyContinuous _ _
lemma outputMassj_ac(j:ℕ):P.outputMassj j≪volume:=withDensity_absolutelyContinuous _ _
lemma inputMass_apply {E:Set (X d)}(hE:MeasurableSet E):P.inputMass E=∫⁻x in E,ENNReal.ofReal ‖P.F x‖:=withDensity_apply _ hE
lemma inputMassj_apply(j:ℕ){E:Set (X d)}(hE:MeasurableSet E):P.inputMassj j E=∫⁻x in E,ENNReal.ofReal ‖P.Fj j x‖:=withDensity_apply _ hE
lemma outputMassj_apply(j:ℕ){E:Set (X d)}(hE:MeasurableSet E):P.outputMassj j E=∫⁻x in E,ENNReal.ofReal ‖P.Hj j x‖:=withDensity_apply _ hE
lemma errorMass_apply(j:ℕ){E:Set (X d)}(hE:MeasurableSet E):P.errorMass j E=∫⁻x in E,ENNReal.ofReal ‖P.Hj j x-P.H x‖:=withDensity_apply _ hE

lemma inputMass_stable:
    ∀ε:ℝ,0<ε→∀ᶠj:ℕ in atTop,∀E:Set (X d),P.inputMassj j E≤ P.inputMass E+ENNReal.ofReal ε:=by
  intro ε hε
  filter_upwards [P.hFT.eventually (Iio_mem_nhds hε)] with j hj E
  let D:=vectorDensity volume (fun x=>P.Fj j x-P.F x)
  have hD:P.inputMassj j≤ P.inputMass+D:=by
    change volume.withDensity (fun x=>ENNReal.ofReal ‖P.Fj j x‖)≤
      volume.withDensity (fun x=>ENNReal.ofReal ‖P.F x‖)+volume.withDensity (fun x=>ENNReal.ofReal ‖P.Fj j x-P.F x‖)
    rw [←withDensity_add_left (P.hmF.norm.ennreal_ofReal)]
    apply withDensity_mono
    apply Eventually.of_forall
    intro x
    change ENNReal.ofReal ‖P.Fj j x‖≤ ENNReal.ofReal ‖P.F x‖+ENNReal.ofReal ‖P.Fj j x-P.F x‖
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      have H:=norm_add_le (P.Fj j x-P.F x) (P.F x)
      rw [sub_add_cancel] at H
      linarith)
  have hI:Integrable (fun x=>‖P.Fj j x-P.F x‖) volume:=((P.hFj j).1.sub P.hF.1).norm
  have hDE:D univ≤ ENNReal.ofReal ε:=by
    unfold D vectorDensity
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hj.le
  exact (hD E).trans (by rw [Measure.add_apply];exact add_le_add_right ((measure_mono (subset_univ _)).trans hDE) _)

lemma inputMassj_total_uniform:
    ∃B:ℝ,0≤ B∧∀j,(P.inputMassj j univ).toReal≤ B:=by
  obtain ⟨M,hM⟩:=P.hFT.bddAbove_range
  let B:=max M 0+∫x,‖P.F x‖
  have hB:0≤ B:=add_nonneg (le_max_right _ _) (integral_nonneg fun _=>norm_nonneg _)
  refine ⟨B,hB,?_⟩
  intro j
  rw [P.inputMassj_apply j MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((P.hFj j).1.norm) (Eventually.of_forall fun _=>norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  have H:(∫x,‖P.Fj j x‖)≤∫x,‖P.Fj j x-P.F x‖+‖P.F x‖:=by
    apply integral_mono (P.hFj j).1.norm (((P.hFj j).1.sub P.hF.1).norm.add P.hF.1.norm)
    intro x
    have H:=norm_add_le (P.Fj j x-P.F x) (P.F x)
    rwa [sub_add_cancel] at H
  have hInt:(∫x,‖P.Fj j x-P.F x‖+‖P.F x‖)=(∫x,‖P.Fj j x-P.F x‖)+(∫x,‖P.F x‖):=
    integral_add ((P.hFj j).1.sub P.hF.1).norm P.hF.1.norm
  rw [hInt] at H
  exact H.trans (add_le_add_left ((hM (mem_range_self j)).trans (le_max_left _ _)) _)

lemma smallerSet_measurable (ha:0<a)(j k:ℕ):MeasurableSet (P.smallerSet j k):=
  measurableSet_lt (largeMax_lipschitz (R136.dyadicRadius_pos k) (ha.le.trans (P.haj j)) (P.hgj j) (P.inputPolarj j)).continuous.measurable
    (actualMaxReal_measurable (ha.le.trans (P.haj j)) (P.gj j))

lemma actual_selection (ha:0<a)(j:ℕ):ActualTailMaximizerData (P.αj j) (P.gj j) (P.Hj j):=
  actual_max_gradient_selection (P.hgj j) (P.hmj j) (P.hNj j) (P.hFj j) (P.hmFj j)
    (ha.trans_le (P.haj j)) (P.hUlocj j) (P.hHj j) (P.hmHj j)

/-- Uniform large branch bound from actual Lipschitz/pointwise contact
at each fixed dyadic cutoff. -/
lemma large_branch_uniform (ha:0<a)(k:ℕ):
    ∃ B:ℝ,0≤ B ∧∀j:ℕ,∀ᵐx ∂volume,x∉P.smallerSet j k→‖P.Hj j x‖≤ B:=by
  obtain ⟨M,hM,hMt⟩:=P.inputMassj_total_uniform
  let t:=R136.dyadicRadius k
  let v:ℝ:=(volume (ball (0:X d) t)).toReal
  have hv:0<v:=ENNReal.toReal_pos (measure_ball_pos volume _ (R136.dyadicRadius_pos k)).ne' measure_ball_lt_top.ne
  refine ⟨M/v,div_nonneg hM hv.le,?_⟩
  intro j
  let α:=P.αj j
  let g:=P.gj j
  have hα:0<α:=ha.trans_le (P.haj j)
  have hContact:=large_contact_gradient (P.hgj j) (P.hNj j) (P.hFj j) (P.hmFj j) hα
    (P.hUlocj j) (P.hHj j) (P.hmHj j)
  have hFin:=posMax_nonnegative_ae_finite hα.le (P.hgj j) (P.hNj j)
  filter_upwards [hContact,hFin] with x hx hf hE
  have hEq:actualMaxReal α g x=largeMax α t g x:=by
    apply le_antisymm (le_of_not_gt hE)
    exact largeMax_le_posMax (R136.dyadicRadius_pos k) hα.le (P.hgj j) (P.hNj j) x hf
  rw [(hx k hEq).2,bv_gradient_norm]
  have H:=norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (largeMax_lipschitz (R136.dyadicRadius_pos k) hα.le (P.hgj j) (P.inputPolarj j))
  exact H.trans (div_le_div_of_nonneg_right (hMt j) hv.le)

/-- The source min-error remainder and the large-radius branch vanish
on any fixed compact, by the actual a.e gradient convergence and the
uniform large-branch gradient bound. Gives one eventual error budget
simultaneously on every measurable subset of that compact. -/
theorem error_split_eventually (ha:0<a)(k:ℕ)(K:Set (X d))(hK:IsCompact K){η:ℝ}(hη:0<η):
    ∀ᶠj:ℕ in atTop,∀E:Set (X d),MeasurableSet E→E⊆K→
      P.errorMass j E≤ P.outputMassj j (E∩P.smallerSet j k)+ENNReal.ofReal η:=by
  obtain ⟨B,hB,hBt⟩:=P.large_branch_uniform ha k
  let e:=fun j x=>ENNReal.ofReal ‖P.Hj j x-P.H x‖
  let m:=fun j x=>ENNReal.ofReal (min ‖P.Hj j x-P.H x‖ ‖P.H x‖)
  let l:=fun j x=>(P.smallerSet j k)ᶜ.indicator (e j) x
  have heM(j:ℕ):Measurable (e j):=((P.hmHj j).sub P.hmH).norm.ennreal_ofReal
  have hmM(j:ℕ):Measurable (m j):=(((P.hmHj j).sub P.hmH).norm.min P.hmH.norm).ennreal_ofReal
  have hlM(j:ℕ):Measurable (l j):=(heM j).indicator (P.smallerSet_measurable ha j k).compl
  have hT:∀ᵐx∂volume,Tendsto (fun j=>e j x) atTop (𝓝 0):=by
    filter_upwards [P.hHT] with x hx
    have H: Tendsto (fun j=>‖P.Hj j x-P.H x‖) atTop (𝓝 0):=by simpa using (hx.sub (tendsto_const_nhds (x:=P.H x))).norm
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
  have hmT:∀ᵐx ∂(volume:Measure (X d)).restrict K,Tendsto (fun j=>m j x) atTop (𝓝 0):=by
    filter_upwards [ae_restrict_of_ae hT] with x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>zero_le) (fun j=>ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hlT:∀ᵐx ∂(volume:Measure (X d)).restrict K,Tendsto (fun j=>l j x) atTop (𝓝 0):=by
    filter_upwards [ae_restrict_of_ae hT] with x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>zero_le) (fun j=>by
      unfold l
      by_cases h:x∈(P.smallerSet j k)ᶜ <;>simp [h])
  have hmi:∫⁻x in K,ENNReal.ofReal ‖P.H x‖≠⊤:=
    by
      rw [←ofReal_integral_eq_lintegral_ofReal (P.hH.1.norm.integrableOn (s:=K)) (Eventually.of_forall fun _=>norm_nonneg _)]
      exact ENNReal.ofReal_ne_top
  have hmLimit:Tendsto (fun j=>∫⁻x in K,m j x) atTop (𝓝 0):=by
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
      (fun x=>ENNReal.ofReal ‖P.H x‖) hmM
      (fun j=>Eventually.of_forall fun x=>ENNReal.ofReal_le_ofReal (min_le_right _ _)) hmi hmT
  have hDom:Integrable (fun x=>B+‖P.H x‖) ((volume:Measure (X d)).restrict K):=
    (integrableOn_const (C:=B) (hs:=hK.measure_lt_top.ne)).add P.hH.1.norm.integrableOn
  have hDi:∫⁻x in K,ENNReal.ofReal (B+‖P.H x‖)≠⊤:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hDom (Eventually.of_forall fun _=>by positivity)]
    exact ENNReal.ofReal_ne_top
  have hlLimit:Tendsto (fun j=>∫⁻x in K,l j x) atTop (𝓝 0):=by
    rw [←show (∫⁻ _x in K,(0:ℝ≥0∞))=0 by simp]
    apply tendsto_lintegral_of_dominated_convergence (fun x=>ENNReal.ofReal (B+‖P.H x‖)) hlM
    · intro j
      filter_upwards [ae_restrict_of_ae (hBt j)] with x hx
      by_cases h:x∈(P.smallerSet j k)ᶜ
      · unfold l e
        rw [indicator_of_mem h]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add_left (hx h) _))
      · simp [l,h]
    · exact hDi
    · exact hlT
  have hRem:Tendsto (fun j=>(∫⁻x in K,m j x)+(∫⁻x in K,l j x)) atTop (𝓝 0):=by simpa using hmLimit.add hlLimit
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hRem (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)] with j hj E hE hEK
  rw [P.errorMass_apply j hE,P.outputMassj_apply j (hE.inter (P.smallerSet_measurable ha j k))]
  have hP:∀x,e j x≤(P.smallerSet j k).indicator (fun x=>ENNReal.ofReal ‖P.Hj j x‖) x+m j x+l j x:=by
    intro x
    by_cases hx:x∈P.smallerSet j k
    · rw [indicator_of_mem hx]
      have hnot:x∉(P.smallerSet j k)ᶜ:=fun h=>h hx
      unfold l
      rw [indicator_of_notMem hnot,add_zero]
      unfold e m
      rw [←ENNReal.ofReal_add (norm_nonneg _) (le_min (norm_nonneg _) (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      rw [add_min]
      exact le_min (by linarith [norm_nonneg (P.Hj j x)]) (norm_sub_le _ _)
    · unfold l
      rw [indicator_of_mem (show x∈(P.smallerSet j k)ᶜ from hx),indicator_of_notMem hx,zero_add]
      exact le_add_left le_rfl
  calc
    _≤∫⁻x in E,(P.smallerSet j k).indicator (fun x=>ENNReal.ofReal ‖P.Hj j x‖) x+m j x+l j x:=lintegral_mono hP
    _=(∫⁻x in E∩P.smallerSet j k,ENNReal.ofReal ‖P.Hj j x‖)+
       ((∫⁻x in E,m j x)+(∫⁻x in E,l j x)):=by
      rw [lintegral_add_left (f:=fun x => (P.smallerSet j k).indicator (fun x => ENNReal.ofReal ‖P.Hj j x‖) x + m j x)
          (((P.hmHj j).norm.ennreal_ofReal.indicator (P.smallerSet_measurable ha j k)).add (hmM j)),
        lintegral_add_left (f:=fun x => (P.smallerSet j k).indicator (fun x => ENNReal.ofReal ‖P.Hj j x‖) x)
          ((P.hmHj j).norm.ennreal_ofReal.indicator (P.smallerSet_measurable ha j k)),
        lintegral_indicator (P.smallerSet_measurable ha j k),Measure.restrict_restrict (P.smallerSet_measurable ha j k),inter_comm E,
        add_assoc]
    _≤ _:=add_le_add_right ((add_le_add (lintegral_mono' (Measure.restrict_mono hEK le_rfl) le_rfl)
      (lintegral_mono' (Measure.restrict_mono hEK le_rfl) le_rfl)).trans hj) _

end JointConcentrationData
end
end R17

end

/-! ## R17.VectorAverageContinuity -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient Pointwise
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}[Nonempty (Fin d)]

lemma vectorBallAvg_eq (F:X d→X d)(c:X d){r:ℝ}(hr:0<r):
    vectorBallAvg F c r=((volume (ball c r)).toReal)⁻¹ • ∫y in ball c r,F y ∂volume:=by
  unfold vectorBallAvg
  have htrans : ∫ y in ball c r, F y ∂volume =
      ∫ w in ball (0 : X d) r, F (c+w) ∂volume := by
    have hm := measurePreserving_add_left (volume : Measure (X d)) c
    have hpre : (fun w => c+w) ⁻¹' ball c r = ball 0 r := by
      ext w; simp [mem_ball, dist_eq_norm]
    have h := hm.setIntegral_preimage_emb (measurableEmbedding_addLeft c) F (ball c r)
    rw [hpre] at h
    exact h.symm
  have hball : r • ball (0 : X d) 1 = ball 0 r := by
    rw [_root_.smul_ball hr.ne']
    simp [Real.norm_of_nonneg hr.le]
  have hscale := Measure.setIntegral_comp_smul_of_pos (volume : Measure (X d))
    (fun w => F (c+w)) (ball 0 1) hr
  simp only [finrank_euclideanSpace_fin, hball] at hscale
  have hv : (volume (ball c r)).toReal =
      r^d * (volume (ball (0:X d) 1)).toReal := by
    rw [R136.volume_ball_scale c hr, R136.unitVolume]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rw [htrans,hv,hscale,smul_smul]
  congr 1
  rw [mul_inv_rev]

lemma vectorBallAvg_continuous_of_continuous (F:X d→X d)(hF:Continuous F):
    Continuous (fun p:X d×ℝ=>vectorBallAvg F p.1 p.2):=by
  unfold vectorBallAvg
  have hSet : ball (0 : X d) 1 =ᵐ[(volume : Measure (X d))] closedBall 0 1 := by
    exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have hI : (fun p : X d × ℝ =>
      ∫ u in ball (0 : X d) 1, F (p.1+p.2 • u) ∂volume) =
      fun p : X d × ℝ => ∫ u in closedBall (0:X d) 1, F (p.1+p.2 • u) ∂volume := by
    funext p
    exact setIntegral_congr_set hSet
  change Continuous (((volume (ball (0:X d) 1)).toReal)⁻¹ • (fun p:X d×ℝ=>∫u in ball (0:X d) 1,F (p.1+p.2 • u) ∂volume))
  apply Continuous.const_smul
  rw [hI]
  apply continuous_parametric_integral_of_continuous (μ := (volume : Measure (X d)))
    (f := fun p : X d × ℝ => fun u : X d => F (p.1+p.2 • u)) _ (isCompact_closedBall _ _)
  try dsimp [Function.uncurry]
  fun_prop

lemma vectorBallAvg_continuousAt_of_pos {F:X d→X d}(hF:Integrable F volume)
    (p:X d×ℝ)(hp:0<p.2):
    ContinuousAt (fun z:X d×ℝ=>vectorBallAvg F z.1 z.2) p:=by
  let U:Set (X d×ℝ):={z|p.2/2<z.2}
  have hU:IsOpen U:=isOpen_lt continuous_const continuous_snd
  have hpU:p∈U:=by change p.2/2<p.2;linarith
  have ht:0<p.2/2:=half_pos hp
  have H:∀n:ℕ,∃f:X d→X d,Continuous f ∧ Integrable f volume ∧
      (∫x,‖F x-f x‖)<1/(n+1:ℝ):=by
    intro n
    have he:0<1/(n+1:ℝ):=by positivity
    obtain ⟨f,hf,hI,hfc,hfi⟩:=hF.exists_hasCompactSupport_integral_sub_le (μ:=volume) (half_pos he)
    exact ⟨f,hfc,hfi,hI.trans_lt (by linarith)⟩
  choose fs hfs hfi hFe using H
  have hT:TendstoUniformlyOn (fun n z=>vectorBallAvg (fs n) z.1 z.2)
      (fun z=>vectorBallAvg F z.1 z.2) atTop U:=by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0:0<(volume (ball (0:X d) (p.2/2))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
    obtain ⟨N,hN⟩:=exists_nat_gt (1/(ε*(volume (ball (0:X d) (p.2/2))).toReal))
    filter_upwards [eventually_ge_atTop N] with n hn z hz
    rw [dist_eq_norm]
    have hB:=vectorBallAvg_L1_bound hF (hfi n) z.1 ht (le_of_lt hz)
    apply hB.trans_lt
    apply (div_lt_iff₀ h0).mpr
    have hN':1/(ε*(volume (ball (0:X d) (p.2/2))).toReal)<(n:ℝ)+1:=by
      exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    have hm:0<ε*(volume (ball (0:X d) (p.2/2))).toReal:=mul_pos hε h0
    have H':1/(n+1:ℝ)<ε*(volume (ball (0:X d) (p.2/2))).toReal:=by
      apply (div_lt_iff₀ (by positivity : 0<(n+1:ℝ))).mpr
      have hH:1<((n:ℝ)+1)*(ε*(volume (ball (0:X d) (p.2/2))).toReal):=(div_lt_iff₀ hm).mp hN'
      simpa [mul_comm] using hH
    exact (hFe n).trans H'
  exact (hT.continuousOn ((Eventually.of_forall fun n:ℕ => (show ContinuousOn (fun z => vectorBallAvg (fs n) z.1 z.2) U from (vectorBallAvg_continuous_of_continuous _ (hfs n)).continuousOn)).frequently)).continuousAt (hU.mem_nhds hpU)

end
end R17

end

/-! ## R17.ActualSampleErrors -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}[Nonempty (Fin d)]

lemma vector_sample_error {F H:X d→X d}(hF:Integrable F volume)(hH:Integrable H volume)
    (c:X d){r:ℝ}(hr:0<r):
    ‖vectorBallAvg F c r-vectorBallAvg H c r‖≤ ballAvg (fun y=>‖F y-H y‖) c r:=by
  rw [vectorBallAvg_eq _ _ hr,vectorBallAvg_eq _ _ hr,←smul_sub,
    ←integral_sub hF.integrableOn hH.integrableOn,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq (by unfold ballAvg;ring)

lemma scalar_sample_error {g h:X d→ℝ}(hg:Integrable g volume)(hh:Integrable h volume)
    (c:X d){r:ℝ}(hr:0<r):
    |ballAvg g c r-ballAvg h c r|≤ ballAvg (fun y=>|g y-h y|) c r:=by
  unfold ballAvg
  rw [←sub_div,←integral_sub hg.integrableOn hh.integrableOn,abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
  exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y=>g y-h y) (μ:=volume.restrict (ball c r))) ENNReal.toReal_nonneg

lemma actual_vector_strong_ae {F:X d→X d}(hF:Integrable F volume):
    ∀ᵐx∂(volume:Measure (X d)),
      Tendsto (fun r:ℝ=>posBallAvg (fun y=>ENNReal.ofReal ‖F y-F x‖) x r) (𝓝[>] 0) (𝓝 0):=by
  have H:=(Besicovitch.vitaliFamily (volume:Measure (X d))).ae_tendsto_lintegral_enorm_sub_div hF.locallyIntegrable
  filter_upwards [H] with x hx
  have ht:=hx.comp (Besicovitch.tendsto_filterAt volume x)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he:closedBall x r=ᵐ[(volume:Measure (X d))] ball x r:=
    (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (X d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  change (∫⁻ y in closedBall x r,‖F y-F x‖ₑ)/volume (closedBall x r)=posBallAvg (fun y=>ENNReal.ofReal ‖F y-F x‖) x r
  rw [Measure.restrict_congr_set he,Measure.addHaar_closedBall_eq_addHaar_ball]
  simp only [posBallAvg,←ofReal_norm]

lemma vector_sample_error_const {F:X d→X d}(hF:Integrable F volume)
    (c v:X d){r:ℝ}(hr:0<r):
    ENNReal.ofReal ‖vectorBallAvg F c r-v‖≤ posBallAvg (fun y=>ENNReal.ofReal ‖F y-v‖) c r:=by
  have hV:0<(volume (ball c r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  have hC:IntegrableOn (fun _=>v) (ball c r) volume:=integrableOn_const measure_ball_lt_top.ne
  have hi:IntegrableOn (fun y=>F y-v) (ball c r) volume:=hF.integrableOn.sub hC
  have he:vectorBallAvg F c r-v=((volume (ball c r)).toReal)⁻¹ • ∫y in ball c r,F y-v ∂volume:=by
    rw [vectorBallAvg_eq _ _ hr,integral_sub hF.integrableOn hC,setIntegral_const,Measure.real_def,smul_sub,smul_smul,inv_mul_cancel₀ hV.ne',one_smul]
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hV.le)]
  have hB:=norm_integral_le_integral_norm (fun y=>F y-v) (μ:=volume.restrict (ball c r))
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hV.le))).trans_eq ?_
  unfold posBallAvg
  rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (Eventually.of_forall fun _=>norm_nonneg _),
    mul_comm,←div_eq_mul_inv,ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma scalar_sample_error_const {g:X d→ℝ}(hg:Integrable g volume)
    (c v:X d){r:ℝ}(hr:0<r):
    ENNReal.ofReal |ballAvg g c r-g v|≤ posBallAvg (fun y=>ENNReal.ofReal |g y-g v|) c r:=by
  have hV:0<(volume (ball c r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  have hC:IntegrableOn (fun _=>g v) (ball c r) volume:=integrableOn_const measure_ball_lt_top.ne
  have hI:IntegrableOn (fun y=>g y-g v) (ball c r) volume:=hg.integrableOn.sub hC
  have he:ballAvg g c r-g v=(∫y in ball c r,g y-g v ∂volume)/(volume (ball c r)).toReal:=by
    unfold ballAvg
    rw [integral_sub hg.integrableOn hC,setIntegral_const,Measure.real_def,smul_eq_mul]
    field_simp
  rw [he,abs_div,abs_of_pos hV]
  have hB:|∫y in ball c r,g y-g v ∂volume|≤∫y in ball c r,|g y-g v| ∂volume:=by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y=>g y-g v) (μ:=volume.restrict (ball c r))
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hB hV.le)).trans_eq ?_
  unfold posBallAvg
  rw [←ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall fun _=>abs_nonneg _),
    ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma strong_scale_error {f:X d→ℝ≥0∞}{x:X d}{A:ℝ}(hA:0≤ A)
    (hT:Tendsto (fun r:ℝ=>posBallAvg f x r) (𝓝[>] 0) (𝓝 0)):
    ∀ ε:ℝ,0 < ε → ∃ t:ℝ,0 < t ∧ ∀ r:ℝ,0 < r → r < t → ∀ c:X d,dist c x ≤ A*r →
      posBallAvg f c r<ENNReal.ofReal ε:=by
  intro ε hε
  have hP:0<1+A:=by linarith
  have hScale:Tendsto (fun r:ℝ=>(1+A)*r) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have H:Continuous (fun r:ℝ=>(1+A)*r):=continuous_const.mul continuous_id
      simpa only [mul_zero] using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hP hr
  have hL:Tendsto (fun r:ℝ=>ENNReal.ofReal ((1+A)^d)*posBallAvg f x ((1+A)*r)) (𝓝[>] 0) (𝓝 0):=by
    have hCtop : ENNReal.ofReal ((1+A)^d) ≠ ⊤ := ENNReal.ofReal_ne_top
    simpa only [Function.comp_def,mul_zero] using (ENNReal.continuous_const_mul hCtop).continuousAt.tendsto.comp (hT.comp hScale)
  obtain ⟨t,ht,hB⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hL.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  exact ⟨t,ht,fun r hr hrt c hc=>(posBallAvg_shifted_error hA f x c hr hc).trans_lt (hB ⟨hr,hrt⟩)⟩

end
end R17

end

/-! ## R17.JointSampleStability -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]

lemma scalar_positive_joint_continuity {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hF:WeakGradient g F)(q:X d×ℝ)(hq:0<q.2):
    ContinuousAt (fun z:X d×ℝ=>ballAvg g z.1 z.2) q:=
  (actual_ballAvg_joint_derivative hg hF q hq).continuousAt

lemma scalar_sample_L1_bound {g h:X d→ℝ}(hg:Integrable g volume)(hh:Integrable h volume)
    (c:X d){r t:ℝ}(ht:0<t)(htr:t≤ r):
    |ballAvg g c r-ballAvg h c r|≤(∫y,|g y-h y|)/(volume (ball (0:X d) t)).toReal:=by
  refine (scalar_sample_error hg hh c (ht.trans_le htr)).trans ?_
  unfold ballAvg
  exact (div_le_div_of_nonneg_right (setIntegral_le_integral (hg.sub hh).abs (Eventually.of_forall fun _=>abs_nonneg _)) ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) (ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne) (volume_ball_radius_mono_real 0 c ht htr))

theorem joint_sample_stability {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hF:WeakGradient g F)
    (gs:ℕ→X d→ℝ)(Fs:ℕ→X d→X d)
    (hgs:∀ n,Integrable (gs n) volume)(hFs:∀ n,Integrable (Fs n) volume)
    (hG:Tendsto (fun n=>∫y,|gs n y-g y| ∂volume) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖ ∂volume) atTop (𝓝 0))
    {α:ℝ}(αs:ℕ→ℝ)(hαT:Tendsto αs atTop (𝓝 α))(x:X d)
    (k:ℕ→ℕ)(hk:Tendsto k atTop atTop)(ps:ℕ→ℝ×X d)(p:ℝ×X d)
    (hpT:Tendsto ps atTop (𝓝 p))(hp:0<p.1):
    Tendsto (fun n=>ballAvg (gs (k n)) (x+(αs (k n)*(ps n).1) • (ps n).2) (ps n).1) atTop
      (𝓝 (ballAvg g (x+(α*p.1) • p.2) p.1)) ∧
    Tendsto (fun n=>vectorBallAvg (Fs (k n)) (x+(αs (k n)*(ps n).1) • (ps n).2) (ps n).1) atTop
      (𝓝 (vectorBallAvg F (x+(α*p.1) • p.2) p.1)):=by
  let q:X d×ℝ:=(x+(α*p.1) • p.2,p.1)
  let qs:ℕ→X d×ℝ:=fun n=>(x+(αs (k n)*(ps n).1) • (ps n).2,(ps n).1)
  have hpr:Tendsto (fun n=>(ps n).1) atTop (𝓝 p.1):=continuous_fst.continuousAt.tendsto.comp hpT
  have hpz:Tendsto (fun n=>(ps n).2) atTop (𝓝 p.2):=continuous_snd.continuousAt.tendsto.comp hpT
  have hqc:Tendsto qs atTop (𝓝 q):=by
    unfold qs q
    exact (tendsto_const_nhds.add (((hαT.comp hk).mul hpr).smul hpz)).prodMk_nhds hpr
  let t:=p.1/2
  have ht:0<t:=half_pos hp
  have hrad:∀ᶠ n in atTop,t≤(qs n).2:=hpr.eventually (Ici_mem_nhds (by dsimp [t];linarith))
  have hTg:Tendsto (fun n=>ballAvg g (qs n).1 (qs n).2) atTop (𝓝 (ballAvg g q.1 q.2)):=
    (scalar_positive_joint_continuity hg hF q hp).tendsto.comp hqc
  have hTf:Tendsto (fun n=>vectorBallAvg F (qs n).1 (qs n).2) atTop (𝓝 (vectorBallAvg F q.1 q.2)):=
    (vectorBallAvg_continuousAt_of_pos hF.1 q hp).tendsto.comp hqc
  have hGe:Tendsto (fun n=>ballAvg (gs (k n)) (qs n).1 (qs n).2-ballAvg g (qs n).1 (qs n).2) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    -- norm convergence from radius floor and uniform L1 kernel control
    have hB:Tendsto (fun n=>(∫y,|gs (k n) y-g y|)/(volume (ball (0:X d) t)).toReal) atTop (𝓝 0):=by
      simpa using (hG.comp hk).div_const (volume (ball (0:X d) t)).toReal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB (Eventually.of_forall fun _=>norm_nonneg _)
    filter_upwards [hrad] with n hn
    rw [Real.norm_eq_abs]
    exact scalar_sample_L1_bound (hgs (k n)) hg (qs n).1 ht hn
  have hVe:Tendsto (fun n=>vectorBallAvg (Fs (k n)) (qs n).1 (qs n).2-vectorBallAvg F (qs n).1 (qs n).2) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hB:Tendsto (fun n=>(∫y,‖Fs (k n) y-F y‖)/(volume (ball (0:X d) t)).toReal) atTop (𝓝 0):=by
      simpa using (hV.comp hk).div_const (volume (ball (0:X d) t)).toReal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB (Eventually.of_forall fun _=>norm_nonneg _)
    filter_upwards [hrad] with n hn
    exact vectorBallAvg_L1_bound (hFs (k n)) hF.1 (qs n).1 ht hn
  exact ⟨by simpa only [sub_add_cancel,zero_add,q,qs] using hGe.add hTg,
    by simpa only [sub_add_cancel,zero_add,q,qs] using hVe.add hTf⟩

end
end R17

end

/-! ## R17.PointwiseMaxCompactness -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Pure compact-window selection principle. This proof does not require
any selector to be unique or measurable. It only uses an actual limiting
sample at every positive-radius compact cluster. -/
theorem pointwise_max_compactness
    (U g:ℝ)(H:X d)(Un gn:ℕ→ℝ)(Hn:ℕ→X d)
    (s:ℝ×X d→ℝ)(v:ℝ×X d→X d)
    (sn:ℕ→ℝ×X d→ℝ)(vn:ℕ→ℝ×X d→X d)
    (hU:Tendsto Un atTop (𝓝 U))(hg:Tendsto gn atTop (𝓝 g))
    (hContact:U=g→H=0)
    (hSelect:∀n,(Un n=gn n∧Hn n=0)∨∃p:ℝ×X d,0<p.1∧‖p.2‖≤1∧Un n=sn n p∧Hn n=vn n p)
    (hMax:∀p:ℝ×X d,0<p.1→‖p.2‖≤1→s p=U→v p=H)
    (hStable:∀ (k:ℕ→ℕ),Tendsto k atTop atTop → ∀ (ps:ℕ→ℝ×X d) (p:ℝ×X d),
      Tendsto ps atTop (𝓝 p) → 0<p.1 →
      Tendsto (fun n=>sn (k n) (ps n)) atTop (𝓝 (s p)) ∧
      Tendsto (fun n=>vn (k n) (ps n)) atTop (𝓝 (v p)))
    (hSmall:∀e:ℝ,0<e→∃t:ℝ,0<t ∧ ∀ᶠ n in atTop,∀p:ℝ×X d,0<p.1→p.1<t→‖p.2‖≤1→
      Un n=sn n p→‖vn n p-H‖<e)
    (hLarge:∀e:ℝ,0<e→∃R:ℝ,0<R ∧ ∀ᶠ n in atTop,∀p:ℝ×X d,R<p.1→‖p.2‖≤1→
      Un n=sn n p→‖vn n p-H‖<e):
    Tendsto Hn atTop (𝓝 H):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC:∀ᶠ n in atTop,Un n=gn n→Hn n=0→‖Hn n-H‖<ε:=by
    by_cases h:U=g
    · exact Eventually.of_forall fun n _ hn=>by rw [hn,hContact h,sub_zero,norm_zero];exact hε
    · have hT:(Tendsto (fun n=>Un n-gn n) atTop (𝓝 (U-g))):=hU.sub hg
      have hne:U-g≠0:=sub_ne_zero.mpr h
      filter_upwards [hT.eventually_ne hne] with n hn he _
      exact False.elim (hn (sub_eq_zero.mpr he))
  obtain ⟨t,ht,hS⟩:=hSmall ε hε
  obtain ⟨R,hR,hL⟩:=hLarge ε hε
  let K:Set (ℝ×X d):=Icc t (max t R) ×ˢ closedBall 0 1
  have hK:IsCompact K:=isCompact_Icc.prod (isCompact_closedBall _ _)
  have hW:∀ᶠ n in atTop,∀p∈K,Un n=sn n p→‖vn n p-H‖<ε:=by
    by_contra h
    have hf:∃ᶠ n:ℕ in atTop,∃p∈K,Un n=sn n p∧ε≤‖vn n p-H‖:=by
      simpa only [not_eventually,not_forall,Classical.not_imp,not_lt,exists_prop] using h
    classical
    let p:ℕ→ℝ×X d:=fun n=>if he:∃q∈K,Un n=sn n q∧ε≤‖vn n q-H‖ then Classical.choose he else (t,0)
    have hp(n:ℕ):p n∈K:=by
      unfold p
      split_ifs with he
      · exact (Classical.choose_spec he).1
      · exact ⟨⟨le_rfl,le_max_left _ _⟩,by simp⟩
    -- Take only bad indices in the compact window, then a true convergent subsequence.
    obtain ⟨φ,hφT,hBad⟩:=exists_seq_forall_of_frequently hf
    have hpb(n:ℕ):Un (φ n)=sn (φ n) (p (φ n))∧ε≤‖vn (φ n) (p (φ n))-H‖:=by
      have he:=hBad n
      simp only [p,dif_pos he]
      exact (Classical.choose_spec he).2
    obtain ⟨q,hq,ψ,hψ,hqT⟩:=hK.tendsto_subseq (x:=p∘φ) (fun n=>hp (φ n))
    let k:=φ∘ψ
    have hk:Tendsto k atTop atTop:=hφT.comp hψ.tendsto_atTop
    have hqT':Tendsto (p∘k) atTop (𝓝 q):=hqT
    have hqpos:0<q.1:=ht.trans_le hq.1.1
    have hqnorm:‖q.2‖≤1:=by simpa using hq.2
    obtain ⟨hSn,hVn⟩:=hStable k hk (p∘k) q hqT' hqpos
    have hUn:Tendsto (fun n=>Un (k n)) atTop (𝓝 (s q)):=hSn.congr fun n=>(hpb (ψ n)).1.symm
    have hEq:s q=U:=tendsto_nhds_unique hUn (hU.comp hk)
    have hVq:v q=H:=hMax q hqpos hqnorm hEq
    rw [hVq] at hVn
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hVn ε hε
    exact (not_lt_of_ge (hpb (ψ N)).2) (by
      have HH := hN N le_rfl
      rw [dist_eq_norm] at HH
      change ‖vn (φ (ψ N)) (p (φ (ψ N)))-H‖ < ε at HH
      exact HH)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hC.and (hS.and (hL.and hW)))
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_eq_norm]
  obtain hc|⟨p,hp,hz,hu,hv⟩:=hSelect n
  · exact (hN n hn).1 hc.1 hc.2
  · rw [hv]
    by_cases hpt:p.1<t
    · exact (hN n hn).2.1 p hp hpt hz hu
    · by_cases hpR:R<p.1
      · exact (hN n hn).2.2.1 p hpR hz hu
      · have hpk:p∈K:=⟨⟨le_of_not_gt hpt,(le_of_not_gt hpR).trans (le_max_right _ _)⟩,by simpa using hz⟩
        exact (hN n hn).2.2.2 p hpk hu

end
end R17

end

/-! ## R17.LargeSampleDecay -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}[Nonempty (Fin d)]

lemma vector_sample_L1_self {F:X d→X d}(hF:Integrable F volume)(c:X d){r:ℝ}(hr:0<r):
    ‖vectorBallAvg F c r‖≤(∫y,‖F y‖)/((volume (ball (0:X d) 1)).toReal*r^d):=by
  rw [vectorBallAvg_eq _ _ hr,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hF.norm (Eventually.of_forall fun _=>norm_nonneg _))) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq ?_
  rw [volume_ball_scale c hr,unitVolume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _),mul_comm]
  ring

lemma sample_radius_volume_lower {r:ℝ}(hr:1≤ r):
    r≤ r^d:=by
  have hd:0<d:=by simpa using Fintype.card_pos (α:=Fin d)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ']
  exact le_mul_of_one_le_right (zero_le_one.trans hr) (one_le_pow₀ hr)

lemma uniform_integral_norm_budget {E:Type*}[NormedAddCommGroup E]
    {F:X d→E}(hF:Integrable F volume)(Fs:ℕ→X d→E)(hFs:∀n,Integrable (Fs n) volume)
    (hT:Tendsto (fun n=>∫x,‖Fs n x-F x‖ ∂volume) atTop (𝓝 0)):
    ∀ᶠ n in atTop,(∫x,‖Fs n x‖ ∂volume)≤(∫x,‖F x‖ ∂volume)+1:=by
  filter_upwards [hT.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
  have hi:Integrable (fun x=>‖Fs n x-F x‖+‖F x‖) volume:=((hFs n).sub hF).norm.add hF.norm
  have hB:(∫x,‖Fs n x‖ ∂volume)≤∫x,‖Fs n x-F x‖+‖F x‖ ∂volume:=
    integral_mono (hFs n).norm hi fun x=>by simpa using norm_sub_le (Fs n x-F x) (-F x)
  have hI:Integrable (fun x=>‖Fs n x-F x‖) volume:=((hFs n).sub hF).norm
  rw [integral_add hI hF.norm] at hB
  linarith

lemma large_scalar_samples_small {gs:ℕ→X d→ℝ}(hgs:∀n,Integrable (gs n) volume)
    (hN:∀n x,0≤ gs n x){M:ℝ}(hM:0≤ M)(hB:∀ᶠ n in atTop,∫y,gs n y≤ M):
    ∀ε:ℝ,0<ε→∃R:ℝ,0<R∧∀ᶠ n in atTop,∀r:ℝ,R<r→∀c:X d,ballAvg (gs n) c r<ε:=by
  intro ε hε
  let ω:ℝ:=(volume (ball (0:X d) 1)).toReal
  have hω:0<ω:=unitVolume_real_pos d
  let R:=max (1:ℝ) (M/(ω*ε)+1)
  have hR:1≤ R:=le_max_left _ _
  refine ⟨R,zero_lt_one.trans_le hR,?_⟩
  filter_upwards [hB] with n hn r hr c
  have hr':0<r:=zero_lt_one.trans (hR.trans_lt hr)
  have hpow:=sample_radius_volume_lower (d:=d) (hR.trans hr.le)
  have hThreshold:M/(ω*ε)<r:=(lt_of_lt_of_le (by linarith) (le_max_right 1 (M/(ω*ε)+1))).trans hr
  refine (actual_ballAvg_input_L1_bound (hgs n) (hN n) c hr').trans_lt ?_
  change (∫y,gs n y)/(ω*r^d)<ε
  apply (div_lt_iff₀ (mul_pos hω (pow_pos hr' _))).mpr
  exact hn.trans_lt (by
    have hh: M<r*(ω*ε):=(div_lt_iff₀ (mul_pos hω hε)).mp hThreshold
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hω.le hε.le)])

lemma large_vector_samples_small {Fs:ℕ→X d→X d}(hFs:∀n,Integrable (Fs n) volume)
    {M:ℝ}(hM:0≤ M)(hB:∀ᶠ n in atTop,∫y,‖Fs n y‖≤ M):
    ∀ε:ℝ,0<ε→∃R:ℝ,0<R∧∀ᶠ n in atTop,∀r:ℝ,R<r→∀c:X d,‖vectorBallAvg (Fs n) c r‖<ε:=by
  intro ε hε
  let ω:ℝ:=(volume (ball (0:X d) 1)).toReal
  have hω:0<ω:=unitVolume_real_pos d
  let R:=max (1:ℝ) (M/(ω*ε)+1)
  have hR:1≤ R:=le_max_left _ _
  refine ⟨R,zero_lt_one.trans_le hR,?_⟩
  filter_upwards [hB] with n hn r hr c
  have hr':0<r:=zero_lt_one.trans (hR.trans_lt hr)
  have hpow:=sample_radius_volume_lower (d:=d) (hR.trans hr.le)
  have hThreshold:M/(ω*ε)<r:=(lt_of_lt_of_le (by linarith) (le_max_right 1 (M/(ω*ε)+1))).trans hr
  refine (vector_sample_L1_self (hFs n) c hr').trans_lt ?_
  change (∫y,‖Fs n y‖)/(ω*r^d)<ε
  apply (div_lt_iff₀ (mul_pos hω (pow_pos hr' _))).mpr
  exact hn.trans_lt (by
    have hh: M<r*(ω*ε):=(div_lt_iff₀ (mul_pos hω hε)).mp hThreshold
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hω.le hε.le)])

end
end R17

end

/-! ## R17.JointSmallSampleGate -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}[Nonempty (Fin d)]

lemma joint_small_scalar_sample {g:X d→ℝ}(hg:Integrable g volume)
    (gs:ℕ→X d→ℝ)(hgs:∀n,Integrable (gs n) volume)
    (x:X d){A:ℝ}(hA:0≤ A)(αs:ℕ→ℝ)(hαs:∀n,0≤αs n∧αs n≤ A)
    (hStrong:strongApproxValue g x (g x))
    (hFin:∀n,posMax A (fun y=>ENNReal.ofReal |gs n y-g y|) x≠⊤)
    (hErr:Tendsto (fun n=>actualMaxReal A (fun y=>|gs n y-g y|) x) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∃t:ℝ,0<t∧∀ᶠ n in atTop,∀p:ℝ×X d,0<p.1→p.1<t→‖p.2‖≤1→
      |ballAvg (gs n) (x+(αs n*p.1) • p.2) p.1-g x|<ε:=by
  intro ε hε
  obtain ⟨t,ht,hT⟩:=strong_scale_error hA hStrong (ε/2) (half_pos hε)
  refine ⟨t,ht,?_⟩
  filter_upwards [hErr.eventually (Iio_mem_nhds (half_pos hε))] with n hn p hp hpt hz
  let c:=x+(αs n*p.1) • p.2
  have hc:dist c x≤ A*p.1:=by
    unfold c
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (offset_admissible (hαs n).1 hp hz).trans (mul_le_mul_of_nonneg_right (hαs n).2 hp.le)
  have hS:|ballAvg g c p.1-g x|<ε/2:=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp ((scalar_sample_error_const hg c x hp).trans_lt (hT p.1 hp hpt c hc))
  have hE:|ballAvg (gs n) c p.1-ballAvg g c p.1|<ε/2:=by
    have hSample:=posAvg_le_max (g:=fun y=>ENNReal.ofReal |gs n y-g y|) hp hc
    have hI:Integrable (fun y=>|gs n y-g y|) volume:=((hgs n).sub hg).abs
    rw [posBallAvg_real hI (fun _=>abs_nonneg _) c hp] at hSample
    have hB:=ENNReal.toReal_mono (hFin n) hSample
    have h0:0≤ ballAvg (fun y=>|gs n y-g y|) c p.1:=div_nonneg (integral_nonneg fun _=>abs_nonneg _) ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal h0] at hB
    exact (scalar_sample_error (hgs n) hg c hp).trans_lt (hB.trans_lt hn)
  change |ballAvg (gs n) c p.1-g x|<ε
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

lemma joint_small_vector_sample {F:X d→X d}(hF:Integrable F volume)
    (Fs:ℕ→X d→X d)(hFs:∀n,Integrable (Fs n) volume)
    (x:X d){A:ℝ}(hA:0≤ A)(αs:ℕ→ℝ)(hαs:∀n,0≤αs n∧αs n≤ A)
    (hStrong:Tendsto (fun r:ℝ=>posBallAvg (fun y=>ENNReal.ofReal ‖F y-F x‖) x r) (𝓝[>] 0) (𝓝 0))
    (hFin:∀n,posMax A (fun y=>ENNReal.ofReal ‖Fs n y-F y‖) x≠⊤)
    (hErr:Tendsto (fun n=>actualMaxReal A (fun y=>‖Fs n y-F y‖) x) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∃t:ℝ,0<t∧∀ᶠ n in atTop,∀p:ℝ×X d,0<p.1→p.1<t→‖p.2‖≤1→
      ‖vectorBallAvg (Fs n) (x+(αs n*p.1) • p.2) p.1-F x‖<ε:=by
  intro ε hε
  obtain ⟨t,ht,hT⟩:=strong_scale_error hA hStrong (ε/2) (half_pos hε)
  refine ⟨t,ht,?_⟩
  filter_upwards [hErr.eventually (Iio_mem_nhds (half_pos hε))] with n hn p hp hpt hz
  let c:=x+(αs n*p.1) • p.2
  have hc:dist c x≤ A*p.1:=by
    unfold c
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (offset_admissible (hαs n).1 hp hz).trans (mul_le_mul_of_nonneg_right (hαs n).2 hp.le)
  have hS:‖vectorBallAvg F c p.1-F x‖<ε/2:=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp ((vector_sample_error_const hF c (F x) hp).trans_lt (hT p.1 hp hpt c hc))
  have hE:‖vectorBallAvg (Fs n) c p.1-vectorBallAvg F c p.1‖<ε/2:=by
    have hSample:=posAvg_le_max (g:=fun y=>ENNReal.ofReal ‖Fs n y-F y‖) hp hc
    have hI:Integrable (fun y=>‖Fs n y-F y‖) volume:=((hFs n).sub hF).norm
    rw [posBallAvg_real hI (fun _=>norm_nonneg _) c hp] at hSample
    have hB:=ENNReal.toReal_mono (hFin n) hSample
    have h0:0≤ ballAvg (fun y=>‖Fs n y-F y‖) c p.1:=div_nonneg (integral_nonneg fun _=>norm_nonneg _) ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal h0] at hB
    exact (vector_sample_error (hFs n) hF c hp).trans_lt (hB.trans_lt hn)
  change ‖vectorBallAvg (Fs n) c p.1-F x‖<ε
  rw [←dist_eq_norm]
  exact (dist_triangle _ (vectorBallAvg F c p.1) _).trans_lt (by simp only [dist_eq_norm];linarith)

end
end R17

end

/-! ## R17.ActualJointGradientPoint -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Pointwise stability of actual maximal weak gradients on the common
full-measure set, using actual L1 input errors and actual all-aperture
pointwise maximal errors, never a uniform optimizing-radius assumption. -/
theorem actual_joint_gradient_point {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hF:WeakGradient g F)(hN:∀x,0≤ g x)
    (gs:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)
    (hgs:∀n,Integrable (gs n) volume)(hFs:∀n,Integrable (Fs n) volume)(hNs:∀n x,0≤ gs n x)
    (hG:Tendsto (fun n=>∫y,|gs n y-g y|) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0))
    {A α:ℝ}(hA:0≤ A)(αs:ℕ→ℝ)(hαs:∀n,0≤αs n∧αs n≤ A)(hαT:Tendsto αs atTop (𝓝 α))
    (x:X d)
    (hU:Tendsto (fun n=>actualMaxReal (αs n) (gs n) x) atTop (𝓝 (actualMaxReal α g x)))
    (hgT:Tendsto (fun n=>gs n x) atTop (𝓝 (g x)))
    (hLower:g x≤ actualMaxReal α g x)
    (hContact:actualMaxReal α g x=g x→F x=0∧H x=0)
    (hMax:∀r:ℝ,0<r→∀z:X d,‖z‖≤1→ballAvg g (x+(α*r) • z) r=actualMaxReal α g x→
      H x=vectorBallAvg F (x+(α*r) • z) r)
    (hSelect:∀n,(actualMaxReal (αs n) (gs n) x=gs n x∧Hs n x=0)∨
      ∃r:ℝ,0<r∧∃z:X d,‖z‖≤1∧ballAvg (gs n) (x+(αs n*r) • z) r=actualMaxReal (αs n) (gs n) x
      ∧Hs n x=vectorBallAvg (Fs n) (x+(αs n*r) • z) r)
    (hStrongG:strongApproxValue g x (g x))
    (hStrongF:Tendsto (fun r:ℝ=>posBallAvg (fun y=>ENNReal.ofReal ‖F y-F x‖) x r) (𝓝[>] 0) (𝓝 0))
    (hFinG:∀n,posMax A (fun y=>ENNReal.ofReal |gs n y-g y|) x≠⊤)
    (hFinF:∀n,posMax A (fun y=>ENNReal.ofReal ‖Fs n y-F y‖) x≠⊤)
    (hErrG:Tendsto (fun n=>actualMaxReal A (fun y=>|gs n y-g y|) x) atTop (𝓝 0))
    (hErrF:Tendsto (fun n=>actualMaxReal A (fun y=>‖Fs n y-F y‖) x) atTop (𝓝 0)):
    Tendsto (fun n=>Hs n x) atTop (𝓝 (H x)):=by
  let U:=actualMaxReal α g x
  let Un:=fun n=>actualMaxReal (αs n) (gs n) x
  let s:=fun p:ℝ×X d=>ballAvg g (x+(α*p.1) • p.2) p.1
  let v:=fun p:ℝ×X d=>vectorBallAvg F (x+(α*p.1) • p.2) p.1
  let sn:=fun n (p:ℝ×X d)=>ballAvg (gs n) (x+(αs n*p.1) • p.2) p.1
  let vn:=fun n (p:ℝ×X d)=>vectorBallAvg (Fs n) (x+(αs n*p.1) • p.2) p.1
  have hSel(n:ℕ):(Un n=gs n x∧Hs n x=0)∨∃p:ℝ×X d,0<p.1∧‖p.2‖≤1∧Un n=sn n p∧Hs n x=vn n p:=by
    obtain h|⟨r,hr,z,hz,he,hv⟩:=hSelect n
    · exact Or.inl h
    · exact Or.inr ⟨(r,z),hr,hz,he.symm,hv⟩
  apply pointwise_max_compactness U (g x) (H x) Un (fun n=>gs n x) (fun n=>Hs n x) s v sn vn hU hgT
    (fun he=>(hContact he).2) hSel
  · intro p hp hz he
    exact (hMax p.1 hp p.2 hz he).symm
  · exact joint_sample_stability hg hF gs Fs hgs hFs hG hV αs hαT x
  · intro ε hε
    by_cases he:U=g x
    · obtain ⟨t,ht,hT⟩:=joint_small_vector_sample hF.1 Fs hFs x hA αs hαs hStrongF hFinF hErrF ε hε
      refine ⟨t,ht,?_⟩
      filter_upwards [hT] with n hn p hp hpt hz _
      have h:=hn p hp hpt hz
      simpa only [vn,(hContact he).1,(hContact he).2] using h
    · have hStrict:g x<U:=hLower.lt_of_ne (Ne.symm he)
      let δ:ℝ:=(U-g x)/3
      have hδ:0<δ:=by unfold δ;linarith
      obtain ⟨t,ht,hT⟩:=joint_small_scalar_sample hg gs hgs x hA αs hαs hStrongG hFinG hErrG δ hδ
      refine ⟨t,ht,?_⟩
      filter_upwards [hT,hU.eventually (Ioi_mem_nhds (show U-δ<U by linarith))] with n htN hUn p hp hpt hz hEq
      have hB:=htN p hp hpt hz
      change |sn n p-g x|<δ at hB
      rw [←hEq] at hB
      have hB':Un n-g x<δ:=(le_abs_self _).trans_lt hB
      change U-δ<Un n at hUn
      exfalso
      unfold δ at *
      linarith
  · intro ε hε
    have hM:∀ᶠ n in atTop,∫y,gs n y≤(∫y,g y)+1:=by
      have hT:Tendsto (fun n=>∫y,‖gs n y-g y‖) atTop (𝓝 0):=by simpa only [Real.norm_eq_abs] using hG
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hNs _ _),abs_of_nonneg (hN _)] using
        uniform_integral_norm_budget hg gs hgs hT
    by_cases he:U=0
    · have hg0:g x=0:=le_antisymm (he ▸ hLower) (hN x)
      have hH0:H x=0:=(hContact (he.trans hg0.symm)).2
      obtain ⟨R,hR,hT⟩:=large_vector_samples_small hFs (show 0≤(∫y,‖F y‖)+1 by positivity)
        (uniform_integral_norm_budget hF.1 Fs hFs hV) ε hε
      refine ⟨R,hR,?_⟩
      filter_upwards [hT] with n hn p hpR hz _
      simpa only [vn,hH0,sub_zero] using hn p.1 hpR (x+(αs n*p.1) • p.2)
    · have hUpos:0<U:=(show 0≤ U from ENNReal.toReal_nonneg).lt_of_ne (Ne.symm he)
      obtain ⟨R,hR,hT⟩:=large_scalar_samples_small hgs hNs (show 0≤(∫y,g y)+1 by linarith [show 0 ≤ ∫y,g y ∂volume from integral_nonneg hN])
        hM (U/2) (half_pos hUpos)
      refine ⟨R,hR,?_⟩
      filter_upwards [hT,hU.eventually (Ioi_mem_nhds (show U/2<U by linarith))] with n hn hUn p hpR hz hEq
      have hB:=hn p.1 hpR (x+(αs n*p.1) • p.2)
      change sn n p<U/2 at hB
      rw [←hEq] at hB
      exact False.elim ((not_lt_of_ge hUn.le) hB)

end
end R17

end

/-! ## R17.WeakMaxSubsequence -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}[Nonempty (Fin d)]

theorem actual_max_error_inMeasure {A:ℝ}(hA:0≤ A)(E:ℕ→X d→ℝ)
    (hi:∀n,Integrable (E n) volume)(hN:∀n x,0≤ E n x)
    (hT:Tendsto (fun n=>∫x,E n x) atTop (𝓝 0)):
    TendstoInMeasure volume (fun n=>actualMaxReal A (E n)) atTop (fun _=>0):=by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let c:=ENNReal.ofReal (ε/2)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (half_pos hε)
  have hd:0<d:=by simpa using Fintype.card_pos (α:=Fin d)
  let C:=ENNReal.ofReal ((1+A)^d)*(3:ℝ≥0∞)^d
  have hC:C≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have hcf:c≠⊤:=ENNReal.ofReal_ne_top
  have hCt:C/c≠⊤:=ENNReal.div_ne_top hC hc.ne'
  have hL:Tendsto (fun n=>(C/c)*ENNReal.ofReal (∫x,E n x)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using (ENNReal.continuous_const_mul hCt).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _=>zero_le)
  intro n
  have hI:∫⁻x,ENNReal.ofReal (E n x)=ENNReal.ofReal (∫x,E n x):=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hN n))).symm
  have hif:(∫⁻x,ENNReal.ofReal (E n x))≠⊤:=hI.trans_ne ENNReal.ofReal_ne_top
  have hB:=aperture_weak_11 hd hA (fun x=>ENNReal.ofReal (E n x)) hif hc hcf
  have hsub:{x:X d|ε≤ dist (actualMaxReal A (E n) x) 0}⊆{x|c<posMax A (fun y=>ENNReal.ofReal (E n y)) x}:=by
    intro x hx
    have h0:0≤ actualMaxReal A (E n) x:=ENNReal.toReal_nonneg
    change ε≤ dist (actualMaxReal A (E n) x) 0 at hx
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg h0] at hx
    have hlt:ε/2<actualMaxReal A (E n) x:=(half_lt_self hε).trans_le hx
    exact ((ENNReal.ofReal_lt_ofReal_iff ((half_pos hε).trans hlt)).mpr hlt).trans_le ENNReal.ofReal_toReal_le
  refine (measure_mono hsub).trans (hB.trans_eq ?_)
  rw [hI]
  change C*ENNReal.ofReal (∫x,E n x)/c=(C/c)*ENNReal.ofReal (∫x,E n x)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

lemma actual_max_real_mono_ae {A:ℝ}{f g:X d→ℝ}(h:∀x,f x≤ g x)
    (x:X d)(hFin:posMax A (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    actualMaxReal A f x≤ actualMaxReal A g x:=
  ENNReal.toReal_mono hFin (posMax_pointwise_mono (fun y=>ENNReal.ofReal_le_ofReal (h y)) A x)

theorem actual_joint_error_subsequence {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hF:Integrable F volume)
    (gs:ℕ→X d→ℝ)(Fs:ℕ→X d→X d)(hgs:∀n,Integrable (gs n) volume)(hFs:∀n,Integrable (Fs n) volume)
    (hG:Tendsto (fun n=>∫y,|gs n y-g y|) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0))
    {A:ℝ}(hA:0≤ A):
    ∃ k:ℕ→ℕ,StrictMono k ∧∀ᵐx∂(volume:Measure (X d)),
      Tendsto (fun n=>gs (k n) x) atTop (𝓝 (g x)) ∧
      Tendsto (fun n=>actualMaxReal A (fun y=>|gs (k n) y-g y|) x) atTop (𝓝 0) ∧
      Tendsto (fun n=>actualMaxReal A (fun y=>‖Fs (k n) y-F y‖) x) atTop (𝓝 0) ∧
      (∀n,posMax A (fun y=>ENNReal.ofReal |gs (k n) y-g y|) x≠⊤) ∧
      (∀n,posMax A (fun y=>ENNReal.ofReal ‖Fs (k n) y-F y‖) x≠⊤):=by
  let E:=fun n (y:X d)=>|gs n y-g y|+‖Fs n y-F y‖
  have hEi(n:ℕ):Integrable (E n) volume:=((hgs n).sub hg).abs.add ((hFs n).sub hF).norm
  have hN(n:ℕ)(y:X d):0≤ E n y:=by unfold E;positivity
  have hET:Tendsto (fun n=>∫x,E n x) atTop (𝓝 0):=by
    have H(n:ℕ):(∫x,E n x)=(∫x,|gs n x-g x|)+(∫x,‖Fs n x-F x‖):=by
      exact integral_add (show Integrable (fun x=>|gs n x-g x|) volume from ((hgs n).sub hg).abs)
        (show Integrable (fun x=>‖Fs n x-F x‖) volume from ((hFs n).sub hF).norm)
    simpa only [H,zero_add] using hG.add hV
  obtain ⟨k,hk,hT⟩:=(actual_max_error_inMeasure hA E hEi hN hET).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  have hFin:∀ᵐx∂(volume:Measure (X d)),∀n,posMax A (fun y=>ENNReal.ofReal (E (k n) y)) x≠⊤:=
    ae_all_iff.mpr fun n=>posMax_nonnegative_ae_finite hA (hEi (k n)) (hN (k n))
  have hLower:∀ᵐx∂(volume:Measure (X d)),∀n,ENNReal.ofReal (E (k n) x)≤ posMax A (fun y=>ENNReal.ofReal (E (k n) y)) x:=
    ae_all_iff.mpr fun n=>posMax_ge_input_ae (hEi (k n)) (hN (k n)) hA
  filter_upwards [hT,hFin,hLower] with x hx hfin hl
  have hLE(n:ℕ):|gs (k n) x-g x|≤ actualMaxReal A (E (k n)) x:=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (by simpa only [actualMaxReal,ENNReal.toReal_ofReal (hN (k n) x)] using ENNReal.toReal_mono (hfin n) (hl n))
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>norm_nonneg _) hLE
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>ENNReal.toReal_nonneg)
      (fun n=>actual_max_real_mono_ae (fun y=>le_add_of_nonneg_right (norm_nonneg _)) x (hfin n))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>ENNReal.toReal_nonneg)
      (fun n=>actual_max_real_mono_ae (fun y=>le_add_of_nonneg_left (abs_nonneg _)) x (hfin n))
  · intro n
    exact ne_top_of_le_ne_top (hfin n) (posMax_pointwise_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg (Fs (k n) y-F y)))) A x)
  · intro n
    exact ne_top_of_le_ne_top (hfin n) (posMax_pointwise_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (abs_nonneg (gs (k n) y-g y)))) A x)

end
end R17

end

/-! ## R17.JointGradientAE -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ}[Nonempty (Fin d)]

theorem actual_max_contact_or_pair {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hm:Measurable g)(hN:∀y,0≤ g y)(hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ∀ᵐ x∂(volume:Measure (X d)),
      (actualMaxReal α g x=g x∧H x=0)∨
        ∃r:ℝ,0<r∧∃z:X d,‖z‖≤1∧ballAvg g (x+(α*r) • z) r=actualMaxReal α g x∧
          H x=vectorBallAvg F (x+(α*r) • z) r:=by
  filter_upwards [actual_max_every_pair_gradient hg hN hF hmF hα hUloc hH hmH,
    actual_max_contact_gradient_zero hg hm hN hF hmF hα hUloc hH hmH,
    actualStrongApprox_lebesgue_ae hg.locallyIntegrable,
    posMax_nonnegative_ae_finite hα.le hg hN,posMax_ge_input_ae hg hN hα.le] with x hPair hZero hStrong hFin hLower
  by_cases he:actualMaxReal α g x=g x
  · exact Or.inl ⟨he,(hZero he).2⟩
  · have hLower':g x≤ actualMaxReal α g x:=by
      simpa only [actualMaxReal,ENNReal.toReal_ofReal (hN x)] using ENNReal.toReal_mono hFin hLower
    obtain ⟨r,hr,z,hz,hMax⟩:=strict_actual_maximizing_pair hg hm hN hF hα x hStrong
      (hLower'.lt_of_ne (Ne.symm he))
    exact Or.inr ⟨r,hr,z,hz,hMax,hPair r hr z hz hMax⟩

lemma actual_joint_value_at_good_point {g:X d→ℝ}(hm:Measurable g)(hN:∀x,0≤ g x)
    (gs:ℕ→X d→ℝ)(hms:∀n,Measurable (gs n))(hNs:∀n x,0≤ gs n x)
    {A α:ℝ}(hα:0<α)(hαA:α≤ A)(αs:ℕ→ℝ)(hαs:∀n,0<αs n∧αs n≤ A)
    (hαT:Tendsto αs atTop (𝓝 α))(x:X d)
    (hFin:posMax A (fun y=>ENNReal.ofReal (g y)) x≠⊤)
    (hFins:∀n,posMax A (fun y=>ENNReal.ofReal (gs n y)) x≠⊤)
    (hFinErr:∀n,posMax A (fun y=>ENNReal.ofReal |gs n y-g y|) x≠⊤)
    (hErr:Tendsto (fun n=>actualMaxReal A (fun y=>|gs n y-g y|) x) atTop (𝓝 0)):
    Tendsto (fun n=>actualMaxReal (αs n) (gs n) x) atTop (𝓝 (actualMaxReal α g x)):=by
  have hT:Tendsto (fun n=>|actualMaxReal (αs n) (gs n) x-actualMaxReal α g x|) atTop (𝓝 0):=by
    have hAperture:Tendsto (fun n=>((max (αs n/α) (α/αs n))^d-1)*actualMaxReal A g x) atTop (𝓝 0):=by
      have h1:Tendsto (fun n=>αs n/α) atTop (𝓝 1):=by simpa [hα.ne'] using hαT.div_const α
      have h2:Tendsto (fun n=>α/αs n) atTop (𝓝 1):=by
        have H := (tendsto_const_nhds (x:=α)).div hαT hα.ne'
        change Tendsto (fun n=>α/αs n) atTop (𝓝 (α/α)) at H
        simpa only [div_self hα.ne'] using H
      simpa only [max_self,one_pow,sub_self,zero_mul] using (((h1.max h2).pow d).sub_const 1).mul_const (actualMaxReal A g x)
    have hB:Tendsto (fun n=>actualMaxReal A (fun y=>|gs n y-g y|) x+
      ((max (αs n/α) (α/αs n))^d-1)*actualMaxReal A g x) atTop (𝓝 0):=by simpa using hErr.add hAperture
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _=>abs_nonneg _)
    intro n
    have hF:posMax (αs n) (fun y=>ENNReal.ofReal (gs n y)) x≠⊤:=ne_top_of_le_ne_top (hFins n) (posMax_mono_alpha (hαs n).2 _ x)
    have hG:posMax (αs n) (fun y=>ENNReal.ofReal (g y)) x≠⊤:=ne_top_of_le_ne_top hFin (posMax_mono_alpha (hαs n).2 _ x)
    have hD:posMax (αs n) (fun y=>ENNReal.ofReal |gs n y-g y|) x≠⊤:=ne_top_of_le_ne_top (hFinErr n) (posMax_mono_alpha (hαs n).2 _ x)
    have hD' := maxReal_input_difference (hms n) hm (hNs n) hN x hF hG hD
    have hD'' : actualMaxReal (αs n) (fun y=>|gs n y-g y|) x≤ actualMaxReal A (fun y=>|gs n y-g y|) x:=
      ENNReal.toReal_mono (hFinErr n) (posMax_mono_alpha (hαs n).2 _ x)
    have hA':=maxReal_aperture_difference hα (hαs n).1 hαA (hαs n).2 g x hFin
    exact (abs_sub_le _ (actualMaxReal (αs n) g x) _).trans (add_le_add (hD'.trans hD'') hA')
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hT))

theorem actual_joint_gradient_ae_subsequence
    {g:X d→ℝ}{F H:X d→X d}(hg:Integrable g volume)(hm:Measurable g)(hN:∀x,0≤ g x)
    (hF:WeakGradient g F)(hmF:Measurable F)
    {A α:ℝ}(hα:0<α)(hαA:α≤ A)(αs:ℕ→ℝ)(hαs:∀n,0<αs n∧αs n≤ A)(hαT:Tendsto αs atTop (𝓝 α))
    (gs:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)
    (hgs:∀n,Integrable (gs n) volume)(hms:∀n,Measurable (gs n))(hNs:∀n x,0≤ gs n x)
    (hFs:∀n,WeakGradient (gs n) (Fs n))(hmFs:∀n,Measurable (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (gs n)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (gs n)) (Hs n))(hmHs:∀n,Measurable (Hs n))
    (hG:Tendsto (fun n=>∫y,|gs n y-g y|) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    ∃k:ℕ→ℕ,StrictMono k∧∀ᵐx∂(volume:Measure (X d)),
      Tendsto (fun n=>Hs (k n) x) atTop (𝓝 (H x)):=by
  have hA:0≤ A:=hα.le.trans hαA
  obtain ⟨k,hk,hE⟩:=actual_joint_error_subsequence hg hF.1 gs Fs hgs (fun n=>(hFs n).1) hG hV hA
  refine ⟨k,hk,?_⟩
  have hS:∀ᵐx∂(volume:Measure (X d)),∀n,(actualMaxReal (αs (k n)) (gs (k n)) x=gs (k n) x∧Hs (k n) x=0)∨
      ∃r:ℝ,0<r∧∃z:X d,‖z‖≤1∧ballAvg (gs (k n)) (x+(αs (k n)*r) • z) r=actualMaxReal (αs (k n)) (gs (k n)) x∧
      Hs (k n) x=vectorBallAvg (Fs (k n)) (x+(αs (k n)*r) • z) r:=
    ae_all_iff.mpr fun n=>actual_max_contact_or_pair (hgs (k n)) (hms (k n)) (hNs (k n)) (hFs (k n)) (hmFs (k n))
      (hαs (k n)).1 (hUsloc (k n)) (hHs (k n)) (hmHs (k n))
  have hFinS:∀ᵐx∂(volume:Measure (X d)),∀n,posMax A (fun y=>ENNReal.ofReal (gs (k n) y)) x≠⊤:=
    ae_all_iff.mpr fun n=>posMax_nonnegative_ae_finite hA (hgs (k n)) (hNs (k n))
  filter_upwards [hE,hS,hFinS,posMax_nonnegative_ae_finite hA hg hN,
    actual_max_contact_gradient_zero hg hm hN hF hmF hα hUloc hH hmH,
    actual_max_every_pair_gradient hg hN hF hmF hα hUloc hH hmH,
    actualStrongApprox_lebesgue_ae hg.locallyIntegrable,actual_vector_strong_ae hF.1,
    posMax_ge_input_ae hg hN hα.le] with x hx hSel hSfin hfin hC hM hSG hSF hL
  have hLower:g x≤ actualMaxReal α g x:=by
    have HF:=ne_top_of_le_ne_top hfin (posMax_mono_alpha hαA (fun y=>ENNReal.ofReal (g y)) x)
    simpa only [actualMaxReal,ENNReal.toReal_ofReal (hN x)] using ENNReal.toReal_mono HF hL
  have hU:=actual_joint_value_at_good_point hm hN (gs∘k) (fun n=>hms (k n)) (fun n=>hNs (k n))
    hα hαA (αs∘k) (fun n=>hαs (k n)) (hαT.comp hk.tendsto_atTop) x hfin hSfin hx.2.2.2.1 hx.2.1
  exact actual_joint_gradient_point hg hF hN (gs∘k) (Fs∘k) (Hs∘k)
    (fun n=>hgs (k n)) (fun n=>(hFs (k n)).1) (fun n=>hNs (k n))
    (hG.comp hk.tendsto_atTop) (hV.comp hk.tendsto_atTop) hA (αs∘k) (fun n=>⟨(hαs (k n)).1.le,(hαs (k n)).2⟩)
    (hαT.comp hk.tendsto_atTop) x hU hx.1 hLower hC hM hSel hSG hSF hx.2.2.2.1 hx.2.2.2.2 hx.2.1 hx.2.2.1

end
end R17

end

/-! ## R17.WeakGradientAbsolute -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}[Nonempty (Fin d)]

def signedAbsGradient (u:X d→ℝ)(F:X d→X d)(x:X d):X d:=
  if 0≤ u x then F x else -F x

lemma signedAbsGradient_measurable {u:X d→ℝ}{F:X d→X d}(hu:Measurable u)(hF:Measurable F):
    Measurable (signedAbsGradient u F):=hF.ite (measurableSet_le measurable_const hu) hF.neg

lemma signedAbsGradient_norm (u:X d→ℝ)(F:X d→X d)(x:X d):
    ‖signedAbsGradient u F x‖=‖F x‖:=by unfold signedAbsGradient;split_ifs <;> simp

lemma WeakGradient.congr_ae_field {u:X d→ℝ}{F H:X d→X d}(hF:WeakGradient u F)
    (hFH:F=ᵐ[(volume:Measure (X d))]H):WeakGradient u H:=by
  refine ⟨hF.1.congr hFH,?_⟩
  intro φ hφ hK v
  rw [hF.2 φ hφ hK v]
  apply integral_congr_ae
  filter_upwards [hFH] with x hx
  rw [hx]

lemma WeakGradient.neg {u:X d→ℝ}{F:X d→X d}(hF:WeakGradient u F):
    WeakGradient (fun x=> -u x) (fun x=> -F x):=by
  refine ⟨hF.1.neg,?_⟩
  intro φ hφ hK v
  simp_rw [neg_mul,inner_neg_left,mul_neg,integral_neg,neg_neg]
  linarith [hF.2 φ hφ hK v]

/-- Absolute-value chain rule by true BV absolute continuity and actual
distributional locality on the positive and negative sets. -/
theorem actual_weakGradient_abs {u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hm:Measurable u)(hF:WeakGradient u F)(hmF:Measurable F):
    WeakGradient (fun x=>|u x|) (signedAbsGradient u F):=by
  let G:=densityPolar volume F hmF hF.1 hF.2
  obtain ⟨K,hK⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  have hKAC:K.mass≪volume:=hK.trans (withDensity_absolutelyContinuous _ _)
  obtain ⟨_,V,hVi,_,hIBP⟩:=actualW11_of_ac_polar hu.abs.locallyIntegrable K hKAC
  let W:=hVi.1.mk V
  have hWV:V=ᵐ[(volume:Measure (X d))]W:=hVi.1.ae_eq_mk
  have hW:WeakGradient (fun x=>|u x|) W:=(show WeakGradient (fun x=>|u x|) V from ⟨hVi,hIBP⟩).congr_ae_field hWV
  have hmW:Measurable W:=hVi.1.stronglyMeasurable_mk.measurable
  let P:Set (X d):={x|0≤ u x}
  let N:Set (X d):={x|u x<0}
  have hP:MeasurableSet P:=measurableSet_le measurable_const hm
  have hN:MeasurableSet N:=measurableSet_lt hm measurable_const
  have hWP:=weakGradient_eq_on_contact hu.abs.locallyIntegrable hu.locallyIntegrable hW hF hmW hmF hP
    (ae_restrict_of_forall_mem hP fun x hx=>abs_of_nonneg hx)
  have hWN:=weakGradient_eq_on_contact hu.abs.locallyIntegrable hu.neg.locallyIntegrable hW hF.neg hmW hmF.neg hN
    (ae_restrict_of_forall_mem hN fun x hx=>abs_of_neg hx)
  apply hW.congr_ae_field
  filter_upwards [(ae_restrict_iff' hP).mp hWP,(ae_restrict_iff' hN).mp hWN] with x hp hn
  unfold signedAbsGradient
  split_ifs with hx
  · exact hp hx
  · exact hn (lt_of_not_ge hx)

lemma weakGradient_zero_on_value_zero {u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hm:Measurable u)(hF:WeakGradient u F)(hmF:Measurable F):
    ∀ᵐ x∂(volume:Measure (X d)),u x=0→F x=0:=by
  let Z:Set (X d):={x|u x=0}
  have hZ:MeasurableSet Z:=measurableSet_eq_fun hm measurable_const
  have h0:WeakGradient (fun _:X d=>(0:ℝ)) (fun _:X d=>(0:X d)):=⟨integrable_zero _ _ _,by intro φ hφ hK v;simp⟩
  exact (ae_restrict_iff' hZ).mp (weakGradient_eq_on_contact hu.locallyIntegrable (locallyIntegrable_const 0)
    hF h0 hmF measurable_const hZ (ae_restrict_of_forall_mem hZ fun _ hx=>hx))

end
end R17

end

/-! ## R17.StrongAbsoluteGradient -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}[Nonempty (Fin d)]

lemma signedAbsGradient_same_sign_norm (u:X d→ℝ)(F H:X d→X d)(x:X d):
    ‖signedAbsGradient u F x-signedAbsGradient u H x‖=‖F x-H x‖:=by
  unfold signedAbsGradient
  split_ifs
  · rfl
  · rw [show -F x - -H x = -(F x-H x) by abel,norm_neg]

theorem actual_strong_abs_gradient {u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hm:Measurable u)(hF:WeakGradient u F)(hmF:Measurable F)
    (us:ℕ→X d→ℝ)(Fs:ℕ→X d→X d)(hus:∀n,Integrable (us n) volume)
    (hms:∀n,Measurable (us n))(hFs:∀n,Integrable (Fs n) volume)(hmFs:∀n,Measurable (Fs n))
    (huT:Tendsto (fun n=>∫x,|us n x-u x|) atTop (𝓝 0))
    (hFT:Tendsto (fun n=>∫x,‖Fs n x-F x‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫x,‖signedAbsGradient (us n) (Fs n) x-signedAbsGradient u F x‖) atTop (𝓝 0):=by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨k,hk,hE⟩:=actual_joint_error_subsequence hu hF.1 (us∘ns) (Fs∘ns)
    (fun n=>hus (ns n)) (fun n=>hFs (ns n)) (huT.comp hns) (hFT.comp hns) (A:=0) le_rfl
  refine ⟨k,?_⟩
  let j:=ns∘k
  have hj:Tendsto j atTop atTop:=hns.comp hk.tendsto_atTop
  let e:=fun n x=>‖signedAbsGradient (us (j n)) F x-signedAbsGradient u F x‖
  have heM(n:ℕ):Measurable (e n):=
    ((signedAbsGradient_measurable (hms (j n)) hmF).sub (signedAbsGradient_measurable hm hmF)).norm
  have heD(n:ℕ)(x:X d):e n x≤2*‖F x‖:=by
    unfold e
    refine (norm_sub_le _ _).trans ?_
    rw [signedAbsGradient_norm,signedAbsGradient_norm]
    ring_nf
    rfl
  have heI:Integrable (fun x=>2*‖F x‖) volume:=hF.1.norm.const_mul 2
  have heI'(n:ℕ):Integrable (e n) volume:=heI.mono' (heM n).aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact heD n x)
  have hAe:∀ᵐx∂(volume:Measure (X d)),Tendsto (fun n=>e n x) atTop (𝓝 0):=by
    filter_upwards [hE,weakGradient_zero_on_value_zero hu hm hF hmF] with x hx hZero
    have huT':Tendsto (fun n=>us (j n) x) atTop (𝓝 (u x)):=hx.1
    by_cases he:u x=0
    · have h0:=hZero he
      have hE:∀n,e n x=0:=by
        intro n
        unfold e signedAbsGradient
        rw [h0]
        split_ifs <;> simp
      simpa only [hE] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop))
    · rcases lt_or_gt_of_ne he with hneg|hpos
      · have hEv:∀ᶠ n in atTop,e n x=0:=by
          filter_upwards [huT'.eventually (Iio_mem_nhds hneg)] with n hn
          unfold e signedAbsGradient
          rw [if_neg (not_le_of_gt hn),if_neg (not_le_of_gt hneg),sub_self,norm_zero]
        exact tendsto_const_nhds.congr' (hEv.mono fun _ h=>h.symm)
      · have hEv:∀ᶠ n in atTop,e n x=0:=by
          filter_upwards [huT'.eventually (Ioi_mem_nhds hpos)] with n hn
          unfold e signedAbsGradient
          rw [if_pos hn.le,if_pos hpos.le,sub_self,norm_zero]
        exact tendsto_const_nhds.congr' (hEv.mono fun _ h=>h.symm)
  have hET:Tendsto (fun n=>∫x,e n x) atTop (𝓝 0):=by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun x=>2*‖F x‖)
      (fun n=>(heM n).aestronglyMeasurable) heI
      (fun n=>Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact heD n x) hAe
  have hT:Tendsto (fun n=>(∫x,‖Fs (j n) x-F x‖)+(∫x,e n x)) atTop (𝓝 0):=by
    simpa using (hFT.comp hj).add hET
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _=>integral_nonneg fun _=>norm_nonneg _)
  intro n
  change (∫x,‖signedAbsGradient (us (j n)) (Fs (j n)) x-signedAbsGradient u F x‖)≤(∫x,‖Fs (j n) x-F x‖)+(∫x,e n x)
  rw [←integral_add (show Integrable (fun x=>‖Fs (j n) x-F x‖) volume from ((hFs (j n)).sub hF.1).norm) (heI' n)]
  have hI:Integrable (fun x=>‖signedAbsGradient (us (j n)) (Fs (j n)) x-signedAbsGradient u F x‖) volume:=by
    have h1:Integrable (signedAbsGradient (us (j n)) (Fs (j n))) volume:=(hFs (j n)).norm.mono'
      (signedAbsGradient_measurable (hms (j n)) (hmFs (j n))).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [signedAbsGradient_norm])
    have h2:Integrable (signedAbsGradient u F) volume:=(actual_weakGradient_abs hu hm hF hmF).1
    exact (h1.sub h2).norm
  apply integral_mono hI (((hFs (j n)).sub hF.1).norm.add (heI' n))
  intro x
  unfold e
  have h:=dist_triangle (signedAbsGradient (us (j n)) (Fs (j n)) x)
    (signedAbsGradient (us (j n)) F x) (signedAbsGradient u F x)
  simp only [dist_eq_norm,signedAbsGradient_same_sign_norm] at h
  exact h

end
end R17

end

/-! ## R17.JointContinuityBridge -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ}[Nonempty (Fin d)]

/-- First, close the actual positive gradient limit using the independent
local/tail concentration theorem and the true subsequence receiver. -/
theorem actual_joint_positive_gradient_limit (hd:2≤ d){a A:ℝ}(ha:0<a)(hA:a≤ A)
    (hConc:∀P:JointConcentrationData (d:=d) a A,
      Tendsto (fun n=>∫x,‖P.Hj n x-P.H x‖) atTop (𝓝 0))
    {g:X d→ℝ}{F H:X d→X d}(hg:Integrable g volume)(hm:Measurable g)(hN:∀x,0≤ g x)
    (hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(haα:a≤α)(hαA:α≤ A)(αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤ A)(hαT:Tendsto αs atTop (𝓝 α))
    (gs:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)
    (hgs:∀n,Integrable (gs n) volume)(hms:∀n,Measurable (gs n))(hNs:∀n x,0≤ gs n x)
    (hFs:∀n,WeakGradient (gs n) (Fs n))(hmFs:∀n,Measurable (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (gs n)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (gs n)) (Hs n))(hmHs:∀n,Measurable (Hs n))
    (hG:Tendsto (fun n=>∫y,|gs n y-g y|) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫x,‖Hs n x-H x‖) atTop (𝓝 0):=by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨k,hk,hAe⟩:=actual_joint_gradient_ae_subsequence hg hm hN hF hmF (ha.trans_le haα) hαA (αs∘ns)
    (fun n=>⟨ha.trans_le (hαs (ns n)).1,(hαs (ns n)).2⟩) (hαT.comp hns)
    (gs∘ns) (Fs∘ns) (Hs∘ns) (fun n=>hgs (ns n)) (fun n=>hms (ns n)) (fun n=>hNs (ns n))
    (fun n=>hFs (ns n)) (fun n=>hmFs (ns n)) hUloc hH hmH (fun n=>hUsloc (ns n))
    (fun n=>hHs (ns n)) (fun n=>hmHs (ns n)) (hG.comp hns) (hV.comp hns)
  refine ⟨k,?_⟩
  let j:=ns∘k
  have hj:Tendsto j atTop atTop:=hns.comp hk.tendsto_atTop
  let P:JointConcentrationData (d:=d) a A:={
    α:=α,αj:=αs∘j,haα:=haα,hαA:=hαA,haj:=fun n=>(hαs (j n)).1,hAj:=fun n=>(hαs (j n)).2,
    hαT:=hαT.comp hj,
    g:=g,gj:=gs∘j,F:=F,Fj:=Fs∘j,H:=H,Hj:=Hs∘j,
    hg:=hg,hgj:=fun n=>hgs (j n),hm:=hm,hmj:=fun n=>hms (j n),
    hN:=hN,hNj:=fun n=>hNs (j n),
    hF:=hF,hFj:=fun n=>hFs (j n),hmF:=hmF,hmFj:=fun n=>hmFs (j n),
    hUloc:=hUloc,hUlocj:=fun n=>hUsloc (j n),
    hH:=hH,hHj:=fun n=>hHs (j n),hmH:=hmH,hmHj:=fun n=>hmHs (j n),
    hgT:=hG.comp hj,hFT:=hV.comp hj,hHT:=hAe}
  exact hConc P

lemma WeakGradient.congr_ae_input {u v:X d→ℝ}{F:X d→X d}(hF:WeakGradient u F)
    (hUV:u=ᵐ[(volume:Measure (X d))]v):WeakGradient v F:=by
  refine ⟨hF.1,?_⟩
  intro φ hφ hK w
  rw [←hF.2 φ hφ hK w]
  congr 1
  apply integral_congr_ae
  filter_upwards [hUV] with x hx
  rw [hx]

/-- Signed inputs, including arbitrary Lebesgue measurable representatives;
both values and gradients are cleaned only a.e., preserving actual
maximal operators pointwise by the exact all-ball equality. -/
theorem actual_joint_signed_gradient_limit (hd:2≤ d){a A:ℝ}(ha:0<a)(hA:a≤ A)
    (hConc:∀P:JointConcentrationData (d:=d) a A,
      Tendsto (fun n=>∫x,‖P.Hj n x-P.H x‖) atTop (𝓝 0))
    {u:X d→ℝ}{F H:X d→X d}(hu:Integrable u volume)(hF:WeakGradient u F)
    {α:ℝ}(haα:a≤α)(hαA:α≤ A)(αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤ A)(hαT:Tendsto αs atTop (𝓝 α))
    (us:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)(hus:∀n,Integrable (us n) volume)
    (hFs:∀n,WeakGradient (us n) (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α (fun y=>|u y|)) volume)
    (hH:WeakGradient (actualMaxReal α (fun y=>|u y|)) H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (fun y=>|us n y|)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (fun y=>|us n y|)) (Hs n))
    (huT:Tendsto (fun n=>∫y,|us n y-u y|) atTop (𝓝 0))
    (hFT:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫x,‖Hs n x-H x‖) atTop (𝓝 0):=by
  let v:=hu.1.mk u
  let vs:=fun n=>(hus n).1.mk (us n)
  let V:=hF.1.1.mk F
  let Vs:=fun n=>(hFs n).1.1.mk (Fs n)
  let W:=hH.1.1.mk H
  let Ws:=fun n=>(hHs n).1.1.mk (Hs n)
  have huv:u=ᵐ[(volume:Measure (X d))]v:=hu.1.ae_eq_mk
  have husv(n:ℕ):us n=ᵐ[(volume:Measure (X d))]vs n:=(hus n).1.ae_eq_mk
  have hFV:F=ᵐ[(volume:Measure (X d))]V:=hF.1.1.ae_eq_mk
  have hFsV(n:ℕ):Fs n=ᵐ[(volume:Measure (X d))]Vs n:=(hFs n).1.1.ae_eq_mk
  have hHW:H=ᵐ[(volume:Measure (X d))]W:=hH.1.1.ae_eq_mk
  have hHsW(n:ℕ):Hs n=ᵐ[(volume:Measure (X d))]Ws n:=(hHs n).1.1.ae_eq_mk
  have hv:Integrable v volume:=hu.congr huv
  have hvs(n:ℕ):Integrable (vs n) volume:=(hus n).congr (husv n)
  have hm:Measurable v:=hu.1.stronglyMeasurable_mk.measurable
  have hms(n:ℕ):Measurable (vs n):=(hus n).1.stronglyMeasurable_mk.measurable
  have hmV:Measurable V:=hF.1.1.stronglyMeasurable_mk.measurable
  have hmVs(n:ℕ):Measurable (Vs n):=(hFs n).1.1.stronglyMeasurable_mk.measurable
  have hmW:Measurable W:=hH.1.1.stronglyMeasurable_mk.measurable
  have hmWs(n:ℕ):Measurable (Ws n):=(hHs n).1.1.stronglyMeasurable_mk.measurable
  have hV:WeakGradient v V:=(hF.congr_ae_input huv).congr_ae_field hFV
  have hVs(n:ℕ):WeakGradient (vs n) (Vs n):=((hFs n).congr_ae_input (husv n)).congr_ae_field (hFsV n)
  have hM:actualMaxReal α (fun y=>|u y|)=actualMaxReal α (fun y=>|v y|):=by
    unfold actualMaxReal
    funext x
    exact congrArg ENNReal.toReal (congrFun (posMax_ae_congr_all (huv.fun_comp fun z=>ENNReal.ofReal |z|) α) x)
  have hMs(n:ℕ):actualMaxReal (αs n) (fun y=>|us n y|)=actualMaxReal (αs n) (fun y=>|vs n y|):=by
    unfold actualMaxReal
    funext x
    exact congrArg ENNReal.toReal (congrFun (posMax_ae_congr_all ((husv n).fun_comp fun z=>ENNReal.ofReal |z|) (αs n)) x)
  have hvT:Tendsto (fun n=>∫y,|vs n y-v y|) atTop (𝓝 0):=huT.congr fun n=>integral_congr_ae (((husv n).sub huv).fun_comp abs)
  have hVT:Tendsto (fun n=>∫y,‖Vs n y-V y‖) atTop (𝓝 0):=hFT.congr fun n=>integral_congr_ae (((hFsV n).sub hFV).fun_comp norm)
  have hW:WeakGradient (actualMaxReal α (fun y=>|v y|)) W:=hM ▸ hH.congr_ae_field hHW
  have hWs(n:ℕ):WeakGradient (actualMaxReal (αs n) (fun y=>|vs n y|)) (Ws n):=hMs n ▸ (hHs n).congr_ae_field (hHsW n)
  have hAbsT:Tendsto (fun n=>∫y,abs (abs (vs n y)-abs (v y))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvT (fun _=>integral_nonneg fun _=>abs_nonneg _)
    intro n
    exact integral_mono ((hvs n).abs.sub hv.abs).abs ((hvs n).sub hv).abs (fun _=>abs_abs_sub_abs_le_abs_sub _ _)
  have hAbsFT:=actual_strong_abs_gradient hv hm hV hmV vs Vs hvs hms (fun n=>(hVs n).1) hmVs hvT hVT
  have Hlim:=actual_joint_positive_gradient_limit hd ha hA hConc hv.abs hm.abs (fun _=>abs_nonneg _)
    (actual_weakGradient_abs hv hm hV hmV) (signedAbsGradient_measurable hm hmV)
    haα hαA αs hαs hαT (fun n y=>|vs n y|) (fun n=>signedAbsGradient (vs n) (Vs n)) Ws
    (fun n=>(hvs n).abs) (fun n=>(hms n).abs) (fun n y=>abs_nonneg _)
    (fun n=>actual_weakGradient_abs (hvs n) (hms n) (hVs n) (hmVs n))
    (fun n=>signedAbsGradient_measurable (hms n) (hmVs n))
    (hM ▸ hUloc) hW hmW (fun n=>hMs n ▸ hUsloc n) hWs hmWs hAbsT hAbsFT
  exact Hlim.congr fun n=>integral_congr_ae (((hHsW n).sub hHW).symm.fun_comp norm)

end
end R17

end

/-! ## R17.JointCompactConcentration -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)] {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

theorem JointConcentrationData.small_branch_mass (ha:0<a)(j k:ℕ)
    (S:PolarGradient univ (signedBand (Ioc 0 (R136.dyadicRadius k)) (P.αj j) (P.gj j)))
    (hS:LocallyIntegrable (signedBand (Ioc 0 (R136.dyadicRadius k)) (P.αj j) (P.gj j)) volume)
    {E:Set (X d)}(hE:MeasurableSet E):
    P.outputMassj j (E∩P.smallerSet j k)≤ S.mass E:=by
  let T:=E∩P.smallerSet j k
  let V:=T∩{x|P.Hj j x≠0}
  have hT:MeasurableSet T:=hE.inter (P.smallerSet_measurable ha j k)
  have hV:MeasurableSet V:=hT.inter ((measurableSet_eq_fun (P.hmHj j) measurable_const).compl)
  have hEq:P.outputMassj j T=P.outputMassj j V:=by
    have hZero:P.outputMassj j (T\V)=0:=by
      rw [P.outputMassj_apply _ (hT.diff hV)]
      have hZ:∀ᵐx∂(volume:Measure (X d)).restrict (T\V),ENNReal.ofReal ‖P.Hj j x‖=0:=by
        filter_upwards [ae_restrict_mem (μ:=volume) (hT.diff hV)] with x hx
        have he:P.Hj j x=0:=by
          by_contra h
          exact hx.2 ⟨hx.1,h⟩
        simp [he]
      rw [lintegral_congr_ae hZ,lintegral_zero]
    apply measure_congr
    have hh:∀ᵐx∂P.outputMassj j,x∉T\V:=by
      rw [ae_iff]
      change P.outputMassj j {x | ¬ ¬ x ∈ T\V} = 0
      simpa only [not_not,Set.setOf_mem_eq] using hZero
    filter_upwards [hh] with x hx
    exact ⟨fun h=>by_contra (fun hn=>hx ⟨h,hn⟩),fun h=>h.1⟩
  have hα:0≤ P.αj j:=ha.le.trans (P.haj j)
  have hFin:=posMax_nonnegative_ae_finite hα (P.hgj j) (P.hNj j)
  have hContact:∀ᵐx∂(volume:Measure (X d)).restrict V,
      actualMaxReal (P.αj j) (P.gj j) x=
      signedBand (Ioc 0 (R136.dyadicRadius k)) (P.αj j) (P.gj j) x:=by
    filter_upwards [ae_restrict_of_ae (P.actual_selection ha j),ae_restrict_of_ae hFin,
      ae_restrict_mem (μ:=volume) hV] with x hs hf hx
    obtain hz|⟨rr,hrr,z,hz,hMax,hOpt,q,hDiff⟩:=hs
    · exact (hx.2 hz).elim
    have hSmall:rr≤ R136.dyadicRadius k:=by
      apply le_of_not_gt
      intro h
      have HH:=largeMax_ge_avg (R136.dyadicRadius_pos k) (P.hgj j) x ((P.αj j*rr) • z) h.le
        (offset_admissible hα hrr hz)
      rw [hMax] at HH
      exact (not_lt_of_ge HH) hx.1.2
    exact (actual_max_smallBand_contact (P.hgj j) (P.hNj j) hα (R136.dyadicRadius_pos k)
      hrr hSmall x z hz hf hMax).symm
  have HH:=actualBV_ac_contact_mass_le (P.hUlocj j) hS (P.outputPolarj j) S
    (P.outputMassj_ac j) hV hContact
  change P.outputMassj j T≤ S.mass E
  rw [hEq]
  exact HH.trans (measure_mono (fun _ hx=>hx.1.1))

theorem JointConcentrationData.compact_budget (hd:2≤ d)(ha:0<a)(hA:a≤ A):
    ∃D:ℝ,0<D∧∀K:Set (X d),IsCompact K→∀η:ℝ,0<η→
      ∀ᶠj:ℕ in atTop,P.errorMass j K≤ ENNReal.ofReal D*P.inputMass K+ENNReal.ofReal η:=by
  obtain ⟨C,hC,HC⟩:=actual_smallBand_cube_local_BV hd a A ha hA
  obtain ⟨C0,hC0,HL⟩:=actual_signed_halfBands_BV d hd a A ha hA
  letI:=P.inputMass_finite
  refine ⟨C*(9:ℝ)^d,by positivity,?_⟩
  apply compact_concentration_budget P.inputMass P.inputMassj P.errorMass hC P.inputMass_stable
  intro s hs
  have hA0:0<A:=ha.trans_le hA
  obtain ⟨k,hk⟩:=(R136.dyadicRadius_tends.eventually (Iio_mem_nhds (show 0<s/(1+A) by positivity))).exists
  let t:=R136.dyadicRadius k
  have ht:0<t:=R136.dyadicRadius_pos k
  have hts:(1+A)*t≤ s:=by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity:0<1+A)).mp hk).le
  have hAll:∀j:ℕ,LocallyIntegrable (signedBand (Ioc 0 t) (P.αj j) (P.gj j)) volume ∧
      ∃S:PolarGradient univ (signedBand (Ioc 0 t) (P.αj j) (P.gj j)),
        S.mass univ≤ ENNReal.ofReal C0*P.inputMassj j univ:=
    fun j=>HL (P.αj j) (P.haj j) (P.hAj j) t ht (P.gj j) (P.hgj j) (P.inputPolarj j) _ (Or.inl rfl)
  choose S hS using fun j=>(hAll j).2
  refine ⟨fun j=>(S j).mass,?_,?_⟩
  · intro j c
    exact HC (P.αj j) (P.haj j) (P.hAj j) t ht (P.gj j) (P.hgj j)
      (P.inputPolarj j) (S j) c s hs hts
  · intro K hK η hη
    filter_upwards [P.error_split_eventually ha k K hK hη] with j hj
    exact (hj K hK.measurableSet subset_rfl).trans
      (add_le_add_left (P.small_branch_mass ha j k (S j) (hAll j).1 hK.measurableSet) _)
end
end R17

end

/-! ## R17.JointFineHelpers -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}[Nonempty (Fin d)] {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

lemma cube_subset_enlarged_ball (x:X d){R:ℝ}(hR:0<R):
    openCube x (3*R)⊆ball x (4*(d:ℝ)*R):=by
  intro y hy
  rw [mem_ball,dist_eq_norm]
  have H:‖y-x‖≤(d:ℝ)*(3*R):=by
    refine (euclidean_norm_le_coord_sum _).trans ?_
    simp only [PiLp.sub_apply]
    exact (Finset.sum_le_sum fun i _=>(hy i).le).trans_eq (by simp)
  have hd:0<(d:ℝ):=by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d))
  linarith [mul_pos hd hR]

lemma closedBall_half_subset_openCube (x:X d){R:ℝ}(hR:0<R):
    closedBall x (R/2)⊆openCube x R:=by
  intro y hy i
  have H:|y i-x i|≤‖y-x‖:=by simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) i
  rw [mem_closedBall,dist_eq_norm] at hy
  linarith

lemma local_cube_error_small {g:X d→ℝ}(hg:LocallyIntegrable g volume)(x:X d)
    (hL:strongApproxValue g x (g x)){κ:ℝ}(hκ:0<κ):
    ∀ᶠ R:ℝ in 𝓝[>] 0, (∫y in openCube x (3*R),|g y-g x|)≤κ*(volume (closedBall x (R/2))).toReal:=by
  let D:ℝ:=8*(d:ℝ)
  have hd:0<(d:ℝ):=by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d))
  have hD:0<D:=by unfold D;positivity
  have hT:Tendsto (fun R:ℝ=>4*(d:ℝ)*R) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x:=4*(d:ℝ))).mul (show Tendsto (fun R:ℝ=>R) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with R hR
      change 0<4*(d:ℝ)*R
      exact mul_pos (show 0<4*(d:ℝ) by positivity) (show 0<R from hR)
  have hLT:=ENNReal.tendsto_nhds_zero.mp (hL.comp hT) (ENNReal.ofReal (κ/D^d)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hLT,self_mem_nhdsWithin] with R hLR hR
  have hR0:0<R:=hR
  let r:=4*(d:ℝ)*R
  have hr:0<r:=by unfold r;positivity
  let v:=volume (ball x r)
  have hv:0<v:=measure_ball_pos volume _ hr
  have hvt:v≠⊤:=measure_ball_lt_top.ne
  have hV: v=ENNReal.ofReal (D^d)*volume (closedBall x (R/2)):=by
    unfold v r
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,volume_ball_scale x hr,volume_ball_scale x (by positivity:0<R/2)]
    have hh:(4*(d:ℝ)*R)^d=D^d*(R/2)^d:=by rw [←mul_pow];congr 1;unfold D;ring
    rw [hh,ENNReal.ofReal_mul (by positivity),mul_assoc]
  change (∫⁻y in ball x r,ENNReal.ofReal |g y-g x|)/v≤ ENNReal.ofReal (κ/D^d) at hLR
  have hB:(∫⁻y in ball x r,ENNReal.ofReal |g y-g x|)≤ ENNReal.ofReal κ*volume (closedBall x (R/2)):=by
    have HH:=(ENNReal.div_le_iff_le_mul (Or.inl hv.ne') (Or.inl hvt)).mp hLR
    rw [hV,←mul_assoc,←ENNReal.ofReal_mul (by positivity)] at HH
    have he:κ/D^d*D^d=κ:=div_mul_cancel₀ _ (pow_ne_zero _ hD.ne')
    rwa [he] at HH
  have hI:IntegrableOn (fun y=>|g y-g x|) (openCube x (3*R)) volume:=
    (localIntegrable_cube (datum_sub_const_locallyIntegrable hg (g x)) x _).abs
  have hE:ENNReal.ofReal (∫y in openCube x (3*R),|g y-g x|)≤ ENNReal.ofReal κ*volume (closedBall x (R/2)):=by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
    exact (lintegral_mono' (Measure.restrict_mono (cube_subset_enlarged_ball x hR0) le_rfl) le_rfl).trans hB
  have hF:ENNReal.ofReal κ*volume (closedBall x (R/2))≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  exact (by simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hκ.le,ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _)]
    using ENNReal.toReal_mono hF hE)

lemma JointConcentrationData.input_strict_ae (ha:0<a):
    ∀ᵐx∂P.inputMass,P.g x<actualMaxReal P.α P.g x:=by
  have hα:0<P.α:=ha.trans_le P.haα
  let G:=P.inputPolar
  let S:=strongContinuityLocus P.g
  have hL:∀ᵐx∂G.mass,strongApproxValue P.g x (P.g x):=P.inputMass_ac.ae_le (actualStrongApprox_lebesgue_ae P.hg.locallyIntegrable)
  have hSG:∀ᵐx∂G.mass,x∈S:=hL.mono fun x hx=>⟨P.g x,hx⟩
  have hR:G.mass.restrict S=G.mass:=Measure.restrict_eq_self_of_ae_mem hSG
  have hStrict:=actual_strongContinuity_strict_contact P.α hα P.hg P.hN G
  rw [show strongContinuityLocus P.g=S from rfl,hR] at hStrict
  filter_upwards [hL,hStrict,P.inputMass_ac.ae_le (posMax_nonnegative_ae_finite hα.le P.hg P.hN)] with x hx hxs hfin
  have he:P.g x=actualPreciseRep P.g x:=(strongApproxValue_eq_preciseRep P.hg x hx).symm
  rw [←he] at hxs
  exact (ENNReal.ofReal_lt_iff_lt_toReal (P.hN x) hfin).mp hxs

/-- Positive fixed-radius sample persists on a whole small cube after
L1 data and aperture perturbations, outside only the infinite-max null set. -/
lemma JointConcentrationData.strict_gap_neighborhood (ha:0<a)(x:X d)
    (hL:strongApproxValue P.g x (P.g x))(hStrict:P.g x<actualMaxReal P.α P.g x):
    ∃ ε ρ:ℝ,0<ε∧0<ρ∧∀R:ℝ,0<R→R<ρ→
      ∀ᶠj:ℕ in atTop,∀ᵐy∂(volume:Measure (X d)),y∈openCube x R→
        P.g x+2*ε<actualMaxReal (P.αj j) (P.gj j) y:=by
  obtain ⟨r,hr,z,hz,hMax⟩:=strict_actual_maximizing_pair P.hg P.hm P.hN P.hF (ha.trans_le P.haα) x hL hStrict
  let ε:ℝ:=(actualMaxReal P.α P.g x-P.g x)/4
  have hε:0<ε:=by unfold ε;linarith
  let c:=x+(P.α*r) • z
  have Hcont:ContinuousAt (fun c':X d=>ballAvg P.g c' r) c:=by
    have hc:Continuous (fun c':X d=>(c',r)):=continuous_id.prodMk continuous_const
    exact ContinuousAt.comp_of_eq (f:=fun c':X d=>(c',r)) (x:=c)
      (actual_ballAvg_joint_derivative P.hg P.hF (c,r) hr).continuousAt hc.continuousAt rfl
  obtain ⟨δ,hδ,Hδ⟩:=Metric.continuousAt_iff.mp Hcont ε hε
  have hd:0<(d:ℝ):=by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d))
  let ρ:=δ/(2*(d:ℝ))
  have hρ:0<ρ:=by unfold ρ;positivity
  refine ⟨ε,ρ,hε,hρ,?_⟩
  intro R hR hRρ
  let v:ℝ:=(volume (ball (0:X d) r)).toReal
  have hv:0<v:=ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hαL:=Metric.tendsto_atTop.mp P.hαT (δ/(2*r)) (by positivity)
  obtain ⟨N,hN⟩:=hαL
  filter_upwards [P.hgT.eventually (Iio_mem_nhds (show 0<ε*v by positivity)),eventually_ge_atTop N] with j hj hjN
  filter_upwards [posMax_nonnegative_ae_finite (ha.le.trans (P.haj j)) (P.hgj j) (P.hNj j)] with y hf hy
  let c':=y+(P.αj j*r) • z
  have hyD:‖y-x‖≤(d:ℝ)*R:=by
    refine (euclidean_norm_le_coord_sum _).trans ?_
    simp only [PiLp.sub_apply]
    exact (Finset.sum_le_sum fun i _=>(hy i).le).trans_eq (by simp)
  have hαD:‖((P.αj j-P.α)*r) • z‖<δ/2:=by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
    have H:=hN j hjN
    rw [Real.dist_eq] at H
    calc
      _≤|P.αj j-P.α| * r*1:=mul_le_mul_of_nonneg_left hz (by positivity)
      _<δ/2:=by rw [mul_one,←lt_div_iff₀ hr];convert H using 1;ring
  have hCdist:dist c' c<δ:=by
    rw [dist_eq_norm]
    have he:c'-c=(y-x)+((P.αj j-P.α)*r) • z:=by
      unfold c' c
      rw [sub_mul,sub_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    have H:(d:ℝ)*R<δ/2:=by
      have hh:=(lt_div_iff₀ (by positivity:0<2*(d:ℝ))).mp hRρ
      nlinarith
    linarith
  have H1:=Hδ hCdist
  rw [Real.dist_eq] at H1
  have H2:=ballAvg_sub_abs_le (z:=c') (s:=r) (P.hgj j).integrableOn P.hg.integrableOn
  have he:(volume (ball c' r)).toReal=v:=by unfold v;rw [volume_ball_scale c' hr,volume_ball_scale (0:X d) hr]
  rw [he] at H2
  have hSmall:(∫w in ball c' r,|P.gj j w-P.g w|)<ε*v:=
    (setIntegral_le_integral ((P.hgj j).sub P.hg).abs (Eventually.of_forall fun _=>abs_nonneg _)).trans_lt hj
  have H3:|ballAvg (P.gj j) c' r-ballAvg P.g c' r|<ε:=H2.trans_lt ((div_lt_iff₀ hv).mpr hSmall)
  have H4:=actual_sample_le_max (P.hgj j) (P.hNj j) (ha.le.trans (P.haj j)) hr y z hz hf
  change ballAvg (P.gj j) c' r≤ _ at H4
  change ballAvg P.g c r=actualMaxReal P.α P.g x at hMax
  have h1:=abs_lt.mp H1
  have h3:=abs_lt.mp H3
  unfold ε at *
  linarith
end
end R17

end
