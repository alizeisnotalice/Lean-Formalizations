module
public import R532.ActualCFJLZFreePiecesMultiplier
public import R532.ActualCFJLZProp26Final
public import R532.ActualCFJLZLogAbsorption

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem eventual_freeFrequencyPieces_card (L u₀:ℝ)(hL:1≤L)(hu:0<u₀):
    ∀ᶠK:ℝ in atTop,∀T:BetaFrequencyTree,T.branching≤L→T.H≤K→
      ∀R:Finset FrequencyNode,(∀J∈R,T.validNode J)→(R.card:ℝ)≤K^(u₀/4)→
      ((freeFrequencyPieces T R).card:ℝ)≤K^(u₀/2)/4:=by
  have h:=eventual_log_power_lt_rpow (4*(1+L*(1+1/Real.log 2))) 1 (u₀/4) (by positivity)
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with K h hK T hTL hHK R hR hC
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hLK:1≤Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK
  have hPow:1≤K^(u₀/4):=Real.one_le_rpow ((Real.one_le_exp (by norm_num:0≤(1:ℝ))).trans hK) (by positivity)
  have hDep:=T.depth_log_bound hK hHK
  have hCount:((freeFrequencyPieces T R).card:ℝ)≤1+(T.branching:ℝ)*T.depth*R.card:=by
    exact_mod_cast freeFrequencyPieces_count T R hR
  have hB:1+(T.branching:ℝ)*T.depth*R.card≤
      (1+L*(1+1/Real.log 2))*Real.log K*K^(u₀/4):=by
    have H:0≤(1+1/Real.log 2)*Real.log K:=by positivity [Real.log_pos (by norm_num:1<(2:ℝ))]
    have HH:T.depth≤(1+1/Real.log 2)*Real.log K:=by linarith
    calc
      _≤1+L*((1+1/Real.log 2)*Real.log K)*K^(u₀/4):=by gcongr
      _≤Real.log K*K^(u₀/4)+L*((1+1/Real.log 2)*Real.log K)*K^(u₀/4):=by
        gcongr;exact one_le_mul_of_one_le_of_one_le hLK hPow
      _=_:=by ring
  have H':(4*(1+L*(1+1/Real.log 2)))*(Real.log K) < K^(u₀/4):=by simpa using h
  have H:=mul_lt_mul_of_pos_right H' (Real.rpow_pos_of_pos hK0 (u₀/4))
  rw [←Real.rpow_add hK0,show u₀/4+u₀/4=u₀/2 by ring] at H
  linarith only [hCount,hB,H,show 4*((1+L*(1+1/Real.log 2))*Real.log K*K^(u₀/4))=
    4*(1+L*(1+1/Real.log 2))*Real.log K*K^(u₀/4) by ring]

/-- The actual complement partition has a large Fourier piece, and
all heavy intervals meeting that piece are outside all recorded
ancestors. This is the pointwise step just after Proposition 2.6. -/
theorem actual_large_free_piece (L u₀ p:ℝ)(hL:1≤L)(hu:0<u₀)(hp:0<p):
    ∀ᶠK:ℝ in atTop,∀T:BetaFrequencyTree,T.branching≤L→T.H≤K→2≤T.H→
      ∀(R D:Finset FrequencyNode)(hR:∀J∈R,T.validNode J)
      (hDis:(↑R:Set FrequencyNode).PairwiseDisjoint T.nodeInterval),
      (R.card:ℝ)≤K^(u₀/4)→
      ∀(φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
      (a:ℝ),1<a→a<5/4→(∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨h ξ=0)→
      ∀(z:Plane)(lam v:ℝ),0<lam→lam≤‖actualPhaseEvolution φ h (fun _=>1) z‖→
      (∑J∈R,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T J ξ:ℂ)) z‖)≤2*K^(-p)*lam→
      (∑I∈D.filter (fun I=>∀J∈R,¬T.ancestor I J),T.intervalScore φ h I z)≤K^(-v)*lam→
      ∃P∈freeFrequencyPieces T R,T.validNode P∧
        2*K^(-u₀/2)*lam≤‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T P ξ:ℂ)) z‖∧
        (∑I∈D.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),T.intervalScore φ h I z)≤K^(-v)*lam:=by
  have hSmall:∀ᶠK:ℝ in atTop,4≤K^p:=(tendsto_rpow_atTop hp).eventually (eventually_ge_atTop 4)
  filter_upwards [eventual_freeFrequencyPieces_card L u₀ hL hu,hSmall,eventually_ge_atTop (2:ℝ)] with K hCount hSmall hK T hTL hHK hH R D hR hDis hRcard φ h hφ hh hLp a ha ha' hSupp z lam v hlam hAmp hRecord hScore
  let f:=fun I=>actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z
  let P:=freeFrequencyPieces T R
  have hSmall':2*K^(-p)*lam≤lam/2:=by
    rw [Real.rpow_neg (by linarith :0≤K)]
    have hp':0<K^p:=Real.rpow_pos_of_pos (by linarith) _
    have H:2*(K^p)⁻¹≤1/2:=by
      rw [←div_eq_mul_inv]
      exact (div_le_iff₀ hp').mpr (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right H hlam.le]
  have hEq:=freeFrequencyPieces_partition_evolution T R hR hDis φ h hφ hh hLp ha ha' hH hSupp z
  change (∑I∈P,f I)+∑I∈R,f I=_ at hEq
  have hSum:lam/2≤∑I∈P,‖f I‖:=by
    have H:=norm_add_le (∑I∈P,f I) (∑I∈R,f I)
    rw [hEq] at H
    linarith only [hAmp,H,norm_sum_le P (fun I=>f I),norm_sum_le R (fun I=>f I),hRecord.trans hSmall']
  have hP:P.Nonempty:=by
    by_contra! hn
    have he:P=∅:=hn
    rw [he,Finset.sum_empty] at hSum
    linarith
  obtain ⟨I,hI,hMax⟩:=Finset.exists_max_image P (fun I=>‖f I‖) hP
  refine ⟨I,hI,freeFrequencyPieces_valid T R hI,?_,?_⟩
  · have H:=hCount T hTL hHK R hR hRcard
    have hh:∑J∈P,‖f J‖≤(P.card:ℝ)*‖f I‖:=by
      calc
        _≤∑J∈P,‖f I‖:=Finset.sum_le_sum hMax
        _=_:=by simp
    have hF:lam/2≤(K^(u₀/2)/4)*‖f I‖:=(hSum.trans hh).trans
      (mul_le_mul_of_nonneg_right H (norm_nonneg _))
    have hPos:0<K^(u₀/2):=Real.rpow_pos_of_pos (by linarith) _
    rw [show -u₀/2=-(u₀/2) by ring,Real.rpow_neg (by linarith :0≤K)]
    change 2*(K^(u₀/2))⁻¹*lam≤‖f I‖
    apply le_of_mul_le_mul_right _ hPos
    field_simp [hPos.ne']
    nlinarith only [hF]
  · apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun I=>T.intervalScore φ h I z) ?_ (fun _ _ _=>ENNReal.toReal_nonneg)) hScore
    intro J hJ
    exact freeFrequencyPieces_intersection_counted T R D hR I hI J (Finset.mem_filter.mp hJ).1 (Finset.mem_filter.mp hJ).2

end R532.CFJLZSelection
