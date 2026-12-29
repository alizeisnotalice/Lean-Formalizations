module
public import R532.ActualCFJLZBroadTests
public import R532.ActualCFJLZRecordSum
public import R532.ActualCFJLZLogAbsorption

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem actualMaximalRecords_radius (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(hη:0<η)
    (J:ℕ)(D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ)
    {I:FrequencyNode}(hI:I ∈ actualMaximalRecords T (θ:=θ) (η:=η) hK J D A q):
    1/T.H ≤ 1/T.scale I.1 ∧ 1/T.scale I.1<K^(-θ/η):=by
  have H:= (Finset.mem_filter.mp hI).1
  obtain ⟨g,hg,hi⟩:=Finset.mem_biUnion.mp H
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  exact T.deleteGroup_records_scale hK hη _ _ (List.mem_toFinset.mp hj)

theorem BetaFrequencyTree.depth_log_bound (T:BetaFrequencyTree){K:ℝ}(hK:Real.exp 1 ≤ K)(hHK:T.H ≤ K):
    (T.depth:ℝ)+1 ≤ (1+1/Real.log 2)*Real.log K:=by
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hlog:1 ≤ Real.log K:=by rw [←Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hK
  have hL:Real.log 2 ≤ Real.log T.branching:=Real.log_le_log (by norm_num) (by exact_mod_cast T.branching_ge)
  have hh:=Real.log_le_log T.H_pos hHK
  unfold BetaFrequencyTree.H at hh
  rw [Real.log_pow] at hh
  have hc:(T.depth:ℝ)*Real.log 2 ≤ Real.log K:=
    (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)).trans hh
  have h: (T.depth:ℝ) ≤ Real.log K/Real.log 2:=(le_div_iff₀ hlog2).mpr hc
  linarith only [h,hlog,show (1+1/Real.log 2)*Real.log K=Real.log K+Real.log K/Real.log 2 by ring]

theorem eventual_records_parent_scale (b θ η:ℝ)(hη:0<η)(hb:b<θ/η):
    ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree),T.H ≤ K → ∀{I:FrequencyNode},
      1/T.scale I.1<K^(-θ/η) → K⁻¹ ≤ 6/T.scale I.1∧6/T.scale I.1 ≤ K^(-b):=by
  have H:=eventually_ge_atTop (1:ℝ)
  have H':∀ᶠ K:ℝ in atTop,6 ≤ K^(θ/η-b):=(tendsto_rpow_atTop (sub_pos.mpr hb)).eventually (eventually_ge_atTop 6)
  filter_upwards [H,H'] with K hK hKlarge T hHK I hsmall
  have hK0:0<K:=by linarith
  have hA:=T.scale_pos I.1
  have hL:1/K ≤ 1/T.scale I.1:=one_div_le_one_div_of_le hA ((T.scale_le_H _).trans hHK)
  refine ⟨?_,?_⟩
  · rw [←one_div]
    linarith only [hL,show 0 ≤ 1/T.scale I.1 by positivity,show (6:ℝ)/T.scale I.1=6*(1/T.scale I.1) by ring]
  · have hT:=mul_le_mul_of_nonneg_right hKlarge (Real.rpow_nonneg hK0.le (-θ/η))
    rw [←Real.rpow_add hK0,show θ/η-b+(-θ/η)=-b by ring] at hT
    rw [show (6:ℝ)/T.scale I.1=6*(1/T.scale I.1) by ring]
    exact (mul_le_mul_of_nonneg_left hsmall.le (by norm_num)).trans hT

/-- Original (2.15) with actual parent tests and explicit power saving;
the dyadic amplitude class roster has a concrete logarithmic count. -/
theorem actual_records_broad_small (θ η γ b u₀ p Cj:ℝ)
    (hθ:0<θ)(hη:0<η)(hγ:η<γ)(hb:b<θ/η)(hu:η<u₀/4)
    (hp:0<p)(hps:p<θ*γ/η)(hCj:0 ≤ Cj):
    ∃C:ℕ → ℝ,(∀j,0<C j)∧
      ∀ᶠK:ℝ in atTop,∀(hK:2 ≤ K)(T:BetaFrequencyTree)(hHK:T.H ≤ K)
      (J:ℕ)(hJ:(J:ℝ) ≤ Cj*Real.log K)
      (D:Finset FrequencyNode)(hD:∀I ∈ D,T.validNode I)
      (A:FrequencyNode → ℝ)(q:ℝ)(φ:ℝ → ℝ)(h:ℝ → ℂ)(Q:Set Plane)(z:Plane)
      (hBroad:z ∈ actualBroadSet φ h Q K b γ C),
      ∃F:Finset FrequencyNode,
        F=actualMaximalRecords T (θ:=θ) (η:=η) (show 0<K by linarith) J D A q ∧
        (F.card:ℝ) ≤ K^(u₀/4) ∧
        (∑I ∈ F,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z‖) ≤ 
          K^(-p)*‖actualPhaseEvolution φ h (fun _=>1) z‖ :=by
  obtain ⟨C,hC,hParent⟩:=exists_treePartition_parent_tests
  refine ⟨C,hC,?_⟩
  let B₀:=25*(1+1/Real.log 2)^2*Cj*2
  have hB₀:0 ≤ B₀:=by unfold B₀;positivity [Real.log_pos (by norm_num:1<(2:ℝ))]
  have hScale:=eventual_records_parent_scale b θ η hη hb
  have hCount:=eventual_log_power_lt_rpow B₀ 4 (u₀/4-η) (sub_pos.mpr hu)
  have hSum:=eventual_log_power_lt_rpow ((6:ℝ)^γ*B₀) 4 (θ*γ/η-p) (sub_pos.mpr hps)
  filter_upwards [hScale,hCount,hSum,eventually_ge_atTop (Real.exp 1)] with K hScale hCount hSum hLog hK T hHK J hJ D hD A q φ h Q z hBroad
  let hK0:0<K:=by linarith
  let F:=actualMaximalRecords T (θ:=θ) (η:=η) hK0 J D A q
  let B:=25*((T.depth+1:ℕ):ℝ)^2*J*(1+Real.log T.H)
  have hLK:1 ≤ Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hLog
  have hLH:Real.log T.H ≤ Real.log K:=Real.log_le_log T.H_pos hHK
  have hH1:1 ≤ T.H:=by rw [←T.scale_zero];exact T.scale_one_le _
  have hB:0 ≤ B:=by unfold B;positivity [Real.log_nonneg hH1]
  have hBbound:B ≤ B₀*(Real.log K)^(4:ℝ):=by
    have hDepth:=T.depth_log_bound hLog hHK
    have hDep:0 ≤ (T.depth:ℝ)+1:=by positivity
    have hDsq:=pow_le_pow_left₀ hDep hDepth 2
    have hLast:1+Real.log T.H ≤ 2*Real.log K:=by linarith
    unfold B B₀
    push_cast
    calc
      _ ≤ 25*((1+1/Real.log 2)*Real.log K)^2*J*(2*Real.log K):=by
        gcongr
        linarith [Real.log_nonneg hH1]
      _ ≤ 25*((1+1/Real.log 2)*Real.log K)^2*(Cj*Real.log K)*(2*Real.log K):=by gcongr
      _=_:=by rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast];ring
  have H:=actualMaximalRecords_budget T hK hHK hθ.le hη hγ J D hD A q
  dsimp at H
  refine ⟨F,rfl,?_,?_⟩
  · calc
      _ ≤ B*K^η:=H.1
      _ ≤ (B₀*(Real.log K)^(4:ℝ))*K^η:=mul_le_mul_of_nonneg_right hBbound (Real.rpow_nonneg hK0.le _)
      _ ≤ _:=by
        have HH:=mul_lt_mul_of_pos_right hCount (Real.rpow_pos_of_pos hK0 η)
        rw [←Real.rpow_add hK0,sub_add_cancel] at HH
        exact HH.le
  · let V:=‖actualPhaseEvolution φ h (fun _=>1) z‖
    have hPoint:∀I ∈ F,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z‖ ≤ 
        (6:ℝ)^γ*(1/T.scale I.1)^γ*V:=by
      intro I hi
      have hI:=actualGroupRecords_valid T hK0 J D hD A q I (Finset.mem_filter.mp hi).1
      have hR:=actualMaximalRecords_radius T hK0 hη J D A q hi
      have hS:=hScale T hHK hR.2
      have hTest:=hParent T I hI K b hK0 hHK hS.1 hS.2
      have hh:=hBroad.2 _ _ hTest
      rw [show (6:ℝ)/T.scale I.1=6*(1/T.scale I.1) by ring,Real.mul_rpow (by norm_num) (div_nonneg (by norm_num) (T.scale_pos I.1).le)] at hh
      exact hh
    calc
      _ ≤ ∑I ∈ F,(6:ℝ)^γ*(1/T.scale I.1)^γ*V:=Finset.sum_le_sum hPoint
      _=(6:ℝ)^γ*(∑I ∈ F,(1/T.scale I.1)^γ)*V:=by rw [Finset.mul_sum,Finset.sum_mul]
      _ ≤ (6:ℝ)^γ*(B*K^(-θ*γ/η))*V:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.2 (by positivity)) (norm_nonneg _)
      _ ≤ (6:ℝ)^γ*((B₀*(Real.log K)^(4:ℝ))*K^(-θ*γ/η))*V:=by gcongr
      _ ≤ _:=by
        have hX:=mul_lt_mul_of_pos_right hSum (Real.rpow_pos_of_pos hK0 (-θ*γ/η))
        rw [←Real.rpow_add hK0,show θ*γ/η-p+(-θ*γ/η)=-p by ring] at hX
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        convert hX.le using 1
        ring

end R532.CFJLZSelection
