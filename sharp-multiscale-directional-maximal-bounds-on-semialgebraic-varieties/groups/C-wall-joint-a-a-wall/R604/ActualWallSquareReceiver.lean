module
public import R604.PublicPaperVocabulary
public import R604.ActualWallProjectionIdentity
public import R604.ActualComparisonSamplingTelescope

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem ennL2Size_const_mul {X:Type*}[MeasurableSpace X](μ:Measure X)(C:ℝ≥0∞)
    (F:X→ℝ≥0∞)(hF:AEMeasurable F μ):
    ennL2Size μ (fun x=>C*F x)=C*ennL2Size μ F:=by
  unfold ennL2Size
  simp only [mul_pow]
  rw [lintegral_const_mul'' _ (hF.pow_const 2),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one]

theorem ennL2Size_square_sum {X β:Type*}[MeasurableSpace X](μ:Measure X)(I:Finset β)
    (F:β→X→ℝ≥0∞)(hF:∀i∈I,AEMeasurable (F i) μ):
    ennL2Size μ (fun x=>(∑i∈I,(F i x)^2)^(1/2:ℝ))=
      (∑i∈I,(ennL2Size μ (F i))^2)^(1/2:ℝ):=by
  rw [ennL2Size_rpow_half,lintegral_finsetSum' I (fun i hi=>(hF i hi).pow_const 2)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold ennL2Size
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one]

-- Source declaration relocated unchanged to PublicPaperVocabulary: wallCellLabels

theorem wallCellLabels_of_mem {α β:Type*}(E:Finset α)(κ:α→β){z:α}(hz:z∈E):
    z∈wallCellLabels E κ (κ z):=Finset.mem_filter.mpr ⟨hz,rfl⟩

/-- Norm assembly of the exact per-radius wall identity with the same
component projections and a single global comparison term. The local
term keeps its original smooth restricted-radii maximal function. -/
theorem actual_wall_square_receiver {α β:Type*}{n s d:ℕ}(E:Finset α)(I:Finset β)(κ:α→β)
    (hκ:∀z∈E,κ z∈I)(U:α→Set (Fin s→ℝ))(w:α→Fin d→Ambient (n+1))
    (f:AmbientL2 (n+1))(g:β→AmbientL2 (n+1))(C:ℝ≥0∞)
    (A P L Q:α→(Fin s→ℝ)→Ambient (n+1)→ℂ)
    (hA:AEMeasurable (allowedRadiusMax E U A) volume)
    (hP:∀i,AEMeasurable (allowedRadiusMax (wallCellLabels E κ i) U P) volume)
    (hId:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r∈U z,A z r x=L z r x+P z r x-Q z r x)
    (hL:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r∈U z,ENNReal.ofReal ‖L z r x‖≤
      C*groupMaximal ({()}:Finset Unit) (fun _=>w z) f x)
    (hQ:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r∈U z,ENNReal.ofReal ‖Q z r x‖≤
      C*groupMaximal ({()}:Finset Unit) (fun _=>w z) (g (κ z)) x):
    ennL2Size volume (allowedRadiusMax E U A)≤
      C*ennL2Size volume (groupMaximal E w f)+
      (∑i∈I,(ennL2Size volume (allowedRadiusMax (wallCellLabels E κ i) U P)+
        C*ennL2Size volume (groupMaximal (wallCellLabels E κ i) w (g i)))^2)^(1/2:ℝ):=by
  let G:=groupMaximal E w f
  let H:=fun i=>allowedRadiusMax (wallCellLabels E κ i) U P
  let B:=fun i=>groupMaximal (wallCellLabels E κ i) w (g i)
  let F:=fun i x=>H i x+C*B i x
  let Z:=fun x=>(∑i∈I,(F i x)^2)^(1/2:ℝ)
  have hBme:∀i,AEMeasurable (B i) volume:=fun i=>groupMaximalL2_aemeasurable _ _ _
  have hGme:AEMeasurable G volume:=groupMaximalL2_aemeasurable _ _ _
  have hFme:∀i,AEMeasurable (F i) volume:=fun i=>(hP i).add (aemeasurable_const.mul (hBme i))
  have hZme:AEMeasurable Z volume:=by
    dsimp [Z]
    exact (show AEMeasurable (fun x=>∑i∈I,(F i x)^2) volume from by
      convert Finset.aemeasurable_sum I (fun i _=>(hFme i).pow_const 2) using 1
      funext x;rw [Finset.sum_apply]).pow_const _
  have hPoint:∀ᵐx:Ambient (n+1)∂volume,allowedRadiusMax E U A x≤C*G x+Z x:=by
    filter_upwards [hId,hL,hQ] with x hI hLx hQx
    unfold allowedRadiusMax
    apply iSup₂_le;intro z hz
    apply iSup₂_le;intro r hr
    have hzC:=wallCellLabels_of_mem E κ hz
    have h1:ENNReal.ofReal ‖L z r x‖≤C*G x:=
      (hLx z hz r hr).trans (mul_le_mul' le_rfl (groupMaximal_singleton_le E w hz f x))
    have h2:ENNReal.ofReal ‖P z r x‖≤H (κ z) x:=
      le_iSup_of_le z (le_iSup_of_le hzC (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
    have h3:ENNReal.ofReal ‖Q z r x‖≤C*B (κ z) x:=
      (hQx z hz r hr).trans (mul_le_mul' le_rfl (groupMaximal_singleton_le (wallCellLabels E κ (κ z)) w hzC (g (κ z)) x))
    have h4:F (κ z) x≤Z x:=by
      have H':(F (κ z) x)^2≤∑i∈I,(F i x)^2:=Finset.single_le_sum (f:=fun i=>F i x^2) (fun _ _=>zero_le) (hκ z hz)
      have H'':=((ENNReal.rpow_le_rpow H' (by norm_num:0≤(1/2:ℝ))))
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one] at H''
      exact H''
    rw [hI z hz r hr]
    have hTri:ENNReal.ofReal ‖L z r x+P z r x-Q z r x‖≤
        ENNReal.ofReal ‖L z r x‖+ENNReal.ofReal ‖P z r x‖+ENNReal.ofReal ‖Q z r x‖:=by
      apply (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      apply add_le_add _ le_rfl
      apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply hTri.trans
    calc
      _≤C*G x+H (κ z) x+C*B (κ z) x:=add_le_add (add_le_add h1 h2) h3
      _=C*G x+F (κ z) x:=by unfold F;rw [add_assoc]
      _≤_:=add_le_add le_rfl h4
  apply (ennL2Size_mono_ae hPoint).trans
  apply (ennL2Size_add volume (aemeasurable_const.mul hGme) hZme).trans
  change ennL2Size volume (fun x=>C*G x)+ennL2Size volume Z≤_
  rw [ennL2Size_const_mul volume C G hGme]
  apply add_le_add le_rfl
  rw [show ennL2Size volume Z=(∑i∈I,(ennL2Size volume (F i))^2)^(1/2:ℝ)
    from ennL2Size_square_sum volume I F (fun i _=>hFme i)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  apply pow_le_pow_left'
  have H':=ennL2Size_add volume (g:=fun x=>C*B i x) (hP i) (aemeasurable_const.mul (hBme i))
  change _≤ennL2Size volume (H i)+ennL2Size volume (fun x=>C*B i x) at H'
  rw [ennL2Size_const_mul volume C (B i) (hBme i)] at H'
  exact H'

end
end R604
