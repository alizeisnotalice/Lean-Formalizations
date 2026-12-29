module
public import R532.CubicStoppingWeightBridge
public import R532.Gliding.CubicStageFinal

@[expose] public section
namespace R532
open Set Filter Finset MeasureTheory FourierTransform
open scoped Topology Classical BigOperators SchwartzMap FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 6500000

def cubicPhysicalObservation (α:ℝ):CubicObservation where
  toFun f t x:=glideObserve α t f x
  map_add' f g:=by
    funext t x
    have h:=cubicObserve_sum (Finset.univ:Finset Bool) (fun b=>if b then f else g) α t x
    simpa [Fintype.sum_bool,add_comm] using h
  map_smul' c f:=by
    funext t x
    exact glideObserve_smul α t f c x

theorem cubicTableR_eq {α a N:ℝ}(ha:0<a)(hN:0<N):cubicTableR α a N=cubicPacketR α a N:=by
  unfold cubicTableR cubicPacketR cubicPacketLambda
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg hN.le _),mul_pow,
    ←Real.rpow_natCast (a^(1/3:ℝ)) 2,←Real.rpow_mul ha.le,
    ←Real.rpow_natCast ((N^α)^(1/3:ℝ)) 2,←Real.rpow_mul (Real.rpow_nonneg hN.le _),←Real.rpow_mul hN.le]
  norm_num only [Nat.cast_ofNat]
  rw [show α*(2/3)=2*α/3 by ring,show 2*α/3-1=2*α/3+(-1) by ring,Real.rpow_add hN,Real.rpow_neg_one];ring

theorem cubicTableDelay_eq {α a N:ℝ}(ha:0<a)(hN:0<N):
    cubicTableDelay α a (cubicDelayConstant α) N=cubicDelayConstant α*a/cubicPacketLambda α a N:=by
  have hlam:cubicPacketLambda α a N=a^(1/3:ℝ)*N^(α/3):=by
    unfold cubicPacketLambda
    rw [Real.mul_rpow ha.le (Real.rpow_nonneg hN.le _),←Real.rpow_mul hN.le]
    congr 2;ring
  rw [hlam]
  apply (eq_div_iff (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hN _)).ne').mpr
  unfold cubicTableDelay
  rw [show (cubicDelayConstant α*a^(2/3:ℝ)*N^(-α/3))*(a^(1/3:ℝ)*N^(α/3))=
    cubicDelayConstant α*(a^(2/3:ℝ)*a^(1/3:ℝ))*(N^(-α/3)*N^(α/3)) by ring,
    ←Real.rpow_add ha,←Real.rpow_add hN,show (2/3:ℝ)+1/3=1 by ring,show -α/3+α/3=0 by ring,Real.rpow_one,Real.rpow_zero,mul_one]

theorem cubic_actual_table_and_producer {α a B γ κ η:ℝ}
    (hα:0<α)(hα1:α<1)(ha:0<a)(hB:1≤B)(hη:0<η)
    (hW:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x):
    ∃K≥1,∃D:ℕ,16≤D ∧ ∃N₀≥Real.exp 1,∃S:CubicStopSchedule,
      S.a=a ∧ S.B=B ∧ CubicStageProducer S (cubicPhysicalWeight α γ κ) (cubicPhysicalObservation α) ∧
      (∀j,S.c j=(actualLogWeight 0 γ κ (cubicTableFreq N₀ D (j+1)))⁻¹^2) ∧
      (∀j,S.amp j≤K) ∧
      (∀j,(S.amp j)^2=K^2*S.c j) ∧
      (∀n,∑j∈Finset.range n,S.loss j≤η/2) ∧
      (∀n,S.tailSum n≤1) ∧
      (∀j,S.hi j=cubicTableFreq N₀ D (j+1)/Real.pi):=by
  obtain ⟨C,hC,hStage⟩:=actual_cubic_packet_stage (γ:=γ) (κ:=κ) (B:=B+1) hα hα1 ha (by linarith)
  let K:=max 1 (2*C)
  have hK:1≤K:=le_max_left _ _
  have hK2:2*C≤K:=le_max_right _ _
  have hKC:C≤K:=by linarith
  have hKt:0 < cubicDelayConstant α:=by unfold cubicDelayConstant;positivity
  have hSmall:∀ᶠ N:ℝ in atTop,2*a*cubicPacketV α N+cubicPacketR α a N/2≤1:=by
    have H:=((cubicPacketV_zero hα1).const_mul (2*a)).add ((cubicPacketR_zero hα hα1 ha).div_const 2)
    simp only [mul_zero,zero_div,add_zero] at H
    exact H.eventually (eventually_le_nhds (by norm_num:0<(1:ℝ)))
  obtain ⟨X,hX⟩:=eventually_atTop.mp (hStage.and hSmall)
  obtain ⟨D,hD,hDα,hD1⟩:=cubicTable_exponent_choice hα hα1
  obtain ⟨N₀,hN₀,S,hSₐ,hSᵦ,hF,hWeight,hAmp,hLoss,hTail,hWidth⟩:=
    cubic_actual_frequency_table (B:=B) (Kt:=cubicDelayConstant α) (K:=K) hα hα1 ha (by linarith) hK hKt hη D hDα hD1 hD (actualLogWeight 0 γ κ)
      (hW.and (cubicLogWeight_subpower γ κ (by positivity:0<α/24))) (Xmin:=max X (Real.exp 1))
  let N:=cubicTableFreq N₀ D
  have hN02:2≤N₀:=(le_max_left _ _).trans hN₀
  have hNg:∀j,N₀≤N j:=cubicTableFreq_ge (by linarith) (by omega)
  have hNpos:∀j,0<N j:=fun j=>by linarith [hNg j]
  have hNexp:Real.exp 1≤N₀:=(le_max_right _ _).trans ((le_max_right _ _).trans hN₀)
  refine ⟨K,hK,D,hD,N₀,hNexp,S,hSₐ,hSᵦ,?_,fun j=>(hF j).2.2.2.1,hAmp,?_,hLoss,hTail,fun j=>(hF j).2.2.2.2.2.2.2.2⟩
  · intro j Q hGeo
    let Y:=N (j+1)
    obtain ⟨hR,hV,hε,hc,hamp,hdz,hdu,hlo,hhi⟩:=hF j
    have hR':S.r j=cubicPacketR α a Y:=hR.trans (cubicTableR_eq ha (hNpos _))
    have hV':S.v j=cubicPacketV α Y:=hV
    have hE':S.ε j=cubicDelayConstant α*a/cubicPacketLambda α a Y:=hε.trans (cubicTableDelay_eq ha (hNpos _))
    let Xp:=fun i:CubicPacketCell=>i.center (S.r j) (S.trim j)
    let σ:=fun i:CubicPacketCell=>i.focusTime
    have hShift:∀i:CubicPacketCell,Xp i+cubicPacketV α Y*σ i=i.shiftedCenter (S.r j) (S.trim j) (S.v j):=by
      intro i;dsimp [Xp,σ,CubicPacketCell.shiftedCenter];rw [hV']
    have hYS:X≤Y:=(le_max_left _ _).trans ((le_max_right _ _).trans (hN₀.trans (hNg _)))
    obtain ⟨g,hReal,hSpectrum,hEnv,hLip,hObs,hDist,hFocus⟩:=(hX Y hYS).1 Q Xp σ (hWeight j)
      (fun i hi=>by rw [←hSₐ];exact ⟨(hGeo.1 i hi).2.1.le,(hGeo.1 i hi).2.2.le⟩)
      (fun i hi=>by dsimp only;rw [hShift];have H:=abs_le.mpr (hGeo.1 i hi).1;rw [hSᵦ] at H;linarith)
      (fun i hi i' hi' hne=>by dsimp only;rw [hShift,hShift,←hR'];exact (hGeo.2.1 i hi i' hi' hne).1)
      (fun i hi i' hi' hne=>by
        dsimp only
        rw [hShift,hShift,←hV',←hSₐ]
        rcases (hGeo.2.1 i hi i' hi' hne).2 with h|h
        · exact Or.inl h.1
        · exact Or.inr h)
      (by rw [←hR'];have H:=hGeo.2.2;rw [hSᵦ] at H;linarith)
    refine ⟨g,hReal,?_,?_,?_,?_,?_,?_⟩
    · intro ξ hξ
      apply hSpectrum
      rw [abs_mul,abs_of_pos (by positivity:0<2*Real.pi)]
      rcases hξ with h|h
      · left;rw [hlo] at h;have H:|ξ| * (4*Real.pi)<Y:=(lt_div_iff₀ (by positivity)).mp h;nlinarith
      · right;rw [hhi] at h;have H:Y < |ξ| * Real.pi:=(div_lt_iff₀ Real.pi_pos).mp h;nlinarith
    · intro x
      rw [hamp,hSᵦ]
      apply (hEnv x).trans
      have hM:1+max 0 (|x|-B)≤2*(1+max 0 (|x|-(B+1))):=by
        have H: max 0 (|x|-B)≤1+max 0 (|x|-(B+1)):=max_le (by linarith [le_max_left 0 (|x|-(B+1))]) (by linarith [le_max_right 0 (|x|-(B+1))])
        linarith [le_max_left 0 (|x|-(B+1))]
      have hw:0 < actualLogWeight 0 γ κ Y:=actualLogWeight_pos _ _ _ _
      have hBound:C*(1+max 0 (|x|-B)) ≤ K*(1+max 0 (|x|-(B+1))):=calc
        _≤C*(2*(1+max 0 (|x|-(B+1)))):=mul_le_mul_of_nonneg_left hM hC.le
        _=(2*C)*(1+max 0 (|x|-(B+1))):=by ring
        _≤_:=mul_le_mul_of_nonneg_right hK2 (by positivity)
      rw [div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        _ = actualLogWeight 0 γ κ Y*(C*(1+max 0 (|x|-B))):=by ring
        _ ≤ actualLogWeight 0 γ κ Y*(K*(1+max 0 (|x|-(B+1)))):=mul_le_mul_of_nonneg_left hBound hw.le
        _ = _:=by ring

    · intro x y
      rw [hdz]
      exact (hLip x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (hNpos _).le) (abs_nonneg _))
    · intro t t' x y
      rw [hdu]
      exact (hObs t t' x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (sq_nonneg _)) (by positivity))
    · intro D' hD' x hDD
      rw [hamp,hR']
      have H:=hDist D' hD' x (fun i hi=>by dsimp only;rw [hShift];exact hDD i hi)
      refine H.trans ?_
      rw [←div_div]
      have HH:0 < cubicPacketR α a Y:=by rw [←hR'];exact S.r_pos j
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right hKC (by linarith [hWeight j])
    · intro i hi x hx
      have hxCenter:|x-Xp i|≤S.r j/2:=by
        apply abs_le.mpr
        unfold CubicPacketCell.interval at hx
        dsimp [Xp,CubicPacketCell.center]
        have he:i.right (S.r j) (S.trim j)=i.left (S.r j) (S.trim j)+S.r j:=by unfold CubicPacketCell.right CubicPacketCell.left;ring
        constructor <;> linarith [hx.1,hx.2]
      have hσ:0≤σ i ∧ σ i≤2*a:=by
        have H: S.a < σ i ∧ σ i < 2*S.a:=(hGeo.1 i hi).2
        rw [hSₐ] at H
        exact ⟨by linarith [H.1],H.2.le⟩
      have hv:0 ≤ cubicPacketV α Y:=by rw [←hV'];exact (S.v_pos j).le
      have hYP:|Xp i+cubicPacketV α Y*σ i|≤B:=by
        rw [hShift,←hSᵦ];exact abs_le.mpr (hGeo.1 i hi).1
      have hXP:|Xp i|≤B+2*a*cubicPacketV α Y:=by
        calc
          _=|(Xp i+cubicPacketV α Y*σ i)-cubicPacketV α Y*σ i|:=by congr 1;ring
          _≤_:=abs_sub _ _
          _≤_:=by rw [abs_of_nonneg (mul_nonneg hv hσ.1)];nlinarith [mul_le_mul_of_nonneg_left hσ.2 hv]
      have hxB:|x|≤B+1:=by
        have HH:=abs_sub_le x (Xp i) 0
        simp only [sub_zero] at HH
        have hSmall' := (hX Y hYS).2
        rw [←hR'] at hSmall'
        linarith
      obtain ⟨t,ht,hval⟩:=hFocus i hi x hxB (by rw [←hR'];exact hxCenter)
      refine ⟨t,by rw [hE'];exact ht,?_⟩
      rw [hc]
      change 3*(actualLogWeight 0 γ κ Y)⁻¹^2/4 ≤ (glideObserve α t g x).re
      linarith
  · intro j
    rw [(hF j).2.2.2.2.1,(hF j).2.2.2.1,div_pow]
    simp [div_eq_mul_inv]

end
end R532
