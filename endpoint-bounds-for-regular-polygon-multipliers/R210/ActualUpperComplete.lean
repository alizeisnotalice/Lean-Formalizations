module

public import R210.ActualFinePacketKernel
public import R210.ActualTranslateSchwartz
public import R210.ActualPairExpansion
public import R248.ActualConvolution
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! ## R210.ActualFinePacketIdentity -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def bandPatchSymbol (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1) (j:ℕ):Symbol:=
  ⟨fun ξ=>↑(bandFn j ξ*Q ξ),by
    unfold bandFn
    exact Complex.continuous_ofReal.measurable.comp (((bandProfile_smooth.continuous.comp (by unfold radialDeficit;fun_prop)).mul hQ).measurable),
  ⟨1,fun ξ=>by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (bandProfile_bound _) (hQb ξ) (abs_nonneg _) (by norm_num:0≤(1:ℝ))).trans_eq (by ring)⟩⟩

def bandSpectrum (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1) (j:ℕ):Spectrum:=
  s.apply (bandPatchSymbol Q hQ hQb j)

lemma bandSpectrum_nonzero (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1) (j:ℕ) (ξ:Plane)
    (h:bandSpectrum s Q hQ hQb j ξ≠0):
    bandFn j ξ≠0∧Q ξ≠0:=by
  constructor
  · intro H;apply h;simp [bandSpectrum,bandPatchSymbol,Spectrum.apply,H]
  · intro H;apply h;simp [bandSpectrum,bandPatchSymbol,Spectrum.apply,H]

lemma bandSpectrum_arc (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) (j:ℕ) (ξ:Plane) (h:bandSpectrum s Q hQ hQb j ξ≠0):
    (ξ 0)^2<1∧|ξ 1-R210.upperArc (ξ 0)|≤272*(coarseH j)^2:=by
  obtain ⟨hB,hP⟩:=bandSpectrum_nonzero s Q hQ hQb j ξ h
  have H:=band_actual_support hB
  have hy:=hQsup _ hP
  have hS:ξ 0^2+ξ 1^2≤1:=by
    unfold radialDeficit at H
    nlinarith [H.2.1,sq_nonneg (coarseH j)]
  have hx:(ξ 0)^2<1:=by nlinarith
  refine ⟨hx,?_⟩
  let b:=R210.upperArc (ξ 0)
  have hb:0≤b:=Real.sqrt_nonneg _
  have hB:b^2=1-(ξ 0)^2:=Real.sq_sqrt (by linarith)
  have H1:|ξ 1-b| * (ξ 1+b)≤68*(coarseH j)^2:=by
    rw [←abs_of_nonneg (show 0≤ξ 1+b by linarith),←abs_mul,show (ξ 1-b)*(ξ 1+b)= -(radialDeficit ξ) by unfold radialDeficit;nlinarith [hB],abs_neg]
    rw [abs_of_pos (by linarith [H.2.1] :0<radialDeficit ξ)]
    exact H.2.2.le
  have H2:=mul_le_mul_of_nonneg_left (show 1/4≤ξ 1+b by linarith) (abs_nonneg (ξ 1-b))
  change |ξ 1-b|≤_
  linarith [H2.trans H1]

lemma coarseH_small {j:ℕ} (hj:7 ≤ j):coarseH j≤1/128:=by
  rw [coarseH_eq,←one_div]
  apply (div_le_div_iff₀ (pow_pos (by norm_num:0<(2:ℝ)) _) (by norm_num:0<(128:ℝ))).mpr
  simpa only [one_mul] using (show (128:ℝ)≤2^j from (show (128:ℝ)=(2:ℝ)^7 by norm_num).le.trans
    (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hj))

lemma fineCell_active_of_band (Q:Plane→ℝ) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1)
    {j:ℕ} (hj:7 ≤ j) (m:ScaleLabel j) (i:FineLabel j) (hi:fineValid m i) (ξ:Plane)
    (hB:bandFn j ξ≠0) (hP:Q ξ≠0) (hx:ξ 0∈gridCell (fineH m) (fineIndex m i)):
    activeFine m i:=by
  refine ⟨hi,?_⟩
  have H:=band_actual_support hB
  have hy:=hQsup _ hP
  have hS:(ξ 0)^2+(ξ 1)^2≤1:=by unfold radialDeficit at H;nlinarith [H.2.1,sq_nonneg (coarseH j)]
  have hx0:|ξ 0|≤98/100:=by nlinarith [sq_abs (ξ 0),abs_nonneg (ξ 0)]
  have hh:fineH m≤coarseH j:=by rw [fineH_eq];exact div_le_self (coarseH_pos j).le (dyadicD_one m)
  have H1:=fineCenter_close m i hx
  rw [abs_sub_comm] at H1
  have HH:|fineCenter m i|≤|fineCenter m i-ξ 0|+|ξ 0|:=by simpa using abs_sub_le (fineCenter m i) (ξ 0) 0
  exact HH.trans (by linarith [H1,hx0,coarseH_small hj])

lemma finePacket_equals_band_on_cell (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1)
    {j:ℕ} (hj:7 ≤ j) (m:ScaleLabel j) (i:FineLabel j) (hi:fineValid m i) (ξ:Plane)
    (hB:bandFn j ξ≠0) (hP:Q ξ≠0) (hx:ξ 0∈gridCell (fineH m) (fineIndex m i)):
    finePacket Q hQ m (blockIndex m i) i ξ=(↑(bandFn j ξ*Q ξ):ℂ):=by
  have hAct:=fineCell_active_of_band Q hQsup hj m i hi ξ hB hP hx
  have hGrp:i∈groupActive m (blockIndex m i):=⟨hAct,rfl⟩
  rw [finePacket_fn,if_pos hGrp]
  have hW:fineBump ((ξ 0-fineCenter m i)/fineH m)=1:=fineBump.one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos (fineH_pos m)]
    change _≤1
    exact (div_le_one (fineH_pos m)).mpr ((fineCenter_close m i hx).trans (by linarith [fineH_pos m])))
  have H:=band_actual_support hB
  have hy:=hQsup _ hP
  have hS:(ξ 0)^2+(ξ 1)^2≤1:=by unfold radialDeficit at H;nlinarith [H.2.1,sq_nonneg (coarseH j)]
  have hx0:|ξ 0|≤1:=by nlinarith [sq_abs (ξ 0),abs_nonneg (ξ 0)]
  have hRad:|(ξ 0)^2+(ξ 1)^2-1|≤68*(coarseH j)^2:=by
    rw [show (ξ 0)^2+(ξ 1)^2-1= -(radialDeficit ξ) by unfold radialDeficit;ring,abs_neg,abs_of_pos (by linarith [H.2.1] :0<radialDeficit ξ)]
    exact H.2.2.le
  have hh:fineH m≤coarseH j:=by rw [fineH_eq];exact div_le_self (coarseH_pos j).le (dyadicD_one m)
  have hHD:fineH m*dyadicD m=coarseH j:=by rw [fineH_eq];exact div_mul_cancel₀ _ (dyadicD_pos m).ne'
  have Hgeo:=actual_arc_packet_geometry (coarseH_pos j) (coarseH_le_one j) (fineH_pos m) hh (dyadicD_pos m) hHD.le
    (C:=68) (c:=1/10) (L:=1010) (by norm_num) (by norm_num) (by norm_num)
    (t:=fineCenter m i) (t0:=0) (slope:=groupSlope m (blockIndex m i)) (x:=ξ 0) (y:=ξ 1)
    (hAct.2.trans (by norm_num)) hx0 (by linarith) (upperArc_large hAct.2) hRad
    ((fineCenter_close m i hx).trans (by linarith [fineH_pos m])) (groupSlope_error m _ i hGrp)
  have hV:verticalBump ((ξ 1-R210.upperArc (fineCenter m i)-groupSlope m (blockIndex m i)*(ξ 0-fineCenter m i))/(coarseH j)^2)=1:=
    verticalBump.one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (sq_nonneg (coarseH j))]
      change _≤3000000
      apply (div_le_iff₀ (sq_pos_of_pos (coarseH_pos j))).mpr
      norm_num at Hgeo
      nlinarith [sq_nonneg (coarseH j)])
  rw [hW,hV,mul_one,mul_one]

end
end R210.Actual

end

/-! ## R210.ActualFinePacketFrequency -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Actual L² frequency overlap at a fixed refinement scale within an
annulus. Every physical fine packet has one group, and width ≤2h in x. -/
theorem actual_fine_frequency_one (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) {j:ℕ} (m:ScaleLabel j) (ξ:Plane):
    (∑ k:CoarseLabel j,∑ i:FineLabel j,‖finePacket Q hQ m k i ξ‖^2)≤5:=by
  let U:=univ.filter (fun i:FineLabel j=>activeFine m i∧|ξ 0-fineCenter m i|≤2*fineH m)
  have hU:(U.card:ℝ)≤5:=by
    have H:=separated_window_card U (fineCenter m) (fineH_pos m)
      (mul_nonneg (by norm_num:0≤(2:ℝ)) (fineH_pos m).le)
      (fun i hi k hk hne=>fineCenter_separated m (mem_filter.mp hi).2.1.1 (mem_filter.mp hk).2.1.1 hne)
      (fun i hi=>by rw [abs_sub_comm];exact (mem_filter.mp hi).2.2)
    apply (mul_le_mul_iff_of_pos_right (fineH_pos m)).mp
    linarith
  have H1:∀ i:FineLabel j,∑ k:CoarseLabel j,‖finePacket Q hQ m k i ξ‖^2=
      ‖finePacket Q hQ m (blockIndex m i) i ξ‖^2:=by
    intro i
    apply sum_eq_single (blockIndex m i)
    · intro k hk hne
      rw [finePacket_fn,if_neg (show i∉groupActive m k from fun H=>hne H.2.symm),norm_zero,zero_pow (by norm_num)]
    · simp
  rw [sum_comm]
  simp_rw [H1]
  have H2:∀ i:FineLabel j,‖finePacket Q hQ m (blockIndex m i) i ξ‖^2 ≤ if i∈U then 1 else 0:=by
    intro i
    by_cases H:i∈U
    · rw [if_pos H]
      have HH:=pow_le_pow_left₀ (norm_nonneg _) (finePacket_bound Q hQ hQb m (blockIndex m i) i ξ) 2
      simpa using HH
    · rw [if_neg H]
      have HH:finePacket Q hQ m (blockIndex m i) i ξ=0:=by
        by_contra hn
        obtain ⟨h1,h2,h3⟩:=finePacket_nonzero Q hQ m (blockIndex m i) i ξ hn
        apply H
        exact mem_filter.mpr ⟨mem_univ _,⟨h1.1,h3⟩⟩
      simp [HH]
  refine (sum_le_sum (fun i _=>H2 i)).trans ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he:univ.filter (fun i=>i∈U)=U:=by ext i;simp
  rwa [he]

lemma fine_frequency_zero (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    {j:ℕ} (m:ScaleLabel j) (ξ:Plane) (h:bandFn j ξ=0):
    (∑ k:CoarseLabel j,∑ i:FineLabel j,‖finePacket Q hQ m k i ξ‖^2)=0:=by
  apply sum_eq_zero
  intro k hk
  apply sum_eq_zero
  intro i hi
  rw [finePacket_fn]
  split_ifs <;> simp [h]

/-- At fixed refinement scale, all dyadic annuli together have true
frequency energy overlap at most 25, since only five annular depths can
contribute at a given frequency. -/
theorem actual_fine_frequency_all (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (J:Finset ℕ) (m:(j:{j//j∈J})→ScaleLabel j.val) (ξ:Plane):
    (∑ j:{j//j∈J},∑ k:CoarseLabel j.val,∑ i:FineLabel j.val,
      ‖finePacket Q hQ (m j) k i ξ‖^2)≤25:=by
  let U:=univ.filter (fun j:{j//j∈J}=>bandFn j.val ξ≠0)
  have hU:(U.card:ℝ)≤5:=by
    by_cases H:U.Nonempty
    · obtain ⟨j0,hj0⟩:=H
      have Hc:U.card≤(range 5).card:=by
        apply card_le_card_of_injOn (fun j:{j//j∈J}=>j.val+2-j0.val)
        · intro j hj;apply Finset.mem_range.mpr
          have H:=band_scale_overlap (mem_filter.mp hj).2 (mem_filter.mp hj0).2
          change j.val + 2 - j0.val < 5
          omega
        · intro j hj k hk he
          apply Subtype.ext
          have H:=band_scale_overlap (mem_filter.mp hj).2 (mem_filter.mp hj0).2
          have H':=band_scale_overlap (mem_filter.mp hk).2 (mem_filter.mp hj0).2
          change j.val+2-j0.val=k.val+2-j0.val at he
          omega
      rw [card_range] at Hc
      exact_mod_cast Hc
    · rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.card_empty,Nat.cast_zero];norm_num
  have H:∀ j:{j//j∈J},(∑ k:CoarseLabel j.val,∑ i:FineLabel j.val,‖finePacket Q hQ (m j) k i ξ‖^2) ≤ if j∈U then 5 else 0:=by
    intro j
    by_cases Hj:j∈U
    · rw [if_pos Hj];exact actual_fine_frequency_one Q hQ hQb (m j) ξ
    · rw [if_neg Hj,fine_frequency_zero Q hQ (m j) ξ (by simpa [U] using Hj)]
  refine (sum_le_sum (fun j _=>H j)).trans ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have he:univ.filter (fun j=>j∈U)=U:=by ext j;simp
  rw [he]
  linarith

end
end R210.Actual

end

/-! ## R210.ActualDependentInterpolation -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2300000
theorem actual_mixed_packet_fourth_dep {I:Type*} {ι:I→Type*} [Fintype I] [∀ i,Fintype (ι i)] [MeasurableSpace I] [MeasurableSingletonClass I]
    (s:(i:I)→ι i→Spectrum) {A B:ℝ} (hA:0≤A) (hB:0<B)
    (hSpec:∀ ξ,∑ i,∑ j,‖s i j ξ‖^2≤A^2)
    (hK:∀ i,∀ c:ι i→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(s i j).inverse z)∧(∫ z,‖∑ j,c j*(s i j).inverse z‖)≤B)
    (f:Plane→ℂ) (hf:Measurable f) (hf2:MemLp f 2 volume):
    (∑ i,∫⁻ x,ENNReal.ofReal (packetSq (s i) f x^4))≤
      ENNReal.ofReal (32*A^2*B^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^4)):=by
  let ν:Measure (Plane×I):=volume.prod Measure.count
  let S: (Plane→ℂ)→Plane×I→ℝ:=fun f z=>packetSq (s z.2) f z.1
  have hM:∀ f,Measurable f→MemLp f 2 volume→Measurable (S f):=by
    intro f hf h2
    exact measurable_from_prod_countable_left (fun i=>(packetSq_continuous (s i) h2).measurable)
  have hProd (f:Plane→ℂ) (hf:Measurable f) (h2:MemLp f 2 volume) (k:ℕ):
      (∫⁻ y,ENNReal.ofReal (S f y^k) ∂ν)=∑ i,∫⁻ x,ENNReal.ofReal (packetSq (s i) f x^k):=by
    unfold ν
    rw [lintegral_prod_symm _ ((hM f hf h2).pow_const k).ennreal_ofReal.aemeasurable,
      lintegral_count,tsum_fintype]
  have h2:∀ f,Measurable f→MemLp f 2 volume→(∫⁻ y,ENNReal.ofReal (S f y^2) ∂ν)≤
      ENNReal.ofReal (A^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^2)):=by
    intro f hf hf2
    rw [hProd f hf hf2 2]
    simp_rw [packetSq_lintegral _ hf2]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>sum_nonneg fun j _=>sq_nonneg _),ofReal_integral_sq _ hf2]
    rw [←ENNReal.ofReal_mul (sq_nonneg A)]
    have he:‖hf2.toLp f‖^2=∫ x,‖f x‖^2:=by
      rw [l2_energy];apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx;rw [hx]
    rw [←he]
    apply ENNReal.ofReal_le_ofReal
    have H:=frequency_energy_bound (fun ij:Σ i:I,ι i=>(s ij.1 ij.2).symbol) (A:=A^2) (fun ξ=>by
      rw [Fintype.sum_sigma];exact hSpec ξ) (hf2.toLp f)
    rw [Fintype.sum_sigma] at H
    exact H
  have H:=fourth_power_sublinear volume ν S hA hB hM
    (fun f hf h y=>Real.sqrt_nonneg _) (fun f g hf hg hfg hgg y=>packetSq_add (s y.2) hfg hgg y.1)
    h2 (fun f hf h2 a ha y=>packetSq_top (s y.2) hB.le (hK y.2) h2 a ha y.1) f hf hf2
  rwa [hProd f hf hf2 4] at H

end
end R210.Actual

end

/-! ## R210.ActualFinePacketBridge -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform
noncomputable section
set_option maxHeartbeats 2600000

lemma packetConv_spectrum (s f:Spectrum) (x:Plane):
    packetConv s f.inverse x=(f.apply s.symbol).inverse x:=by
  have hLp:f.inverse_mem2.toLp f.inverse=f.l2:=by
    apply Lp.ext
    exact f.inverse_mem2.coeFn_toLp.trans f.inverse_ae
  have H:=actual_L2_convolution_rep s f.inverse_mem2 x
  rw [hLp] at H
  change pointwiseT s.symbol f.l2 x=packetConv s f.inverse x at H
  rw [←H]
  unfold pointwiseT Spectrum.inverse
  rw [show F f.l2=f.mem2.toLp f.fn from F.apply_symm_apply _]
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [f.mem2.coeFn_toLp] with ξ hξ
  rw [hξ]
  rfl

lemma finePacket_cut_identity (s:Spectrum) (Q:Plane→ℝ)
    (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1)
    {j:ℕ} (hj:7 ≤ j) (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j):
    (((s.apply (finePacket Q hQ m k i).symbol).apply (gridSymbol (fineH m) (fineIndex m i))).inverse)=
      if blockIndex m i=k then (fineSpectrum (bandSpectrum s Q hQ.continuous hQb j) m i).inverse else 0:=by
  by_cases hK:blockIndex m i=k
  · rw [if_pos hK]
    apply Spectrum.inverse_eq_ae _ _
    apply Eventually.of_forall
    intro ξ
    by_cases hi:fineValid m i
    · rw [fineSpectrum,if_pos hi]
      change gridSymbol (fineH m) (fineIndex m i) ξ*(finePacket Q hQ m k i ξ*s ξ)=
        gridSymbol (fineH m) (fineIndex m i) ξ*((↑(bandFn j ξ*Q ξ):ℂ)*s ξ)
      rw [grid_symbol_value]
      by_cases hG:ξ 0∈gridCell (fineH m) (fineIndex m i)
      · rw [if_pos hG,one_mul,one_mul,←hK]
        by_cases hB:bandFn j ξ=0
        · rw [finePacket_fn]
          split_ifs <;> simp [hB]
        by_cases hP:Q ξ=0
        · rw [finePacket_fn]
          split_ifs <;> simp [hP]
        · rw [finePacket_equals_band_on_cell Q hQ hQsup hj m i hi ξ hB hP hG]
      · rw [if_neg hG,zero_mul,zero_mul]
    · rw [fineSpectrum,if_neg hi]
      change gridSymbol (fineH m) (fineIndex m i) ξ*(finePacket Q hQ m k i ξ*s ξ)=0
      rw [finePacket_fn,if_neg (show i∉groupActive m k from fun h=>hi h.1.1),zero_mul,mul_zero]
  · rw [if_neg hK,←zeroSpectrum_inverse]
    apply Spectrum.inverse_eq_ae _ _
    apply Eventually.of_forall
    intro ξ
    change gridSymbol (fineH m) (fineIndex m i) ξ*(finePacket Q hQ m k i ξ*s ξ)=0
    rw [finePacket_fn,if_neg (show i∉groupActive m k from fun h=>hK h.2),zero_mul,mul_zero]

/-- The true sharp fine block (from the concrete dyadic partition) is
obtained by actual interval projection of the smooth group packets.
Consequently its fourth power is controlled by the smooth group. -/
theorem actual_fine_block_fourth (s:Spectrum) (Q:Plane→ℝ)
    (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1)
    {j:ℕ} (hj:7 ≤ j) (m:ScaleLabel j) (k:CoarseLabel j):
    (∫ x,(blockMass (blockIndex m) (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j) m i).inverse x‖^2) k)^2)≤
      256*(∫ x,(packetSq (finePacket Q hQ m k) s.inverse x)^4):=by
  let X:FineLabel j→Spectrum:=fun i=>s.apply (finePacket Q hQ m k i).symbol
  let Y:FineLabel j→Spectrum:=fun i=>(X i).apply (gridSymbol (fineH m) (fineIndex m i))
  let V:=bandSpectrum s Q hQ.continuous hQb j
  have H:=actual_interval_square X (fun i=>gridLeft (fineH m) (fineIndex m i)) (fun i=>gridRight (fineH m) (fineIndex m i))
    (fun i=>by change gridLeft (fineH m) (fineIndex m i)≤gridRight (fineH m) (fineIndex m i);unfold gridLeft gridRight;nlinarith [fineH_pos m])
  change squareEnergy (fun i=>(Y i).inverse)≤16*squareEnergy (fun i=>(X i).inverse) at H
  have Hprof:∀ x,squareProfile (fun i=>(Y i).inverse) x=blockMass (blockIndex m) (fun i=>‖(fineSpectrum V m i).inverse x‖^2) k:=by
    intro x
    unfold squareProfile blockMass
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    change ‖(Y i).inverse x‖^2=(if blockIndex m i=k then ‖(fineSpectrum V m i).inverse x‖^2 else 0)
    rw [show (Y i).inverse = if blockIndex m i=k then (fineSpectrum V m i).inverse else 0 from finePacket_cut_identity s Q hQ hQb hQsup hj m k i]
    split_ifs <;> simp
  have HX:∀ x,packetSq (finePacket Q hQ m k) s.inverse x^2=squareProfile (fun i=>(X i).inverse) x:=by
    intro x
    rw [packetSq_sq]
    unfold squareProfile X
    simp_rw [packetConv_spectrum]
  have HH:=pow_le_pow_left₀ (show 0≤ squareEnergy (fun i=>(Y i).inverse) from Real.sqrt_nonneg _) H 2
  rw [mul_pow,squareEnergy_sq,squareEnergy_sq] at HH
  simp_rw [Hprof,←HX,←pow_mul] at HH
  refine HH.trans_eq ?_
  norm_num

lemma fine_group_packet_fourth_integrable (s:Spectrum) (Q:Plane→ℝ)
    (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):
    Integrable (fun x=>(packetSq (finePacket Q hQ m k) s.inverse x)^4):=by
  have H:∀ x,packetSq (finePacket Q hQ m k) s.inverse x^4=
      (squareProfile (fun i=>(s.apply (finePacket Q hQ m k i).symbol).inverse) x)^2:=by
    intro x
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,packetSq_sq]
    unfold squareProfile
    simp_rw [packetConv_spectrum]
  simp_rw [H]
  exact squareEnergy_integrable (fun i=>(s.apply (finePacket Q hQ m k i).symbol).inverse_mem4)

end
end R210.Actual

end

/-! ## R210.ActualFineMixedAssembly -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2700000

lemma lintegral_eq_ofReal_integral_nonneg {f:Plane→ℝ} (hI:Integrable f) (h0:∀ x,0≤f x):
    (∫⁻ x,ENNReal.ofReal (f x))=ENNReal.ofReal (∫ x,f x):=by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hI.aestronglyMeasurable,ENNReal.ofReal_toReal]
  exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).mp hI.2).ne

/-- Actual mixed fourth-power bound for all annular depths at one refinement
level (indeed any chosen valid refinement per depth). The bound combines
concrete Fourier packets, normalization, and true sharp intervals. -/
theorem actual_fine_mixed_bound (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1):
    ∃ D:ℝ,0≤D∧∀ (J:Finset ℕ) (hJ:∀ j∈J,7 ≤ j)
      (m:(j:{j//j∈J})→ScaleLabel j.val) (s:Spectrum),
      (∑ j:{j//j∈J},∑ k:CoarseLabel j.val,
        ∫ x,(blockMass (blockIndex (m j)) (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j.val) (m j) i).inverse x‖^2) k)^2)
      ≤D*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨C,hC,HC⟩:=actual_fine_group_kernel Q hQ
  let D:=256*(32*5^2*C^2)
  refine ⟨D,by unfold D;positivity,?_⟩
  intro J hJ m s
  let G:=Σ j:{j//j∈J}, CoarseLabel j.val
  letI : MeasurableSpace G:=⊤
  haveI : MeasurableSingletonClass G:=⟨fun g=>trivial⟩
  let P:(g:G)→FineLabel g.1.val→Spectrum:=fun g=>finePacket Q hQ (m g.1) g.2
  have hSpec:∀ ξ,∑ g:G,∑ i:FineLabel g.1.val,‖P g i ξ‖^2≤(5:ℝ)^2:=by
    intro ξ
    unfold G P
    rw [Fintype.sum_sigma]
    norm_num only [show (5:ℝ)^2=25 by norm_num]
    exact actual_fine_frequency_all Q hQ hQb J m ξ
  have hK:∀ g:G,∀ c:FineLabel g.1.val→ℂ,(∑ i,‖c i‖^2)≤1→Integrable (fun z=>∑ i,c i*(P g i).inverse z)∧(∫ z,‖∑ i,c i*(P g i).inverse z‖)≤C:=
    fun g c hc=>HC g.1.val (m g.1) g.2 c hc
  have H:=actual_mixed_packet_fourth_dep P (A:=5) (B:=C) (by norm_num) hC hSpec hK
    s.inverse s.inverse_continuous.measurable s.inverse_mem2
  have hEq (g:G): (∫⁻ x,ENNReal.ofReal (packetSq (P g) s.inverse x^4))=
      ENNReal.ofReal (∫ x,packetSq (P g) s.inverse x^4):=
    lintegral_eq_ofReal_integral_nonneg (fine_group_packet_fourth_integrable s Q hQ (m g.1) g.2) (fun _=>pow_nonneg (Real.sqrt_nonneg _) _)
  simp_rw [hEq] at H
  rw [←ENNReal.ofReal_sum_of_nonneg (f:=fun g:G=>∫ x,packetSq (P g) s.inverse x^4) (fun g _=>integral_nonneg fun x=>pow_nonneg (Real.sqrt_nonneg _) _),
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable s.inverse_mem4) (fun _=>pow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_mul (by positivity:0≤32*5^2*C^2)] at H
  have H1: (∑ g:G,∫ x,packetSq (P g) s.inverse x^4)≤32*5^2*C^2*(∫ x,‖s.inverse x‖^4):=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity:0≤32*5^2*C^2) (integral_nonneg fun x=>pow_nonneg (norm_nonneg _) _))).mp H
  unfold G P at H1
  rw [Fintype.sum_sigma] at H1
  have H2: (∑ j:{j//j∈J},∑ k:CoarseLabel j.val,
      ∫ x,(blockMass (blockIndex (m j)) (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j.val) (m j) i).inverse x‖^2) k)^2)≤
      256*(∑ g:G,∫ x,packetSq (P g) s.inverse x^4):=by
    unfold G P
    rw [Fintype.sum_sigma,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_sum]
    exact sum_le_sum (fun k _=>actual_fine_block_fourth s Q hQ hQb hQsup (hJ j.val j.prop) (m j) k)
  unfold G P at H2
  rw [Fintype.sum_sigma] at H2
  exact H2.trans ((mul_le_mul_of_nonneg_left H1 (by norm_num)).trans_eq (by unfold D;ring))

end
end R210.Actual

end

/-! ## R210.ActualStripPackets -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2700000

def stripHBump : ContDiffBump (0:ℝ):=⟨4,5,by norm_num,by norm_num⟩
def stripVBump : ContDiffBump (0:ℝ):=⟨2,3,by norm_num,by norm_num⟩
def stripBase : 𝓢(Plane,ℂ):=
  normalizedPacketSchwartz (fun _=>1) (fun _=>1) contDiff_const contDiff_const stripHBump stripVBump 0

lemma stripBase_apply (x:Plane):stripBase x=↑(stripHBump (x 0)*stripVBump (x 1)):=by
  simp [stripBase,normalizedPacketSchwartz_apply,normalizedPacketFamily]

lemma stripBase_compact:HasCompactSupport (⇑stripBase):=
  normalizedPacketSchwartz_compact _ _ _ _ _ _ _

lemma stripBase_tsupport (x:Plane) (hx:x∈tsupport (⇑stripBase)):|x 0|≤5∧|x 1|≤3:=
  normalizedPacketSchwartz_tsupp _ _ _ _ _ _ _ hx

def stripScale (δ:ℝ) (hδ:0<δ):Plane≃ₗ[ℝ]Plane:=shearEquiv δ 1 0 hδ (by norm_num)

def stripPacket (δ:ℝ) (hδ:0<δ) (t:ℝ):Spectrum:=
  spectrumOfSchwartz (pullSchwartz (stripScale δ hδ)
    (translateCompactSchwartz stripBase stripBase_compact (!₂[t/δ,0])))

lemma stripPacket_apply (δ:ℝ) (hδ:0<δ) (t:ℝ) (ξ:Plane):
    stripPacket δ hδ t ξ=↑(stripHBump ((ξ 0-t)/δ)*stripVBump (ξ 1)):=by
  change stripBase (stripScale δ hδ ξ- !₂[t/δ,0])=_
  rw [stripBase_apply]
  unfold stripScale
  rw [shearEquiv_apply]
  simp [PiLp.sub_apply,sub_div]

lemma stripPacket_one (δ:ℝ) (hδ:0<δ) (t:ℝ) (ξ:Plane)
    (hx:|ξ 0-t|≤4*δ) (hy:|ξ 1|≤2):stripPacket δ hδ t ξ=1:=by
  rw [stripPacket_apply]
  have H:stripHBump ((ξ 0-t)/δ)=1:=by
    apply stripHBump.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hδ]
    exact (div_le_iff₀ hδ).mpr hx
  have H':stripVBump (ξ 1)=1:=by
    apply stripVBump.one_of_mem_closedBall
    simpa [mem_closedBall,dist_zero_right,Real.norm_eq_abs,stripVBump] using hy
  simp [H,H']

lemma stripPacket_norm_le (δ:ℝ) (hδ:0<δ) (t:ℝ) (ξ:Plane):
    ‖stripPacket δ hδ t ξ‖≤1:=by
  rw [stripPacket_apply,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  rw [abs_of_nonneg (stripHBump.nonneg (x:=(ξ 0-t)/δ)),abs_of_nonneg (stripVBump.nonneg (x:=ξ 1))]
  exact (mul_le_mul (stripHBump.le_one (x:=(ξ 0-t)/δ)) (stripVBump.le_one (x:=ξ 1)) (stripVBump.nonneg (x:=ξ 1)) (by norm_num)).trans_eq (by ring)

lemma stripPacket_support (δ:ℝ) (hδ:0<δ) (t:ℝ) (ξ:Plane)
    (h:stripPacket δ hδ t ξ≠0):|ξ 0/δ-t/δ|≤5:=by
  rw [stripPacket_apply] at h
  by_contra! H
  have H':stripHBump ((ξ 0-t)/δ)=0:=by
    apply stripHBump.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,sub_div]
    exact H.le
  simp [H'] at h

theorem strip_overlap {ι:Type*} [Fintype ι] (r:ι→ℝ) {δ b:ℝ} (hδ:0<δ) (hb:0<b)
    (hsep:∀ i j,i≠j→b*δ≤|r i-r j|) (ξ:Plane):
    ((univ.filter fun i=>stripPacket δ hδ (r i) ξ≠0).card:ℝ)≤(10+b)/b:=by
  let U:=univ.filter fun i=>stripPacket δ hδ (r i) ξ≠0
  let rr:=fun i=>r i/δ
  have Hsep:∀ i∈U,∀ j∈U,i≠j→b≤|rr i-rr j|:=by
    intro i hi j hj hne
    unfold rr;rw [←sub_div,abs_div,abs_of_pos hδ];exact (le_div_iff₀ hδ).mpr (hsep i j hne)
  have Hw:∀ i∈U,|rr i-ξ 0/δ|≤5:=by
    intro i hi
    rw [abs_sub_comm]
    exact stripPacket_support δ hδ (r i) ξ (mem_filter.mp hi).2
  have H:=separated_window_card U rr hb (by norm_num:0≤(5:ℝ)) Hsep Hw
  exact (le_div_iff₀ hb).mpr (by linarith)

theorem actual_strip_kernel {b:ℝ} (hb:0<b):
    ∃ B:ℝ,0<B∧∀ {ι:Type} [Fintype ι] (δ:ℝ) (hδ:0<δ) (r:ι→ℝ),
      (∀ i j,i≠j→b*δ≤|r i-r j|)→∀ c:ι→ℂ,(∑ j,‖c j‖^2)≤1→
      Integrable (fun z=>∑ j,c j*(stripPacket δ hδ (r j)).inverse z)∧
      (∫ z,‖∑ j,c j*(stripPacket δ hδ (r j)).inverse z‖)≤B:=by
  let E0 : ℝ := ∫ ξ,‖stripBase ξ‖^2
  let E2 : Fin 2 → ℝ := fun i => ∫ ξ,‖partialIter i 2 stripBase ξ‖^2
  let E:ℝ:=E0+∑ i:Fin 2,E2 i
  let R:ℝ:=(10+b)/b
  let B:=1+Real.sqrt (∫ x,weightMoment x)*Real.sqrt (243*R*E)
  refine ⟨B,by unfold B;positivity,?_⟩
  intro ι _ δ hδ r hsep c hc
  let center:=fun i:ι=>(!₂[r i/δ,0]:Plane)
  have hE0:0≤E0:=integral_nonneg fun x=>sq_nonneg ‖stripBase x‖
  have hE2:∀ i,0≤E2 i:=fun i=>integral_nonneg fun x=>sq_nonneg ‖partialIter i 2 stripBase x‖
  have hE:0≤E:=add_nonneg hE0 (sum_nonneg fun i _=>hE2 i)
  have hO:∀ ξ,((univ.filter fun i=>ξ-center i∈tsupport (⇑stripBase)).card:ℝ)≤R:=by
    intro ξ
    let U:=univ.filter fun i=>ξ-center i∈tsupport (⇑stripBase)
    let rr:=fun i=>r i/δ
    have Hsep:∀ i∈U,∀ j∈U,i≠j→b≤|rr i-rr j|:=by
      intro i hi j hj hne
      unfold rr;rw [←sub_div,abs_div,abs_of_pos hδ];exact (le_div_iff₀ hδ).mpr (hsep i j hne)
    have Hw:∀ i∈U,|rr i-ξ 0|≤5:=by
      intro i hi
      have H:=(stripBase_tsupport (ξ-center i) (mem_filter.mp hi).2).1
      change |ξ 0-r i/δ|≤5 at H
      rwa [abs_sub_comm] at H
    have H:=separated_window_card U rr hb (by norm_num:0≤(5:ℝ)) Hsep Hw
    exact (le_div_iff₀ hb).mpr (by linarith)
  have h0:E0≤E:=le_add_of_nonneg_right (sum_nonneg fun i _=>hE2 i)
  have h2:∀ i:Fin 2,E2 i≤E:=by
    intro i
    exact (single_le_sum (fun j _=>hE2 j) (mem_univ i)).trans (le_add_of_nonneg_left hE0)
  have H:=translated_packet_bessel (fun _:ι=>stripBase) (fun _=>stripBase_compact) center hE hO (fun _=>h0)
    (fun i _=>h2 i) (stripScale δ hδ) c hc
  exact ⟨H.1,H.2.trans (by unfold B;linarith)⟩

theorem actual_strip_square {b:ℝ} (hb:0<b):
    ∃ C:ℝ,0<C∧∀ {ι:Type} [Fintype ι] (δ:ℝ) (hδ:0<δ) (r l u:ι→ℝ)
      (s:Spectrum),(∀ i j,i≠j→b*δ≤|r i-r j|)→(∀ i,l i≤u i)→
      squareEnergy (fun i=>((s.apply (stripPacket δ hδ (r i)).symbol).apply (horizontalInterval (l i) (u i))).inverse)^2
      ≤C*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨B,hB,HB⟩:=actual_strip_kernel hb
  let R:ℝ:=1+(10+b)/b
  have hR:1≤R:=by
    unfold R
    exact le_add_of_nonneg_right (by positivity)
  let C:=256*(32*R^2*B^2)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro ι _ δ hδ r l u s hsep hlu
  let p:=fun (_:Unit) (i:ι)=>stripPacket δ hδ (r i)
  let X:=fun i=>s.apply (p () i).symbol
  let Y:=fun i=>(X i).apply (horizontalInterval (l i) (u i))
  have hSpec:∀ ξ,∑ i:Unit,∑ j:ι,‖p i j ξ‖^2≤R^2:=by
    intro ξ
    simp only [Fintype.sum_unique]
    let U:=univ.filter fun i:ι=>stripPacket δ hδ (r i) ξ≠0
    have H0:(∑ j:ι,‖p () j ξ‖^2)=∑ j∈U,‖p () j ξ‖^2:=by
      unfold U;rw [sum_filter];apply sum_congr rfl;intro j hj
      split_ifs with H <;> simp_all [p]
    rw [H0]
    have H1:(∑ j∈U,‖p () j ξ‖^2)≤(U.card:ℝ):=by
      calc _≤∑ _∈U,(1:ℝ):=sum_le_sum (fun j _=>by simpa using pow_le_pow_left₀ (norm_nonneg _) (stripPacket_norm_le δ hδ (r j) ξ) 2)
           _=_:=by simp
    refine H1.trans ?_
    have H2:=strip_overlap r hδ hb hsep ξ
    change (U.card:ℝ)≤(10+b)/b at H2
    have hR0:0≤R:=by linarith
    have H3:(10+b)/b≤R:=by unfold R;linarith
    exact H2.trans (H3.trans (le_self_pow₀ hR (by norm_num)))
  have hK:∀ i:Unit,∀ c:ι→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(p i j).inverse z)∧(∫ z,‖∑ j,c j*(p i j).inverse z‖)≤B:=
    fun i c hc=>HB δ hδ r hsep c hc
  have H:=actual_mixed_packet_fourth p (A:=R) (B:=B) (by linarith) hB hSpec hK s.inverse s.inverse_continuous.measurable s.inverse_mem2
  simp only [Fintype.sum_unique] at H
  have hProf:∀ x,packetSq (p ()) s.inverse x^4=(squareProfile (fun i=>(X i).inverse) x)^2:=by
    intro x
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,packetSq_sq]
    unfold squareProfile X
    simp_rw [packetConv_spectrum]
  simp_rw [hProf] at H
  rw [lintegral_eq_ofReal_integral_nonneg (squareEnergy_integrable (fun i=>(X i).inverse_mem4)) (fun x=>sq_nonneg _),
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable s.inverse_mem4) (fun x=>pow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_mul (by positivity:0≤32*R^2*B^2)] at H
  have H1:= (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity:0≤32*R^2*B^2) (integral_nonneg fun x=>pow_nonneg (norm_nonneg (s.inverse x)) _))).mp H
  rw [←squareEnergy_sq] at H1
  have H2:=actual_interval_square X l u hlu
  have H3:=pow_le_pow_left₀ (show 0≤ squareEnergy (fun i=>(Y i).inverse) from Real.sqrt_nonneg _) H2 2
  change squareEnergy (fun i=>(Y i).inverse)^2≤_ at H3 ⊢
  rw [mul_pow] at H3
  exact H3.trans ((mul_le_mul_of_nonneg_left H1 (by positivity)).trans_eq (by unfold C;ring))

end
end R210.Actual

end

/-! ## R210.ActualBoundaryAssembly -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def boundarySymbol (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1) (J:ℕ):Symbol:=
  ⟨fun ξ=>↑(boundaryFn J ξ*Q ξ),Complex.continuous_ofReal.measurable.comp
    (((boundaryProfile_smooth.continuous.comp (by unfold radialDeficit;fun_prop:
      Continuous (fun ξ:Plane=>radialDeficit ξ/(coarseH J)^2))).mul hQ).measurable),⟨1,fun ξ=>by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (boundaryProfile_bound _) (hQb ξ) (abs_nonneg _) (by norm_num)).trans_eq (by ring)⟩⟩

def boundarySpectrum (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1)
    (N:ℕ) (α:ℝ) (J:ℕ):Spectrum:=(s.apply (boundarySymbol Q hQ hQb J)).apply (polygonSymbol N α)

lemma edgeInterval_unique {N:ℕ} (hN:128≤N) (α:ℝ) (x:ℝ)
    {i k:Fin (edgeCount N α+1)}
    (hi:x∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)))
    (hk:x∈Ioc (edgeLeft N α (edgeNumber hN α k)) (edgeRight N α (edgeNumber hN α k))):i=k:=by
  rcases lt_trichotomy i k with h|h|h
  · have H:=upperEdge_disjoint hN (edgeNumber_mem hN α i) (edgeNumber_mem hN α k) (edgeNumber_strictMono hN α h)
    exfalso;linarith [hi.1,hk.2,H]
  · exact h
  · have H:=upperEdge_disjoint hN (edgeNumber_mem hN α k) (edgeNumber_mem hN α i) (edgeNumber_strictMono hN α h)
    exfalso;linarith [hk.1,hi.2,H]

lemma leftEdges_ae {N:ℕ} (hN:128≤N) (α:ℝ):
    ∀ᵐ ξ ∂(volume:Measure Plane),∀ i:Fin (edgeCount N α+1),ξ 0≠edgeLeft N α (edgeNumber hN α i):=by
  rw [ae_all_iff]
  intro i
  let c:Plane:=!₂[edgeLeft N α (edgeNumber hN α i),0]
  filter_upwards [coord_translate_ne_zero_ae 0 c] with ξ h
  change coord 0 (c-ξ)≠0 at h
  unfold coord at h
  simp [PiLp.sub_apply,c,sub_ne_zero] at h
  exact Ne.symm h

lemma edgeInterval_coverage {N:ℕ} (hN:128≤N) (α:ℝ) {x:ℝ}
    (hx:|x|≤98/100) (hE:∀ i:Fin (edgeCount N α+1),x≠edgeLeft N α (edgeNumber hN α i)):
    ∃ i:Fin (edgeCount N α+1), x∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)):=by
  obtain ⟨j,hj,H⟩:=upperEdge_coverage hN α hx
  obtain ⟨i,hi⟩:=edgeNumber_surj hN α j hj
  rw [←hi] at H
  exact ⟨i,lt_of_le_of_ne H.1 (hE i).symm,H.2⟩

def boundaryX {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (s:Spectrum) (i:Fin (edgeCount N α+1)):Spectrum:=
  (s.apply (stripPacket (coarseH J) (coarseH_pos J) (edgeMid N α (edgeNumber hN α i))).symbol).apply
    (horizontalInterval (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)))

def boundaryA {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (i:Fin (edgeCount N α+1)):Spectrum:=
  edgePacket Q hQ (coarseH J) (apothem N) (edgeAngle hN α i) (coarseH_pos J)

def boundaryG {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (s:Spectrum) (i:Fin (edgeCount N α+1)):Spectrum:=
  ((boundaryX hN α J s i).apply (boundaryA hN α J Q hQ i).symbol).apply
    (centeredHalfspace (edgeAngle hN α i) (edgeCenter N α (edgeNumber hN α i)))

lemma boundaryX_apply {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (s:Spectrum) (i:Fin (edgeCount N α+1)) (ξ:Plane):
    boundaryX hN α J s i ξ=
      (if ξ 0∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)) then 1 else 0)*
      (stripPacket (coarseH J) (coarseH_pos J) (edgeMid N α (edgeNumber hN α i)) ξ*s ξ):=rfl

lemma boundaryG_apply {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (s:Spectrum) (i:Fin (edgeCount N α+1)) (ξ:Plane):
    boundaryG hN α J Q hQ s i ξ=
      (if coord (normalAngle N α (edgeNumber hN α i)) ξ≤apothem N then 1 else 0)*
      (boundaryA hN α J Q hQ i ξ*boundaryX hN α J s i ξ):=by
  change centeredHalfspace (edgeAngle hN α i) (edgeCenter N α (edgeNumber hN α i)) ξ*
    (boundaryA hN α J Q hQ i ξ*boundaryX hN α J s i ξ)=_
  rw [edgeAngle_fin]
  change (if coord (normalAngle N α (edgeNumber hN α i)) (ξ-edgeCenter N α (edgeNumber hN α i))≤0 then 1 else 0) * _=_
  simp only [coord_sub,edgeCenter_coord,sub_nonpos]

lemma boundaryG_support {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) (s:Spectrum) (i:Fin (edgeCount N α+1)) (ξ:Plane)
    (h:boundaryG hN α J Q hQ s i ξ≠0):
    ξ∈edgeArcCell N α J (edgeNumber hN α i):=by
  rw [boundaryG_apply,boundaryX_apply] at h
  have H0:ξ 0∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)):=by
    by_contra H;simp [H] at h
  have H1:boundaryA hN α J Q hQ i ξ≠0:=by intro hh;simp [hh] at h
  unfold boundaryA at H1
  rw [edgePacket_apply] at H1
  have H2:Q ξ≠0:=by intro hh;simp [hh] at H1
  have H3:boundaryFn J ξ≠0:=by intro hh;simp [hh] at H1
  exact ⟨⟨H0.1.le,H0.2⟩,hQsup ξ H2,H3⟩

lemma boundaryG_value {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (hd:coarseH J≤1/1024)
    (hd1:1/(N:ℝ)≤coarseH J) (hd2:coarseH J≤2/(N:ℝ))
    (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) (s:Spectrum) (i:Fin (edgeCount N α+1)) (ξ:Plane)
    (hx:ξ 0∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i))):
    boundaryG hN α J Q hQ s i ξ=boundarySpectrum s Q hQ.continuous hQb N α J ξ:=by
  let j:=edgeNumber hN α i
  have hj:=edgeNumber_mem hN α i
  rw [boundaryG_apply,boundaryX_apply,if_pos hx]
  have HA:boundaryA hN α J Q hQ i ξ=↑(boundaryFn J ξ*Q ξ):=by
    unfold boundaryA
    rw [edgeAngle_fin]
    exact edgePacket_cutoff_eq Q hQ hN hj hd hd1 hd2 hQsup ⟨hx.1.le,hx.2⟩
  rw [HA]
  change _=polygonSymbol N α ξ*(↑(boundaryFn J ξ*Q ξ)*s ξ)
  by_cases H0:boundaryFn J ξ=0
  · simp [H0]
  by_cases HQ:Q ξ=0
  · simp [HQ]
  have hy:=hQsup ξ HQ
  have H:=boundary_support_geometry (show coarseH J≤1/128 by linarith) H0 hy
  have hcoord:|ξ 0|≤apothem N:=H.1.trans (apothem_large hN)
  have Hmem:=actual_edge_membership (by omega:3≤N) α j (upperEdge_sin_pos hN hj) ξ ⟨hx.1.le,hx.2⟩ hcoord H.2.1
  have HP:stripPacket (coarseH J) (coarseH_pos J) (edgeMid N α j) ξ=1:=by
    apply stripPacket_one
    · have HH:=upperEdge_horizontal_close hN hj hd1 hd2 (show ξ 0∈Set.Icc _ _ from ⟨hx.1.le,hx.2⟩)
      have HE:edgeCenter N α j 0=edgeMid N α j:=by rw [edgeMid_eq];rfl
      rwa [HE] at HH
    · have hN2:=H.2.2.1
      have hM:=norm_plane_sq ξ
      nlinarith [sq_abs (ξ 1),sq_nonneg (ξ 0),norm_nonneg ξ,abs_nonneg (ξ 1)]
  rw [HP,one_mul,one_mul]
  change (if coord (normalAngle N α j) ξ≤apothem N then 1 else 0)*_=_
  by_cases hP:ξ∈polygon N α
  · rw [if_pos (Hmem.mp hP)]
    simp [polygonSymbol,hP]
  · rw [if_neg (fun h=>hP (Hmem.mpr h))]
    simp [polygonSymbol,hP]

lemma boundary_inverse_sum {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (hd:coarseH J≤1/1024)
    (hd1:1/(N:ℝ)≤coarseH J) (hd2:coarseH J≤2/(N:ℝ))
    (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) (s:Spectrum) (x:Plane):
    (boundarySpectrum s Q hQ.continuous hQb N α J).inverse x=∑ i,(boundaryG hN α J Q hQ s i).inverse x:=by
  rw [←sumSpectrum_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ ?_)
  filter_upwards [leftEdges_ae hN α] with ξ hE
  change boundarySpectrum s Q hQ.continuous hQb N α J ξ=∑ i,boundaryG hN α J Q hQ s i ξ
  by_cases H0:boundaryFn J ξ=0
  · have H:∀ i,boundaryG hN α J Q hQ s i ξ=0:=by
      intro i;by_contra h;exact (boundaryG_support hN α J Q hQ hQsup s i ξ h).2.2 H0
    simp [H,boundarySpectrum,Spectrum.apply,boundarySymbol,H0]
  by_cases HQ:Q ξ=0
  · have H:∀ i,boundaryA hN α J Q hQ i ξ=0:=by intro i;unfold boundaryA;rw [edgePacket_apply];simp [HQ]
    have H':∀ i,boundaryG hN α J Q hQ s i ξ=0:=by intro i;rw [boundaryG_apply,H];simp
    simp [H',boundarySpectrum,Spectrum.apply,boundarySymbol,HQ]
  have H:=boundary_support_geometry (show coarseH J≤1/128 by linarith) H0 (hQsup ξ HQ)
  obtain ⟨i,hi⟩:=edgeInterval_coverage hN α H.1 hE
  rw [Finset.sum_eq_single i]
  · exact (boundaryG_value hN α J hd hd1 hd2 Q hQ hQb hQsup s i ξ hi).symm
  · intro k hk hne
    have H:ξ 0∉Ioc (edgeLeft N α (edgeNumber hN α k)) (edgeRight N α (edgeNumber hN α k)):=fun h=>hne (edgeInterval_unique hN α (ξ 0) h hi)
    rw [boundaryG_apply,boundaryX_apply,if_neg H]
    simp
  · simp

end
end R210.Actual

end

/-! ## R210.ActualBoundaryUpper -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2900000

/-- Exact boundary term for an actual regular polygon, without replacing its
sloping edges by a smooth or polygonal model. All constants are independent
of the number of edges and of the rotation. -/
theorem actual_boundary_patch_upper (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1):
    ∃ D:ℝ,0≤D∧∀ (N:ℕ) (hN:128≤N) (α:ℝ) (J:ℕ),
      coarseH J≤1/1024→1/(N:ℝ)≤coarseH J→coarseH J≤2/(N:ℝ)→∀ s:Spectrum,
      (∫ x,‖(boundarySpectrum s Q hQ.continuous hQb N α J).inverse x‖^4)
        ≤D*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=by
  let b:=2*Real.sin (1/16)
  have hb:0<b:=mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))
  obtain ⟨K,hK,HK⟩:=actual_strip_square hb
  obtain ⟨C1,hC1,HC1⟩:=actual_edge_kernel_uniform Q hQ
  obtain ⟨C,hC,HC⟩:=actual_centered_halfspace_square 30001 C1 hC1
  let P:=2*(1+2*(8+Real.sqrt (4*68))/b)^2
  let D:=P*C^2*K
  have hP:0≤P:=by unfold P;positivity
  refine ⟨D,by unfold D;positivity,?_⟩
  intro N hN α J hδ h1 h2 s
  let δ:=coarseH J
  let E:=actualEdgeCells hN α J (show coarseH J≤1/128 by linarith) h1 h2
  let M:=edgeCount N α
  let r:=E.center
  let X:=boundaryX hN α J s
  let A:=boundaryA hN α J Q hQ
  let G:=boundaryG hN α J Q hQ s
  have hd:0<δ:=coarseH_pos J
  have Hsep:∀ i k:Fin (M+1),i≠k→b*δ≤|r i-r k|:=fun i k hik=>E.center_distance i k hik (by positivity)
  have Hle:∀ i,E.left i≤E.right i:=fun i=>by
    have H:b*δ≤E.right i-E.left i:=E.hWidth i
    linarith [mul_pos hb hd,H]
  have H1:=HK δ hd r E.left E.right s Hsep Hle
  change squareEnergy (fun i=>(X i).inverse)^2≤_ at H1
  have hA:∀ (i:Fin (M+1)) ξ,ξ-edgeCenter N α (edgeNumber hN α i)∉rectangle δ (δ^2) (edgeAngle hN α i) 30001→A i ξ=0:=by
    intro i ξ hi
    unfold A boundaryA
    rw [edgeAngle_fin]
    rw [edgeAngle_fin] at hi
    exact edgePacket_support Q hQ J (apothem N) _ ξ hi
  have hB:∀ (i:Fin (M+1)) z,‖(A i).inverse z‖≤C1*kernelP δ (δ^2) (edgeAngle hN α i) z:=
    fun i z=>HC1 hN δ _ hd (coarseH_le_one J) h1 z
  have H2:=HC δ (δ^2) hd (sq_pos_of_pos hd) (edgeAngle hN α) (edgeAngle_monotone hN α)
    (edgeAngle_range hN α) M (fun i=>edgeCenter N α (edgeNumber hN α i)) X A hA hB
  change squareEnergy (fun i=>(G i).inverse)≤_ at H2
  have H3:=pow_le_pow_left₀ (show 0≤ squareEnergy (fun i=>(G i).inverse) from Real.sqrt_nonneg _) H2 2
  rw [mul_pow,mul_pow,←pow_mul] at H3
  norm_num only at H3
  have H4:=actual_pair_overlap E hd hb (by norm_num) (by norm_num) G
    (fun i ξ h=>by
      by_contra hn
      exact h (boundaryG_support hN α J Q hQ hQsup s i ξ hn))
  simp_rw [boundary_inverse_sum hN α J hδ h1 h2 Q hQ hQb hQsup s]
  change (∫ x,‖∑ i,(G i).inverse x‖^4)≤_
  have hM:M≤N:=by
    have H:=upperEdges_card (by omega:0<N) α
    unfold M edgeCount;omega
  have hLog:Real.log (2+(M:ℝ))≤Real.log (2+(N:ℝ)):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hM 2)
  have hL:0≤Real.log (2+(M:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have hL4:=pow_le_pow_left₀ hL hLog 4
  calc
    _≤P*squareEnergy (fun i=>(G i).inverse)^2:=H4
    _≤P*(C^2*(Real.log (2+(M:ℝ)))^4*squareEnergy (fun i=>(X i).inverse)^2):=mul_le_mul_of_nonneg_left H3 hP
    _≤P*(C^2*(Real.log (2+(M:ℝ)))^4*(K*(∫ x,‖s.inverse x‖^4))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H1 (by positivity)) hP
    _≤_:=by
      unfold D
      have hI:0≤∫ x,‖s.inverse x‖^4:=integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _
      have HH:=mul_le_mul_of_nonneg_right hL4 (show 0≤P*C^2*K*(∫ x,‖s.inverse x‖^4) by positivity)
      convert HH using 1 <;> ring

end
end R210.Actual

end

/-! ## R210.ActualSmoothPatchUpper -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def fineEnergyByNat (s:Spectrum) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (j m:ℕ):ℝ:=
  if h:m<j+2 then
    ∑ k:CoarseLabel j,
      ∫ x,(blockMass (blockIndex (⟨m,h⟩:ScaleLabel j))
      (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j) (⟨m,h⟩:ScaleLabel j) i).inverse x‖^2) k)^2
  else 0

lemma fineEnergyByNat_nonneg (s:Spectrum) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1) (j m:ℕ):
    0≤fineEnergyByNat s Q hQ hQb j m:=by
  unfold fineEnergyByNat;split_ifs
  · exact sum_nonneg (fun k _=>integral_nonneg (fun _=>sq_nonneg _))
  · rfl

/-- Actual multiscale smooth disc patch fourth moment sum, with linear
rather than quadratic growth in the number of annular depths. -/
theorem actual_smooth_patch_annuli (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1):
    ∃ C:ℝ,0≤C∧∀ (J:ℕ) (s:Spectrum),
    (∑ j∈Finset.Icc 7 J,∫ x,‖(bandSpectrum s Q hQ.continuous hQb j).inverse x‖^4)≤
      C*(J+2)*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨A,hA,HA⟩:=actual_dyadic_annular_receiver 272 (by norm_num)
  obtain ⟨D,hD,HD⟩:=actual_fine_mixed_bound Q hQ hQb hQsup
  refine ⟨A*D,mul_nonneg hA hD,?_⟩
  intro J s
  let E:=fineEnergyByNat s Q hQ hQb
  let F:=∫ x,‖s.inverse x‖^4
  have hE (j m:ℕ):0≤E j m:=fineEnergyByNat_nonneg s Q hQ hQb j m
  have hF:0≤F:=integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)
  have H1:∀ j∈Finset.Icc 7 J,(∫ x,‖(bandSpectrum s Q hQ.continuous hQb j).inverse x‖^4)≤A*∑ m∈range (J+2),E j m:=by
    intro j hj
    have H:=HA j (bandSpectrum s Q hQ.continuous hQb j) (fun ξ h=>bandSpectrum_arc s Q hQ.continuous hQb hQsup j ξ h)
    have H2:(∑ m:ScaleLabel j,∑ k:CoarseLabel j,∫ x,
        (blockMass (blockIndex m) (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j) m i).inverse x‖^2) k)^2)=
        ∑ m∈range (j+2),E j m:=by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>E j i)]
      apply sum_congr rfl
      intro m hm
      unfold E fineEnergyByNat
      rw [dif_pos m.isLt]
    rw [H2] at H
    have Hsub:range (j+2)⊆range (J+2):=range_mono (Nat.add_le_add_right (Finset.mem_Icc.mp hj).2 2)
    exact H.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg Hsub (fun m _ _=>hE j m)) hA)
  have Hm:∀ m:ℕ,(∑ j∈Finset.Icc 7 J,E j m)≤D*F:=by
    intro m
    let T:Finset ℕ:=(Finset.Icc 7 J).filter (fun j=>m<j+2)
    have hT:∀ j∈T,7≤j:=fun _ hj=>(Finset.mem_Icc.mp (mem_filter.mp hj).1).1
    let w:(j:{j//j∈T})→ScaleLabel j.val:=fun j=>⟨m, (Finset.mem_filter.mp (show j.val∈(Finset.Icc 7 J).filter (fun k=>m<k+2) from j.prop)).2⟩
    have H:=HD T hT w s
    have He:(∑ j∈Finset.Icc 7 J,E j m)=∑ j∈T,E j m:=by
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj hj'
      have hn:¬m<j+2:=fun h=>hj' (mem_filter.mpr ⟨hj,h⟩)
      unfold E fineEnergyByNat
      rw [dif_neg hn]
    rw [He]
    have H3:(∑ j∈T,E j m)=∑ j:{j//j∈T},E j.val m:=by
      exact (sum_attach T (fun j=>E j m)).symm
    rw [H3]
    refine le_trans (le_of_eq ?_) H
    change ∑ j:{j//j∈T},E j.val m=_
    apply sum_congr rfl
    intro j hj
    unfold E fineEnergyByNat
    rw [dif_pos (show m<j.val+2 from (Finset.mem_filter.mp (show j.val∈(Finset.Icc 7 J).filter (fun k=>m<k+2) from j.prop)).2)]
  calc
    _≤∑ j∈Finset.Icc 7 J,A*∑ m∈range (J+2),E j m:=sum_le_sum H1
    _=A*(∑ m∈range (J+2),∑ j∈Finset.Icc 7 J,E j m):=by rw [←mul_sum,sum_comm]
    _≤A*(∑ _m∈range (J+2),D*F):=mul_le_mul_of_nonneg_left (sum_le_sum fun m _=>Hm m) hA
    _=_:=by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add];unfold F;norm_num;ring

lemma finite_sum_fourth {ι:Type*} (U:Finset ι) (f:ι→ℂ):
    ‖∑ i∈U,f i‖^4≤(U.card:ℝ)^3*(∑ i∈U,‖f i‖^4):=by
  have H0:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U f) 4
  have H1:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun i=>‖f i‖)
  have H2:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun i=>‖f i‖^2)
  have H3:=pow_le_pow_left₀ (sq_nonneg _) H1 2
  rw [←pow_mul,mul_pow] at H3
  norm_num only [Nat.reduceMul] at H3
  simp_rw [←pow_mul] at H2
  norm_num only [Nat.reduceMul] at H2
  refine H0.trans (H3.trans ?_)
  exact (mul_le_mul_of_nonneg_left H2 (sq_nonneg _)).trans_eq (by ring)

/-- True logarithmic smooth-disc upper for an actual fixed angular patch.
Here J is the dyadic depth, so the fourth moment grows at most (J+2)^4. -/
theorem actual_smooth_patch_upper (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1):
    ∃ C:ℝ,0≤C∧∀ J (s:Spectrum),
      (∫ x,‖∑ j∈Finset.Icc 7 J,(bandSpectrum s Q hQ.continuous hQb j).inverse x‖^4)≤
        C*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨C,hC,H⟩:=actual_smooth_patch_annuli Q hQ hQb hQsup
  refine ⟨C,hC,?_⟩
  intro J s
  let U:=Finset.Icc 7 J
  let f:=fun j=>(bandSpectrum s Q hQ.continuous hQb j).inverse
  have HF:∀ j,Integrable (fun x=>‖f j x‖^4):=fun j=>square_norm_integrable (bandSpectrum s Q hQ.continuous hQb j).inverse_mem4
  have hS:MemLp (fun x=>∑ j∈U,f j x) 4 volume:=memLp_finsetSum _ (fun j _=>(bandSpectrum s Q hQ.continuous hQb j).inverse_mem4)
  have HC:(U.card:ℝ)≤(J:ℝ)+2:=by
    have Hc:U.card≤(range (J+1)).card:=Finset.card_le_card (fun j hj=>Finset.mem_range.mpr (by have H:=Finset.mem_Icc.mp hj;omega))
    rw [card_range] at Hc
    exact (Nat.cast_le.mpr Hc).trans (by norm_num <;> linarith)
  have H1:(∫ x,‖∑ j∈U,f j x‖^4)≤(U.card:ℝ)^3*(∑ j∈U,∫ x,‖f j x‖^4):=by
    rw [←integral_finsetSum _ (fun j _=>HF j),←integral_const_mul]
    exact integral_mono (square_norm_integrable hS) ((integrable_finsetSum _ (fun j _=>HF j)).const_mul _) (fun x=>finite_sum_fourth U (fun j=>f j x))
  have H2:=H J s
  change (∑ j∈U,∫ x,‖f j x‖^4)≤C*(J+2)*(∫ x,‖s.inverse x‖^4) at H2
  have H3:=pow_le_pow_left₀ (Nat.cast_nonneg _) HC 3
  have hG:0≤∑ j∈U,∫ x,‖f j x‖^4:=sum_nonneg (fun j _=>integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _))
  exact H1.trans ((mul_le_mul H3 H2 hG (by positivity)).trans_eq (by ring))

end
end R210.Actual

end

/-! ## R210.ActualRotation -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Matrix
open scoped ENNReal Classical FourierTransform
noncomputable section
set_option maxHeartbeats 2000000

def quarterLinear:Plane→ₗ[ℝ]Plane:=Matrix.toEuclideanLin !![0,-1;1,0]
lemma quarterLinear_apply (x:Plane):quarterLinear x=!₂[-x 1,x 0]:=by
  apply PiLp.ext;intro i;fin_cases i <;> simp [quarterLinear,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

def quarterEquiv:Plane≃ₗ[ℝ]Plane:=LinearEquiv.ofBijective quarterLinear (by
  constructor
  · intro x y H
    rw [quarterLinear_apply,quarterLinear_apply] at H
    apply PiLp.ext;intro i;fin_cases i
    · simpa using congrArg (fun z:Plane=>z 1) H
    · simpa using congrArg (fun z:Plane=>z 0) H
  · intro y
    refine ⟨!₂[y 1,-y 0],?_⟩
    rw [quarterLinear_apply]
    apply PiLp.ext;intro i;fin_cases i <;> simp)

def quarterRotate:Plane≃ₗᵢ[ℝ]Plane:=
  { toLinearEquiv:=quarterEquiv
    norm_map':=fun x=>by
      change ‖quarterLinear x‖=‖x‖
      have H:‖quarterLinear x‖^2=‖x‖^2:=by
        rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two,quarterLinear_apply]
        simp [Real.norm_eq_abs,sq_abs,add_comm]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp H).elim id (fun h=>by linarith [norm_nonneg x,norm_nonneg (quarterLinear x)]) }

lemma quarterRotate_apply (x:Plane):quarterRotate x=!₂[-x 1,x 0]:=quarterLinear_apply x

def rotateIndex (k:Fin 4):Plane≃ₗᵢ[ℝ]Plane:=
  if k=0 then LinearIsometryEquiv.refl ℝ Plane
  else if k=1 then quarterRotate
  else if k=2 then quarterRotate.trans quarterRotate
  else (quarterRotate.trans quarterRotate).trans quarterRotate

lemma rotateIndex_second_0 (x:Plane):rotateIndex 0 x 1=x 1:=by simp [rotateIndex]
lemma rotateIndex_second_1 (x:Plane):rotateIndex 1 x 1=x 0:=by simp [rotateIndex,quarterRotate_apply]
lemma rotateIndex_second_2 (x:Plane):rotateIndex 2 x 1= -x 1:=by simp [rotateIndex,quarterRotate_apply]
lemma rotateIndex_second_3 (x:Plane):rotateIndex 3 x 1= -x 0:=by simp [rotateIndex,quarterRotate_apply]

def Spectrum.rotate (s:Spectrum) (A:Plane≃ₗᵢ[ℝ]Plane):Spectrum:=⟨s.fn ∘ A,s.meas.comp A.continuous.measurable,
    (A.measurePreserving.integrable_comp_emb A.toHomeomorph.measurableEmbedding).mpr s.int,by obtain ⟨B,hB⟩:=s.bound;exact ⟨B,fun ξ=>hB _⟩⟩
lemma Spectrum.rotate_inverse (s:Spectrum) (A:Plane≃ₗᵢ[ℝ]Plane) (x:Plane):
    (s.rotate A).inverse x=s.inverse (A x):=Real.fourierInv_comp_linearIsometry A s.fn x

lemma Spectrum.rotate_fourth (s:Spectrum) (A:Plane≃ₗᵢ[ℝ]Plane):
    (∫ x,‖(s.rotate A).inverse x‖^4)=∫ x,‖s.inverse x‖^4:=by
  simp_rw [Spectrum.rotate_inverse]
  exact A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding (fun x:Plane=>‖s.inverse x‖^4)

lemma radialDeficit_rotate (A:Plane≃ₗᵢ[ℝ]Plane) (x:Plane):radialDeficit (A x)=radialDeficit x:=by simp [radialDeficit_norm]

lemma band_rotates (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1)
    (A:Plane≃ₗᵢ[ℝ]Plane) (j:ℕ) (x:Plane):
    (bandSpectrum (s.rotate A) (Q ∘ A) (hQ.comp A.continuous) (fun ξ=>hQb (A ξ)) j).inverse x=
      (bandSpectrum s Q hQ hQb j).inverse (A x):=by
  rw [←Spectrum.rotate_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
  change ↑(bandFn j ξ*Q (A ξ))*s (A ξ)=↑(bandFn j (A ξ)*Q (A ξ))*s (A ξ)
  simp [bandFn,radialDeficit_rotate]

end
end R210.Actual

end

/-! ## R210.ActualAngularPatches -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

def angularGate (i:Fin 4) (x:Plane):ℝ:=Real.smoothTransition (4*(rotateIndex i x 1)-1)

def angularPatch (i:Fin 4) (x:Plane):ℝ:=
  if i=0 then angularGate 0 x else if i=1 then (1-angularGate 0 x)*angularGate 1 x
  else if i=2 then (1-angularGate 0 x)*(1-angularGate 1 x)*angularGate 2 x
  else (1-angularGate 0 x)*(1-angularGate 1 x)*(1-angularGate 2 x)*angularGate 3 x

lemma angularGate_smooth (i:Fin 4):ContDiff ℝ (↑(⊤:ℕ∞)) (angularGate i):=by
  unfold angularGate
  apply Real.smoothTransition.contDiff.comp
  have H:ContDiff ℝ (↑(⊤:ℕ∞)) (fun x:Plane=>rotateIndex i x 1):=
    (show ContDiff ℝ (↑(⊤:ℕ∞)) (fun z:Plane=>z 1) from contDiff_piLp_apply (p:=2)).comp (rotateIndex i).toContinuousLinearEquiv.contDiff
  exact (contDiff_const.mul H).sub contDiff_const

lemma angularPatch_smooth (i:Fin 4):ContDiff ℝ (↑(⊤:ℕ∞)) (angularPatch i):=by
  rcases i with ⟨k,hk⟩
  interval_cases k <;> simp [angularPatch] <;> 
    first | exact angularGate_smooth _
          | exact (contDiff_const.sub (angularGate_smooth _)).mul (angularGate_smooth _)
          | exact ((contDiff_const.sub (angularGate_smooth _)).mul (contDiff_const.sub (angularGate_smooth _))).mul (angularGate_smooth _)
          | exact (((contDiff_const.sub (angularGate_smooth _)).mul (contDiff_const.sub (angularGate_smooth _))).mul
              (contDiff_const.sub (angularGate_smooth _))).mul (angularGate_smooth _)

lemma angularGate_bounds (i:Fin 4) (x:Plane):angularGate i x∈Set.Icc (0:ℝ) 1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma angularGate_one (i:Fin 4) (x:Plane) (h:1/2≤rotateIndex i x 1):angularGate i x=1:=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma angularGate_support (i:Fin 4) (x:Plane) (h:angularGate i x≠0):1/4<rotateIndex i x 1:=by
  by_contra! H; exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
lemma angularPatch_bounds (i:Fin 4) (x:Plane):angularPatch i x∈Set.Icc (0:ℝ) 1:=by
  have h (i:Fin 4):angularGate i x∈Set.Icc (0:ℝ) 1:=angularGate_bounds i x
  have h1 (i:Fin 4):1-angularGate i x∈Set.Icc (0:ℝ) 1:=⟨by linarith [(h i).2],by linarith [(h i).1]⟩
  have hm {a b:ℝ} (ha:a∈Set.Icc (0:ℝ) 1) (hb:b∈Set.Icc (0:ℝ) 1):a*b∈Set.Icc (0:ℝ) 1:=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_mul ha.2 hb.2 hb.1 (by norm_num:0≤(1:ℝ))).trans_eq (by ring)⟩
  fin_cases i <;> simp [angularPatch] <;>
    first | exact h _ | exact hm (h1 _) (h _) | exact hm (hm (h1 _) (h1 _)) (h _) | exact hm (hm (hm (h1 _) (h1 _)) (h1 _)) (h _)

lemma angularPatch_support (i:Fin 4) (x:Plane) (h:angularPatch i x≠0):1/4<rotateIndex i x 1:=by
  apply angularGate_support i x
  intro H
  apply h
  rcases i with ⟨k,hk⟩
  interval_cases k <;> simp [angularPatch] at * <;> aesop

lemma angularPatch_sum (x:Plane) (h:3/4≤‖x‖^2):∑ i:Fin 4,angularPatch i x=1:=by
  have hNorm:‖x‖^2=(x 0)^2+(x 1)^2:=by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]
  have H:|x 0|≥1/2∨|x 1|≥1/2:=by
    by_contra! hbad
    have hA:|x 0|^2<(1/2:ℝ)^2:=pow_lt_pow_left₀ hbad.1 (abs_nonneg _) (by norm_num:2≠0)
    have hB:|x 1|^2<(1/2:ℝ)^2:=pow_lt_pow_left₀ hbad.2 (abs_nonneg _) (by norm_num:2≠0)
    rw [sq_abs] at hA hB
    nlinarith
  have Hg:angularGate 0 x=1∨angularGate 1 x=1∨angularGate 2 x=1∨angularGate 3 x=1:=by
    rcases H with H|H
    · rcases le_total (x 0) 0 with hn|hp
      · right;right;right;apply angularGate_one
        rw [rotateIndex_second_3,←abs_of_nonpos hn];exact H
      · right;left;apply angularGate_one
        rw [rotateIndex_second_1,←abs_of_nonneg hp];exact H
    · rcases le_total (x 1) 0 with hn|hp
      · right;right;left;apply angularGate_one
        rw [rotateIndex_second_2,←abs_of_nonpos hn];exact H
      · left;apply angularGate_one
        rw [rotateIndex_second_0,←abs_of_nonneg hp];exact H
  simp [Fin.sum_univ_succ,angularPatch]
  rcases Hg with H|H|H|H <;> rw [H] <;> ring

lemma band_norm_lower {j:ℕ} (hj:7 ≤ j) {ξ:Plane} (h:bandFn j ξ≠0):3/4≤‖ξ‖^2:=by
  have H:=band_actual_support h
  rw [radialDeficit_norm] at H
  have H2:=pow_le_pow_left₀ (coarseH_pos j).le (coarseH_small hj) 2
  nlinarith [H.2.2]

lemma boundary_norm_lower {j:ℕ} (hj:7 ≤ j) {ξ:Plane} (h:boundaryFn j ξ≠0):3/4≤‖ξ‖^2:=by
  have H:=(div_lt_iff₀ (sq_pos_of_pos (coarseH_pos j))).mp (boundaryProfile_support h).2
  rw [radialDeficit_norm] at H
  have H2:=pow_le_pow_left₀ (coarseH_pos j).le (coarseH_small hj) 2
  nlinarith

def upperPatch (i:Fin 4):Plane→ℝ:=angularPatch i ∘ (rotateIndex i).symm
lemma upperPatch_smooth (i:Fin 4):ContDiff ℝ (↑(⊤:ℕ∞)) (upperPatch i):=
  (angularPatch_smooth i).comp (rotateIndex i).symm.toContinuousLinearEquiv.contDiff
lemma upperPatch_bound (i:Fin 4) (x:Plane):|upperPatch i x|≤1:=by
  change |angularPatch i ((rotateIndex i).symm x)|≤1
  rw [abs_of_nonneg (angularPatch_bounds _ _).1]
  exact (angularPatch_bounds _ _).2
lemma upperPatch_support (i:Fin 4) (x:Plane) (h:upperPatch i x≠0):1/4<x 1:=by
  have H:=angularPatch_support i ((rotateIndex i).symm x) h
  rwa [LinearIsometryEquiv.apply_symm_apply] at H

end
end R210.Actual

end

/-! ## R210.ActualPolygonRotation -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma coord_quarter (θ:ℝ) (ξ:Plane):coord θ (quarterRotate ξ)=coord (θ-Real.pi/2) ξ:=by
  unfold coord;rw [quarterRotate_apply,Real.cos_sub,Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp
  ring

lemma coord_rotateIndex (θ:ℝ) (i:Fin 4) (ξ:Plane):
    coord θ (rotateIndex i ξ)=coord (θ-(i.val:ℝ)*Real.pi/2) ξ:=by
  fin_cases i
  · simp [rotateIndex]
  · simp [rotateIndex,coord_quarter]
  · simp [rotateIndex,coord_quarter]
    congr 1;ring
  · simp [rotateIndex,coord_quarter]
    congr 1;ring

lemma polygon_rotateIndex (N:ℕ) (α:ℝ) (i:Fin 4) (ξ:Plane):
    rotateIndex i ξ∈polygon N α↔ξ∈polygon N (α-(i.val:ℝ)*Real.pi/2):=by
  change (∀ j:ℤ,coord (normalAngle N α j) (rotateIndex i ξ)≤apothem N)↔_
  simp_rw [coord_rotateIndex]
  have H:∀ j:ℤ,normalAngle N α j-(i.val:ℝ)*Real.pi/2=normalAngle N (α-(i.val:ℝ)*Real.pi/2) j:=by intro j;unfold normalAngle;ring
  simp_rw [H]
  rfl

lemma polygon_rotateSymm (N:ℕ) (α:ℝ) (i:Fin 4) (ξ:Plane):
    (rotateIndex i).symm ξ∈polygon N α↔ξ∈polygon N (α+(i.val:ℝ)*Real.pi/2):=by
  have H:=polygon_rotateIndex N (α+(i.val:ℝ)*Real.pi/2) i ((rotateIndex i).symm ξ)
  rw [LinearIsometryEquiv.apply_symm_apply,add_sub_cancel_right] at H
  exact H.symm

lemma boundary_rotates (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1)
    (N:ℕ) (α:ℝ) (i:Fin 4) (J:ℕ) (x:Plane):
    (boundarySpectrum (s.rotate (rotateIndex i).symm) (Q ∘ (rotateIndex i).symm)
      (hQ.comp (rotateIndex i).symm.continuous) (fun ξ=>hQb ((rotateIndex i).symm ξ))
      N (α+(i.val:ℝ)*Real.pi/2) J).inverse x=
    (boundarySpectrum s Q hQ hQb N α J).inverse ((rotateIndex i).symm x):=by
  rw [←Spectrum.rotate_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
  let R:=(rotateIndex i).symm
  change polygonSymbol N (α+(i.val:ℝ)*Real.pi/2) ξ*(↑(boundaryFn J ξ*Q (R ξ))*s (R ξ))=
    polygonSymbol N α (R ξ)*(↑(boundaryFn J (R ξ)*Q (R ξ))*s (R ξ))
  have H:boundaryFn J (R ξ)=boundaryFn J ξ:=by unfold boundaryFn;rw [radialDeficit_rotate]
  rw [H]
  by_cases h:ξ∈polygon N (α+(i.val:ℝ)*Real.pi/2)
  · have h':R ξ∈polygon N α:=(polygon_rotateSymm N α i ξ).mpr h
    simp [polygonSymbol,h,h']
  · have h':R ξ∉polygon N α:=fun h'=>h ((polygon_rotateSymm N α i ξ).mp h')
    simp [polygonSymbol,h,h']

def rawBoundary (s:Spectrum) (N:ℕ) (α:ℝ) (J:ℕ):Spectrum:=boundarySpectrum s (fun _=>1) continuous_const (by simp) N α J

lemma boundary_norm_lower_scale {J:ℕ} (hd:coarseH J≤1/128) {ξ:Plane} (h:boundaryFn J ξ≠0):3/4≤‖ξ‖^2:=by
  have H:=boundary_support_deficit h
  rw [radialDeficit_norm] at H
  have H2:=pow_le_pow_left₀ (coarseH_pos J).le hd 2
  linarith [(abs_le.mp H).2]

lemma angularBoundary_sum (s:Spectrum) (N:ℕ) (α:ℝ) (J:ℕ) (hd:coarseH J≤1/128) (x:Plane):
    (rawBoundary s N α J).inverse x=∑ i:Fin 4,
      (boundarySpectrum s (angularPatch i) (angularPatch_smooth i).continuous
        (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) N α J).inverse x:=by
  rw [←sumSpectrum_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
  change polygonSymbol N α ξ*(↑(boundaryFn J ξ*1)*s ξ)=
    ∑ i:Fin 4,polygonSymbol N α ξ*(↑(boundaryFn J ξ*angularPatch i ξ)*s ξ)
  rw [←Finset.mul_sum,←Finset.sum_mul,←Complex.ofReal_sum,←Finset.mul_sum]
  by_cases H:boundaryFn J ξ=0
  · simp [H]
  · rw [angularPatch_sum ξ (boundary_norm_lower_scale hd H)]

theorem actual_boundary_upper :
    ∃ D:ℝ,0≤D∧∀ (N:ℕ) (hN:128≤N) (α:ℝ) (J:ℕ),
      coarseH J≤1/1024→1/(N:ℝ)≤coarseH J→coarseH J≤2/(N:ℝ)→∀ s:Spectrum,
      (∫ x,‖(rawBoundary s N α J).inverse x‖^4)
        ≤D*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=by
  have H (i:Fin 4):∃ D:ℝ,0≤D∧∀ (N:ℕ) (hN:128≤N) (α:ℝ) (J:ℕ),
      coarseH J≤1/1024→1/(N:ℝ)≤coarseH J→coarseH J≤2/(N:ℝ)→∀ s:Spectrum,
      (∫ x,‖(boundarySpectrum s (upperPatch i) (upperPatch_smooth i).continuous (upperPatch_bound i) N α J).inverse x‖^4)
      ≤D*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=
    actual_boundary_patch_upper _ (upperPatch_smooth i) (upperPatch_bound i) (upperPatch_support i)
  choose C hC HC using H
  let D:=64*∑ i,C i
  refine ⟨D,mul_nonneg (by norm_num) (sum_nonneg fun i _=>hC i),?_⟩
  intro N hN α J hd hd1 hd2 s
  let P:=fun i:Fin 4=>boundarySpectrum s (angularPatch i) (angularPatch_smooth i).continuous
      (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) N α J
  have hP:∀ i,(∫ x,‖(P i).inverse x‖^4)≤C i*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=by
    intro i
    let R:=(rotateIndex i).symm
    have Hi:=HC i N hN (α+(i.val:ℝ)*Real.pi/2) J hd hd1 hd2 (s.rotate R)
    rw [Spectrum.rotate_fourth] at Hi
    have he:∀ x,(boundarySpectrum (s.rotate R) (upperPatch i) (upperPatch_smooth i).continuous (upperPatch_bound i)
      N (α+(i.val:ℝ)*Real.pi/2) J).inverse x=(P i).inverse (R x):=by
      intro x
      exact boundary_rotates s (angularPatch i) (angularPatch_smooth i).continuous _ N α i J x
    simp_rw [he] at Hi
    have HM:=R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (fun x:Plane=>‖(P i).inverse x‖^4)
    change (∫ x,‖(P i).inverse (R x)‖^4)=(∫ x,‖(P i).inverse x‖^4) at HM
    rw [HM] at Hi
    exact Hi
  simp_rw [angularBoundary_sum s N α J (show coarseH J≤1/128 by linarith)]
  change (∫ x,‖∑ i:Fin 4,(P i).inverse x‖^4)≤_
  have hI (i:Fin 4):MemLp (P i).inverse 4 volume:=(P i).inverse_mem4
  have hTot:MemLp (fun x=>∑ i:Fin 4,(P i).inverse x) 4 volume:=memLp_finsetSum _ (fun i _=>hI i)
  have hF (i:Fin 4):Integrable (fun x=>‖(P i).inverse x‖^4):=square_norm_integrable (hI i)
  have H1:(∫ x,‖∑ i:Fin 4,(P i).inverse x‖^4)≤64*∑ i:Fin 4,∫ x,‖(P i).inverse x‖^4:=by
    rw [←integral_finsetSum _ (fun i _=>hF i),←integral_const_mul]
    apply integral_mono (square_norm_integrable hTot) ((integrable_finsetSum _ (fun i _=>hF i)).const_mul 64)
    intro x
    have H:=finite_sum_fourth (univ:Finset (Fin 4)) (fun i=>(P i).inverse x)
    norm_num at H
    exact H
  refine H1.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>hP i)) (by norm_num) |>.trans_eq ?_)
  unfold D
  rw [←sum_mul,←sum_mul]
  ring

end
end R210.Actual

end

/-! ## R210.ActualSmoothDiskUpper -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2800000

def rawBand (s:Spectrum) (j:ℕ):Spectrum:=bandSpectrum s (fun _=>1) continuous_const (by simp) j

lemma angularBand_sum (s:Spectrum) {j:ℕ} (hj:7 ≤ j) (x:Plane):
    (rawBand s j).inverse x=∑ i:Fin 4,
      (bandSpectrum s (angularPatch i) (angularPatch_smooth i).continuous
        (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) j).inverse x:=by
  let A:=fun i:Fin 4=>bandSpectrum s (angularPatch i) (angularPatch_smooth i).continuous
      (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) j
  rw [←sumSpectrum_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
  change ↑(bandFn j ξ*1)*s ξ=∑ i:Fin 4,↑(bandFn j ξ*angularPatch i ξ)*s ξ
  rw [←Finset.sum_mul,←Complex.ofReal_sum,←Finset.mul_sum]
  by_cases H:bandFn j ξ=0
  · simp [H]
  · rw [angularPatch_sum ξ (band_norm_lower hj H)]

theorem actual_smooth_disk_high :
    ∃ C:ℝ,0≤C∧∀ (J:ℕ) (s:Spectrum),
      (∫ x,‖∑ j∈Finset.Icc 7 J,(rawBand s j).inverse x‖^4)≤
        C*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=by
  have H (i:Fin 4):∃ C:ℝ,0≤C∧∀ J s,(∫ x,‖∑ j∈Finset.Icc 7 J,
      (bandSpectrum s (upperPatch i) (upperPatch_smooth i).continuous (upperPatch_bound i) j).inverse x‖^4)≤
        C*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=actual_smooth_patch_upper _ (upperPatch_smooth i) (upperPatch_bound i) (upperPatch_support i)
  choose C hC HC using H
  let D:=64*∑ i,C i
  refine ⟨D,mul_nonneg (by norm_num) (sum_nonneg fun i _=>hC i),?_⟩
  intro J s
  let U:=Finset.Icc 7 J
  let P:=fun (i:Fin 4) (j:ℕ)=>bandSpectrum s (angularPatch i) (angularPatch_smooth i).continuous
      (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) j
  have hP:∀ i,(∫ x,‖∑ j∈U,(P i j).inverse x‖^4)≤C i*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=by
    intro i
    let R:=(rotateIndex i).symm
    have Hi:=HC i J (s.rotate R)
    rw [Spectrum.rotate_fourth] at Hi
    have he:∀ j x,(bandSpectrum (s.rotate R) (upperPatch i) (upperPatch_smooth i).continuous (upperPatch_bound i) j).inverse x=(P i j).inverse (R x):=by
      intro j x
      exact band_rotates s (angularPatch i) (angularPatch_smooth i).continuous _ R j x
    simp_rw [he] at Hi
    have HM:=R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun x:Plane=>‖∑ j∈U,(P i j).inverse x‖^4)
    change (∫ x,‖∑ j∈U,(P i j).inverse (R x)‖^4)=(∫ x,‖∑ j∈U,(P i j).inverse x‖^4) at HM
    rw [HM] at Hi
    exact Hi
  have he:∀ x,(∑ j∈U,(rawBand s j).inverse x)=∑ i:Fin 4,∑ j∈U,(P i j).inverse x:=by
    intro x
    calc
      _=∑ j∈U,∑ i:Fin 4,(P i j).inverse x:=sum_congr rfl fun j hj=>angularBand_sum s (Finset.mem_Icc.mp hj).1 x
      _=_:=sum_comm
  change (∫ x,‖∑ j∈U,(rawBand s j).inverse x‖^4)≤_
  simp_rw [he]
  have hI (i:Fin 4):MemLp (fun x=>∑ j∈U,(P i j).inverse x) 4 volume:=
    memLp_finsetSum _ (fun j _=>(P i j).inverse_mem4)
  have hTot:MemLp (fun x=>∑ i:Fin 4,∑ j∈U,(P i j).inverse x) 4 volume:=
    memLp_finsetSum _ (fun i _=>hI i)
  have hF (i:Fin 4):Integrable (fun x=>‖∑ j∈U,(P i j).inverse x‖^4):=square_norm_integrable (hI i)
  have H1:(∫ x,‖∑ i:Fin 4,∑ j∈U,(P i j).inverse x‖^4)≤64*∑ i:Fin 4,∫ x,‖∑ j∈U,(P i j).inverse x‖^4:=by
    rw [←integral_finsetSum _ (fun i _=>hF i),←integral_const_mul]
    apply integral_mono (square_norm_integrable hTot) ((integrable_finsetSum _ (fun i _=>hF i)).const_mul 64)
    intro x
    have H:=finite_sum_fourth (univ:Finset (Fin 4)) (fun i=>∑ j∈U,(P i j).inverse x)
    norm_num at H
    exact H
  refine H1.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>hP i)) (by norm_num) |>.trans_eq ?_)
  unfold D
  rw [←sum_mul,←sum_mul]
  ring

/-- Actual fourth power scalar multiplier estimate for a fixed genuine
Schwartz symbol, using its true integrable inverse kernel and full L². -/
theorem actual_fixed_smooth_multiplier (a:𝓢(Plane,ℂ)) {K B:ℝ} (hK:0≤K) (hB:0<B)
    (ha:∀ x,‖a x‖≤K) (hL1:(∫ z,‖(spectrumOfSchwartz a).inverse z‖)≤B)
    (s:Spectrum):
    (∫ x,‖(s.apply (spectrumOfSchwartz a).symbol).inverse x‖^4)≤
      32*K^2*B^2*(∫ x,‖s.inverse x‖^4):=by
  let p:=fun (_:Unit) (_:Unit)=>spectrumOfSchwartz a
  have hSpec:∀ ξ,∑ i:Unit,∑ j:Unit,‖p i j ξ‖^2≤K^2:=by
    intro ξ;simp [p,spectrumOfSchwartz];exact pow_le_pow_left₀ (norm_nonneg _) (ha ξ) 2
  have hTop:∀ i:Unit,∀ c:Unit→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(p i j).inverse z)∧(∫ z,‖∑ j,c j*(p i j).inverse z‖)≤B:=by
    intro i c hc
    have hc1:‖c ()‖≤1:=by simp at hc;nlinarith [norm_nonneg (c ())]
    refine ⟨schwartz_kernel_sum_integrable (fun _=>a) c,?_⟩
    simp [p,norm_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right hc1 (integral_nonneg fun _=>norm_nonneg _)).trans (by simpa using hL1)
  have H:=actual_mixed_packet_fourth p hK hB hSpec hTop s.inverse s.inverse_continuous.measurable s.inverse_mem2
  have he:∀ x,packetSq (p ()) s.inverse x^4=‖(s.apply (spectrumOfSchwartz a).symbol).inverse x‖^4:=by
    intro x
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,packetSq_sq]
    simp [p,packetConv_spectrum,pow_mul]
    ring
  simp_rw [he] at H
  simp only [Fintype.sum_unique] at H
  rw [lintegral_eq_ofReal_integral_nonneg (square_norm_integrable (s.apply (spectrumOfSchwartz a).symbol).inverse_mem4) (fun _=>pow_nonneg (norm_nonneg _) _),
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable s.inverse_mem4) (fun _=>pow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_mul (by positivity:0≤32*K^2*B^2)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _))).mp H

end
end R210.Actual

end

/-! ## R210.ActualSmoothInterior -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def diskInteriorSpectrum (s:Spectrum) (J:ℕ):Spectrum:=(s.apply (spectrumOfSchwartz (smoothDiskSchwartz J)).symbol)

lemma smoothDisk_telescope {J:ℕ} (hj:6≤J) (ξ:Plane):
    smoothDiskFn J ξ=smoothDiskFn 6 ξ+∑ j∈Finset.Icc 7 J,(bandFn j ξ:ℂ):=by
  induction J,hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega),←add_assoc,←ih,←band_telescoping]
    ring

lemma diskInterior_inverse {J:ℕ} (hj:6≤J) (s:Spectrum) (x:Plane):
    (diskInteriorSpectrum s J).inverse x=(diskInteriorSpectrum s 6).inverse x+∑ j∈Finset.Icc 7 J,(rawBand s j).inverse x:=by
  let U:=Finset.Icc 7 J
  let A:Option U→Spectrum:=fun j=>match j with
    | none=>diskInteriorSpectrum s 6
    | some j=>rawBand s j
  calc
    _=(sumSpectrum A).inverse x:=by
      apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
      change smoothDiskFn J ξ*s ξ=∑ j,A j ξ
      rw [Fintype.sum_option]
      change _=smoothDiskFn 6 ξ*s ξ+∑ j:U,↑(bandFn j ξ*1)*s ξ
      rw [←Finset.sum_mul,←add_mul]
      congr 1
      simp only [mul_one]
      rw [smoothDisk_telescope hj]
      congr 1
      exact Finset.sum_attach U (fun j:ℕ=>(bandFn j ξ:ℂ)) |>.symm
    _=_:=by
      rw [sumSpectrum_inverse,Fintype.sum_option]
      change _ = _
      exact congrArg ((diskInteriorSpectrum s 6).inverse x+·) (Finset.sum_attach U (fun j:ℕ=>(rawBand s j).inverse x))

theorem actual_smooth_disk_interior :
    ∃ C:ℝ,0≤C∧∀ (J:ℕ),6≤J→∀ s:Spectrum,
      (∫ x,‖(diskInteriorSpectrum s J).inverse x‖^4)≤C*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨D,hD,HD⟩:=actual_smooth_disk_high
  let a:=smoothDiskSchwartz 6
  let B:ℝ:=1+∫ z:Plane,‖(spectrumOfSchwartz a).inverse z‖
  have hB0 : 0 ≤ ∫ z:Plane,‖(spectrumOfSchwartz a).inverse z‖ := integral_nonneg (fun z=>norm_nonneg _)
  have hB:0<B:=by unfold B;linarith [hB0]
  have hA:∀ x,‖a x‖≤1:=by intro ξ;change ‖(discStep (radialDeficit ξ/(coarseH 6)^2):ℂ)‖≤1;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (discStep_bounds _).1];exact (discStep_bounds _).2
  let C:=8*(32*B^2+D)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro J hJ s
  have H0:=actual_fixed_smooth_multiplier a (K:=1) (B:=B) (by norm_num) hB hA (by unfold B;linarith) s
  rw [one_pow,mul_one] at H0
  have H1:=HD J s
  let g:=fun x=>(diskInteriorSpectrum s 6).inverse x
  let h:=fun x=>∑ j∈Finset.Icc 7 J,(rawBand s j).inverse x
  have hg:MemLp g 4 volume:=(diskInteriorSpectrum s 6).inverse_mem4
  have hh:MemLp h 4 volume:=memLp_finsetSum _ (fun j _=>(rawBand s j).inverse_mem4)
  have HI:(∫ x,‖(diskInteriorSpectrum s J).inverse x‖^4)≤8*((∫ x,‖g x‖^4)+(∫ x,‖h x‖^4)):=by
    rw [←integral_add (square_norm_integrable hg) (square_norm_integrable hh),←integral_const_mul]
    apply integral_mono (square_norm_integrable (diskInteriorSpectrum s J).inverse_mem4)
      (((square_norm_integrable hg).add (square_norm_integrable hh)).const_mul _)
    intro x
    change ‖(diskInteriorSpectrum s J).inverse x‖^4≤8*(‖g x‖^4+‖h x‖^4)
    rw [diskInterior_inverse hJ]
    change ‖g x+h x‖^4≤8*(‖g x‖^4+‖h x‖^4)
    have H:=finite_sum_fourth (univ:Finset (Fin 2)) (fun i=>![g x,h x] i)
    norm_num [Fin.sum_univ_two] at H
    exact H
  have HE:1≤((J:ℝ)+2)^4:=one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) J])
  have hI:0≤∫ x,‖s.inverse x‖^4:=integral_nonneg fun x=>pow_nonneg (norm_nonneg _) _
  have H0' : (∫ x,‖g x‖^4)≤32*B^2*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=
    H0.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) HE) hI)
  exact HI.trans ((mul_le_mul_of_nonneg_left (add_le_add H0' H1) (by norm_num)).trans_eq (by unfold C;ring))
end
end R210.Actual

end

/-! ## R210.ActualPolygonUpper -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma smoothDisk_inside_polygon {N:ℕ} (hN:128≤N) (α:ℝ) {J:ℕ} (hδ:1/(N:ℝ)≤coarseH J)
    {ξ:Plane} (h:smoothDiskFn J ξ≠0):ξ∈polygon N α:=by
  have H:16*(coarseH J)^2<radialDeficit ξ:=by
    by_contra! hn
    have H':radialDeficit ξ/(coarseH J)^2≤16:=(div_le_iff₀ (sq_pos_of_pos (coarseH_pos J))).mpr hn
    apply h
    unfold smoothDiskFn
    rw [discStep_zero H',Complex.ofReal_zero]
  have HA:=(apothem_deficit hN hδ).2
  have HP:=apothem_pos (by omega:3≤N)
  rw [radialDeficit_norm] at H
  apply inner_disk_subset N α
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg ξ]

lemma polygon_decomp_symbol {N:ℕ} (hN:128≤N) (α:ℝ) {J:ℕ} (hδ:1/(N:ℝ)≤coarseH J) (ξ:Plane):
    polygonSymbol N α ξ=smoothDiskFn J ξ+polygonSymbol N α ξ*↑(boundaryFn J ξ):=by
  by_cases h:ξ∈polygon N α
  · have H:=polygon_subset_disk (by omega:3≤N) α h
    have Hn:‖ξ‖≤1:=by simpa [mem_closedBall,dist_zero_right] using H
    have H0:0≤radialDeficit ξ:=by rw [radialDeficit_norm];nlinarith [norm_nonneg ξ]
    have H1:boundaryFn J ξ=1-discStep (radialDeficit ξ/(coarseH J)^2):=
      boundaryProfile_inside (div_nonneg H0 (sq_nonneg _))
    simp [polygonSymbol,h,smoothDiskFn,H1]
  · have H:smoothDiskFn J ξ=0:=by by_contra hn;exact h (smoothDisk_inside_polygon hN α hδ hn)
    simp [polygonSymbol,h,H]

lemma polygon_inverse_decomp {N:ℕ} (hN:128≤N) (α:ℝ) {J:ℕ} (hδ:1/(N:ℝ)≤coarseH J)
    (s:Spectrum) (x:Plane):
    (s.apply (polygonSymbol N α)).inverse x=(diskInteriorSpectrum s J).inverse x+(rawBoundary s N α J).inverse x:=by
  let A:Fin 2→Spectrum:=![diskInteriorSpectrum s J,rawBoundary s N α J]
  calc
    _=(sumSpectrum A).inverse x:=by
      apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
      change polygonSymbol N α ξ*s ξ=∑ i,A i ξ
      rw [Fin.sum_univ_two]
      change _=smoothDiskFn J ξ*s ξ+polygonSymbol N α ξ*(↑(boundaryFn J ξ*1)*s ξ)
      rw [mul_one,←mul_assoc,←add_mul,←polygon_decomp_symbol hN α hδ]
    _=_:=by rw [sumSpectrum_inverse,Fin.sum_univ_two];rfl

lemma log2_scale {N:ℕ} (hN:1024≤N):
    10≤N.log2∧coarseH N.log2≤1/1024∧1/(N:ℝ)≤coarseH N.log2∧coarseH N.log2≤2/(N:ℝ):=by
  have hn:0<N:=by omega
  have hJ:10≤N.log2:=(Nat.le_log2 hn.ne').mpr (by norm_num;exact hN)
  have H:2^N.log2≤N:=(Nat.le_log2 hn.ne').mp le_rfl
  have H':N<2^(N.log2+1):=(Nat.log2_lt hn.ne').mp (by omega)
  have hn':0<(N:ℝ):=by exact_mod_cast hn
  have Hpow:0<(2:ℝ)^N.log2:=pow_pos (by norm_num) _
  have hJ':(1024:ℝ)≤(2:ℝ)^N.log2:=by
    convert pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hJ using 1 <;> norm_num
  rw [coarseH_eq,←one_div]
  refine ⟨hJ,(div_le_div_iff₀ Hpow (by norm_num:0<(1024:ℝ))).mpr (by linarith),?_,?_⟩
  · exact (div_le_div_iff₀ hn' Hpow).mpr (by simp only [one_mul];exact_mod_cast H)
  · exact (div_le_div_iff₀ Hpow hn').mpr (by
      have HH:(N:ℝ)<(2:ℝ)^(N.log2+1):=by exact_mod_cast H'
      rw [pow_succ] at HH;linarith)

lemma log2_le_log {N:ℕ} (hN:0<N):
    (N.log2:ℝ)+2≤(3/Real.log 2)*Real.log (2+(N:ℝ)):=by
  have H:2^N.log2≤N:=(Nat.le_log2 hN.ne').mp le_rfl
  have H':(2:ℝ)^N.log2≤(N:ℝ):=by exact_mod_cast H
  have HP:0<Real.log 2:=Real.log_pos (by norm_num)
  have HL:Real.log ((2:ℝ)^N.log2)≤Real.log (N:ℝ):=Real.log_le_log (pow_pos (by norm_num) _) H'
  rw [Real.log_pow] at HL
  have H2:Real.log (N:ℝ)≤Real.log (2+(N:ℝ)):=Real.log_le_log (by positivity) (by linarith)
  have H3:Real.log 2≤Real.log (2+(N:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  rw [div_mul_eq_mul_div,le_div_iff₀ HP]
  nlinarith

def partialPolygon (N:ℕ) (α:ℝ) (s:Spectrum):ℕ→Spectrum
  | 0=>s
  | k+1=>(partialPolygon N α s k).apply (centeredHalfspace (normalAngle N α (k:ℤ)) (edgeCenter N α (k:ℤ)))

lemma scalar_halfspace_fourth (s:Spectrum) (θ:ℝ) (c:Plane):
    (∫ x,‖(s.apply (centeredHalfspace θ c)).inverse x‖^4)≤16*(∫ x,‖s.inverse x‖^4):=by
  have H:=common_halfspace_square_centers (fun _:Unit=>s) θ (fun _=>c)
  have H':=pow_le_pow_left₀ (show 0≤ squareEnergy (fun _:Unit=>(s.apply (centeredHalfspace θ c)).inverse) from Real.sqrt_nonneg _) H 2
  rw [mul_pow,squareEnergy_sq,squareEnergy_sq] at H'
  simp only [squareProfile,Fintype.sum_unique] at H'
  simp_rw [←pow_mul] at H'
  norm_num at H'
  exact H'

lemma partialPolygon_bound (N:ℕ) (α:ℝ) (s:Spectrum) (k:ℕ):
    (∫ x,‖(partialPolygon N α s k).inverse x‖^4)≤(16:ℝ)^k*(∫ x,‖s.inverse x‖^4):=by
  induction k with
  | zero=>simp [partialPolygon]
  | succ k hk=>
    rw [partialPolygon]
    exact (scalar_halfspace_fourth _ _ _).trans ((mul_le_mul_of_nonneg_left hk (by norm_num)).trans_eq (by rw [pow_succ];ring))

lemma partialPolygon_fn (N:ℕ) (α:ℝ) (s:Spectrum) (k:ℕ) (ξ:Plane):
    partialPolygon N α s k ξ=(if ∀ j<k,coord (normalAngle N α (j:ℤ)) ξ≤apothem N then 1 else 0)*s ξ:=by
  induction k with
  | zero=>simp [partialPolygon]
  | succ k ih=>
    change centeredHalfspace (normalAngle N α (k:ℤ)) (edgeCenter N α k) ξ*partialPolygon N α s k ξ=_
    rw [ih]
    change (if coord (normalAngle N α (k:ℤ)) (ξ-edgeCenter N α k)≤0 then 1 else 0)*_=_
    simp only [coord_sub,edgeCenter_coord,sub_nonpos]
    by_cases hk:coord (normalAngle N α (k:ℤ)) ξ≤apothem N
    · have He:(∀ j<k+1,coord (normalAngle N α (j:ℤ)) ξ≤apothem N)↔∀ j<k,coord (normalAngle N α (j:ℤ)) ξ≤apothem N:=by
        constructor
        · intro H j hj;exact H j (by omega)
        · intro H j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
          · exact H j h
          · rwa [h]
      simp only [if_pos hk,one_mul,He]
    · have H:¬∀ j<k+1,coord (normalAngle N α (j:ℤ)) ξ≤apothem N:=fun h=>hk (h k (by omega))
      simp only [if_neg hk,zero_mul,if_neg H]

lemma small_polygon_bound {N:ℕ} (hN:0<N) (α:ℝ) (s:Spectrum):
    (∫ x,‖(s.apply (polygonSymbol N α)).inverse x‖^4)≤(16:ℝ)^N*(∫ x,‖s.inverse x‖^4):=by
  have H:(s.apply (polygonSymbol N α)).inverse=(partialPolygon N α s N).inverse:=by
    apply Spectrum.inverse_eq_ae _ _
    exact Eventually.of_forall fun ξ=>by
      change polygonSymbol N α ξ*s ξ=_
      rw [partialPolygon_fn]
      have H:ξ∈polygon N α↔∀ j<N,coord (normalAngle N α (j:ℤ)) ξ≤apothem N:=by
        rw [polygon_finite hN];constructor
        · intro h j hj;exact h ⟨j,hj⟩
        · intro h j;exact h j j.isLt
      by_cases h:ξ∈polygon N α
      · rw [if_pos (H.mp h)];simp [polygonSymbol,h]
      · rw [if_neg (fun hh=>h (H.mpr hh))];simp [polygonSymbol,h]
  rw [H]
  exact partialPolygon_bound N α s N

theorem actual_regular_polygon_spectral_upper :
    ∃ D:ℝ,0<D∧∀ (N:ℕ),3≤N→∀ (α:ℝ) (s:Spectrum),
      (∫ x,‖(s.apply (polygonSymbol N α)).inverse x‖^4)≤
        D*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨B,hB,HB⟩:=actual_boundary_upper
  obtain ⟨A,hA,HA⟩:=actual_smooth_disk_interior
  let L:=Real.log 2
  have hL:0<L:=Real.log_pos (by norm_num)
  let D:=1+8*(A*(3/L)^4+B)+(16:ℝ)^1024/L^4
  refine ⟨D,by unfold D;positivity,?_⟩
  intro N hN α s
  have hI:0≤∫ x,‖s.inverse x‖^4:=integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _
  have hlog:L≤Real.log (2+(N:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hlog0:0≤Real.log (2+(N:ℝ)):=hL.le.trans hlog
  by_cases hBig:1024≤N
  · let J:=N.log2
    obtain ⟨hJ,hd,h1,h2⟩:=log2_scale hBig
    have H1:=HB N (by omega) α J hd h1 h2 s
    have H2:=HA J (by omega) s
    have H3:=log2_le_log (by omega:0<N)
    have H4:=pow_le_pow_left₀ (show 0≤(J:ℝ)+2 by positivity) H3 4
    rw [mul_pow] at H4
    have H2':(∫ x,‖(diskInteriorSpectrum s J).inverse x‖^4)≤A*(3/L)^4*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=
      H2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H4 hA) hI).trans_eq (by ring))
    have HI:(∫ x,‖(s.apply (polygonSymbol N α)).inverse x‖^4)≤
      8*((∫ x,‖(diskInteriorSpectrum s J).inverse x‖^4)+(∫ x,‖(rawBoundary s N α J).inverse x‖^4)):=by
      rw [←integral_add (square_norm_integrable (diskInteriorSpectrum s J).inverse_mem4)
        (square_norm_integrable (rawBoundary s N α J).inverse_mem4),←integral_const_mul]
      apply integral_mono (square_norm_integrable (s.apply (polygonSymbol N α)).inverse_mem4)
        (((square_norm_integrable (diskInteriorSpectrum s J).inverse_mem4).add (square_norm_integrable (rawBoundary s N α J).inverse_mem4)).const_mul _)
      intro x
      change ‖(s.apply (polygonSymbol N α)).inverse x‖^4≤_
      rw [polygon_inverse_decomp (by omega:128≤N) α h1]
      have H:=finite_sum_fourth (univ:Finset (Fin 2)) (fun i=>![(diskInteriorSpectrum s J).inverse x,(rawBoundary s N α J).inverse x] i)
      norm_num [Fin.sum_univ_two] at H
      exact H
    have HH:=mul_le_mul_of_nonneg_left (add_le_add H2' H1) (by norm_num:0≤(8:ℝ))
    refine HI.trans (HH.trans ?_)
    have HD:8*(A*(3/L)^4+B)≤D:=by
      unfold D
      have H:0≤(16:ℝ)^1024/L^4:=by positivity
      linarith
    have Hmul:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HD (pow_nonneg hlog0 4)) hI
    convert Hmul using 1 <;> ring
  · have H:=small_polygon_bound (by omega:0<N) α s
    have HN:N≤1024:=by omega
    have H1:(16:ℝ)^N≤16^1024:=pow_le_pow_right₀ (by norm_num) HN
    have H2:16^1024≤D*(Real.log (2+(N:ℝ)))^4:=by
      have HD:(16:ℝ)^1024/L^4≤D:=by
        unfold D
        have H:0≤8*(A*(3/L)^4+B):=by positivity
        linarith
      have HE:=pow_le_pow_left₀ hL.le hlog 4
      calc
        _=(16:ℝ)^1024/L^4*L^4:=by field_simp [hL.ne']
        _≤D*(Real.log (2+(N:ℝ)))^4:=mul_le_mul HD HE (pow_nonneg hL.le _) (by unfold D;positivity)
    exact H.trans (mul_le_mul_of_nonneg_right (H1.trans H2) hI)

end
end R210.Actual

end

/-! ## R210.ActualDiskDifference -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1700000

def diskSymbol:Symbol:=⟨(closedBall (0:Plane) 1).indicator (fun _=>1),
  measurable_const.indicator measurableSet_closedBall,⟨1,fun ξ=>by by_cases h:ξ∈closedBall (0:Plane) 1 <;> simp [h]⟩⟩

theorem disk_polygon_diff_volume {N:ℕ} (hN:3≤N) (α:ℝ):
    volume (closedBall (0:Plane) 1\polygon N α)≤ENNReal.ofReal (Real.pi^3/(N:ℝ)^2):=by
  have hA:=apothem_pos hN
  have hD:closedBall (0:Plane) 1\polygon N α⊆closedBall (0:Plane) 1\closedBall 0 (apothem N):=
    diff_subset_diff_right (inner_disk_subset N α)
  refine (measure_mono hD).trans ?_
  rw [measure_diff (closedBall_subset_closedBall (apothem_le_one N)) measurableSet_closedBall.nullMeasurableSet
    ((isCompact_closedBall (0:Plane) (apothem N)).measure_ne_top)]
  rw [EuclideanSpace.volume_closedBall_fin_two,EuclideanSpace.volume_closedBall_fin_two]
  rw [←ENNReal.ofReal_pow (by norm_num:0≤(1:ℝ)),←ENNReal.ofReal_pow hA.le,
    ←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
  rw [←ENNReal.ofReal_sub]
  · apply ENNReal.ofReal_le_ofReal
    unfold apothem
    have hSin:|Real.sin (Real.pi/(N:ℝ))|≤|Real.pi/(N:ℝ)|:=Real.abs_sin_le_abs
    have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
    rw [abs_of_pos (div_pos Real.pi_pos hn)] at hSin
    have hSq:=pow_le_pow_left₀ (abs_nonneg _) hSin 2
    rw [sq_abs,div_pow] at hSq
    have hTrig:=Real.sin_sq_add_cos_sq (Real.pi/(N:ℝ))
    calc
      _=Real.pi*(Real.sin (Real.pi/(N:ℝ)))^2:=by
        rw [←show 1-(Real.cos (Real.pi/(N:ℝ)))^2=(Real.sin (Real.pi/(N:ℝ)))^2 by linarith]
        ring
      _≤Real.pi*(Real.pi^2/(N:ℝ)^2):=mul_le_mul_of_nonneg_left hSq Real.pi_pos.le
      _=_:=by ring
  · nlinarith [apothem_le_one N,hA,Real.pi_pos,mul_nonneg Real.pi_pos.le (show 0≤1-apothem N^2 by nlinarith [apothem_le_one N,hA])]

lemma disk_polygon_difference_fn {N:ℕ} (hN:3≤N) (α:ℝ) (ξ:Plane):
    diskSymbol ξ-polygonSymbol N α ξ=(closedBall (0:Plane) 1\polygon N α).indicator (fun _=>1) ξ:=by
  have H:=polygon_subset_disk hN α
  by_cases hD:ξ∈closedBall (0:Plane) 1 <;> by_cases hP:ξ∈polygon N α
  · simp [diskSymbol,polygonSymbol,hD,hP]
  · simp [diskSymbol,polygonSymbol,hD,hP]
  · exact (hD (H hP)).elim
  · simp [diskSymbol,polygonSymbol,hD,hP]

end
end R210.Actual

end

/-! ## R210.ActualDiskError -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- The actual disc–polygon Fourier operator error on any L¹∩L² input,
uniformly at every physical point and every rotation. -/
theorem actual_disk_polygon_error {N:ℕ} (hN:3≤N) (α:ℝ)
    (f:Plane→ℂ) (hf1:Integrable f) (hf2:MemLp f 2 volume) (x:Plane):
    ‖pointwiseT diskSymbol (hf2.toLp f) x-pointwiseT (polygonSymbol N α) (hf2.toLp f) x‖≤
      (Real.pi^3/(N:ℝ)^2)*(∫ y,‖f y‖):=by
  let D:=closedBall (0:Plane) 1\polygon N α
  have hDm:MeasurableSet D:=measurableSet_closedBall.diff (polygon_closed N α).measurableSet
  have hDfinite:volume D≠⊤:=ne_top_of_le_ne_top (isCompact_closedBall (0:Plane) 1).measure_ne_top (measure_mono diff_subset)
  let g:=hf2.toLp f
  have hF:𝓕 f=ᵐ[volume] F g:=R248.Actual.actualFourier_forward_ae hf1 hf2
  have hBound:∀ ξ,‖𝓕 f ξ‖≤∫ y,‖f y‖:=by
    intro ξ
    rw [Real.fourier_eq']
    apply norm_integral_le_of_norm_le hf1.norm
    filter_upwards with y
    simp [norm_smul,Complex.norm_exp]
  have hK:Integrable (D.indicator (fun _=>(∫ y,‖f y‖))):=
    (integrableOn_const hDfinite).integrable_indicator hDm
  have hP:CompactFrequency diskSymbol:=⟨1,fun ξ hξ=>by change (closedBall (0:Plane) 1).indicator (fun _=>(1:ℂ)) ξ=0;exact indicator_of_notMem hξ _⟩
  let E:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hE:Measurable E:=by unfold E;fun_prop
  have hEn:∀ ξ,‖E ξ‖≤1:=by intro ξ;unfold E;rw [Complex.norm_exp];simp
  have hI (m:Symbol) (hm:CompactFrequency m):Integrable (fun ξ=>E ξ*(m ξ*F g ξ)):=
    (compact_frequency_integrable m hm g).bdd_mul (c := 1) hE.aestronglyMeasurable (Filter.Eventually.of_forall hEn)
  unfold pointwiseT
  simp_rw [Real.fourierInv_eq',smul_eq_mul]
  change ‖(∫ ξ,E ξ*(diskSymbol ξ*F g ξ))-(∫ ξ,E ξ*(polygonSymbol N α ξ*F g ξ))‖≤_
  rw [←integral_sub (hI diskSymbol hP) (hI (polygonSymbol N α) (polygonSymbol_compact hN α))]
  have H:‖∫ ξ,E ξ*(diskSymbol ξ*F g ξ)-E ξ*(polygonSymbol N α ξ*F g ξ)‖≤
      ∫ ξ,D.indicator (fun _=>∫ y,‖f y‖) ξ:=by
    apply norm_integral_le_of_norm_le hK
    filter_upwards [hF] with ξ hξ
    rw [show E ξ*(diskSymbol ξ*F g ξ)-E ξ*(polygonSymbol N α ξ*F g ξ)=E ξ*((diskSymbol ξ-polygonSymbol N α ξ)*F g ξ) by ring,
      disk_polygon_difference_fn hN α]
    change ‖E ξ*(D.indicator (fun _=>(1:ℂ)) ξ*F g ξ)‖≤_
    by_cases h:ξ∈D
    · rw [indicator_of_mem h,indicator_of_mem h,one_mul,norm_mul,←hξ]
      exact (mul_le_mul_of_nonneg_right (hEn ξ) (norm_nonneg _)).trans (by simpa using hBound ξ)
    · simp [h]
  refine H.trans ?_
  rw [integral_indicator hDm,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  have hV:=ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (disk_polygon_diff_volume hN α)
  rw [ENNReal.toReal_ofReal (by positivity)] at hV
  exact mul_le_mul_of_nonneg_right hV (integral_nonneg (fun _=>norm_nonneg _))

end
end R210.Actual

end

/-! ## R210.ActualLpCompletionTools -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical FourierTransform SchwartzMap Topology
noncomputable section
set_option maxHeartbeats 2400000

lemma eLpNorm_power_eq (f:Plane→ℂ) {p:ℝ} (hp:0<p):
    (eLpNorm' f p volume)^p=∫⁻ x,‖f x‖ₑ^p:=
  (lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp).symm

lemma eLpNorm_pow4_integral {f:Plane→ℂ} (hf:MemLp f 4 volume):
    (eLpNorm f 4 volume)^4=ENNReal.ofReal (∫ x,‖f x‖^4):=by
  have H : eLpNorm f (ENNReal.ofReal 4) volume ^ (4:ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (4:ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : (0:ℝ)<4)) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4)]
    exact eLpNorm_power_eq f (by norm_num)
  norm_num [ENNReal.rpow_natCast] at H
  rw [H,←lintegral_eq_ofReal_integral_nonneg (square_norm_integrable hf) (fun x=>pow_nonneg (norm_nonneg _) _)]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  simp [←ofReal_norm]

lemma realLpNorm_eq {f:Plane→ℂ} {p:ℝ} (hp:0<p) (hf:MemLp f (ENNReal.ofReal p) volume):
    (eLpNorm f (ENNReal.ofReal p) volume).toReal=(∫ x,‖f x‖^p)^(1/p):=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,←ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x=>Real.rpow_nonneg (norm_nonneg _) _) ((hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable)]
  congr 1
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp [←ofReal_norm]

def spatialTrunc (f:Plane→ℂ) (n:ℕ):Plane→ℂ:=(closedBall (0:Plane) (n:ℝ)).indicator f

lemma spatialTrunc_mem {f:Plane→ℂ} {p:ℝ≥0∞} (hf:MemLp f p volume) (n:ℕ):
    MemLp (spatialTrunc f n) p volume:=hf.indicator measurableSet_closedBall.nullMeasurableSet

lemma spatialTrunc_int {f:Plane→ℂ} (hf:MemLp f 2 volume) (n:ℕ):Integrable (spatialTrunc f n):=
  integrable_of_support_ball (spatialTrunc_mem hf n) (fun x hx=>indicator_of_notMem hx _)

lemma spatialTrunc_pointwise (f:Plane→ℂ) (x:Plane):
    ∀ᶠ n:ℕ in atTop, spatialTrunc f n x=f x:=by
  obtain ⟨n,hn⟩:=exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop n] with m hm
  unfold spatialTrunc
  rw [indicator_of_mem (show x∈closedBall (0:Plane) (m:ℝ) from by rw [mem_closedBall,dist_zero_right];exact hn.trans (by exact_mod_cast hm))]

lemma spatialTrunc_sub_norm (f:Plane→ℂ) (n:ℕ) (x:Plane):
    ‖spatialTrunc f n x-f x‖≤‖f x‖:=by
  unfold spatialTrunc
  by_cases h:x∈closedBall (0:Plane) (n:ℝ) <;> simp [h]

theorem spatialTrunc_eLpNorm_tendsto {f:Plane→ℂ} {p:ℝ} (hp:1≤p)
    (hf:MemLp f (ENNReal.ofReal p) volume):
    Tendsto (fun n=>eLpNorm (spatialTrunc f n-f) (ENNReal.ofReal p) volume) atTop (𝓝 0):=by
  have hp0:0<p:=by linarith
  have htr (n:ℕ) : eLpNorm (spatialTrunc f n - f) (ENNReal.ofReal p) volume =
      (∫⁻ x, ‖spatialTrunc f n x - f x‖ₑ ^ p) ^ (1 / p) := by
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top ((spatialTrunc_mem hf n).sub hf).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, Pi.sub_apply]
  simp_rw [htr]
  have H: Tendsto (fun n:ℕ=>∫⁻ x,‖spatialTrunc f n x-f x‖ₑ^p) atTop (𝓝 0):=by
    rw [←lintegral_zero]
    apply tendsto_lintegral_of_dominated_convergence' (fun x=>‖f x‖ₑ^p)
    · intro n;exact (((spatialTrunc_mem hf n).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm.pow_const _)
    · intro n
      exact Eventually.of_forall fun x=>ENNReal.rpow_le_rpow (by simp only [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (spatialTrunc_sub_norm f n x)) hp0.le
    · have hfp := eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hp0.le] at hfp
      rw [←eLpNorm_power_eq f hp0, ←hfp]
      exact (ENNReal.rpow_lt_top_of_nonneg hp0.le hf.eLpNorm_ne_top).ne
    · exact Eventually.of_forall fun x=>tendsto_const_nhds.congr' (by
        filter_upwards [spatialTrunc_pointwise f x] with n hn;rw [hn,sub_self,enorm_zero,ENNReal.zero_rpow_of_pos hp0])
  have H':Tendsto (fun n:ℕ=>(∫⁻ x,‖spatialTrunc f n x-f x‖ₑ^p)^(1/p)) atTop (𝓝 ((0:ℝ≥0∞)^(1/p))):=
    (ENNReal.continuous_rpow_const.tendsto _).comp H
  rw [ENNReal.zero_rpow_of_pos (by positivity:0<1/p)] at H'
  exact H'

theorem spatialTrunc_tendsto_L2 {f:Plane→ℂ} (hf:MemLp f 2 volume):
    Tendsto (fun n=>(spatialTrunc_mem hf n).toLp (spatialTrunc f n)) atTop (𝓝 (hf.toLp f)):=by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (spatialTrunc f) (spatialTrunc_mem hf) f hf]
  simpa using spatialTrunc_eLpNorm_tendsto (p:=2) (by norm_num) (show MemLp f (ENNReal.ofReal 2) volume by simpa using hf)

def TLinear (m:Symbol):L2→ₗ[ℂ]L2 where
  toFun:=T m
  map_add':=T_add m
  map_smul':=by
    intro c f
    apply F.injective
    rw [map_smul,T_fourier,T_fourier,map_smul]
    apply Lp.ext
    filter_upwards [frequency_ae m (c•F f),frequency_ae m (F f),Lp.coeFn_smul c (F f),Lp.coeFn_smul c (frequency m (F f))] with ξ h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h3,h4]
    simp [Pi.smul_apply,smul_eq_mul,h2]
    ring

def TContinuous (m:Symbol):L2→L[ℂ]L2:=
  (TLinear m).mkContinuous m.bounded.choose (T_norm_le m m.bounded.choose_spec)

lemma TContinuous_apply (m:Symbol) (f:L2):TContinuous m f=T m f:=rfl

end
end R210.Actual

end

/-! ## R210.ActualPhysicalCutoff -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def freqBump : ContDiffBump (0:Plane):=⟨1,2,by norm_num,by norm_num⟩
def freqCutoff : 𝓢(Plane,ℂ):=
  R493.actualSchwartzOfCompact (fun ξ=>↑(freqBump ξ)) (Complex.ofRealCLM.contDiff.comp freqBump.contDiff)
    (by
      apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 2)
      intro x hx
      change (freqBump x:ℂ)=0
      rw [freqBump.zero_of_le_dist (le_of_lt (lt_of_not_ge hx)),Complex.ofReal_zero])

lemma freqCutoff_apply (ξ:Plane):freqCutoff ξ=↑(freqBump ξ):=rfl

lemma freqCutoff_one (ξ:Plane) (hξ:ξ∈closedBall (0:Plane) 1):freqCutoff ξ=1:=by
  rw [freqCutoff_apply,freqBump.one_of_mem_closedBall hξ,Complex.ofReal_one]

lemma freqCutoff_bound (ξ:Plane):‖freqCutoff ξ‖≤1:=by
  rw [freqCutoff_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg freqBump.nonneg]
  exact freqBump.le_one

lemma freqCutoff_support (ξ:Plane) (hξ:ξ∉closedBall (0:Plane) 2):freqCutoff ξ=0:=by
  rw [freqCutoff_apply,freqBump.zero_of_le_dist (le_of_lt (lt_of_not_ge hξ)),Complex.ofReal_zero]

lemma fourier_integrable_bound {f:Plane→ℂ} (hf:Integrable f) (ξ:Plane):
    ‖𝓕 f ξ‖≤∫ y,‖f y‖:=by
  rw [Real.fourier_eq']
  apply norm_integral_le_of_norm_le hf.norm
  filter_upwards with y
  simp [norm_smul,Complex.norm_exp]

def cutPhysicalSpectrum (f:Plane→ℂ) (hf:Integrable f):Spectrum:=by
  let a:=freqCutoff
  have hfC:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous (L:=innerₗ Plane)
    Real.continuous_fourierChar continuous_inner hf
  refine ⟨fun ξ=>a ξ*𝓕 f ξ,a.continuous.measurable.mul hfC.measurable,?_,?_⟩
  · have hInt:Integrable (⇑a) volume:=a.integrable
    simpa only [mul_comm] using hInt.bdd_mul hfC.measurable.aestronglyMeasurable (Eventually.of_forall (fourier_integrable_bound hf))
  · refine ⟨∫ y,‖f y‖,?_⟩
    intro ξ
    rw [norm_mul]
    exact (mul_le_mul (freqCutoff_bound ξ) (fourier_integrable_bound hf ξ) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

lemma cutPhysicalSpectrum_inverse {f:Plane→ℂ} (hf:Integrable f) (hf2:MemLp f 2 volume) (x:Plane):
    (cutPhysicalSpectrum f hf).inverse x=packetConv (spectrumOfSchwartz freqCutoff) f x:=by
  unfold packetConv
  rw [←actual_L2_convolution_rep (spectrumOfSchwartz freqCutoff) hf2]
  unfold pointwiseT Spectrum.inverse
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [R248.Actual.actualFourier_forward_ae hf hf2] with ξ hξ
  change _ • (freqCutoff ξ*𝓕 f ξ)=_ • (freqCutoff ξ*F (hf2.toLp f) ξ)
  rw [hξ]

lemma cutPhysical_polygon_eq {f:Plane→ℂ} (hf:Integrable f) (hf2:MemLp f 2 volume)
    {N:ℕ} (hN:3≤N) (α:ℝ):
    T (polygonSymbol N α) (hf2.toLp f)=T (polygonSymbol N α) (cutPhysicalSpectrum f hf).l2:=by
  apply F.injective
  rw [T_fourier,T_fourier,show F (cutPhysicalSpectrum f hf).l2=(cutPhysicalSpectrum f hf).mem2.toLp _ from F.apply_symm_apply _]
  apply Lp.ext
  filter_upwards [frequency_ae (polygonSymbol N α) (F (hf2.toLp f)),
    frequency_ae (polygonSymbol N α) ((cutPhysicalSpectrum f hf).mem2.toLp _),
    R248.Actual.actualFourier_forward_ae hf hf2,(cutPhysicalSpectrum f hf).mem2.coeFn_toLp] with ξ h1 h2 h3 h4
  rw [h1,h2,h4,←h3]
  change polygonSymbol N α ξ*𝓕 f ξ=polygonSymbol N α ξ*(freqCutoff ξ*𝓕 f ξ)
  by_cases h:ξ∈polygon N α
  · rw [freqCutoff_one ξ (polygon_subset_disk hN α h),one_mul]
  · simp [polygonSymbol,h]

theorem cutPhysical_fourth :
    ∃ K:ℝ,0<K∧∀ (f:Plane→ℂ) (hf:Integrable f),MemLp f 2 volume→MemLp f 4 volume→
      (∫ x,‖(cutPhysicalSpectrum f hf).inverse x‖^4)≤K*(∫ x,‖f x‖^4):=by
  let a:=freqCutoff
  let B:ℝ:=1+∫ z:Plane,‖(spectrumOfSchwartz a).inverse z‖
  have hB0:0≤∫ z:Plane,‖(spectrumOfSchwartz a).inverse z‖:=integral_nonneg fun _=>norm_nonneg _
  have hB:0<B:=by unfold B;linarith
  let K:=32*B^2
  refine ⟨K,by unfold K;positivity,?_⟩
  intro f hf hf2 hf4
  let p:=fun (_:Unit) (_:Unit)=>spectrumOfSchwartz a
  have hSpec:∀ ξ,∑ i:Unit,∑ j:Unit,‖p i j ξ‖^2≤(1:ℝ)^2:=by
    intro ξ;simp [p,spectrumOfSchwartz];exact freqCutoff_bound ξ
  have hTop:∀ i:Unit,∀ c:Unit→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(p i j).inverse z)∧(∫ z,‖∑ j,c j*(p i j).inverse z‖)≤B:=by
    intro i c hc
    have hc1:‖c ()‖≤1:=by simp at hc;nlinarith [norm_nonneg (c ())]
    refine ⟨schwartz_kernel_sum_integrable (fun _=>a) c,?_⟩
    simp [p,norm_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right hc1 hB0).trans (by unfold B;linarith)
  -- Use a genuine measurable representative of the given L² function.
  let g:=hf2.aestronglyMeasurable.mk f
  have hfg:g=ᵐ[volume] f:=hf2.aestronglyMeasurable.ae_eq_mk.symm
  have hg2:=hf2.ae_eq hfg.symm
  have hgM:Measurable g:=hf2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have H:=actual_mixed_packet_fourth p (A:=1) (B:=B) (by norm_num) hB hSpec hTop g hgM hg2
  have he:∀ x,packetSq (p ()) g x^4=‖(cutPhysicalSpectrum f hf).inverse x‖^4:=by
    intro x
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,packetSq_sq]
    simp only [Fintype.sum_unique]
    rw [cutPhysicalSpectrum_inverse hf hf2]
    have HE:packetConv (p () ()) g x=packetConv (spectrumOfSchwartz a) f x:=by
      unfold packetConv
      exact integral_congr_ae (by filter_upwards [hfg] with y hy;rw [hy])
    rw [HE,←pow_mul]
  simp_rw [he] at H
  simp only [Fintype.sum_unique,one_pow,mul_one] at H
  have H0:(∫⁻ x,ENNReal.ofReal (‖g x‖^4))=∫⁻ x,ENNReal.ofReal (‖f x‖^4):=lintegral_congr_ae (by filter_upwards [hfg] with x hx;rw [hx])
  rw [H0,
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable (cutPhysicalSpectrum f hf).inverse_mem4) (fun x=>pow_nonneg (norm_nonneg _) _),
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable hf4) (fun x=>pow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_mul (by positivity:0≤32*B^2)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _))).mp H

end
end R210.Actual

end

/-! ## R210.ActualUpperComplete -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

def EndpointBound (m:Symbol) (p:ℝ) (K:ℝ≥0∞):Prop:=
  ∀ f:L2,MemLp f (ENNReal.ofReal p) volume→
    eLpNorm (T m f) (ENNReal.ofReal p) volume≤K*eLpNorm f (ENNReal.ofReal p) volume

lemma fourth_bound_norm {f g:Plane→ℂ} (hf:MemLp f 4 volume) (hg:MemLp g 4 volume)
    {C:ℝ} (hC:0≤C) (H:(∫ x,‖g x‖^4)≤C^4*(∫ x,‖f x‖^4)):
    eLpNorm g 4 volume≤ENNReal.ofReal C*eLpNorm f 4 volume:=by
  have HH:=ENNReal.ofReal_le_ofReal H
  rw [←eLpNorm_pow4_integral hg,ENNReal.ofReal_mul (pow_nonneg hC _),←eLpNorm_pow4_integral hf,ENNReal.ofReal_pow hC,←mul_pow] at HH
  by_contra! hn
  exact (not_le.mpr (ENNReal.rpow_lt_rpow hn (by norm_num:0<(4:ℝ)))) (by simpa [ENNReal.rpow_natCast] using HH)

theorem actual_polygon_integrable_upper :
    ∃ C:ℝ,0<C∧∀ {N:ℕ},3≤N→∀ (α:ℝ) (f:Plane→ℂ) (hf:Integrable f)
      (hf2:MemLp f 2 volume),MemLp f 4 volume→
      eLpNorm (T (polygonSymbol N α) (hf2.toLp f)) 4 volume≤
        ENNReal.ofReal (C*Real.log (2+(N:ℝ)))*eLpNorm f 4 volume:=by
  obtain ⟨D,hD,HD⟩:=actual_regular_polygon_spectral_upper
  obtain ⟨K,hK,HK⟩:=cutPhysical_fourth
  let C:=Real.sqrt (Real.sqrt (D*K))
  have hC:0<C:=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (mul_pos hD hK))
  have hC4:C^4=D*K:=by unfold C; rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (mul_nonneg hD.le hK.le)]
  refine ⟨C,hC,?_⟩
  intro N hN α f hf hf2 hf4
  let s:=cutPhysicalSpectrum f hf
  let g:=(s.apply (polygonSymbol N α)).inverse
  have H1:=HD N hN α s
  have H2:=HK f hf hf2 hf4
  have hlog:0≤Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have HH:(∫ x,‖g x‖^4)≤(C*Real.log (2+(N:ℝ)))^4*(∫ x,‖f x‖^4):=by
    refine H1.trans ((mul_le_mul_of_nonneg_left H2 (by positivity)).trans_eq ?_)
    rw [mul_pow,hC4]
    ring
  have H:=fourth_bound_norm hf4 (s.apply (polygonSymbol N α)).inverse_mem4 (mul_nonneg hC.le hlog) HH
  rw [cutPhysical_polygon_eq hf hf2 hN α,s.T_eq]
  exact (eLpNorm_congr_ae (s.apply (polygonSymbol N α)).inverse_ae).symm.trans_le H

/-- Full physical L²∩L⁴ bound, including all measurable input of finite
fourth norm, by actual spatial truncations and genuine Fourier L²
continuity. There is no compact-frequency assumption on the data. -/
theorem actual_polygon_endpoint_four :
    ∃ C:ℝ,0<C∧∀ (N:ℕ),3≤N→∀ α:ℝ,
      EndpointBound (polygonSymbol N α) 4 (ENNReal.ofReal (C*Real.log (2+(N:ℝ)))):=by
  obtain ⟨C,hC,HC⟩:=actual_polygon_integrable_upper
  refine ⟨C,hC,?_⟩
  intro N hN α
  unfold EndpointBound
  intro f hf
  norm_num at hf ⊢
  let m:=polygonSymbol N α
  let K:=ENNReal.ofReal (C*Real.log (2+(N:ℝ)))
  have hf2:=Lp.memLp f
  let g:=fun n=>(spatialTrunc_mem hf2 n).toLp (spatialTrunc f n)
  have hg:Tendsto g atTop (𝓝 f):=by
    have H:=spatialTrunc_tendsto_L2 hf2
    rw [Lp.toLp_coeFn f hf2] at H
    exact H
  have Htg:Tendsto (fun n=>T m (g n)) atTop (𝓝 (T m f)):=(TContinuous m).continuous.tendsto _ |>.comp hg
  obtain ⟨k,hk,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp Htg).exists_seq_tendsto_ae
  have H:=Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n=>Lp.aestronglyMeasurable (T m (g (k n)))) (⇑(T m f)) (Lp.aestronglyMeasurable (T m f)) hAE (p:=4)
  have Hn:∀ n,eLpNorm (T m (g n)) 4 volume≤K*eLpNorm f 4 volume:=by
    intro n
    have H:=HC hN α (spatialTrunc f n) (spatialTrunc_int hf2 n) (spatialTrunc_mem hf2 n) (spatialTrunc_mem hf n)
    exact H.trans (mul_le_mul_right (eLpNorm_indicator_le f measurableSet_closedBall.nullMeasurableSet) K)
  exact H.trans (liminf_le_of_frequently_le' (Eventually.of_forall (fun n=>Hn (k n))).frequently)

end
end R210.Actual

end
