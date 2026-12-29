module
public import R532.CFJLZ36.TimeSum

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Genuine high and small time sums, uniform in every finite dyadic frequency set. -/
theorem annular_adjoint_sum_bound {α s σ q:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hσ:0≤σ)(hσ':σ<α/2)
    (hq:2<q)(hInterp:s-σ=(1-2/q)*(α/2-σ))(hWeak:WeakAdjointSquare α s σ):
    ∃C>0,∀I:Finset ℕ,∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→
      ∀g:ℝ→ℂ,Measurable g→Integrable g→∀B≥0,(∀x,‖g x‖≤B)→
      eLpNorm (highSum α s I T g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal q) volume:=by
  obtain ⟨A,hA,hLow⟩:=low_adjoint_rows hα hα1 hs
  obtain ⟨D,hD,hHigh⟩:=highSum_bound hα hα1 hs hσ hσ' hq hInterp hWeak
  let a:ℝ:=2^(-s)
  have ha:0<a:=Real.rpow_pos_of_pos (by norm_num) _
  have ha1:a<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  let b:ℝ:=2^(-(1-2/q)/2)
  have hb:0<b:=Real.rpow_pos_of_pos (by norm_num) _
  have hb1:b<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have HH:2/q<1:=(div_lt_one (by linarith:0<q)).2 hq;linarith)
  let M:= (6*q*2^(q-1)/(q-1))^(1/q)
  have hM:0<M:=by dsimp[M];positivity [show 0<q-1 by linarith,show 0<q by linarith]
  let C:=A/(1-a)*M+D/(1-b)
  have hC:0<C:=by dsimp[C];positivity [sub_pos.mpr ha1,sub_pos.mpr hb1]
  refine ⟨C,hC,?_⟩
  intro I T hT hTb g hg hInt B hB hBound
  let p:=ENNReal.ofReal q
  have hp:1≤p:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith)
  let G:=fun x=>‖g x‖
  let m:=shortInteriorCenteredMax G
  let H:=I.biUnion (highTimes α)
  let gL:=fun j=>(lowTimeCell α j T).indicator g
  let gH:=fun h=>(timeCell T h).indicator g
  have hLg (j:ℕ):Measurable (gL j):=hg.indicator (lowTimeCell_measurable α j hT)
  have hLgI (j:ℕ):Integrable (gL j):=hInt.indicator (lowTimeCell_measurable α j hT)
  have hLgB (j:ℕ)(x:ℝ):‖gL j x‖≤G x:=by
    by_cases h:x∈lowTimeCell α j T <;> simp [gL,G,h]
  have hHg (h:ℕ):Measurable (gH h):=hg.indicator (timeCell_measurable hT h)
  have hHgI (h:ℕ):Integrable (gH h):=hInt.indicator (timeCell_measurable hT h)
  have hHgB (h:ℕ)(x:ℝ):‖gH h x‖≤G x:=by
    by_cases he:x∈timeCell T h <;> simp [gH,G,he]
  let L:=fun j x=>‖annulusAdj α s s (freqN j) T (gL j) x‖
  let U:=fun h=>highSum α s (highIndex α I h) T (gH h)
  have hL (j:ℕ)(x:ℝ):L j x≤A*a^j*m x:=by
    have hN:=freqN_ge_one j
    have H':=hLow (freqN j) hN T hT (gL j) (hLg j) (hLgI j) B hB
      (fun x=>(hLgB j x).trans (hBound x))
      (fun y hy=>lowTimeCell_small hα hα1 (hTb y) (by by_contra! hh;exact hy (indicator_of_notMem hh _))) x
    have HH:=truncatedMax_le_HL_mono (g:=fun x=>‖gL j x‖) hg.norm (fun _=>norm_nonneg _) hB hBound
      (hLgB j) (r:=1/freqN j) (by positivity [zero_lt_one.trans_le hN]) x
    refine H'.trans ((mul_le_mul_of_nonneg_left HH (by positivity)).trans_eq ?_)
    have he:(freqN j)^(-s)=(2^(-s):ℝ)^j:=by
      unfold freqN
      rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 1;ring
    rw [he]
  have hU (h:ℕ):eLpNorm (U h) p volume≤ENNReal.ofReal (D*b^h)*eLpNorm g p volume:=by
    have hI:∀j∈highIndex α I h,(h:ℝ)≤(j:ℝ)*α:=fun j hj=>
      le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
    have H':=hHigh h (highIndex α I h) hI T hT hTb (gH h) (hHg h) (hHgI h) B hB
      (fun x=>(hHgB h x).trans (hBound x))
      (fun y hy=>by by_contra! hh;exact hy (indicator_of_notMem hh _))
    have hNorm:eLpNorm (gH h) p volume≤eLpNorm g p volume:=eLpNorm_mono (hHg h).aestronglyMeasurable (hHgB h)
    refine H'.trans (mul_le_mul_right hNorm _ |>.trans_eq ?_)
    have he:b^h=2^(-(h:ℝ)*(1-2/q)/2):=by
      dsimp[b]
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 1;ring
    rw [he]
  have hPt (x:ℝ):highSum α s I T g x≤(∑j∈I,L j x)+(∑h∈H,U h x):=by
    unfold highSum
    have hEach(j:ℕ)(hj:j∈I):‖annulusAdj α s s (freqN j) T g x‖≤
        L j x+∑h∈highTimes α j,‖annulusAdj α s s (freqN j) T (gH h) x‖:=by
      rw [annulusAdj_time_split hα hα1 hs j hT hg hInt x]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    refine (Finset.sum_le_sum hEach).trans_eq ?_
    rw [Finset.sum_add_distrib,sum_high_reorder]
    rfl
  have hLm(j:ℕ):Measurable (L j):=(annulusAdj_measurable hα s s (freqN_ge_one j) hT (hLg j)).norm
  have hUm(h:ℕ):Measurable (U h):=highSum_measurable hα s _ hT (hHg h)
  have hL0(j:ℕ)(x:ℝ):0≤L j x:=norm_nonneg _
  have hU0(h:ℕ)(x:ℝ):0≤U h x:=highSum_nonneg _ _ _ _ _ _
  have hSumL: eLpNorm (∑j∈I,L j) p volume ≤ENNReal.ofReal (A/(1-a))*eLpNorm m p volume:=by
    refine (eLpNorm_sum_le hp).trans ?_
    have hN(j:ℕ):eLpNorm (L j) p volume≤ENNReal.ofReal (A*a^j)*eLpNorm m p volume:=by
      refine (eLpNorm_mono_real (hLm j).aestronglyMeasurable (g:=fun x=>A*a^j*m x)
        (fun x=>by rw [Real.norm_of_nonneg (hL0 j x)];exact hL j x)).trans_eq ?_
      exact real_norm_const_mul _ (by positivity) m p
    exact (Finset.sum_le_sum (fun j _=>hN j)).trans (finite_geometric_coeff_bound A hA.le ha.le ha1 I _)
  have hSumU:eLpNorm (∑h∈H,U h) p volume≤ENNReal.ofReal (D/(1-b))*eLpNorm g p volume:=
    (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum (fun h _=>hU h)).trans (finite_geometric_coeff_bound D hD.le hb.le hb1 H _))
  have hh:(highSum α s I T g)=(fun x=>highSum α s I T g x):=rfl
  have hPair:eLpNorm (highSum α s I T g) p volume≤eLpNorm ((∑j∈I,L j)+(∑h∈H,U h)) p volume:=by
    apply eLpNorm_mono_real (highSum_measurable hα s I hT hg).aestronglyMeasurable
    intro x
    rw [Real.norm_of_nonneg (highSum_nonneg _ _ _ _ _ _)]
    simpa only [Pi.add_apply,Finset.sum_apply] using hPt x
  refine (hPair.trans (eLpNorm_add_le hp)).trans ?_
  have hMax:=centeredMax_norm_bound hg hInt (show 1<q by linarith)
  have HL:=hSumL.trans (mul_le_mul_right hMax _)
  refine (add_le_add HL hSumU).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]

end
end R532.CFJLZ36
