module
public import R532.ActualDiagonalFiniteStrong
public import R532.LargeDiagonalFinitePair
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem largeDiagonal_finite_strong {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃D≥0,∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀(n:ℕ)(g:ℕ→LinePacket),
      (∫⁻x,‖diagonalFiniteOutput α (largeDiagonalEffectiveP p) T χ n g x‖ₑ^p)≤
      ENNReal.ofReal (D*(∑j∈Finset.range n,∫x,‖g j x‖^p)):=by
  obtain ⟨D,hD,hPair⟩:=largeDiagonal_finitePair_bound hα hα1 hp hpr hBroad χ hχ hs
  refine ⟨(2*D)^p,by positivity,?_⟩
  intro T hT hTb n g
  let F:=diagonalFiniteOutput α (largeDiagonalEffectiveP p) T χ n g
  have hF:Measurable F:=diagonalFiniteOutput_measurable α (largeDiagonalEffectiveP p) T hT χ hχ.continuous.measurable n g
  have hp0:=hpr.pos
  have hr0:=hpr.symm.pos
  let G:=∑j∈Finset.range n,∫x,‖g j x‖^p
  have hG:0≤G:=Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
  have Hpartial:∀K:ℕ,∀I:Finset ℤ,
      ∑i∈I,∫x in diagonalDualLevel F p K i,‖F x‖^p≤(2*D)^p*G:=by
    intro K I
    let E:=diagonalDualLevel F p K
    let h:=diagonalDualTest F p K
    let A:=∑i∈I,∫x in E i,‖F x‖^p
    have hA:0≤A:=Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
    have H:=hPair I E (diagonalDualLevel_measurable F hF p K) (diagonalDualLevel_finite F p K) (diagonalDualLevel_disjoint F p K I)
      T hT hTb K n (fun _=>inter_subset_left) h (diagonalDualTest_measurable F hF p K) (diagonalDualTest_norm F hpr.lt K) g
    have He:‖∑i∈I,(2^(i:ℝ):ℝ)•(∫x in E i,conj (h i x)*F x)‖=A:=by
      simp_rw[show ∀i:ℤ,(2^(i:ℝ):ℝ)•(∫x in E i,conj (h i x)*F x)=((∫x in E i,‖F x‖^p):ℝ) from
        fun i=>diagonalDualLevel_pair_integral F hF hpr.lt K i]
      rw[←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
    change ‖∑i∈I,(2^(i:ℝ):ℝ)•(∫x in E i,conj (h i x)*F x)‖≤_ at H
    rw[He] at H
    have HB:∑i∈I,(2^(i:ℝ):ℝ)^r*volume.real (E i)≤2^r*A:=by
      rw[Finset.mul_sum]
      exact Finset.sum_le_sum fun i _=>diagonalDualLevel_input_integral F hF hpr K i
    have HC:=Real.rpow_le_rpow (Finset.sum_nonneg fun i _=>by positivity) HB (one_div_nonneg.mpr hr0.le)
    rw[Real.mul_rpow (by positivity) hA,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),mul_one_div_cancel hr0.ne',Real.rpow_one] at HC
    have HD:A≤(2*D)*A^(1/r)*G^(1/p):=H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HC hD) (Real.rpow_nonneg hG _)).trans_eq (by ring))
    exact diagonalDualPower_cancel hpr hA (by positivity) hG HD
  let P:=fun K:ℕ=>Finset.Icc (-(K:ℤ)) K
  let S:=fun K:ℕ=>⋃i∈P K,diagonalDualLevel F p K i
  have hS:∀K,MeasurableSet (S K):=fun K=>MeasurableSet.biUnion (P K).countable_toSet (fun i _=>diagonalDualLevel_measurable F hF p K i)
  have hMono:Monotone S:=by
    intro K L hKL x hx
    obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp hx
    have hIP:i∈P L:=by
      have H:=Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨(show -(L:ℤ)≤ -(K:ℤ) by exact neg_le_neg (by exact_mod_cast hKL)).trans H.1,
        H.2.trans (by exact_mod_cast hKL)⟩
    refine mem_iUnion₂.mpr ⟨i,hIP,?_⟩
    exact ⟨⟨(show -(L:ℝ)≤ -(K:ℝ) by exact neg_le_neg (by exact_mod_cast hKL)).trans hx.1.1,
      hx.1.2.trans_le (by exact_mod_cast hKL)⟩,hx.2⟩
  have hPart:∀K,(∫⁻x in S K,‖F x‖ₑ^p)≤ENNReal.ofReal ((2*D)^p*G):=by
    intro K
    unfold S
    rw[lintegral_biUnion_finset (diagonalDualLevel_disjoint F p K (P K)) (fun i _=>diagonalDualLevel_measurable F hF p K i)]
    have hEq:∀i,(∫⁻x in diagonalDualLevel F p K i,‖F x‖ₑ^p)=ENNReal.ofReal (∫x in diagonalDualLevel F p K i,‖F x‖^p):=by
      intro i
      rw[ofReal_integral_eq_lintegral_ofReal (diagonalDualLevel_integrable F hF hpr.lt K i) (ae_of_all _ fun _=>Real.rpow_nonneg (norm_nonneg _) _)]
      apply lintegral_congr
      intro x
      rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    simp_rw[hEq]
    have he:∑i∈P K,ENNReal.ofReal (∫x in diagonalDualLevel F p K i,‖F x‖^p)=
      ENNReal.ofReal (∑i∈P K,∫x in diagonalDualLevel F p K i,‖F x‖^p):=by
      generalize P K=I
      induction I using Finset.induction_on with
      | empty=>simp
      | @insert i I hi IH=>
        rw[Finset.sum_insert hi,Finset.sum_insert hi,IH,ENNReal.ofReal_add (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _)]
    rw[he]
    exact ENNReal.ofReal_le_ofReal (Hpartial K (P K))
  let f:=fun x=>‖F x‖ₑ^p
  have he:∀x,f x=⨆K,(S K).indicator f x:=by
    intro x
    by_cases h0:F x=0
    · have hz:f x=0:=by simp[f,h0,ENNReal.zero_rpow_of_pos hp0]
      rw[hz]
      apply le_antisymm bot_le
      apply iSup_le
      intro K
      by_cases H:x∈S K <;> simp[H,hz]
    · obtain ⟨K,i,hi,hx⟩:=diagonalDualLevel_exhaust (F:=F) hpr.lt x h0
      have H:x∈S K:=mem_iUnion₂.mpr ⟨i,hi,hx⟩
      apply le_antisymm
      · exact (show f x=(S K).indicator f x by rw[indicator_of_mem H]).le.trans (le_iSup (fun K=>(S K).indicator f x) K)
      · exact iSup_le fun K=>indicator_le_self' (fun _ _=>zero_le) _
  change ∫⁻x,f x≤_
  simp_rw[he]
  rw[lintegral_iSup (fun K=>((hF.eNorm.pow_const p).indicator (hS K))) (fun K L hKL=>indicator_le_indicator_of_subset (hMono hKL) (fun _=>zero_le))]
  apply iSup_le
  intro K
  rw[lintegral_indicator (hS K)]
  exact hPart K
end
end R532
