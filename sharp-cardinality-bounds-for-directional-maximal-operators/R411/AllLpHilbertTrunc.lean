module

public import R411.SmoothHilbertPhysical

/-! ## R411.SmoothFamilyBounds -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

abbrev PositiveRational := {q : ℚ //0<q}

/-- Exact finite union of actual local maximal-family bounds. Every label
belongs to one actual subfamily; squared sup is bounded by the sum of
subfamily squared sup. This handles empty subfamilies as zero. -/
theorem actualCountableFamily_union_L2 {n : ℕ} {Q S : Type*} [Countable Q] [Fintype S]
    (group : Q→S) (m : Q→ActualSymbol n) (K : ℝ) (hK : 0≤K)
    (h : ∀ s : S,∀ u : ActualL2 n,
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //group a=s},
        ‖actualFourierMultiplier (m a.val) u x‖ₑ)≤ENNReal.ofReal K*ENNReal.ofReal ‖u‖)
    (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal (Real.sqrt (Fintype.card S:ℝ)*K)*ENNReal.ofReal ‖u‖ := by
  let g (s : S) (x : DVec n) := ⨆ a : {a : Q //group a=s},‖actualFourierMultiplier (m a.val) u x‖ₑ
  let F (x : DVec n) := ⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ
  have hg (s : S) : Measurable (g s) := by
    change Measurable (actualFamilyMax (fun a : {a : Q // group a=s}=>actualFourierMultiplier (m a.val) u))
    exact actualFamilyMax_measurable _
  have H0 (x : DVec n) : (F x)^2≤∑ s : S,(g s x)^2 := by
    rcases isEmpty_or_nonempty Q with hQ|hQ
    · simp [F]
    · unfold F
      rw [ENNReal.iSup_pow]
      apply iSup_le
      intro a
      have H : ‖actualFourierMultiplier (m a) u x‖ₑ≤g (group a) x :=
        le_iSup (fun c : {c : Q //group c=group a}=>‖actualFourierMultiplier (m c.val) u x‖ₑ) ⟨a,rfl⟩
      have H' : ‖actualFourierMultiplier (m a) u x‖ₑ^2≤(g (group a) x)^2 := pow_le_pow_left H 2
      exact H'.trans
        (Finset.single_le_sum (f:=fun s=>(g s x)^2) (fun _ _=>zero_le) (Finset.mem_univ (group a)))
  have H (s : S) : (∫⁻ x,(g s x)^2)≤ENNReal.ofReal (K*‖u‖)^2 := by
    have H' : (actualOutputLp 2 (g s))^2≤(ENNReal.ofReal K*ENNReal.ofReal ‖u‖)^2 := pow_le_pow_left (h s u) 2
    rw [actualOutputLp_two_square,← ENNReal.ofReal_mul hK] at H'
    exact H'
  have HB : (∫⁻ x,(F x)^2)≤((Fintype.card S:ℕ):ℝ≥0∞)*(ENNReal.ofReal (K*‖u‖))^2 := by
    refine (lintegral_mono H0).trans ?_
    rw [lintegral_finsetSum _ (fun s _=>(hg s).pow_const 2)]
    exact (Finset.sum_le_sum (fun s _=>H s)).trans_eq (by simp [nsmul_eq_mul])
  have HE : ((Fintype.card S:ℕ):ℝ≥0∞)*(ENNReal.ofReal (K*‖u‖))^2 =
      ENNReal.ofReal ((Real.sqrt (Fintype.card S:ℝ)*K*‖u‖)^2) := by
    rw [show Real.sqrt (Fintype.card S:ℝ)*K*‖u‖=Real.sqrt (Fintype.card S:ℝ)*(K*‖u‖) by ring,
      mul_pow,Real.sq_sqrt (by positivity),ENNReal.ofReal_mul (show 0≤(Fintype.card S:ℝ) by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_pow (mul_nonneg hK (norm_nonneg u))]
  rw [HE] at HB
  have Hhalf := ENNReal.rpow_le_rpow HB (show 0≤(1/2:ℝ) by norm_num)
  have hSqrt (a : ℝ) (ha : 0≤a) : ENNReal.ofReal (a^2)^(1/2:ℝ)=ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha,← ENNReal.rpow_natCast (ENNReal.ofReal a) 2,← ENNReal.rpow_mul]
    norm_num
  rw [hSqrt _ (by positivity),ENNReal.ofReal_mul (by positivity)] at Hhalf
  change actualOutputLp 2 F≤_
  rw [actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  simpa only [Lp.eNorm_def,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne,←ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc] using! Hhalf

/-- Uniform true single-direction all-rational smooth maximum bound;
its physical equality at every real positive radius is already verified. -/
theorem actualSmoothSingleRat_bound (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ {n : ℕ} (v : DVec n),v≠0→∀ u : ActualL2 n,
      actualOutputLp 2 (actualFamilyMax (fun q : PositiveRational=>
        actualFourierMultiplier (actualSmoothSymbol P v (q.val:ℝ)) u))≤ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
  obtain ⟨K,hK,hB⟩ := actualSmoothPhysicalMax_upper P
  refine ⟨K*Real.sqrt 80,by positivity,?_⟩
  intro n v hv u
  let F := actualFamilyMax (fun q : PositiveRational=>actualFourierMultiplier (actualSmoothSymbol P v (q.val:ℝ)) u)
  have hf : Measurable (u:DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have Hpt : ∀ᵐ x : DVec n ∂volume,F x≤ENNReal.ofReal K*actualLineMax v u x := by
    filter_upwards [actualSmoothPhysicalMax_eq_multiplierRat_ae P v hv u] with x hx
    change actualSmoothPhysicalMax P v u x=F x at hx
    rw [← hx]
    exact hB v hf x
  have HS : (∫⁻ x,F x^2)≤(ENNReal.ofReal K)^2*(80*∫⁻ x,‖u x‖ₑ^2) := by
    calc
      _ ≤ ∫⁻ x,(ENNReal.ofReal K*actualLineMax v u x)^2 :=
        lintegral_mono_ae (Hpt.mono fun x hx=>pow_le_pow_left hx 2)
      _ = (ENNReal.ofReal K)^2*(∫⁻ x,(actualLineMax v u x)^2) := by
        simp_rw [mul_pow]
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      _ ≤ _ := mul_le_mul_right (actualLineMax_square_bound v hf) _
  have HH := ENNReal.rpow_le_rpow HS (show 0≤(1/2:ℝ) by norm_num)
  rw [← actualL2_norm_sq_energy,← ENNReal.ofReal_pow hK.le] at HH
  have H80 : (80:ℝ≥0∞)=ENNReal.ofReal ((Real.sqrt 80)^2) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [H80,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)] at HH
  rw [show K^2*((Real.sqrt 80)^2*‖u‖^2)=(K*Real.sqrt 80*‖u‖)^2 by ring,
    ENNReal.ofReal_pow (by positivity),← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul] at HH
  norm_num at HH
  rw [ENNReal.ofReal_mul (by positivity)] at HH
  simpa [actualOutputLp,ENNReal.rpow_ofNat,F] using! HH

/-- Uniform single-direction A_{v,r} H_v bound, by the actual L²
contraction of the one fixed H_v and the positive smooth receiver. -/
theorem actualSmoothHilbertSingleRat_bound (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ {n : ℕ} (v : DVec n),v≠0→∀ u : ActualL2 n,
      actualOutputLp 2 (actualFamilyMax (fun q : PositiveRational=>
        actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u))≤ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hBound⟩ := actualSmoothSingleRat_bound P
  refine ⟨C,hC,?_⟩
  intro n v hv u
  have he (q : PositiveRational) :
      actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u=
        actualFourierMultiplier (actualSmoothSymbol P v (q.val:ℝ)) (actualFourierMultiplier (actualHilbertSymbol v) u) :=
    actualFourierMultiplier_product _ _ _
  simp_rw [he]
  refine (hBound v hv _).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  simpa [actualHilbertSymbol] using! actualFourierMultiplier_norm_le (actualHilbertSymbol v) u


def actualSmoothKindSymbol {n : ℕ} (h : Bool) (P : ActualPositiveBandlimitedKernel) (v : DVec n) (r : ℝ) : ActualSymbol n :=
  if h then actualSmoothHilbertSymbol P v r else actualSmoothSymbol P v r

lemma actualOutputLp_two_mono {n : ℕ} {f g : DVec n→ℝ≥0∞} (h : ∀ x,f x≤g x) :
    actualOutputLp 2 f≤actualOutputLp 2 g := by
  unfold actualOutputLp
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact lintegral_mono (fun x=>ENNReal.rpow_le_rpow (h x) (by norm_num))

theorem actualSmoothKindLabel_crude (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ {n B : ℕ} {Q : Type*} [Fintype Q] (v : Q→DVec n), (∀ a,v a≠0) →
      Fintype.card Q≤B → ∀ (h : Bool) (u : ActualL2 n),
        actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)) u))≤
        ENNReal.ofReal (Real.sqrt (B:ℝ)*C)*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₀,hC₀,hPos⟩ := actualSmoothSingleRat_bound P
  obtain ⟨C₁,hC₁,hHil⟩ := actualSmoothHilbertSingleRat_bound P
  let C := max C₀ C₁
  have hC : 0<C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n B Q instQ v hv hc h u
  let m (p : Q×PositiveRational) := actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)
  have hlocal (a : Q) (w : ActualL2 n) :
      actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //p.1=a},
        ‖actualFourierMultiplier (m p.val) w x‖ₑ)≤ENNReal.ofReal C*ENNReal.ofReal ‖w‖ := by
    have HH : actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //p.1=a},
        ‖actualFourierMultiplier (m p.val) w x‖ₑ)≤actualOutputLp 2
        (actualFamilyMax (fun q : PositiveRational=>actualFourierMultiplier (actualSmoothKindSymbol h P (v a) (q.val:ℝ)) w)) := by
      apply actualOutputLp_two_mono
      intro x
      unfold actualFamilyMax
      apply iSup_le
      intro p
      unfold m
      rw [p.property]
      exact le_iSup (fun q : PositiveRational=>‖actualFourierMultiplier (actualSmoothKindSymbol h P (v a) (q.val:ℝ)) w x‖ₑ) p.val.2
    refine HH.trans ?_
    cases h
    · exact (hPos (v a) (hv a) w).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    · exact (hHil (v a) (hv a) w).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  refine (actualCountableFamily_union_L2 Prod.fst m C hC.le hlocal u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hc)) hC.le

end
end R411

end

/-! ## R411.SmoothChartReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2700000

def actualSmoothLowKindSymbol {d : ℕ} (h : Bool) (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    (y w : DVec d) (r δ : ℝ) : ActualSymbol (d+1) :=
  if h then actualSymbolProduct (actualSmoothLowSymbol P χ y r δ) (actualHilbertSymbol (actualChartDirection w))
  else actualSmoothLowSymbol P χ y r δ

lemma actualSmoothLow_zero {d : ℕ} (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    (y : DVec d) (r : ℝ) (ξ : DVec (d+1)) :
    (actualSmoothLowSymbol P χ y r 0).m ξ=(actualSmoothSymbol P (actualChartDirection y) r).m ξ := by
  unfold actualSmoothLowSymbol
  simp only [mul_zero,zero_mul,χ.one 0 (by norm_num) (by norm_num),mul_one]

lemma actualSmoothLowKind_off_cross {d : ℕ} (h : Bool) (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    {C : Set (DVec d)} {y w : DVec d} {r δ s : ℝ} (hr : 0<r)
    (hy : ∀ j,|y j|≤2) (hδ0 : 0≤δ) (hδ1 : δ≤1) (hδs : δ≤ s)
    (hball : Metric.ball y s⊆interior C)
    (hy' : y∈closure (interior C)) (hw : w∈closure (interior C)) :
    ∀ᵐ ξ : DVec (d+1) ∂volume,ξ∉actualCrossMask C→
      (actualSmoothKindSymbol h P (actualChartDirection y) r).m ξ=
        (actualSmoothLowKindSymbol h P χ y w r δ).m ξ := by
  filter_upwards [actual_inner_ne_zero_ae (actualChartDirection_nonzero y),
    actual_inner_ne_zero_ae (actualChartDirection_nonzero w)] with ξ h1 h2 hcross
  have hLow : (actualSmoothSymbol P (actualChartDirection y) r).m ξ=
      (actualSmoothLowSymbol P χ y r δ).m ξ := by
    rcases lt_or_eq_of_le hδ0 with H|H
    · exact actualSmoothLow_off_cross P χ hr hy H hδ1 hδs hball ξ hcross
    · rw [← H,actualSmoothLow_zero]
  cases h
  · exact hLow
  have hs := actualSignSymbol_eq_off_cross hy' hw hcross
    (by simpa only [actualChartEval_eq_inner] using! h1)
    (by simpa only [actualChartEval_eq_inner] using! h2)
  have hs' : (actualHilbertSymbol (actualChartDirection y)).m ξ=(actualHilbertSymbol (actualChartDirection w)).m ξ := by
    simpa [actualSignSymbol,actualHilbertSymbol,actualChartEval_eq_inner] using! hs
  change _*_=_*_
  rw [hLow,hs']

/-- Actual positive and truncated-Hilbert common-chart hierarchy estimate.
The only analytic input beyond proven one-direction bounds is the
actual positive facet-local estimate at nonterminal cells (the exact
receiver for the external DPP lemma). No Hilbert-local or global maximal
estimate is assumed. Real geometry data/crossing count are explicit. -/
theorem actualSmooth_chart_sharp_given_geometry_facets {d b bcap S B : ℕ}
    (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap) {Ccross : ℝ} (hC : 0<Ccross)
    (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff) :
    ∃ G Csingle : ℝ,0<G ∧ 0<Csingle ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ) (hq : 1≤q) (y : Q→DVec d)
    (hy : ∀ a j,|y a j|≤2)
    (D : ActualMikhlinTreeData d b bcap S B Ccross q Q y)
    (δ s : Q→ℕ→ℝ) (w : ∀ j,D.I (j+1)→DVec d),
    (∀ a j,0≤δ a j) → (∀ a j,δ a j≤1) → (∀ a j,δ a j≤ s a j) →
    (∀ a j,D.leaf (j+1) (D.path a (j+1))=false →
      Metric.ball (y a) (s a j)⊆interior (D.C (j+1) (D.path a (j+1)))) →
    (∀ a j,D.leaf (j+1) (D.path a (j+1))=false →
      y a∈closure (interior (D.C (j+1) (D.path a (j+1))))) →
    (∀ j i,D.leaf (j+1) i=false→w j i∈closure (interior (D.C (j+1) i))) →
    ∀ (A : ℝ),0≤A →
    (∀ j≤D.J,∀ i : D.I (j+1),D.leaf (j+1) i=false→∀ u : ActualL2 (d+1),
      actualOutputLp 2 (actualFamilyMax (fun p : {a : Q //D.path a (j+1)=i}×PositiveRational=>
        actualFourierMultiplier (actualSmoothLowSymbol P χ (y p.1.val) (p.2.val:ℝ) (δ p.1.val j)) u))≤
        ENNReal.ofReal (A*(2*q/(b:ℝ)^j)^(γ d/2))*ENNReal.ofReal ‖u‖) →
    ∀ (h : Bool) (u : ActualL2 (d+1)),
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol h P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
        ENNReal.ofReal (G*max A (Real.sqrt (B:ℝ)*Csingle)*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨G,hG,hRec⟩ := actual_symbol_hierarchy_sharp_given_receivers hd hb hcap hC
  obtain ⟨Csingle,hSingle,hCrude⟩ := actualSmoothKindLabel_crude P
  refine ⟨G,Csingle,hG,hSingle,?_⟩
  intro Q instQ q hq y hy D δ s w hδ0 hδ1 hδs hball hy' hw A hA hFac h u
  letI := D.instI
  let Pmask (j : ℕ) (i : D.I j) := if j=0 then univ else if D.leaf j i then ∅ else actualCrossMask (D.C j i)
  have hPmask (j : ℕ) (i : D.I j) : MeasurableSet (Pmask j i) := by
    unfold Pmask
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact (actualCrossMask_open _).measurableSet
  let T (p : Q×PositiveRational) := actualSmoothKindSymbol h P (actualChartDirection (y p.1)) (p.2.val:ℝ)
  let loc (p : Q×PositiveRational) (j : ℕ) :=
    if j≤D.J then if D.leaf (j+1) (D.path p.1 (j+1)) then T p else
      actualSmoothLowKindSymbol h P χ (y p.1) (w j (D.path p.1 (j+1))) (p.2.val:ℝ) (δ p.1 j)
    else zeroActualSymbol (d+1)
  have hl (p : Q×PositiveRational) (j : ℕ) (hj : j≤D.J) :
      ∀ᵐ ξ : DVec (d+1) ∂volume,ξ∉Pmask (j+1) (D.path p.1 (j+1))→(T p).m ξ=(loc p j).m ξ := by
    cases H : D.leaf (j+1) (D.path p.1 (j+1))
    · have HH := actualSmoothLowKind_off_cross h P χ (r:=(p.2.val:ℝ)) (by exact_mod_cast p.2.property) (hy p.1)
        (hδ0 p.1 j) (hδ1 p.1 j) (hδs p.1 j) (hball p.1 j H) (hy' p.1 j H)
        (hw j _ H)
      simpa [Pmask,T,loc,hj,H] using! HH
    · simp [loc,hj,H]
  let E := max A (Real.sqrt (B:ℝ)*Csingle)
  have hE : 0≤E := hA.trans (le_max_left _ _)
  let K (j : ℕ) := if j≤D.J then E*(2*q/(b:ℝ)^j)^(γ d/2) else 0
  have hK (j : ℕ) : 0≤K j := by
    unfold K
    split_ifs
    · exact mul_nonneg hE (Real.rpow_nonneg (by positivity) _)
    · rfl
  have hLocal (j : ℕ) (i : D.I (j+1)) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (actualFamilyMax (fun p : {a : Q //D.path a (j+1)=i}×PositiveRational=>
        actualFourierMultiplier (loc (p.1.val,p.2) j) v))≤ENNReal.ofReal (K j)*ENNReal.ofReal ‖v‖ := by
    by_cases hj : j≤D.J
    · let M := 2*q/(b:ℝ)^j
      have hM : 1≤M := by
        unfold M
        rw [one_le_div (by positivity)]
        have HH := pow_le_pow_right₀ (show 1≤(b:ℝ) by exact_mod_cast (show 1≤b by omega)) hj
        linarith [D.hJ]
      have hMP : 1≤M^(γ d/2) := Real.one_le_rpow hM (by linarith [(tree_exponents_order hd).1])
      cases H : D.leaf (j+1) i
      · have he (p : {a : Q //D.path a (j+1)=i}×PositiveRational) : loc (p.1.val,p.2) j=
            actualSmoothLowKindSymbol h P χ (y p.1.val) (w j i) (p.2.val:ℝ) (δ p.1.val j) := by
          simp [loc,hj,p.1.property,H]
        simp_rw [he]
        cases hh : h
        · have HB := hFac j hj i H v
          refine HB.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
          unfold K; rw [if_pos hj]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
        · let V := actualFourierMultiplier (actualHilbertSymbol (actualChartDirection (w j i))) v
          have hp (p : {a : Q //D.path a (j+1)=i}×PositiveRational) :
              actualFourierMultiplier (actualSmoothLowKindSymbol true P χ (y p.1.val) (w j i) (p.2.val:ℝ) (δ p.1.val j)) v=
                actualFourierMultiplier (actualSmoothLowSymbol P χ (y p.1.val) (p.2.val:ℝ) (δ p.1.val j)) V :=
            actualFourierMultiplier_product _ _ _
          simp_rw [hp]
          refine (hFac j hj i H V).trans (mul_le_mul (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_) (zero_le) (zero_le))
          · unfold K; rw [if_pos hj]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          · simpa [V,actualHilbertSymbol] using! actualFourierMultiplier_norm_le (actualHilbertSymbol (actualChartDirection (w j i))) v
      · have he (p : {a : Q //D.path a (j+1)=i}×PositiveRational) : loc (p.1.val,p.2) j=T (p.1.val,p.2) := by
          simp [loc,hj,p.1.property,H]
        simp_rw [he]
        refine (hCrude (fun a : {a : Q //D.path a (j+1)=i}=>actualChartDirection (y a.val))
          (fun a=>actualChartDirection_nonzero _) (D.hLeafCard j hj i H) h v).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        unfold K; rw [if_pos hj]
        exact (le_max_right A _).trans (le_mul_of_one_le_right hE hMP)
    · unfold actualFamilyMax
      simp only [loc,if_neg hj,K]
      rw [actualZero_family_bound]
      simp
  have hEnv (j : ℕ) (i : D.I (j+1)) :
      ∃ e : ActualL2 (d+1)→ActualRealL2 (d+1), (∀ v,‖e v‖≤K j*‖v‖) ∧
      ∀ p : {a : Q //D.path a (j+1)=i}×PositiveRational,∀ v,∀ᵐ x : DVec (d+1) ∂volume,
        ‖actualFourierMultiplier (loc (p.1.val,p.2) j) v x‖≤e v x :=
    actualFamilyEnvelope_of_bound (fun p : {a : Q //D.path a (j+1)=i}×PositiveRational=>loc (p.1.val,p.2) j)
      (K j) (hK j) (hLocal j i)
  choose env hEnvNorm hEnvDom using hEnv
  have hDom (p : Q×PositiveRational) (j : ℕ) (v : ActualL2 (d+1)) :
      ∀ᵐ x : DVec (d+1) ∂volume,‖actualFourierMultiplier (loc p j) v x‖≤env j (D.path p.1 (j+1)) v x :=
    hEnvDom j _ (⟨p.1,rfl⟩,p.2) v
  exact hRec q D.J hq D.hJ T loc Pmask D.par hPmask
    (fun i=>by simp [Pmask]) (fun p=>D.path p.1)
    (fun p j=>D.hpath p.1 j) (fun p=>by simp [Pmask,D.hEnd p.1])
    hl D.L D.hcross D.hbranch D.hL env K E hE hK
    (fun j hj=>by simp [K,hj]) (fun j _=>hEnvNorm j) hDom u

end
end R411

end

/-! ## R411.CountableSmoothLimits -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem actualCountableFamily_bound_from_finite {n : ℕ} {Q : Type*} [Countable Q]
    (F : Q→ActualL2 n) (K : ℝ≥0∞)
    (h : ∀ S : Finset Q,actualOutputLp 2 (actualFamilyMax (fun a : {a : Q //a∈S}=>F a.val))≤K) :
    actualOutputLp 2 (actualFamilyMax F)≤K := by
  let g (S : Finset Q) := actualFamilyMax (fun a : {a : Q //a∈S}=>F a.val)
  let G (S : Finset Q) (x : DVec n) := (g S x)^2
  have hdir : Directed (·≤·) G := by
    intro S T
    refine ⟨S∪T,?_,?_⟩
    · intro x
      apply pow_le_pow_left
      unfold g actualFamilyMax
      apply iSup_le
      intro a
      exact le_iSup (fun a : {a : Q //a∈S∪T}=>‖F a.val x‖ₑ) ⟨a.val,Finset.mem_union_left _ a.property⟩
    · intro x
      apply pow_le_pow_left
      unfold g actualFamilyMax
      apply iSup_le
      intro a
      exact le_iSup (fun a : {a : Q //a∈S∪T}=>‖F a.val x‖ₑ) ⟨a.val,Finset.mem_union_right _ a.property⟩
  have hSup0 (x : DVec n) : actualFamilyMax F x=⨆ S : Finset Q,g S x := by
    unfold g actualFamilyMax
    apply le_antisymm
    · apply iSup_le
      intro a
      apply le_iSup_of_le ({a}:Finset Q)
      exact le_iSup (fun b : {b : Q //b∈({a}:Finset Q)}=>‖F b.val x‖ₑ) ⟨a,Finset.mem_singleton_self a⟩
    · apply iSup_le
      intro S
      apply iSup_le
      intro a
      exact le_iSup (fun a : Q=>‖F a x‖ₑ) a.val
  have hSup (x : DVec n) : (actualFamilyMax F x)^2=⨆ S : Finset Q,G S x := by
    rw [hSup0,ENNReal.iSup_pow]
  have HS : (∫⁻ x,(actualFamilyMax F x)^2)≤K^2 := by
    simp_rw [hSup]
    rw [lintegral_iSup_directed_of_measurable (fun S=>(actualFamilyMax_measurable _).pow_const 2) hdir]
    apply iSup_le
    intro S
    have H := pow_le_pow_left (h S) 2
    rw [actualOutputLp_two_square] at H
    exact H
  have H := ENNReal.rpow_le_rpow HS (show 0≤(1/2:ℝ) by norm_num)
  rw [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul] at H
  norm_num at H
  simpa [actualOutputLp,ENNReal.rpow_ofNat] using! H

/-- Countable actual L² maximal bounds survive componentwise strong
operator limits. Proof: finite family continuity, directed monotone
convergence of true squared maxima over all finite subsets. -/
theorem actualCountableFamily_bound_closed {n : ℕ} {Q : Type*} [Countable Q]
    (F : ℕ→Q→ActualL2 n) (F₀ : Q→ActualL2 n)
    (hF : ∀ a,Tendsto (fun j=>F j a) atTop (nhds (F₀ a))) (K : ℝ≥0∞)
    (hK : ∀ j,actualOutputLp 2 (actualFamilyMax (F j))≤K) :
    actualOutputLp 2 (actualFamilyMax F₀)≤K := by
  apply actualCountableFamily_bound_from_finite
  intro S
  apply actualFamily_bound_closed (fun j (a : {a : Q //a∈S})=>F j a.val)
    (fun a=>F₀ a.val) (fun a=>hF a.val)
  intro j
  refine (actualOutputLp_two_mono (fun x=>?_)).trans (hK j)
  unfold actualFamilyMax
  apply iSup_le
  intro a
  exact le_iSup (fun a : Q=>‖F j a x‖ₑ) a.val

/-- Continuous parameter-direction limit for the actual smooth and
smooth-Hilbert family. The true Fourier-null hyperplane is discharged
for the sign. Both parameter and direction may move. -/
theorem actualSmoothKind_tendsto {n : ℕ} (h : Bool) (P : ActualPositiveBandlimitedKernel)
    (v : ℕ→DVec n) (v₀ : DVec n) (hv₀ : v₀≠0) (hv : Tendsto v atTop (nhds v₀))
    (r : ℕ→ℝ) (r₀ : ℝ) (hr : Tendsto r atTop (nhds r₀)) (u : ActualL2 n) :
    Tendsto (fun j=>actualFourierMultiplier (actualSmoothKindSymbol h P (v j) (r j)) u) atTop
      (nhds (actualFourierMultiplier (actualSmoothKindSymbol h P v₀ r₀) u)) := by
  let A := (actualSmoothSymbol P v₀ r₀).C
  have hA : 0≤A := (actualSmoothSymbol P v₀ r₀).C_nonneg
  have hAeq (v : DVec n) (r : ℝ) : (actualSmoothKindSymbol h P v r).C=A := by
    cases h <;> simp [actualSmoothKindSymbol,actualSmoothHilbertSymbol,actualSymbolProduct,actualSmoothSymbol,actualHilbertSymbol,A]
  apply actualMultiplier_tendsto_of_symbols _ _ A hA (fun j=>(hAeq (v j) (r j)).le) (hAeq v₀ r₀).le _ u
  filter_upwards [actual_inner_ne_zero_ae hv₀] with ξ hξ
  have hi : Tendsto (fun j=>inner ℝ ξ (v j)) atTop (nhds (inner ℝ ξ v₀)) :=
    ((continuous_const.inner continuous_id).tendsto v₀).comp hv
  have hPhi : Tendsto (fun j=>(actualSmoothSymbol P (v j) (r j)).m ξ) atTop
      (nhds ((actualSmoothSymbol P v₀ r₀).m ξ)) :=
    ((actualSmoothPhi P).continuous.tendsto _).comp (hr.mul hi)
  cases h
  · exact hPhi
  have hSign : Tendsto (fun j=>(actualHilbertSymbol (v j)).m ξ) atTop (nhds ((actualHilbertSymbol v₀).m ξ)) := by
    rcases lt_or_gt_of_ne hξ with hneg|hpos
    · apply tendsto_const_nhds.congr'
      filter_upwards [hi.eventually (Iio_mem_nhds hneg)] with j hj
      change actualSign1D (inner ℝ ξ v₀)=actualSign1D (inner ℝ ξ (v j))
      rw [actualSign1D_neg hneg,actualSign1D_neg hj]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hi.eventually (Ioi_mem_nhds hpos)] with j hj
      change actualSign1D (inner ℝ ξ v₀)=actualSign1D (inner ℝ ξ (v j))
      rw [actualSign1D_pos hpos,actualSign1D_pos hj]
  exact hPhi.mul hSign

end
end R411

end

/-! ## R411.SmoothGlobalReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma exists_positiveRat_tendsto (r : ℝ) (hr : 0<r) :
    ∃ z : ℕ→PositiveRational,Tendsto (fun j=>((z j).val:ℝ)) atTop (nhds r) := by
  have H : r∈closure (Set.range (fun q : PositiveRational=>(q.val:ℝ))) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hδ : 0 < min ε (r/2) := lt_min hε (half_pos hr)
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt r hδ
    have hq0 : 0<q := by
      have hh := hq.trans_le (min_le_right _ _)
      rw [Real.dist_eq] at hh
      have hl := (abs_lt.mp hh).1
      have hu := (abs_lt.mp hh).2
      exact_mod_cast (show 0<(q:ℝ) by linarith)
    refine ⟨(q:ℝ),⟨⟨q,hq0⟩,rfl⟩,?_⟩
    exact hq.trans_le (min_le_left _ _)
  obtain ⟨z,hz,hconv⟩ := mem_closure_iff_seq_limit.mp H
  choose q hq using hz
  exact ⟨q,hconv.congr (fun j=>(hq j).symm)⟩

/-- The chart inequality for the actual positive and smooth-Hilbert family,
with arbitrary repeated labels and their same common rational radii.
The previously proved joint hierarchy is its chart receiver. -/
def ActualSmoothKindChartUpper (P : ActualPositiveBandlimitedKernel) (d : ℕ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ (y : Q→DVec d),(∀ a j,|y a j|≤1)→∀ (h : Bool) (u : ActualL2 (d+1)),
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol h P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
        ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖

/-- Exact arbitrary positive real reparameterization of the countable
labelled chart family from its one common all-rational-radius estimate,
proved by genuine strong Fourier parameter limits. -/
theorem actualSmoothKind_arbitrary_radii_from_rat {n : ℕ} {Q : Type*} [Countable Q]
    (P : ActualPositiveBandlimitedKernel) (h : Bool) (v : Q→DVec n) (hv : ∀ a,v a≠0)
    (u : ActualL2 n) (r : Q×PositiveRational→ℝ) (hr : ∀ p,0<r p)
    (K : ℝ≥0∞) (hK : actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)) u))≤K) :
    actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (r p)) u))≤K := by
  have H (p : Q×PositiveRational) := exists_positiveRat_tendsto (r p) (hr p)
  choose z hz using H
  let F (j : ℕ) (p : Q×PositiveRational) : ActualL2 n :=
    actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) ((z p j).val:ℝ)) u
  let F₀ (p : Q×PositiveRational) : ActualL2 n :=
    actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (r p)) u
  have hconv (p : Q×PositiveRational) : Tendsto (fun j=>F j p) atTop (nhds (F₀ p)) :=
    actualSmoothKind_tendsto h P (fun _=>v p.1) (v p.1) (hv p.1)
      tendsto_const_nhds (fun j=>((z p j).val:ℝ)) (r p) (hz p) u
  have hB (j : ℕ) : actualOutputLp 2 (actualFamilyMax (F j))≤K := by
    refine (actualOutputLp_two_mono (fun x=>?_)).trans hK
    unfold actualFamilyMax
    apply iSup_le
    intro p
    exact le_iSup (fun b : Q×PositiveRational=>‖actualFourierMultiplier (actualSmoothKindSymbol h P (v b.1) (b.2.val:ℝ)) u x‖ₑ)
      (p.1,z p j)
  exact actualCountableFamily_bound_closed F F₀ hconv K hB

/-- True countable-family generic-point removal in the smooth and smooth-
Hilbert chart. As in the Mikhlin case, no analytic estimate at perturbed
points is assumed beyond the uniform generic receiver. -/
theorem actualSmoothKindChartUpper_of_dense (P : ActualPositiveBandlimitedKernel) (d : ℕ)
    (C : ℝ) (hC : 0<C)
    (h : ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
      ∃ U : Set (Q→DVec d),
      (∀ y : Q→DVec d,(∀ a j,|y a j|≤1)→y∈closure U) ∧
      ∀ y∈U,∀ h : Bool,∀ u : ActualL2 (d+1),
        actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol h P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
          ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖) :
    ActualSmoothKindChartUpper P d := by
  refine ⟨C,hC,?_⟩
  intro Q instQ q hq hc y hy k u
  obtain ⟨U,hU,hB⟩ := h q hq hc
  obtain ⟨z,hz,hconv⟩ := mem_closure_iff_seq_limit.mp (hU y hy)
  have hDir : Continuous (actualChartDirection : DVec d→DVec (d+1)) := by
    unfold actualChartDirection
    apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact continuous_const
    · exact (continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  exact actualCountableFamily_bound_closed
    (fun j (p : Q×PositiveRational)=>actualFourierMultiplier (actualSmoothKindSymbol k P (actualChartDirection (z j p.1)) (p.2.val:ℝ)) u)
    (fun p=>actualFourierMultiplier (actualSmoothKindSymbol k P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u)
    (fun p=>actualSmoothKind_tendsto k P (fun j=>actualChartDirection (z j p.1)) (actualChartDirection (y p.1))
      (actualChartDirection_nonzero _) ((hDir.tendsto _).comp (((continuous_apply p.1).tendsto y).comp hconv))
      (fun _=>p.2.val) (p.2.val:ℝ) tendsto_const_nhds u)
    _ (fun j=>hB (z j) (hz j) k u)

/-- Exact scaling of the smooth-family symbols when the direction scale
is negative: the positive average is unchanged and the Hilbert branch
only acquires the factor -1. -/
lemma actualSmoothKind_scale_symbol {n : ℕ} (P : ActualPositiveBandlimitedKernel)
    (h : Bool) (v : DVec n) (c r : ℝ) (hc : c≠0) (ξ : DVec n) :
    (actualSmoothKindSymbol h P (c•v) r).m ξ=
      (if h=true ∧ c<0 then (-1:ℂ) else 1)*(actualSmoothKindSymbol h P v (|c| *r)).m ξ := by
  have hPhi : (actualSmoothSymbol P (c•v) r).m ξ=(actualSmoothSymbol P v (|c| *r)).m ξ := by
    change actualSmoothPhi P (r*inner ℝ ξ (c•v))=actualSmoothPhi P ((|c| *r)*inner ℝ ξ v)
    rw [real_inner_smul_right]
    rcases lt_or_gt_of_ne hc with hneg|hpos
    · rw [abs_of_neg hneg,show r*(c*inner ℝ ξ v)=-((-c*r)*inner ℝ ξ v) by ring,actualSmoothPhi_even]
    · rw [abs_of_pos hpos]; congr 1; ring
  cases h
  · simpa [actualSmoothKindSymbol] using! hPhi
  have hSign : (actualHilbertSymbol (c•v)).m ξ=
      (if c<0 then (-1:ℂ) else 1)*(actualHilbertSymbol v).m ξ := by
    change actualSign1D (inner ℝ ξ (c•v))=(if c<0 then (-1:ℂ) else 1)*actualSign1D (inner ℝ ξ v)
    rw [real_inner_smul_right]
    rcases lt_or_gt_of_ne hc with hneg|hpos
    · rw [if_pos hneg]
      rcases lt_trichotomy (inner ℝ ξ v) 0 with hh|hh|hh
      · rw [actualSign1D_pos (mul_pos_of_neg_of_neg hneg hh),actualSign1D_neg hh]; ring
      · simp [hh,actualSign1D]
      · rw [actualSign1D_neg (mul_neg_of_neg_of_pos hneg hh),actualSign1D_pos hh]; ring
    · rw [if_neg (not_lt_of_gt hpos),actualSign1D_pos_scale c _ hpos,one_mul]
  change _*_=(if true=true ∧ c<0 then (-1:ℂ) else 1)*(_*_)
  rw [hPhi,hSign]
  simp only [true_and,eq_self]
  ring


lemma actualFourierMultiplier_scalarSymbol {n : ℕ} (m₁ m₂ : ActualSymbol n) (c : ℂ)
    (h : ∀ ξ,m₁.m ξ=c*m₂.m ξ) (u : ActualL2 n) :
    actualFourierMultiplier m₁ u=c•actualFourierMultiplier m₂ u := by
  apply (actualFourierL2 n).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae m₁ u,
    actualFourierMultiplier_freq_ae m₂ u,
    Lp.coeFn_smul c (actualFourierL2 n (actualFourierMultiplier m₂ u))] with ξ h1 h2 h3
  rw [h1,h3,Pi.smul_apply,h2,h ξ,smul_eq_mul,mul_assoc]

def ActualSmoothKindGlobalUpper (P : ActualPositiveBandlimitedKernel) (d : ℕ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ (v : Q→DVec (d+1)),(∀ a,v a≠0)→∀ (h : Bool) (u : ActualL2 (d+1)),
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)) u))≤
      ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖

/-- Arbitrary physical directions, any nonzero real scales, and all
rational radius parameters are recovered from the normalized-chart
receiver with the true √n group cost. The sign change of the Hilbert
factor under negative scaling is explicitly handled in L². -/
theorem actualSmoothKind_global_from_chart {d : ℕ} (P : ActualPositiveBandlimitedKernel)
    (hChart : ActualSmoothKindChartUpper P d) : ActualSmoothKindGlobalUpper P d := by
  obtain ⟨C,hC,hBound⟩ := hChart
  refine ⟨Real.sqrt ((d+1:ℕ):ℝ)*C,by positivity,?_⟩
  intro Q instQ q hq hc v hv h u
  have H (a : Q) := actualChartNormalize_exists (v a) (hv a)
  choose group c hc₀ y hy heq using H
  let K := C*q^(an (d+1))
  have hK : 0≤K := by positivity
  let m (p : Q×PositiveRational) := actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)
  have hLocal (i : Fin (d+1)) (w : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (m p.val) w x‖ₑ)≤
        ENNReal.ofReal K*ENNReal.ofReal ‖w‖ := by
    let Q' := {a : Q //group a=i}
    let T (p : Q'×PositiveRational) :=
      actualSmoothKindSymbol h P (actualChartDirection (y p.1.val)) (|c p.1.val| *(p.2.val:ℝ))
    have hcNat : Fintype.card Q'≤Fintype.card Q := Fintype.card_subtype_le _
    have hc' : (Fintype.card Q':ℝ)≤q := (show (Fintype.card Q':ℝ)≤Fintype.card Q by exact_mod_cast hcNat).trans hc
    have hT (z : ActualL2 (d+1)) :
      actualOutputLp 2 (actualFamilyMax (fun p=>actualFourierMultiplier (T p) z))≤ENNReal.ofReal K*ENNReal.ofReal ‖z‖ :=
      actualSmoothKind_arbitrary_radii_from_rat P h (fun a : Q'=>actualChartDirection (y a.val))
        (fun a=>actualChartDirection_nonzero _) z (fun p=>|c p.1.val| *(p.2.val:ℝ))
        (fun p=>mul_pos (abs_pos.mpr (hc₀ p.1.val)) (by exact_mod_cast p.2.property)) _
        (hBound q hq hc' (fun a=>y a.val) (fun a=>hy a.val) h z)
    let U (p : Q'×PositiveRational) := actualPulledSymbol (actualChartSwap i) (T p)
    have hU := actual_symbol_family_coordinate_bound_L2 (actualChartSwap i) T K hK hT w
    let f (p : {p : Q×PositiveRational //group p.1=i}) : Q'×PositiveRational := (⟨p.val.1,p.property⟩,p.val.2)
    let sg (a : Q) : ℂ := if h=true ∧ c a<0 then -1 else 1
    have hSym (p : {p : Q×PositiveRational //group p.1=i}) :
      ∀ ξ,(m p.val).m ξ=sg p.val.1*(U (f p)).m ξ := by
      intro ξ
      have hv' : actualChartSwap i (v p.val.1)=c p.val.1•actualChartDirection (y p.val.1) := by
        simpa only [p.property] using! heq p.val.1
      have hInner : inner ℝ ξ (v p.val.1)=inner ℝ (actualChartSwap i ξ)
          (c p.val.1•actualChartDirection (y p.val.1)) := by
        rw [← hv',actualChartSwap_inner]
      have H₀ : (actualSmoothKindSymbol h P (v p.val.1) (p.val.2.val:ℝ)).m ξ=
          (actualSmoothKindSymbol h P (c p.val.1•actualChartDirection (y p.val.1)) (p.val.2.val:ℝ)).m (actualChartSwap i ξ) := by
        cases h
        · change actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ ξ (v p.val.1))=
            actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ (actualChartSwap i ξ) (c p.val.1•actualChartDirection (y p.val.1)))
          rw [hInner]
        · change actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ ξ (v p.val.1))*actualSign1D (inner ℝ ξ (v p.val.1))=
            actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ (actualChartSwap i ξ) (c p.val.1•actualChartDirection (y p.val.1)))*
              actualSign1D (inner ℝ (actualChartSwap i ξ) (c p.val.1•actualChartDirection (y p.val.1)))
          rw [hInner]
      -- The equality H₀ contains no sign factor; it is a pure coordinate change.
      unfold m U T f sg
      rw [H₀]
      exact actualSmoothKind_scale_symbol P h (actualChartDirection (y p.val.1)) (c p.val.1) (p.val.2.val:ℝ)
        (hc₀ p.val.1) (actualChartSwap i ξ)
    have hMul (p : {p : Q×PositiveRational //group p.1=i}) :
        actualFourierMultiplier (m p.val) w=sg p.val.1•actualFourierMultiplier (U (f p)) w :=
      actualFourierMultiplier_scalarSymbol _ _ _ (hSym p) w
    have hNorm (p : {p : Q×PositiveRational //group p.1=i}) :
        ∀ᵐ x : DVec (d+1) ∂volume,‖actualFourierMultiplier (m p.val) w x‖ₑ=
          ‖actualFourierMultiplier (U (f p)) w x‖ₑ := by
      rw [hMul]
      filter_upwards [Lp.coeFn_smul (sg p.val.1) (actualFourierMultiplier (U (f p)) w)] with x hx
      rw [hx,Pi.smul_apply,smul_eq_mul,enorm_mul]
      have hsg : ‖sg p.val.1‖ₑ=1 := by unfold sg; split_ifs <;> simp
      rw [hsg,one_mul]
    have hmax : (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (m p.val) w x‖ₑ)=ᵐ[volume]
        (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (U (f p)) w x‖ₑ) := by
      filter_upwards [ae_all_iff.mpr hNorm] with x hx
      simp_rw [hx]
    have hmax' : actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (m p.val) w x‖ₑ)=
        actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (U (f p)) w x‖ₑ) := by
      unfold actualOutputLp
      congr 1
      apply lintegral_congr_ae
      exact hmax.mono (fun x hx=>congrArg (fun y : ℝ≥0∞=>y^(2:ℝ)) hx)
    rw [hmax']
    refine (actualOutputLp_two_mono (fun x=>?_)).trans hU
    apply iSup_le
    intro p
    exact le_iSup (fun p : Q'×PositiveRational=>‖actualFourierMultiplier (U p) w x‖ₑ) (f p)
  have H := actualCountableFamily_union_L2 (fun p : Q×PositiveRational=>group p.1) m K hK hLocal u
  rw [Fintype.card_fin] at H
  unfold K at H
  simpa only [actualFamilyMax,m,mul_assoc] using! H

end
end R411

end

/-! ## R411.ActualLineL2Receiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma actualOutputLp_two_mono_ae {n : ℕ} {f g : DVec n→ℝ≥0∞} (h : f≤ᵐ[volume]g) :
    actualOutputLp 2 f≤actualOutputLp 2 g := by
  unfold actualOutputLp
  exact ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun x hx=>ENNReal.rpow_le_rpow hx (by norm_num))) (by norm_num)

lemma actualOutputLp_two_const_mul {n : ℕ} (c : ℝ≥0∞) (hc : c≠⊤) (g : DVec n→ℝ≥0∞) :
    actualOutputLp 2 (fun x=>c*g x)=c*actualOutputLp 2 g := by
  unfold actualOutputLp
  simp_rw [ENNReal.rpow_ofNat,mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul]
  norm_num

lemma actualOutputLp_two_add {n : ℕ} {f g : DVec n→ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    actualOutputLp 2 (fun x=>f x+g x)≤actualOutputLp 2 f+actualOutputLp 2 g :=
  ENNReal.lintegral_Lp_add_le hf hg (by norm_num)

def actualLabelLineMax {n : ℕ} {Q : Type*} (v : Q→DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ a : Q,actualLineMax (v a) f x

def actualLabelHilbertMax {n : ℕ} {Q : Type*} (v : Q→DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ a : Q,‖actualHilbertPV (v a) f x‖ₑ

def actualLabelHilbertTruncMax {n : ℕ} {Q : Type*} (v : Q→DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ a : Q,actualHilbertMaxTrunc (v a) f x

lemma actualMagnitudeInput_memLp {n : ℕ} (u : ActualL2 n) :
    MemLp (actualMagnitudeInput u) 2 volume := (Lp.memLp u).norm.ofReal

def actualMagnitudeLp {n : ℕ} (u : ActualL2 n) : ActualL2 n :=
  (actualMagnitudeInput_memLp u).toLp (actualMagnitudeInput u)

lemma actualMagnitudeLp_norm {n : ℕ} (u : ActualL2 n) : ‖actualMagnitudeLp u‖=‖u‖ := by
  rw [actualMagnitudeLp,Lp.norm_toLp,Lp.norm_def]
  congr 1
  apply le_antisymm
  · exact eLpNorm_mono (actualMagnitudeInput_memLp u).aestronglyMeasurable (fun x=>by rw [actualMagnitudeInput,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])
  · exact eLpNorm_mono (Lp.aestronglyMeasurable u) (fun x=>by rw [actualMagnitudeInput,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])

lemma actualSmoothPhysicalMax_congr_ae {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n)
    {f g : DInput n} (hf : Measurable f) (hg : Measurable g) (he : f=ᵐ[volume]g) :
    actualSmoothPhysicalMax P v f=ᵐ[volume]actualSmoothPhysicalMax P v g := by
  filter_upwards [ae_line_congr v hf hg he] with x hx
  unfold actualSmoothPhysicalMax
  congr 1
  funext r
  congr 1
  unfold actualLineConv
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]

/-- The actual positive line maximum of each L² input is controlled by
the true maximum of the completed smooth multipliers on its absolute
value, uniformly over every finite/countable labelled direction family. -/
theorem actualLabelLineMax_smooth_receiver (P : ActualPositiveBandlimitedKernel) :
    ∃ c : ℝ,0<c ∧ ∀ {n : ℕ} {Q : Type*} [Countable Q] (v : Q→DVec n) (hv : ∀ a,v a≠0)
    (u : ActualL2 n),
      actualOutputLp 2 (actualLabelLineMax v u)≤ENNReal.ofReal c*
        actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)) (actualMagnitudeLp u))) := by
  obtain ⟨c,hc,hC⟩ := actualSmoothPhysicalMax_lower P
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro n Q instQ v hv u
  let F := actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)) (actualMagnitudeLp u))
  have hf : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hg : Measurable (actualMagnitudeInput u) := Complex.continuous_ofReal.measurable.comp hf.norm
  have huabs : Measurable (actualMagnitudeLp u : DVec n→ℂ) := (Lp.stronglyMeasurable (actualMagnitudeLp u)).measurable
  have hpt (a : Q) : ∀ᵐ x : DVec n ∂volume,ENNReal.ofReal c*actualLineMax (v a) u x≤F x := by
    filter_upwards [lineFiber_memLp_ae (v a) (hv a) hf (Lp.memLp u),
      actualSmoothPhysicalMax_congr_ae P (v a) huabs hg (actualMagnitudeInput_memLp u).coeFn_toLp,
      actualSmoothPhysicalMax_eq_multiplierRat_ae P (v a) (hv a) (actualMagnitudeLp u)] with x hx h1 h2
    have H := hC (v a) u x hx
    rw [← h1,h2] at H
    refine H.trans ?_
    unfold actualFamilyMax F
    apply iSup_le
    intro q
    exact le_iSup (fun p : Q×PositiveRational=>‖actualFourierMultiplier (actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)) (actualMagnitudeLp u) x‖ₑ) (a,q)
  have Hpt : ∀ᵐ x : DVec n ∂volume,actualLabelLineMax v u x≤ENNReal.ofReal c⁻¹*F x := by
    filter_upwards [ae_all_iff.mpr hpt] with x hx
    unfold actualLabelLineMax
    apply iSup_le
    intro a
    have HH := mul_le_mul_right (hx a) (ENNReal.ofReal c⁻¹)
    rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),inv_mul_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul] at HH
    exact HH
  exact (actualOutputLp_two_mono_ae Hpt).trans_eq (actualOutputLp_two_const_mul _ ENNReal.ofReal_ne_top F)


/-- Actual labelled H* family dominated by true smooth-Hilbert and
positive families. The summation is performed only in L², not weak L¹. -/
theorem actualLabelHilbertTruncMax_smooth_receiver {n : ℕ} (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ {Q : Type*} [Countable Q] (v : Q→DVec n) (hv : ∀ a,v a≠0) (u : ActualL2 n),
      actualOutputLp 2 (actualLabelHilbertTruncMax v u)≤
        actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol true P (v p.1) (p.2.val:ℝ)) u))+
        ENNReal.ofReal K*actualOutputLp 2 (actualLabelLineMax v u) := by
  obtain ⟨K,hK,hB⟩ := actualHilbertMaxTrunc_smooth_comparison (n:=n) P
  refine ⟨K,hK,?_⟩
  intro Q instQ v hv u
  let F := actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol true P (v p.1) (p.2.val:ℝ)) u)
  let M := actualLabelLineMax v u
  have hpt : ∀ᵐ x : DVec n ∂volume,actualLabelHilbertTruncMax v u x≤F x+ENNReal.ofReal K*M x := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>hB (v a) (hv a) u)] with x hx
    unfold actualLabelHilbertTruncMax
    apply iSup_le
    intro a
    refine (hx a).trans (add_le_add ?_ (mul_le_mul_right ?_ _))
    · unfold actualFamilyMax F
      apply iSup_le
      intro q
      exact le_iSup (fun p : Q×PositiveRational=>‖actualFourierMultiplier (actualSmoothKindSymbol true P (v p.1) (p.2.val:ℝ)) u x‖ₑ) (a,q)
    · exact le_iSup (fun a : Q=>actualLineMax (v a) u x) a
  have hF : Measurable F := actualFamilyMax_measurable _
  have hM : Measurable M := Measurable.iSup (fun a=>actualLineMax_measurable (v a) (Lp.stronglyMeasurable u).measurable)
  refine (actualOutputLp_two_mono_ae hpt).trans ?_
  have H := actualOutputLp_two_add (g:=fun x=>ENNReal.ofReal K*M x) hF.aemeasurable (measurable_const.mul hM).aemeasurable
  rw [actualOutputLp_two_const_mul _ ENNReal.ofReal_ne_top M] at H
  exact H

lemma actualLabelHilbertMax_le_trunc_ae {n : ℕ} {Q : Type*} [Countable Q]
    (v : Q→DVec n) (hv : ∀ a,v a≠0) (u : ActualL2 n) :
    actualLabelHilbertMax v u≤ᵐ[volume]actualLabelHilbertTruncMax v u := by
  filter_upwards [ae_all_iff.mpr (fun a : Q=>actualHilbertPV_exists_all_L2 (v a) (hv a) u),
    ae_all_iff.mpr (fun a : Q=>actualHilbertPV_eq_sign_multiplier_all_L2 (v a) (hv a) u)] with x hx hPV
  unfold actualLabelHilbertMax actualLabelHilbertTruncMax
  apply iSup_le
  intro a
  have H : ‖actualHilbertPV (v a) u x‖ₑ≤actualHilbertMaxTrunc (v a) u x := by
    rw [hPV a]
    have hLim := (hx a).enorm
    refine le_of_tendsto hLim ?_
    have he : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0),0<r := self_mem_nhdsWithin
    filter_upwards [he] with r hr
    exact le_iSup (fun s : {s : ℝ //0<s}=>‖actualHilbertTrunc (v a) s.val u x‖ₑ) ⟨r,hr⟩
  exact H.trans (le_iSup (fun b : Q=>actualHilbertMaxTrunc (v b) u x) a)

/-- Joint exact sharp L² cardinality power for the three genuine physical
line operators, from the actual all-direction positive and smooth-Hilbert
receiver. All dimension and cardinality parameters are retained. -/
theorem actualLineLabel_L2_from_smooth_global {d : ℕ} (P : ActualPositiveBandlimitedKernel)
    (hGlobal : ActualSmoothKindGlobalUpper P d) :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
      ∀ (v : Q→DVec (d+1)),(∀ a,v a≠0)→∀ (u : ActualL2 (d+1)),
      actualOutputLp 2 (actualLabelLineMax v u)≤ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖ ∧
      actualOutputLp 2 (actualLabelHilbertMax v u)≤ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖ ∧
      actualOutputLp 2 (actualLabelHilbertTruncMax v u)≤ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hG⟩ := hGlobal
  obtain ⟨c,hc,hP⟩ := actualLabelLineMax_smooth_receiver P
  obtain ⟨K,hK,hH⟩ := actualLabelHilbertTruncMax_smooth_receiver (n:=d+1) P
  let C' := C*(1+c+K*c)
  have hC' : 0<C' := by positivity
  refine ⟨C',hC',?_⟩
  intro Q instQ q hq hcq v hv u
  have hP' : actualOutputLp 2 (actualLabelLineMax v u)≤
      ENNReal.ofReal (c*C*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
    refine (hP v hv u).trans ?_
    have H := mul_le_mul_right (hG q hq hcq v hv false (actualMagnitudeLp u)) (ENNReal.ofReal c)
    rw [actualMagnitudeLp_norm,← mul_assoc,← ENNReal.ofReal_mul hc.le] at H
    convert H using 2
    congr 1
    ring
  have hPow : 0≤q^(an (d+1)) := Real.rpow_nonneg (by linarith) _
  have hH' : actualOutputLp 2 (actualLabelHilbertTruncMax v u)≤
      ENNReal.ofReal (C'*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
    refine (hH v hv u).trans ((add_le_add (hG q hq hcq v hv true u) (mul_le_mul_right hP' _)).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul hK.le,← add_mul,← ENNReal.ofReal_add (mul_nonneg hC.le hPow) (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    unfold C'
    nlinarith [mul_nonneg (mul_nonneg hC.le hc.le) hPow]
  refine ⟨?_,(actualOutputLp_two_mono_ae (actualLabelHilbertMax_le_trunc_ae v hv u)).trans hH',hH'⟩
  refine hP'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  apply mul_le_mul_of_nonneg_right _ hPow
  unfold C'
  nlinarith [mul_nonneg hC.le (mul_nonneg hK.le hc.le)]


lemma actualLineMax_congr_ae {n : ℕ} (v : DVec n) {f g : DInput n}
    (hf : Measurable f) (hg : Measurable g) (h : f=ᵐ[volume]g) :
    actualLineMax v f=ᵐ[volume]actualLineMax v g := by
  filter_upwards [ae_line_congr v hf hg h] with x hx
  unfold actualLineMax
  congr 1
  funext r
  unfold actualLineAverage
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hx] with t ht
  rw [ht]

lemma actualInputLp_two_eLpNorm {n : ℕ} (f : DInput n) : actualInputLp 2 f=eLpNorm' f 2 volume := by
  rfl


lemma memLp_two_of_actualInput {n : ℕ} {f : DInput n} (hf : Measurable f)
    (hL : actualInputLp 2 f < ⊤) : MemLp f 2 volume := by
  apply (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr
  rw [raw_two_eq hf.aestronglyMeasurable, ← actualInputLp_two_eLpNorm]
  exact hL

lemma actualInputLp_two_ofLp {n : ℕ} {f : DInput n} (hL : MemLp f 2 volume) :
    actualInputLp 2 f=ENNReal.ofReal ‖hL.toLp f‖ := by
  rw [actualInputLp_two_eLpNorm,← raw_two_eq hL.aestronglyMeasurable,Lp.norm_toLp,ENNReal.ofReal_toReal hL.eLpNorm_lt_top.ne]

/-- The exact original line upper statement at p=2 (all raw measurable
L² inputs, finite nonzero direction sets, all-radius definitions). -/
def PaperLineL2Upper : Prop :=
  ∀ n : ℕ,3≤n→ ∃ C : ℝ,0<C ∧ ∀ N : ℕ,1≤N→
      ∀ V : Finset (DVec n),AdmissibleDirections V N→ ∀ f : DInput n,Measurable f→actualInputLp 2 f<⊤→
      ∀ k : DirectionalKind,actualOutputLp 2 (actualFiniteMax k V f)≤
        ENNReal.ofReal (C*(N:ℝ)^(an n))*actualInputLp 2 f

/-- Exact original all-input p=2 upper branch follows from the proved
joint chart analytic receiver via global normalized-chart estimates.
No restriction to actual L² quotient representatives is left. -/
theorem paper_line_L2_upper_from_chart (P : ActualPositiveBandlimitedKernel)
    (hChart : ∀ d : ℕ,2≤d→ActualSmoothKindChartUpper P d) : PaperLineL2Upper := by
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have hd : 2≤d := by omega
  obtain ⟨C,hC,hG⟩ := actualLineLabel_L2_from_smooth_global P (actualSmoothKind_global_from_chart P (hChart d hd))
  refine ⟨C,hC,?_⟩
  intro N hN V hV f hf hfl k
  have hL : MemLp f 2 volume := memLp_two_of_actualInput hf hfl
  let u : ActualL2 (d+1) := hL.toLp f
  have hu : Measurable (u:DVec (d+1)→ℂ) := (Lp.stronglyMeasurable u).measurable
  let Q := {v : DVec (d+1)//v∈V}
  let v : Q→DVec (d+1) := Subtype.val
  have hv (a : Q) : v a≠0 := hV.2 a.val a.property
  have hcard : (Fintype.card Q:ℝ)≤(N:ℝ) := by
    change (Fintype.card {v : DVec (d+1)//v∈V}:ℝ)≤_
    rw [Fintype.card_coe]
    exact_mod_cast hV.1
  have H := hG (N:ℝ) (by exact_mod_cast hN) hcard v hv u
  rw [actualInputLp_two_ofLp hL]
  cases k
  · have he : actualFiniteMax DirectionalKind.positive V f=ᵐ[volume] actualLabelLineMax v u := by
      filter_upwards [ae_all_iff.mpr (fun a : Q=>actualLineMax_congr_ae (v a) hu hf hL.coeFn_toLp)] with x hx
      change (⨆ a : Q,actualLineMax (v a) f x)=(⨆ a : Q,actualLineMax (v a) u x)
      simp_rw [← hx]
    exact (actualOutputLp_two_mono_ae he.le).trans H.1
  · have he (a : Q) : actualHilbertPV (v a) f=ᵐ[volume]actualHilbertPV (v a) u :=
      (actualHilbertPV_eq_sign_multiplier_measurable_L2 (v a) (hv a) hf hL).trans
        (actualHilbertPV_eq_sign_multiplier_all_L2 (v a) (hv a) u).symm
    have hE : actualFiniteMax DirectionalKind.Hilbert V f=ᵐ[volume]actualLabelHilbertMax v u := by
      filter_upwards [ae_all_iff.mpr he] with x hx
      change (⨆ a : Q,‖actualHilbertPV (v a) f x‖ₑ)=(⨆ a : Q,‖actualHilbertPV (v a) u x‖ₑ)
      simp_rw [hx]
    exact (actualOutputLp_two_mono_ae hE.le).trans H.2.1
  · have he (a : Q) : actualHilbertMaxTrunc (v a) f=ᵐ[volume]actualHilbertMaxTrunc (v a) u := by
      filter_upwards [actualHilbertTrunc_all_congr_ae (v a) hu hf hL.coeFn_toLp] with x hx
      unfold actualHilbertMaxTrunc
      simp_rw [← hx]
    have hE : actualFiniteMax DirectionalKind.HilbertStar V f=ᵐ[volume]actualLabelHilbertTruncMax v u := by
      filter_upwards [ae_all_iff.mpr he] with x hx
      change (⨆ a : Q,actualHilbertMaxTrunc (v a) f x)=(⨆ a : Q,actualHilbertMaxTrunc (v a) u x)
      simp_rw [hx]
    exact (actualOutputLp_two_mono_ae hE.le).trans H.2.2

end
end R411

end

/-! ## R411.SmoothGeometryAndInduction -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2900000

/-- Actual smooth compact radial-profile cutoff (unit plateau). -/
structure ActualSmoothCompactLowCutoff extends ActualLowCutoff where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) χ
  compact : HasCompactSupport χ
  even : ∀ t,χ (-t)=χ t

theorem actualSmoothCompactLowCutoff_exists : Nonempty ActualSmoothCompactLowCutoff := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let χ (t : ℝ) := Complex.ofReal (b t)
  refine ⟨⟨⟨χ,Complex.continuous_ofReal.measurable.comp b.continuous.measurable,?_,?_⟩,?_,?_,?_⟩⟩
  · intro t
    rw [show χ t=Complex.ofReal (b t) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro t ht ht0
    unfold χ
    rw [b.one_of_mem_closedBall (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht0]; exact ht)]
    norm_num
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · exact b.hasCompactSupport.comp_left Complex.ofReal_zero
  · intro t
    change Complex.ofReal (b (-t)) = Complex.ofReal (b t)
    rw [b.neg]

/-- Actual lower-dimensional positive line L² bound at a cardinality
budget M and constant L. Used only as the known inductive input. -/
def ActualPositiveLineBound (n : ℕ) (M L : ℝ) : Prop :=
  ∀ {Q : Type} [Fintype Q],(Fintype.card Q:ℝ)≤M→
    ∀ (v : Q→DVec n),(∀ a,v a≠0)→∀ u : ActualL2 n,
      actualOutputLp 2 (actualLabelLineMax v u)≤ENNReal.ofReal L*ENNReal.ofReal ‖u‖

/-- Exact external planar all-scale positive estimate used by the paper
(Katz). Its proof is NOT claimed by this proposition definition. -/
def ActualKatzPlanarBound : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ M : ℝ,1≤M→ActualPositiveLineBound 2 M (C*Real.log (2+M))

/-- Precisely scoped external DPP/facet-switch local estimate needed in
the paper. The comparison points lie in a fixed bounded union of actual
linear hyperplanes in the ambient lifted chart; δ is the actual clipped
distance to the comparison point. The lower-dimensional true positive
line L² bound is the inductive input. This assertion is NOT proved here. -/
def ActualFacetSwitchLocalTheorem (d F : ℕ) (P : ActualPositiveBandlimitedKernel)
    (χ : ActualSmoothCompactLowCutoff) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (M L : ℝ),1≤M→0≤L→(Fintype.card Q:ℝ)≤M→
    ActualPositiveLineBound d M L→
    ∀ (y z : Q→DVec d) (δ : Q→ℝ) (normal : Fin F→DVec (d+1)),
    (∀ a j,|y a j|≤2)→(∀ a,δ a=min 1 ‖y a-z a‖)→
    (∀ j,normal j≠0)→
    (∀ a,∃ j : Fin F,inner ℝ (normal j) (actualChartDirection (z a))=0)→
    ∀ u : ActualL2 (d+1),
    actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothLowSymbol P χ.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) u))≤
      ENNReal.ofReal (C*L)*ENNReal.ofReal ‖u‖

/-- Pure additional facet geometry over the same synchronous tree data.
Neither the target inequality nor any analytic estimate is a field. -/
structure ActualSmoothTreeGeometry (d b bcap S B F : ℕ) (Ccross q : ℝ) (Q : Type) [Fintype Q] (y : Q→DVec d) where
  D : ActualMikhlinTreeData d b bcap S B Ccross q Q y
  δ : Q→ℕ→ℝ
  s : Q→ℕ→ℝ
  w : ∀ j,D.I (j+1)→DVec d
  z : Q→ℕ→DVec d
  normal : ∀ j,D.I (j+1)→Fin F→DVec (d+1)
  hδ0 : ∀ (a : Q) (j : ℕ),0≤δ a j
  hδ1 : ∀ (a : Q) (j : ℕ),δ a j≤1
  hδs : ∀ (a : Q) (j : ℕ),δ a j≤ s a j
  hball : ∀ (a : Q) (j : ℕ),D.leaf (j+1) (D.path a (j+1))=false→
    Metric.ball (y a) (s a j)⊆interior (D.C (j+1) (D.path a (j+1)))
  hy : ∀ (a : Q) (j : ℕ),D.leaf (j+1) (D.path a (j+1))=false→
    y a∈closure (interior (D.C (j+1) (D.path a (j+1))))
  hw : ∀ j i,D.leaf (j+1) i=false→w j i∈closure (interior (D.C (j+1) i))
  hdist : ∀ (a : Q) (j : ℕ),δ a j=min 1 ‖y a-z a j‖
  hnormal : ∀ j i l,normal j i l≠0
  hfacet : ∀ (a : Q) (j : ℕ),D.leaf (j+1) (D.path a (j+1))=false→
    ∃ l : Fin F,inner ℝ (normal j (D.path a (j+1)) l) (actualChartDirection (z a j))=0

/-- Exact external uniform configuration-density receiver for the
Chan tree, bounded simplex triangulation and clipped facet geometry.
All fields are elementary finite geometric data and true global
crossing counts; this proposition remains external. -/
def ActualSmoothGeometricDensity (d : ℕ) : Prop :=
  ∃ (b bcap S B F : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤1)→
      y∈closure {z : Q→DVec d|(∀ a j,|z a j|≤2) ∧
        Nonempty (ActualSmoothTreeGeometry d b bcap S B F Ccross q Q z)}

lemma actualSmoothChartUpper_of_geom_facets_inductive {d : ℕ} (hd : 2≤d)
    (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff)
    (hGeom : ActualSmoothGeometricDensity d)
    (hDPP : ∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (A : ℝ) (hA : 0<A)
    (hLower : ∀ M : ℝ,1≤M→ActualPositiveLineBound d M (A*M^(γ d/2))) :
    ActualSmoothKindChartUpper P d := by
  obtain ⟨b,bcap,S,B,F,Ccross,hb,hcap,hC,hGeom'⟩ := hGeom
  obtain ⟨Cfacet,hCf,hFacet⟩ := hDPP F
  obtain ⟨G,Csingle,hG,hCs,hT⟩ := actualSmooth_chart_sharp_given_geometry_facets (S:=S) (B:=B) hd hb hcap hC P χ.toActualLowCutoff
  let C := G*max (Cfacet*A) (Real.sqrt (B:ℝ)*Csingle)
  have hC' : 0<C := mul_pos hG ((mul_pos hCf hA).trans_le (le_max_left _ _))
  apply actualSmoothKindChartUpper_of_dense P d C hC'
  intro Q instQ q hq hc
  refine ⟨{z : Q→DVec d|(∀ a j,|z a j|≤2) ∧ Nonempty (ActualSmoothTreeGeometry d b bcap S B F Ccross q Q z)},hGeom' q hq hc,?_⟩
  intro y hy h u
  have T := Classical.choice hy.2
  let D := T.D
  have hLoc (j : ℕ) (hj : j≤D.J) (i : D.I (j+1)) (hLeaf : D.leaf (j+1) i=false) (w : ActualL2 (d+1)) :
      actualOutputLp 2 (actualFamilyMax (fun p : {a : Q //D.path a (j+1)=i}×PositiveRational=>
          actualFourierMultiplier (actualSmoothLowSymbol P χ.toActualLowCutoff (y p.1.val) (p.2.val:ℝ) (T.δ p.1.val j)) w))≤
          ENNReal.ofReal ((Cfacet*A)*(2*q/(b:ℝ)^j)^(γ d/2))*ENNReal.ofReal ‖w‖ := by
    let M := 2*q/(b:ℝ)^j
    have hM : 1≤M := by
      unfold M
      rw [one_le_div (by positivity)]
      have HH := pow_le_pow_right₀ (show 1≤(b:ℝ) by exact_mod_cast (show 1≤b by omega)) hj
      linarith [D.hJ]
    have hFac (a : {a : Q //D.path a (j+1)=i}) :
        ∃ l : Fin F,inner ℝ (T.normal j i l) (actualChartDirection (T.z a.val j))=0 := by
      have ha : T.D.path a.val (j+1)=i := a.property
      have H := T.hfacet a.val j (by change T.D.leaf (j+1) (T.D.path a.val (j+1))=false; rw [ha]; exact hLeaf)
      rw [ha] at H
      exact H
    have H := hFacet M (A*M^(γ d/2)) hM (by positivity) (D.hCard j hj i hLeaf) (hLower M hM)
      (fun a=>y a.val) (fun a=>T.z a.val j) (fun a=>T.δ a.val j) (T.normal j i)
      (fun a=>hy.1 a.val) (fun a=>T.hdist a.val j) (T.hnormal j i) hFac w
    convert H using 2
    rw [mul_assoc]
  exact hT q hq y hy.1 D T.δ T.s T.w T.hδ0 T.hδ1 T.hδs T.hball T.hy T.hw (Cfacet*A) (by positivity) hLoc h u

/-- Base-to-all-dimensions sharp line induction of the original paper,
conditional precisely on the named external Katz, actual geometric, and
facet-switch inputs. Every analytic step beyond those inputs uses the
actual physical/symbol receivers already proved. -/
theorem actualSmoothChartUpper_all_dimensions (P : ActualPositiveBandlimitedKernel)
    (χ : ActualSmoothCompactLowCutoff) (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hDPP : ∀ d : ℕ,2≤d→∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ) :
    ∀ d : ℕ,2≤d→ActualSmoothKindChartUpper P d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d IH =>
    intro hd
    have hγ : 0<γ d/2 := by linarith [(tree_exponents_order hd).1]
    by_cases h2 : d=2
    · subst d
      obtain ⟨C,hC,hK⟩ := hKatz
      obtain ⟨A,hA,hAbs⟩ := log_two_add_le_const_rpow hγ
      refine actualSmoothChartUpper_of_geom_facets_inductive hd P χ (hGeom _ hd) (hDPP _ hd) (C*A) (by positivity) ?_
      intro M hM Q instQ hc v hv u
      refine (hK M hM hc v hv u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      calc
        _ ≤ C*(A*M^(γ 2/2)) := mul_le_mul_of_nonneg_left (hAbs M hM) hC.le
        _ = _ := by ring
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
      have he : 2≤e := by omega
      have hC_e := IH e (by omega) he
      obtain ⟨C,hC,hL⟩ := actualLineLabel_L2_from_smooth_global P (actualSmoothKind_global_from_chart P hC_e)
      refine actualSmoothChartUpper_of_geom_facets_inductive hd P χ (hGeom _ hd) (hDPP _ hd) C hC ?_
      intro M hM Q instQ hc v hv u
      refine (hL M hM hc v hv u).1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have H := Real.rpow_le_rpow_of_exponent_le hM (an_le_γ_half hd)
      exact mul_le_mul_of_nonneg_left H hC.le

/-- The exact original p=2 line bounds from the three explicitly named
external inputs, with all geometric/analytic reductions now proved.
No unconditional claim is made for these still-unformalized inputs. -/
theorem paper_line_L2_upper_from_external_theorems (P : ActualPositiveBandlimitedKernel)
    (χ : ActualSmoothCompactLowCutoff) (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hDPP : ∀ d : ℕ,2≤d→∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ) :
    PaperLineL2Upper :=
  paper_line_L2_upper_from_chart P (actualSmoothChartUpper_all_dimensions P χ hKatz hGeom hDPP)

end
end R411

end

/-! ## R411.DistributionInterpolation -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

lemma interpolation_power_Ioo {p r : ℝ} (hp : 1<p) (hr : 0≤r) :
    (∫⁻ t in Ioo 0 r, ENNReal.ofReal (t^(p-2)))=ENNReal.ofReal (r^(p-1)/(p-1)) := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  have hI : IntervalIntegrable (fun t : ℝ=>t^(p-2)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1]
  · rw [← intervalIntegral.integral_of_le hr,integral_rpow (Or.inl (by linarith : -1<p-2))]
    simp [show p-2+1=p-1 by ring,Real.zero_rpow (by linarith : p-1≠0)]
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Ioc 0 r))] with t ht
    exact Real.rpow_nonneg ht.1.le _

lemma interpolation_power_Ioi {p r : ℝ} (hp : p<2) (hr : 0<r) :
    (∫⁻ t in Ioi r, ENNReal.ofReal (t^(p-3)))=ENNReal.ofReal (r^(p-2)/(2-p)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith : p-3< -1) hr)]
  · rw [integral_Ioi_rpow_of_lt (by linarith : p-3< -1) hr,show p-3+1=p-2 by ring]
    congr 1
    have hne : p-2≠0 := by linarith
    have hne' : 2-p≠0 := by linarith
    field_simp
    <;> ring
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi r))] with t ht
    exact Real.rpow_nonneg (hr.le.trans ht.le) _

lemma interpolation_high_scalar {p a b : ℝ} (hp : 1<p) (ha : 0<a) (hb : 0≤b) :
    (∫⁻ t in Ioi (0:ℝ), if a*t<b then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal b else 0)=
      ENNReal.ofReal (a^(1-p)/(p-1))*ENNReal.ofReal (b^p) := by
  rcases hb.eq_or_lt with rfl|hb
  · simp [Real.zero_rpow (by linarith : p≠0)]
  have hE : (fun t : ℝ=>if a*t<b then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal b else 0)=
      (Iio (b/a)).indicator (fun t=>ENNReal.ofReal (t^(p-2))*ENNReal.ofReal b) := by
    funext t
    simp only [indicator,mem_Iio,lt_div_iff₀ ha,mul_comm t a]
  rw [hE,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  rw [show Iio (b/a)∩Ioi 0=Ioo 0 (b/a) by ext t; simp [and_comm]]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,interpolation_power_Ioo hp (by positivity)]
  have hp1 : 0<p-1 := by linarith
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow hb.le ha.le,show 1-p= -(p-1) by ring,Real.rpow_neg ha.le]
  have H : b^(p-1)*b=b^p := by
    calc
      _ = b^(p-1)*b^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hb,show p-1+1=p by ring]
  calc
    _ = (a^(p-1))⁻¹/(p-1)*(b^(p-1)*b) := by ring
    _ = _ := by rw [H]

lemma interpolation_low_scalar {p a b : ℝ} (hp : p<2) (hp0 : 0<p) (ha : 0<a) (hb : 0≤b) :
    (∫⁻ t in Ioi (0:ℝ), if b≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (b^2) else 0)=
      ENNReal.ofReal (a^(2-p)/(2-p))*ENNReal.ofReal (b^p) := by
  rcases hb.eq_or_lt with rfl|hb
  · simp [Real.zero_rpow hp0.ne']
  have hE : (fun t : ℝ=>if b≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (b^2) else 0)=
      (Ici (b/a)).indicator (fun t=>ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (b^2)) := by
    funext t
    simp only [indicator,mem_Ici,div_le_iff₀ ha,mul_comm t a]
  rw [hE,lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  rw [show Ici (b/a)∩Ioi 0=Ici (b/a) from inter_eq_left.mpr (by intro t ht; exact (div_pos hb ha).trans_le ht)]
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)))]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,interpolation_power_Ioi hp (by positivity)]
  have hp2 : 0<2-p := by linarith
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow hb.le ha.le,show p-2= -(2-p) by ring,Real.rpow_neg ha.le,div_inv_eq_mul]
  have H : b^(-(2-p))*b^2=b^p := by
    rw [← Real.rpow_natCast b 2,← Real.rpow_add hb]
    congr 1
    push_cast
    ring
  calc
    _ = a^(2-p)/(2-p)*(b^(-(2-p))*b^2) := by ring
    _ = _ := by rw [H]

/-- Fubini evaluates the integrated high-input branch exactly; all
nonnegative Lebesgue integrals allow unbounded measured input. -/
theorem interpolation_high_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (F : X→ℝ) (hf : Measurable F) (hF : ∀ x,0≤F x)
    {p a : ℝ} (hp : 1<p) (ha : 0<a) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(p-2))*
      ∫⁻ x, if a*t<F x then ENNReal.ofReal (F x) else 0 ∂μ)=
      ENNReal.ofReal (a^(1-p)/(p-1))*∫⁻ x,ENNReal.ofReal (F x^p) ∂μ := by
  have hmeas : Measurable (Function.uncurry (fun (t : ℝ) (x : X)=>
      if a*t<F x then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal (F x) else 0)) := by
    apply Measurable.ite
    · exact measurableSet_lt (measurable_const.mul measurable_fst) (hf.comp measurable_snd)
    · fun_prop
    · exact measurable_const
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x,
        if a*t<F x then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal (F x) else 0 ∂μ := by
      apply lintegral_congr
      intro t
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      split_ifs <;> simp
    _ = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ),
        if a*t<F x then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal (F x) else 0) ∂μ := by
      exact lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
      have H (x : X) := interpolation_high_scalar hp ha (hF x)
      simp_rw [H]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The complementary low-input branch, including equality at the split. -/
theorem interpolation_low_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (F : X→ℝ) (hf : Measurable F) (hF : ∀ x,0≤F x)
    {p a : ℝ} (hp : p<2) (hp0 : 0<p) (ha : 0<a) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(p-3))*
      ∫⁻ x, if F x≤a*t then ENNReal.ofReal (F x^2) else 0 ∂μ)=
      ENNReal.ofReal (a^(2-p)/(2-p))*∫⁻ x,ENNReal.ofReal (F x^p) ∂μ := by
  have hmeas : Measurable (Function.uncurry (fun (t : ℝ) (x : X)=>
      if F x≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (F x^2) else 0)) := by
    apply Measurable.ite
    · exact measurableSet_le (hf.comp measurable_snd) (measurable_const.mul measurable_fst)
    · fun_prop
    · exact measurable_const
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x,
        if F x≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (F x^2) else 0 ∂μ := by
      apply lintegral_congr
      intro t
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      split_ifs <;> simp
    _ = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ),
        if F x≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (F x^2) else 0) ∂μ := by
      exact lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
      have H (x : X) := interpolation_low_scalar hp hp0 ha (hF x)
      simp_rw [H]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Extended-real truncations preserve the full moment, even if g=∞ on
a set of positive measure. -/
lemma interpolation_trunc_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : X→ℝ≥0∞) (hg : Measurable g) {p : ℝ} (hp : 0<p) :
    (∫⁻ x,g x^p ∂μ)=⨆ j : ℕ,∫⁻ x,ENNReal.ofReal ((min (g x) j).toReal^p) ∂μ := by
  let h (j : ℕ) (x : X) : ℝ≥0∞ := (min (g x) (j:ℝ≥0∞))^p
  have he (j : ℕ) (x : X) : ENNReal.ofReal ((min (g x) j).toReal^p)=h j x := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _)
  simp_rw [he]
  have hm (j : ℕ) : Measurable (h j) := by
    have HH : (h j)=fun x=>ENNReal.ofReal ((min (g x) j).toReal^p) := funext (fun x=>(he j x).symm)
    rw [HH]
    exact ((hg.min measurable_const).ennreal_toReal.pow measurable_const).ennreal_ofReal
  rw [← lintegral_iSup hm (show Monotone h from by
    intro i j hij x
    exact ENNReal.rpow_le_rpow (min_le_min le_rfl (by exact_mod_cast hij)) hp.le)]
  apply lintegral_congr
  intro x
  apply le_antisymm
  · by_cases ht : g x=⊤
    · rw [ht,ENNReal.top_rpow_of_pos hp]
      by_contra H
      have H' : (⨆ j : ℕ,h j x)≠⊤ := fun hEq=>H (by rw [hEq])
      set c := (⨆ j : ℕ,h j x)
      have hc : c^(1/p)≠⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) H').ne
      obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hc
      have HH := ENNReal.rpow_lt_rpow hj hp
      rw [← ENNReal.rpow_mul,show 1/p*p=1 by field_simp [hp.ne'],ENNReal.rpow_one] at HH
      have hle := le_iSup (fun j=>h j x) j
      change h j x≤c at hle
      rw [show h j x=(j:ℝ≥0∞)^p from by simp [h,ht]] at hle
      exact (not_lt_of_ge hle) HH
    · obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt ht
      have H := le_iSup (fun j=>h j x) j
      simpa [h,min_eq_left hj.le] using! H
  · apply iSup_le
    intro j
    exact ENNReal.rpow_le_rpow (min_le_left _ _) hp.le

/-- The honest layer-cake inequality, using an upper bound on the full
distribution function. Unlike conversion to toReal it loses no infinite
output values. -/
theorem interpolation_distribution_moment {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (g : X→ℝ≥0∞) (hg : Measurable g) (h : ℝ→ℝ≥0∞) {p : ℝ} (hp : 0<p)
    (hTail : ∀ t : ℝ,0<t→μ {x|ENNReal.ofReal t<g x}≤h t) :
    (∫⁻ x,g x^p ∂μ)≤ENNReal.ofReal p*∫⁻ t in Ioi 0,h t*ENNReal.ofReal (t^(p-1)) := by
  rw [interpolation_trunc_moment μ g hg hp]
  apply iSup_le
  intro j
  let u (x : X) : ℝ := (min (g x) j).toReal
  have hu : Measurable u := (hg.min measurable_const).ennreal_toReal
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (f:=u) (Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)) hu.aemeasurable hp]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
  apply mul_le_mul_left
  apply (measure_mono (show {x|t<u x}⊆{x|ENNReal.ofReal t<g x} from ?_)).trans
  · exact hTail t ht
  intro x hx
  have H := (ENNReal.ofReal_lt_ofReal_iff (show 0<u x from ht.trans hx)).mpr hx
  change ENNReal.ofReal t<ENNReal.ofReal ((min (g x) j).toReal) at H
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _))] at H
  exact H.trans_le (min_le_left _ _)

/-- Marcinkiewicz tail integration at the exact adjustable split. The only
input is the two distribution inequalities (as supplied by weak(1,1),
strong(2,2), subadditivity and a genuine input truncation). -/
theorem interpolation_tail_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (F : X→ℝ) (hf : Measurable F) (hF : ∀ x,0≤F x)
    (g : Y→ℝ≥0∞) (hg : Measurable g)
    {p a A B : ℝ} (hp1 : 1<p) (hp2 : p<2) (ha : 0<a) (hA : 0≤A) (hB : 0≤B)
    (hTail : ∀ t : ℝ,0<t→ν {y|ENNReal.ofReal t<g y}≤
      ENNReal.ofReal (A/t)*(∫⁻ x, if a*t<F x then ENNReal.ofReal (F x) else 0 ∂μ)+
      ENNReal.ofReal (B^2/t^2)*(∫⁻ x, if F x≤a*t then ENNReal.ofReal (F x^2) else 0 ∂μ)) :
    (∫⁻ y,g y^p ∂ν)≤
      ENNReal.ofReal (p*(A*a^(1-p)/(p-1)+B^2*a^(2-p)/(2-p)))*
      ∫⁻ x,ENNReal.ofReal (F x^p) ∂μ := by
  have hp0 : 0<p := by linarith
  let L (t : ℝ) := ∫⁻ x,if a*t<F x then ENNReal.ofReal (F x) else 0 ∂μ
  let S (t : ℝ) := ∫⁻ x,if F x≤a*t then ENNReal.ofReal (F x^2) else 0 ∂μ
  let H (t : ℝ) := ENNReal.ofReal (A/t)*L t+ENNReal.ofReal (B^2/t^2)*S t
  refine (interpolation_distribution_moment ν g hg H hp0 hTail).trans ?_
  have hLe : Measurable L := by
    apply Measurable.lintegral_prod_right
    exact Measurable.ite (measurableSet_lt (measurable_const.mul measurable_fst) (hf.comp measurable_snd))
      (hf.comp measurable_snd).ennreal_ofReal measurable_const
  have hSe : Measurable S := by
    apply Measurable.lintegral_prod_right
    apply Measurable.ite
    · exact measurableSet_le (hf.comp measurable_snd) (measurable_const.mul measurable_fst)
    · fun_prop
    · exact measurable_const
  have hHigh (t : ℝ) (ht : 0<t) : ENNReal.ofReal (A/t)*L t*ENNReal.ofReal (t^(p-1))=
      ENNReal.ofReal A*(ENNReal.ofReal (t^(p-2))*L t) := by
    have H' : A/t*t^(p-1)=A*t^(p-2) := by
      rw [show p-2=(p-1)-1 by ring,Real.rpow_sub ht (p-1) 1,Real.rpow_one]
      ring
    calc
      _ = ENNReal.ofReal (A/t)*ENNReal.ofReal (t^(p-1))*L t := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (div_nonneg hA ht.le),H',ENNReal.ofReal_mul hA,mul_assoc]
  have hLow (t : ℝ) (ht : 0<t) : ENNReal.ofReal (B^2/t^2)*S t*ENNReal.ofReal (t^(p-1))=
      ENNReal.ofReal (B^2)*(ENNReal.ofReal (t^(p-3))*S t) := by
    have H' : B^2/t^2*t^(p-1)=B^2*t^(p-3) := by
      rw [show p-3=(p-1)-2 by ring,Real.rpow_sub ht (p-1) 2,Real.rpow_two]
      ring
    calc
      _ = ENNReal.ofReal (B^2/t^2)*ENNReal.ofReal (t^(p-1))*S t := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity),H',ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
  have he : (∫⁻ t in Ioi (0:ℝ),H t*ENNReal.ofReal (t^(p-1)))=
      ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal A*(ENNReal.ofReal (t^(p-2))*L t)+
        ENNReal.ofReal (B^2)*(ENNReal.ofReal (t^(p-3))*S t) := by
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    unfold H
    rw [add_mul,hHigh t ht,hLow t ht]
  rw [he,lintegral_add_left (by fun_prop),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold L S
  rw [interpolation_high_integral μ F hf hF hp1 ha,interpolation_low_integral μ F hf hF hp2 hp0 ha]
  have hP : 0≤a^(1-p)/(p-1) := div_nonneg (Real.rpow_nonneg ha.le _) (by linarith)
  have hS : 0≤a^(2-p)/(2-p) := div_nonneg (Real.rpow_nonneg ha.le _) (by linarith)
  rw [← mul_assoc,← ENNReal.ofReal_mul hA,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg B),
    ← add_mul,← ENNReal.ofReal_add (mul_nonneg hA hP) (mul_nonneg (sq_nonneg B) hS),
    ← mul_assoc,← ENNReal.ofReal_mul hp0.le]
  apply le_of_eq
  congr 2
  ring

lemma interpolation_balance {A B p : ℝ} (hA : 0<A) (hB : 0<B) :
    p*(A*(A/B^2)^(1-p)/(p-1)+B^2*(A/B^2)^(2-p)/(2-p))=
      (p*(1/(p-1)+1/(2-p)))*A^(2-p)*B^(2*p-2) := by
  have hAA : A*A^(1-p)=A^(2-p) := by
    calc
      _=A^(1:ℝ)*A^(1-p) := by rw [Real.rpow_one]
      _=_ := by rw [← Real.rpow_add hA]; congr 1; ring
  have h1 : (B^2)^(1-p)=(B^(2*p-2))⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]
    push_cast
    rw [show 2*(1-p)= -(2*p-2) by ring,Real.rpow_neg hB.le]
  have h2 : B^2/(B^2)^(2-p)=B^(2*p-2) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]
    push_cast
    rw [← Real.rpow_sub hB]
    congr 1
    ring
  rw [Real.div_rpow hA.le (sq_nonneg B),Real.div_rpow hA.le (sq_nonneg B),h1,div_inv_eq_mul,
    show A*(A^(1-p)*B^(2*p-2))=A*A^(1-p)*B^(2*p-2) by ring,hAA,
    show B^2*(A^(2-p)/(B^2)^(2-p))=A^(2-p)*(B^2/(B^2)^(2-p)) by ring,h2]
  ring

/-- A genuine optimized Marcinkiewicz inequality for the complete
extended-real outputs, with the precise weak/strong exponents. -/
theorem interpolation_tail_optimized {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (F : X→ℝ) (hf : Measurable F) (hF : ∀ x,0≤F x)
    (g : Y→ℝ≥0∞) (hg : Measurable g)
    {p A B : ℝ} (hp1 : 1<p) (hp2 : p<2) (hA : 0<A) (hB : 0<B)
    (hTail : ∀ t : ℝ,0<t→ν {y|ENNReal.ofReal t<g y}≤
      ENNReal.ofReal (A/t)*(∫⁻ x, if A/B^2*t<F x then ENNReal.ofReal (F x) else 0 ∂μ)+
      ENNReal.ofReal (B^2/t^2)*(∫⁻ x, if F x≤A/B^2*t then ENNReal.ofReal (F x^2) else 0 ∂μ)) :
    (∫⁻ y,g y^p ∂ν)^(1/p)≤
      ENNReal.ofReal ((p*(1/(p-1)+1/(2-p)))^(1/p)*A^(2/p-1)*B^(2-2/p))*
      (∫⁻ x,ENNReal.ofReal (F x^p) ∂μ)^(1/p) := by
  have hp : 0<p := by linarith
  have h := interpolation_tail_integral μ ν F hf hF g hg hp1 hp2 (div_pos hA (by positivity)) hA.le hB.le hTail
  rw [interpolation_balance hA hB] at h
  have HH := ENNReal.rpow_le_rpow h (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),ENNReal.ofReal_rpow_of_nonneg (by
    have H1 : 0<p-1 := by linarith
    have H2 : 0<2-p := by linarith
    positivity) (by positivity)] at HH
  refine HH.trans_eq ?_
  congr 2
  have H1 : 0<p-1 := by linarith
  have H2 : 0<2-p := by linarith
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hA.le,← Real.rpow_mul hB.le]
  congr 2 <;> field_simp [hp.ne'] <;> ring

end
end R411

end

/-! ## R411.ActualInterpolation -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3200000

def actualSplitHigh {n : ℕ} (f : DInput n) (b : ℝ) : DInput n :=
  {x|b<‖f x‖}.indicator f

def actualSplitLow {n : ℕ} (f : DInput n) (b : ℝ) : DInput n :=
  {x|‖f x‖≤b}.indicator f

lemma actualSplitHigh_measurable {n : ℕ} {f : DInput n} (hf : Measurable f) (b : ℝ) :
    Measurable (actualSplitHigh f b) := hf.indicator (measurableSet_lt measurable_const hf.norm)

lemma actualSplitLow_measurable {n : ℕ} {f : DInput n} (hf : Measurable f) (b : ℝ) :
    Measurable (actualSplitLow f b) := hf.indicator (measurableSet_le hf.norm measurable_const)

lemma actualSplit_add {n : ℕ} (f : DInput n) (b : ℝ) :
    actualSplitHigh f b + actualSplitLow f b=f := by
  funext x
  by_cases hx : b<‖f x‖ <;> simp [actualSplitHigh,actualSplitLow,Set.indicator,hx,not_lt.mp,not_le_of_gt]

lemma actualSplitHigh_L1 {n : ℕ} (f : DInput n) (b : ℝ) :
    actualInputLp 1 (actualSplitHigh f b)=∫⁻ x,if b<‖f x‖ then ENNReal.ofReal ‖f x‖ else 0 := by
  unfold actualInputLp actualOutputLp
  norm_num
  apply lintegral_congr
  intro x
  by_cases hx : b<‖f x‖ <;> simp [actualSplitHigh,Set.indicator,hx,ofReal_norm]

lemma actualSplitLow_L2_sq {n : ℕ} (f : DInput n) (b : ℝ) :
    (actualInputLp 2 (actualSplitLow f b))^2=
      ∫⁻ x,if ‖f x‖≤b then ENNReal.ofReal (‖f x‖^2) else 0 := by
  unfold actualInputLp actualOutputLp
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num
  apply lintegral_congr
  intro x
  by_cases hx : ‖f x‖≤b <;> simp [actualSplitLow,Set.indicator,hx,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

lemma actualInputLp_moment {n : ℕ} (f : DInput n) {p : ℝ} (hp : 0≤p) :
    actualInputLp p f=(∫⁻ x,ENNReal.ofReal (‖f x‖^p))^(1/p) := by
  unfold actualInputLp actualOutputLp
  simp_rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

lemma actualSplitHigh_L1_finite {n : ℕ} (f : DInput n) {p b : ℝ}
    (hp : 1<p) (hb : 0<b) (hfl : actualInputLp p f<⊤) : actualInputLp 1 (actualSplitHigh f b)<⊤ := by
  have hP : 0<p := by linarith
  rw [actualInputLp_moment f hP.le,ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hfl
  rw [actualSplitHigh_L1]
  refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (b^(1-p))*ENNReal.ofReal (‖f x‖^p)) ?_).trans_lt ?_
  · intro x
    dsimp only
    split_ifs with hx
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
      apply ENNReal.ofReal_le_ofReal
      have hx' : 0<‖f x‖ := hb.trans hx
      have H : ‖f x‖^(1-p)≤b^(1-p) :=
        Real.rpow_le_rpow_of_nonpos hb hx.le (by linarith)
      calc
        ‖f x‖=‖f x‖^(1-p)*‖f x‖^p := by rw [← Real.rpow_add hx',show 1-p+p=1 by ring,Real.rpow_one]
        _≤_ := mul_le_mul_of_nonneg_right H (by positivity)
    · exact zero_le
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfl

lemma actualSplitLow_L2_finite {n : ℕ} (f : DInput n) {p b : ℝ}
    (hp : 0<p) (hp2 : p<2) (hb : 0<b) (hfl : actualInputLp p f<⊤) : actualInputLp 2 (actualSplitLow f b)<⊤ := by
  have hP : 0<p := hp
  rw [actualInputLp_moment f hp.le,ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hfl
  have H : (actualInputLp 2 (actualSplitLow f b))^2<⊤ := by
    rw [actualSplitLow_L2_sq]
    refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (b^(2-p))*ENNReal.ofReal (‖f x‖^p)) ?_).trans_lt ?_
    · intro x
      dsimp only
      split_ifs with hx
      · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
        apply ENNReal.ofReal_le_ofReal
        rcases (norm_nonneg (f x)).eq_or_lt with h0|h0
        · rw [← h0,Real.zero_rpow hp.ne']
          simp
        · calc
            ‖f x‖^2=‖f x‖^(2-p)*‖f x‖^p := by
              rw [← Real.rpow_add h0,show 2-p+p=2 by ring,Real.rpow_two]
            _≤_ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)) (by positivity)
      · exact zero_le
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfl
  rw [← ENNReal.rpow_natCast] at H
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0<((2:ℕ):ℝ))).mp H

/-- Chebyshev directly for the all-radius/enorm output, without changing
infinite values into real zeros. -/
lemma actualOutputLp_two_level_bound {n : ℕ} (g : DVec n→ℝ≥0∞) (hg : AEMeasurable g volume)
    {t : ℝ} (ht : 0<t) :
    volume {x|ENNReal.ofReal t<g x}≤(actualOutputLp 2 g)^2/ENNReal.ofReal (t^2) := by
  have H := meas_ge_le_lintegral_div (hg.pow_const (2:ℕ))
    (ε:=ENNReal.ofReal (t^2)) (by positivity) ENNReal.ofReal_ne_top
  refine (measure_mono (show {x|ENNReal.ofReal t<g x}⊆{x|ENNReal.ofReal (t^2)≤g x^2} from ?_)).trans ?_
  · intro x hx
    rw [ENNReal.ofReal_pow ht.le]
    change ENNReal.ofReal t<g x at hx
    exact pow_le_pow_left hx.le 2
  · unfold actualOutputLp
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
    simpa only [ENNReal.rpow_natCast] using! H

lemma actualOutputLp_two_level_from_norm {n : ℕ} (g : DVec n→ℝ≥0∞) (hg : AEMeasurable g volume)
    {t B : ℝ} (ht : 0<t) (hB : 0≤B) (I : ℝ≥0∞)
    (h : actualOutputLp 2 g≤ENNReal.ofReal B*I) :
    volume {x|ENNReal.ofReal (t/2)<g x}≤ENNReal.ofReal ((2*B)^2/t^2)*I^2 := by
  refine (actualOutputLp_two_level_bound g hg (show 0<t/2 by positivity)).trans ?_
  have h' := pow_le_pow_left h 2
  refine (ENNReal.div_le_div_right h' _).trans_eq ?_
  rw [mul_pow,← ENNReal.ofReal_pow hB]
  calc
    _ = (ENNReal.ofReal (B^2)/ENNReal.ofReal ((t/2)^2))*I^2 := by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 2; ring

lemma actualWeakL1_level_from_norm {n : ℕ} (g : DVec n→ℝ≥0∞) {t A : ℝ} (ht : 0<t)
    (I : ℝ≥0∞) (hA : 0≤A) (h : actualWeakL1 g≤ENNReal.ofReal A*I) :
    volume {x|ENNReal.ofReal (t/2)<g x}≤ENNReal.ofReal (2*A/t)*I := by
  have H := (le_iSup (fun a : {a : ℝ//0<a}=>ENNReal.ofReal a.val*volume {x|ENNReal.ofReal a.val<g x})
      ⟨t/2,by positivity⟩).trans h
  have H' : volume {x|ENNReal.ofReal (t/2)<g x}≤(ENNReal.ofReal A*I)/ENNReal.ofReal (t/2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using! H)
  refine H'.trans_eq ?_
  calc
    _ = (ENNReal.ofReal A/ENNReal.ofReal (t/2))*I := by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 2; ring

lemma actualSplit_tail_union {n : ℕ} {g u v : DVec n→ℝ≥0∞} (h : g≤ᵐ[volume] fun x=>u x+v x)
    {t : ℝ} (ht : 0<t) :
    volume {x|ENNReal.ofReal t<g x}≤volume {x|ENNReal.ofReal (t/2)<u x}+volume {x|ENNReal.ofReal (t/2)<v x} := by
  refine (measure_mono_ae (t:={x|ENNReal.ofReal (t/2)<u x}∪{x|ENNReal.ofReal (t/2)<v x}) ?_).trans (measure_union_le _ _)
  filter_upwards [h] with x hx hx'
  change ENNReal.ofReal t<g x at hx'
  by_contra! H
  have hu : u x≤ENNReal.ofReal (t/2) := le_of_not_gt (fun hh=>H (Or.inl hh))
  have hv : v x≤ENNReal.ofReal (t/2) := le_of_not_gt (fun hh=>H (Or.inr hh))
  have H' := hx.trans (add_le_add hu hv)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),show t/2+t/2=t by ring] at H'
  exact not_lt_of_ge H' hx'

/-- Genuine complex-input interpolation, allowing a.e.-measurable
outputs and a.e. subadditivity for the admissible high/low decomposition.
No assumed Lp operator bound enters the proof. -/
theorem actualOperator_interpolation {n : ℕ} (T : DInput n→DVec n→ℝ≥0∞)
    {p A B : ℝ} (hp1 : 1<p) (hp2 : p<2) (hA : 0<A) (hB : 0<B)
    (hMeas : ∀ f : DInput n,Measurable f→∀ r : ℝ, 1 ≤ r → r ≤ 2 → actualInputLp r f < ⊤ → AEMeasurable (T f) volume)
    (hWeak : ∀ f : DInput n,Measurable f→actualInputLp 1 f<⊤→actualWeakL1 (T f)≤ENNReal.ofReal A*actualInputLp 1 f)
    (hStrong : ∀ f : DInput n,Measurable f→actualInputLp 2 f<⊤→actualOutputLp 2 (T f)≤ENNReal.ofReal B*actualInputLp 2 f)
    (hSub : ∀ f : DInput n,Measurable f→actualInputLp p f<⊤→∀ b : ℝ,0<b→
      T f≤ᵐ[volume] fun x=>T (actualSplitHigh f b) x+T (actualSplitLow f b) x)
    (f : DInput n) (hf : Measurable f) (hfl : actualInputLp p f<⊤) :
    actualOutputLp p (T f)≤
      ENNReal.ofReal ((p*(1/(p-1)+1/(2-p)))^(1/p)*(2*A)^(2/p-1)*(2*B)^(2-2/p))*actualInputLp p f := by
  have hp0 : 0<p := by linarith
  let F (x : DVec n) := ‖f x‖
  have hg := hMeas f hf p hp1.le hp2.le hfl
  let g := hg.mk (T f)
  have he := hg.ae_eq_mk
  have hM : Measurable g := hg.measurable_mk
  have hTail (t : ℝ) (ht : 0<t) : volume {x|ENNReal.ofReal t<g x}≤
      ENNReal.ofReal ((2*A)/t)*(∫⁻ x, if (2*A)/(2*B)^2*t<F x then ENNReal.ofReal (F x) else 0)+
      ENNReal.ofReal ((2*B)^2/t^2)*(∫⁻ x, if F x≤(2*A)/(2*B)^2*t then ENNReal.ofReal (F x^2) else 0) := by
    let b := (2*A)/(2*B)^2*t
    have hb : 0<b := by positivity
    let u := actualSplitHigh f b
    let v := actualSplitLow f b
    have hu := actualSplitHigh_measurable hf b
    have hv := actualSplitLow_measurable hf b
    have hU := actualSplitHigh_L1_finite f hp1 hb hfl
    have hV := actualSplitLow_L2_finite f hp0 hp2 hb hfl
    have H1 := actualWeakL1_level_from_norm (T u) ht _ hA.le (hWeak u hu hU)
    have H2 := actualOutputLp_two_level_from_norm (T v) (hMeas v hv 2 (by norm_num) le_rfl hV)
      ht hB.le _ (hStrong v hv hV)
    rw [← measure_congr (show {x|ENNReal.ofReal t<T f x}=ᵐ[volume]{x|ENNReal.ofReal t<g x} from by
      filter_upwards [he] with x h
      change (ENNReal.ofReal t<T f x) ↔ (ENNReal.ofReal t<g x)
      rw [h])]
    refine ((actualSplit_tail_union (hSub f hf hfl b hb) ht).trans (add_le_add H1 H2)).trans_eq ?_
    unfold u v b F
    rw [actualSplitHigh_L1,actualSplitLow_L2_sq]
  have H := interpolation_tail_optimized volume volume F hf.norm (fun _=>norm_nonneg _) g hM hp1 hp2
    (by positivity : 0<2*A) (by positivity : 0<2*B) hTail
  unfold actualOutputLp
  have hh : (fun x=>T f x^p)=ᵐ[volume] (fun x=>g x^p) := by
    filter_upwards [he] with x hx
    exact congrArg (fun z : ℝ≥0∞=>z^p) hx
  rw [lintegral_congr_ae hh,actualInputLp_moment f hp0.le]
  exact H

lemma actualLineMax_add_le {n : ℕ} (v : DVec n) {f g : DInput n} (hf : Measurable f) (hg : Measurable g)
    (x : DVec n) : actualLineMax v (f+g) x≤actualLineMax v f x+actualLineMax v g x := by
  apply iSup_le
  intro r
  have H := lintegral_mono (μ:=(volume:Measure ℝ).restrict (Icc (-r.val) r.val))
    (fun t=>enorm_add_le (f (x-t•v)) (g (x-t•v)))
  have hM : Measurable (fun t : ℝ=>‖f (x-t•v)‖ₑ) := hf.enorm.comp (by fun_prop)
  rw [lintegral_add_left hM] at H
  unfold actualLineAverage
  refine (mul_le_mul_right H _).trans ?_
  rw [mul_add]
  exact add_le_add (le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage v r.val f x) r)
    (le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage v r.val g x) r)

lemma actualFinitePositive_add_le {n : ℕ} (V : Finset (DVec n)) {f g : DInput n}
     (hf : Measurable f) (hg : Measurable g) (x : DVec n) :
     actualFiniteMax DirectionalKind.positive V (f+g) x≤
       actualFiniteMax DirectionalKind.positive V f x+actualFiniteMax DirectionalKind.positive V g x := by
  apply iSup_le
  intro v
  exact (actualLineMax_add_le v.val hf hg x).trans (add_le_add
    (le_iSup (fun v : {v//v∈V}=>actualLineMax v.val f x) v)
    (le_iSup (fun v : {v//v∈V}=>actualLineMax v.val g x) v))

lemma actualFinitePositive_measurable {n : ℕ} (V : Finset (DVec n)) {f : DInput n} (hf : Measurable f) :
    Measurable (actualFiniteMax DirectionalKind.positive V f) :=
  Measurable.iSup (fun v=>actualLineMax_measurable v.val hf)

lemma actualInterpolation_Npower {n : ℕ} (hn : 3≤n) {p N Cw Cs : ℝ}
    (hp1 : 1<p) (hp2 : p<2) (hN : 0<N) (hCw : 0<Cw) (hCs : 0<Cs) :
    (p*(1/(p-1)+1/(2-p)))^(1/p)*(2*(Cw*N))^(2/p-1)*(2*(Cs*N^(an n)))^(2-2/p)=
      ((p*(1/(p-1)+1/(2-p)))^(1/p)*(2*Cw)^(2/p-1)*(2*Cs)^(2-2/p))*N^(en n p) := by
  rw [show 2*(Cw*N)=2*Cw*N by ring,show 2*(Cs*N^(an n))=2*Cs*N^(an n) by ring,
    Real.mul_rpow (x:=2*Cw) (y:=N) (by positivity) hN.le,
    Real.mul_rpow (x:=2*Cs) (y:=N^(an n)) (by positivity) (by positivity),
    ← Real.rpow_mul hN.le]
  have H : N^(2/p-1)*N^(an n*(2-2/p))=N^(en n p) := by
    rw [← Real.rpow_add hN]
    congr 1
    have hh := marcinkiewicz_exponent (show 2≤n by omega) (show 0<p by linarith)
    dsimp only at hh
    linarith
  rw [← H]
  ring

/-- Full original positive strong upper, all real p in (1,2], from
only the sharp L² part. The actual weak endpoint and the complete
Marcinkiewicz interpolation are proved, not imported assumptions. -/
theorem paper_positive_all_p_upper_from_L2 (hL2 : PaperLineL2Upper) :
    ∀ n : ℕ,3≤n→∀ p : ℝ,1<p→p≤2→∃ C : ℝ,0<C ∧ ∀ N : ℕ,1≤N→
    ∀ V : Finset (DVec n),AdmissibleDirections V N→∀ f : DInput n,Measurable f→actualInputLp p f<⊤→
      actualOutputLp p (actualFiniteMax DirectionalKind.positive V f)≤
        ENNReal.ofReal (C*(N:ℝ)^(en n p))*actualInputLp p f := by
  intro n hn p hp hp2
  obtain ⟨Cs,hCs,hStrong⟩ := hL2 n hn
  rcases hp2.eq_or_lt with rfl|hp2
  · exact ⟨Cs,hCs,by intro N hN V hV f hf hfl; rw [en_two]; exact hStrong N hN V hV f hf hfl _⟩
  let C := (p*(1/(p-1)+1/(2-p)))^(1/p)*(20:ℝ)^(2/p-1)*(2*Cs)^(2-2/p)
  have h1 : 0<p-1 := by linarith
  have h2 : 0<2-p := by linarith
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N hN V hV f hf hfl
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let T := actualFiniteMax DirectionalKind.positive V
  have H := actualOperator_interpolation T hp hp2 (A:=10*N) (B:=Cs*(N:ℝ)^(an n))
    (by positivity) (by positivity)
    (fun g hg r hr hr' hgl=>(actualFinitePositive_measurable V hg).aemeasurable)
    (fun g hg hgl=>paper_line_positive_weak_upper n N V hV g hg)
    (fun g hg hgl=>hStrong N hN V hV g hg hgl DirectionalKind.positive)
    (fun g hg hgl b hb=>Eventually.of_forall (fun x=>by
      have HH := actualFinitePositive_add_le V (actualSplitHigh_measurable hg b) (actualSplitLow_measurable hg b) x
      rw [actualSplit_add g b] at HH
      exact HH))
    f hf hfl
  rw [actualInterpolation_Npower hn hp hp2 hN' (by norm_num : 0<(10:ℝ)) hCs] at H
  simpa [C,T,show (2:ℝ)*10=20 by norm_num] using! H

end
end R411

end

/-! ## R411.AllLpHilbertTrunc -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma lineFiber_slab_bound_nonnegative {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ)
    (g : DVec n→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in lineSlab v R, ∫⁻ t : ℝ,g (x-t•v)) ≤
    ENNReal.ofReal (2*R/‖v‖^2)*(∫⁻ y,g y) := by
  classical
  let S := lineSlab v R
  have hS : MeasurableSet S := lineSlab_measurable v R
  rw [show (∫⁻ x in S,∫⁻ t : ℝ, g (x-t•v)) = ∫⁻ t : ℝ,∫⁻ x in S,g (x-t•v) from
    (lintegral_lintegral_swap (by exact (hg.comp (by fun_prop : Measurable (fun z : DVec n×ℝ=>z.1-z.2•v))).aemeasurable))]
  have ht (t : ℝ) : (∫⁻ x in S,g (x-t•v))=∫⁻ y, (fun x=>S.indicator (fun x=>g (x-t•v)) x) (y+t•v) := by
    rw [← lintegral_indicator hS,lintegral_add_right_eq_self]
  simp_rw [ht]
  have H : (fun t : ℝ=>∫⁻ y,(fun x=>S.indicator (fun x=>g (x-t•v)) x) (y+t•v)) =
      fun t=>∫⁻ y,(fun z : DVec n×ℝ=> if z.1+z.2•v∈S then g z.1 else 0) (y,t) := by
    funext t
    apply lintegral_congr
    intro y
    by_cases h : y+t•v∈S
    · simp [indicator_of_mem h,h]
    · simp [indicator_of_notMem h,h]
  have hm : Measurable (fun z : DVec n×ℝ=> if z.1+z.2•v∈S then g z.1 else 0) :=
    (hg.comp measurable_fst).piecewise (hS.preimage (by fun_prop)) measurable_const
  rw [H,lintegral_lintegral_swap (f:=fun (t : ℝ) (y : DVec n)=>if y+t•v∈S then g y else 0) (hm.comp measurable_swap).aemeasurable]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (2*R/‖v‖^2)*g y := by
      apply lintegral_mono
      intro y
      let A : Set ℝ := {t | y+t•v∈S}
      have hA : MeasurableSet A := hS.preimage (by fun_prop)
      have HE : (fun t : ℝ=>if y+t•v∈S then g y else 0)=A.indicator (fun _=>g y) := by
        funext t; rfl
      change (∫⁻ t : ℝ, if y+t•v∈S then g y else 0)≤ENNReal.ofReal (2*R/‖v‖^2)*g y
      rw [HE,lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
      exact mul_le_mul_left (lineSlab_time_measure v hv R y) _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- True nonzero-direction Fubini for an arbitrary finite nonnegative
input moment, not just L². -/
theorem lineFiber_mass_finite_ae {n : ℕ} (v : DVec n) (hv : v≠0)
    (g : DVec n→ℝ≥0∞) (hg : Measurable g) (hG : (∫⁻ y,g y)<⊤) :
    ∀ᵐ x : DVec n ∂volume,(∫⁻ t : ℝ,g (x-t•v))<⊤ := by
  let F : DVec n→ℝ≥0∞ := fun x=>∫⁻ t : ℝ,g (x-t•v)
  have hF : Measurable F := (hg.comp (by fun_prop : Measurable (fun z : DVec n×ℝ=>z.1-z.2•v))).lintegral_prod_right'
  have hR (j : ℕ) : ∀ᵐ x ∂volume, x∈lineSlab v (j:ℝ) → F x<⊤ := by
    apply (ae_restrict_iff' (lineSlab_measurable v _)).mp
    apply ae_lt_top hF
    exact ((lineFiber_slab_bound_nonnegative v hv (j:ℝ) g hg).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG)).ne
  filter_upwards [ae_all_iff.mpr hR] with x hx
  obtain ⟨j,hj⟩ := exists_nat_ge (|inner ℝ x v|)
  exact hx j hj

lemma lineFiber_integrable_ae {n : ℕ} (v : DVec n) (hv : v≠0) {f : DInput n}
    (hf : Measurable f) (hL : actualInputLp 1 f<⊤) :
    ∀ᵐ x : DVec n ∂volume, Integrable (fun t : ℝ=>f (x-t•v)) := by
  unfold actualInputLp actualOutputLp at hL
  norm_num at hL
  filter_upwards [lineFiber_mass_finite_ae v hv (fun y=>‖f y‖ₑ) hf.enorm hL] with x hx
  exact ⟨(hf.comp (by fun_prop)).aestronglyMeasurable,hx⟩

lemma sharpTailKernel_uniform_bound (r : ℝ) (hr : 0<r) (t : ℝ) :
    ‖sharpTailKernel r t‖≤(Real.pi*r)⁻¹ := by
  by_cases h : t∈symmetricTail r
  · rw [sharpTailKernel,indicator_of_mem h,norm_mul,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos,show (Real.pi*r)⁻¹=Real.pi⁻¹*r⁻¹ by field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ hr h.le
  · rw [sharpTailKernel,indicator_of_notMem h,norm_zero]
    positivity

/-- At a true line fiber every positive real sharp tail is Bochner
integrable, so totalized integrals cannot mask a divergent integral. -/
def ActualAllTails {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : Prop :=
  ∀ r : ℝ,0<r→Integrable (fun t : ℝ=> sharpTailKernel r t*f (x-t•v))

lemma actualAllTails_of_L1_fiber {n : ℕ} (v : DVec n) {f : DInput n} (x : DVec n)
    (h : Integrable (fun t : ℝ=>f (x-t•v))) : ActualAllTails v f x := by
  intro r hr
  exact h.bdd_mul (sharpTailKernel_measurable r).aestronglyMeasurable (ae_of_all _ (sharpTailKernel_uniform_bound r hr))

lemma actualAllTails_of_L2_fiber {n : ℕ} (v : DVec n) {f : DInput n} (x : DVec n)
    (h : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) : ActualAllTails v f x := by
  intro r hr
  exact (sharpTailKernel_memLp r hr).integrable_mul h

lemma actualAllTails_add {n : ℕ} (v : DVec n) {f g : DInput n} (x : DVec n)
    (hF : ActualAllTails v f x) (hG : ActualAllTails v g x) : ActualAllTails v (f+g) x := by
  intro r hr
  simpa only [Pi.add_apply,mul_add] using! (hF r hr).add (hG r hr)

theorem actualAllTails_ae_all_p {n : ℕ} (v : DVec n) (hv : v≠0) {f : DInput n}
    (hf : Measurable f) {p : ℝ} (hp : 1≤p) (hp2 : p≤2) (hL : actualInputLp p f<⊤) :
    ∀ᵐ x : DVec n ∂volume,ActualAllTails v f x := by
  rcases hp.eq_or_lt with rfl|hp
  · filter_upwards [lineFiber_integrable_ae v hv hf hL] with x hx
    exact actualAllTails_of_L1_fiber v x hx
  rcases hp2.eq_or_lt with rfl|hp2
  · have hL' : MemLp f 2 volume := memLp_two_of_actualInput hf hL
    filter_upwards [lineFiber_memLp_ae v hv hf hL'] with x hx
    exact actualAllTails_of_L2_fiber v x hx
  let u := actualSplitHigh f 1
  let w := actualSplitLow f 1
  have hu : actualInputLp 1 u<⊤ := actualSplitHigh_L1_finite f hp zero_lt_one hL
  have hw : actualInputLp 2 w<⊤ := actualSplitLow_L2_finite f (by linarith) hp2 zero_lt_one hL
  have hmw : Measurable w := actualSplitLow_measurable hf _
  have hw' : MemLp w 2 volume := memLp_two_of_actualInput hmw hw
  filter_upwards [lineFiber_integrable_ae v hv (actualSplitHigh_measurable hf 1) hu,
    lineFiber_memLp_ae v hv hmw hw'] with x hx hy
  have H := actualAllTails_add v x (actualAllTails_of_L1_fiber v x hx) (actualAllTails_of_L2_fiber v x hy)
  change ActualAllTails v (actualSplitHigh f 1+actualSplitLow f 1) x at H
  rw [actualSplit_add] at H
  exact H

/-- Actual all-real-radius sharp tail is continuous at every positive r
under the weaker all-tail integrability, including all 1<=p<=2. -/
lemma actualHilbertTrunc_continuous_radius_all_tails {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n) (hx : ActualAllTails v f x)
    (r : ℝ) (hr : 0<r) : ContinuousAt (fun R=>actualHilbertTrunc v R f x) r := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv]
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖sharpTailKernel (r/2) t*f (x-t•v)‖)
  · filter_upwards with R
    exact ((sharpTailKernel_measurable R).mul (hf.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show r/2<r by linarith)] with R hR
    filter_upwards with t
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (sharpTailKernel_norm_antitone _ _ _ hR.le) (norm_nonneg _)
  · exact (hx (r/2) (by positivity)).norm
  · filter_upwards [ae_abs_ne r hr.le] with t ht
    exact (sharpTailKernel_continuous_radius r t ht).mul continuousAt_const

lemma actualHilbertMaxTrunc_eq_ratSup_all_tails {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : ActualAllTails v f x) :
    actualHilbertMaxTrunc v f x=
      ⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ := by
  let B := ⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ
  apply le_antisymm
  · apply iSup_le
    intro r
    by_contra! hbad
    have hc := continuous_enorm.continuousAt.comp (actualHilbertTrunc_continuous_radius_all_tails v hf x hx r.val r.property)
    have hU : ∀ᶠ R in nhds (r.val), B<‖actualHilbertTrunc v R f x‖ₑ :=
      hc.eventually (Ioi_mem_nhds hbad)
    have hV := hU.and (Ioi_mem_nhds r.property)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt r.val hδ
    have hh := hball (show (q:ℝ)∈Metric.ball r.val δ by simpa [Metric.mem_ball,dist_comm] using! hq)
    have hq' : 0<q := by exact_mod_cast hh.2
    exact not_lt_of_ge (le_iSup (fun q : {q : ℚ //0<q}=>‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ) ⟨q,hq'⟩) hh.1
  · apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ //0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ)
      ⟨(q.val:ℝ), by exact_mod_cast q.property⟩


theorem actualHilbertMaxTrunc_aemeasurable_all_p {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) {p : ℝ} (hp : 1≤p) (hp2 : p≤2) (hL : actualInputLp p f<⊤) :
    AEMeasurable (actualHilbertMaxTrunc v f) volume := by
  have HM : Measurable (fun x : DVec n=>⨆ q : {q : ℚ//0<q},‖actualHilbertTrunc v q.val f x‖ₑ) :=
    Measurable.iSup (fun q=>(actualHilbertTrunc_measurable v q.val hf).enorm)
  apply HM.aemeasurable.congr
  filter_upwards [actualAllTails_ae_all_p v hv hf hp hp2 hL] with x hx
  exact (actualHilbertMaxTrunc_eq_ratSup_all_tails v hf x hx).symm

lemma actualHilbertTrunc_add_all_tails {n : ℕ} (v : DVec n) {f g : DInput n} (x : DVec n)
    (hF : ActualAllTails v f x) (hG : ActualAllTails v g x) {r : ℝ} (hr : 0<r) :
    actualHilbertTrunc v r (f+g) x=actualHilbertTrunc v r f x+actualHilbertTrunc v r g x := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv,Pi.add_apply,mul_add]
  exact integral_add (hF r hr) (hG r hr)

lemma actualHilbertTrunc_sub_all_tails {n : ℕ} (v : DVec n) {f g : DInput n} (x : DVec n)
    (hF : ActualAllTails v f x) (hG : ActualAllTails v g x) {r : ℝ} (hr : 0<r) :
    actualHilbertTrunc v r (f-g) x=actualHilbertTrunc v r f x-actualHilbertTrunc v r g x := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv,Pi.sub_apply,mul_sub]
  exact integral_sub (hF r hr) (hG r hr)

lemma actualHilbertMaxTrunc_add_all_tails {n : ℕ} (v : DVec n) {f g : DInput n} (x : DVec n)
    (hF : ActualAllTails v f x) (hG : ActualAllTails v g x) :
    actualHilbertMaxTrunc v (f+g) x≤actualHilbertMaxTrunc v f x+actualHilbertMaxTrunc v g x := by
  apply iSup_le
  intro r
  rw [actualHilbertTrunc_add_all_tails v x hF hG r.property]
  exact (enorm_add_le _ _).trans (add_le_add
    (le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ) r)
    (le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val g x‖ₑ) r))

theorem actualFiniteHilbertStar_split_ae {n : ℕ} (V : Finset (DVec n)) (hV : ∀ v∈V,v≠0)
    {f : DInput n} (hf : Measurable f) {p b : ℝ} (hp : 1<p) (hp2 : p<2) (hb : 0<b)
    (hL : actualInputLp p f<⊤) :
    actualFiniteMax DirectionalKind.HilbertStar V f≤ᵐ[volume] fun x=>
      actualFiniteMax DirectionalKind.HilbertStar V (actualSplitHigh f b) x+
        actualFiniteMax DirectionalKind.HilbertStar V (actualSplitLow f b) x := by
  let u := actualSplitHigh f b
  let w := actualSplitLow f b
  have hu := actualSplitHigh_L1_finite f hp hb hL
  have hw := actualSplitLow_L2_finite f (by linarith) hp2 hb hL
  filter_upwards [ae_all_iff.mpr (fun v : {v//v∈V}=>actualAllTails_ae_all_p v.val (hV v.val v.property)
    (actualSplitHigh_measurable hf b) (p:=1) le_rfl (by norm_num) hu),
    ae_all_iff.mpr (fun v : {v//v∈V}=>actualAllTails_ae_all_p v.val (hV v.val v.property)
    (actualSplitLow_measurable hf b) (p:=2) (by norm_num) le_rfl hw)] with x hx hy
  apply iSup_le
  intro v
  have H := actualHilbertMaxTrunc_add_all_tails v.val x (hx v) (hy v)
  rw [actualSplit_add] at H
  exact H.trans (add_le_add
    (le_iSup (fun v : {v//v∈V}=>actualHilbertMaxTrunc v.val u x) v)
    (le_iSup (fun v : {v//v∈V}=>actualHilbertMaxTrunc v.val w x) v))

lemma actualFiniteHilbertStar_aemeasurable_all_p {n : ℕ} (V : Finset (DVec n)) (hV : ∀ v∈V,v≠0)
    {f : DInput n} (hf : Measurable f) {p : ℝ} (hp : 1≤p) (hp2 : p≤2) (hL : actualInputLp p f<⊤) :
    AEMeasurable (actualFiniteMax DirectionalKind.HilbertStar V f) volume :=
  AEMeasurable.iSup (fun v=>actualHilbertMaxTrunc_aemeasurable_all_p v.val (hV v.val v.property) hf hp hp2 hL)

lemma lineSlab_time_measure_exact {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ) (y : DVec n) :
    (volume:Measure ℝ) {t | y+t•v∈lineSlab v R}=ENNReal.ofReal (2*R/‖v‖^2) := by
  have hQ : 0<‖v‖^2 := by positivity
  have H : {t : ℝ | y+t•v∈lineSlab v R} =
      Icc ((-R-inner ℝ y v)/‖v‖^2) ((R-inner ℝ y v)/‖v‖^2) := by
    ext t
    simp only [mem_setOf_eq,lineSlab,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,abs_le,mem_Icc,
      div_le_iff₀ hQ,le_div_iff₀ hQ]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [H,Real.volume_Icc]
  congr 1
  ring

lemma lineFiber_slab_mass_exact {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ)
    (g : DVec n→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in lineSlab v R, ∫⁻ t : ℝ,g (x-t•v)) =
    ENNReal.ofReal (2*R/‖v‖^2)*(∫⁻ y,g y) := by
  classical
  let S := lineSlab v R
  have hS : MeasurableSet S := lineSlab_measurable v R
  rw [show (∫⁻ x in S,∫⁻ t : ℝ, g (x-t•v)) = ∫⁻ t : ℝ,∫⁻ x in S,g (x-t•v) from
    (lintegral_lintegral_swap (by exact (hg.comp (by fun_prop : Measurable (fun z : DVec n×ℝ=>z.1-z.2•v))).aemeasurable))]
  have ht (t : ℝ) : (∫⁻ x in S,g (x-t•v))=∫⁻ y, (fun x=>S.indicator (fun x=>g (x-t•v)) x) (y+t•v) := by
    rw [← lintegral_indicator hS,lintegral_add_right_eq_self]
  simp_rw [ht]
  have H : (fun t : ℝ=>∫⁻ y,(fun x=>S.indicator (fun x=>g (x-t•v)) x) (y+t•v)) =
      fun t=>∫⁻ y,(fun z : DVec n×ℝ=> if z.1+z.2•v∈S then g z.1 else 0) (y,t) := by
    funext t
    apply lintegral_congr
    intro y
    by_cases h : y+t•v∈S
    · simp [indicator_of_mem h,h]
    · simp [indicator_of_notMem h,h]
  have hm : Measurable (fun z : DVec n×ℝ=> if z.1+z.2•v∈S then g z.1 else 0) :=
    (hg.comp measurable_fst).piecewise (hS.preimage (by fun_prop)) measurable_const
  rw [H,lintegral_lintegral_swap (f:=fun (t : ℝ) (y : DVec n)=>if y+t•v∈S then g y else 0) (hm.comp measurable_swap).aemeasurable]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (2*R/‖v‖^2)*g y := by
      apply lintegral_congr
      intro y
      let A : Set ℝ := {t | y+t•v∈S}
      have hA : MeasurableSet A := hS.preimage (by fun_prop)
      have HE : (fun t : ℝ=>if y+t•v∈S then g y else 0)=A.indicator (fun _=>g y) := by
        funext t; rfl
      change (∫⁻ t : ℝ, if y+t•v∈S then g y else 0)=ENNReal.ofReal (2*R/‖v‖^2)*g y
      rw [HE,lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
      rw [lineSlab_time_measure_exact v hv R y]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top


/-- Classical scalar real-line sharp truncated Hilbert transform, with
the exact 1/π normalization. -/
def scalarHilbertStar (f : ℝ→ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ//0<r}, ‖(∫ t : ℝ,sharpTailKernel r.val t*f (x-t))‖ₑ

/-- Explicit named external real-line weak (1,1) theorem. No hidden
multidirectional or dimensional estimate is assumed. -/
def ScalarHilbertWeakOne : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ f : ℝ→ℂ,Measurable f→Integrable f→∀ a : ℝ,0<a→
    ENNReal.ofReal a*volume {x|ENNReal.ofReal a< scalarHilbertStar f x}≤
      ENNReal.ofReal C*∫⁻ x,‖f x‖ₑ

lemma scalarHilbertStar_line_eq {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) (s : ℝ) :
    scalarHilbertStar (fun u : ℝ=>f (x+u•v)) s=actualHilbertMaxTrunc v f (x+s•v) := by
  unfold scalarHilbertStar actualHilbertMaxTrunc
  congr 1
  funext r
  rw [actualHilbertTrunc_eq_conv,actualLineConv]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [sub_smul,← add_sub_assoc]

/-- Fubini transfers the scalar maximal-truncation weak endpoint to each
actual arbitrary Euclidean direction. The slab factor cancels exactly,
so there is no dependence on n, |v|, or an omitted radius. -/
theorem actualHilbertStar_weak1_from_scalar (hW : ScalarHilbertWeakOne) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,∀ v : DVec n,v≠0→∀ f : DInput n,Measurable f→actualInputLp 1 f<⊤→
      ∀ a : ℝ,0<a→ENNReal.ofReal a*volume {x|ENNReal.ofReal a<actualHilbertMaxTrunc v f x}≤
        ENNReal.ofReal C*∫⁻ x,‖f x‖ₑ := by
  obtain ⟨C,hC,hScalar⟩ := hW
  refine ⟨C,hC,?_⟩
  intro n v hv f hf hL a ha
  let g (x : DVec n) := ⨆ q : {q : ℚ//0<q},‖actualHilbertTrunc v q.val f x‖ₑ
  have hg : Measurable g := Measurable.iSup (fun q=>(actualHilbertTrunc_measurable v q.val hf).enorm)
  have hle (x : DVec n) : g x≤actualHilbertMaxTrunc v f x := by
    apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ) ⟨(q.val:ℝ),by exact_mod_cast q.property⟩
  have he : g=ᵐ[volume]actualHilbertMaxTrunc v f := by
    filter_upwards [actualAllTails_ae_all_p v hv hf (p:=1) le_rfl (by norm_num) hL] with x hx
    exact (actualHilbertMaxTrunc_eq_ratSup_all_tails v hf x hx).symm
  let E := {x | ENNReal.ofReal a<g x}
  let G : DVec n→ℝ≥0∞ := E.indicator (fun _=>1)
  have hE : MeasurableSet E := measurableSet_lt measurable_const hg
  have hG : Measurable G := measurable_const.indicator hE
  have hPoint : ∀ᵐ x : DVec n ∂volume,
      ENNReal.ofReal a*(∫⁻ t : ℝ,G (x-t•v))≤ENNReal.ofReal C*(∫⁻ t : ℝ,‖f (x-t•v)‖ₑ) := by
    filter_upwards [lineFiber_integrable_ae v hv hf hL] with x hx
    let F (s : ℝ) := f (x+s•v)
    have hF : Measurable F := hf.comp (by fun_prop)
    have hInt : Integrable F := by
      have H := hx.comp_neg
      simpa [F,neg_smul,sub_eq_add_neg] using! H
    have h0 := hScalar F hF hInt a ha
    have h1 : (∫⁻ t : ℝ,G (x-t•v))=∫⁻ t : ℝ,G (x+t•v) := by
      have H := (Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp_emb measurableEmbedding_neg (fun t : ℝ=>G (x+t•v))
      simpa [neg_smul,sub_eq_add_neg] using! H
    have h2 : (∫⁻ t : ℝ,‖f (x-t•v)‖ₑ)=∫⁻ t : ℝ,‖F t‖ₑ := by
      have H := (Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp_emb measurableEmbedding_neg (fun t : ℝ=>‖F t‖ₑ)
      simpa [F,neg_smul,sub_eq_add_neg] using! H
    rw [h1,h2]
    refine (mul_le_mul_right (show (∫⁻ t : ℝ,G (x+t•v))≤volume {t|ENNReal.ofReal a< scalarHilbertStar F t} from ?_) _).trans h0
    let A := {t : ℝ|x+t•v∈E}
    have hA : MeasurableSet A := hE.preimage (by fun_prop)
    have HH : (fun t : ℝ=>G (x+t•v))=A.indicator (fun _=>1) := by funext t; rfl
    rw [HH]
    change (∫⁻ t : ℝ,A.indicator (1:ℝ→ℝ≥0∞) t)≤_
    rw [lintegral_indicator_one hA]
    apply measure_mono
    intro t ht
    change ENNReal.ofReal a<g (x+t•v) at ht
    change ENNReal.ofReal a< scalarHilbertStar F t
    rw [show scalarHilbertStar F t=actualHilbertMaxTrunc v f (x+t•v) from scalarHilbertStar_line_eq v f x t]
    exact ht.trans_le (hle _)
  have hI := lintegral_mono_ae (ae_restrict_of_ae (s:=lineSlab v 1) hPoint)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lineFiber_slab_mass_exact v hv 1 G hG,lineFiber_slab_mass_exact v hv 1 _ hf.enorm] at hI
  let c := ENNReal.ofReal (2*1/‖v‖^2)
  have hc : c≠0 := by unfold c; positivity
  have hc' : c≠⊤ := ENNReal.ofReal_ne_top
  have HH : c*(ENNReal.ofReal a*∫⁻ y,G y)≤c*(ENNReal.ofReal C*∫⁻ y,‖f y‖ₑ) := by
    simpa only [c,mul_left_comm] using! hI
  have H := (ENNReal.mul_le_mul_iff_right hc hc').mp HH
  unfold G at H
  change ENNReal.ofReal a*(∫⁻ y,E.indicator (1:DVec n→ℝ≥0∞) y)≤_ at H
  rw [lintegral_indicator_one hE] at H
  rw [← measure_congr (show E=ᵐ[volume]{x|ENNReal.ofReal a<actualHilbertMaxTrunc v f x} from by
    filter_upwards [he] with x hx
    change (ENNReal.ofReal a<g x) ↔ (ENNReal.ofReal a<actualHilbertMaxTrunc v f x)
    rw [hx])]
  exact H

theorem paper_hilbertStar_weak_upper_from_scalar (hW : ScalarHilbertWeakOne) :
    ∃ C : ℝ,0<C ∧ ∀ n N : ℕ,∀ V : Finset (DVec n),AdmissibleDirections V N→
      ∀ f : DInput n,Measurable f→actualInputLp 1 f<⊤→
      actualWeakL1 (actualFiniteMax DirectionalKind.HilbertStar V f)≤
        ENNReal.ofReal (C*N)*actualInputLp 1 f := by
  obtain ⟨C,hC,hOne⟩ := actualHilbertStar_weak1_from_scalar hW
  refine ⟨C,hC,?_⟩
  intro n N V hV f hf hL
  unfold actualWeakL1
  apply iSup_le
  intro a
  have H := weak_finite_union_bound
    (fun v : {v//v∈V}=>actualHilbertMaxTrunc v.val f) a.property
    (ENNReal.ofReal C*∫⁻ x,‖f x‖ₑ)
    (fun v=>hOne n v.val (hV.2 v.val v.property) f hf hL a.val a.property)
  refine H.trans ?_
  rw [show Fintype.card {v//v∈V}=V.card by simp,nsmul_eq_mul]
  have hh : (V.card:ℝ≥0∞)≤N := by exact_mod_cast hV.1
  refine (mul_le_mul_left hh _).trans_eq ?_
  simp [actualInputLp,actualOutputLp,ENNReal.ofReal_mul hC.le]
  ring

/-- The actual PV, when it exists, never exceeds the actual all-real
positive-radius sharp maximal truncation. Totalized undefined PV=0
satisfies the same inequality; existence is proved separately below. -/
lemma actualHilbertPV_le_star {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) :
    ‖actualHilbertPV v f x‖ₑ≤actualHilbertMaxTrunc v f x := by
  unfold actualHilbertPV
  split
  · rename_i h
    have H := Classical.choose_spec h
    apply le_of_tendsto (continuous_enorm.continuousAt.tendsto.comp H)
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with r hr
    exact le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ) ⟨r,hr⟩
  · simp

lemma actualFiniteHilbert_le_star {n : ℕ} (V : Finset (DVec n)) (f : DInput n) (x : DVec n) :
    actualFiniteMax DirectionalKind.Hilbert V f x≤actualFiniteMax DirectionalKind.HilbertStar V f x := by
  apply iSup_le
  intro v
  exact (actualHilbertPV_le_star v.val f x).trans (le_iSup (fun v : {v//v∈V}=>actualHilbertMaxTrunc v.val f x) v)

lemma actualOutputLp_mono {n : ℕ} {g h : DVec n→ℝ≥0∞} {p : ℝ} (hp : 0<p)
    (hLe : g≤h) : actualOutputLp p g≤actualOutputLp p h := by
  unfold actualOutputLp
  exact ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hLe x) hp.le)) (by positivity)

lemma actualWeakL1_mono {n : ℕ} {g h : DVec n→ℝ≥0∞} (hLe : g≤h) :
    actualWeakL1 g≤actualWeakL1 h := by
  apply iSup_mono
  intro a
  have hsub : {x | ENNReal.ofReal a.1 < g x} ⊆ {x | ENNReal.ofReal a.1 < h x} := by
    intro x hx
    exact (show ENNReal.ofReal a.1 < g x from hx).trans_le (hLe x)
  exact mul_le_mul_right (measure_mono hsub) _

/-- The precise original strong upper for all three line operators and
all 1<p<=2, conditional only on global p=2 and the classical scalar
sharp truncation weak endpoint. -/
theorem paper_all_lines_all_p_upper_from_L2_scalar (hL2 : PaperLineL2Upper) (hW : ScalarHilbertWeakOne) :
    ∀ n : ℕ,3≤n→∀ k : DirectionalKind,∀ p : ℝ,1<p→p≤2→∃ C : ℝ,0<C ∧ ∀ N : ℕ,1≤N→
      ∀ V : Finset (DVec n),AdmissibleDirections V N→∀ f : DInput n,Measurable f→actualInputLp p f<⊤→
        actualOutputLp p (actualFiniteMax k V f)≤ENNReal.ofReal (C*(N:ℝ)^(en n p))*actualInputLp p f := by
  intro n hn k p hp hp2
  obtain ⟨Cs,hCs,hStrong⟩ := hL2 n hn
  obtain ⟨Cw,hCw,hWeak⟩ := paper_hilbertStar_weak_upper_from_scalar hW
  cases k
  case positive =>exact paper_positive_all_p_upper_from_L2 hL2 n hn p hp hp2
  all_goals
    rcases hp2.eq_or_lt with rfl|hp2
    · exact ⟨Cs,hCs,by intro N hN V hV f hf hfl; rw [en_two]; exact hStrong N hN V hV f hf hfl _⟩
    let C := (p*(1/(p-1)+1/(2-p)))^(1/p)*(2*Cw)^(2/p-1)*(2*Cs)^(2-2/p)
    have h1 : 0<p-1 := by linarith
    have h2 : 0<2-p := by linarith
    refine ⟨C,by unfold C; positivity,?_⟩
    intro N hN V hV f hf hfl
    have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    let T := actualFiniteMax DirectionalKind.HilbertStar V
    have H := actualOperator_interpolation T hp hp2 (A:=Cw*N) (B:=Cs*(N:ℝ)^(an n))
      (by positivity) (by positivity)
      (fun g hg r hr hr' hgl=>actualFiniteHilbertStar_aemeasurable_all_p V hV.2 hg hr hr' hgl)
      (fun g hg hgl=>hWeak n N V hV g hg hgl)
      (fun g hg hgl=>hStrong N hN V hV g hg hgl DirectionalKind.HilbertStar)
      (fun g hg hgl b hb=>actualFiniteHilbertStar_split_ae V hV.2 hg hp hp2 hb hgl)
      f hf hfl
    rw [actualInterpolation_Npower hn hp hp2 hN' hCw hCs] at H
    first | exact H | exact (actualOutputLp_mono (by linarith) (actualFiniteHilbert_le_star V f)).trans H

end
end R411

end
