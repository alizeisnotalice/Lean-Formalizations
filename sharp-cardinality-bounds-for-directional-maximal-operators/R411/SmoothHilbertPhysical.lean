module

public import R411.ActualFamilyUnion
public import R411.ThinPlaneFrames

/-! ## R411.MikhlinSharpChart -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma actualSingle_outputLp {n : ℕ} (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>‖u x‖ₑ)=ENNReal.ofReal ‖u‖ := by
  rw [actualOutputLp,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u),raw_two_eq (Lp.aestronglyMeasurable u),eLpNorm'] <;> norm_num [ENNReal.rpow_ofNat]

lemma actualSymbol_singleton_family_bound {n : ℕ} {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q≤1) (m : Q→ActualSymbol n) (A : ℝ)
    (hA : 0≤A) (hm : ∀ a,(m a).C≤A) (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal A*ENNReal.ofReal ‖u‖ := by
  rcases isEmpty_or_nonempty Q with h|h
  · simp [actualOutputLp]
  · let a₀ : Q := Classical.choice h
    have hEq : (fun x : DVec n=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)=
      fun x=>‖actualFourierMultiplier (m a₀) u x‖ₑ := by
      funext x
      have H : ∀ a : Q,a=a₀ := fun a=>Fintype.card_le_one_iff.mp hQ a a₀
      have : (fun a : Q=>‖actualFourierMultiplier (m a) u x‖ₑ)=
        fun _=>‖actualFourierMultiplier (m a₀) u x‖ₑ := by funext a; rw [H a]
      rw [this,iSup_const]
    rw [hEq,actualSingle_outputLp,← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal ((actualFourierMultiplier_norm_le (m a₀) u).trans
      (mul_le_mul_of_nonneg_right (hm a₀) (norm_nonneg _)))

def zeroActualSymbol (n : ℕ) : ActualSymbol n where
  m _ := 0
  C := 0
  measurable := measurable_const
  bound _ := by simp

lemma actualFourierMultiplier_zeroSymbol {n : ℕ} (u : ActualL2 n) :
    actualFourierMultiplier (zeroActualSymbol n) u=0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · simpa [zeroActualSymbol] using! actualFourierMultiplier_norm_le (zeroActualSymbol n) u
  · exact norm_nonneg _

lemma actualZero_family_bound {n : ℕ} {Q : Type*} [Countable Q] (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ _a : Q,‖actualFourierMultiplier (zeroActualSymbol n) u x‖ₑ)=0 := by
  have H : (fun x : DVec n=>⨆ _a : Q,‖actualFourierMultiplier (zeroActualSymbol n) u x‖ₑ)=ᵐ[volume] fun _=>0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume:Measure (DVec n))] with x hx
    simp_rw [actualFourierMultiplier_zeroSymbol]
    change (0:ActualL2 n) x=0 at hx
    rw [hx]
    simp
  unfold actualOutputLp
  have HE : (∫⁻ x : DVec n,(⨆ _a : Q,‖actualFourierMultiplier (zeroActualSymbol n) u x‖ₑ)^(2:ℝ))=0 := by
    calc
      _ = ∫⁻ _ : DVec n,(0:ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [H] with x hx
        rw [hx]
        norm_num
      _ = 0 := lintegral_zero
  rw [HE]
  norm_num

lemma mikhlin_local_log_cost {d : ℕ} (hd : 2≤d) (S : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ D : ℝ, 1≤D ∧ ∀ M : ℝ, 1≤M →
      Real.sqrt (S:ℝ)*C*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*M^(γ d/2) := by
  have hγ := (tree_exponents_order hd).1
  have hden : 0<((d+1:ℕ):ℝ) := by positivity
  obtain ⟨C₀,hC₀,hLog⟩ := log_two_add_le_const_rpow (div_pos hγ hden)
  let D := 1+Real.sqrt (S:ℝ)*C*C₀^(((d+1:ℕ):ℝ)/2)
  refine ⟨D,?_,?_⟩
  · unfold D
    have H : 0≤Real.sqrt (S:ℝ)*C*C₀^(((d+1:ℕ):ℝ)/2) := by positivity
    linarith
  intro M hM
  have H := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (hLog M hM)
    (show 0≤((d+1:ℕ):ℝ)/2 by positivity)
  rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg (by linarith) _),← Real.rpow_mul (by linarith : 0≤M),
    show γ d/((d+1:ℕ):ℝ)*(((d+1:ℕ):ℝ)/2)=γ d/2 by field_simp [hden.ne']] at H
  calc
    _ ≤ (Real.sqrt (S:ℝ)*C*C₀^(((d+1:ℕ):ℝ)/2))*M^(γ d/2) := by
      calc
        _ ≤ (Real.sqrt (S:ℝ)*C)*(C₀^(((d+1:ℕ):ℝ)/2)*M^(γ d/2)) := mul_le_mul_of_nonneg_left H (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
      unfold D
      linarith

/-- The paper's actual sharp direction-dependent Mikhlin chart receiver.
Exactly the original local Honzik result plus the supplied actual Chan
hierarchy, a bounded affine-independent simplex triangulation/assignment,
and explicit cell/count hypotheses remain external. Every analytic
operator, local envelope, sign/crossing argument, coordinate map, family
maximum, and cardinality exponent in this conclusion is real. -/
theorem actualMikhlin_chart_sharp_from_geometry_Honzik {d b bcap S : ℕ}
    (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap) (hS : 0<S) {Ccross : ℝ} (hC : 0<Ccross)
    (hHon : ActualHonzikLocalBound (d+1)) :
    ∃ G : ℝ,0<G ∧
    ∀ {Q : Type} [Fintype Q] {I : ℕ→Type} [∀ j,Fintype (I j)]
    (q : ℝ) (J : ℕ) (hq : 1≤q) (hJ : (b:ℝ)^J≤q)
    (y : Q→DVec d)
    (C : ∀ j,I j→Set (DVec d)) (leaf : ∀ j,I j→Bool)
    (par : ∀ j,I (j+1)→I j) (path : Q→∀ j,I j),
    (∀ a j,par j (path a (j+1))=path a j) →
    (∀ a,leaf (J+1) (path a (J+1))=true) →
    ∀ (z : ∀ j,I (j+1)→Fin S→Fin (d+1)→DVec d),
    (∀ j i s,AffineIndependent ℝ (z j i s)) →
    (∀ j i s,leaf (j+1) i=false → ∀ l,z j i s l∈closure (interior (C (j+1) i))) →
    ∀ (tri : Q→ℕ→Fin S) (lam : Q→ℕ→Fin (d+1)→ℝ),
    (∀ a j i,0≤lam a j i) → (∀ a j,∑ i,lam a j i=1) →
    (∀ a j,leaf (j+1) (path a (j+1))=false →
      y a=∑ i,lam a j i • z j (path a (j+1)) (tri a j) i) →
    ∀ (L : ℕ→ℕ),
    (∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j) →
    (∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap) →
    (∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=false→(Fintype.card {a : Q //path a (j+1)=i}:ℝ)≤2*q/(b:ℝ)^j) →
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true → Fintype.card {a : Q //path a (j+1)=i}≤1) →
    ∀ (A : ℝ), 0≤A → ∀ (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
      ENNReal.ofReal (G*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₀,hC₀,hUnion⟩ := actualSimplexUnion_from_Honzik hHon
  obtain ⟨D,hD,hCost⟩ := mikhlin_local_log_cost hd S hC₀
  obtain ⟨G,hG,hRec⟩ := actual_symbol_hierarchy_sharp_given_receivers hd hb hcap hC
  refine ⟨G*D,by positivity,?_⟩
  intro Q instQ I instI q J hq hJ y C leaf par path hpath hEnd z hz hVert tri lam hlam hsum hy L hcross hbranch hL hCard hLeafCard A hA m hm u
  let P (j : ℕ) (i : I j) := if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i)
  have hP (j : ℕ) (i : I j) : MeasurableSet (P j i) := by
    unfold P
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact (actualCrossMask_open (C j i)).measurableSet
  have hroot : ∀ i,P 0 i=univ := by intro i; simp [P]
  have hleaf : ∀ a,P (J+1) (path a (J+1))=∅ := by intro a; simp [P,hEnd a]
  let T (a : Q) := actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))
  let loc (a : Q) (j : ℕ) :=
    if j≤J then
      if leaf (j+1) (path a (j+1)) then T a
      else actualSimplexPullback (z j (path a (j+1)) (tri a j)) (lam a j) (hlam a j) (hsum a j) A (m a) (hm a)
    else zeroActualSymbol (d+1)
  have hloc (a : Q) (j : ℕ) (hj : j≤J) : ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉P (j+1) (path a (j+1)) →
      (T a).m ξ=(loc a j).m ξ := by
    cases H : leaf (j+1) (path a (j+1))
    · have HH := actualMikhlin_simplex_off_cross (z j (path a (j+1)) (tri a j))
        (hVert j _ _ H) (lam a j) (hlam a j) (hsum a j) (y a) (hy a j H) A (m a) (hm a)
      simpa [P,T,loc,hj,H] using! HH
    · simp [loc,hj,H]
  let K (j : ℕ) := if j≤J then D*A*(2*q/(b:ℝ)^j)^(γ d/2) else 0
  have hK (j : ℕ) : 0≤K j := by
    unfold K
    split_ifs
    · have HM : 0≤2*q/(b:ℝ)^j := by positivity
      exact mul_nonneg (mul_nonneg (by linarith) hA) (Real.rpow_nonneg HM _)
    · rfl
  have hLocal (j : ℕ) (i : I (j+1)) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //path a (j+1)=i},‖actualFourierMultiplier (loc a.val j) v x‖ₑ)≤
        ENNReal.ofReal (K j)*ENNReal.ofReal ‖v‖ := by
    by_cases hj : j≤J
    · let M := 2*q/(b:ℝ)^j
      have hM : 1≤M := by
        unfold M
        rw [one_le_div (by positivity)]
        have HH := pow_le_pow_right₀ (show 1≤(b:ℝ) by exact_mod_cast (show 1≤b by omega)) hj
        linarith
      have hMP : 1≤M^(γ d/2) := Real.one_le_rpow hM (by linarith [(tree_exponents_order hd).1])
      cases H : leaf (j+1) i
      · have hLm := hUnion (fun a : {a : Q //path a (j+1)=i}=>tri a.val j) (z j i) (hz j i)
          (fun a=>lam a.val j) (fun a=>hlam a.val j) (fun a=>hsum a.val j) A hA
          (fun a=>m a.val) (fun a=>hm a.val) M (hCard j hj i H) v
        have he (a : {a : Q //path a (j+1)=i}) :
            actualFourierMultiplier (loc a.val j) v=actualFourierMultiplier
              (actualSimplexPullback (z j i (tri a.val j)) (lam a.val j) (hlam a.val j) (hsum a.val j) A (m a.val) (hm a.val)) v := by
          simp [loc,hj,a.property,H]
        simp_rw [he]
        refine hLm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have Hcost := mul_le_mul_of_nonneg_right (hCost M hM) hA
        simp only [Fintype.card_fin]
        unfold K
        rw [if_pos hj]
        change Real.sqrt (S:ℝ)*C₀*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*A*M^(γ d/2)
        linarith [show Real.sqrt (S:ℝ)*C₀*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)*A =
          Real.sqrt (S:ℝ)*C₀*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2) by ring,
          show D*M^(γ d/2)*A=D*A*M^(γ d/2) by ring]
      · have he (a : {a : Q //path a (j+1)=i}) : loc a.val j=T a.val := by simp [loc,hj,a.property,H]
        simp_rw [he]
        refine (actualSymbol_singleton_family_bound (hLeafCard j hj i H) (fun a : {a : Q //path a (j+1)=i}=>T a.val) A hA (fun _=>le_rfl) v).trans ?_
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        unfold K
        rw [if_pos hj]
        change A≤D*A*M^(γ d/2)
        exact (le_mul_of_one_le_left hA hD).trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hA) hMP)
    · simp only [loc,if_neg hj,K]
      rw [actualZero_family_bound]
      simp
  have hEnv (j : ℕ) (i : I (j+1)) : ∃ e : ActualL2 (d+1)→ActualRealL2 (d+1),
      (∀ h,‖e h‖≤K j*‖h‖) ∧
      ∀ a : {a : Q //path a (j+1)=i},∀ h,∀ᵐ x : DVec (d+1) ∂volume,
        ‖actualFourierMultiplier (loc a.val j) h x‖≤e h x :=
    actualFamilyEnvelope_of_bound (fun a : {a : Q //path a (j+1)=i}=>loc a.val j) (K j) (hK j) (hLocal j i)
  choose env hEnvNorm hEnvDom using hEnv
  have hDom (a : Q) (j : ℕ) (h : ActualL2 (d+1)) : ∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFourierMultiplier (loc a j) h x‖≤env j (path a (j+1)) h x :=
    hEnvDom j (path a (j+1)) ⟨a,rfl⟩ h
  have H := hRec q J hq hJ T loc P par hP hroot path hpath hleaf hloc L hcross hbranch hL
    env K (D*A) (mul_nonneg (by linarith) hA) hK
    (fun j hj=>by simp [K,hj]) (fun j _=>hEnvNorm j) hDom u
  change actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (T a) u x‖ₑ) ≤ _
  convert H using 2
  ring

end
end R411

end

/-! ## R411.DirectionPerturbation -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Dominated convergence of uniformly bounded actual Fourier symbols on
every completed L² input, without smoothness in the frequency variable. -/
theorem actualMultiplier_tendsto_of_symbols {n : ℕ} (m : ℕ→ActualSymbol n)
    (m₀ : ActualSymbol n) (A : ℝ) (hA : 0≤A)
    (hM : ∀ j,(m j).C≤A) (hM₀ : m₀.C≤A)
    (hconv : ∀ᵐ ξ : DVec n ∂volume,Tendsto (fun j=>(m j).m ξ) atTop (nhds (m₀.m ξ)))
    (u : ActualL2 n) :
    Tendsto (fun j=>actualFourierMultiplier (m j) u) atTop
      (nhds (actualFourierMultiplier m₀ u)) := by
  let U := actualFourierL2 n u
  let F (j : ℕ) (ξ : DVec n) := ‖((m j).m ξ-m₀.m ξ)*U ξ‖ₑ^2
  let B (ξ : DVec n) := ENNReal.ofReal ((2*A)^2)*‖U ξ‖ₑ^2
  have hF (j : ℕ) : Measurable (F j) := by
    unfold F
    exact (((m j).measurable.sub m₀.measurable).mul (Lp.stronglyMeasurable U).measurable).enorm.pow_const 2
  have hB (j : ℕ) : F j≤ᵐ[volume] B := by
    filter_upwards [] with ξ
    unfold F B
    have h: ‖(m j).m ξ-m₀.m ξ‖≤2*A :=
      (norm_sub_le _ _).trans (by linarith [(m j).bound ξ,m₀.bound ξ,hM j,hM₀])
    rw [enorm_mul,mul_pow,ENNReal.ofReal_pow (by positivity)]
    apply mul_le_mul_left
    apply pow_le_pow_left
    simpa only [← ofReal_norm] using! ENNReal.ofReal_le_ofReal h
  have hb : (∫⁻ ξ,B ξ)≠⊤ := by
    unfold B
    rw [lintegral_const_mul _ ((Lp.stronglyMeasurable U).measurable.enorm.pow_const 2),← actualL2_norm_sq_energy]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hFconv : ∀ᵐ ξ : DVec n ∂volume,Tendsto (fun j=>F j ξ) atTop (nhds 0) := by
    filter_upwards [hconv] with ξ hx
    have H := ENNReal.Tendsto.pow (n:=2) ((hx.sub (tendsto_const_nhds (x:=m₀.m ξ))).mul (tendsto_const_nhds (x:=U ξ))).enorm
    simpa [F] using! H
  have HH := tendsto_lintegral_of_dominated_convergence B hF hB hb hFconv
  have he (j : ℕ) : (∫⁻ ξ,F j ξ) =
      ENNReal.ofReal (‖actualFourierMultiplier (m j) u-actualFourierMultiplier m₀ u‖^2) := by
    rw [← (actualFourierL2 n).norm_map,actualL2_norm_sq_energy,map_sub]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (actualFourierL2 n (actualFourierMultiplier (m j) u))
      (actualFourierL2 n (actualFourierMultiplier m₀ u)),
      actualFourierMultiplier_freq_ae (m j) u,actualFourierMultiplier_freq_ae m₀ u] with ξ h1 h2 h3
    change F j ξ=‖((actualFourierL2 n (actualFourierMultiplier (m j) u))-(actualFourierL2 n (actualFourierMultiplier m₀ u))) ξ‖ₑ^2
    rw [h1,Pi.sub_apply,h2,h3]
    simp only [F,U,sub_mul]
  simp_rw [he] at HH
  simp only [lintegral_zero] at HH
  have HR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp HH
  have HR' : Tendsto (fun j=>‖actualFourierMultiplier (m j) u-actualFourierMultiplier m₀ u‖^2) atTop (nhds 0) := by
    simpa [Function.comp_def,ENNReal.toReal_ofReal (sq_nonneg _)] using! HR
  have HR'' := (Real.continuous_sqrt.tendsto 0).comp HR'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using! HR''

/-- Continuity of the genuine direction-dependent Mikhlin-symbol family
at every nonzero direction. The zero-frequency hyperplane has measure zero. -/
theorem actualMikhlin_direction_tendsto {n : ℕ} (A : ℝ) (m : ℝ→ℂ)
    (hm : ActualMikhlinCondition n A m) (v : ℕ→DVec n) (v₀ : DVec n)
    (hv₀ : v₀≠0) (hv : Tendsto v atTop (nhds v₀)) (u : ActualL2 n) :
    Tendsto (fun j=>actualFourierMultiplier (actualMikhlinSymbol A m hm (v j)) u)
      atTop (nhds (actualFourierMultiplier (actualMikhlinSymbol A m hm v₀) u)) := by
  apply actualMultiplier_tendsto_of_symbols _ _ A (ActualSymbol.C_nonneg (actualMikhlinSymbol A m hm v₀)) (fun j=>le_rfl) le_rfl _ u
  filter_upwards [actual_inner_ne_zero_ae hv₀] with ξ hξ
  have hT : Tendsto (fun j=>inner ℝ ξ (v j)) atTop (nhds (inner ℝ ξ v₀)) :=
    ((continuous_const.inner continuous_id).tendsto v₀).comp hv
  have h0 : ∀ᶠ j in atTop,inner ℝ ξ (v j)≠0 :=
    hT.eventually (eventually_ne_nhds hξ)
  have hC : ContinuousAt m (inner ℝ ξ v₀) := by
    rcases lt_or_gt_of_ne hξ with hneg|hpos
    · exact (hm.2.2.1.continuousOn _ hneg).continuousAt (Iio_mem_nhds hneg)
    · exact (hm.2.1.continuousOn _ hpos).continuousAt (Ioi_mem_nhds hpos)
  have HH := hC.tendsto.comp hT
  change Tendsto (fun j=>if inner ℝ ξ (v j)=0 then 0 else m (inner ℝ ξ (v j))) atTop
    (nhds (if inner ℝ ξ v₀=0 then 0 else m (inner ℝ ξ v₀)))
  rw [if_neg hξ]
  exact HH.congr' (h0.mono fun j hj=>by change m (inner ℝ ξ (v j))=if inner ℝ ξ (v j)=0 then 0 else m (inner ℝ ξ (v j)); rw [if_neg hj])


lemma actualOutputLp_two_eLpNorm {n : ℕ} (f : DVec n→ℝ≥0∞) :
    actualOutputLp 2 f=eLpNorm' f 2 volume := by
  rfl


/-- Stability of any finite genuine L² maximal-family inequality under
componentwise L² convergence; labels, including duplicated directions,
are not collapsed. -/
theorem actualFamily_bound_closed {n : ℕ} {Q : Type*} [Fintype Q]
    (F : ℕ→Q→ActualL2 n) (F₀ : Q→ActualL2 n)
    (hF : ∀ a,Tendsto (fun j=>F j a) atTop (nhds (F₀ a)))
    (K : ℝ≥0∞) (hK : ∀ j,actualOutputLp 2 (actualFamilyMax (F j))≤K) :
    actualOutputLp 2 (actualFamilyMax F₀)≤K := by
  let e (j : ℕ) (a : Q) (x : DVec n) := ‖(F₀ a-F j a) x‖ₑ
  have heM (j : ℕ) (a : Q) : Measurable (e j a) :=
    (Lp.stronglyMeasurable (F₀ a-F j a)).measurable.enorm
  have hB (j : ℕ) : ∀ᵐ x : DVec n ∂volume,
      actualFamilyMax F₀ x≤actualFamilyMax (F j) x+∑ a : Q,e j a x := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>Lp.coeFn_sub (F₀ a) (F j a))] with x hx
    unfold actualFamilyMax
    apply iSup_le
    intro a
    calc
      ‖F₀ a x‖ₑ ≤ ‖F j a x‖ₑ + e j a x := by
        change ‖F₀ a x‖ₑ≤‖F j a x‖ₑ+‖(F₀ a-F j a) x‖ₑ
        rw [hx a,Pi.sub_apply]
        calc
          _ = ‖F j a x+(F₀ a x-F j a x)‖ₑ := by congr 1; abel
          _ ≤ _ := enorm_add_le (F j a x) (F₀ a x-F j a x)
      _ ≤ _ := add_le_add (le_iSup (fun a : Q=>‖F j a x‖ₑ) a)
        (Finset.single_le_sum (f:=fun b : Q=>e j b x) (fun _ _=>zero_le) (Finset.mem_univ a))
  have hBound (j : ℕ) : actualOutputLp 2 (actualFamilyMax F₀)≤
      K+∑ a : Q,ENNReal.ofReal ‖F₀ a-F j a‖ := by
    let s : DVec n→ℝ≥0∞ := ∑ a : Q,e j a
    have heq : s=(fun x=>∑ a : Q,e j a x) := by funext x; simp only [s,Finset.sum_apply]
    have hs : Measurable s := by rw [heq]; exact Finset.measurable_fun_sum Finset.univ (fun a _=>heM j a)
    have hsum : actualOutputLp 2 s≤∑ a : Q,ENNReal.ofReal ‖F₀ a-F j a‖ := by
      rw [actualOutputLp_two_eLpNorm, ← raw_two_eq hs.aestronglyMeasurable]
      unfold s
      have H : eLpNorm (∑ a : Q,e j a) 2 volume≤∑ a : Q,eLpNorm (e j a) 2 volume :=
        eLpNorm_sum_le (μ:=volume) (p:=2) (f:=e j) (s:=Finset.univ)
          (by norm_num)
      refine H.trans ?_
      apply Finset.sum_le_sum
      intro a _
      rw [raw_two_eq (heM j a).aestronglyMeasurable, ← actualOutputLp_two_eLpNorm]
      exact le_of_eq (actualSingle_outputLp (F₀ a-F j a))
    have Hmono : actualOutputLp 2 (actualFamilyMax F₀)≤actualOutputLp 2 (actualFamilyMax (F j)+s) := by
      unfold actualOutputLp
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply lintegral_mono_ae
      filter_upwards [hB j] with x hx
      have H : actualFamilyMax F₀ x≤(actualFamilyMax (F j)+s) x := by
        simpa only [Pi.add_apply,s,Finset.sum_apply] using! hx
      exact ENNReal.rpow_le_rpow H (by norm_num)
    have Hadd : actualOutputLp 2 (actualFamilyMax (F j)+s)≤actualOutputLp 2 (actualFamilyMax (F j))+actualOutputLp 2 s :=
      ENNReal.lintegral_Lp_add_le (actualFamilyMax_measurable (F j)).aemeasurable hs.aemeasurable (by norm_num)
    exact Hmono.trans (Hadd.trans (add_le_add (hK j) hsum))
  have hD (a : Q) : Tendsto (fun j=>ENNReal.ofReal ‖F₀ a-F j a‖) atTop (nhds 0) := by
    have H := ((tendsto_const_nhds (x:=F₀ a)).sub (hF a)).norm
    exact by simpa using! ENNReal.tendsto_ofReal H
  have hS := tendsto_finsetSum Finset.univ (fun a _=>hD a)
  have hS' : Tendsto (fun j=>K+∑ a : Q,ENNReal.ofReal ‖F₀ a-F j a‖) atTop (nhds K) := by
    simpa using! (tendsto_const_nhds (x:=K)).add hS
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hS' (Eventually.of_forall hBound)

/-- Genuine generic-direction removal for the Mikhlin maximal family.
The generic receiver may depend on every labelled point, but its norm
constant is uniform. This lemma does not assert a geometric partition
exists. -/
theorem actualMikhlin_family_direction_limit {n : ℕ} {Q : Type*} [Fintype Q]
    (v : ℕ→Q→DVec n) (v₀ : Q→DVec n) (hv₀ : ∀ a,v₀ a≠0)
    (hv : ∀ a,Tendsto (fun j=>v j a) atTop (nhds (v₀ a)))
    (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition n A (m a))
    (u : ActualL2 n) (K : ℝ≥0∞)
    (hK : ∀ j,actualOutputLp 2 (fun x=>⨆ a : Q,
      ‖actualFourierMultiplier (actualMikhlinSymbol A (m a) (hm a) (v j a)) u x‖ₑ)≤K) :
    actualOutputLp 2 (fun x=>⨆ a : Q,
      ‖actualFourierMultiplier (actualMikhlinSymbol A (m a) (hm a) (v₀ a)) u x‖ₑ)≤K :=
  actualFamily_bound_closed
    (fun j a=>actualFourierMultiplier (actualMikhlinSymbol A (m a) (hm a) (v j a)) u)
    (fun a=>actualFourierMultiplier (actualMikhlinSymbol A (m a) (hm a) (v₀ a)) u)
    (fun a=>actualMikhlin_direction_tendsto A (m a) (hm a) (fun j=>v j a) (v₀ a) (hv₀ a) (hv a) u)
    K hK

end
end R411

end

/-! ## R411.MikhlinRescale -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma actualMikhlin_iteratedDeriv_scale {n k : ℕ} {A c s : ℝ} {m : ℝ→ℂ}
    (hm : ActualMikhlinCondition n A m) (hc : c≠0) (hs : s≠0) (hk : k≤n) :
    iteratedDeriv k (fun t=>m (c*t)) s=c^k • iteratedDeriv k m (c*s) := by
  let g : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hg (x : ℝ) : g x=c*x := by simp [g,smul_eq_mul]
  have H {O : Set ℝ} (hO : IsOpen O) (hmO : ContDiffOn ℝ n m O) (hcs : c*s∈O) :
      iteratedDeriv k (fun t=>m (c*t)) s=c^k • iteratedDeriv k m (c*s) := by
    have hpre : IsOpen (g ⁻¹' O) := hO.preimage g.continuous
    have hs' : s∈g ⁻¹' O := by rwa [mem_preimage,hg]
    have hK : (k:WithTop ℕ∞)≤(n:WithTop ℕ∞) := by exact_mod_cast hk
    have hcomp := g.iteratedFDerivWithin_comp_right hmO hO.uniqueDiffOn hpre.uniqueDiffOn hs' hK
    rw [iteratedFDerivWithin_of_isOpen k hpre hs',
      iteratedFDerivWithin_of_isOpen k hO (show g s∈O from hs')] at hcomp
    have hcomp' := congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin k=>ℝ) ℂ=>f (fun _=>1)) hcomp
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at hcomp'
    have he : m ∘ g=(fun t=>m (c*t)) := by funext t; rw [Function.comp_apply,hg]
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,hg] at hcomp'
    simpa [hg] using! hcomp'
  rcases lt_or_gt_of_ne (mul_ne_zero hc hs) with h|h
  · exact H isOpen_Iio hm.2.2.1 h
  · exact H isOpen_Ioi hm.2.1 h

/-- Mikhlin's normalized derivative seminorm is unchanged by any nonzero
real scaling, including negative factors and non-even symbols. -/
theorem actualMikhlin_rescale {n : ℕ} {A c : ℝ} {m : ℝ→ℂ}
    (hm : ActualMikhlinCondition n A m) (hc : c≠0) :
    ActualMikhlinCondition n A (fun s=>m (c*s)) := by
  refine ⟨hm.1.comp (measurable_const.mul measurable_id),?_,?_,?_⟩
  · intro s hs
    have hs' : 0< s := hs
    have hcs : c*s≠0 := mul_ne_zero hc (ne_of_gt hs')
    have hcont : ContDiffAt ℝ n m (c*s) := by
      rcases lt_or_gt_of_ne hcs with h|h
      · exact (hm.2.2.1 _ h).contDiffAt (Iio_mem_nhds h)
      · exact (hm.2.1 _ h).contDiffAt (Ioi_mem_nhds h)
    exact (hcont.comp s (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  · intro s hs
    have hs' : s<0 := hs
    have hcs : c*s≠0 := mul_ne_zero hc (ne_of_lt hs')
    have hcont : ContDiffAt ℝ n m (c*s) := by
      rcases lt_or_gt_of_ne hcs with h|h
      · exact (hm.2.2.1 _ h).contDiffAt (Iio_mem_nhds h)
      · exact (hm.2.1 _ h).contDiffAt (Ioi_mem_nhds h)
    exact (hcont.comp s (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  · intro j hj s hs
    rw [actualMikhlin_iteratedDeriv_scale hm hc hs hj,norm_smul,Real.norm_eq_abs,abs_pow,← mul_assoc,
      ← mul_pow,mul_comm |s| |c|,← abs_mul]
    exact hm.2.2.2 j hj (c*s) (mul_ne_zero hc hs)

/-- Exact equality of the actual direction multiplier after rescaling the
one-dimensional symbol; value at zero remains normalized in both cases. -/
theorem actualMikhlin_direction_rescale {n : ℕ} {A c : ℝ} {m : ℝ→ℂ}
    (hm : ActualMikhlinCondition n A m) (hc : c≠0) (v : DVec n)
    (u : ActualL2 n) :
    actualFourierMultiplier (actualMikhlinSymbol A m hm (c•v)) u=
      actualFourierMultiplier (actualMikhlinSymbol A (fun s=>m (c*s)) (actualMikhlin_rescale hm hc) v) u := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualMikhlinSymbol A m hm (c•v)) u,
    actualFourierMultiplier_freq_ae (actualMikhlinSymbol A (fun s=>m (c*s)) (actualMikhlin_rescale hm hc) v) u] with ξ h1 h2
  rw [h1,h2]
  congr 1
  simp only [actualMikhlinSymbol,inner_smul_right,smul_eq_mul,mul_eq_zero,hc,false_or]

end
end R411

end

/-! ## R411.MikhlinGlobalReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2400000

def actualChartSwap {d : ℕ} (i : Fin (d+1)) : ActualLinearChange (d+1) :=
  (EuclideanSpace.equiv (Fin (d+1)) ℝ).trans
    (((LinearEquiv.piCongrLeft' ℝ (fun _ : Fin (d+1)=>ℝ) (Equiv.swap 0 i)).toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm)

lemma actualChartSwap_apply {d : ℕ} (i : Fin (d+1)) (v : DVec (d+1)) (j : Fin (d+1)) :
    actualChartSwap i v j=v (Equiv.swap 0 i j) := by
  change v ((Equiv.swap 0 i).symm j)=_
  rw [Equiv.symm_swap]

lemma actualChartSwap_inner {d : ℕ} (i : Fin (d+1)) (ξ v : DVec (d+1)) :
    inner ℝ (actualChartSwap i ξ) (actualChartSwap i v)=inner ℝ ξ v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,actualChartSwap_apply]
  exact Equiv.sum_comp (Equiv.swap 0 i) (fun j=>v j*ξ j)

lemma actualChartNormalize_exists {d : ℕ} (v : DVec (d+1)) (hv : v≠0) :
    ∃ i : Fin (d+1), ∃ c : ℝ, c≠0 ∧ ∃ y : DVec d, (∀ j,|y j|≤1) ∧
      actualChartSwap i v=c•actualChartDirection y := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d+1))) (fun j=>|v j|) Finset.univ_nonempty
  have hc : v i≠0 := by
    intro h
    apply hv
    apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).injective
    funext j
    have H : |v j|≤|v i| := hi j (Finset.mem_univ j)
    rw [h,abs_zero] at H
    have h0 := le_antisymm H (abs_nonneg (v j))
    simpa using! abs_eq_zero.mp h0
  let y : DVec d := (EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun j=>actualChartSwap i v j.succ/v i)
  refine ⟨i,v i,hc,y,?_,?_⟩
  · intro j
    change |actualChartSwap i v j.succ/v i|≤1
    rw [abs_div,div_le_one (abs_pos.mpr hc),actualChartSwap_apply]
    exact hi _ (Finset.mem_univ _)
  · apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).injective
    funext j
    refine Fin.cases ?_ (fun j=>?_) j
    · change actualChartSwap i v 0=v i*1
      rw [actualChartSwap_apply,Equiv.swap_apply_left,mul_one]
    · change actualChartSwap i v j.succ=v i*(actualChartSwap i v j.succ/v i)
      field_simp

/-- The exact labelled chart Mikhlin bound on [-1,1]^d at any cardinality
budget q, with constant independent of all points, symbols and inputs. -/
def ActualMikhlinChartUpper (d : ℕ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q → (Fintype.card Q:ℝ)≤q →
    ∀ (y : Q→DVec d), (∀ a j,|y a j|≤1) →
    ∀ (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a)) (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
      ENNReal.ofReal (C*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖

/-- Passage from a generic chart receiver valid on an explicitly dense
nearby class to all labelled points of the smaller chart. -/
theorem actualMikhlinChartUpper_of_dense (d : ℕ) (C : ℝ) (hC : 0<C)
    (h : ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q → (Fintype.card Q:ℝ)≤q →
      ∃ U : Set (Q→DVec d),
      (∀ y : Q→DVec d,(∀ a j,|y a j|≤1) → y∈closure U) ∧
      ∀ y∈U,∀ (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
        (u : ActualL2 (d+1)),
        actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
          (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
          ENNReal.ofReal (C*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖) :
    ActualMikhlinChartUpper d := by
  refine ⟨C,hC,?_⟩
  intro Q instQ q hq hc y hy A m hm u
  obtain ⟨U,hU,hBound⟩ := h q hq hc
  obtain ⟨z,hz,hconv⟩ := mem_closure_iff_seq_limit.mp (hU y hy)
  have hDir : Continuous (actualChartDirection : DVec d→DVec (d+1)) := by
    unfold actualChartDirection
    apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact continuous_const
    · exact (continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  exact actualMikhlin_family_direction_limit
    (fun k a=>actualChartDirection (z k a)) (fun a=>actualChartDirection (y a))
    (fun a=>actualChartDirection_nonzero (y a))
    (fun a=>(hDir.tendsto _).comp (((continuous_apply a).tendsto y).comp hconv))
    A m hm u _ (fun k=>hBound (z k) (hz k) A m hm u)


/-- The paper's exact all-labelled arbitrary-direction Mikhlin upper follows
from the labelled chart estimate. This removes all additional geometric
normalization, repeated labels, and negative scale restrictions. -/
theorem actualMikhlin_global_upper_from_chart (h : ∀ d : ℕ,2≤d→ActualMikhlinChartUpper d) :
    PaperMikhlinUpper := by
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have hd : 2≤d := by omega
  obtain ⟨C,hC,hChart⟩ := h d hd
  refine ⟨Real.sqrt ((d+1:ℕ):ℝ)*C,by positivity,?_⟩
  intro N hN v m A hm hv u
  have hA : 0≤A := (actualMikhlinSymbol A (m ⟨0,by omega⟩) (hm ⟨0,by omega⟩) (v ⟨0,by omega⟩)).C_nonneg
  have hN' : 1≤(N:ℝ) := by exact_mod_cast hN
  have H (a : Fin N) := actualChartNormalize_exists (v a) (hv a)
  choose group c hc y hy hEq using H
  let M (a : Fin N) := actualMikhlinSymbol A (m a) (hm a) (v a)
  let K := C*A*(N:ℝ)^(an (d+1))
  have hK : 0≤K := by positivity
  have hLocal (i : Fin (d+1)) (w : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Fin N //group a=i},
        ‖actualFourierMultiplier (M a.val) w x‖ₑ)≤ENNReal.ofReal K*ENNReal.ofReal ‖w‖ := by
    let m' (a : {a : Fin N //group a=i}) (s : ℝ) := m a.val (c a.val*s)
    have hm' (a : {a : Fin N //group a=i}) : ActualMikhlinCondition (d+1) A (m' a) :=
      actualMikhlin_rescale (hm a.val) (hc a.val)
    let T (a : {a : Fin N //group a=i}) :=
      actualMikhlinSymbol A (m' a) (hm' a) (actualChartDirection (y a.val))
    have hcard : (Fintype.card {a : Fin N //group a=i}:ℝ)≤(N:ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le (fun a : Fin N=>group a=i)).trans_eq (Fintype.card_fin N)
    have hB (z : ActualL2 (d+1)) : actualOutputLp 2 (fun x=>⨆ a : {a : Fin N //group a=i},
        ‖actualFourierMultiplier (T a) z x‖ₑ)≤ENNReal.ofReal K*ENNReal.ofReal ‖z‖ :=
      hChart (N:ℝ) hN' hcard (fun a=>y a.val) (fun a=>hy a.val) A m' hm' z
    have he (a : {a : Fin N //group a=i}) :
        actualFourierMultiplier (M a.val) w=
        actualFourierMultiplier (actualPulledSymbol (actualChartSwap i) (T a)) w := by
      apply actualFourierMultiplier_congr
      intro ξ
      unfold M T actualPulledSymbol actualMikhlinSymbol m'
      simp only
      have hv' : actualChartSwap i (v a.val)=c a.val•actualChartDirection (y a.val) := by
        simpa only [a.property] using! hEq a.val
      have hi' : inner ℝ ξ (v a.val)=c a.val*inner ℝ (actualChartSwap i ξ) (actualChartDirection (y a.val)) := by
        rw [← actualChartSwap_inner i ξ (v a.val),hv',inner_smul_right]
      rw [hi']
      by_cases hzero : inner ℝ (actualChartSwap i ξ) (actualChartDirection (y a.val))=0
      · simp only [hzero,mul_zero,if_pos rfl]
      · rw [if_neg (mul_ne_zero (hc a.val) hzero),if_neg hzero]
    simp_rw [he]
    exact actual_symbol_family_coordinate_bound_L2 (actualChartSwap i) T K hK hB w
  have HB := actualFamily_union_L2 group M K hK hLocal u
  convert HB using 2
  rw [Fintype.card_fin]
  unfold K an
  congr 1
  ring

end
end R411

end

/-! ## R411.MikhlinBoundedLeaves -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2700000

lemma actualSymbol_bounded_family_bound {n B : ℕ} {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q≤B) (m : Q→ActualSymbol n) (A : ℝ)
    (hA : 0≤A) (hm : ∀ a,(m a).C≤A) (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal (Real.sqrt (B:ℝ)*A)*ENNReal.ofReal ‖u‖ := by
  have hlocal (a : Q) (v : ActualL2 n) :
      actualOutputLp 2 (fun x=>⨆ b : {b : Q // b=a},‖actualFourierMultiplier (m b.val) v x‖ₑ)≤
        ENNReal.ofReal A*ENNReal.ofReal ‖v‖ :=
    actualSymbol_singleton_family_bound (Fintype.card_le_one_iff.mpr (fun b c=>Subtype.ext (b.property.trans c.property.symm)))
      (fun b=>m b.val) A hA (fun b=>hm b.val) v
  refine (actualFamily_union_L2 (fun a : Q=>a) m A hA hlocal u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hQ)) hA

/-- The paper's actual sharp direction-dependent Mikhlin chart receiver.
Exactly the original local Honzik result plus the supplied actual Chan
hierarchy, a bounded affine-independent simplex triangulation/assignment,
and explicit cell/count hypotheses remain external. Every analytic
operator, local envelope, sign/crossing argument, coordinate map, family
maximum, and cardinality exponent in this conclusion is real. -/
theorem actualMikhlin_chart_bounded_leaves_from_geometry_Honzik {d b bcap S B : ℕ}
    (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap) (hS : 0<S) {Ccross : ℝ} (hC : 0<Ccross)
    (hHon : ActualHonzikLocalBound (d+1)) :
    ∃ G : ℝ,0<G ∧
    ∀ {Q : Type} [Fintype Q] {I : ℕ→Type} [∀ j,Fintype (I j)]
    (q : ℝ) (J : ℕ) (hq : 1≤q) (hJ : (b:ℝ)^J≤q)
    (y : Q→DVec d)
    (C : ∀ j,I j→Set (DVec d)) (leaf : ∀ j,I j→Bool)
    (par : ∀ j,I (j+1)→I j) (path : Q→∀ j,I j),
    (∀ a j,par j (path a (j+1))=path a j) →
    (∀ a,leaf (J+1) (path a (J+1))=true) →
    ∀ (z : ∀ j,I (j+1)→Fin S→Fin (d+1)→DVec d),
    (∀ j i s,AffineIndependent ℝ (z j i s)) →
    (∀ j i s,leaf (j+1) i=false → ∀ l,z j i s l∈closure (interior (C (j+1) i))) →
    ∀ (tri : Q→ℕ→Fin S) (lam : Q→ℕ→Fin (d+1)→ℝ),
    (∀ a j i,0≤lam a j i) → (∀ a j,∑ i,lam a j i=1) →
    (∀ a j,leaf (j+1) (path a (j+1))=false →
      y a=∑ i,lam a j i • z j (path a (j+1)) (tri a j) i) →
    ∀ (L : ℕ→ℕ),
    (∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j) →
    (∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap) →
    (∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=false→(Fintype.card {a : Q //path a (j+1)=i}:ℝ)≤2*q/(b:ℝ)^j) →
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true → Fintype.card {a : Q //path a (j+1)=i}≤B) →
    ∀ (A : ℝ), 0≤A → ∀ (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
      ENNReal.ofReal (G*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₀,hC₀,hUnion⟩ := actualSimplexUnion_from_Honzik hHon
  obtain ⟨D₀,hD₀,hCost₀⟩ := mikhlin_local_log_cost hd S hC₀
  let D := max D₀ (Real.sqrt (B:ℝ))
  have hD : 1≤D := hD₀.trans (le_max_left _ _)
  have hCost (M : ℝ) (hM : 1≤M) : Real.sqrt (S:ℝ)*C₀*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*M^(γ d/2) :=
    (hCost₀ M hM).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  obtain ⟨G,hG,hRec⟩ := actual_symbol_hierarchy_sharp_given_receivers hd hb hcap hC
  refine ⟨G*D,by positivity,?_⟩
  intro Q instQ I instI q J hq hJ y C leaf par path hpath hEnd z hz hVert tri lam hlam hsum hy L hcross hbranch hL hCard hLeafCard A hA m hm u
  let P (j : ℕ) (i : I j) := if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i)
  have hP (j : ℕ) (i : I j) : MeasurableSet (P j i) := by
    unfold P
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact (actualCrossMask_open (C j i)).measurableSet
  have hroot : ∀ i,P 0 i=univ := by intro i; simp [P]
  have hleaf : ∀ a,P (J+1) (path a (J+1))=∅ := by intro a; simp [P,hEnd a]
  let T (a : Q) := actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))
  let loc (a : Q) (j : ℕ) :=
    if j≤J then
      if leaf (j+1) (path a (j+1)) then T a
      else actualSimplexPullback (z j (path a (j+1)) (tri a j)) (lam a j) (hlam a j) (hsum a j) A (m a) (hm a)
    else zeroActualSymbol (d+1)
  have hloc (a : Q) (j : ℕ) (hj : j≤J) : ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉P (j+1) (path a (j+1)) →
      (T a).m ξ=(loc a j).m ξ := by
    cases H : leaf (j+1) (path a (j+1))
    · have HH := actualMikhlin_simplex_off_cross (z j (path a (j+1)) (tri a j))
        (hVert j _ _ H) (lam a j) (hlam a j) (hsum a j) (y a) (hy a j H) A (m a) (hm a)
      simpa [P,T,loc,hj,H] using! HH
    · simp [loc,hj,H]
  let K (j : ℕ) := if j≤J then D*A*(2*q/(b:ℝ)^j)^(γ d/2) else 0
  have hK (j : ℕ) : 0≤K j := by
    unfold K
    split_ifs
    · have HM : 0≤2*q/(b:ℝ)^j := by positivity
      exact mul_nonneg (mul_nonneg (by linarith) hA) (Real.rpow_nonneg HM _)
    · rfl
  have hLocal (j : ℕ) (i : I (j+1)) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //path a (j+1)=i},‖actualFourierMultiplier (loc a.val j) v x‖ₑ)≤
        ENNReal.ofReal (K j)*ENNReal.ofReal ‖v‖ := by
    by_cases hj : j≤J
    · let M := 2*q/(b:ℝ)^j
      have hM : 1≤M := by
        unfold M
        rw [one_le_div (by positivity)]
        have HH := pow_le_pow_right₀ (show 1≤(b:ℝ) by exact_mod_cast (show 1≤b by omega)) hj
        linarith
      have hMP : 1≤M^(γ d/2) := Real.one_le_rpow hM (by linarith [(tree_exponents_order hd).1])
      cases H : leaf (j+1) i
      · have hLm := hUnion (fun a : {a : Q //path a (j+1)=i}=>tri a.val j) (z j i) (hz j i)
          (fun a=>lam a.val j) (fun a=>hlam a.val j) (fun a=>hsum a.val j) A hA
          (fun a=>m a.val) (fun a=>hm a.val) M (hCard j hj i H) v
        have he (a : {a : Q //path a (j+1)=i}) :
            actualFourierMultiplier (loc a.val j) v=actualFourierMultiplier
              (actualSimplexPullback (z j i (tri a.val j)) (lam a.val j) (hlam a.val j) (hsum a.val j) A (m a.val) (hm a.val)) v := by
          simp [loc,hj,a.property,H]
        simp_rw [he]
        refine hLm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have Hcost := mul_le_mul_of_nonneg_right (hCost M hM) hA
        simp only [Fintype.card_fin]
        unfold K
        rw [if_pos hj]
        change Real.sqrt (S:ℝ)*C₀*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*A*M^(γ d/2)
        linarith [show Real.sqrt (S:ℝ)*C₀*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)*A =
          Real.sqrt (S:ℝ)*C₀*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2) by ring,
          show D*M^(γ d/2)*A=D*A*M^(γ d/2) by ring]
      · have he (a : {a : Q //path a (j+1)=i}) : loc a.val j=T a.val := by simp [loc,hj,a.property,H]
        simp_rw [he]
        refine (actualSymbol_bounded_family_bound (hLeafCard j hj i H) (fun a : {a : Q //path a (j+1)=i}=>T a.val) A hA (fun _=>le_rfl) v).trans ?_
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        unfold K
        rw [if_pos hj]
        change Real.sqrt (B:ℝ)*A≤D*A*M^(γ d/2)
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hA).trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hA) hMP)
    · simp only [loc,if_neg hj,K]
      rw [actualZero_family_bound]
      simp
  have hEnv (j : ℕ) (i : I (j+1)) : ∃ e : ActualL2 (d+1)→ActualRealL2 (d+1),
      (∀ h,‖e h‖≤K j*‖h‖) ∧
      ∀ a : {a : Q //path a (j+1)=i},∀ h,∀ᵐ x : DVec (d+1) ∂volume,
        ‖actualFourierMultiplier (loc a.val j) h x‖≤e h x :=
    actualFamilyEnvelope_of_bound (fun a : {a : Q //path a (j+1)=i}=>loc a.val j) (K j) (hK j) (hLocal j i)
  choose env hEnvNorm hEnvDom using hEnv
  have hDom (a : Q) (j : ℕ) (h : ActualL2 (d+1)) : ∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFourierMultiplier (loc a j) h x‖≤env j (path a (j+1)) h x :=
    hEnvDom j (path a (j+1)) ⟨a,rfl⟩ h
  have H := hRec q J hq hJ T loc P par hP hroot path hpath hleaf hloc L hcross hbranch hL
    env K (D*A) (mul_nonneg (by linarith) hA) hK
    (fun j hj=>by simp [K,hj]) (fun j _=>hEnvNorm j) hDom u
  change actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (T a) u x‖ₑ) ≤ _
  convert H using 2
  ring

end
end R411

end

/-! ## R411.MikhlinGeometryStatement -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2800000

/-- All explicit geometric, and only geometric, data needed from the
synchronous partition tree and bounded-complexity simplex triangulation.
No operator inequality, Fourier multiplier estimate, or target conclusion
is an input field. Its existence is NOT claimed by this definition. -/
structure ActualMikhlinTreeData (d b bcap S B : ℕ) (Ccross q : ℝ) (Q : Type) [Fintype Q]
    (y : Q→DVec d) where
  J : ℕ
  hJ : (b:ℝ)^J≤q
  I : ℕ→Type
  instI : ∀ j,Fintype (I j)
  C : ∀ j,I j→Set (DVec d)
  leaf : ∀ j,I j→Bool
  par : ∀ j,I (j+1)→I j
  path : Q→∀ j,I j
  hpath : ∀ a j,par j (path a (j+1))=path a j
  hEnd : ∀ a,leaf (J+1) (path a (J+1))=true
  z : ∀ j,I (j+1)→Fin S→Fin (d+1)→DVec d
  hz : ∀ j i s,AffineIndependent ℝ (z j i s)
  hVert : ∀ j i s,leaf (j+1) i=false→∀ l,z j i s l∈closure (interior (C (j+1) i))
  tri : Q→ℕ→Fin S
  lam : Q→ℕ→Fin (d+1)→ℝ
  hlam : ∀ a j i,0≤lam a j i
  hsum : ∀ a j,∑ i,lam a j i=1
  hy : ∀ a j,leaf (j+1) (path a (j+1))=false→y a=∑ i,lam a j i • z j (path a (j+1)) (tri a j) i
  L : ℕ→ℕ
  hcross : letI := instI; ∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j
  hbranch : letI := instI; ∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap
  hL : ∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))
  hCard : ∀ j≤J,∀ i : I (j+1),leaf (j+1) i=false→(Fintype.card {a : Q //path a (j+1)=i}:ℝ)≤2*q/(b:ℝ)^j
  hLeafCard : ∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true→Fintype.card {a : Q //path a (j+1)=i}≤B

/-- Explicit geometric theorem still required: for fixed d, the tree and
simplex parameters are uniform, and valid configurations approximate every
point of the normalized [-1,1] chart. This is a precisely typed receiver
for the geometric existence+density part of the paper, NOT a proof of that
external result. All constraints concern finite labelled points, affine
simplices, crossing counts, path structure and cardinality only. -/
def ActualMikhlinGeometricDensity (d : ℕ) : Prop :=
  ∃ (b bcap S B : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<S ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤1)→
      y∈closure {z : Q→DVec d|Nonempty (ActualMikhlinTreeData d b bcap S B Ccross q Q z)}

theorem actualMikhlinChartUpper_of_geometry_Honzik {d : ℕ} (hd : 2≤d)
    (hGeo : ActualMikhlinGeometricDensity d) (hHon : ActualHonzikLocalBound (d+1)) :
    ActualMikhlinChartUpper d := by
  obtain ⟨b,bcap,S,B,Ccross,hb,hcap,hS,hC,hGeo'⟩ := hGeo
  obtain ⟨G,hG,hT⟩ := actualMikhlin_chart_bounded_leaves_from_geometry_Honzik (B:=B) hd hb hcap hS hC hHon
  apply actualMikhlinChartUpper_of_dense d G hG
  intro Q instQ q hq hc
  refine ⟨{z : Q→DVec d|Nonempty (ActualMikhlinTreeData d b bcap S B Ccross q Q z)},hGeo' q hq hc,?_⟩
  intro y hy A m hm u
  have D := Classical.choice hy
  letI := D.instI
  rcases isEmpty_or_nonempty Q with h|h
  · haveI := h
    simp [actualOutputLp]
  have hA : 0≤A := (actualMikhlinSymbol A (m (Classical.choice h)) (hm (Classical.choice h))
        (actualChartDirection (y (Classical.choice h)))).C_nonneg
  exact hT q D.J hq D.hJ y D.C D.leaf D.par D.path D.hpath D.hEnd
    D.z D.hz D.hVert D.tri D.lam D.hlam D.hsum D.hy D.L D.hcross D.hbranch D.hL D.hCard D.hLeafCard A hA m hm u

/-- Exact original Theorem 1.2, conditional on the two explicitly named
external inputs. All label, dimension, cardinality, symbols and L²-input
quantifiers are exactly those of PaperMikhlinTheorem. The lower branch
is proved unconditionally; no hypothesis reproduces the upper theorem. -/
theorem paper_mikhlin_from_geometry_Honzik
    (hGeo : ∀ d : ℕ,2≤d→ActualMikhlinGeometricDensity d)
    (hHon : ∀ d : ℕ,2≤d→ActualHonzikLocalBound (d+1)) : PaperMikhlinTheorem :=
  ⟨actualMikhlin_global_upper_from_chart (fun d hd=>actualMikhlinChartUpper_of_geometry_Honzik hd (hGeo d hd) (hHon d hd)),
    paper_mikhlin_lower⟩

end
end R411

end

/-! ## R411.PositiveBandlimitedKernel -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 3800000

def realSchwartzOfCompact (f : ℝ→ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcs : HasCompactSupport f) : 𝓢(ℝ,ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g : ℝ→ℝ := fun x=>‖x‖^k*‖iteratedFDeriv ℝ j f x‖
    have hg : Continuous g := (continuous_norm.pow k).mul ((hf.continuous_iteratedFDeriv (m:=j) (by exact_mod_cast (le_top:(j:ℕ∞)≤⊤))).norm)
    have hcs' : HasCompactSupport (iteratedFDeriv ℝ j f) := hcs.iteratedFDeriv j
    obtain ⟨C,hC⟩ := hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x=>?_⟩
    by_cases hx : x∈tsupport (iteratedFDeriv ℝ j f)
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j f x=0 := Function.notMem_support.mp (fun hh=>hx (subset_tsupport _ hh))
      simp [hzero]

lemma schwartzReal_hasTemperateGrowth (f : 𝓢(ℝ,ℂ)) : (f:ℝ→ℂ).HasTemperateGrowth := by
  refine ⟨f.smooth',fun n=>⟨0,SchwartzMap.seminorm ℝ 0 n f,fun x=>?_⟩⟩
  simpa using! SchwartzMap.le_seminorm ℝ 0 n f x

def schwartzRealMul (f g : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (schwartzReal_hasTemperateGrowth g) f

lemma schwartzRealMul_apply (f g : 𝓢(ℝ,ℂ)) (x : ℝ) :
    schwartzRealMul f g x=f x*g x := rfl

lemma real_fourier_bilinear {f g : ℝ→ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ,𝓕 f ξ*g ξ)=∫ x,f x*𝓕 g x := by
  have he : (innerₗ ℝ).flip=innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg
  simpa [FourierTransform.fourier, Real.instFourierTransform,he,smul_eq_mul] using! H

lemma real_fourier_realinput_conj {g : ℝ→ℂ} (hg : ∀ x,star (g x)=g x) (t : ℝ) :
    𝓕 g (-t)=star (𝓕 g t) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  change _= (starRingEnd ℂ) (∫ v : ℝ, Complex.exp (↑(-2*Real.pi*v*t)*Complex.I) • g v)
  rw [← integral_conj]
  congr 1
  funext x
  simp only [smul_eq_mul,map_mul,← Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal]
  change Complex.exp (↑(-2*Real.pi*x*(-t))*Complex.I)*g x=
    Complex.exp (↑(-2*Real.pi*x*t)*(-Complex.I))*star (g x)
  rw [hg]
  congr 2
  push_cast
  ring

/-- The Fourier transform of the product of a real-line Fourier transform
with its reflection is the translate autocorrelation; proof is genuine
Fubini and Fourier inversion on Schwartz functions. -/
lemma real_fourier_autocorrelation (g : 𝓢(ℝ,ℂ)) (w : ℝ) :
    𝓕 (fun t=>𝓕 (g:ℝ→ℂ) t*𝓕 (g:ℝ→ℂ) (-t)) w=
      ∫ s, g s*g (s+w) := by
  let G : 𝓢(ℝ,ℂ) := SchwartzMap.fourierTransformCLM ℂ g
  let e (t : ℝ) := Complex.exp (↑(-2*Real.pi*t*w)*Complex.I)
  let h (t : ℝ) := e t*G (-t)
  have hG : Integrable (fun t=>G (-t)) := G.integrable.comp_neg
  have he (t : ℝ) : ‖e t‖=1 := by
    unfold e
    rw [Complex.norm_exp]
    simp
  have hI : Integrable h := by
    apply hG.norm.mono' (by unfold h e; fun_prop)
    filter_upwards [] with t
    simp [h,norm_mul,he]
  have H := real_fourier_bilinear g.integrable hI
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hEq : (fun t : ℝ=>Complex.exp (↑(-2*Real.pi*t*w)*Complex.I) •
      (𝓕 (g:ℝ→ℂ) t*𝓕 (g:ℝ→ℂ) (-t)))=(fun t=>𝓕 (g:ℝ→ℂ) t*h t) := by
    funext t
    change e t*(G t*G (-t))=G t*(e t*G (-t))
    ring
  rw [hEq,H]
  congr 1
  funext s
  congr 1
  have Hshift : 𝓕 h s=𝓕 (fun t=>G (-t)) (s+w) := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
    congr 1
    funext t
    simp only [h,e,smul_eq_mul,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Hshift]
  change _=g (s+w)
  -- Actual inverse transform of G is g, with reflection on physical t.
  rw [show (fun t : ℝ=>G (-t))=𝓕⁻ (g:ℝ→ℂ) by
    funext t; exact (Real.fourierInv_eq_fourier_neg (g:ℝ→ℂ) t).symm]
  rw [Continuous.fourier_fourierInv_eq g.continuous g.integrable G.integrable]

/-- A true nonnegative smooth bandlimited averaging kernel. -/
structure ActualPositiveBandlimitedKernel where
  ψ : 𝓢(ℝ,ℂ)
  realNonneg : ∀ t,ψ t=Complex.ofReal (ψ t).re ∧ 0≤(ψ t).re
  even : ∀ t,ψ (-t)=ψ t
  mass : (∫ t,ψ t)=1
  positiveNearZero : ∃ δ η : ℝ,0<δ ∧ 0<η ∧ ∀ t,|t|≤δ→η≤(ψ t).re
  bandlimit : ∀ ξ : ℝ,1 < |ξ|→𝓕 (ψ:ℝ→ℂ) ξ=0


lemma actualPositiveBandlimitedKernel_of_raw (P : 𝓢(ℝ,ℂ))
    (hP : ∀ t,P t=Complex.ofReal (P t).re)
    (hPnon : ∀ t,0≤(P t).re) (hPeven : ∀ t,P (-t)=P t)
    (hP0 : 0<(P 0).re) (hband : ∀ ξ : ℝ,1 < |ξ|→𝓕 (P:ℝ→ℂ) ξ=0) :
    Nonempty ActualPositiveBandlimitedKernel := by
  let I : ℝ := ∫ t : ℝ,(P t).re
  have hI : 0<I := integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp P.continuous) (Complex.reCLM.integrable_comp P.integrable)
    (fun t=>hPnon t) hP0.ne'
  let ψ : 𝓢(ℝ,ℂ) := ((I:ℂ)⁻¹)•P
  have hψ (t : ℝ) : ψ t=Complex.ofReal (I⁻¹*(P t).re) := by
    rw [SchwartzMap.smul_apply,smul_eq_mul]
    nth_rw 1 [hP t]
    rw [← Complex.ofReal_inv,← Complex.ofReal_mul]
  have hψ0 : 0<(ψ 0).re := by
    rw [hψ,Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr hI) hP0
  refine ⟨⟨ψ,?_,?_,?_,?_,?_⟩⟩
  · intro t
    rw [hψ,Complex.ofReal_re]
    exact ⟨rfl,mul_nonneg (inv_nonneg.mpr hI.le) (hPnon t)⟩
  · intro t
    change (I:ℂ)⁻¹*P (-t)=(I:ℂ)⁻¹*P t
    rw [hPeven]
  · have hIP : (∫ t,P t)=(I:ℂ) := by
      unfold I
      rw [← integral_complex_ofReal]
      congr 1
      funext t
      exact hP t
    change (∫ t,(I:ℂ)⁻¹*P t)=1
    rw [integral_const_mul,hIP,inv_mul_cancel₀ (by exact_mod_cast hI.ne')]
  · let η := (ψ 0).re/2
    have hη : 0<η := half_pos hψ0
    have hη' : η<(ψ 0).re := by dsimp [η]; linarith
    have hcont : Continuous (fun t=>(ψ t).re) := Complex.continuous_re.comp ψ.continuous
    have H : {t : ℝ|η<(ψ t).re}∈nhds 0 := (hcont.tendsto 0) (Ioi_mem_nhds hη')
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp H
    refine ⟨δ/2,η,by positivity,hη,fun t ht=>le_of_lt (hball ?_)⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    linarith
  · intro ξ hξ
    have Hraw := hband ξ hξ
    have Hψ : (ψ:ℝ→ℂ)=(I:ℂ)⁻¹ • (P:ℝ→ℂ) := rfl
    rw [Hψ]
    -- Scalar homogeneity of the actual Fourier integral.
    rw [Real.fourier_real_eq_integral_exp_smul] at Hraw ⊢
    simp_rw [Pi.smul_apply,smul_eq_mul,show ∀ t : ℝ,Complex.exp (↑(-2*Real.pi*t*ξ)*Complex.I)*((I:ℂ)⁻¹*P t)=
      (I:ℂ)⁻¹*(Complex.exp (↑(-2*Real.pi*t*ξ)*Complex.I)*P t) by intro t; ring]
    rw [integral_const_mul]
    simp only [smul_eq_mul] at Hraw
    rw [Hraw,mul_zero]

/-- Construct the actual averaging kernel used in the paper: take the
squared modulus of the Fourier transform of a real compactly supported
smooth bump, and normalize its nonzero real mass. The true Fourier support
is contained in [-1,1], not a stipulated abstract cutoff. -/
theorem actualPositiveBandlimitedKernel_exists : Nonempty ActualPositiveBandlimitedKernel := by
  let b : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let g : 𝓢(ℝ,ℂ) := realSchwartzOfCompact (fun t=>Complex.ofReal (b t))
    (Complex.ofRealCLM.contDiff.comp b.contDiff) (b.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hg (t : ℝ) : g t=Complex.ofReal (b t) := rfl
  have hg0 : g 0=1 := by rw [hg,b.one_of_mem_closedBall (by simp [b])]; norm_num
  have hgs (t : ℝ) : star (g t)=g t := by simp [hg]
  have hsupport (t : ℝ) (ht : 1/2≤|t|) : g t=0 := by
    rw [hg,b.zero_of_le_dist (by simpa [Real.dist_eq,b] using! ht),Complex.ofReal_zero]
  let F : 𝓢(ℝ,ℂ) := SchwartzMap.fourierTransformCLM ℂ g
  let Fneg : 𝓢(ℝ,ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E:=ℝ)) F
  have hFn (t : ℝ) : Fneg t=F (-t) := rfl
  let P := schwartzRealMul F Fneg
  have hP (t : ℝ) : P t=Complex.ofReal (‖F t‖^2) := by
    rw [schwartzRealMul_apply,hFn]
    change F t * 𝓕 (g:ℝ→ℂ) (-t)=_
    rw [real_fourier_realinput_conj hgs]
    change F t*star (F t)=_
    rw [Complex.ofReal_pow]
    exact Complex.mul_conj' (F t)
  have hPeven (t : ℝ) : P (-t)=P t := by
    change F (-t)*Fneg (-t)=F t*Fneg t
    rw [hFn,hFn,neg_neg,mul_comm]
  have hF0 : 0<(F 0).re := by
    change 0<(𝓕 (g:ℝ→ℂ) 0).re
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h0 : (fun t : ℝ=>Complex.exp (↑(-2*Real.pi*t*0)*Complex.I) • g t) =
        fun t=>Complex.ofReal (b t) := by funext t; simp [hg]
    rw [h0,integral_complex_ofReal,Complex.ofReal_re]
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero b.continuous b.hasCompactSupport b.nonneg'
    have H : b 0=1 := b.one_of_mem_closedBall (by simp [b])
    rw [H]
    norm_num
  have hP0 : 0<(P 0).re := by
    rw [hP,Complex.ofReal_re]
    have H : F 0≠0 := by intro h; rw [h,Complex.zero_re] at hF0; linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr H)
  have hPP (t : ℝ) : P t=Complex.ofReal (P t).re := by rw [hP t,Complex.ofReal_re]
  have hPnon (t : ℝ) : 0≤(P t).re := by rw [hP t,Complex.ofReal_re]; exact sq_nonneg _
  have Hraw (ξ : ℝ) (hξ : 1 < |ξ|) : 𝓕 (P:ℝ→ℂ) ξ=0 := by
    change 𝓕 (fun t=>𝓕 (g:ℝ→ℂ) t*𝓕 (g:ℝ→ℂ) (-t)) ξ=0
    rw [real_fourier_autocorrelation g ξ]
    have Hzero (s : ℝ) : g s*g (s+ξ)=0 := by
      by_cases H : 1/2≤|s|
      · rw [hsupport s H,zero_mul]
      · have H' : 1/2≤|s+ξ| := by
          have Htri : |ξ|≤|s|+|s+ξ| := by
            have HH := abs_sub (s+ξ) s
            rw [show (s+ξ)-s=ξ by ring] at HH
            linarith
          linarith
        rw [hsupport (s+ξ) H',mul_zero]
    simp_rw [Hzero,integral_zero]
  exact actualPositiveBandlimitedKernel_of_raw P hPP hPnon hPeven hP0 Hraw

end
end R411

end

/-! ## R411.ActualSmoothLocalization -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 1600000

def actualTailCoords {d : ℕ} (ξ : DVec (d+1)) : DVec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j=>ξ j.succ)

lemma actualChartFrequency_tail {d : ℕ} (ξ : DVec (d+1)) :
    actualChartFrequency (ξ 0) (actualTailCoords ξ)=ξ := by
  apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).injective
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · rfl

lemma actualChartVec_coord {d : ℕ} (y : DVec d) :
    chartVec (fun j=>y j)=(fun i=>actualChartDirection y i) := rfl

lemma actual_dotP_eq_inner {n : ℕ} (ξ v : DVec n) :
    dotP (fun i=>ξ i) (fun i=>v i)=inner ℝ ξ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotP,dotProduct,mul_comm]

lemma actualCrossMask_pos_smul {d : ℕ} (C : Set (DVec d)) (c : ℝ) (hc : 0<c)
    (ξ : DVec (d+1)) : c•ξ∈actualCrossMask C↔ξ∈actualCrossMask C := by
  constructor
  · rintro ⟨y,hy,z,hz,hyneg,hzpos⟩
    rw [actualChartEval_eq_inner,real_inner_smul_left] at hyneg hzpos
    exact ⟨y,hy,z,hz,by rw [actualChartEval_eq_inner]; exact neg_of_mul_neg_right hyneg hc.le,
      by rw [actualChartEval_eq_inner]; exact pos_of_mul_pos_right hzpos hc.le⟩
  · rintro ⟨y,hy,z,hz,hyneg,hzpos⟩
    rw [actualChartEval_eq_inner] at hyneg hzpos
    exact ⟨y,hy,z,hz,by rw [actualChartEval_eq_inner,real_inner_smul_left]; exact mul_neg_of_pos_of_neg hc hyneg,
      by rw [actualChartEval_eq_inner,real_inner_smul_left]; exact mul_pos hc hzpos⟩

/-- The actual paper high cone lies in the actual interior-crossing mask
at every nonzero Fourier frequency, not only unit frequencies. -/
theorem actualHighCone_cross_all {d : ℕ} {C : Set (DVec d)} {y : DVec d}
    {s δ : ℝ} (hy : ∀ j,|y j|≤2) (hδ0 : 0<δ) (hδ1 : δ≤1)
    (hδs : δ≤ s) (hball : Metric.ball y s⊆interior C)
    (ξ : DVec (d+1)) (hξ : ξ≠0)
    (h : |inner ℝ ξ (actualChartDirection y)|≤coneEps d*δ*‖actualChartDirection y‖*‖ξ‖) :
    ξ∈actualCrossMask C := by
  let c := ‖ξ‖⁻¹
  have hc : 0<c := inv_pos.mpr (norm_pos_iff.mpr hξ)
  let η := c•ξ
  have hη : ‖η‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)
  have hH : |inner ℝ η (actualChartDirection y)|≤coneEps d*δ*‖actualChartDirection y‖*‖η‖ := by
    rw [hη,mul_one]
    change |inner ℝ (c•ξ) (actualChartDirection y)|≤_
    rw [real_inner_smul_left,abs_mul,abs_of_pos hc]
    calc
      _ ≤ c*(coneEps d*δ*‖actualChartDirection y‖*‖ξ‖) := mul_le_mul_of_nonneg_left h hc.le
      _ = _ := by
        have H : c*‖ξ‖=1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)
        calc
          _ = (c*‖ξ‖)*(coneEps d*δ*‖actualChartDirection y‖) := by ring
          _ = _ := by rw [H,one_mul]
  let a := η 0
  let ζ := actualTailCoords η
  have hunit : a^2+normSq (fun i=>ζ i)=1 := by
    have H := eucNorm_sq (fun i=>η i)
    rw [eucNorm_eq_actual η,hη,one_pow] at H
    calc
      _ = normSq (fun i=>η i) := by
        unfold normSq dotP a ζ actualTailCoords
        rw [Fin.sum_univ_succ]
        simp [pow_two]
      _ = 1 := H.symm
  have hηcoords : Fin.cons a (fun j=>ζ j)=(fun i=>η i) := by
    funext i
    refine Fin.cases rfl (fun j=>rfl) i
  have hcone : inHighCone (fun j=>y j) δ (Fin.cons a (fun j=>ζ j)) := by
    unfold inHighCone
    rw [hηcoords,actualChartVec_coord,actual_dotP_eq_inner,eucNorm_eq_actual,eucNorm_eq_actual]
    exact hH
  have H := actual_highCone_cross hy hδ0 hδ1 hδs hball hunit hcone
  rw [show actualChartFrequency a ζ=η from actualChartFrequency_tail η] at H
  exact (actualCrossMask_pos_smul C c hc ξ).mp H

/-- Actual smooth multiplier, with genuine bandlimited Schwartz Fourier
transform from the paper's chosen positive kernel. -/
def actualSmoothSymbol {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n) (r : ℝ) : ActualSymbol n where
  m ξ := 𝓕 (P.ψ:ℝ→ℂ) (r*inner ℝ ξ v)
  C := SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fourierTransformCLM ℂ P.ψ)
  measurable := (SchwartzMap.fourierTransformCLM ℂ P.ψ).continuous.measurable.comp (by fun_prop)
  bound ξ := SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.fourierTransformCLM ℂ P.ψ) _

/-- True radial low cutoff: value one on the closed unit ball and bounded
measurable smooth scalar profile. Its actual existence is elementary. -/
structure ActualLowCutoff where
  χ : ℝ→ℂ
  measurable : Measurable χ
  bound : ∀ t,‖χ t‖≤1
  one : ∀ t≤1,0≤t→χ t=1

def actualSmoothLowSymbol {d : ℕ} (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    (y : DVec d) (r δ : ℝ) : ActualSymbol (d+1) where
  m ξ := (actualSmoothSymbol P (actualChartDirection y) r).m ξ *
    χ.χ (r*(coneEps d*δ*‖actualChartDirection y‖*‖ξ‖))
  C := (actualSmoothSymbol P (actualChartDirection y) r).C
  measurable := (actualSmoothSymbol P (actualChartDirection y) r).measurable.mul (χ.measurable.comp (by fun_prop))
  bound ξ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ((actualSmoothSymbol P (actualChartDirection y) r).bound ξ) (norm_nonneg _)).trans
      (mul_le_of_le_one_right (actualSmoothSymbol P (actualChartDirection y) r).C_nonneg (χ.bound _))

/-- Exact genuine smooth-average multiplier identity off the real cell
crossing mask. Zero frequency is handled separately, not falsely claimed
to cross an interior. -/
theorem actualSmoothLow_off_cross {d : ℕ} (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    {C : Set (DVec d)} {y : DVec d} {r δ s : ℝ} (hr : 0<r)
    (hy : ∀ j,|y j|≤2) (hδ0 : 0<δ) (hδ1 : δ≤1) (hδs : δ≤ s)
    (hball : Metric.ball y s⊆interior C) (ξ : DVec (d+1))
    (hξ : ξ∉actualCrossMask C) :
    (actualSmoothSymbol P (actualChartDirection y) r).m ξ=(actualSmoothLowSymbol P χ y r δ).m ξ := by
  let v := actualChartDirection y
  have harg : 0≤r*(coneEps d*δ*‖v‖*‖ξ‖) := by
    exact mul_nonneg hr.le (mul_nonneg (mul_nonneg (mul_nonneg (coneEps_pos d).le hδ0.le) (norm_nonneg _)) (norm_nonneg _))
  by_cases H : r*(coneEps d*δ*‖v‖*‖ξ‖)≤1
  · change _=_*χ.χ (r*(coneEps d*δ*‖v‖*‖ξ‖))
    rw [χ.one _ H harg,mul_one]
  have hne : ξ≠0 := by intro he; apply H; simp [he]
  have hLarge : 1 < |r*inner ℝ ξ v| := by
    by_contra HH
    push_neg at HH
    apply hξ
    apply actualHighCone_cross_all hy hδ0 hδ1 hδs hball ξ hne
    rw [abs_mul,abs_of_pos hr] at HH
    exact le_of_mul_le_mul_left (HH.trans (le_of_lt (lt_of_not_ge H))) hr
  change 𝓕 (P.ψ:ℝ→ℂ) (r*inner ℝ ξ v)=
    𝓕 (P.ψ:ℝ→ℂ) (r*inner ℝ ξ v)*χ.χ (r*(coneEps d*δ*‖v‖*‖ξ‖))
  rw [P.bandlimit _ hLarge,zero_mul]

end
end R411

end

/-! ## R411.ActualSmoothConvolution -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2200000

def actualSmoothKernel (P : ActualPositiveBandlimitedKernel) (r : ℝ) (t : ℝ) : ℂ :=
  (r:ℂ)⁻¹ * P.ψ (t/r)

lemma actualSmoothKernel_integrable (P : ActualPositiveBandlimitedKernel) {r : ℝ} (hr : 0<r) :
    Integrable (actualSmoothKernel P r) :=
  (P.ψ.integrable.comp_div hr.ne').const_mul _

lemma actualSmoothKernel_measurable (P : ActualPositiveBandlimitedKernel) (r : ℝ) :
    Measurable (actualSmoothKernel P r) := by
  unfold actualSmoothKernel
  exact measurable_const.mul (P.ψ.continuous.measurable.comp (by fun_prop))

/-- Genuine scaling law for the actual one-dimensional Fourier transform,
with the physical kernel r^{-1} ψ(t/r). -/
lemma actualSmoothKernel_fourier (P : ActualPositiveBandlimitedKernel) {r : ℝ} (hr : 0<r) (s : ℝ) :
    𝓕 (actualSmoothKernel P r) s=𝓕 (P.ψ:ℝ→ℂ) (r*s) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  let g (t : ℝ) := Complex.exp (↑(-2*Real.pi*t*(r*s))*Complex.I)*P.ψ t
  have H : (fun t : ℝ=>Complex.exp (↑(-2*Real.pi*t*s)*Complex.I) • actualSmoothKernel P r t)=
      fun t=>(r:ℂ)⁻¹*g (t/r) := by
    funext t
    unfold actualSmoothKernel g
    rw [smul_eq_mul]
    have E : -2*Real.pi*(t/r)*(r*s)=-2*Real.pi*t*s := by field_simp <;> ring
    rw [E]
    ring
  rw [H,integral_const_mul,Measure.integral_comp_div,abs_of_pos hr,Complex.real_smul]
  change (r:ℂ)⁻¹*((r:ℂ)*∫ y,g y)=(∫ t,g t)
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hr.ne'),one_mul]

/-- The true Schwartz averaging kernel is pointwise dominated by the
already verified physical Poisson envelope uniformly over all radii. -/
theorem actualSmoothKernel_poissonEnvelope (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ r : ℝ,0<r→∀ t,‖actualSmoothKernel P r t‖≤K*poissonEnvelope r t := by
  let S₀ := SchwartzMap.seminorm ℝ 0 0 P.ψ
  let S₂ := SchwartzMap.seminorm ℝ 2 0 P.ψ
  let K := 1+S₀+S₂
  have hS₀ : 0≤S₀ := apply_nonneg _ _
  have hS₂ : 0≤S₂ := apply_nonneg _ _
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro r hr t
  have H₀ := SchwartzMap.norm_le_seminorm ℝ P.ψ (t/r)
  have H₂ := SchwartzMap.norm_pow_mul_le_seminorm ℝ P.ψ 2 (t/r)
  have H : ‖P.ψ (t/r)‖*(1+(t/r)^2)≤K := by
    rw [Real.norm_eq_abs,sq_abs] at H₂
    unfold K S₀ S₂
    linarith [show ‖P.ψ (t/r)‖*(1+(t/r)^2)= ‖P.ψ (t/r)‖+(t/r)^2*‖P.ψ (t/r)‖ by ring]
  have H' : ‖P.ψ (t/r)‖*(r^2+t^2)≤K*r^2 := by
    calc
      _ = (‖P.ψ (t/r)‖*(1+(t/r)^2))*r^2 := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right H (sq_nonneg _)
  unfold actualSmoothKernel poissonEnvelope
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  rw [← div_eq_inv_mul,← mul_div_assoc]
  apply (div_le_div_iff₀ hr (by positivity : 0<r^2+t^2)).mpr
  simpa only [mul_assoc,pow_two] using! H'

/-- Genuine physical smooth convolution equals the actual completed
Fourier multiplier on every L² input. -/
theorem actualSmoothMultiplier_eq_physical {n : ℕ} (P : ActualPositiveBandlimitedKernel)
    (v : DVec n) (r : ℝ) (hr : 0<r) (u : ActualL2 n) :
    (actualFourierMultiplier (actualSmoothSymbol P v r) u:DVec n→ℂ)=ᵐ[volume]
      actualLineConv v (actualSmoothKernel P r) u := by
  obtain ⟨K,hK,hB⟩ := actualSmoothKernel_poissonEnvelope P
  have H := lineConvSymbol_scaled_ae v r hr (actualSmoothKernel_measurable P r)
    (actualSmoothKernel_integrable P hr) K hK (hB r hr) u
  have hEq : actualFourierMultiplier (actualSmoothSymbol P v r) u=
      actualFourierMultiplier (lineConvSymbol v (actualSmoothKernel P r) (actualSmoothKernel_integrable P hr)) u := by
    apply actualFourierMultiplier_congr
    intro ξ
    change 𝓕 (P.ψ:ℝ→ℂ) (r*inner ℝ ξ v)=𝓕 (actualSmoothKernel P r) (inner ℝ v ξ)
    rw [actualSmoothKernel_fourier P hr,real_inner_comm v ξ]
  rw [hEq]
  exact H

def actualSymbolProduct {n : ℕ} (m₁ m₂ : ActualSymbol n) : ActualSymbol n where
  m ξ := m₁.m ξ*m₂.m ξ
  C := m₁.C*m₂.C
  measurable := m₁.measurable.mul m₂.measurable
  bound ξ := by rw [norm_mul]; exact mul_le_mul (m₁.bound ξ) (m₂.bound ξ) (norm_nonneg _) m₁.C_nonneg

lemma actualFourierMultiplier_product {n : ℕ} (m₁ m₂ : ActualSymbol n) (u : ActualL2 n) :
    actualFourierMultiplier (actualSymbolProduct m₁ m₂) u=
      actualFourierMultiplier m₁ (actualFourierMultiplier m₂ u) := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualSymbolProduct m₁ m₂) u,
    actualFourierMultiplier_freq_ae m₁ (actualFourierMultiplier m₂ u),
    actualFourierMultiplier_freq_ae m₂ u] with ξ h1 h2 h3
  rw [h1,h2,h3]
  exact mul_assoc _ _ _

/-- Actual positive telescope locality on the whole Fourier complement. -/
theorem actualSmoothLow_projection_identity {d : ℕ} (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    {C : Set (DVec d)} {y : DVec d} {r δ s : ℝ} (hr : 0<r)
    (hy : ∀ j,|y j|≤2) (hδ0 : 0<δ) (hδ1 : δ≤1) (hδs : δ≤ s)
    (hball : Metric.ball y s⊆interior C) (u : ActualL2 (d+1)) :
    actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection y) r)
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u)=
    actualFourierMultiplier (actualSmoothLowSymbol P χ y r δ)
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u) := by
  rw [← actualFourierProjection_complement]
  exact actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open C).measurableSet
    (Eventually.of_forall (fun ξ hξ=>actualSmoothLow_off_cross P χ hr hy hδ0 hδ1 hδs hball ξ hξ)) u

/-- Exact paper (5.3) truncated-Hilbert local identity: actual
A_{v,r}H_v agrees with actual L_{C,v,r}H_w on the original common
Fourier residual. Both actual signs and the smooth high cone are used;
there is only one fixed Hilbert transform in the local argument. -/
theorem actualSmoothHilbert_projection_identity {d : ℕ}
    (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    {C : Set (DVec d)} {y w : DVec d} {r δ s : ℝ} (hr : 0<r)
    (hy : ∀ j,|y j|≤2) (hδ0 : 0<δ) (hδ1 : δ≤1) (hδs : δ≤ s)
    (hball : Metric.ball y s⊆interior C)
    (hy' : y∈closure (interior C)) (hw : w∈closure (interior C)) (u : ActualL2 (d+1)) :
    actualFourierMultiplier (actualSymbolProduct (actualSmoothSymbol P (actualChartDirection y) r)
      (actualHilbertSymbol (actualChartDirection y)))
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u)=
    actualFourierMultiplier (actualSymbolProduct (actualSmoothLowSymbol P χ y r δ)
      (actualHilbertSymbol (actualChartDirection w)))
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u) := by
  rw [← actualFourierProjection_complement]
  apply actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open C).measurableSet
  filter_upwards [actual_inner_ne_zero_ae (actualChartDirection_nonzero y),
    actual_inner_ne_zero_ae (actualChartDirection_nonzero w)] with ξ h1 h2 hcross
  have hs := actualSignSymbol_eq_off_cross hy' hw hcross
    (by simpa only [actualChartEval_eq_inner] using! h1)
    (by simpa only [actualChartEval_eq_inner] using! h2)
  have hs' : (actualHilbertSymbol (actualChartDirection y)).m ξ=(actualHilbertSymbol (actualChartDirection w)).m ξ := by
    simpa [actualSignSymbol,actualHilbertSymbol,actualChartEval_eq_inner] using! hs
  change _*_=_*_
  rw [hs',actualSmoothLow_off_cross P χ hr hy hδ0 hδ1 hδs hball ξ hcross]

end
end R411

end

/-! ## R411.ActualSmoothMaxComparison -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2200000

def actualMagnitudeInput {n : ℕ} (f : DInput n) : DInput n := fun x=>Complex.ofReal ‖f x‖

def actualSmoothPhysicalMax {n : ℕ} (P : ActualPositiveBandlimitedKernel)
    (v : DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ //0<r},‖actualLineConv v (actualSmoothKernel P r.val) f x‖ₑ

lemma actualSmoothKernel_memLp (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    MemLp (actualSmoothKernel P r) 2 volume := by
  obtain ⟨K,hK,hB⟩ := actualSmoothKernel_poissonEnvelope P
  have hE : MemLp (poissonEnvelope r) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (show Measurable (poissonEnvelope r) by unfold poissonEnvelope; fun_prop).aestronglyMeasurable]
    simpa only [Real.norm_eq_abs,sq_abs] using! poissonEnvelope_sq_integrable r hr
  exact (hE.const_mul K).mono' (actualSmoothKernel_measurable P r).aestronglyMeasurable
    (Eventually.of_forall (fun t=>hB r hr t))

lemma actualSmoothKernel_real_nonnegative (P : ActualPositiveBandlimitedKernel) (r t : ℝ) (hr : 0<r) :
    actualSmoothKernel P r t=Complex.ofReal (r⁻¹*(P.ψ (t/r)).re) ∧
      0≤r⁻¹*(P.ψ (t/r)).re := by
  constructor
  · unfold actualSmoothKernel
    rw [(P.realNonneg (t/r)).1,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_re]
  · exact mul_nonneg (inv_nonneg.mpr hr.le) (P.realNonneg _).2

/-- Uniform pointwise control of the physical smooth maximal family by
the actual centered all-radii line maximal operator. -/
theorem actualSmoothPhysicalMax_upper (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f) (x : DVec n),
      actualSmoothPhysicalMax P v f x≤ENNReal.ofReal K*actualLineMax v f x := by
  obtain ⟨K,hK,hB⟩ := actualSmoothKernel_poissonEnvelope P
  refine ⟨16*K,by positivity,?_⟩
  intro n v f hf x
  unfold actualSmoothPhysicalMax
  apply iSup_le
  intro r
  unfold actualLineConv
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ t,ENNReal.ofReal K*(ENNReal.ofReal (poissonEnvelope r.val t)*‖f (x-t•v)‖ₑ) := by
      apply lintegral_mono
      intro t
      change ‖actualSmoothKernel P r.val t*f (x-t•v)‖ₑ≤ENNReal.ofReal K*(ENNReal.ofReal (poissonEnvelope r.val t)*‖f (x-t•v)‖ₑ)
      rw [enorm_mul,← ofReal_norm,← mul_assoc,← ENNReal.ofReal_mul hK.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB r.val r.property t)) _
    _ = ENNReal.ofReal K*(∫⁻ t,ENNReal.ofReal (poissonEnvelope r.val t)*‖f (x-t•v)‖ₑ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal K*(16*actualLineMax v f x) := mul_le_mul_right (poissonEnvelope_line_bound v r.val r.property hf x) _
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]; norm_num; ring

/-- Every true centered line average is bounded below by a fixed fraction
of the genuine positive smooth convolution on |f| at the rescaled radius.
The initial L² fiber hypothesis holds a.e. for every true L² input and
every nonzero direction, already formally established. -/
theorem actualSmoothPhysicalMax_lower (P : ActualPositiveBandlimitedKernel) :
    ∃ c : ℝ,0<c ∧ ∀ {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume),
      ENNReal.ofReal c*actualLineMax v f x≤actualSmoothPhysicalMax P v (actualMagnitudeInput f) x := by
  obtain ⟨δ,η,hδ,hη,hnear⟩ := P.positiveNearZero
  refine ⟨2*δ*η,by positivity,?_⟩
  intro n v f x hx
  unfold actualLineMax
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro r
  let ρ := r.val/δ
  have hr : 0<r.val := r.property
  have hρ : 0<ρ := div_pos hr hδ
  let k (t : ℝ) := ρ⁻¹*(P.ψ (t/ρ)).re
  let g (t : ℝ) := ‖f (x-t•v)‖
  have hk (t : ℝ) : actualSmoothKernel P ρ t=Complex.ofReal (k t) := (actualSmoothKernel_real_nonnegative P ρ t hρ).1
  have hk0 (t : ℝ) : 0≤k t := (actualSmoothKernel_real_nonnegative P ρ t hρ).2
  have hkAbs (t : ℝ) : ‖actualSmoothKernel P ρ t‖=k t := by rw [hk,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hk0 t)]
  have hkg : Integrable (fun t=>k t*g t) := by
    have HH := (actualSmoothKernel_memLp P ρ hρ).norm.integrable_mul hx.norm
    simpa only [hkAbs,g] using! HH
  have hconv : ‖actualLineConv v (actualSmoothKernel P ρ) (actualMagnitudeInput f) x‖ₑ=
      ∫⁻ t,ENNReal.ofReal (k t*g t) := by
    unfold actualLineConv
    simp_rw [hk,actualMagnitudeInput,← Complex.ofReal_mul]
    rw [integral_complex_ofReal,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (fun t=>mul_nonneg (hk0 t) (norm_nonneg _))),
      ofReal_integral_eq_lintegral_ofReal hkg (Eventually.of_forall (fun t=>mul_nonneg (hk0 t) (norm_nonneg _)))]
  have hkLower (t : ℝ) (ht : t∈Icc (-r.val) r.val) : η/ρ≤k t := by
    unfold k
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hρ.le)
    apply hnear
    rw [abs_div,abs_of_pos hρ,div_le_iff₀ hρ]
    have H : |t|≤r.val := abs_le.mpr ht
    unfold ρ
    rwa [show δ*(r.val/δ)=r.val by field_simp]
  have hsmall :
      ENNReal.ofReal (η/ρ)*(∫⁻ t : ℝ in Icc (-r.val) r.val,‖f (x-t•v)‖ₑ)≤
        ∫⁻ t,ENNReal.ofReal (k t*g t) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self (le_refl _))
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (-r.val) r.val))] with t ht
    rw [ENNReal.ofReal_mul (hk0 t),show ENNReal.ofReal (g t)=‖f (x-t•v)‖ₑ from ofReal_norm _]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hkLower t ht)) _
  have he : ENNReal.ofReal (2*δ*η)*actualLineAverage v r.val f x=
      ENNReal.ofReal (η/ρ)*(∫⁻ t : ℝ in Icc (-r.val) r.val,‖f (x-t•v)‖ₑ) := by
    unfold actualLineAverage
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    unfold ρ
    field_simp <;> ring
  rw [he]
  exact hsmall.trans (hconv.symm.le.trans (le_iSup
    (fun s : {s : ℝ //0<s}=>‖actualLineConv v (actualSmoothKernel P s.val) (actualMagnitudeInput f) x‖ₑ) ⟨ρ,hρ⟩))

end
end R411

end

/-! ## R411.ActualSmoothRadius -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma poissonEnvelope_near_radius (r R t : ℝ) (hr : 0<r) (hR₁ : r/2<R) (hR₂ : R<2*r) :
    poissonEnvelope R t≤8*poissonEnvelope r t := by
  have hR : 0<R := by linarith
  unfold poissonEnvelope
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H : r^2+t^2≤4*(R^2+t^2) := by
    nlinarith [mul_nonneg (show 0≤2*R-r by linarith) (show 0≤2*R+r by positivity),sq_nonneg t]
  calc
    _ ≤ R*(4*(R^2+t^2)) := mul_le_mul_of_nonneg_left H hR.le
    _ ≤ (2*r)*(4*(R^2+t^2)) := mul_le_mul_of_nonneg_right hR₂.le (by positivity)
    _ = _ := by ring

lemma actualSmoothKernel_continuous_radius (P : ActualPositiveBandlimitedKernel) {r : ℝ} (hr : 0<r) (t : ℝ) :
    ContinuousAt (fun R=>actualSmoothKernel P R t) r := by
  unfold actualSmoothKernel
  have H : ContinuousAt (fun R : ℝ=>((R:ℂ)⁻¹)) r :=
    Complex.continuous_ofReal.continuousAt.inv₀ (by exact_mod_cast hr.ne')
  exact H.mul (P.ψ.continuous.continuousAt.comp (continuousAt_const.div continuousAt_id hr.ne'))

lemma actualSmoothConv_continuous_radius {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) (r : ℝ) (hr : 0<r) :
    ContinuousAt (fun R=>actualLineConv v (actualSmoothKernel P R) f x) r := by
  obtain ⟨K,hK,hB⟩ := actualSmoothKernel_poissonEnvelope P
  have hE : MemLp (poissonEnvelope r) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (show Measurable (poissonEnvelope r) by unfold poissonEnvelope; fun_prop).aestronglyMeasurable]
    simpa only [Real.norm_eq_abs,sq_abs] using! poissonEnvelope_sq_integrable r hr
  unfold ContinuousAt actualLineConv
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>8*K*(poissonEnvelope r t*‖f (x-t•v)‖))
  · filter_upwards with R
    exact ((actualSmoothKernel_measurable P R).mul (hf.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show r/2<r by linarith),Iio_mem_nhds (show r<2*r by linarith)] with R hR₁ hR₂
    change r/2<R at hR₁
    change R<2*r at hR₂
    filter_upwards with t
    rw [norm_mul]
    calc
      _ ≤ (K*poissonEnvelope R t)*‖f (x-t•v)‖ := mul_le_mul_of_nonneg_right (hB R (by linarith) t) (norm_nonneg _)
      _ ≤ (K*(8*poissonEnvelope r t))*‖f (x-t•v)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (poissonEnvelope_near_radius r R t hr hR₁ hR₂) hK.le) (norm_nonneg _)
      _ = _ := by ring
  · exact (hE.integrable_mul hx.norm).const_mul _
  · filter_upwards with t
    exact (actualSmoothKernel_continuous_radius P hr t).mul continuousAt_const

/-- All real positive radii of the genuine smooth average are exactly the
rational-radius supremum on each actual L² line fiber. -/
theorem actualSmoothPhysicalMax_eq_ratSup {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) :
    actualSmoothPhysicalMax P v f x=
      ⨆ q : {q : ℚ //0<q},‖actualLineConv v (actualSmoothKernel P (q.val:ℝ)) f x‖ₑ := by
  let B := ⨆ q : {q : ℚ //0<q},‖actualLineConv v (actualSmoothKernel P (q.val:ℝ)) f x‖ₑ
  apply le_antisymm
  · apply iSup_le
    intro r
    by_contra! hbad
    have hc := continuous_enorm.continuousAt.comp (actualSmoothConv_continuous_radius P v hf x hx r.val r.property)
    have hU : ∀ᶠ R in nhds (r.val),B<‖actualLineConv v (actualSmoothKernel P R) f x‖ₑ :=
      hc.eventually (Ioi_mem_nhds hbad)
    have hV := hU.and (Ioi_mem_nhds r.property)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt r.val hδ
    have hh := hball (show (q:ℝ)∈Metric.ball r.val δ by simpa [Metric.mem_ball,dist_comm] using! hq)
    have hq' : 0<q := by exact_mod_cast hh.2
    exact not_lt_of_ge (le_iSup (fun q : {q : ℚ //0<q}=>‖actualLineConv v (actualSmoothKernel P (q.val:ℝ)) f x‖ₑ) ⟨q,hq'⟩) hh.1
  · apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ //0<r}=>‖actualLineConv v (actualSmoothKernel P r.val) f x‖ₑ)
      ⟨(q.val:ℝ),by exact_mod_cast q.property⟩

/-- The actual all-positive-real-radius smooth maximal operator agrees AE
with a countable family of actual completed Fourier multipliers. -/
theorem actualSmoothPhysicalMax_eq_multiplierRat_ae {n : ℕ}
    (P : ActualPositiveBandlimitedKernel) (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    actualSmoothPhysicalMax P v u=ᵐ[volume]
      actualFamilyMax (fun q : {q : ℚ //0<q}=>actualFourierMultiplier (actualSmoothSymbol P v (q.val:ℝ)) u) := by
  have hf : Measurable (u:DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  filter_upwards [lineFiber_memLp_ae v hv hf (Lp.memLp u),
    ae_all_iff.mpr (fun q : {q : ℚ //0<q}=>actualSmoothMultiplier_eq_physical P v (q.val:ℝ) (by exact_mod_cast q.property) u)] with x hx hq
  rw [actualSmoothPhysicalMax_eq_ratSup P v hf x hx]
  unfold actualFamilyMax
  simp_rw [hq]

end
end R411

end

/-! ## R411.SmoothHilbertKernel -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2400000

def actualSmoothPhi (P : ActualPositiveBandlimitedKernel) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.fourierTransformCLM ℂ P.ψ

def actualSmoothPhiReal (P : ActualPositiveBandlimitedKernel) (s : ℝ) : ℝ := (actualSmoothPhi P s).re

lemma actualSmoothPhi_even (P : ActualPositiveBandlimitedKernel) (s : ℝ) :
    actualSmoothPhi P (-s)=actualSmoothPhi P s := by
  change 𝓕 (P.ψ:ℝ→ℂ) (-s)=𝓕 (P.ψ:ℝ→ℂ) s
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  let f (t : ℝ) := Complex.exp (↑(-2*Real.pi*t*s)*Complex.I) • P.ψ t
  change (∫ t,Complex.exp (↑(-2*Real.pi*t*(-s))*Complex.I) • P.ψ t)=∫ t,f t
  have H : (∫ t,f (-t))=∫ t,f t := by
    exact (LinearIsometryEquiv.neg ℝ (E:=ℝ)).measurePreserving.integral_comp (LinearIsometryEquiv.neg ℝ (E:=ℝ)).toHomeomorph.measurableEmbedding f
  rw [← H]
  congr 1
  funext t
  unfold f
  rw [P.even]
  congr 2
  ring

lemma actualSmoothPhi_real (P : ActualPositiveBandlimitedKernel) (s : ℝ) :
    actualSmoothPhi P s=Complex.ofReal (actualSmoothPhiReal P s) := by
  have hg (t : ℝ) : star (P.ψ t)=P.ψ t := by
    nth_rw 1 [(P.realNonneg t).1]
    change (starRingEnd ℂ) (Complex.ofReal (P.ψ t).re)=P.ψ t
    rw [Complex.conj_ofReal,← (P.realNonneg t).1]
  have H := real_fourier_realinput_conj hg s
  change actualSmoothPhi P (-s)=star (actualSmoothPhi P s) at H
  rw [actualSmoothPhi_even] at H
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im H
    change (actualSmoothPhi P s).im=-(actualSmoothPhi P s).im at hi
    change (actualSmoothPhi P s).im=0
    linarith

lemma actualSmoothPhi_zero (P : ActualPositiveBandlimitedKernel) : actualSmoothPhi P 0=1 := by
  change 𝓕 (P.ψ:ℝ→ℂ) 0=1
  rw [Real.fourier_real_eq_integral_exp_smul]
  simpa using! P.mass

lemma actualSmoothPhi_one (P : ActualPositiveBandlimitedKernel) : actualSmoothPhi P 1=0 := by
  have hclosed : IsClosed {s : ℝ|actualSmoothPhi P s=0} := isClosed_eq (actualSmoothPhi P).continuous continuous_const
  have hsub : Ioi (1:ℝ)⊆{s : ℝ|actualSmoothPhi P s=0} := by
    intro s hs
    apply P.bandlimit
    change 1< s at hs
    rw [abs_of_pos (by linarith)]
    exact hs
  have H := hclosed.closure_subset_iff.mpr hsub
  exact H (show (1:ℝ)∈closure (Ioi (1:ℝ)) by rw [closure_Ioi]; exact Set.mem_Ici.mpr (le_refl (1:ℝ)))

def actualSmoothHilbertFreq (P : ActualPositiveBandlimitedKernel) (s : ℝ) : ℂ :=
  actualSign1D s*actualSmoothPhi P s

lemma actualSmoothHilbertFreq_integrable (P : ActualPositiveBandlimitedKernel) :
    Integrable (actualSmoothHilbertFreq P) := by
  apply (actualSmoothPhi P).integrable.norm.mono'
    ((actualSign1D_mikhlin 0).1.mul (actualSmoothPhi P).continuous.measurable).aestronglyMeasurable
  filter_upwards [] with t
  change ‖actualSign1D t * actualSmoothPhi P t‖ ≤ ‖actualSmoothPhi P t‖
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  unfold actualSign1D
  split_ifs <;> simp [Complex.norm_I]

def actualSmoothHilbertUnit (P : ActualPositiveBandlimitedKernel) (t : ℝ) : ℂ :=
  (2*(∫ s in (0:ℝ)..1,actualSmoothPhiReal P s*Real.sin (2*Real.pi*t*s)):ℝ)

lemma actualSmoothHilbertUnit_inverse (P : ActualPositiveBandlimitedKernel) :
    𝓕⁻ (actualSmoothHilbertFreq P)=actualSmoothHilbertUnit P := by
  funext t
  let E (s : ℝ) := Complex.exp (↑(2*Real.pi*t*s)*Complex.I)
  let f (s : ℝ) := E s*actualSmoothPhi P s
  let Gpos := (Ioc (0:ℝ) 1).indicator (fun s=>-Complex.I*f s)
  let Gneg := (Ioc (-1:ℝ) 0).indicator (fun s=>Complex.I*f s)
  have hf : Integrable f := (actualSmoothPhi P).integrable.bdd_mul (c := 1) (by unfold E; fun_prop)
    (ae_of_all _ fun s=>by unfold E; rw [Complex.norm_exp]; simp)
  have hp : Integrable Gpos := (hf.const_mul _).indicator measurableSet_Ioc
  have hn : Integrable Gneg := (hf.const_mul _).indicator measurableSet_Ioc
  rw [Real.fourierInv_eq']
  have H : (∫ s : ℝ,Complex.exp (↑(2*Real.pi*⟪s,t⟫)*Complex.I) • actualSmoothHilbertFreq P s)=∫ s,Gpos s+Gneg s := by
    apply integral_congr_ae
    have h0 : ∀ᵐ s : ℝ ∂volume,s≠0 := by rw [ae_iff]; simp
    filter_upwards [h0] with s hs
    have he : Complex.exp (↑(2*Real.pi*⟪s,t⟫)*Complex.I)=E s := by
      unfold E
      rw [RCLike.inner_apply']
      change Complex.exp (↑(2*Real.pi*(s*t))*Complex.I)=Complex.exp (↑(2*Real.pi*t*s)*Complex.I)
      congr 2
      ring
    rw [he,smul_eq_mul]
    rcases lt_or_gt_of_ne hs with hs|hs
    · rw [actualSmoothHilbertFreq,actualSign1D_neg hs,show Gpos s=0 by exact indicator_of_notMem (by intro h; exact (not_lt_of_ge hs.le) h.1) _]
      by_cases Hn : s∈Ioc (-1:ℝ) 0
      · unfold Gneg
        rw [indicator_of_mem Hn,zero_add]
        unfold f
        ring
      · unfold Gneg
        rw [indicator_of_notMem Hn,add_zero]
        have hs' : s≤ -1 := by by_contra! hh; exact Hn ⟨hh,hs.le⟩
        have Hzero : actualSmoothPhi P s=0 := by
          rcases lt_or_eq_of_le hs' with h|h
          · apply P.bandlimit
            rw [abs_of_neg hs]
            linarith
          · rw [h,actualSmoothPhi_even,actualSmoothPhi_one]
        rw [Hzero,mul_zero,mul_zero]
    · rw [actualSmoothHilbertFreq,actualSign1D_pos hs,show Gneg s=0 by exact indicator_of_notMem (show s ∉ Ioc (-1:ℝ) 0 from fun h => (not_le_of_gt hs) h.2) _]
      by_cases Hp : s∈Ioc (0:ℝ) 1
      · unfold Gpos
        rw [indicator_of_mem Hp,add_zero]
        unfold f
        ring
      · unfold Gpos
        rw [indicator_of_notMem Hp,add_zero]
        have hs' : 1 < |s| := by rw [abs_of_pos hs]; by_contra! hh; exact Hp ⟨hs,hh⟩
        have Hzero : actualSmoothPhi P s=0 := P.bandlimit s hs'
        rw [Hzero,mul_zero,mul_zero]
  rw [H,integral_add hp hn]
  have Hp : (∫ s,Gpos s)=∫ s in (0:ℝ)..1,-Complex.I*f s := by
    unfold Gpos
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (by norm_num)]
  have Hn : (∫ s,Gneg s)=∫ s in (-1:ℝ)..0,Complex.I*f s := by
    unfold Gneg
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (by norm_num)]
  rw [Hp,Hn]
  have Hneg := intervalIntegral.integral_comp_neg (fun s : ℝ=>Complex.I*f s) (a:=0) (b:=1)
  simp only [neg_zero] at Hneg
  rw [← Hneg,← intervalIntegral.integral_add]
  · unfold actualSmoothHilbertUnit
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),Complex.ofReal_mul,← integral_complex_ofReal,← integral_const_mul]
    congr 1
    funext s
    unfold f E
    rw [actualSmoothPhi_even,actualSmoothPhi_real]
    simp only [show 2*Real.pi*t*(-s)=-(2*Real.pi*t*s) by ring,Complex.ofReal_neg,
      Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  · exact (continuous_const.mul (show Continuous f by unfold f E; fun_prop)).intervalIntegrable _ _
  · exact (continuous_const.mul ((show Continuous f by unfold f E; fun_prop).comp continuous_neg)).intervalIntegrable _ _

end
end R411

end

/-! ## R411.SmoothHilbertDecay -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Two exact integrations by parts at every nonzero physical frequency.
The leading coefficient only uses the kernel's unit mass and the cutoff
vanishing at 1; all derivatives used are actual classical derivatives. -/
theorem smoothHilbert_two_IBP (P : ActualPositiveBandlimitedKernel) (t : ℝ) (ht : t≠0) :
    actualSmoothHilbertUnit P t=
    Complex.ofReal (1/(Real.pi*t)+
      2*((deriv (actualSmoothPhiReal P) 1)*Real.sin (2*Real.pi*t)-
        ∫ s in (0:ℝ)..1,deriv (deriv (actualSmoothPhiReal P)) s*Real.sin (2*Real.pi*t*s)) /
          (2*Real.pi*t)^2) := by
  let φ := actualSmoothPhiReal P
  let c := 2*Real.pi*t
  have hc : c≠0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := Complex.reCLM.contDiff.comp (actualSmoothPhi P).smooth'
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2
  have Hφ (s : ℝ) : HasDerivAt φ (deriv φ s) s :=
    ((contDiff_infty_iff_deriv.mp hφ).1 s).hasDerivAt
  have Hφ' (s : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    ((contDiff_infty_iff_deriv.mp hφ').1 s).hasDerivAt
  have hcS (s : ℝ) : HasDerivAt (fun x=>Real.sin (c*x)/c) (Real.cos (c*s)) s := by
    have H := (((Real.hasDerivAt_sin (c*s)).comp s ((hasDerivAt_id s).const_mul c)).div_const c)
    simpa only [Function.comp_apply,id_eq,mul_one,mul_div_cancel_right₀ _ hc] using! H
  have hcC (s : ℝ) : HasDerivAt (fun x=>-Real.cos (c*x)/c) (Real.sin (c*s)) s := by
    have H := ((((Real.hasDerivAt_cos (c*s)).comp s ((hasDerivAt_id s).const_mul c))).neg.div_const c)
    simpa only [Function.comp_apply,id_eq,mul_one,neg_mul,neg_neg,mul_div_cancel_right₀ _ hc] using! H
  have h₀ : φ 0=1 := by unfold φ actualSmoothPhiReal; rw [actualSmoothPhi_zero]; norm_num
  have h₁ : φ 1=0 := by unfold φ actualSmoothPhiReal; rw [actualSmoothPhi_one]; norm_num
  have H1 : (∫ s in (0:ℝ)..1,φ s*Real.sin (c*s))=
      1/c+(1/c)*(∫ s in (0:ℝ)..1,deriv φ s*Real.cos (c*s)) := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a:=0) (b:=1) (u:=φ) (u':=deriv φ) (v:=fun s=>-Real.cos (c*s)/c) (v':=fun s=>Real.sin (c*s))
      (fun s _=>Hφ s) (fun s _=>hcC s) (hφ'.continuous.intervalIntegrable 0 1)
      ((show Continuous (fun s : ℝ=>Real.sin (c*s)) by fun_prop).intervalIntegrable 0 1)
    rw [H,h₀,h₁]
    simp only [mul_zero,zero_mul,mul_one,Real.cos_zero,one_mul]
    simp_rw [show ∀ s : ℝ,deriv φ s*(-Real.cos (c*s)/c)= -(1/c)*(deriv φ s*Real.cos (c*s)) by intro s; ring]
    rw [intervalIntegral.integral_const_mul]
    ring
  have H2 : (∫ s in (0:ℝ)..1,deriv φ s*Real.cos (c*s))=
      (deriv φ 1*Real.sin c-(∫ s in (0:ℝ)..1,deriv (deriv φ) s*Real.sin (c*s)))/c := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a:=0) (b:=1) (u:=deriv φ) (u':=deriv (deriv φ)) (v:=fun s=>Real.sin (c*s)/c) (v':=fun s=>Real.cos (c*s))
      (fun s _=>Hφ' s) (fun s _=>hcS s) ((contDiff_infty_iff_deriv.mp hφ').2.continuous.intervalIntegrable 0 1)
      ((show Continuous (fun s : ℝ=>Real.cos (c*s)) by fun_prop).intervalIntegrable 0 1)
    rw [H]
    simp only [mul_one,mul_zero,Real.sin_zero,zero_div,mul_zero,sub_zero]
    simp_rw [show ∀ s : ℝ,deriv (deriv φ) s*(Real.sin (c*s)/c)=(deriv (deriv φ) s*Real.sin (c*s))/c by intro s; ring]
    rw [intervalIntegral.integral_div]
    ring
  unfold actualSmoothHilbertUnit
  change Complex.ofReal (2*(∫ s in (0:ℝ)..1,φ s*Real.sin (c*s)))=_
  rw [H1,H2]
  apply congrArg Complex.ofReal
  unfold c φ
  field_simp [Real.pi_ne_zero,ht] <;> ring
/-- The exact 1/(πt) tail with an O(t^{-2}) bound for the genuinely
defined Hilbert kernel, obtained from the preceding Fourier proof. -/
theorem smoothHilbert_tail_decay (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,t≠0→
        ‖actualSmoothHilbertUnit P t-Complex.ofReal (1/(Real.pi*t))‖≤C/t^2 := by
  let φ := actualSmoothPhiReal P
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := Complex.reCLM.contDiff.comp (actualSmoothPhi P).smooth'
  have hφ'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image
    hφ''.continuous.norm.continuousOn
  let K := max M 0
  let C := 1+2*(|deriv φ 1|+K)/(2*Real.pi)^2
  have hK : 0≤K := le_max_right _ _
  refine ⟨C,by unfold C; positivity,?_⟩
  intro t ht
  rw [smoothHilbert_two_IBP P t ht,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |1/(Real.pi*t)+2*(deriv φ 1*Real.sin (2*Real.pi*t)-
        ∫ s in (0:ℝ)..1,deriv (deriv φ) s*Real.sin (2*Real.pi*t*s))/(2*Real.pi*t)^2-
        1/(Real.pi*t)|≤_
  rw [add_sub_cancel_left,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (sq_nonneg (2*Real.pi*t))]
  have HI : |∫ s in (0:ℝ)..1,deriv (deriv φ) s*Real.sin (2*Real.pi*t*s)|≤K := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1) (C:=K) (f:=fun s=>deriv (deriv φ) s*Real.sin (2*Real.pi*t*s)) (fun s hs=>?_ )
    · simpa [Real.norm_eq_abs] using! H
    · rw [Real.norm_eq_abs,abs_mul]
      have hs' : s∈Icc (0:ℝ) 1 := by
        have hh := hs
        rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hh
        exact ⟨hh.1.le,hh.2⟩
      have HH : |deriv (deriv φ) s|≤K := by
        rw [← Real.norm_eq_abs]
        exact (hM ⟨s,hs',rfl⟩).trans (le_max_left _ _)
      have Hsin : |Real.sin (2*Real.pi*t*s)|≤1 := Real.abs_sin_le_one _
      nlinarith [mul_le_mul_of_nonneg_left Hsin (abs_nonneg (deriv (deriv φ) s))]
  have HN : |deriv φ 1*Real.sin (2*Real.pi*t)-
      ∫ s in (0:ℝ)..1,deriv (deriv φ) s*Real.sin (2*Real.pi*t*s)|≤|deriv φ 1|+K := by
    refine (abs_sub _ _).trans (add_le_add ?_ HI)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  calc
    _ ≤ 2*(|deriv φ 1|+K)/(2*Real.pi*t)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HN (by norm_num)) (sq_nonneg _)
    _ = (2*(|deriv φ 1|+K)/(2*Real.pi)^2)/t^2 := by field_simp [Real.pi_ne_zero,ht] <;> ring <;> simp
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (sq_nonneg _); unfold C; linarith

end
end R411

end

/-! ## R411.SmoothHilbertSharpCompare -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma actualSmoothHilbertUnit_continuous (P : ActualPositiveBandlimitedKernel) :
    Continuous (actualSmoothHilbertUnit P) := by
  have he : actualSmoothHilbertUnit P=(fun t=>𝓕 (actualSmoothHilbertFreq P) (-t)) := by
    rw [← actualSmoothHilbertUnit_inverse]
    funext t
    exact Real.fourierInv_eq_fourier_neg _ _
  rw [he]
  have H : Continuous (𝓕 (actualSmoothHilbertFreq P)) := VectorFourier.fourierIntegral_continuous (L:=innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner (actualSmoothHilbertFreq_integrable P)
  exact H.comp continuous_neg

lemma actualSmoothHilbertUnit_bounded (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0≤K ∧ ∀ t,‖actualSmoothHilbertUnit P t‖≤K := by
  let S := SchwartzMap.seminorm ℝ 0 0 (actualSmoothPhi P)
  have hS : 0≤S := apply_nonneg _ _
  refine ⟨2*S,by positivity,fun t=>?_⟩
  unfold actualSmoothHilbertUnit
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (C:=S) (f:=fun s=>actualSmoothPhiReal P s*Real.sin (2*Real.pi*t*s)) (fun s _=>?_ )
  · simpa [Real.norm_eq_abs] using! H
  · rw [Real.norm_eq_abs,abs_mul]
    have H : |actualSmoothPhiReal P s|≤S := (Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ (actualSmoothPhi P) s)
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans H

/-- At every real location the Hilbert smooth kernel differs from the
conjugate Poisson kernel by an integrable positive Poisson envelope.
This uses actual twofold Fourier integration by parts, not an assumption
on the Hilbert transform's asymptotic. -/
theorem smoothHilbertUnit_diff_envelope (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ t,‖actualSmoothHilbertUnit P t-conjugatePoissonKernel 1 t‖≤K*poissonEnvelope 1 t := by
  obtain ⟨C,hC,hTail⟩ := smoothHilbert_tail_decay P
  obtain ⟨B,hB,hBound⟩ := actualSmoothHilbertUnit_bounded P
  let K := 2*(B+C+2)
  refine ⟨K,by positivity,?_⟩
  intro t
  have hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  by_cases H : |t|≤1
  · have hq : ‖conjugatePoissonKernel 1 t‖≤1 := by
      rw [conjugatePoissonKernel,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (show 0<Real.pi*(1^2+t^2) by positivity)]
      apply (div_le_one (by positivity)).mpr
      have HH : 1≤Real.pi*(1^2+t^2) := by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg t)]
      exact H.trans HH
    have H2 : t^2≤1 := by nlinarith [sq_abs t,mul_nonneg (show 0≤1-|t| by linarith) (show 0≤1+|t| by positivity)]
    calc
      _ ≤ B+1 := (norm_sub_le _ _).trans (add_le_add (hBound _) hq)
      _ ≤ K*poissonEnvelope 1 t := by
        unfold poissonEnvelope
        rw [← mul_div_assoc,mul_one]
        apply (le_div_iff₀ (by positivity)).mpr
        unfold K
        nlinarith [mul_nonneg (by linarith : 0≤B+1) (show 0≤1-t^2 by linarith)]
  · have ht : t≠0 := by intro ht; simp [ht] at H
    have ht2 : 1≤t^2 := by nlinarith [sq_abs t,mul_nonneg (show 0≤|t|-1 by linarith [lt_of_not_ge H]) (show 0≤|t|+1 by positivity)]
    have hq : ‖Complex.ofReal (1/(Real.pi*t))-conjugatePoissonKernel 1 t‖≤1/t^2 := by
      rw [conjugatePoissonKernel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw [show 1/(Real.pi*t)-t/(Real.pi*(1^2+t^2))=1/(Real.pi*t*(1+t^2)) by field_simp [Real.pi_ne_zero,ht] <;> ring,
        abs_div,abs_one,abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0<1+t^2)]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have ha : 1≤|t| := le_of_lt (lt_of_not_ge H)
      have HH : 1≤Real.pi*|t| := one_le_mul_of_one_le_of_one_le hπ ha
      nlinarith [mul_le_mul_of_nonneg_right HH (show 0≤1+t^2 by positivity)]
    calc
      _ ≤ ‖actualSmoothHilbertUnit P t-Complex.ofReal (1/(Real.pi*t))‖+
          ‖Complex.ofReal (1/(Real.pi*t))-conjugatePoissonKernel 1 t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C/t^2+1/t^2 := add_le_add (hTail t ht) hq
      _ = (C+1)/t^2 := by ring
      _ ≤ K*poissonEnvelope 1 t := by
        unfold poissonEnvelope
        rw [← mul_div_assoc,mul_one]
        apply (div_le_div_iff₀ (sq_pos_of_ne_zero ht) (by positivity)).mpr
        unfold K
        nlinarith [mul_nonneg (by linarith : 0≤C+1) (show 0≤t^2-1 by linarith),mul_nonneg hB (sq_nonneg t)]

def actualSmoothHilbertScaled (P : ActualPositiveBandlimitedKernel) (r t : ℝ) : ℂ :=
  (r:ℂ)⁻¹*actualSmoothHilbertUnit P (t/r)

def actualSmoothHilbertDiff (P : ActualPositiveBandlimitedKernel) (r t : ℝ) : ℂ :=
  actualSmoothHilbertScaled P r t-conjugatePoissonKernel r t

theorem smoothHilbertDiff_envelope (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ r : ℝ,0<r→∀ t,‖actualSmoothHilbertDiff P r t‖≤K*poissonEnvelope r t := by
  obtain ⟨K,hK,hB⟩ := smoothHilbertUnit_diff_envelope P
  refine ⟨K,hK,?_⟩
  intro r hr t
  have hq : conjugatePoissonKernel r t=(r:ℂ)⁻¹*conjugatePoissonKernel 1 (t/r) := by
    unfold conjugatePoissonKernel
    rw [← Complex.ofReal_inv,← Complex.ofReal_mul]
    congr 1
    field_simp [hr.ne',Real.pi_ne_zero] <;> ring
  rw [actualSmoothHilbertDiff,actualSmoothHilbertScaled,hq,← mul_sub,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  calc
    _ ≤ r⁻¹*(K*poissonEnvelope 1 (t/r)) := mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.mpr hr.le)
    _ = _ := by unfold poissonEnvelope; field_simp [hr.ne'] <;> ring

lemma actualSmoothHilbertDiff_measurable (P : ActualPositiveBandlimitedKernel) (r : ℝ) :
    Measurable (actualSmoothHilbertDiff P r) := by
  unfold actualSmoothHilbertDiff actualSmoothHilbertScaled conjugatePoissonKernel
  exact (measurable_const.mul ((actualSmoothHilbertUnit_continuous P).measurable.comp (by fun_prop))).sub (by fun_prop)

lemma actualSmoothHilbertDiff_integrable (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    Integrable (actualSmoothHilbertDiff P r) := by
  obtain ⟨K,hK,hB⟩ := smoothHilbertDiff_envelope P
  apply ((poissonKernel_integrable r hr).norm.const_mul (K*Real.pi)).mono'
    (actualSmoothHilbertDiff_measurable P r).aestronglyMeasurable
  filter_upwards with t
  refine (hB r hr t).trans_eq ?_
  rw [poissonKernel,poissonEnvelope,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  field_simp [Real.pi_ne_zero] <;> ring
end
end R411

end

/-! ## R411.SmoothHilbertPhysical -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma actualSign1D_pos_scale (r s : ℝ) (hr : 0<r) : actualSign1D (r*s)=actualSign1D s := by
  rcases lt_trichotomy s 0 with h|h|h
  · rw [actualSign1D_neg (mul_neg_of_pos_of_neg hr h),actualSign1D_neg h]
  · simp [h]
  · rw [actualSign1D_pos (mul_pos hr h),actualSign1D_pos h]

lemma actualSmoothHilbertScaled_inverse (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    𝓕⁻ (fun s=>actualSmoothHilbertFreq P (r*s))=actualSmoothHilbertScaled P r := by
  funext t
  rw [actualSmoothHilbertScaled,← actualSmoothHilbertUnit_inverse]
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  let f (s : ℝ) := Complex.exp (↑(2*Real.pi*⟪s,t/r⟫)*Complex.I) • actualSmoothHilbertFreq P s
  have H : (fun s : ℝ=>Complex.exp (↑(2*Real.pi*⟪s,t⟫)*Complex.I) • actualSmoothHilbertFreq P (r*s))=
      (fun s=>f (r*s)) := by
    funext s
    unfold f
    have hE : ⟪s,t⟫=⟪r*s,t/r⟫ := by
      rw [RCLike.inner_apply',RCLike.inner_apply']
      change s*t=(r*s)*(t/r)
      field_simp <;> ring
    rw [hE]
  rw [H,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr),Complex.real_smul,Complex.ofReal_inv]

lemma smoothHilbertDiff_freq_continuous (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    Continuous (fun s=>actualSmoothHilbertFreq P (r*s)-conjugatePoissonFreq r s) := by
  rw [← continuousOn_univ,← Iic_union_Ici (a:=(0:ℝ))]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Iic isClosed_Ici
  · apply (show ContinuousOn (fun s=>Complex.I*(actualSmoothPhi P (r*s)-poissonFreq r s)) (Iic (0:ℝ)) by
      unfold poissonFreq; fun_prop).congr
    intro s hs
    change s≤0 at hs
    rcases lt_or_eq_of_le hs with h|h
    · simp only [actualSmoothHilbertFreq,actualSign1D_pos_scale r s hr,actualSign1D_neg h,conjugatePoissonFreq,mul_sub]
    · simp [h,actualSmoothHilbertFreq,actualSign1D,actualSmoothPhi_zero,conjugatePoissonFreq,poissonFreq]
  · apply (show ContinuousOn (fun s=>-Complex.I*(actualSmoothPhi P (r*s)-poissonFreq r s)) (Ici (0:ℝ)) by
      unfold poissonFreq; fun_prop).congr
    intro s hs
    change 0≤ s at hs
    rcases lt_or_eq_of_le hs with h|h
    · simp only [actualSmoothHilbertFreq,actualSign1D_pos_scale r s hr,actualSign1D_pos h,conjugatePoissonFreq,mul_sub]
    · simp [← h,actualSmoothHilbertFreq,actualSign1D,actualSmoothPhi_zero,conjugatePoissonFreq,poissonFreq]

lemma actualSmoothHilbertDiff_inverse (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    𝓕⁻ (fun s=>actualSmoothHilbertFreq P (r*s)-conjugatePoissonFreq r s)=actualSmoothHilbertDiff P r := by
  funext t
  rw [actualSmoothHilbertDiff,← congrFun (actualSmoothHilbertScaled_inverse P r hr) t,
    ← congrFun (conjugatePoissonFreq_inverse r hr) t]
  simp only [Real.fourierInv_eq',smul_eq_mul,mul_sub]
  apply integral_sub
  · exact ((actualSmoothHilbertFreq_integrable P).comp_mul_left' hr.ne').bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun s=>by rw [Complex.norm_exp]; simp)
  · exact (conjugatePoissonFreq_integrable r hr).bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun s=>by rw [Complex.norm_exp]; simp)

/-- Actual ordinary Fourier transform of the integrable difference between
the smooth Hilbert kernel and the conjugate Poisson kernel. -/
theorem actualSmoothHilbertDiff_fourier (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    𝓕 (actualSmoothHilbertDiff P r)=fun s=>actualSmoothHilbertFreq P (r*s)-conjugatePoissonFreq r s := by
  have H := actualSmoothHilbertDiff_inverse P r hr
  have Hi : Integrable (𝓕⁻ (fun s=>actualSmoothHilbertFreq P (r*s)-conjugatePoissonFreq r s)) := by
    rw [H]; exact actualSmoothHilbertDiff_integrable P r hr
  have HF := (smoothHilbertDiff_freq_continuous P r hr).fourier_fourierInv_eq
    ((actualSmoothHilbertFreq_integrable P).comp_mul_left' hr.ne' |>.sub (conjugatePoissonFreq_integrable r hr))
    (fourier_integrable_of_inverse_integrable Hi)
  rwa [H] at HF

def actualSmoothHilbertSymbol {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n) (r : ℝ) : ActualSymbol n :=
  actualSymbolProduct (actualSmoothSymbol P v r) (actualHilbertSymbol v)

/-- The actual completed A_{v,r}H_v agrees a.e. with the sum of two
genuine physical line convolutions. One is integrable-kernel correction
and one is true conjugate Poisson, both already checked. -/
theorem actualSmoothHilbertMultiplier_eq_physical {n : ℕ}
    (P : ActualPositiveBandlimitedKernel) (v : DVec n) (hv : v≠0)
    (r : ℝ) (hr : 0<r) (u : ActualL2 n) :
    (actualFourierMultiplier (actualSmoothHilbertSymbol P v r) u:DVec n→ℂ)=ᵐ[volume]
      fun x=>actualLineConv v (actualSmoothHilbertDiff P r) u x+
        actualLineConv v (conjugatePoissonKernel r) u x := by
  let D := lineConvSymbol v (actualSmoothHilbertDiff P r) (actualSmoothHilbertDiff_integrable P r hr)
  let Q := actualConjugatePoissonSymbol v r hr
  have he : actualFourierMultiplier (actualSmoothHilbertSymbol P v r) u=
      actualFourierMultiplier D u+actualFourierMultiplier Q u := by
    apply (actualFourierL2 n).injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [actualFourierMultiplier_freq_ae (actualSmoothHilbertSymbol P v r) u,
      actualFourierMultiplier_freq_ae D u,actualFourierMultiplier_freq_ae Q u,
      Lp.coeFn_add (actualFourierL2 n (actualFourierMultiplier D u))
        (actualFourierL2 n (actualFourierMultiplier Q u))] with ξ h1 h2 h3 h4
    rw [h1,h4,Pi.add_apply,h2,h3]
    change (actualSmoothPhi P (r*inner ℝ ξ v)*actualSign1D (inner ℝ ξ v)) * actualFourierL2 n u ξ=
      (𝓕 (actualSmoothHilbertDiff P r) (inner ℝ v ξ))*actualFourierL2 n u ξ+
        conjugatePoissonFreq r (inner ℝ v ξ)*actualFourierL2 n u ξ
    rw [actualSmoothHilbertDiff_fourier P r hr,real_inner_comm v ξ]
    simp only [actualSmoothHilbertFreq,actualSign1D_pos_scale r _ hr]
    ring
  obtain ⟨K,hK,hB⟩ := smoothHilbertDiff_envelope P
  rw [he]
  filter_upwards [lineConvSymbol_scaled_ae v r hr (actualSmoothHilbertDiff_measurable P r)
    (actualSmoothHilbertDiff_integrable P r hr) K hK (hB r hr) u,
    conjugatePoissonMultiplier_eq_physical_all v hv r hr u,
    Lp.coeFn_add (actualFourierMultiplier D u) (actualFourierMultiplier Q u)] with x hx hy hz
  rw [hz,Pi.add_apply]
  exact congrArg₂ (·+·) hx hy

lemma actualSmoothHilbertDiff_conv_bound {n : ℕ} (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ (v : DVec n) (r : ℝ),0<r→∀ (f : DInput n),Measurable f→∀ x,
      ‖actualLineConv v (actualSmoothHilbertDiff P r) f x‖ₑ≤ENNReal.ofReal K*actualLineMax v f x := by
  obtain ⟨K,hK,hB⟩ := smoothHilbertDiff_envelope P
  refine ⟨16*K,by positivity,?_⟩
  intro v r hr f hf x
  unfold actualLineConv
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ t,ENNReal.ofReal K*(ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ) := by
      apply lintegral_mono
      intro t
      change ‖actualSmoothHilbertDiff P r t*f (x-t•v)‖ₑ≤ENNReal.ofReal K*(ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ)
      rw [enorm_mul,← ofReal_norm,← mul_assoc,← ENNReal.ofReal_mul hK.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB r hr t)) _
    _ = ENNReal.ofReal K*(∫⁻ t,ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal K*(16*actualLineMax v f x) := mul_le_mul_right (poissonEnvelope_line_bound v r hr hf x) _
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]; norm_num; ring

/-- Genuine sharp all-real-positive-radius H* comparison to the one
actual smooth A_v,r H_v family and the positive M_v. No composition
of two large directional maximal operators and no sign cancellation
is assumed. -/
theorem actualHilbertMaxTrunc_smooth_comparison {n : ℕ} (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ (v : DVec n),v≠0→∀ (u : ActualL2 n),
      ∀ᵐ x ∂volume,actualHilbertMaxTrunc v u x≤
        actualFamilyMax (fun q : {q : ℚ //0<q}=>actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u) x+
        ENNReal.ofReal K*actualLineMax v u x := by
  obtain ⟨K,hK,hB⟩ := actualSmoothHilbertDiff_conv_bound (n:=n) P
  refine ⟨16+K,by positivity,?_⟩
  intro v hv u
  have hf : Measurable (u:DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  filter_upwards [lineFiber_memLp_ae v hv hf (Lp.memLp u),
    ae_all_iff.mpr (fun q : {q : ℚ //0<q}=>actualSmoothHilbertMultiplier_eq_physical P v hv (q.val:ℝ) (by exact_mod_cast q.property) u)] with x hx hq
  rw [actualHilbertMaxTrunc_eq_ratSup_pointwise v hf x hx]
  apply iSup_le
  intro q
  have hr : 0<(q.val:ℝ) := by exact_mod_cast q.property
  let T := actualHilbertTrunc v (q.val:ℝ) u x
  let H := actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u x
  let Q := actualLineConv v (conjugatePoissonKernel (q.val:ℝ)) u x
  let D := actualLineConv v (actualSmoothHilbertDiff P (q.val:ℝ)) u x
  have hH : H=D+Q := hq q
  have ht : ‖T-Q‖ₑ≤16*actualLineMax v u x :=
    sharpTail_conjugate_pointwise v (q.val:ℝ) hr hf x hx
  have hd : ‖D‖ₑ≤ENNReal.ofReal K*actualLineMax v u x := hB v (q.val:ℝ) hr u hf x
  have hmax : ‖H‖ₑ≤actualFamilyMax (fun q : {q : ℚ //0<q}=>actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u) x :=
    le_iSup (fun q : {q : ℚ //0<q}=>‖actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u x‖ₑ) q
  calc
    _ = ‖H+((T-Q)-D)‖ₑ := by change ‖T‖ₑ=_; rw [hH]; congr 1; abel
    _ ≤ ‖H‖ₑ+(‖T-Q‖ₑ+‖D‖ₑ) := (enorm_add_le _ _).trans (add_le_add_right (eNorm_sub_le) _)
    _ ≤ _ := by
      refine add_le_add hmax ((add_le_add ht hd).trans_eq ?_)
      rw [ENNReal.ofReal_add (by norm_num) hK.le,ENNReal.ofReal_ofNat,add_mul]

end
end R411

end
