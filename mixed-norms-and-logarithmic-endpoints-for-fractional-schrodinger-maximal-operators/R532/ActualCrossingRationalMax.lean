module
public import R532.ActualCrossingHighLimit

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualLorentzPower_norm_congr {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f g:X→ℂ)(h:∀x,‖f x‖=‖g x‖)(p:ℝ):actualLorentzPower μ f p=actualLorentzPower μ g p:=by
  have H:actualTail μ f=actualTail μ g:=by
    funext t;unfold actualTail;congr 1;ext x;simp only [mem_setOf_eq,h x]
  unfold actualLorentzPower actualQuantile
  simp_rw [H]

def actualRationalSelector (Φ:ℝ→ℝ→ℂ)(r:ℕ→ℚ):ℕ→ℝ→ℝ
  | 0=>fun _=>actualEndpointTime (r 0:ℝ)
  | n+1=>fun x=>if ‖Φ (actualRationalSelector Φ r n x) x‖≤‖Φ (actualEndpointTime (r (n+1):ℝ)) x‖
    then actualEndpointTime (r (n+1):ℝ) else actualRationalSelector Φ r n x

theorem actualRationalSelector_data (Φ:ℝ→ℝ→ℂ)
    (hΦ:Continuous (fun z:ℝ×ℝ=>Φ z.1 z.2))(r:ℕ→ℚ)(n:ℕ):
    Measurable (actualRationalSelector Φ r n)∧∀x,|actualRationalSelector Φ r n x|≤1:=by
  induction n with
  | zero=>exact ⟨measurable_const,fun x=>actualEndpointTime_abs _⟩
  | succ n ih=>
    have h₁:Measurable (fun x=>‖Φ (actualRationalSelector Φ r n x) x‖):=
      (hΦ.measurable.comp (ih.1.prodMk measurable_id)).norm
    have h₂:Measurable (fun x=>‖Φ (actualEndpointTime (r (n+1):ℝ)) x‖):=
      (hΦ.measurable.comp (measurable_const.prodMk measurable_id)).norm
    refine ⟨measurable_const.piecewise (measurableSet_le h₁ h₂) ih.1,?_⟩
    intro x
    rw [actualRationalSelector]
    change |(if ‖Φ (actualRationalSelector Φ r n x) x‖≤‖Φ (actualEndpointTime (r (n+1):ℝ)) x‖ then actualEndpointTime (r (n+1):ℝ) else actualRationalSelector Φ r n x)|≤1
    split_ifs
    · exact actualEndpointTime_abs _
    · exact ih.2 x

theorem actualRationalSelector_norm_succ (Φ:ℝ→ℝ→ℂ)(r:ℕ→ℚ)(n:ℕ)(x:ℝ):
    ‖Φ (actualRationalSelector Φ r (n+1) x) x‖=
      max ‖Φ (actualRationalSelector Φ r n x) x‖ ‖Φ (actualEndpointTime (r (n+1):ℝ)) x‖:=by
  rw [actualRationalSelector]
  dsimp only
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

theorem actualRationalSelector_dominates (Φ:ℝ→ℝ→ℂ)(r:ℕ→ℚ)(n:ℕ)(x:ℝ):
    ‖Φ (actualEndpointTime (r n:ℝ)) x‖≤‖Φ (actualRationalSelector Φ r n x) x‖:=by
  cases n with
  | zero=>rfl
  | succ n=>rw [actualRationalSelector_norm_succ];exact le_max_right _ _

def actualRationalMax (Φ:ℝ→ℝ→ℂ)(x:ℝ):ℝ≥0∞:=
  ⨆q:ℚ,ENNReal.ofReal ‖Φ (actualEndpointTime (q:ℝ)) x‖

theorem actualRationalMax_le_ofReal (Φ:ℝ→ℝ→ℂ){B:ℝ}(hB:∀t x,|t|≤1→‖Φ t x‖≤B)(x:ℝ):
    actualRationalMax Φ x≤ENNReal.ofReal B:=iSup_le fun q=>ENNReal.ofReal_le_ofReal (hB _ x (actualEndpointTime_abs _))

theorem actualRationalMax_measurable (Φ:ℝ→ℝ→ℂ)(hΦ:Continuous (fun z:ℝ×ℝ=>Φ z.1 z.2)):
    Measurable (actualRationalMax Φ):=by
  unfold actualRationalMax
  exact Measurable.iSup fun q=>(hΦ.measurable.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal

theorem actualRationalSelector_limit (Φ:ℝ→ℝ→ℂ)(r:ℕ→ℚ)(hr:Surjective r)
    {B:ℝ}(hB:∀t x,|t|≤1→‖Φ t x‖≤B)(x:ℝ):
    Tendsto (fun n=> ‖Φ (actualRationalSelector Φ r n x) x‖) atTop (𝓝 (actualRationalMax Φ x).toReal):=by
  let V:ℕ→ℝ≥0∞:=fun n=>ENNReal.ofReal ‖Φ (actualRationalSelector Φ r n x) x‖
  have hm:Monotone V:=monotone_nat_of_le_succ fun n=>by
    unfold V;rw [actualRationalSelector_norm_succ];exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have h₁:∀n,V n≤actualRationalMax Φ x:=by
    intro n
    induction n with
    | zero=>exact le_iSup (fun q:ℚ=>ENNReal.ofReal ‖Φ (actualEndpointTime (q:ℝ)) x‖) (r 0)
    | succ n ih=>
      change ENNReal.ofReal ‖Φ (actualRationalSelector Φ r (n+1) x) x‖≤_
      rw [actualRationalSelector_norm_succ,ENNReal.ofReal_max]
      exact max_le ih (le_iSup (fun q:ℚ=>ENNReal.ofReal ‖Φ (actualEndpointTime (q:ℝ)) x‖) (r (n+1)))
  have hEq:(⨆n,V n)=actualRationalMax Φ x:=by
    refine le_antisymm (iSup_le h₁) ?_
    unfold actualRationalMax
    apply iSup_le
    intro q
    obtain ⟨n,rfl⟩:=hr q
    exact (ENNReal.ofReal_le_ofReal (actualRationalSelector_dominates Φ r n x)).trans (le_iSup V n)
  have hFin:actualRationalMax Φ x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (actualRationalMax_le_ofReal Φ hB x)
  have hL:=tendsto_atTop_iSup hm
  rw [hEq] at hL
  simpa only [V,Function.comp_def,ENNReal.toReal_ofReal (norm_nonneg _)] using (ENNReal.continuousAt_toReal hFin).tendsto.comp hL

theorem actualRationalMax_lorentz {p:ℝ}(hp:1<p)(Φ:ℝ→ℝ→ℂ)
    (hΦ:Continuous (fun z:ℝ×ℝ=>Φ z.1 z.2)){B:ℝ}(hB0:0≤B)(hB:∀t x,|t|≤1→‖Φ t x‖≤B)
    {K:ℝ≥0∞}(h:∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→actualLorentzPower volume (fun x=>Φ (T x) x) p≤K):
    actualLorentzPower volume (fun x=>((actualRationalMax Φ x).toReal:ℂ)) p≤K:=by
  obtain ⟨r,hr⟩:=exists_surjective_nat ℚ
  let F:ℕ→ℝ→ℂ:=fun n x=>(‖Φ (actualRationalSelector Φ r n x) x‖:ℂ)
  let G:ℝ→ℂ:=fun x=>((actualRationalMax Φ x).toReal:ℂ)
  have hFm(n:ℕ):Measurable (F n):=Complex.continuous_ofReal.measurable.comp
    (hΦ.measurable.comp ((actualRationalSelector_data Φ hΦ r n).1.prodMk measurable_id)).norm
  have hGm:Measurable G:=Complex.continuous_ofReal.measurable.comp (actualRationalMax_measurable Φ hΦ).ennreal_toReal
  have hFb(n:ℕ)(x:ℝ):‖F n x‖≤B:=by
    unfold F;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact hB _ _ ((actualRationalSelector_data Φ hΦ r n).2 x)
  have hGb(x:ℝ):‖G x‖≤B:=by
    unfold G;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (actualRationalMax_le_ofReal Φ hB x)).trans_eq (ENNReal.toReal_ofReal hB0)
  have hL(x:ℝ):Tendsto (fun n=>F n x) atTop (𝓝 (G x)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (actualRationalSelector_limit Φ r hr hB x)
  have hF(n:ℕ):actualLorentzPower volume (F n) p≤K:=by
    rw [actualLorentzPower_norm_congr volume _ (fun x=>Φ (actualRationalSelector Φ r n x) x) (fun x=>by
      unfold F;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]) p]
    exact h _ (actualRationalSelector_data Φ hΦ r n).1 (actualRationalSelector_data Φ hΦ r n).2
  exact (actualLorentzPower_bounded_fatou volume F G hFm hGm hL hB0 hFb hGb hp).trans
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hF)))

theorem actualCrossingHigh_maximal {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      actualLorentzPower volume (fun x=>((actualRationalMax (fun t x=>actualCrossingHighMultiplier α
        (actualCrossingOrder α p) t x g) x).toReal:ℂ)) p≤K*(∫⁻x,‖g x‖ₑ^p):=by
  obtain ⟨K,hK,H⟩:=actualCrossingHigh_linearized hα hα1 hp hp3
  refine ⟨K,hK,?_⟩
  intro g
  let s:=actualCrossingOrder α p
  have hs:0<s:=actualCrossingOrder_pos hα hα1 hp hp3
  let B:=2*(∫ξ,‖actualEndpointFourier g ξ‖)/(2*Real.pi)
  have hB:0≤B:=div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _=>norm_nonneg _)) Real.two_pi_pos.le
  refine actualRationalMax_lorentz (by linarith) (B:=B) _ ?_ hB ?_ ?_
  · simp_rw [actualCrossingHigh_eq]
    exact actualCrossingCutoffMultiplier_continuous hα hs _ actualCrossingHighBump_data.1 2 actualCrossingHighBump_data.2 g
  · intro t x ht
    rw [actualCrossingHigh_eq]
    exact actualCrossingCutoffMultiplier_bound hα hs _ actualCrossingHighBump_data.1 (by norm_num) actualCrossingHighBump_data.2 _ _ _
  · intro T hT ht
    exact H T hT ht g

end
end R532
