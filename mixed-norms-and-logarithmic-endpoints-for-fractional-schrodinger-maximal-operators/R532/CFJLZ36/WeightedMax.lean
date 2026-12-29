module
public import R532.CFJLZ36.WeightedLayer

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem lorentz_restrict {g:ℝ→ℝ}(hg:Measurable g){Ω:Set ℝ}(hΩ:MeasurableSet Ω)
    {l:ℝ}(hl:0<l):
    lorentzLayer (Ω.indicator g)≤ENNReal.ofReal l*(volume Ω)^(1/2:ℝ)+
        lorentzTail (tailDistribution g) l:=by
  have he : Ioi (0:ℝ) = Ioc 0 l ∪ Ioi l:=by
    ext x;simp only [mem_Ioi,mem_union,mem_Ioc];constructor
    · intro hx;by_cases h:x≤l;exact Or.inl ⟨hx,h⟩;exact Or.inr (lt_of_not_ge h)
    · rintro (h|h);exact h.1;exact hl.trans h
  have hd:Disjoint (Ioc 0 l) (Ioi l):=by
    rw [Set.disjoint_left];intro x hx hx';exact (not_lt_of_ge hx.2) hx'
  have hF:=tailDistribution_measurable (Ω.indicator g)
  unfold lorentzLayer lorentzTail
  rw [he,lintegral_union measurableSet_Ioi hd]
  apply add_le_add
  · calc
      _ ≤ ∫⁻u in Ioc 0 l,(volume Ω)^(1/2:ℝ):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
        unfold tailDistribution
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        apply measure_mono
        intro x hx
        by_contra hxΩ
        have h:=hx
        change u<Ω.indicator g x at h
        rw [indicator_of_notMem hxΩ] at h
        exact (not_lt_of_ge hu.1.le) h
      _ = _:=by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero,mul_comm]
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    unfold tailDistribution
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply measure_mono
    intro x hx
    by_cases h:x∈Ω
    · simpa [indicator_of_mem h] using hx
    · have H:=hx
      change u<Ω.indicator g x at H
      rw [indicator_of_notMem h] at H
      exact False.elim ((not_lt_of_ge (hl.trans hu).le) H)

theorem ennreal_add_sq (x y:ℝ≥0∞):(x+y)^(2:ℝ)≤2*(x^2+y^2):=by
  rw [show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast]
  by_cases hx:x=⊤
  · simp [hx]
  by_cases hy:y=⊤
  · simp [hx,hy]
  rw [←ENNReal.ofReal_toReal hx,←ENNReal.ofReal_toReal hy,←ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_pow (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat,
    ←ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x.toReal-y.toReal)])

def levelRegion (m:ℝ→ℝ)(K l:ℝ):Set ℝ:={x|l<K*m x}

theorem maxWeighted {m:ℝ→ℝ}(hm:Measurable m)(hmn:∀x:ℝ,0 ≤ m x){K q:ℝ}(hK:0<K)(hq:2<q):
    (∫⁻l in Ioi (0:ℝ),ENNReal.ofReal (l^(q-3))*
      (∫⁻x in levelRegion m K l,ENNReal.ofReal (m x^2)))=
    ENNReal.ofReal (K^(q-2)/(q-2))*(∫⁻x,ENNReal.ofReal (m x^q)):=by
  have hh:Measurable (fun x:ℝ=>K*m x):=hm.const_mul K
  have hw:Measurable (fun x:ℝ=>ENNReal.ofReal (m x^2)):=(hm.pow_const (2:ℕ)).ennreal_ofReal
  have H:=layerWeighted hh (fun x=>mul_nonneg hK.le (hmn x)) hw (by linarith:0<q-2)
  rw [show q-2-1=q-3 by ring] at H
  unfold levelRegion
  rw [H]
  have he (x:ℝ):ENNReal.ofReal (m x^2)*ENNReal.ofReal ((K*m x)^(q-2))=
      ENNReal.ofReal (K^(q-2))*ENNReal.ofReal (m x^q):=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _),Real.mul_rpow hK.le (hmn x),
      show (m x)^2*(K^(q-2)*(m x)^(q-2))=K^(q-2)*(m x^(2:ℝ)*m x^(q-2)) by rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast];ring]
    by_cases hz:m x=0
    · simp [hz,Real.zero_rpow (by linarith:q≠0)]
    · rw [←Real.rpow_add (lt_of_le_of_ne (hmn x) (Ne.symm hz)),show 2+(q-2)=q by ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
  simp_rw [he]
  have hme:Measurable (fun x:ℝ=>ENNReal.ofReal (m x^q)):=(hm.pow_const q).ennreal_ofReal
  rw [lintegral_const_mul _ hme,←mul_assoc,←ENNReal.ofReal_mul (one_div_nonneg.mpr (by linarith))]
  congr 2;ring

end
end R532.CFJLZ36
