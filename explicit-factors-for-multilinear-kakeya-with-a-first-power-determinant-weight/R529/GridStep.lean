module
public import R529.BigDyadicGrid

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000
variable {n N:ℕ}

def gridMean (a:Coord n)(s:ℝ)(r:Coord n→ℝ)(b:TensorBits n N):ℝ:=
  ((s*dyadicLength N)^n)⁻¹*(∫x in gridCell a s b,r x)

def gridStep (a:Coord n)(s:ℝ)(r:Coord n→ℝ)(N:ℕ)(x:Coord n):ℝ:=
  ∑b:TensorBits n N,(gridCell a s b).indicator (fun _=>gridMean a s r b) x

lemma gridStep_measurable (a:Coord n)(s:ℝ)(r:Coord n→ℝ)(N:ℕ):Measurable (gridStep a s r N):=
  Finset.measurable_fun_sum _ (fun b _=>measurable_const.indicator (cubeRect_measurable _ _))

lemma gridStep_nonneg (a:Coord n){s:ℝ}(hs:0<s){r:Coord n→ℝ}(hr:∀x,0≤r x)(N:ℕ)(x:Coord n):
    0≤gridStep a s r N x:=by
  unfold gridStep
  apply sum_nonneg
  intro b hb
  apply Set.indicator_nonneg
  intro y hy
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg hs.le (dyadicLength_pos N).le) n)) (integral_nonneg hr)

lemma gridStep_integrable (a:Coord n){s:ℝ}(hs:0<s)(r:Coord n→ℝ)(N:ℕ):
    Integrable (gridStep a s r N) volume:=by
  unfold gridStep
  apply integrable_finsetSum _
  intro b hb
  exact (integrableOn_const (by rw [gridCell_measure a hs];exact ENNReal.ofReal_ne_top)).integrable_indicator (cubeRect_measurable _ _)

lemma gridStep_eq_gridMean (a:Coord n){s:ℝ}(hs:0<s)(r:Coord n→ℝ)(b:TensorBits n N){x:Coord n}(hx:x∈gridCell a s b):
    gridStep a s r N x=gridMean a s r b:=by
  classical
  unfold gridStep
  rw [sum_eq_single b (fun c _ hc=>?_) (fun h=>False.elim (h (mem_univ _))),Set.indicator_of_mem hx]
  exact Set.indicator_of_notMem (fun h=>Set.disjoint_left.mp (gridCell_pairwise a hs hc) h hx) _

lemma gridStep_zero_off (a:Coord n){s:ℝ}(hs:0<s)(r:Coord n→ℝ)(N:ℕ){x:Coord n}(hx:x∉cubeRect a s):
    gridStep a s r N x=0:=by
  unfold gridStep
  have H (b:TensorBits n N):x∉gridCell a s b:=fun h=>hx (gridCell_subset a hs b h)
  simp [Set.indicator_of_notMem (H _)]

lemma gridMean_mass (a:Coord n){s:ℝ}(hs:0<s)(r:Coord n→ℝ)(b:TensorBits n N):
    (s*dyadicLength N)^n*gridMean a s r b=∫x in gridCell a s b,r x:=by
  unfold gridMean
  rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (mul_pos hs (dyadicLength_pos N)).ne'),one_mul]

lemma gridStep_integral (a:Coord n){s:ℝ}(hs:0<s){r:Coord n→ℝ}(hr:IntegrableOn r (cubeRect a s) volume)(N:ℕ):
    (∫x,gridStep a s r N x)=∫x in cubeRect a s,r x:=by
  unfold gridStep
  rw [integral_finsetSum (f:=fun b:TensorBits n N=>(gridCell a s b).indicator (fun _=>gridMean a s r b)) _ (fun b _=>(integrableOn_const (by rw [gridCell_measure a hs];exact ENNReal.ofReal_ne_top)).integrable_indicator (cubeRect_measurable _ _)),
      gridCell_integral_sum a hs hr]
  apply sum_congr rfl
  intro b hb
  rw [integral_indicator (show MeasurableSet (gridCell a s b) from cubeRect_measurable _ _),integral_const,measureReal_def,Measure.restrict_apply_univ,
    gridCell_measure a hs,ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hs.le (dyadicLength_pos N).le) _),smul_eq_mul,gridMean_mass a hs]

lemma gridMean_difference (a:Coord n){s:ℝ}(hs:0<s){r g:Coord n→ℝ}
    (hr:IntegrableOn r (cubeRect a s) volume)(hg:IntegrableOn g (cubeRect a s) volume)(b:TensorBits n N):
    |gridMean a s r b-gridMean a s g b|≤
      ((s*dyadicLength N)^n)⁻¹*(∫x in gridCell a s b,|r x-g x|):=by
  unfold gridMean
  rw [←mul_sub,←integral_sub (hr.mono_set (gridCell_subset a hs b)) (hg.mono_set (gridCell_subset a hs b)),abs_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg hs.le (dyadicLength_pos N).le) n))]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr (pow_nonneg (mul_nonneg hs.le (dyadicLength_pos N).le) n))

lemma gridStep_L1_contract (a:Coord n){s:ℝ}(hs:0<s){r g:Coord n→ℝ}
    (hr:IntegrableOn r (cubeRect a s) volume)(hg:IntegrableOn g (cubeRect a s) volume)(N:ℕ):
    (∫x in cubeRect a s,|gridStep a s r N x-gridStep a s g N x|)≤∫x in cubeRect a s,|r x-g x|:=by
  have h1:IntegrableOn (fun x=>|gridStep a s r N x-gridStep a s g N x|) (cubeRect a s) volume:=((gridStep_integrable a hs r N).sub (gridStep_integrable a hs g N)).abs.integrableOn
  have h2:IntegrableOn (fun x=>|r x-g x|) (cubeRect a s) volume:=(hr.sub hg).abs
  rw [gridCell_integral_sum (N:=N) a hs h1,gridCell_integral_sum (N:=N) a hs h2]
  apply sum_le_sum
  intro b hb
  have H: Set.EqOn (fun x=>|gridStep a s r N x-gridStep a s g N x|)
      (fun _=>|gridMean a s r b-gridMean a s g b|) (gridCell a s b):=by
    intro x hx
    dsimp only
    rw [gridStep_eq_gridMean a hs r b hx,gridStep_eq_gridMean a hs g b hx]
  rw [setIntegral_congr_fun (show MeasurableSet (gridCell a s b) from cubeRect_measurable _ _) H,integral_const,measureReal_def,Measure.restrict_apply_univ,
    gridCell_measure a hs,ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hs.le (dyadicLength_pos N).le) _),smul_eq_mul]
  have hpos:0<(s*dyadicLength N)^n:=pow_pos (mul_pos hs (dyadicLength_pos N)) _
  calc
    _≤(s*dyadicLength N)^n*(((s*dyadicLength N)^n)⁻¹*(∫x in gridCell a s b,|r x-g x|)):=
      mul_le_mul_of_nonneg_left (gridMean_difference a hs hr hg b) hpos.le
    _=_:=by rw [←mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]

lemma gridMean_continuous_error (a:Coord n){s:ℝ}(hs:0<s){g:Coord n→ℝ}(hg:Continuous g){ε:ℝ}(hε:0<ε):
    ∃N₀:ℕ,∀N≥N₀,∀x∈cubeRect a s,|gridStep a s g N x-g x|≤ε:=by
  obtain ⟨δ,hδ,hδu⟩:=Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
    (s:=closedCubeRect a s) hg.continuousOn) ε hε
  have ht:Tendsto (fun N=>2*s*dyadicLength N) atTop (𝓝 0):=by
    have H:Tendsto dyadicLength atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using H.const_mul (2*s)
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp (ht.eventually (Iio_mem_nhds hδ))
  refine ⟨N₀,fun N hN x hx=>?_⟩
  have hx':x∈⋃b:TensorBits n N,gridCell a s b:=gridCell_cover a hs |>.symm ▸ hx
  obtain ⟨b,hb⟩:=mem_iUnion.mp hx'
  rw [gridStep_eq_gridMean a hs g b hb]
  have H:∀y∈gridCell a s b,|g y-g x|≤ε:=by
    intro y hy
    have hD:dist y x<δ:=by
      calc
        _≤dist y (gridCorner a s b)+dist (gridCorner a s b) x:=dist_triangle _ _ _
        _≤s*dyadicLength N+s*dyadicLength N:=add_le_add (gridCell_dist_corner a hs b hy)
          (by rw [dist_comm];exact gridCell_dist_corner a hs b hb)
        _<δ:=by linarith [hN₀ N hN]
    exact (hδu y (cubeRect_subset_closed a s (gridCell_subset a hs b hy)) x (cubeRect_subset_closed a s hx) hD).le
  let μ:Measure (Coord n):=volume.restrict (gridCell a s b)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ,gridCell_measure a hs];exact ENNReal.ofReal_lt_top⟩
  have hμ:(μ Set.univ).toReal=(s*dyadicLength N)^n:=by dsimp [μ];rw [Measure.restrict_apply_univ,gridCell_measure a hs,ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hs.le (dyadicLength_pos N).le) _)]
  have hp:0<(μ Set.univ).toReal:=by rw [hμ];exact pow_pos (mul_pos hs (dyadicLength_pos N)) _
  have hI:Integrable g μ:=(cubeRect_integrable hg a s).mono_set (gridCell_subset a hs b)
  have he:normalizedMean μ g=gridMean a s g b:=by rw [normalizedMean,hμ,smul_eq_mul];rfl
  rw [←he,←normalizedMean_sub_const μ hp hI]
  exact normalizedMean_norm_le μ hp (hI.sub (integrable_const _)) (by
    filter_upwards [ae_restrict_mem (cubeRect_measurable (gridCorner a s b) (s*dyadicLength N))] with y hy
    exact H y hy)

end
end R529
