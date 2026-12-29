module
public import R532.ActualCFJLZMeasureEndpoint

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000

/-- Level-set covering lower bound, without choosing a measurable
maximizer: a node of sufficient amplitude at each point suffices. -/
theorem actual_countable_tree_measure_lower {ι:Type*}[Countable ι](D:CFJLZTreeData ι)(S:Set ι)
    (hp:∀i∈S,0≤D.p i)(hw:∀i∈S,∀z,0≤D.w i z)(hwm:∀i∈S,Measurable (D.w i))
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0))
    (hfs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0))
    (μ:Measure Plane)(E:Set Plane)(hE:MeasurableSet E){a:ℝ}(ha:0≤a)
    (hcover:∀z∈E,∃r≤D.T.depth,∃k<D.T.nodeCount r,a≤‖infiniteTreeY D S r k z‖):
    ENNReal.ofReal (a^6)*μ E≤
      ∑r∈Finset.range (D.T.depth+1),∑k∈Finset.range (D.T.nodeCount r),
        ∫⁻z,sixthDensity (infiniteTreeY D S r k) z ∂μ:=by
  let I:=allTreeNodes D.T
  have hm:∀i∈I,Measurable (sixthDensity (infiniteTreeY D S i.1 i.2)):=by
    intro i hi
    have hme:Measurable (infiniteTreeY D S i.1 i.2):=
      measurable_of_tendsto_metrizable' (atTop:Filter (Finset ι))
        (fun s=>((partialTree D S s).Y i.1 i.2).continuous.measurable)
        (tendsto_pi_nhds.2 (infiniteTreeY_tendsto D S hp hw hwm hs hfs i.1 i.2))
    exact sixthDensity_measurable hme
  change ENNReal.ofReal (a^6)*μ E≤∑r∈Finset.range (D.T.depth+1),∑k∈Finset.range (D.T.nodeCount r),
    (fun i:ℕ×ℕ=>∫⁻z,sixthDensity (infiniteTreeY D S i.1 i.2) z ∂μ) (r,k)
  rw [←allTreeNodes_sum D.T (fun i=>∫⁻z,sixthDensity (infiniteTreeY D S i.1 i.2) z ∂μ)]
  change _≤∑i∈I,∫⁻z,sixthDensity (infiniteTreeY D S i.1 i.2) z ∂μ
  rw [←lintegral_finsetSum I hm]
  calc
    _ = ∫⁻z,E.indicator (fun _=>ENNReal.ofReal (a^6)) z ∂μ:=by rw [lintegral_indicator hE,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _:=by
      apply lintegral_mono
      intro z
      by_cases hz:z∈E
      · rw [Set.indicator_of_mem hz]
        obtain ⟨r,hr,k,hk,hh⟩:=hcover z hz
        have hi:(r,k)∈I:=Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩⟩
        change ENNReal.ofReal (a^6)≤∑i∈I,sixthDensity (infiniteTreeY D S i.1 i.2) z
        have hterm:ENNReal.ofReal (a^6)≤sixthDensity (infiniteTreeY D S r k) z:=ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hh 6)
        have hsingle:=Finset.single_le_sum (f:=fun i:ℕ×ℕ=>sixthDensity (infiniteTreeY D S i.1 i.2) z) (fun _ _=>zero_le) hi
        exact hterm.trans hsingle
      · rw [Set.indicator_of_notMem hz]; exact zero_le

/-- Exact numerical last d=3/2 step: with a=K^{-u/2} lam and
the actual measure-energy budget, the broad L³ distribution expression
gains as in the source, not an exponent-equivalent postulate. -/
theorem d32_numeric_finish {K H L lam M u δ C:ℝ}
    (hK:1≤K)(hH:0<H)(hHK:H≤K)(hL:0<L)(hRatio:K/H≤L)(hlam:0≤lam)(hM:0≤M)
    (hMu:M≤K^2)(hu:0≤u)(hδ:0≤δ)(hδ1:δ≤1)(hC:0≤C)
    (h:(K^(-u/2)*lam)^6*M≤C*H^(-2+2*δ)*K^δ):
    lam^2*M^(2/3:ℝ)≤C^(1/3:ℝ)*L^((2-2*δ)/3:ℝ)*K^(u+δ):=by
  by_cases hM0:M=0
  · simp [hM0,Real.zero_rpow (by norm_num : (2/3:ℝ)≠0)]
    positivity
  have hMp:0<M:=lt_of_le_of_ne hM (Ne.symm hM0)
  have hKp:0<K:=lt_of_lt_of_le zero_lt_one hK
  have hA:0≤K^(-u/2)*lam:=mul_nonneg (Real.rpow_nonneg hKp.le _) hlam
  have hh:=Real.rpow_le_rpow (mul_nonneg (pow_nonneg hA _) hM) h (by norm_num : (0:ℝ)≤1/3)
  have hcub:((K^(-u/2)*lam)^6)^(1/3:ℝ)=(K^(-u/2)*lam)^2:=by
    rw [←Real.rpow_natCast_mul hA,show ((6:ℕ):ℝ)*(1/3)=2 by norm_num,Real.rpow_two]
  rw [Real.mul_rpow (pow_nonneg hA _) hM,hcub,Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg hH.le _))
    (Real.rpow_nonneg hKp.le _),Real.mul_rpow hC (Real.rpow_nonneg hH.le _),←Real.rpow_mul hH.le,←Real.rpow_mul hKp.le] at hh
  have hm:=mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hM (1/3))
  have hleft:(K^(-u/2)*lam)^2*M^(1/3:ℝ)*M^(1/3:ℝ)=K^(-u)*lam^2*M^(2/3:ℝ):=by
    rw [mul_pow,←Real.rpow_mul_natCast hKp.le,show (-u/2)*((2:ℕ):ℝ)= -u by push_cast; ring]
    rw [show K^(-u)*lam^2*M^(1/3:ℝ)*M^(1/3:ℝ)=(K^(-u)*lam^2)*(M^(1/3:ℝ)*M^(1/3:ℝ)) by ring,
      ←Real.rpow_add hMp,show (1/3:ℝ)+1/3=2/3 by ring]
  rw [hleft] at hm
  have huK:0≤K^u:=Real.rpow_nonneg hKp.le _
  have hcancel:K^u*K^(-u)=1:=by rw [←Real.rpow_add hKp,add_neg_cancel,Real.rpow_zero]
  have hMult:=mul_le_mul_of_nonneg_left hm huK
  rw [show K^u*(K^(-u)*lam^2*M^(2/3:ℝ))=(K^u*K^(-u))*lam^2*M^(2/3:ℝ) by ring,hcancel,one_mul] at hMult
  apply hMult.trans
  have hm':M^(1/3:ℝ)≤K^(2/3:ℝ):=by
    have hh:=Real.rpow_le_rpow hM hMu (by norm_num : (0:ℝ)≤1/3)
    rwa [←Real.rpow_natCast_mul hKp.le,show ((2:ℕ):ℝ)*(1/3)=2/3 by norm_num] at hh
  let e:ℝ:=(2-2*δ)/3
  have he:0≤e:=by dsimp [e]; linarith
  have hratioPow: H^(-e) ≤ L^e*K^(-e):=by
    have hh:=Real.rpow_le_rpow (div_nonneg hKp.le hH.le) hRatio he
    rw [Real.div_rpow hKp.le hH.le,div_eq_mul_inv,←Real.rpow_neg hH.le] at hh
    have hc:=mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hKp.le (-e))
    rw [show K^e*H^(-e)*K^(-e)=(K^e*K^(-e))*H^(-e) by ring,
      ←Real.rpow_add hKp,add_neg_cancel,Real.rpow_zero,one_mul] at hc
    exact hc
  have h_exp:(-2+2*δ)*(1/3:ℝ) = -e:=by dsimp [e]; ring
  rw [h_exp]
  calc
    _ ≤ K^u*(C^(1/3:ℝ)*(L^e*K^(-e))*K^(δ*(1/3))*K^(2/3:ℝ)):=by
      gcongr
    _ = _:=by
      have hh:K^u*(C^(1/3:ℝ)*(L^e*K^(-e))*K^(δ*(1/3))*K^(2/3:ℝ))=
        C^(1/3:ℝ)*L^e*(K^u*K^(-e)*K^(δ*(1/3))*K^(2/3:ℝ)):=by ring
      rw [hh,←Real.rpow_add hKp,←Real.rpow_add hKp,←Real.rpow_add hKp]
      congr 2
      dsimp [e]
      ring

end
end R532.Decoupling
