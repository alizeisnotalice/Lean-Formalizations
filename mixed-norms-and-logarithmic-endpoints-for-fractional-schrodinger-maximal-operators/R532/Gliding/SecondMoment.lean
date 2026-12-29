module
public import R532.Gliding.JitterProbability

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

/-- Finite second moment on any actual probability measure: if every
test is in [0,1], has mean between a and A, and off-diagonal
joint means at most b, then the event of no successful test is small. -/
theorem glide_second_moment {X J:Type*}[MeasurableSpace X][Fintype J]
    (ν:Measure X)[IsProbabilityMeasure ν]
    (f:J→X→ℝ)(hf:∀j,Measurable (f j))
    (hfB:∀j x,0≤f j x ∧ f j x≤1)
    {a A b:ℝ}(ha:0<a)(hA:0≤A)(hb:0≤b)(hJ:0<Fintype.card J)
    (hMean:∀j,a≤∫x,f j x∂ν)(hMeanU:∀j,(∫x,f j x∂ν)≤A)
    (hPair:∀j k,j≠k→(∫x,f j x*f k x∂ν)≤b):
    (ν {x|∀j,f j x=0}).toReal ≤
      A/((Fintype.card J:ℝ)*a^2)+b/a^2-1:=by
  let N:ℝ:=Fintype.card J
  let S:X→ℝ:=fun x=>∑j,f j x
  let E:Set X:={x|∀j,f j x=0}
  have hNp:0<N:=by unfold N;exact_mod_cast hJ
  have hMeas:Measurable S:=Finset.measurable_fun_sum _ (fun j _=>hf j)
  have hB:∀x,0≤S x ∧ S x≤N:=by
    intro x
    refine ⟨Finset.sum_nonneg (fun j _=>(hfB j x).1),?_⟩
    calc
      S x ≤ ∑j:J,(1:ℝ):=Finset.sum_le_sum (fun j _=>(hfB j x).2)
      _=N:=by simp [N]
  have hF(j):Integrable (f j) ν:=Integrable.of_bound (hf j).aestronglyMeasurable 1
    (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (hfB j x).1];exact (hfB j x).2))
  have hProd(j k):Integrable (fun x=>f j x*f k x) ν:=Integrable.of_bound ((hf j).mul (hf k)).aestronglyMeasurable 1
    (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (mul_nonneg (hfB j x).1 (hfB k x).1)];exact (mul_le_of_le_one_left (hfB k x).1 (hfB j x).2).trans (hfB k x).2))
  have hS:Integrable S ν:=Integrable.of_bound hMeas.aestronglyMeasurable N
    (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (hB x).1];exact (hB x).2))
  have hS₂:Integrable (fun x=>S x^2) ν:=Integrable.of_bound (hMeas.pow_const 2).aestronglyMeasurable (N^2)
    (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (hB x).1 (hB x).2 _))
  have hIntS:N*a≤∫x,S x∂ν:=by
    unfold S
    rw [integral_finsetSum _ (fun j _=>hF j)]
    calc
      _ ≤ ∑_j:J,a:=by simp [N]
      _ ≤ _:=Finset.sum_le_sum (fun j _=>hMean j)
  have hDiag(j:J):(∫x,f j x*f j x∂ν)≤A:=by
    refine (integral_mono (hProd j j) (hF j) (fun x=>?_)).trans (hMeanU j)
    exact mul_le_of_le_one_left (hfB j x).1 (hfB j x).2
  have hRow(j:J):(∑k:J,∫x,f j x*f k x∂ν)≤A+N*b:=by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    calc
      _ ≤ (∑k∈Finset.univ.erase j,b)+A:=add_le_add (Finset.sum_le_sum (fun k hk=>hPair j k (Finset.mem_erase.mp hk).1.symm)) (hDiag j)
      _ ≤ _:=by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hC:((Finset.univ.erase j).card:ℝ)≤N:=by unfold N;exact_mod_cast (show (Finset.univ.erase j).card≤Fintype.card J by simpa using Finset.card_le_card (erase_subset j Finset.univ))
        linarith [mul_le_mul_of_nonneg_right hC hb]
  have hIntS₂:(∫x,S x^2∂ν)≤N*A+N^2*b:=by
    have hE:(fun x=>S x^2)=fun x=>∑j:J,∑k:J,f j x*f k x:=by
      funext x
      simp only [S,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro j hj;apply Finset.sum_congr rfl;intro k hk;ring
    rw [hE,integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>hProd j k))]
    simp_rw [integral_finsetSum _ (fun k _=>hProd _ k)]
    change (∑j:J,∑k:J,∫x,f j x*f k x∂ν)≤_
    calc
      _ ≤ ∑_j:J,(A+N*b):=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hRow j)
      _ = _:=by rw [Finset.sum_const,nsmul_eq_mul];change N*(A+N*b)=_;ring
  have hEM:MeasurableSet E:=by
    have he:E=⋂j:J,{x|f j x=0}:=by ext x;simp [E]
    rw [he]
    exact MeasurableSet.iInter (fun j=> (measurableSet_singleton (0:ℝ)).preimage (hf j))
  let c:ℝ:=N*a
  have hc:0<c:=mul_pos hNp ha
  let G:X→ℝ:=fun x=>(S x-c)^2
  have hG:Integrable G ν:=by
    have h:(fun x=>G x)=fun x=>S x^2-2*c*S x+c^2:=by funext x;dsimp [G];ring
    change Integrable (fun x=>G x) ν
    rw [h]
    exact (hS₂.sub (hS.const_mul (2*c))).add (integrable_const _)
  have hGI:(∫x,G x∂ν)≤N*A+N^2*b-c^2:=by
    have h:(fun x=>G x)=fun x=>S x^2-2*c*S x+c^2:=by funext x;dsimp [G];ring
    rw [h,integral_add (f:=fun x=>S x^2-2*c*S x) (g:=fun _=>c^2) (hS₂.sub (hS.const_mul (2*c))) (integrable_const _),
      integral_sub (f:=fun x=>S x^2) (g:=fun x=>2*c*S x) hS₂ (hS.const_mul (2*c)),integral_const_mul,integral_const]
    simp [measureReal_def]
    have hI:2*c*c≤2*c*(∫x,S x∂ν):=mul_le_mul_of_nonneg_left hIntS (by positivity)
    linarith
  have hBound:∀x,(E.indicator (fun _=>c^2)) x≤G x:=by
    intro x
    by_cases hx:x∈E
    · rw [indicator_of_mem hx]
      have hZ:S x=0:=Finset.sum_eq_zero (fun j _=>hx j)
      simp [G,hZ]
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  have hInd:Integrable (E.indicator (fun _=>c^2)) ν:=(integrable_const _).indicator hEM
  have H:=integral_mono hInd hG hBound
  rw [integral_indicator hEM,setIntegral_const,smul_eq_mul,measureReal_def] at H
  have hR:(ν E).toReal*c^2 ≤ N*A+N^2*b-c^2:=H.trans hGI
  change (ν E).toReal ≤ _
  refine ((le_div_iff₀ (sq_pos_of_pos hc)).mpr hR).trans_eq ?_
  unfold c N at *
  field_simp

end
end R532
