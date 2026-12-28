module
public import R564R566.DivergentThreeEvents
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
open Set Filter Topology Function MeasureTheory Finset
namespace PTZ.R564R566
variable {X:Type*} [MeasurableSpace X]
variable (μ:Measure X) [IsProbabilityMeasure μ]
variable (S T:ℕ → X → X) (r:ℕ → ℕ)

theorem complex_triple_sub_bound (a b c A B C:ℂ)
    (ha:‖a‖≤1) (hb:‖b‖≤1) (hc:‖c‖≤1) (hA:‖A‖≤2) (hB:‖B‖≤2) :
    ‖a*b*c-A*B*C‖≤‖a-A‖+2*‖b-B‖+4*‖c-C‖ := by
  rw [show a*b*c-A*B*C=(a-A)*b*c+A*(b-B)*c+A*B*(c-C) by ring]
  refine (norm_add_le ((a-A)*b*c+A*(b-B)*c) (A*B*(c-C))).trans ?_
  refine (add_le_add (norm_add_le ((a-A)*b*c) (A*(b-B)*c)) (le_refl ‖A*B*(c-C)‖)).trans ?_
  simp only [norm_mul]
  have h1 : ‖a-A‖*‖b‖*‖c‖≤‖a-A‖ := by
    calc
      _ ≤ ‖a-A‖*1*1 := by gcongr
      _ = _ := by ring
  have h2 : ‖A‖*‖b-B‖*‖c‖≤2*‖b-B‖ := by
    calc
      _ ≤ 2*‖b-B‖*1 := by gcongr
      _ = _ := by ring
  have h3 : ‖A‖*‖B‖*‖c-C‖≤4*‖c-C‖ := by
    calc
      _ ≤ 2*2*‖c-C‖ := by gcongr
      _ = _ := by ring
  linarith

theorem triple_integral_sub_bound (hS:∀ n,MeasurePreserving (S n) μ μ)
    (hT:∀ n,MeasurePreserving (T n) μ μ) (f g h F G H:X → ℂ)
    (hmf:Measurable f) (hmg:Measurable g) (hmh:Measurable h)
    (hmF:Measurable F) (hmG:Measurable G) (hmH:Measurable H)
    (hf:∀ x,‖f x‖≤1) (hg:∀ x,‖g x‖≤1) (hh:∀ x,‖h x‖≤1)
    (hF:∀ x,‖F x‖≤2) (hG:∀ x,‖G x‖≤2) (hH:∀ x,‖H x‖≤2) (n:ℕ) :
    ‖threeFunctionIntegral μ S T f g h n-threeFunctionIntegral μ S T F G H n‖≤
      (∫ x,‖f x-F x‖ ∂μ)+2*(∫ x,‖g x-G x‖ ∂μ)+4*(∫ x,‖h x-H x‖ ∂μ) := by
  have hi : Integrable (fun x=>f x*g (S n x)*h (T n x)) μ :=
    Integrable.of_bound ((hmf.mul (hmg.comp (hS n).measurable)).mul
      (hmh.comp (hT n).measurable)).aestronglyMeasurable 1 (ae_of_all _ fun x=>by
        simp only [norm_mul]
        calc
          ‖f x‖*‖g (S n x)‖*‖h (T n x)‖ ≤ 1*1*1 := by gcongr <;> first | exact hf x | exact hg _ | exact hh _
          _ = _ := by norm_num)
  have hI : Integrable (fun x=>F x*G (S n x)*H (T n x)) μ :=
    Integrable.of_bound ((hmF.mul (hmG.comp (hS n).measurable)).mul
      (hmH.comp (hT n).measurable)).aestronglyMeasurable 8 (ae_of_all _ fun x=>by
        simp only [norm_mul]
        calc
          ‖F x‖*‖G (S n x)‖*‖H (T n x)‖ ≤ 2*2*2 := by gcongr <;> first | exact hF x | exact hG _ | exact hH _
          _ = _ := by norm_num)
  have hif : Integrable (fun x=>‖f x-F x‖) μ := Integrable.of_bound
    ((hmf.sub hmF).norm.aestronglyMeasurable) 3 (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith [hf x,hF x]))
  have hig : Integrable (fun x=>‖g x-G x‖) μ := Integrable.of_bound
    ((hmg.sub hmG).norm.aestronglyMeasurable) 3 (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith [hg x,hG x]))
  have hih : Integrable (fun x=>‖h x-H x‖) μ := Integrable.of_bound
    ((hmh.sub hmH).norm.aestronglyMeasurable) 3 (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith [hh x,hH x]))
  have hgi : Integrable (fun x=>‖g (S n x)-G (S n x)‖) μ := (hS n).integrable_comp_of_integrable hig
  have hhi : Integrable (fun x=>‖h (T n x)-H (T n x)‖) μ := (hT n).integrable_comp_of_integrable hih
  have hgi' : (∫ x,‖g (S n x)-G (S n x)‖ ∂μ)=(∫ x,‖g x-G x‖ ∂μ) := by
    have hmap := integral_map_of_stronglyMeasurable (μ:=μ) (hS n).measurable ((hmg.sub hmG).norm.stronglyMeasurable)
    rw [(hS n).map_eq] at hmap
    exact hmap.symm
  have hhi' : (∫ x,‖h (T n x)-H (T n x)‖ ∂μ)=(∫ x,‖h x-H x‖ ∂μ) := by
    have hmap := integral_map_of_stronglyMeasurable (μ:=μ) (hT n).measurable ((hmh.sub hmH).norm.stronglyMeasurable)
    rw [(hT n).map_eq] at hmap
    exact hmap.symm
  unfold threeFunctionIntegral
  rw [←integral_sub hi hI]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x,‖f x-F x‖+2*‖g (S n x)-G (S n x)‖+4*‖h (T n x)-H (T n x)‖ ∂μ := by
      apply integral_mono (hi.sub hI).norm ((hif.add (hgi.const_mul _)).add (hhi.const_mul _))
      intro x
      exact complex_triple_sub_bound _ _ _ _ _ _ (hf x) (hg _) (hh _) (hF x) (hG _)
    _ = _ := by
      rw [integral_add]
      · rw [integral_add hif (hgi.const_mul (2:ℝ)),integral_const_mul,integral_const_mul,hgi',hhi']
      · exact hif.add (hgi.const_mul (2:ℝ))
      · exact hhi.const_mul (4:ℝ)

theorem triple_average_sub_bound (f g h F G H:X → ℂ) (D:ℝ) (hD:0≤D)
    (hbd:∀ n,‖threeFunctionIntegral μ S T f g h n-threeFunctionIntegral μ S T F G H n‖≤D)
    (N:ℕ) : ‖threeFunctionAverage μ S T r f g h N-threeFunctionAverage μ S T r F G H N‖≤D := by
  by_cases hn:N=0
  · simpa [threeFunctionAverage,hn]
  unfold threeFunctionAverage
  rw [←sub_div,←sum_sub_distrib,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j∈range N,D := sum_le_sum fun j _=>hbd (r j)
    _ = D*(N:ℝ) := by simp [nsmul_eq_mul,mul_comm]

theorem bounded_simple_approx (f:X → ℂ) (hm:Measurable f) (hf:∀ x,‖f x‖≤1)
    (δ:ℝ) (hδ:0<δ) : ∃ s:SimpleFunc X ℂ,(∀ x,‖s x‖≤2) ∧ (∫ x,‖f x-s x‖ ∂μ)<δ := by
  have hi : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hf)
  obtain ⟨n,hn⟩ := ((tendsto_integral_norm_approxOn_sub hm hi).eventually (gt_mem_nhds hδ)).exists
  refine ⟨SimpleFunc.approxOn f hm (Set.range f ∪ {0}) 0 (by simp) n,?_,?_⟩
  · intro x
    exact (SimpleFunc.norm_approxOn_zero_le hm (by simp : (0:ℂ)∈Set.range f ∪ {0}) x n).trans (by linarith [hf x])
  · simpa only [norm_sub_rev] using hn

theorem exists_three_divergent_events (hS:∀ n,MeasurePreserving (S n) μ μ)
    (hT:∀ n,MeasurePreserving (T n) μ μ) (f g h:X → ℂ)
    (hmf:Measurable f) (hmg:Measurable g) (hmh:Measurable h)
    (hf:∀ x,‖f x‖≤1) (hg:∀ x,‖g x‖≤1) (hh:∀ x,‖h x‖≤1)
    (hDiv:¬∃ L:ℂ,Tendsto (threeFunctionAverage μ S T r f g h) atTop (𝓝 L)) :
    ∃ A B C:Set X,MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧
      ¬∃ L:ℝ,Tendsto (threeEventAverage μ S T r A B C) atTop (𝓝 L) := by
  by_contra HD
  push_neg at HD
  apply hDiv
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨F,hF,hfF⟩:=bounded_simple_approx μ f hmf hf (ε/40) (by positivity)
  obtain ⟨G,hG,hgG⟩:=bounded_simple_approx μ g hmg hg (ε/40) (by positivity)
  obtain ⟨H,hH,hhH⟩:=bounded_simple_approx μ h hmh hh (ε/40) (by positivity)
  have herror : ∀ N,dist (threeFunctionAverage μ S T r f g h N) (threeFunctionAverage μ S T r F G H N)≤ε/5 := by
    intro N
    rw [dist_eq_norm]
    apply triple_average_sub_bound μ S T r _ _ _ _ _ _ _ (by positivity) _ N
    intro n
    exact (triple_integral_sub_bound μ S T hS hT f g h F G H hmf hmg hmh F.measurable G.measurable H.measurable
      hf hg hh hF hG hH n).trans (by linarith)
  obtain ⟨L,hL⟩:=triple_simple_converges μ S T r (fun n=>(hS n).measurable) (fun n=>(hT n).measurable) HD F G H
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hL.cauchySeq (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn=>?_⟩
  have H1:=dist_triangle (threeFunctionAverage μ S T r f g h m) (threeFunctionAverage μ S T r F G H m) (threeFunctionAverage μ S T r f g h n)
  have H2:=dist_triangle (threeFunctionAverage μ S T r F G H m) (threeFunctionAverage μ S T r F G H n) (threeFunctionAverage μ S T r f g h n)
  have H3:=hN m hm n hn
  have H4:=herror m
  have H5:=herror n
  rw [dist_comm (threeFunctionAverage μ S T r f g h n)] at H5
  linarith
end PTZ.R564R566
