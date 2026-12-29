module
public import R532.ActualAnnularMixedTerminal
public import R532.ActualAnnularCrossingGeometricFinal

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

def mixedMax (n:ℕ)(v:ℕ→ℝ):ℝ:=(Finset.range (n+1)).sup' ⟨0,by simp⟩ v

theorem mixedMax_measurable (n:ℕ)(v:ℕ→ℝ→ℝ)(hv:∀i,Measurable (v i)):
    Measurable (fun u=>mixedMax n (fun i=>v i u)):=by
  unfold mixedMax
  have H:=Finset.measurable_sup' (s:=Finset.range (n+1)) (Finset.nonempty_range_iff.mpr (by omega))
    (f:=v) (fun i _=>hv i)
  convert H using 1
  ext u
  simp[Finset.sup'_apply]

theorem mixedMax_arg (n:ℕ)(v:ℕ→ℝ→ℝ)(hv:∀i,Measurable (v i)):
    ∃arg:ℝ→ℕ,Measurable arg∧(∀u,arg u≤n)∧∀u,v (arg u) u=mixedMax n (fun i=>v i u):=by
  obtain ⟨arg,ha,hm,hmax,_⟩:=annular_measurable_argmax v hv (List.range (n+1)) 0
  have hR:∀u,arg u≤n:=by
    intro u
    rcases List.mem_cons.mp (hm u) with h|h
    · simp[h]
    · have H:=List.mem_range.mp h
      omega
  refine ⟨arg,ha,hR,?_⟩
  intro u
  unfold mixedMax
  apply le_antisymm
  · exact Finset.le_sup' (f:=fun i=>v i u) (Finset.mem_range.mpr (by have H:=hR u;omega))
  · apply Finset.sup'_le
    intro i hi
    exact hmax u i (List.mem_cons.mpr (Or.inr (List.mem_range.mpr (Finset.mem_range.mp hi))))

theorem mixed_max_integral {E:Set ℝ}(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (n:ℕ)(v:ℕ→ℝ→ℝ)(hv:∀i,Measurable (v i))(hvn:∀i u,0≤v i u)
    (hvb:∀i,∃B:ℝ,∀u,v i u≤B)
    (p A K:ℝ)(hp:1<p)(hA:1-1/p≤A)(hK:0≤K)
    (V:ℕ→ℝ)(hV:∀i,0≤V i)
    (hLocal:∀i≤n,∀F⊆E,MeasurableSet F→(∫u in F,v i u)≤K*(volume.real F)^A*(V i)^(1/p)):
    (∫u in E,mixedMax n (fun i=>v i u))≤K*(volume.real E)^A*(∑i∈Finset.range (n+1),V i)^(1/p):=by
  obtain ⟨arg,harg,hargR,hargMax⟩:=mixedMax_arg n v hv
  let F:=fun i=>E∩arg ⁻¹' {i}
  have hFm:∀i,MeasurableSet (F i):=fun i=>hE.inter (harg (measurableSet_singleton _))
  have hSub:∀i,F i⊆E:=fun _=>inter_subset_left
  have hFfin:∀i,volume (F i)≠⊤:=fun i=>ne_top_of_le_ne_top hVol (measure_mono (hSub i))
  have hDis:PairwiseDisjoint (↑(Finset.range (n+1))) F:=by
    intro i hi j hj hij
    change Disjoint (F i) (F j)
    rw[Set.disjoint_left]
    intro u hu hv
    exact hij (by have H:=hu.2;have H':=hv.2;simpa using (show arg u=i from H).symm.trans (show arg u=j from H'))
  have hCov:E=⋃i∈Finset.range (n+1),F i:=by
    ext u
    constructor
    · intro hu
      exact mem_iUnion.mpr ⟨arg u,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by have H:=hargR u;omega),hu,rfl⟩⟩
    · intro hu
      obtain ⟨i,hi⟩:=mem_iUnion.mp hu
      obtain ⟨_,h⟩:=mem_iUnion.mp hi
      exact h.1
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hI:∀i,IntegrableOn (v i) E:=by
    intro i
    obtain ⟨B,hB⟩:=hvb i
    apply (integrable_const B).mono' (hv i).aestronglyMeasurable
    exact ae_of_all _ fun u=>by rw[Real.norm_of_nonneg (hvn i u)];exact hB u
  have hMass:∑i∈Finset.range (n+1),volume.real (F i)=volume.real E:=by
    conv_rhs=>rw[hCov,measureReal_biUnion_finset hDis (fun i _=>hFm i) (fun i _=>hFfin i)]
  have hMaxI:IntegrableOn (fun u=>mixedMax n (fun i=>v i u)) E:=by
    have hBd:∀u, mixedMax n (fun i=>v i u)≤∑i∈Finset.range (n+1),v i u:=by
      intro u
      rw[←hargMax u]
      exact Finset.single_le_sum (fun i _=>hvn i u) (Finset.mem_range.mpr (by have H:=hargR u;omega))
    apply (integrable_finsetSum _ (fun i (_:i∈Finset.range (n+1))=>hI i)).mono'
      (mixedMax_measurable n v hv).aestronglyMeasurable
    exact ae_of_all _ fun u=>by rw[←hargMax u,Real.norm_of_nonneg (hvn _ _)];rw[hargMax u];exact hBd u
  conv_lhs=>rw[hCov]
  rw[integral_biUnion_finset _ (fun i _=>hFm i) hDis (fun i _=>hMaxI.mono_set (hSub i))]
  calc
    _=∑i∈Finset.range (n+1),∫u in F i,v i u:=by
      apply Finset.sum_congr rfl
      intro i hi
      apply setIntegral_congr_fun (hFm i)
      intro u hu
      change mixedMax n (fun k=>v k u)=v i u
      rw[←hargMax u,show arg u=i from hu.2]
    _≤∑i∈Finset.range (n+1),K*(volume.real (F i))^A*(V i)^(1/p):=
      Finset.sum_le_sum fun i hi=>hLocal i (by have H:=Finset.mem_range.mp hi;omega) (F i) (hSub i) (hFm i)
    _=K*(∑i∈Finset.range (n+1),(volume.real (F i))^A*(V i)^(1/p)):=by
      rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
    _≤_:= (mul_le_mul_of_nonneg_left (mixed_mass_holder _ _ _ p A _ _ hp hA
      (fun _ _=>measureReal_nonneg) (fun i _=>hV i) hMass.le le_rfl) hK).trans_eq (by ring)

end
end R532
