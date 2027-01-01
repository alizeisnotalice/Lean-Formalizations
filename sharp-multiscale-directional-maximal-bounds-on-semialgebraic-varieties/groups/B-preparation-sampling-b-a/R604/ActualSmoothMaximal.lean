module
public import R604.ActualSmoothL2Lower

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def smoothGroupMaxRat {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient n)
    (f:AmbientL2 n) (x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),
    ENNReal.ofReal ‖actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) f x‖

theorem smoothGroupMaxRat_measurable {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient n)
    (f:AmbientL2 n):Measurable (smoothGroupMaxRat E v f):=by
  unfold smoothGroupMaxRat
  apply Measurable.biSup (E:Set ι) E.finite_toSet.countable
  intro z hz
  apply Measurable.iSup
  intro r
  apply Measurable.iSup
  intro hr
  exact (Lp.stronglyMeasurable _).measurable.norm.ennreal_ofReal

theorem groupMaximal_rat_ae {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient n)
    (f:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,groupMaximal E v f x=
      ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal (groupAverage (v z) (fun i=>(r i:ℝ)) f x):=by
  have hf:Measurable (f:Ambient n→ℂ):=(Lp.stronglyMeasurable f).measurable
  have hAll:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℝ,(∀i,0<r i)→IntegrableOn (groupShiftNorm (v z) f x) (groupRadiusBox r):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>groupLocal_integrable (v z) f hf (memLp_two_power_finite (Lp.memLp f)))
  filter_upwards [hAll] with x hx
  unfold groupMaximal
  congr 1
  funext z
  congr 1
  funext hz
  have hEq:∀r:Fin s→ℝ,∀hr:∀i,0<r i,ENNReal.ofReal (groupAverage (v z) r f x)=groupRadiusAvg (v z) r f x:=
    fun r hr=>groupAverage_eq_radiusAvg (v z) r hr f hf x (hx z hz r hr)
  have hRat:∀r:Fin s→ℚ,∀hr:∀i,0<r i,ENNReal.ofReal (groupAverage (v z) (fun i=>(r i:ℝ)) f x)=
    groupRadiusAvg (v z) (fun i=>(r i:ℝ)) f x:=
    fun r hr=>hEq _ (fun i=>by exact_mod_cast hr i)
  calc
    _=(⨆r:Fin s→ℝ,⨆(_:∀i,0<r i),groupRadiusAvg (v z) r f x):=by
      congr 1
      funext r
      congr 1
      funext hr
      exact hEq r hr
    _=(⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),groupRadiusAvg (v z) (fun i=>(r i:ℝ)) f x):=groupRadiusAvg_allRadii_rat _ _ _
    _=_:=by
      congr 1
      funext r
      congr 1
      funext hr
      exact (hRat r hr).symm

theorem groupMaximal_singleton_le {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient n)
    {z:ι} (hz:z∈E) (f:Ambient n→ℂ) (x:Ambient n):
    groupMaximal ({()}:Finset Unit) (fun _=>v z) f x≤groupMaximal E v f x:=by
  unfold groupMaximal
  apply iSup_le;intro u
  apply iSup_le;intro hu
  exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)

/-- The full positive independent-radius maximal function and its
actual smooth Fourier reduction, on unrestricted L² inputs, not
merely finite truncations or Schwartz input. -/
theorem actual_smooth_reduction (n s:ℕ):
    ∃c:ℝ,∃C:ℝ≥0∞,0<c∧C≠⊤∧∀{ι:Type*} (E:Finset ι)
      (v:ι→Fin s→Ambient (n+1)) (f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume,
      ENNReal.ofReal c*groupMaximal E v f x≤smoothGroupMaxRat E v (ambientAbsLp f) x∧
        smoothGroupMaxRat E v f x≤C*groupMaximal E v f x:=by
  obtain ⟨c,hc,Hlow⟩:=actualSmoothGroup_lower n s
  obtain ⟨C,hC,Hup⟩:=actualSmoothGroup_L2_upper n s
  refine ⟨c,C,hc,hC,fun E v f=>?_⟩
  have hLow:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,
    c*groupAverage (v z) (fun i=>(r i:ℝ)) f x≤
      ‖actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) (ambientAbsLp f) x‖:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>(ae_all_iff).mpr (fun r=>Hlow (v z) (fun i=>(r i:ℝ)) f))
  have hUp:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,
    ENNReal.ofReal ‖actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) f x‖≤
      C*groupMaximal ({()}:Finset Unit) (fun _=>v z) f x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>(ae_all_iff).mpr (fun r=>Hup (v z) (fun i=>(r i:ℝ)) f))
  filter_upwards [hLow,hUp,groupMaximal_rat_ae E v f] with x hLow hUp hRat
  constructor
  · rw [hRat]
    simp only [ENNReal.mul_iSup]
    apply iSup_le;intro z
    apply iSup_le;intro hz
    apply iSup_le;intro r
    apply iSup_le;intro hr
    rw [←ENNReal.ofReal_mul hc.le]
    exact (ENNReal.ofReal_le_ofReal (hLow z hz r)).trans
      (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r
        (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal ‖actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) (ambientAbsLp f) x‖) hr))))
  · unfold smoothGroupMaxRat
    apply iSup_le;intro z
    apply iSup_le;intro hz
    apply iSup_le;intro r
    apply iSup_le;intro hr
    exact (hUp z hz r).trans (mul_le_mul' le_rfl (groupMaximal_singleton_le E v hz f x))

end
end R604
