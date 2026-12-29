module
public import R532.ActualCFJLZBroadNormalize

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def timeShift (t:ℝ):Plane≃ᵐ Plane where
  toFun z:=(z.1,z.2+t)
  invFun z:=(z.1,z.2-t)
  left_inv z:=by simp
  right_inv z:=by simp
  measurable_toFun:=by change Measurable (fun z:Plane=>(z.1,z.2+t));fun_prop
  measurable_invFun:=by change Measurable (fun z:Plane=>(z.1,z.2-t));fun_prop

def timeShiftFrequency (φ:ℝ→ℝ)(h:ℝ→ℂ)(t:ℝ)(ξ:ℝ):ℂ:=
  Complex.exp (Complex.I*((t*φ ξ:ℝ):ℂ))*h ξ

theorem timeShiftFrequency_norm (φ:ℝ→ℝ)(h:ℝ→ℂ)(t ξ:ℝ):
    ‖timeShiftFrequency φ h t ξ‖=‖h ξ‖:=by
  unfold timeShiftFrequency
  rw [norm_mul,Complex.norm_exp]
  simp [Complex.mul_re]

theorem timeShiftFrequency_measurable (φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)(t:ℝ):Measurable (timeShiftFrequency φ h t):=by
  unfold timeShiftFrequency;fun_prop

theorem timeShiftFrequency_memLp (φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)(t:ℝ):
    MemLp (timeShiftFrequency φ h t) 2 volume:=
  hLp.congr_norm (timeShiftFrequency_measurable φ h hφ hh t).aestronglyMeasurable (ae_of_all _ (fun ξ=>(timeShiftFrequency_norm φ h t ξ).symm))

theorem timeShift_evolution (φ:ℝ→ℝ)(h:ℝ→ℂ)(m:ℝ→ℂ)(t:ℝ)(z:Plane):
    actualPhaseEvolution φ (timeShiftFrequency φ h t) m z=actualPhaseEvolution φ h m (timeShift t z):=by
  unfold actualPhaseEvolution
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  unfold physicalPhaseDensity timeShiftFrequency
  change m ξ*(Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))*(Complex.exp (Complex.I*((t*φ ξ:ℝ):ℂ))*h ξ)/(2*(Real.pi:ℂ)))=
    m ξ*(Complex.exp (Complex.I*((z.1*ξ+(z.2+t)*φ ξ:ℝ):ℂ))*h ξ/(2*(Real.pi:ℂ)))
  rw [←mul_assoc (Complex.exp _) (Complex.exp _),←Complex.exp_add]
  congr 3
  push_cast
  ring

theorem timeShift_closedSquare_preimage (t:ℝ)(o:Plane)(l:ℝ):
    timeShift t ⁻¹' closedSquare o l=closedSquare (o.1,o.2-t) l:=by
  ext z
  change ((o.1≤z.1∧z.1≤o.1+l)∧(o.2≤z.2+t∧z.2+t≤o.2+l))↔(o.1≤z.1∧z.1≤o.1+l)∧(o.2-t≤z.2∧z.2≤o.2-t+l)
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁,by linarith,by linarith⟩

theorem timeShift_halfOpenSquare_preimage (t:ℝ)(o:Plane)(l:ℝ):
    timeShift t ⁻¹' halfOpenSquare o l=halfOpenSquare (o.1,o.2-t) l:=by
  ext z
  change ((o.1≤z.1∧z.1<o.1+l)∧(o.2≤z.2+t∧z.2+t<o.2+l))↔(o.1≤z.1∧z.1<o.1+l)∧(o.2-t≤z.2∧z.2<o.2-t+l)
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁,by linarith,by linarith⟩

theorem timeShift_broad (φ:ℝ→ℝ)(h:ℝ→ℂ)(o:Plane)(K b γ t:ℝ)(C:ℕ→ℝ):
    actualBroadSet φ (timeShiftFrequency φ h t) (halfOpenSquare (o.1,o.2-t) (K^2)) K b γ C=
      timeShift t ⁻¹' actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ C:=by
  ext z
  simp only [actualBroadSet,Set.mem_setOf_eq,Set.mem_preimage,timeShift_evolution]
  have hQ:=timeShift_halfOpenSquare_preimage t o (K^2)
  exact and_congr_left (fun _=>show z∈halfOpenSquare (o.1,o.2-t) (K^2)↔z∈timeShift t ⁻¹' halfOpenSquare o (K^2) from by rw [hQ])

def ActualCenteredUnitBroadBound (a D γ b Cb:ℝ)(Cphase Ctest:ℕ→ℝ)(c:ℝ):Prop:=
  ∀(K:ℝ),2≤K→∀(o:Plane),o.2=0→∀(μ:Measure Plane)[IsFiniteMeasure μ],
    (∀x s,1≤s→μ.real (closedSquare x s)≤s)→
    ∀(φ:ℝ→ℝ)(h:ℝ→ℂ),Measurable φ→ActualCFJLZPhaseClass Cphase c φ→
    Measurable h→MemLp h 2 volume→(∫ξ,‖h ξ‖^2)≤1→(∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)→
    (∫z in actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest,
      ‖actualPhaseEvolution φ h (fun _=>1) z‖^3∂μ)^(2/3:ℝ)≤Cb*K^D

theorem centeredUnitBroadBound_translate (a D γ b Cb:ℝ)(Cphase Ctest:ℕ→ℝ)(c:ℝ)
    (hCT:∀j,0≤Ctest j)(hBase:ActualCenteredUnitBroadBound a D γ b Cb Cphase Ctest c):
    ActualUnitBroadBound a D γ b Cb Cphase Ctest c:=by
  intro K hK o μ _ hMu φ h hφM hφ hh hLp hEn hSupp
  let g:=timeShiftFrequency φ h o.2
  let f:=timeShift (-o.2)
  let ν:=Measure.map f μ
  haveI:IsFiniteMeasure ν:=Measure.isFiniteMeasure_map μ _
  have hf:Measurable f:=f.measurable
  have hMu':∀x s,1≤s→ν.real (closedSquare x s)≤s:=by
    intro x s hs
    unfold ν Measure.real f
    rw [Measure.map_apply hf (closedSquare_measurable _ _),timeShift_closedSquare_preimage]
    exact hMu _ _ hs
  have hgM:=timeShiftFrequency_measurable φ h hφM hh o.2
  have hgLp:=timeShiftFrequency_memLp φ h hφM hh hLp o.2
  have hgEn:(∫ξ,‖g ξ‖^2)≤1:=by unfold g;simp_rw [timeShiftFrequency_norm];exact hEn
  have hgS:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨g ξ=0:=hSupp.mono (fun ξ H=>H.imp_right (fun H=>by simp [g,timeShiftFrequency,H]))
  have hB:=hBase K hK (o.1,0) rfl ν hMu' φ g hφM hφ hgM hgLp hgEn hgS
  let Ω:=actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest
  let Ω':=actualBroadSet φ g (halfOpenSquare (o.1,0) (K^2)) K b γ Ctest
  have hΩ':MeasurableSet Ω':=actualBroadSet_measurable φ g hφM hgM (compact_frequency_integrable g hgLp hgS)
    _ (halfOpenSquare_measurable (o.1,0) (K^2)) _ _ _ _ hCT
  have hPre:f ⁻¹' Ω'=Ω:=by
    have H:=timeShift_broad φ h o K b γ o.2 Ctest
    rw [sub_self] at H
    unfold Ω' Ω f g
    rw [H]
    ext z
    change timeShift o.2 (timeShift (-o.2) z)∈actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest↔z∈actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest
    have he:timeShift o.2 (timeShift (-o.2) z)=z:=by apply Prod.ext <;> simp [timeShift]
    rw [he]
  have hNorm:∀z,‖actualPhaseEvolution φ g (fun _=>1) (f z)‖^3=‖actualPhaseEvolution φ h (fun _=>1) z‖^3:=by
    intro z
    unfold g
    rw [timeShift_evolution]
    have he:timeShift o.2 (f z)=z:=by unfold f;apply Prod.ext <;> simp [timeShift]
    rw [he]
  have hEq:(∫z in Ω',‖actualPhaseEvolution φ g (fun _=>1) z‖^3∂ν)=
      ∫z in Ω,‖actualPhaseEvolution φ h (fun _=>1) z‖^3∂μ:=by
    unfold ν
    rw [Measure.restrict_map hf hΩ',hPre]
    rw [integral_map hf.aemeasurable]
    · simp_rw [hNorm]
    · exact (actualPhaseEvolution_continuous φ g hφM hgM (compact_frequency_integrable g hgLp hgS) _ measurable_const (D:=1) (by norm_num) (by simp)).norm.pow 3 |>.aestronglyMeasurable
  change (∫z in Ω,‖actualPhaseEvolution φ h (fun _=>1) z‖^3∂μ)^(2/3:ℝ)≤_
  change (∫z in Ω',‖actualPhaseEvolution φ g (fun _=>1) z‖^3∂ν)^(2/3:ℝ)≤_ at hB
  rwa [hEq] at hB

end R532.CFJLZSelection
