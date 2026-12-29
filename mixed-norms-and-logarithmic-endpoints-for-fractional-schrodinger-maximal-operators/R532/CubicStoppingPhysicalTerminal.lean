module
public import R532.CubicStoppingPhysicalProducer

@[expose] public section
namespace R532
open Set Filter Finset MeasureTheory FourierTransform
open scoped Topology Classical BigOperators SchwartzMap FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 7000000

def cubicPhysicalMass (γ κ N₀:ℝ)(D n:ℕ):ℝ:=
  ∑j∈Finset.range n,(actualLogWeight 0 γ κ (cubicTableFreq N₀ D (j+1)))⁻¹^2

theorem cubicPhysicalMass_nonneg (γ κ N₀:ℝ)(D n:ℕ):0≤cubicPhysicalMass γ κ N₀ D n:=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem cubicPhysicalMass_pos (γ κ N₀:ℝ)(D n:ℕ)(hn:0<n):0<cubicPhysicalMass γ κ N₀ D n:=by
  unfold cubicPhysicalMass
  exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨0,Finset.mem_range.mpr hn,pow_pos (inv_pos.mpr (actualLogWeight_pos _ _ _ _)) _⟩

theorem cubicPhysicalMass_unweighted (N₀:ℝ)(D n:ℕ):cubicPhysicalMass 0 0 N₀ D n=n:=by
  simp [cubicPhysicalMass,actualLogWeight]

theorem cubic_sqrt_scaled_affine {A η H:ℝ}(hA:0≤A)(hη:0<η)(hH:0≤H):
    Real.sqrt (8*(A*H+1)/η)≤Real.sqrt (8*(A+1)/η)*(1+Real.sqrt H):=by
  have hS:0≤Real.sqrt H:=Real.sqrt_nonneg _
  have hSQ:0≤8*(A+1)/η:=by positivity
  rw [←Real.sqrt_sq (show 0≤1+Real.sqrt H by positivity),←Real.sqrt_mul hSQ]
  apply Real.sqrt_le_sqrt
  have H1:A*H+1≤(A+1)*(1+Real.sqrt H)^2:=by
    rw [add_sq,Real.sq_sqrt hH]
    nlinarith [mul_nonneg hA hS]
  calc
    _≤8*((A+1)*(1+Real.sqrt H)^2)/η:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H1 (by norm_num)) hη.le
    _=_:=by ring

/-- Complete physical stopped construction at every terminal length on
one fixed table.  Three actual Schwartz norms, literal angular support,
rational times, and measure lower bound on every subinterval. -/
theorem actual_cubic_physical_terminal {α a B γ κ η:ℝ}
    (hα:0<α)(hα1:α<1)(ha:0<a)(hB:1≤B)(hη:0<η)
    (hW:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x):
    ∃D:ℕ,16 ≤ D ∧ ∃N₀≥Real.exp 1,∃C>0,∀n:ℕ,0<n →
      ∃f:GlideSchwartz,∃T:Finset ℚ,∃E:Set ℝ,
      glideReal f ∧ MeasurableSet E ∧
      ‖f.toLp 2‖≤C*(1+Real.sqrt (cubicPhysicalMass γ κ N₀ D n)) ∧
      ‖(cubicPhysicalWeight α γ κ f).toLp 2‖≤C*(1+Real.sqrt (cubicPhysicalMass γ κ N₀ D n)) ∧
      ‖(cubicPhysicalWeight α γ κ f).toLp ⊤‖≤C*(1+Real.sqrt (cubicPhysicalMass γ κ N₀ D n)) ∧
      (∀ξ,2*cubicTableFreq N₀ D n< |2*Real.pi*ξ|→(𝓕 f) ξ=0) ∧
      (∀t∈T,(t:ℝ)∈Ioo a (2*a)) ∧
      (∀x∈E,∃t∈T,cubicPhysicalMass γ κ N₀ D n/2≤‖glideObserve α t f x‖) ∧
      (∀l r:ℝ,-B ≤ l → r ≤ B →volume (Icc l r)≤volume (E∩Icc l r)+ENNReal.ofReal η):=by
  obtain ⟨K,hK,D,hD,N₀,hN₀,S,hSa,hSb,hProducer,hCoeff,hAmp,hAmpSq,hLoss,hTail,hHi⟩:=
    cubic_actual_table_and_producer hα hα1 ha hB hη hW
  obtain ⟨L,hL,hTerminal⟩:=cubic_stop_terminal_with_spectrum
  obtain ⟨m,hm,hRaw⟩:=cubicPhysicalWeight_raw_L2 hα γ κ hW
  let A:=64*(B+1)*K^2
  have hA:0≤A:=by dsimp [A];positivity
  let J:=Real.sqrt (8*(A+1)/η)
  have hJ:0≤J:=Real.sqrt_nonneg _
  let C:=1+Real.sqrt A+Real.sqrt A/m+L*J+2+K
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨D,hD,N₀,hN₀,C,hC,?_⟩
  intro n hn
  let H:=cubicPhysicalMass γ κ N₀ D n
  have hH:0≤H:=cubicPhysicalMass_nonneg _ _ _ _ _
  have hS:S.mass n=H:=by
    unfold CubicStopSchedule.mass H cubicPhysicalMass;exact Finset.sum_congr rfl (fun j hj=>hCoeff j)
  have hEnergy:S.energyBudget n=A*H:=by
    unfold CubicStopSchedule.energyBudget
    rw [hSb,show (∑j∈Finset.range n,(S.amp j)^2)=K^2*S.mass n by rw [CubicStopSchedule.mass,Finset.mul_sum];exact Finset.sum_congr rfl (fun j _=>hAmpSq j),hS]
    dsimp [A];ring
  obtain ⟨p,hReal,hMeas,hTime,hObs,hSub,hBad,h₂,hInf,hSpec⟩:=
    hTerminal S (cubicPhysicalWeight α γ κ) (cubicPhysicalObservation α) hProducer n K η (by linarith) hη hAmp (hLoss n)
  let f:=p.raw
  let T:=p.P.image CubicParent.time
  let E:=cubicParentUnion p.P
  have hW2:‖(cubicPhysicalWeight α γ κ f).toLp 2‖≤Real.sqrt A*Real.sqrt H:=by
    rw [hEnergy,Real.sqrt_mul hA] at h₂;exact h₂
  have hWInf:‖(cubicPhysicalWeight α γ κ f).toLp ⊤‖≤L*J*(1+Real.sqrt H)+2+K:=by
    rw [hEnergy] at hInf
    have HH:=cubic_sqrt_scaled_affine hA hη hH
    exact hInf.trans (by nlinarith [mul_le_mul_of_nonneg_left HH hL.le,hTail n])
  have hSqrt:0≤Real.sqrt H:=Real.sqrt_nonneg _
  have hBig:Real.sqrt A≤C ∧ Real.sqrt A/m≤C ∧ L*J+2+K≤C:=by
    have h1:0≤Real.sqrt A/m:=div_nonneg (Real.sqrt_nonneg _) hm.le
    have h2:0≤L*J:=mul_nonneg hL.le hJ
    dsimp [C]
    refine ⟨?_,?_,?_⟩ <;> linarith [Real.sqrt_nonneg A]
  refine ⟨f,T,E,hReal,hMeas,?_,?_,?_,?_,?_,?_,?_⟩
  · have h0:=hRaw f
    have hh:‖f.toLp 2‖≤(Real.sqrt A*Real.sqrt H)/m:=(le_div_iff₀ hm).mpr (by simpa [mul_comm] using h0.trans hW2)
    refine hh.trans ?_
    rw [show Real.sqrt A*Real.sqrt H/m=(Real.sqrt A/m)*Real.sqrt H by ring]
    exact (mul_le_mul_of_nonneg_right hBig.2.1 hSqrt).trans (by nlinarith)
  · exact hW2.trans ((mul_le_mul_of_nonneg_right hBig.1 hSqrt).trans (by nlinarith))
  · exact hWInf.trans (by
      have HH: L*J*(1+Real.sqrt H)+(2+K)*(1+Real.sqrt H)≤C*(1+Real.sqrt H):=by
        rw [←add_mul];exact mul_le_mul_of_nonneg_right (by linarith [hBig.2.2]) (by positivity)
      nlinarith [mul_nonneg (show 0≤2+K by linarith) hSqrt])
  · intro ξ hξ
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hY: S.hi j < |ξ|:=by
      rw [hHi j]
      rw [abs_mul,abs_of_pos (by positivity:0<2*Real.pi),hj] at hξ
      apply (div_lt_iff₀ Real.pi_pos).mpr
      nlinarith
    exact cubicPhysicalWeight_support α γ κ f ξ (hSpec j hj ξ hY)
  · intro t ht
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp ht
    simpa [hSa] using hTime q hq
  · intro x hx
    obtain ⟨q,hq,hxq⟩:=Set.mem_iUnion₂.mp hx
    refine ⟨q.time,Finset.mem_image_of_mem _ hq,?_⟩
    have HH:=hObs q hq x hxq
    rw [hS] at HH
    exact HH.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · intro l r hl hr
    have hSubset:Icc l r⊆(E∩Icc l r)∪(Icc (-S.B) S.B \ E):=by
      intro x hx
      by_cases h:x∈E
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr ⟨⟨by rw [hSb];exact hl.trans hx.1,by rw [hSb];exact hx.2.trans hr⟩,h⟩
    exact (measure_mono hSubset).trans ((measure_union_le _ _).trans (add_le_add le_rfl hBad))

end
end R532
