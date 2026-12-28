module
public import R545.ActualPhysicalBoxLaw
public import R545.ActualMapGroupReceiverInfo

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric Matrix R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

def badSampleGroup {d n b:ℕ}(DF:EVec d → EVec d→L[ℝ] EVec n) (u:ℝ):Set (Fin b → EVec d):=
  {x|∀j:Fin n → Fin b×Fin d,|(actualMinor (sampleDerivativeMatrix DF x) j).det| < u}
def goodSampleGroup {d n b:ℕ}(DF:EVec d → EVec d→L[ℝ] EVec n) (K:Set (EVec d)) (u:ℝ):Set (Fin b → EVec d):=
  {x|∀i,x i∈K}∩(badSampleGroup DF u)ᶜ

theorem actual_badSampleGroup_measurable {d n b:ℕ}(DF:EVec d → EVec d→L[ℝ] EVec n) (hDF:Measurable DF) (u:ℝ):
    MeasurableSet (badSampleGroup (b:=b) DF u):=by
  rw[show badSampleGroup (b:=b) DF u=⋂j:Fin n → Fin b×Fin d,
    {x:Fin b → EVec d| |(actualMinor (sampleDerivativeMatrix DF x) j).det| < u} from by ext x;simp[badSampleGroup]]
  apply MeasurableSet.iInter
  intro j
  apply measurableSet_lt _ measurable_const
  apply Measurable.abs
  apply (continuous_id.matrix_det : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro k
  change Measurable (fun x:Fin b → EVec d=>DF (x (j k).1) (EuclideanSpace.basisFun (Fin d) ℝ (j k).2) i)
  exact (PiLp.continuous_apply 2 _ i).measurable.comp (((ContinuousLinearMap.apply ℝ (EVec n) (EuclideanSpace.basisFun (Fin d) ℝ (j k).2)).continuous.measurable).comp (hDF.comp (measurable_pi_apply (j k).1)))

theorem actual_goodSampleGroup_measurable {d n b:ℕ}(DF:EVec d → EVec d→L[ℝ] EVec n) (hDF:Measurable DF)
    (K:Set (EVec d)) (hK:MeasurableSet K) (u:ℝ):MeasurableSet (goodSampleGroup (b:=b) DF K u):=by
  have hEq:Set.univ.pi (fun _:Fin b=>K)={x|∀i,x i∈K}:=by ext x;exact Set.mem_univ_pi
  unfold goodSampleGroup
  rw[←hEq]
  exact (MeasurableSet.univ_pi fun _=>hK).inter (actual_badSampleGroup_measurable DF hDF u).compl

theorem actual_goodSampleGroup_bad {d n b:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (DF:EVec d → EVec d→L[ℝ] EVec n) (K:Set (EVec d)) (hK:MeasurableSet K) (hFull:μ Kᶜ=0) (u:ℝ):
    (Measure.pi (fun _:Fin b=>μ)) (goodSampleGroup DF K u)ᶜ ≤ 
      (Measure.pi (fun _:Fin b=>μ)) (badSampleGroup DF u):=by
  have hh:(goodSampleGroup (b:=b) DF K u)ᶜ⊆
    {x:Fin b → EVec d|∀i,x i∈K}ᶜ∪badSampleGroup DF u:=by
    intro x hx
    by_cases hKx : x∈{x:Fin b → EVec d|∀i,x i∈K}
    · right
      by_contra hBad
      exact hx ⟨hKx,hBad⟩
    · exact Or.inl hKx
  exact (measure_mono hh).trans ((measure_union_le _ _).trans_eq
    (by rw[mapProduct_supported K hK hFull b,zero_add]))

structure ActualMapGroupWithLaws {n:ℕ}(μ:Measure (EVec n)) (b:ℕ) (u a B D C c:ℝ)
    (r₀ R:ℝ) (φ:ℝ → ℝ) where
  group:ActualGroupAt μ b u a B D C c
  lawANC:∀i,wideEuclideanANC (group.ν i) 6 r₀ φ
  lawRadius:∀i,∃z:EVec n,∀ᵐx∂group.ν i,dist x z ≤ R

/-- Actual compact all-good group construction from true uniform
derivative bounds and a true rectangular small-determinant estimate. -/
theorem actual_compact_group_at {d n b:ℕ}(hd:0 < d) (hn:0 < n)
    (μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (F:EVec d → EVec n) (hF:Measurable F) (DF:EVec d → EVec d→L[ℝ] EVec n) (hDFmeas:Measurable DF)
    (K:Set (EVec d)) (hK:IsCompact K) (hFull:μ Kᶜ=0) (z:EVec d){R:ℝ}(hR:0 < R) (hBound:K⊆ball z R)
    {ell:NNReal}{ρ C r₀:ℝ}(hell:(ell:ℝ) ≤ 1) (hρ:0 < ρ) (hC:1 ≤ C)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀(t:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → 
      ∀(z:EVec d) (r t':ℝ),0 < r → r ≤ r₀ → 0 < t' → t' < 1 → 
      μ (perturbTube (affinePerturbed e t E) z r (t'*r)) ≤ ENNReal.ofReal (C*t'^ρ)*μ (ball z (2*r)))
    {M B a₀ δ a u Cbig:ℝ}(hM:1 ≤ M) (hB:0 ≤ B) (ha₀:0 < a₀)
    (hδ:0 < δ) (hδ1:δ ≤ 1) (hδa:2*δ ≤ a₀) (hu:0 < u) (hu1:u ≤ 1)
    (hDF:∀x∈K,‖DF x‖ ≤ M)
    (hDer:∀x∈K,∀y∈ball x a₀,HasFDerivAt F (DF y) y)
    (hVar:∀x∈K,∀y∈ball x a₀,‖DF y-DF x‖ ≤ B*dist y x)
    (hBad:((Measure.pi (fun _:Fin (b+1)=>μ)) (badSampleGroup DF u)).toReal ≤ Cbig*u^a)
    (hCount:((4*R+9)/δ)^(d*(b+1)) ≤ Cbig)
    (hNorm:(n:ℝ)^2*((b+1:ℝ)*d*M) ≤ Cbig)
    (hSmall:(lipschitzExtensionConstant (EVec n):ℝ)*
      ((n:ℝ)*((n:ℝ)*((b+1:ℝ)*d*M))^(n-1)*(Nat.factorial n:ℝ))*B*(2*δ) ≤ (ell:ℝ)/(2*Real.sqrt (b+1:ℝ))):
    Nonempty (ActualMapGroupWithLaws (μ.map F) (b+1) u a (d*(b+1):ℕ) 1 Cbig (1/(Nat.factorial n:ℝ))
      r₀ (4*(b+1:ℝ)*R) (fun t=>C*(Real.sqrt (b+1:ℝ)*t)^ρ*(9:ℝ)^d)):=by
  let G:=goodSampleGroup (b:=b+1) DF K u
  let r:=δ*u
  have hr:0 < r:=by dsimp[r];positivity
  have hr1:r ≤ 1:=by dsimp[r];exact (mul_le_mul_of_nonneg_right hδ1 hu.le).trans (by simpa using hu1)
  have hrad:2*r ≤ a₀:=by dsimp[r];nlinarith
  have hG:MeasurableSet G:=actual_goodSampleGroup_measurable DF hDFmeas K hK.isClosed.measurableSet u
  have hP:((Measure.pi (fun _:Fin (b+1)=>μ)) Gᶜ).toReal ≤ Cbig*u^a:=
    (ENNReal.toReal_mono (measure_ne_top _ _) (actual_goodSampleGroup_bad μ DF K hK.isClosed.measurableSet hFull u)).trans hBad
  obtain ⟨X⟩:=actual_good_product_cover K hK z hR hBound hr hr1 G (fun x hx=>hx.1)
  let NN:ℝ:=(n:ℝ)^2*((b+1:ℝ)*d*M)
  let II:ℝ:=(n:ℝ)*((n:ℝ)*((b+1:ℝ)*d*M))^(n-1)*(Nat.factorial n:ℝ)
  have hBox (i:Fin X.N):Nonempty (PhysicalMapBox F (X.representative i) (2*r) u NN II ell):=by
    let p:=X.representative i
    have hp:∀j,p j∈K:=(X.good i).1
    have hGood:∃j:Fin n → Fin (b+1)×Fin d,u ≤ |(actualMinor (sampleDerivativeMatrix DF p) j).det|:=by
      simpa[badSampleGroup] using (X.good i).2
    obtain ⟨j,hj⟩:=hGood
    have hs:(lipschitzExtensionConstant (EVec n):ℝ)*(II/u)*B*(2*r) ≤ (ell:ℝ)/(2*Real.sqrt (b+1:ℝ)):=by
      calc
        _ = (lipschitzExtensionConstant (EVec n):ℝ)*II*B*(2*δ) := by dsimp[r];field_simp[hu.ne'] <;> ring
        _ ≤ _ := by simpa [II] using hSmall
    simpa [NN,II,Nat.cast_add,Nat.cast_one] using
      actual_physical_map_box hd hn (by omega : 0 < b+1) F DF p hM hB (show 0 < 2*r by positivity) hu
      (fun i=>hDF _ (hp i))
      (fun i x hx=>hDer _ (hp i) _ (ball_subset_ball hrad hx))
      (fun i x hx=>(hVar _ (hp i) _ (ball_subset_ball hrad hx)).trans (mul_le_mul_of_nonneg_left hx.le hB))
      j hj ell (by simpa [II,Nat.cast_add,Nat.cast_one] using hs)
  let W (i:Fin X.N):PhysicalMapBox F (X.representative i) (2*r) u NN II ell:=(hBox i).some
  let ν (i:Fin X.N):Measure (EVec n):=physicalBoxLaw μ (W i)
  let A (i:Fin X.N):EVec n→L[ℝ]EVec n:=(W i).L.toContinuousLinearMap
  let v (i:Fin X.N):EVec n:=(W i).shift
  let f (i:Fin X.N): (Fin (b+1) → EVec d) → EVec n:=blockSum (W i).P (W i).E
  have hProp (i:Fin X.N):IsProbabilityMeasure (ν i)∧
      wideEuclideanANC (ν i) 6 r₀ (fun t=>C*(Real.sqrt (b+1:ℝ)*t)^ρ*(9:ℝ)^d)∧
      ∀ᵐx∂ν i,dist x (f i (X.representative i)) ≤ 4*(b+1:ℝ)*R:=
    actual_box_law_properties μ hell hρ hC hpert (W i) K hK hFull (X.good i).1 z hR hBound
  have hN:(X.N:ℝ) ≤ Cbig*u^(-(d*(b+1):ℕ):ℝ):=by
    refine X.count.trans ?_
    change ((4*R+9)/r)^(d*(b+1)) ≤ _
    rw[show (4*R+9)/r=((4*R+9)/δ)*u⁻¹ by dsimp[r];ring,mul_pow,inv_pow]
    rw[Real.rpow_neg hu.le,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hCount (by positivity)
  obtain ⟨Y,hY⟩:=actual_map_group_receiver_with_law μ F hF G hG (u:=u) (a:=a) (B:=(d*(b+1):ℕ)) (D:=1) (C:=Cbig) (c:=1/(Nat.factorial n:ℝ)) hP hN X.cell X.cover ν
    (fun i=>(hProp i).1) A v f
    (fun i=>(actual_box_sum_continuous (by omega) hell (W i)).measurable)
    (fun _=>rfl)
    (fun i x hx=>(W i).agrees x (X.near i x hx.2))
    (fun i=>(W i).normBound.trans hNorm)
    (fun i=>by simpa[A,Real.rpow_one,div_eq_mul_inv,mul_comm] using (W i).detBound)
  refine ⟨⟨Y,?_,?_⟩⟩
  · intro i
    obtain ⟨j,hj⟩:=hY i
    rw[hj]
    exact (hProp j).2.1
  · intro i
    obtain ⟨j,hj⟩:=hY i
    rw[hj]
    exact ⟨f j (X.representative j),(hProp j).2.2⟩

end
end R545.Actual
