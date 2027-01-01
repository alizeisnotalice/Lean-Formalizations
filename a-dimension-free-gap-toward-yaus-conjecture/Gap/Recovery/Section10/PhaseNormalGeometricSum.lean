module
public import Gap.Recovery.Section10.ActualPhaseP29NormalTail
public import Gap.Angular.ShortDyadicSum

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving

theorem stressQuad_geometric_sum {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {x:Amb n}(hx:‖x‖=Real.sqrt n)
    (u:ℕ→RoundBivector n){b:ℝ}(hb:0<b)(hb₁:b<1)(N:ℕ):
    roundBivectorStressQuad n A x (∑ j∈Finset.range N,u j)≤
      (1-b)⁻¹*(∑ j∈Finset.range N,roundBivectorStressQuad n A x (u j)/b^j):=by
  obtain ⟨p,ν,_,hS⟩:=smoothPair_normal_sampling hn pair
  let X:PhysicalSphere n:=⟨x,hx⟩
  obtain ⟨hp,hM,hν,hB⟩:=hS X
  let e i:=sphereBivector n x (ν X i)
  simp_rw [roundBivectorStressQuad_eq_normal_sum hn hx (p X) (ν X) hν hM hB]
  have hC:0≤(1-b)⁻¹:=inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)
  calc
    _≤∑ i,p X i*((1-b)⁻¹*(∑ j∈Finset.range N,‖lineComplement (e i) (u j)‖^2/b^j)):=by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hp i)
      rw [map_sum]
      exact short_dyadic_weighted_sq (fun j=>lineComplement (e i) (u j)) hb hb₁ N
    _=_:=by
      simp_rw [Finset.mul_sum,Finset.sum_div]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      unfold e
      ring

theorem recoveryBracket_finset_sum{ι κ:Type*}(indices:Finset ι)(weight:ι→ℝ≥0∞)(T:ℝ)
    (J:Finset κ)(F:κ→ι→ℝ→ℝ≥0∞)(hF:∀j∈J,∀i∈indices,Measurable (F j i)):
    recoveryBracket indices weight T (fun i t=>∑j∈J,F j i t)=
      ∑j∈J,recoveryBracket indices weight T (F j):=by
  unfold recoveryBracket
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_finsetSum J (fun j hj=>hF j hj i hi),Finset.mul_sum]

end YauGap.Recovery
