module
public import R604.ActualTriangularFrameDegree

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem cadPrefix_differential_split {n:ℕ}(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (j:Fin n)(x v:Ambient n):
    fderiv ℝ (saEval (cadFullPrefixPolynomial j (eqn j))) x v=
      (∑k∈Finset.univ.filter (fun k:Fin n=>k.val < j.val),saEval (MvPolynomial.pderiv k (cadFullPrefixPolynomial j (eqn j))) x *v k)+
      saEval (MvPolynomial.pderiv j (cadFullPrefixPolynomial j (eqn j))) x*v j:=by
  rw [saEval_differential]
  let T:=Finset.univ.filter (fun k:Fin n=>k.val < j.val)
  have hJ:j∉T:=by simp [T]
  let f:=fun k:Fin n=>saEval (MvPolynomial.pderiv k (cadFullPrefixPolynomial j (eqn j))) x*v k
  change (∑k:Fin n,f k)=(∑k∈T,f k)+f j
  rw [add_comm,←Finset.sum_insert hJ]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k hk hNot
  have hK:j.val < k.val:=by
    have hNe:k≠j:=fun h=>hNot (h ▸ Finset.mem_insert_self _ _)
    have hT:k∉T:=fun h=>hNot (Finset.mem_insert_of_mem h)
    have hn:¬k.val < j.val:=fun h=>hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have he:k.val≠j.val:=fun h=>hNe (Fin.ext h)
    omega
  unfold f
  rw [cadPrefix_differential_above j k _ x hK,zero_mul]

/-- The evaluated polynomial frame is exactly the actual tangent
in a prescribed free coordinate direction. -/
theorem actual_triangular_frame_tangent {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(z:Ambient (n+1))(hz:z∈cadLiftedCarrier e eqn)
    (v:Ambient n)(i:Fin m)(hFree:coordinateProjection e v=ambientCoordinateUnit i)
    (hTangent:∀j,j∉Set.range e→fderiv ℝ (saEval (cadFullPrefixPolynomial j (eqn j))) (parameterBase z) v=0)
    (j:Fin n):saEval (cadTangentFrame e eqn i j) z=v j:=by
  have H:∀r:ℕ,∀k:Fin n,k.val=r→saEval (cadTangentFrame e eqn i k) z=v k:=by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih=>
      intro k hk
      rw [cadTangentFrame_exact]
      by_cases hK:k∈Set.range e
      · rw [if_pos hK]
        obtain ⟨l,rfl⟩:=hK
        have H:=congrArg (fun w:Ambient m=>w l) hFree
        change v (e l)=ambientCoordinateUnit i l at H
        rw [H,ambientCoordinateUnit_eval]
        by_cases hl:l=i
        · subst l; simp [saEval]
        · have he:e l≠e i:=fun h=>hl (e.injective h)
          simp [hl,he,saEval]
      · rw [if_neg hK]
        have hT:=hTangent k hK
        rw [cadPrefix_differential_split] at hT
        have hInv:=cadFrameInverseDiagonal_eval e eqn k z hK hz
        have hEval:saEval (∑p∈Finset.univ.filter (fun p:Fin n=>p.val < k.val),
              cadFrameCoefficient eqn k p*cadTangentFrame e eqn i p) z=
            ∑p∈Finset.univ.filter (fun p:Fin n=>p.val < k.val),
              saEval (MvPolynomial.pderiv p (cadFullPrefixPolynomial k (eqn k))) (parameterBase z)*v p:=by
          change MvPolynomial.eval _ _ = _
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro p hp
          rw [map_mul]
          change saEval (cadFrameCoefficient eqn k p) z * saEval (cadTangentFrame e eqn i p) z = _
          rw [ih p.val (by rw [←hk];exact (Finset.mem_filter.mp hp).2) p rfl]
          unfold cadFrameCoefficient
          rw [cadCastSuccPolynomial_eval]
        change MvPolynomial.eval _ _ = _
        rw [map_mul,map_neg]
        change -saEval (cadFrameInverseDiagonal e eqn k) z * saEval _ z = _
        rw [hEval]
        linear_combination -saEval (cadFrameInverseDiagonal e eqn k) z * hT + v k * hInv
  exact H j.val j rfl

end
end R604
