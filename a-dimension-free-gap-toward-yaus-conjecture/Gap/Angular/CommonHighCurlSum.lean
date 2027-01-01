module

public import Gap.Angular.ActualCommonComponentW16

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual third-rank angular charge is linear in its weak first jet. -/
theorem angularCurlSource_finset_sum {ι : Type*} (h : SmoothPair ρ A) (I : Finset ι)
    (a : ι → ℝ) (j : ι → AngularVolumeJet n) :
    angularCurlSource h (∑ i ∈ I,a i • j i) = ∑ i ∈ I,a i • angularCurlSource h (j i) := by
  have h₁ (i : ι) : (a i • j i).1 = a i • (j i).1 := rfl
  have h₂ (i : ι) : (a i • j i).2 = a i • (j i).2 := rfl
  simp only [angularCurlSource,angularScalarSource,angularGradientSource,Prod.fst_sum,Prod.snd_sum,
    h₁,h₂,map_sum,map_add,map_smul,smul_add,Finset.sum_add_distrib]

/-- Assemble the third-rank high endpoint using the same common cutoff
on each physical positive component. -/
theorem angular_common_high_curl_eq_sum {s : ℝ} {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι)
    {H : Amb n → ℝ} {dH : Amb n → Amb n}
    (hV : VolumeHOne (Q.weight*H) (fun x ↦ H x • Transport.commonGradient Q x+Q.weight x • dH x))
    (hVᵢ : ∀ i ∈ Q.indices, VolumeHOne ((Q.component i).weight*H)
      (fun x ↦ H x • obstacleWeightedGrad (Q.component i).b p (Q.component i).u x+
        (Q.component i).weight x • dH x)) :
    angularCurlSource h (volumeHOneAngularJet hV) =
      ∑ i ∈ Q.indices.attach,Q.c i • angularCurlSource h (volumeHOneAngularJet (hVᵢ i i.2)) := by
  classical
  let j (i : ↥Q.indices) := volumeHOneAngularJet (hVᵢ i i.2)
  let J := volumeHOneAngularJet hV
  have hS : J = ∑ i ∈ Q.indices.attach,Q.c i • j i := by
    apply Prod.ext
    · have hSum (i : ↥Q.indices) : (Q.c i • (j i).1) =ᵐ[round n]
          fun x ↦ Q.c i * ((Q.component i).weight x*H x) :=
        (Lp.coeFn_smul (Q.c i) (j i).1).trans
          (((hVᵢ i i.2).1.coeFn_toLp).mono fun x hx ↦ by
            change (j i).1 x = ((Q.component i).weight*H) x at hx
            change Q.c i * (j i).1 x = _
            exact congrArg (Q.c i * ·) hx)
      have hE := (ae_all_iff.2 hSum)
      rw [Prod.fst_sum]
      change J.1 = ∑ i ∈ Q.indices.attach,Q.c i • (j i).1
      apply Lp.ext
      filter_upwards [hV.1.coeFn_toLp,Lp.coeFn_fun_finsetSum Q.indices.attach (fun i ↦ Q.c i • (j i).1),hE]
        with x hx hSf hXi
      change J.1 x = (Q.weight*H) x at hx
      rw [hx,hSf]
      change Q.weight x*H x = ∑ i ∈ Q.indices.attach,(Q.c i • (j i).1) x
      simp_rw [hXi]
      rw [Finset.sum_attach Q.indices (fun i : ι ↦ Q.c i*((Q.component i).weight x*H x))]
      change (∑ i ∈ Q.indices,Q.c i*(Q.component i).weight x)*H x = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    · have hSum (i : ↥Q.indices) : (Q.c i • (j i).2) =ᵐ[round n]
          fun x ↦ Q.c i • (H x • obstacleWeightedGrad (Q.component i).b p (Q.component i).u x+
            (Q.component i).weight x • dH x) :=
        (Lp.coeFn_smul (Q.c i) (j i).2).trans
          (((hVᵢ i i.2).2.1.coeFn_toLp).mono fun x hx ↦ by
            change (j i).2 x = _ at hx
            change Q.c i • (j i).2 x = _
            exact congrArg (Q.c i • ·) hx)
      have hE := (ae_all_iff.2 hSum)
      rw [Prod.snd_sum]
      change J.2 = ∑ i ∈ Q.indices.attach,Q.c i • (j i).2
      apply Lp.ext
      filter_upwards [hV.2.1.coeFn_toLp,Lp.coeFn_fun_finsetSum Q.indices.attach (fun i ↦ Q.c i • (j i).2),hE]
        with x hx hSf hXi
      change J.2 x = _ at hx
      rw [hx,hSf]
      change H x • Transport.commonGradient Q x+Q.weight x • dH x =
        ∑ i ∈ Q.indices.attach,(Q.c i • (j i).2) x
      simp_rw [hXi,smul_add,← mul_smul]
      rw [Finset.sum_add_distrib,
        Finset.sum_attach Q.indices (fun i : ι ↦ (Q.c i*H x) • obstacleWeightedGrad (Q.component i).b p (Q.component i).u x),
        Finset.sum_attach Q.indices (fun i : ι ↦ (Q.c i*(Q.component i).weight x) • dH x)]
      change H x • (∑ i ∈ Q.indices,Q.c i • obstacleWeightedGrad (Q.component i).b p (Q.component i).u x)+
        (∑ i ∈ Q.indices,Q.c i*(Q.component i).weight x) • dH x = _
      rw [Finset.smul_sum,Finset.sum_smul]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ (smul_comm _ _ _).trans (mul_smul _ _ _).symm
  change angularCurlSource h J = ∑ i ∈ Q.indices.attach,Q.c i • angularCurlSource h (j i)
  rw [hS,angularCurlSource_finset_sum]

end YauGap.Geometry
