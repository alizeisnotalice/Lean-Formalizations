module
public import R533.ActualSidonCore
public import R533.ActualRankOneMinimax

@[expose] public section
namespace R533.Actual
open Real Finset Set Metric
open scoped BigOperators
noncomputable section

theorem coefficientMass_nonneg {m:ℕ}(a:Fin m→ℂ):0≤coefficientMass a:=
  Finset.sum_nonneg fun _ _=>norm_nonneg _

theorem coefficientMass_eq_zero_iff {m:ℕ}(a:Fin m→ℂ):coefficientMass a=0↔a=0:=by
  unfold coefficientMass
  rw[Finset.sum_eq_zero_iff_of_nonneg (fun i _=>norm_nonneg (a i))]
  constructor
  · intro h
    funext i
    exact norm_eq_zero.mp (h i (mem_univ i))
  · intro h
    simp[h]

theorem coefficientMass_pos {m:ℕ}(a:Fin m→ℂ)(ha:a≠0):0<coefficientMass a:=
  lt_of_le_of_ne (coefficientMass_nonneg a) (Ne.symm ((coefficientMass_eq_zero_iff a).not.mpr ha))

theorem evalLaurent_sub {m:ℕ}(n:Fin m→ℤ)(a b:Fin m→ℂ)(z:ℂ):
    evalLaurent n (a-b) z=evalLaurent n a z-evalLaurent n b z:=by
  simp only[evalLaurent,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem evalLaurent_mul {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(c z:ℂ):
    evalLaurent n (fun i=>c*a i) z=c*evalLaurent n a z:=by
  unfold evalLaurent
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coefficientMass_mul {m:ℕ}(a:Fin m→ℂ)(c:ℂ):
    coefficientMass (fun i=>c*a i)=‖c‖*coefficientMass a:=by
  simp only[coefficientMass,norm_mul,←Finset.mul_sum]

theorem circleNorm_mul {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(c:ℂ):
    circleNorm n (fun i=>c*a i)=‖c‖*circleNorm n a:=by
  apply le_antisymm
  · apply circleNorm_le_of_bound
    intro z hz
    rw[evalLaurent_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (circleNorm_bound n a z hz) (norm_nonneg _)
  · obtain ⟨z,hz,h⟩:=circleNorm_attain n a
    have H:=circleNorm_bound n (fun i=>c*a i) z hz
    rw[evalLaurent_mul,norm_mul,h] at H
    exact H

theorem circleNorm_sub_le_mass {m:ℕ}(n:Fin m→ℤ)(a b:Fin m→ℂ):
    circleNorm n a-circleNorm n b≤coefficientMass (a-b):=by
  obtain ⟨z,hz,he⟩:=circleNorm_attain n a
  have hnorm:=norm_sub_norm_le (evalLaurent n a z) (evalLaurent n b z)
  rw[he,←evalLaurent_sub] at hnorm
  have h1:=evalLaurent_triangle n (a-b) hz
  have h2:=circleNorm_bound n b z hz
  linarith

theorem mass_sub_comm {m:ℕ}(a b:Fin m→ℂ):
    coefficientMass (a-b)=coefficientMass (b-a):=by
  unfold coefficientMass
  exact Finset.sum_congr rfl fun i _=>norm_sub_rev (a i) (b i)

theorem circleNorm_lipschitz {m:ℕ}(n:Fin m→ℤ):
    LipschitzWith (m:NNReal) (circleNorm n):=by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw[Real.dist_eq,dist_eq_norm]
  have h1:=circleNorm_sub_le_mass n a b
  have h2:=circleNorm_sub_le_mass n b a
  rw[mass_sub_comm b a] at h2
  have ha:|circleNorm n a-circleNorm n b|≤coefficientMass (a-b):=abs_le.mpr ⟨by linarith, h1⟩
  exact ha.trans (by
    unfold coefficientMass
    simpa[nsmul_eq_mul] using Pi.sum_norm_apply_le_norm (a-b))

theorem coefficientMass_continuous {m:ℕ}:Continuous (coefficientMass (m:=m)):=by
  unfold coefficientMass
  exact continuous_finsetSum _ fun i _=>(continuous_apply i).norm

def normalizedCoefficients (m:ℕ):Set (Fin m→ℂ):={a|coefficientMass a=1}

theorem normalizedCoefficients_compact (m:ℕ):
    IsCompact (normalizedCoefficients m):=by
  let B:Set (Fin m→ℂ):={a|∀i,a i∈closedBall (0:ℂ) 1}
  have hB:IsCompact B:=isCompact_pi_infinite (fun _=>isCompact_closedBall _ _)
  apply hB.of_isClosed_subset
  · exact isClosed_eq coefficientMass_continuous continuous_const
  · intro a ha i
    have he:coefficientMass a=1:=ha
    have hle:‖a i‖≤coefficientMass a:=Finset.single_le_sum (fun _ _=>norm_nonneg _) (mem_univ i)
    change dist (a i) 0≤1
    rw[dist_zero_right]
    linarith

theorem normalizedCoefficients_nonempty {m:ℕ}(hm:0<m): (normalizedCoefficients m).Nonempty:=by
  classical
  let j:Fin m:=⟨0,hm⟩
  let a:Fin m→ℂ:=fun i=>if i=j then 1 else 0
  refine ⟨a,?_⟩
  change coefficientMass a=1
  unfold coefficientMass
  have he (i:Fin m):‖a i‖=(if i=j then (1:ℝ) else 0):=by by_cases h:i=j <;> simp[a,h]
  simp_rw[he]
  simp

theorem circleNorm_positive {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n)(a:Fin m→ℂ)(ha:a≠0):
    0<circleNorm n a:=by
  by_contra! h
  apply ha
  funext i
  have H:‖a i‖≤circleNorm n a:=coefficient_le_bound n hn a (circleNorm_bound n a) i
  have hzero:‖a i‖=0:=le_antisymm (H.trans h) (norm_nonneg _)
  exact norm_eq_zero.mp hzero

/-- The supremum of the actual ratio is a genuine maximum at a normalized
nonzero coefficient vector. The least-bound definition is not a surrogate. -/
theorem sidonConstant_maximum_ratio {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(hn:Function.Injective n):
    ∃a:Fin m→ℂ,coefficientMass a=1∧0<circleNorm n a∧
      sidonConstant n=coefficientMass a/circleNorm n a∧
      ∀b:Fin m→ℂ,b≠0→coefficientMass b/circleNorm n b≤sidonConstant n:=by
  obtain ⟨a,ha,hmin⟩:=(normalizedCoefficients_compact m).exists_isMinOn
    (normalizedCoefficients_nonempty hm) (circleNorm_lipschitz n).continuous.continuousOn
  have ha1:coefficientMass a=1:=ha
  have ha0:a≠0:=by
    intro h
    have hh:coefficientMass a=0:=(coefficientMass_eq_zero_iff a).2 h
    linarith
  have hp:=circleNorm_positive n hn a ha0
  let c:=circleNorm n a
  have hc:0<c:=hp
  have hbnd:sidonBound n c⁻¹:=by
    intro b M hM
    by_cases hb:b=0
    · have h0:coefficientMass b=0:=(coefficientMass_eq_zero_iff b).2 hb
      rw[h0]
      exact mul_nonneg (inv_nonneg.mpr hc.le) ((norm_nonneg _).trans (hM 1 norm_one))
    have hbpos:=coefficientMass_pos b hb
    let scale:ℂ:=↑((coefficientMass b)⁻¹)
    have hscale:‖scale‖=(coefficientMass b)⁻¹:=by
      unfold scale
      rw[Complex.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
    have hnorm:coefficientMass (fun i=>scale*b i)=1:=by
      rw[coefficientMass_mul,hscale,inv_mul_cancel₀ hbpos.ne']
    have hm':c≤circleNorm n (fun i=>scale*b i):=hmin hnorm
    rw[circleNorm_mul,hscale] at hm'
    have hM' := circleNorm_le_of_bound n b hM
    have hC:coefficientMass b*c≤circleNorm n b:=by
      have he:=mul_le_mul_of_nonneg_left hm' hbpos.le
      rwa[←mul_assoc,mul_inv_cancel₀ hbpos.ne',one_mul] at he
    apply (le_inv_mul_iff₀ hc).2
    simpa only[mul_comm] using hC.trans hM'
  have hs:=(sidonConstant_isLeast hm n hn)
  have hupper:sidonConstant n≤c⁻¹:=hs.2 hbnd
  have hlow:c⁻¹≤sidonConstant n:=by
    rw [←one_div]
    apply (div_le_iff₀ hc).2
    have H:=hs.1 a c (circleNorm_bound n a)
    rwa[ha1] at H
  have he: sidonConstant n=c⁻¹:=le_antisymm hupper hlow
  refine ⟨a,ha1,hp,by rw[he,ha1,one_div],?_⟩
  intro b hb
  apply (div_le_iff₀ (circleNorm_positive n hn b hb)).2
  exact hs.1 b _ (circleNorm_bound n b)
end
end R533.Actual
