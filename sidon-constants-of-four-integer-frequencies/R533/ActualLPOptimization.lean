module
public import R533.ActualLPExtremalAlign

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter Metric
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def rationalLPPolytope (n:Fin 4→ℤ)(N:ℕ):Set (Fin 4→ℂ):={a|rationalLPFeasible n N a}

def rationalLPObjective (ξ η:ℂ)(a:Fin 4→ℂ):ℝ:=(a 0+a 1+ξ*a 2+η*a 3).re

def rationalLPDomain (n:Fin 4→ℤ)(N:ℕ):Set ((ℂ × ℂ) × (Fin 4→ℂ)):=
  (rationalLPGrid N ×ˢ rationalLPGrid N) ×ˢ rationalLPPolytope n N

def rationalLPV (n:Fin 4→ℤ)(N:ℕ):ℝ:=
  sSup ((fun p:((ℂ × ℂ) × (Fin 4→ℂ)) =>rationalLPObjective p.1.1 p.1.2 p.2) '' rationalLPDomain n N)

theorem rationalLPPolytope_closed (n:Fin 4→ℤ)(N:ℕ):IsClosed (rationalLPPolytope n N):=by
  rw[show rationalLPPolytope n N=⋂z:rationalLPGrid N,⋂ω:rationalLPGrid N,
    {a:Fin 4→ℂ|((ω:ℂ)*evalLaurent n a (z:ℂ)).re≤1} by
      ext a
      simp[rationalLPPolytope,rationalLPFeasible]]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro ω
  apply isClosed_le _ continuous_const
  apply Complex.continuous_re.comp
  unfold evalLaurent
  fun_prop

theorem rationalLPFactor_pos {H N:ℕ}(hN:H+1<N):
    0<1-((H:ℝ)+1)^2/(N:ℝ)^2:=by
  have hN':0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have H':(H:ℝ)+1<N:=by exact_mod_cast hN
  have hSq:((H:ℝ)+1)^2<(N:ℝ)^2:=pow_lt_pow_left₀ H' (by positivity) (by decide :2≠0)
  exact sub_pos.mpr ((div_lt_one (by positivity)).2 hSq)

theorem rationalLPPolytope_compact {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1<N):
    IsCompact (rationalLPPolytope (fourTuple A B H) N):=by
  let n:=fourTuple A B H
  let Q:=1-((H:ℝ)+1)^2/(N:ℝ)^2
  have hQ:0<Q:=rationalLPFactor_pos hN
  have hBound:rationalLPPolytope n N⊆Metric.closedBall (0:Fin 4→ℂ) (2/Q):=by
    intro a ha
    have H:=actual_circle_norm_LP_feasible hn hN a ha
    change Q*circleNorm n a≤1 at H
    have hM:circleNorm n a≤1/Q:=(le_div_iff₀ hQ).2 (by linarith)
    have hMass:coefficientMass a≤2/Q:=(actual_four_mass_le_two_norm n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) a).trans (by
      have HH:=mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ)≤2)
      calc
        _≤2*(1/Q):=HH
        _=_:=by ring)
    rw[Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    exact (Finset.single_le_sum (f:=fun i=>‖a i‖) (fun _ _=>norm_nonneg _) (mem_univ i)).trans hMass
  exact (isCompact_closedBall _ _).of_isClosed_subset (rationalLPPolytope_closed n N) hBound

theorem rationalLPV_greatest {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1<N):
    IsGreatest ((fun p:((ℂ × ℂ) × (Fin 4→ℂ)) =>rationalLPObjective p.1.1 p.1.2 p.2) ''
      rationalLPDomain (fourTuple A B H) N) (rationalLPV (fourTuple A B H) N):=by
  let n:=fourTuple A B H
  let E:=rationalLPDomain n N
  let f:=fun p:((ℂ × ℂ) × (Fin 4→ℂ)) =>rationalLPObjective p.1.1 p.1.2 p.2
  have hGrid:IsCompact (rationalLPGrid N):=(rationalLPGrid_finite N).isCompact
  have hE:IsCompact E:=(hGrid.prod hGrid).prod (rationalLPPolytope_compact hn hN)
  have hOne:=rationalLPGrid_one (show 0<N by omega)
  have h0:(0:Fin 4→ℂ)∈rationalLPPolytope n N:=by
    intro z hz ω hw
    simp[evalLaurent]
  have hNE:E.Nonempty:=⟨((1,1),0),⟨⟨hOne,hOne⟩,h0⟩⟩
  have hf:Continuous f:=by unfold f rationalLPObjective;fun_prop
  obtain ⟨p,hp,hMax⟩:=hE.exists_isMaxOn hNE hf.continuousOn
  have hG:IsGreatest (f '' E) (f p):=⟨⟨p,hp,rfl⟩,by
    rintro q ⟨x,hx,rfl⟩
    exact hMax hx⟩
  change IsGreatest (f '' E) (sSup (f '' E))
  rw[hG.csSup_eq]
  exact hG

theorem rationalLPV_bounds {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1<N):
    let S:=sidonConstant (fourTuple A B H)
    let V:=rationalLPV (fourTuple A B H) N
    (1-((H:ℝ)+1)^2/(N:ℝ)^2)*V≤S∧(1-1/(2*(N:ℝ)^2))*S≤V:=by
  let n:=fourTuple A B H
  let S:=sidonConstant n
  let V:=rationalLPV n N
  let Q:=1-((H:ℝ)+1)^2/(N:ℝ)^2
  let q:=1-1/(2*(N:ℝ)^2)
  have hQ:0<Q:=rationalLPFactor_pos hN
  have hN':0<N:=by omega
  have hnI:=fourTuple_injective hn.1 hn.2.1 hn.2.2.1
  have hS:0<S:=sidonConstant_pos (by decide) n hnI
  have hV:=rationalLPV_greatest hn hN
  constructor
  · obtain ⟨p,hp,hpV⟩:=hV.1
    have hx:‖p.1.1‖=1:=rationalLPGrid_unit hp.1.1
    have hy:‖p.1.2‖=1:=rationalLPGrid_unit hp.1.2
    have hF:rationalLPFeasible n N p.2:=hp.2
    have hObj:rationalLPObjective p.1.1 p.1.2 p.2≤coefficientMass p.2:=by
      unfold rationalLPObjective coefficientMass
      rw[Fin.sum_univ_four]
      calc
        _≤‖p.2 0+p.2 1+p.1.1*p.2 2+p.1.2*p.2 3‖:=Complex.re_le_norm _
        _≤‖p.2 0‖+‖p.2 1‖+‖p.2 2‖+‖p.2 3‖:=by
          have H:=norm_add_le (p.2 0+p.2 1+p.1.1*p.2 2) (p.1.2*p.2 3)
          have G:=norm_add_le (p.2 0+p.2 1) (p.1.1*p.2 2)
          rw[norm_mul,hy,one_mul] at H
          rw[norm_mul,hx,one_mul] at G
          linarith[norm_add_le (p.2 0) (p.2 1)]
    have hBound:Q*circleNorm n p.2≤1:=actual_circle_norm_LP_feasible hn hN p.2 hF
    have hMass:coefficientMass p.2≤S*circleNorm n p.2:=(sidonConstant_isLeast (by decide) n hnI).1 p.2 _ (circleNorm_bound _ _)
    change rationalLPObjective p.1.1 p.1.2 p.2=V at hpV
    have hObj':V≤S*circleNorm n p.2:=by rw[←hpV];exact hObj.trans hMass
    change Q*V≤S
    calc
      _≤Q*(S*circleNorm n p.2):=mul_le_mul_of_nonneg_left hObj' hQ.le
      _=S*(Q*circleNorm n p.2):=by ring
      _≤S:=by simpa using mul_le_mul_of_nonneg_left hBound hS.le
  · obtain ⟨a,ha,hMass,ha0,ha1⟩:=actual_extremal_first_two_real hn
    obtain ⟨ξ,hξ,h2⟩:=rationalLP_align_grid_loss hN' (a 2)
    obtain ⟨η,hη,h3⟩:=rationalLP_align_grid_loss hN' (a 3)
    have hF:rationalLPFeasible n N a:=by
      intro z hz ω hω
      calc
        _≤‖ω*evalLaurent n a z‖:=Complex.re_le_norm _
        _=‖evalLaurent n a z‖:=by rw[norm_mul,rationalLPGrid_unit hω,one_mul]
        _≤1:=ha _ (rationalLPGrid_unit hz)
    have hObj:rationalLPObjective ξ η a≤V:=hV.2 ⟨((ξ,η),a),⟨⟨hξ,hη⟩,hF⟩,rfl⟩
    have hA0:(a 0).re=‖a 0‖:=by conv_lhs=>rw[ha0,Complex.ofReal_re]
    have hA1:(a 1).re=‖a 1‖:=by conv_lhs=>rw[ha1,Complex.ofReal_re]
    unfold rationalLPObjective at hObj
    rw[Complex.add_re,Complex.add_re,Complex.add_re,hA0,hA1] at hObj
    have hq:q≤1:=by unfold q;linarith[show 0≤1/(2*(N:ℝ)^2) by positivity]
    have H0:=mul_le_mul_of_nonneg_right hq (norm_nonneg (a 0))
    have H1:=mul_le_mul_of_nonneg_right hq (norm_nonneg (a 1))
    change q*‖a 2‖≤(ξ*a 2).re at h2
    change q*‖a 3‖≤(η*a 3).re at h3
    change q*S≤V
    change coefficientMass a=S at hMass
    rw[←hMass]
    unfold coefficientMass
    rw[Fin.sum_univ_four]
    linarith

end
end R533.Actual
