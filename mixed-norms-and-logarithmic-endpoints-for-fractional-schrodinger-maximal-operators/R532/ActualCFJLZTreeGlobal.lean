module
public import R532.ActualCFJLZTreeSummation

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem CFJLZTree.regular_scale (T:CFJLZTree){r:ℕ}(hlo:0<r)(hhi:r+2<T.depth):
    (T.branching:ℝ)^2≤T.scale (r+1) ∧ T.scale (r+1)*(T.branching:ℝ)^2≤T.H:=by
  constructor
  · exact pow_le_pow_right₀ T.branching_one_le (by omega)
  · unfold CFJLZTree.scale CFJLZTree.H
    rw [←pow_add]
    exact pow_le_pow_right₀ T.branching_one_le (by omega)

theorem CFJLZTree.branching_le_H (T:CFJLZTree)(hH:8≤T.H):(T.branching:ℝ)≤T.H:=by
  have hd:1≤T.depth:=by
    by_contra h
    have he:T.depth=0:=by omega
    rw [CFJLZTree.H,he,pow_zero] at hH
    linarith
  simpa only [CFJLZTree.H,pow_one] using (pow_le_pow_right₀ T.branching_one_le hd)

theorem depth_count_le_power (d:ℕ):d+1≤2^d:=by
  induction d with
  |zero=>norm_num
  |succ d ih=>rw [pow_succ]; omega

theorem dyadic_large {ρ X Y:ℝ}(hρ:0<ρ):∃n:ℕ,X≤(2:ℝ)^n ∧ Y≤((2:ℝ)^n)^ρ:=by
  have hp:1<(2:ℝ)^ρ:=Real.one_lt_rpow (by norm_num) hρ
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt X (show 1<(2:ℝ) by norm_num)
  obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt Y hp
  refine ⟨max n m,hn.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)),?_⟩
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  exact hm.le.trans (pow_le_pow_right₀ hp.le (le_max_right _ _))

/-- Actual finite form of CFJLZ (2.26), with only the original physical
packet estimates and genuine grid data, no assumed local weighted
decoupling or recursive comparison. L is chosen uniformly before K/H. -/
theorem actual_CFJLZ_lemma27_finite {ε κ M Nbound R c Cpacket:ℝ}(hε:0<ε)(hκ:0<κ)
    (hM:0≤M)(hNb:0≤Nbound)(hR:0≤R)(hc:0<c)(hpacket:0≤Cpacket){N:ℕ}(hN:1<N):
    ∃n:ℕ,8≤(2:ℝ)^n ∧ ∃C:ℝ,0≤C ∧
    ∀{ι:Type*}{D:CFJLZTreeData ι}{φ:ℝ→ℝ}{K:ℝ}
      (P:CFJLZPhysicalData D φ K M Nbound R N)
      (hκeq:D.κ=κ)(hL:(D.T.branching:ℝ)=(2:ℝ)^n)
      (hRatio:K/D.T.H≤D.T.branching)
      (hcurv:∀x∈phaseDomain,c≤|iteratedDeriv 2 φ x|)
      (m:ι→ℤ)(hg:∀i∈D.S,P.freq i=(m i:ℝ)/D.T.H)
      (hinj:∀i∈D.S,∀j∈D.S,P.freq i=P.freq j→P.intercept i=P.intercept j→i=j)
      (hF:∀i∈D.S,∀x,‖D.F i x‖≤Cpacket*Real.sqrt (P.W*D.p i)/D.T.H*leafTimeDecay K x*D.w i x),
    ∑r∈Finset.range (D.T.depth+1),treeLevelEnergy D r≤ENNReal.ofReal (C*K^ε):=by
  let ρ:=ε/4
  have hρ:0<ρ:=by dsimp [ρ]; positivity
  obtain ⟨H₁,hH₁,Ci,hCi,hi⟩:=actual_CFJLZ_tree_interior hρ hκ hM hNb hR hc (by omega : 0<N)
  obtain ⟨H₂,Ce,hH₂,hCe,he⟩:=actual_CFJLZ_tree_exceptional (R:=R) hκ hM hNb (by omega : 0<N)
  obtain ⟨H₃,Cl,hH₃,hCl,hl⟩:=actual_CFJLZ_tree_leaf (R:=R) hκ hM hNb hpacket hN
  obtain ⟨n,hn,hn'⟩:=dyadic_large (X:=max 8 (max H₁ (max H₂ H₃))) (Y:=max 2 Ci.toReal) hρ
  let L:ℝ:=(2:ℝ)^n
  have hL8:8≤L:=le_max_left _ _ |>.trans hn
  have hL1:1≤L:=by linarith
  have hLp:0<L:=by linarith
  have hH₁':H₁≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hH₂':H₂≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hH₃':H₃≤L:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hLarge:2≤L^ρ:=(le_max_left _ _).trans hn'
  have hCi':Ci≤ENNReal.ofReal (L^ρ):=by rw [←ENNReal.ofReal_toReal hCi.ne]; exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans hn')
  let A:ℝ:=L^(2*ρ)
  let Q:ℝ:=Ce^2*L^5
  let B:ℝ:=Cl*L^10*M
  have hA:1≤A:=Real.one_le_rpow hL1 (by linarith)
  have hQ:1≤Q:=by
    unfold Q
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCe) (one_le_pow₀ hL1)
  have hB:0≤B:=by dsimp [B]; positivity
  refine ⟨n,hL8,Q^3*B,by positivity,?_⟩
  intro ι D φ K P hκeq hLeq hRatio hcurv m hg hinj hF
  have hLb:L=(D.T.branching:ℝ):=hLeq.symm
  have hLH:L≤D.T.H:=by rw [hLb]; exact D.T.branching_le_H P.hH
  have hB8:8≤D.T.branching:=by exact_mod_cast (hL8.trans_eq hLb)
  have hRatiop:0≤K/D.T.H:=div_nonneg P.K_pos.le P.H_pos.le
  have hRatiob:K/D.T.H≤L:=hRatio.trans_eq hLeq
  have hleaf:treeLevelEnergy D 0≤ENNReal.ofReal B:=by
    have h:=treeLevelEnergy_leaf D (show 0≤Cl*(K/D.T.H)^10 by positivity) (fun i hi=>(P.hp i hi).le) P.hleaf
      (fun k hk=>hl P hκeq (hH₃'.trans hLH) m hg hinj hF hk)
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRatiop hRatiob _) hCl)
      P.hmass (Finset.sum_nonneg fun i hi=>(P.hp i hi).le) (by positivity)
  have hsome:∀r,r+1≤D.T.depth→treeLevelEnergy D (r+1)≤ENNReal.ofReal Q*treeLevelEnergy D r:=by
    intro r hr
    apply treeLevelEnergy_step D hr
    intro k hk
    rw [show Q=Ce^2*(D.T.branching:ℝ)^5 by rw [hLeq]]
    exact he P hκeq (hH₂'.trans hLH) hr hk
  have hreg:∀r,r+1≤D.T.depth→0 < r → r+2 < D.T.depth→treeLevelEnergy D (r+1)≤ENNReal.ofReal A*treeLevelEnergy D r:=by
    intro r hr hlo hhi
    apply treeLevelEnergy_step D hr
    intro k hk
    have hs:=D.T.regular_scale hlo hhi
    have h:=hi P n hκeq hLeq hB8 (hH₁'.trans hLH) hcurv hr hk hs.1 hs.2
    apply h.trans
    rw [hLeq]
    apply mul_le_mul_left
    calc
      _ ≤ ENNReal.ofReal (L^ρ)*ENNReal.ofReal (L^ρ):=mul_le_mul_left hCi' _
      _ = _:=by
        rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hLp.le _)]
        congr 1
        dsimp [A]
        rw [show 2*ρ=ρ+ρ by ring,Real.rpow_add hLp]
  have hiter:=actual_tree_iteration D (A:=ENNReal.ofReal A) (Q:=ENNReal.ofReal Q) (B:=ENNReal.ofReal B)
    (by simpa using ENNReal.ofReal_le_ofReal hA) (by simpa using ENNReal.ofReal_le_ofReal hQ) hleaf hreg hsome
  have hHpow:D.T.H=L^D.T.depth:=by unfold CFJLZTree.H; rw [hLb]
  have hlevel:∀r≤D.T.depth,treeLevelEnergy D r≤ENNReal.ofReal (Q^3*D.T.H^(2*ρ)*B):=by
    intro r hr
    apply (hiter r hr).trans
    simp only [←ENNReal.ofReal_pow (zero_le_one.trans hQ),←ENNReal.ofReal_pow (zero_le_one.trans hA),
      ←ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hQ) _)]
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h₁:Q^exceptionalCount D.T.depth r≤Q^3:=pow_le_pow_right₀ hQ (exceptionalCount_le_three hr)
    have h₂:A^r≤D.T.H^(2*ρ):=by
      apply (pow_le_pow_right₀ hA hr).trans_eq
      unfold A
      rw [hHpow,←Real.rpow_natCast_mul hLp.le,←Real.rpow_natCast (L^(2*ρ)),←Real.rpow_mul hLp.le]
      congr 1; ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hB
  have hcount:(D.T.depth:ℝ)+1≤D.T.H^ρ:=by
    have hh:(D.T.depth:ℝ)+1≤(2:ℝ)^D.T.depth:=by exact_mod_cast depth_count_le_power D.T.depth
    apply hh.trans
    rw [hHpow,←Real.rpow_natCast_mul hLp.le,mul_comm (D.T.depth:ℝ) ρ,Real.rpow_mul hLp.le,Real.rpow_natCast]
    -- After exchanging the exponent factors, compare 2^depth and (L^ρ)^depth.
    exact pow_le_pow_left₀ (by norm_num) hLarge _
  calc
    _ ≤ ∑r∈Finset.range (D.T.depth+1),ENNReal.ofReal (Q^3*D.T.H^(2*ρ)*B):=
      Finset.sum_le_sum fun r hr=>hlevel r (by have := Finset.mem_range.mp hr; omega)
    _ = ENNReal.ofReal (((D.T.depth:ℝ)+1)*(Q^3*D.T.H^(2*ρ)*B)):=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hQ) _) (Real.rpow_nonneg D.T.H_pos.le _)) hB)]
      simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Q^3*B*K^ε):=by
      apply ENNReal.ofReal_le_ofReal
      have hh:(((D.T.depth:ℝ)+1)*(Q^3*D.T.H^(2*ρ)*B))≤D.T.H^ρ*(Q^3*D.T.H^(2*ρ)*B):=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hQ) _) (Real.rpow_nonneg D.T.H_pos.le _)) hB)
      apply hh.trans
      have heq:D.T.H^ρ*(Q^3*D.T.H^(2*ρ)*B)=Q^3*B*D.T.H^(3*ρ):=by
        rw [show 3*ρ=ρ+2*ρ by ring,Real.rpow_add D.T.H_pos]; ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.rpow_le_rpow D.T.H_pos.le P.hHK (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [P.hH,P.hHK]) (by dsimp [ρ]; linarith))

end
end R532.Decoupling
