module
public import R532.ActualRWSemiWellHighLow

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwSemiWell_step_arithmetic {a b X W S w P A B L G m K:ℝ}
    (ha:0<a)(hb:0<b)(hX:0≤ X)(hW:0≤ W)(hS:0<S)(hw:0<w)(hP:0<P)
    (hA:0≤ A)(hB:0≤ B)(hL:0≤ L)(hG:0≤ G)(hm:0≤ m)(hK:0≤ K)
    (hScale:a≤126*G^2*w*P)
    (hHL:a/2*X≤ L*Real.sqrt ((S/w)*X*(536000000*A^3*G*m*(W/(b/63))^2/P))+
      a*X/8+K):
    X≤64*L^2*536000000*126*63^2*A^3*G^3*S*m*W^2/(a^3*b^2) ∨
      X≤4*K/a:=by
  let D:ℝ:=(S/w)*(536000000*A^3*G*m*(W/(b/63))^2/P)
  have hD:0≤ D:=by dsimp[D];positivity
  have hE:(S/w)*X*(536000000*A^3*G*m*(W/(b/63))^2/P)=X*D:=by dsimp[D];ring
  rw [hE] at hHL
  by_cases h0:X=0
  · left;rw [h0];positivity
  · have hX':0<X:=lt_of_le_of_ne hX (Ne.symm h0)
    by_cases hh:a*X/8≤ L*Real.sqrt (X*D)
    · left
      have H:=pow_le_pow_left₀ (show 0≤ a*X/8 by positivity) hh 2
      rw [mul_pow,Real.sq_sqrt (by positivity : 0≤ X*D)] at H
      have hXR:X≤64*L^2*D/a^2:=by
        apply (le_div_iff₀ (sq_pos_of_pos ha)).2
        apply le_of_mul_le_mul_right _ hX'
        nlinarith only [H]
      have hScale':1/(w*P)≤126*G^2/a:=by
        apply (div_le_div_iff₀ (mul_pos hw hP) ha).2
        simpa [mul_assoc] using hScale
      have hE':64*L^2*D/a^2=(64*L^2*536000000*63^2*A^3*G*S*m*W^2/(a^2*b^2))*(1/(w*P)):=by
        dsimp[D];field_simp [ha.ne',hb.ne',hw.ne',hP.ne'] <;> ring
      rw [hE'] at hXR
      exact hXR.trans ((mul_le_mul_of_nonneg_left hScale' (by positivity)).trans_eq (by
        field_simp [ha.ne',hb.ne'] <;> ring))
    · right
      apply (le_div_iff₀ ha).2
      linarith only [hHL,lt_of_not_ge hh]

/-- Actual selected-scale induction step with all geometry and the
coarsened tail reconstructed above. The tail hypothesis is the lower
scale induction hypothesis, used for every threshold, not a claim of
the present scale result. -/
theorem rwSemiWell_induction_step:
    ∃L B:ℝ,0<L∧0<B∧∀M H N s:ℕ,∀E:RWSemiWellSchedule M H,∀A≥1,
      ∀D:RWSemiWellPoints M H N E A,∀T:Finset (ℤ×ℤ),
      T.Nonempty→(∀t∈T,D.goodTube t)→∀a b:ℝ,2≤ a→0<b→
      126*(2:ℝ)^(2*H)<a→3≤ s→ s≤ N-M→
      448*(B+1)*(rwLowLevels (2^s):ℝ)≤ a→
      (∀t∈T,a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card)→
      ∀C:ℝ,0≤ C→
      (∀j<rwLowLevels (2^s),∀r:ℕ,rwLowThreshold (2^s) B a j≤ r→
        (((T.image (rwParent (2^s))).filter (fun t=>r≤(rwFourRichParents
          (D.P.image (rwParent (2^s))) (rwWeightedParentMass D.P D.v (2^s))
          (rwScale 2 (N-s)) (2^(N-s-M)) ((2:ℝ)^j*(b/63)) t).card)).card:ℝ)≤
        (C/((2:ℝ)^j)^2)/(r:ℝ)^3)→
      (T.card:ℝ)≤64*L^2*536000000*126*63^2*A^3*(2:ℝ)^(3*H)*(2:ℝ)^s*(M+1)*(rwWeightTotal D.P D.v)^2/(a^3*b^2) ∨
      (T.card:ℝ)≤458752*B*(B+1)^2*(rwLowLevels (2^s):ℝ)^2*C/a^3:=by
  obtain ⟨L,B,hL,hB,H⟩:=rwSemiWell_intermediate_highlow
  refine ⟨L,B,hL,hB,?_⟩
  intro M H' N s E A hA D T hT0 hT a b ha hb hLarge hs0 hs hSM hRich C hC hTail
  obtain ⟨t,ht⟩:=hT0
  obtain ⟨k,hk0,hk,hkL,hkU,hGrow⟩:=D.choose_intermediate hb (hT t ht) hLarge (hRich t ht)
  let d:=E.d k
  let w:=rwScale 2 d
  let δ:=rwScale 2 N
  let U:ℕ:=2^d
  let W:ℕ:=2^(N-d)
  let V:ℕ:=2^(N-M)
  let K:ℕ:=2^(M-d)
  let S:ℕ:=2^s
  let R:ℕ:=2^(N-s-M)
  let P:=D.P
  let v:=D.v
  have hd:d≤ M:=E.level_le hk.le
  have hVK:V*K=W:=by dsimp[V,K,W];rw [←pow_add];congr 1;have H:=D.fine;omega
  have hSR:S*R=V:=by dsimp[S,R,V];rw [←pow_add];congr 1;omega
  have hδ:0<δ:=rwScale_pos (by norm_num) N
  have hw:0<w:=rwScale_pos (by norm_num) d
  have hU:0<U:=by dsimp[U];positivity
  have hV:0<V:=by dsimp[V];positivity
  have hK:0<K:=by dsimp[K];positivity
  have hS:0<S:=by dsimp[S];positivity
  have hR:0<R:=by dsimp[R];positivity
  have hS4:4≤ S:=by dsimp[S];exact (by norm_num : 4≤(2:ℕ)^2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hW:5≤ V*K:=by
    rw [hVK];dsimp[W]
    exact (by norm_num : 5≤(2:ℕ)^3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hUw:(U:ℝ)*w=1:=by rw [mul_comm];exact rwScale_total_width (by norm_num : 1≤(2:ℕ)) d
  have hScale:((V*K:ℕ):ℝ)*δ=w:=by rw [hVK];exact rwScale_two_coarse_factor (hd.trans D.fine)
  have hFine:=rwTubeletTotal_fine_lower hδ hw hU hV hK hUw hScale hW P T v D.nonnegative D.box (fun t ht=>(hT t ht).1) hb hRich
    (C:=(2:ℝ)^H'*rwSemiLevelSize N d P) (by
      intro t ht
      rw [hVK]
      simpa only [rwSemiTubeCount,rwSemiParents,rwSemiLevelSize,W,d,P,w,mul_assoc] using (hT t ht).2 k hk.le hk0) (by
        exact (by rw [←mul_assoc]; exact hkL.le))
  rw [hVK] at hFine
  have hHL:=H M H' N E A hA D T hT k hk hk0 hGrow S hS b hb
  dsimp only at hHL
  have hTabs:∀t∈T,|δ*t.1| ≤1:=fun t ht=>abs_le.mpr ⟨(hT t ht).1.1,by linarith only [(hT t ht).1.2,hδ]⟩
  have hLow:=rwTubeletTotal_low_dyadic hδ hw hU hUw hV hK hScale hS4 hR hSR P T v D.nonnegative
    (show 0<b/63 by positivity) hTabs
  dsimp only at hLow
  rw [hVK] at hLow
  let Nj(j:ℕ)(t:ℤ×ℤ):ℕ:=(rwFourRichParents (P.image (rwParent S)) (rwWeightedParentMass P v S) ((S:ℝ)*δ) R ((2:ℝ)^j*(b/63)) t).card
  have hScale':(S:ℝ)*δ=rwScale 2 (N-s):=by dsimp[S,δ];push_cast;exact rwScale_two_offset (d:=s) (N:=N) (by omega)
  have hTail':∀j<rwLowLevels S,∀r:ℕ,rwLowThreshold S B a j≤ r→
      (((T.image (rwParent S)).filter (fun t=>r≤ Nj j t)).card:ℝ)≤(C/((2:ℝ)^j)^2)/(r:ℝ)^3:=by
    intro j hj r hr
    unfold Nj
    rw [hScale']
    exact hTail j hj r hr
  have hLS:=rwTubeletLow_induction_sum hS T Nj hB.le hC hSM hTail'
  have hLBound:=hLow.trans (mul_le_mul_of_nonneg_left hLS (by norm_num))
  have hLB:=mul_le_mul_of_nonneg_left hLBound (div_nonneg hB.le (Nat.cast_nonneg S))
  have hB':0<B+1:=by linarith
  have hS':0<(S:ℝ):=by exact_mod_cast hS
  have hL' : 0<(rwLowLevels S:ℝ):=by exact_mod_cast (rwLowLevels_bounds hS).1
  have ha':0<a:=by linarith
  have hW':0<rwWeightTotal P v:=D.total_pos
  have hEst:(B/(S:ℝ))* (2 * ((S:ℝ)*a*T.card/(16*(B+1))+
      57344*(B+1)^2*(rwLowLevels S:ℝ)^2*(S:ℝ)*C/a^2)) ≤
      a*T.card/8 +114688*B*(B+1)^2*(rwLowLevels S:ℝ)^2*C/a^2:=by
    have H:(B/(S:ℝ))* (2 * ((S:ℝ)*a*T.card/(16*(B+1))+
      57344*(B+1)^2*(rwLowLevels S:ℝ)^2*(S:ℝ)*C/a^2)) =
      B/(B+1)*(a*T.card/8) +114688*B*(B+1)^2*(rwLowLevels S:ℝ)^2*C/a^2:=by
        field_simp [hS'.ne',hB'.ne',ha'.ne'];ring
    rw [H]
    exact add_le_add ((mul_le_mul_of_nonneg_right ((div_le_one hB').2 (by linarith)) (by positivity)).trans_eq (one_mul _)) le_rfl
  have hCombined := hFine.trans (hHL.trans (add_le_add le_rfl (hLB.trans hEst)))
  let G:ℝ:=(2:ℝ)^H'
  let m:ℝ:=((M-d:ℕ):ℝ)+1
  let p:ℝ:=(rwSemiParents N d P).card
  have hp:0<p:=by dsimp[p,P];exact_mod_cast Finset.card_pos.mpr (D.parents_nonempty d)
  have hA':0≤ A:=zero_le_one.trans hA
  have H':a≤126*G^2*w*p:=by
    unfold rwSemiLevelSize at hkU
    dsimp[G,w,p,d,P]
    have hE:(2:ℝ)^(2*H')=((2:ℝ)^H')^2:=by rw [Nat.mul_comm,pow_mul]
    rw [hE] at hkU
    simpa only [mul_assoc] using hkU
  have hAr:=rwSemiWell_step_arithmetic (a:=a) (b:=b) (X:=(T.card:ℝ)) (W:=rwWeightTotal P v)
    (S:=(S:ℝ)) (w:=w) (P:=p) (A:=A) (B:=B) (L:=L) (G:=G) (m:=m)
    (K:=114688*B*(B+1)^2*(rwLowLevels S:ℝ)^2*C/a^2)
    ha' hb (Nat.cast_nonneg _) hW'.le hS' hw hp hA' hB.le hL.le (by positivity) (by positivity) (by positivity)
    H' (by linarith only [hCombined])
  rcases hAr with hHi|hLo
  · left
    have hm:m≤(M:ℝ)+1:=by dsimp[m];exact_mod_cast (show M-d+1≤ M+1 by omega)
    have he:64*L^2*536000000*126*63^2*A^3*G^3*(S:ℝ)*m*(rwWeightTotal P v)^2/(a^3*b^2)≤
      64*L^2*536000000*126*63^2*A^3*G^3*(S:ℝ)*((M:ℝ)+1)*(rwWeightTotal P v)^2/(a^3*b^2):=by
      gcongr
    exact hHi.trans (he.trans_eq (by dsimp[G,S,P,v];push_cast;rw [←pow_mul];ring))
  · right
    exact hLo.trans_eq (by field_simp [ha'.ne'] <;> ring)

end
end R532
