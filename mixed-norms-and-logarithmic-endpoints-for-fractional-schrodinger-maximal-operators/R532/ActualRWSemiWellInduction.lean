module
public import R532.ActualRWSemiWellAsymptotic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

theorem rwSemiWell_threshold_transfer {η a b B:ℝ}(hη:0<η)(ha:0<a)(hb:0<b)(hB:0≤ B)
    {s:ℕ}(hs:0<s)
    (hLarge:448*(B+1)*(rwLowLevels (2^s):ℝ)≤ a)
    (hDensity:2016*(B+1)*(rwLowLevels (2^s):ℝ)≤(2:ℝ)^(2*η*s))
    {j r:ℕ}(hj:j<rwLowLevels (2^s))(hr:rwLowThreshold (2^s) B a j≤ r):
    2≤ r ∧ (2:ℝ)^((1-2*η)*s)*(a*b)≤(r:ℝ)*((2:ℝ)^j*(b/63)):=by
  let S:ℕ:=2^s
  let L:ℝ:=rwLowLevels S
  let k:ℝ:=(2:ℝ)^j
  have hS:0<S:=by dsimp[S];positivity
  have hL:0<L:=by dsimp[L];exact_mod_cast (rwLowLevels_bounds hS).1
  have hk:0<k:=by dsimp[k];positivity
  have hB':0<B+1:=by linarith
  have hD:0<2016*(B+1)*L:=by positivity
  obtain ⟨hR,hLo,hHi⟩:=rwLowThreshold_bounds hS hB hLarge hj
  refine ⟨hR.trans hr,?_⟩
  have hr':(rwLowThreshold S B a j:ℝ)≤(r:ℝ):=by exact_mod_cast hr
  have hS':(2:ℝ)^((1-2*η)*s)*(2:ℝ)^(2*η*s)=(S:ℝ):=by
    rw [←Real.rpow_add (by norm_num : 0<(2:ℝ)),show (1-2*η)*(s:ℝ)+2*η*s=(s:ℝ) by ring,Real.rpow_natCast]
    norm_num [S]
  have hF:(2:ℝ)^((1-2*η)*s)≤(S:ℝ)/(2016*(B+1)*L):=by
    apply (le_div_iff₀ hD).2
    exact (mul_le_mul_of_nonneg_left hDensity (by positivity)).trans_eq hS'
  calc
    _≤((S:ℝ)/(2016*(B+1)*L))*(a*b):=mul_le_mul_of_nonneg_right hF (by positivity)
    _=((S:ℝ)*a/(32*(B+1)*L*k))*(k*(b/63)):=by field_simp [hB'.ne',hL.ne',hk.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_right (hLo.trans hr') (by positivity)

theorem rwSemiWell_fixed_induction:
    ∃L B:ℝ,0<L∧0<B∧∀η:ℝ,0<η→η<1/2→∀M H s:ℕ,∀E:RWSemiWellSchedule M H,
      ∀A≥1,∀C₀≥1,3≤ s→
      A*(2:ℝ)^H*rwScale 2 M≤(rwScale 2 (M+s))^(1-2*η)→
      448*(B+1)*(rwLowLevels (2^s):ℝ)≤126*(2:ℝ)^(2*H)→
      2016*(B+1)*(rwLowLevels (2^s):ℝ)≤(2:ℝ)^(2*η*s)→
      458752*B*(B+1)^2*(rwLowLevels (2^s):ℝ)^2*63^2≤(2:ℝ)^(5*η*s)→
      (∀N≥ M,8000000*A*(2:ℝ)^(2*H)*(M+1)*126*(2:ℝ)^(2*H)≤ C₀*(rwScale 2 N)^(-5*η))→
      (∀N≥ M,64*L^2*536000000*126*63^2*A^3*(2:ℝ)^(3*H)*(2:ℝ)^s*(M+1)≤ C₀*(rwScale 2 N)^(-5*η))→
      ∀N≥ M,∀D:RWSemiWellPoints M H N E A,∀T:Finset (ℤ×ℤ),
      (∀t∈T,D.goodTube t)→∀a b:ℝ,2≤ a→0<b→
      (rwScale 2 N)^(1-2*η)*rwWeightTotal D.P D.v<a*b→
      (∀t∈T,a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card)→
      (T.card:ℝ)≤ C₀*(rwWeightTotal D.P D.v)^2/(a^3*b^2)*(rwScale 2 N)^(-5*η):=by
  obtain ⟨L,B,hL,hB,H⟩:=rwSemiWell_induction_step
  refine ⟨L,B,hL,hB,?_⟩
  intro η hη hη' M H' s E A hA C hC hs hBase hThresh hDensity hLow hWeak hHigh
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN D T hT a b ha hb hMass hRich
    have ha':0<a:=by linarith
    have hW:=D.total_pos
    have hδ:0<rwScale 2 N:=rwScale_pos (by norm_num) N
    have hC':0<C:=zero_lt_one.trans_le hC
    by_cases hT':T.Nonempty
    · obtain ⟨t,ht⟩:=hT'
      by_cases hClose:N<M+s
      · have hExp:0≤1-2*η:=by linarith
        have hSc:rwScale 2 (M+s)≤ rwScale 2 N:=by
          have H:=rwScale_two_coarse_factor (show N≤ M+s from hClose.le)
          rw [←H]
          exact (le_mul_of_one_le_left (rwScale_pos (by norm_num) _).le
            (by push_cast;exact one_le_pow₀ (by norm_num)))
        have hR:=Real.rpow_le_rpow (rwScale_pos (by norm_num) _).le hSc hExp
        have hM:=D.rich_product_bound hA (hT t ht) ha' hb (hRich t ht)
        have H:=mul_le_mul_of_nonneg_right (hBase.trans hR) hW.le
        exact False.elim ((not_le_of_gt hMass) (hM.trans H))
      · have hsN:s≤ N-M:=by omega
        by_cases hSmall:a≤126*(2:ℝ)^(2*H')
        · have H:=D.weak_rich_bound hA T hT ha hb hRich
          have hCoeff:=mul_le_mul_of_nonneg_left hSmall (show 0≤8000000*A*(2:ℝ)^(2*H')*((M:ℝ)+1) by positivity)
          have hCoefficient:=hCoeff.trans (by simpa only [mul_assoc] using hWeak N hN)
          calc
            _≤8000000*A*(2:ℝ)^(2*H')*(M+1)*(rwWeightTotal D.P D.v/(a*b))^2:=H
            _=(8000000*A*(2:ℝ)^(2*H')*(M+1)*a)*((rwWeightTotal D.P D.v)^2/(a^3*b^2)):=by
              field_simp [ha'.ne',hb.ne'] <;> ring
            _≤(C*(rwScale 2 N)^(-5*η))*((rwWeightTotal D.P D.v)^2/(a^3*b^2)):=
              mul_le_mul_of_nonneg_right hCoefficient (by positivity)
            _=_:=by ring
        · have hLarge:126*(2:ℝ)^(2*H')<a:=lt_of_not_ge hSmall
          let n:=N-s
          have hn:M≤ n:=by dsimp[n];omega
          have hnN:n≤ N:=Nat.sub_le _ _
          have hnlt:n<N:=by dsimp[n];omega
          let S:ℕ:=2^s
          let C':ℝ:=C*63^2*(rwWeightTotal D.P D.v)^2/b^2*(rwScale 2 n)^(-5*η)
          have hS:0<S:=by dsimp[S];positivity
          have hJ:448*(B+1)*(rwLowLevels S:ℝ)≤ a:=hThresh.trans hLarge.le
          have hTail:∀j<rwLowLevels S,∀r:ℕ,rwLowThreshold S B a j≤ r→
              (((T.image (rwParent S)).filter (fun t=>r≤(rwFourRichParents
                (D.P.image (rwParent S)) (rwWeightedParentMass D.P D.v S)
                (rwScale 2 n) (2^(n-M)) ((2:ℝ)^j*(b/63)) t).card)).card:ℝ)≤
                (C'/((2:ℝ)^j)^2)/(r:ℝ)^3:=by
            intro j hj r hr
            let b':ℝ:=(2:ℝ)^j*(b/63)
            let D':=D.coarsen hn hnN
            let T':=(T.image (rwParent S)).filter (fun t=>r≤(rwFourRichParents D'.P D'.v
              (rwScale 2 n) (2^(n-M)) b' t).card)
            have hS':2^(N-n)=S:=by dsimp[n,S];congr 1;omega
            have haR:=rwSemiWell_threshold_transfer hη ha' hb hB.le (show 0<s by omega) hJ hDensity hj hr
            have hr2:2≤(r:ℝ):=by exact_mod_cast haR.1
            have hrpos:0<(r:ℝ):=by linarith
            have hb':0<b':=by dsimp[b'];positivity
            have hGood:∀u∈T',D'.goodTube u:=by
              intro u hu
              obtain ⟨t,ht,he⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hu).1
              rw [←he,←hS']
              exact D.coarsen_good hn hnN t (hT t ht)
            have hR:∀u∈T',(r:ℝ)≤(rwFourRichParents D'.P D'.v (rwScale 2 n) (2^(n-M)) b' u).card:=
              fun u hu=>by exact_mod_cast (Finset.mem_filter.mp hu).2
            have hM':(rwScale 2 n)^(1-2*η)*rwWeightTotal D'.P D'.v<(r:ℝ)*b':=by
              rw [D.coarsen_total hn hnN,rwDyadic_threshold_coarsen η (show s≤ N by omega),mul_assoc]
              exact (mul_lt_mul_of_pos_left hMass (by positivity)).trans_le haR.2
            have H:=ih n hnlt hn D' T' hGood r b' hr2 hb' hM' hR
            rw [D.coarsen_total hn hnN] at H
            have heP:D'.P=D.P.image (rwParent S):=by dsimp[D',RWSemiWellPoints.coarsen];rw [hS']
            have hev:D'.v=rwWeightedParentMass D.P D.v S:=by dsimp[D',RWSemiWellPoints.coarsen];rw [hS']
            unfold T' at H
            rw [heP,hev] at H
            exact H.trans_eq (by dsimp[b',C'];field_simp [hrpos.ne',hb.ne'] <;> ring)
          have hTnon:T.Nonempty:=⟨t,ht⟩
          have hδn:0<rwScale 2 n:=rwScale_pos (by norm_num) n
          have hLoss:0≤(rwScale 2 n)^(-5*η):=Real.rpow_nonneg hδn.le _
          have hStep:=H M H' N s E A hA D T hTnon hT a b ha hb hLarge hs hsN hJ hRich C' (by dsimp[C'];positivity) hTail
          rcases hStep with hHi|hLo
          · calc
              _≤_:=hHi
              _=(64*L^2*536000000*126*63^2*A^3*(2:ℝ)^(3*H')*(2:ℝ)^s*(M+1))*
                  ((rwWeightTotal D.P D.v)^2/(a^3*b^2)):=by ring
              _≤(C*(rwScale 2 N)^(-5*η))*((rwWeightTotal D.P D.v)^2/(a^3*b^2)):=
                mul_le_mul_of_nonneg_right (hHigh N hN) (by positivity)
              _=_:=by ring
          · have hRatio:=rwDyadic_loss_coarsen η (show s≤ N by omega)
            have hBnd:=mul_le_mul_of_nonneg_right hLow (show 0≤ C*(rwWeightTotal D.P D.v)^2/(a^3*b^2)*(rwScale 2 n)^(-5*η) by positivity)
            have he:458752*B*(B+1)^2*(rwLowLevels S:ℝ)^2*C'/a^3=
                (458752*B*(B+1)^2*(rwLowLevels S:ℝ)^2*63^2)*
                  (C*(rwWeightTotal D.P D.v)^2/(a^3*b^2)*(rwScale 2 n)^(-5*η)):=by dsimp[C'];ring
            rw [he] at hLo
            exact hLo.trans (hBnd.trans_eq (by dsimp[n];rw [←hRatio];ring))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT',Finset.card_empty,Nat.cast_zero]
      positivity

end
end R532
