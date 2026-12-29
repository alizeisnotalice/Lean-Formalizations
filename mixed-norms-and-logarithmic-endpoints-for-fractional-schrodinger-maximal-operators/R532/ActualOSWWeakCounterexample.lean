module
public import R532.ActualOSWNonconcentratedDiscrete

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- Genuine finite physical chart family with relative point
and tube parameter densities. This is the elementary discrete
configuration for the actual OS29 weak Furstenberg theorem.
The theorem asserting the gain is deliberately NOT included. -/
structure OSWStripConfig (s t e:ℝ)(n:ℕ) where
  P:Finset ℂ
  v:Bool
  F:ℂ → Finset (ℤ × ℤ)
  nonempty:P.Nonempty
  box:(↑P:Set ℂ) ⊆ oswBox
  separated:∀x∈P,∀y∈P,x≠y → rwScale 2 n ≤ dist x y
  pointGrowth:∀z:ℂ,∀r:ℝ,rwScale 2 n ≤ r → r ≤ 1 → 
    ((P.filter (fun x=>x∈ball z r)).card:ℝ) ≤ (rwScale 2 n)^(-e)*r^t*P.card
  rowNonempty:∀x∈P,(F x).Nonempty
  rowLabels:∀x∈P,F x ⊆ oswStripLabels n
  incidence:∀x∈P,∀q∈F x,x∈oswGridStrip n v q
  slopeGrowth:∀x∈P,∀u:ℝ,∀w:ℝ,rwScale 2 n ≤ w → w ≤ 1 → 
    (((F x).filter (fun q=>|(rwScale 2 n*q.1)-u| ≤ w)).card:ℝ) ≤ 
      (rwScale 2 n)^(-e)*w^s*(F x).card

def oswStripWeakFailure {s t e:ℝ}{n:ℕ}(D:OSWStripConfig s t e n):Prop:=
  ((D.P.biUnion D.F).card:ℝ)<(rwScale 2 n)^(-2*s-e)

/-- Explicit numerical crosswalk for the complete actual
nonconcentrated-side data into the correct fixed-scale relative
point/tube-density conditions and strict weak-gain failure.
No assumed incidence theorem is used. -/
theorem oswDiscrete_to_weak_failure
    {s t e η κ K C:ℝ}(hs:0<s)(ht:0<t)(hK:0<K)(hC:0<C)(hκ:0<κ)(hη:0<η)
    (hE:5*η<e)(hLoss:6*η+14*η/(t-s)<e)(hst:s<t):
    ∃N:ℕ,∀n ≥ N,∀Q:Finset ℂ,∀v:Bool,∀F:ℂ → Finset (ℤ × ℤ),
      (↑Q:Set ℂ) ⊆ oswBox → 
      (rwScale 2 n)^η/(360*C*(rwScale 2 n)^t) ≤ (Q.card:ℝ) → 
      (∀x∈Q,∀y∈Q,x≠y → rwScale 2 n ≤ dist x y) → 
      (∀z:ℂ,∀r:ℝ,rwScale 2 n ≤ r → r ≤ 2 → 
        ((Q.filter (fun x=>x∈ball z r)).card:ℝ) ≤ 35*(r/rwScale 2 n)^t) → 
      (∀x∈Q,(rwScale 2 n)^(2*η) ≤ 4*(F x).card*(K*(3*rwScale 2 n)^s)∧
        F x ⊆ oswStripLabels n∧∀q∈F x,x∈oswGridStrip n v q) → 
      (∀x∈Q,∀u w:ℝ,rwScale 2 n ≤ w → 
        (((F x).filter (fun q=>|(rwScale 2 n*q.1)-u| ≤ w)).card:ℝ)*(rwScale 2 n)^(s+3*η) ≤ 
          7*(24/κ+1)*K*(8*w)^s) → 
      (((Q.biUnion F).card:ℝ)*((2/3:ℝ)*((rwScale 2 n)^(s+3*η))^2)) ≤ 
        7*(48/((rwScale 2 n)^(14*η/(t-s)))+1) → 
      ∃D:OSWStripConfig s t e n,oswStripWeakFailure D:=by
  let k:=14*η/(t-s)
  let L:ℝ:=7*(24/κ+1)
  let Dp:ℝ:=12600*C
  let Dt:ℝ:=4*K*3^s*L*K*8^s
  have hDp:0<Dp:=by dsimp[Dp];positivity
  have hDt:0<Dt:=by dsimp[Dt,L];positivity
  have hk:0<k:=div_pos (by positivity) (sub_pos.mpr hst)
  have he1:0<e-η:=by linarith
  have he2:0<e-5*η:=by linarith
  have he3:0<e-6*η-k:=by dsimp[k];linarith
  have h1:Tendsto (fun n:ℕ=>Dp*(rwScale 2 n)^(e-η)) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (oswScale_rpow_tendsto he1)
  have h2:Tendsto (fun n:ℕ=>Dt*(rwScale 2 n)^(e-5*η)) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (oswScale_rpow_tendsto he2)
  have h3:Tendsto (fun n:ℕ=>515*(rwScale 2 n)^(e-6*η-k)) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (oswScale_rpow_tendsto he3)
  obtain ⟨N,hN⟩:=eventually_atTop.mp ((h1.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and
    ((h2.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and
      (h3.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))))
  refine ⟨N,?_⟩
  intro n hn Q v F hBox hQ hSep hPG hRow hTG hUpper
  let δ:=rwScale 2 n
  have hδ:0<δ:=rwScale_pos (by norm_num) n
  have hδ1:δ ≤ 1:=by simpa only [rwScale_zero] using rwScale_decreasing (Nat.zero_le n)
  have hδt:0<δ^t:=Real.rpow_pos_of_pos hδ _
  have hδη:0<δ^η:=Real.rpow_pos_of_pos hδ _
  have hδs:0<δ^s:=Real.rpow_pos_of_pos hδ _
  have hR:0<δ^k:=Real.rpow_pos_of_pos hδ _
  have hR1:δ^k ≤ 1:=Real.rpow_le_one hδ.le hδ1 hk.le
  have hSmallP:Dp*δ^(e-η)<1:=(hN n hn).1
  have hSmallT:Dt*δ^(e-5*η)<1:=(hN n hn).2.1
  have hSmallU:515*δ^(e-6*η-k)<1:=(hN n hn).2.2
  have hQpos:0<(Q.card:ℝ):=(div_pos hδη (by positivity)).trans_le hQ
  have hQNE:Q.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hQpos)
  have hPE:∀z:ℂ,∀r:ℝ,δ ≤ r → r ≤ 1 → 
      ((Q.filter (fun x=>x∈ball z r)).card:ℝ) ≤ δ^(-e)*r^t*Q.card:=by
    intro z r hr hr1
    have hr0:0<r:=hδ.trans_le hr
    have H:=hPG z r hr (hr1.trans (by norm_num))
    rw [Real.div_rpow hr0.le hδ.le] at H
    have hLow:δ^η ≤ (Q.card:ℝ)*(360*C*δ^t):=(div_le_iff₀ (by positivity)).1 hQ
    have hAux:35/δ^t ≤ Dp*δ^(-η)*(Q.card:ℝ):=by
      have hEq:δ^(-η)=(δ^η)⁻¹:=Real.rpow_neg hδ.le _
      rw [hEq,←div_eq_mul_inv,div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hδt hδη).2
      dsimp[Dp]
      nlinarith only [hLow]
    have hCoef:Dp*δ^(-η) ≤ δ^(-e):=by
      have heq:δ^(-η)=δ^(-e)*δ^(e-η):=by rw [←Real.rpow_add hδ];congr 1;ring
      rw [heq]
      have hP:=mul_le_mul_of_nonneg_left hSmallP.le (Real.rpow_nonneg hδ.le (-e))
      nlinarith only [hP]
    have hBound:35/δ^t ≤ δ^(-e)*(Q.card:ℝ):=
      hAux.trans (mul_le_mul_of_nonneg_right hCoef hQpos.le)
    exact H.trans (by
      have HH:=mul_le_mul_of_nonneg_right hBound (Real.rpow_nonneg hr0.le t)
      convert HH using 1 <;> ring)
  have hRowNE:∀x∈Q,(F x).Nonempty:=by
    intro x hx
    have hh:0<δ^(2*η):=Real.rpow_pos_of_pos hδ _
    have H:= (hRow x hx).1
    by_contra! h
    rw [h,Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul] at H
    exact (not_le_of_gt hh) H
  have hTE:∀x∈Q,∀u w:ℝ,δ ≤ w → w ≤ 1 → 
      (((F x).filter (fun q=>|(δ*q.1)-u| ≤ w)).card:ℝ) ≤ δ^(-e)*w^s*(F x).card:=by
    intro x hx u w hw hw1
    let J:ℝ:=((F x).filter (fun q=>|(δ*q.1)-u| ≤ w)).card
    let M:ℝ:=(F x).card
    have hw0:0<w:=hδ.trans_le hw
    have hM0:0 ≤ M:=by positivity
    have hA:0<δ^(s+3*η):=Real.rpow_pos_of_pos hδ _
    have hLow:δ^(2*η) ≤ 4*M*(K*(3*δ)^s):=(hRow x hx).1
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hδ.le] at hLow
    have hUp:J*δ^(s+3*η) ≤ L*K*(8*w)^s:=hTG x hx u w hw
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hw0.le] at hUp
    have hAux:J ≤ Dt*δ^(-5*η)*w^s*M:=by
      have hPow:δ^(s+3*η)=δ^s*δ^(3*η):=Real.rpow_add hδ _ _
      have hPow2:δ^(2*η)*δ^(3*η)=δ^(5*η):=by rw [←Real.rpow_add hδ];congr 1;ring
      have hδ5:0<δ^(5*η):=Real.rpow_pos_of_pos hδ _
      rw [show -5*η=-(5*η) by ring,Real.rpow_neg hδ.le]
      have hEq:Dt*(δ^(5*η))⁻¹*w^s*M=Dt*w^s*M/δ^(5*η):=by ring
      rw [hEq]
      apply (le_div_iff₀ hδ5).2
      have hMul:=mul_le_mul_of_nonneg_right hUp (Real.rpow_nonneg hδ.le (2*η))
      have hMul2:=mul_le_mul_of_nonneg_left hLow (show 0 ≤ L*K*8^s*w^s by positivity)
      have H:J*δ^s*δ^(5*η) ≤ Dt*w^s*M*δ^s:=by
        rw [hPow] at hMul
        rw [←hPow2]
        dsimp[Dt]
        nlinarith only [hMul,hMul2]
      exact le_of_mul_le_mul_right (by linarith only [H]) hδs
    have hCoef:Dt*δ^(-5*η) ≤ δ^(-e):=by
      have heq:δ^(-5*η)=δ^(-e)*δ^(e-5*η):=by rw [←Real.rpow_add hδ];congr 1;ring
      rw [heq]
      have hP:=mul_le_mul_of_nonneg_left hSmallT.le (Real.rpow_nonneg hδ.le (-e))
      nlinarith only [hP]
    exact hAux.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (Real.rpow_nonneg hw0.le _)) hM0)
  refine ⟨⟨Q,v,F,hQNE,hBox,hSep,hPE,hRowNE,fun x hx=>(hRow x hx).2.1,fun x hx=>(hRow x hx).2.2,hTE⟩,?_⟩
  let M:ℝ:=(Q.biUnion F).card
  have hUp:M*((2/3:ℝ)*(δ^(s+3*η))^2) ≤ 7*(48/(δ^k)+1):=hUpper
  have hEq:(δ^(s+3*η))^2=δ^(2*s+6*η):=by rw [←Real.rpow_natCast,←Real.rpow_mul hδ.le];congr 1;ring
  rw [hEq] at hUp
  have hU:7*(48/(δ^k)+1) ≤ 343/(δ^k):=by apply (le_div_iff₀ hR).2;field_simp [hR.ne'];nlinarith only [hR1]
  have hU':M ≤ 515*δ^(-2*s-6*η-k):=by
    have hPos:0<δ^(2*s+6*η):=Real.rpow_pos_of_pos hδ _
    have hB:=mul_le_mul_of_nonneg_right (hUp.trans hU) hR.le
    have hU2:M*(δ^(2*s+6*η)*δ^k) ≤ 515:=by
      rw [div_mul_cancel₀ _ hR.ne'] at hB
      linarith only [hB]
    have heq:δ^(-2*s-6*η-k)=(δ^(2*s+6*η)*δ^k)⁻¹:=by
      rw [←Real.rpow_add hδ,←Real.rpow_neg hδ.le];congr 1;ring
    rw [heq,←div_eq_mul_inv]
    exact (le_div_iff₀ (mul_pos hPos hR)).2 hU2
  have heq:δ^(-2*s-6*η-k)=δ^(-2*s-e)*δ^(e-6*η-k):=by rw [←Real.rpow_add hδ];congr 1;ring
  have hLt:515*δ^(-2*s-6*η-k)<δ^(-2*s-e):=by
    rw [heq]
    have H:=mul_lt_mul_of_pos_left hSmallU (Real.rpow_pos_of_pos hδ (-2*s-e))
    nlinarith only [H]
  exact hU'.trans_lt hLt

end
end R532
