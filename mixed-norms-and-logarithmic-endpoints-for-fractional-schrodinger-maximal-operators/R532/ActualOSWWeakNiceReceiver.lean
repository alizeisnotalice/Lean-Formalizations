module
public import R532.ActualOSWNiceConfig
public import R532.ActualOSWNearFull
public import R532.OS29.RegularRatio

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4000000

/-- Explicit normalized ratio weak-gain interface (fixed incidence
tolerance 8). This is discharged by the separate actual §7 proof. -/
def OS29WeakRatioConclusion (s t:ℝ):Prop:=
    ∃a:ℝ,0 < a ∧ a ≤ 1 ∧ ∃N:ℕ,∀n ≥ N,∀M:ℕ,0 < M → 
      ∀D:NiceConfig n s ((delta n)^(-a)) 8 M,
      pointNC (delta n) t ((delta n)^(-a)) D.P → 
      (delta n)^(-s-a)<(D.U.card:ℝ)/M

/-- Only the actual weak ratio theorem is used. The measured
counterexample produces a real physical nice configuration with
finer resolution, exact row cardinal, and actual tube union, and its
small relative error is absorbed strictly by the gain. -/
theorem osw_weak_of_nice_ratio {s t:ℝ} (hs:0 < s) (hs1:s < 1) (ht:0 ≤ t) (ht2:t ≤ 2)
    (hRatio:OS29WeakRatioConclusion s t):R532.OSWWeakConclusion s t:=by
  obtain ⟨a,ha,ha1,N,hN⟩:=hRatio
  let e:=a/4
  have he:0 < e:=by positivity
  have he1:e ≤ 1:=by dsimp[e];linarith
  obtain ⟨N₁,hN₁⟩:=dyadic_poly_eventual (show 0 < a-e by dsimp[e];linarith)
    512 (by norm_num) 1
  obtain ⟨N₂,hN₂⟩:=dyadic_poly_eventual (show 0 < a-2*e by dsimp[e];linarith)
    32 (by norm_num) 0
  refine ⟨e,he,he1,max N (max N₁ N₂),?_⟩
  intro n hn D hFail
  let d:=delta n
  let d':=delta (n+3)
  have hd:=delta_pos n
  have hd':=delta_pos (n+3)
  have hd1:=delta_le_one n
  have hd'1:=delta_le_one (n+3)
  have hdd:d' ≤ d:=by dsimp[d',d];rw [oswNiceChart_delta];linarith
  have hBig:512*((n:ℝ)+3) ≤ d^(-(a-e)):=by simpa using hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hBig2:32 ≤ d^(-(a-2*e)):=by simpa using hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hPow:d^(-a) ≤ d'^(-a):=Real.rpow_le_rpow_of_nonpos hd' hdd (by linarith)
  have hDens:256*d^(-e)*(2*(n:ℝ)+6) ≤ d'^(-a):=by
    have H := mul_le_mul_of_nonneg_right hBig (Real.rpow_nonneg hd.le (-e))
    rw [←Real.rpow_add hd,show -(a-e)+ -e= -a by ring] at H
    exact (by linear_combination H : 256*d^(-e)*(2*(n:ℝ)+6) ≤ d^(-a)).trans hPow
  have hRow:16*d^(-e) ≤ d'^(-a):=by
    have H:16*d^(-e) ≤ 256*d^(-e)*(2*(n:ℝ)+6):=by
      have h:16≤256*(2*(n:ℝ)+6):=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd.le (-e))).trans_eq (by ring)
    exact H.trans hDens
  obtain ⟨M,hM,E,hP,hU⟩:=oswNiceChart_configuration hs.le hs1.le ht ht2 he.le D
  let E':=E.enlarge hRow
  have hP':pointNC d' t (d'^(-a)) E'.P:=pointNC_enlarge hd' hDens hP
  have H:=hN (n+3) (by have h:=le_max_left N (max N₁ N₂);omega) M hM E' hP'
  change d'^(-s-a)<(E.U.card:ℝ)/M at H
  obtain ⟨x,hx⟩:=E.P_pos
  have hRow0:(E.rows x).Nonempty:=Finset.card_pos.mp (by rw [E.row_card x hx];exact hM)
  have hMlo:d'^(-s)/(16*d^(-e)) ≤ (M:ℝ):=by
    have H:=slopeNC_card_lower hd' (by positivity : 0 < 16*d^(-e)) hRow0 (E.row_nc x hx)
    rwa [E.row_card x hx] at H
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  have hUactual:d'^(-2*s-a)/(16*d^(-e))<(E.U.card:ℝ):=by
    have h1:= (le_div_iff₀ hMp).1 H.le
    have h2:= (lt_div_iff₀ hMp).1 H
    calc
      _ = d'^(-s-a)*(d'^(-s)/(16*d^(-e))):=by
        rw [show -2*s-a=(-s-a)+(-s) by ring,Real.rpow_add hd']
        ring
      _ ≤ d'^(-s-a)*M:=mul_le_mul_of_nonneg_left hMlo (Real.rpow_nonneg hd'.le _)
      _ < _:=h2
  have hUlo:d^(-2*s-e) ≤ d'^(-2*s-a)/(16*d^(-e)):=by
    have hA:d^(-2*s-a) ≤ d'^(-2*s-a):=
      Real.rpow_le_rpow_of_nonpos hd' hdd (by linarith)
    apply (le_div_iff₀ (by positivity : 0 < 16*d^(-e))).2
    have h16:16 ≤ d^(-(a-2*e)):=by linarith
    have H:=mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hd.le (-2*s-2*e))
    rw [←Real.rpow_add hd] at H
    have H': d^(-2*s-e)*(16*d^(-e)) ≤ d^(-2*s-a):=by
      rw [show d^(-2*s-e)*(16*d^(-e))=16*(d^(-2*s-e)*d^(-e)) by ring,←Real.rpow_add hd]
      convert H using 2 <;> ring
    exact H'.trans hA
  have hF:((D.P.biUnion D.F).card:ℝ)<d^(-2*s-e):=by
    simpa only [R532.oswStripWeakFailure,←rwMulti_delta_rw] using hFail
  exact (not_lt_of_ge ((hUlo.trans hUactual.le).trans hU)) hF

end
end R532.OS29
