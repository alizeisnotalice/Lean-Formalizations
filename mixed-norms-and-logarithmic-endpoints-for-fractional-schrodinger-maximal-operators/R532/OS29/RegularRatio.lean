module
public import R532.OS29.RegularFailure
public import R532.OS29.A1Eventual

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

def A1Conclusion (s t C:ℝ):Prop:=
    ∃η:ℝ,0<η∧η≤1∧∃N:ℕ,∀n≥N,IsEmpty (A1Input n s t ((delta n)^(-η)) C)

def RegularRatioConclusion (s t C:ℝ):Prop:=
    ∃a:ℝ,0<a∧a≤1∧∃N:ℕ,∀n≥N,∀M:ℕ,0<M→
      ∀D:NiceConfig (n+n) s ((delta n)^(-a)) C M,
      pointNC (delta (n+n)) t ((delta n)^(-a)) D.P→
      ((D.P.image (coarseLabel n)).card:ℝ)≤(delta n)^(-a)*(delta n)^(-t)→
      (delta n)^(-a)*(delta (n+n))^(-s)<(D.U.card:ℝ)/M

/-- §6.2 with the normalized tube ratio needed by §7, using only
the precise already-established A.1 conclusion as an input. -/
theorem actual_regular_ratio_of_A1 {s t C:ℝ}(hs:0<s)(hs1:s<1)(hst:s<t)(ht2:t≤2)
    (hC:1≤C)(hA1:A1Conclusion s t C):RegularRatioConclusion s t C:=by
  obtain ⟨η,hη,hη1,N,hN⟩:=hA1
  let γ:=(t-s)/4
  have hγ:0<γ:=by dsimp [γ]; linarith
  have hγ1:γ≤1:=by dsimp [γ]; linarith
  let a:=η*γ/100
  have ha:0<a:=by dsimp [a]; positivity
  have ha1:a≤1:=by dsimp [a]; nlinarith
  let B:=64+12+8*(C+4)+3*(2*(C+4)+1)+(2*(C+4)+1)*(16*(C+4)+1)
  have hB:0≤B:=by dsimp [B]; positivity
  obtain ⟨N',hN'⟩:=dyadic_poly_eventual ha B hB 1
  refine ⟨a,ha,ha1,max N N',?_⟩
  intro n hn M hM D hP hCover
  by_contra h
  let K:=(delta n)^(-a)
  have hd:=delta_pos n
  have hK1:1≤K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd (delta_le_one n) (by linarith)
  have hBound:=hN' n ((le_max_right _ _).trans hn)
  change B*((n:ℝ)+3)^1≤K at hBound
  rw [pow_one] at hBound
  have hn0:0≤(n:ℝ):=by positivity
  have hB64:64≤B:=by dsimp [B]; nlinarith [sq_nonneg C]
  have hBK:B≤K:=by nlinarith
  have hK64:64≤K:=hB64.trans hBK
  have hKn:(12*n+1:ℝ)≤K:=by
    have h: (12:ℝ)*((n:ℝ)+3)≤B*((n:ℝ)+3):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hKC:8*(C+4)≤K:=by dsimp [B] at hBK; nlinarith [sq_nonneg C]
  have hKabs:3*(2*(C+4)+1)≤K:=by dsimp [B] at hBK; nlinarith [sq_nonneg C]
  have hKabs2:(2*(C+4)+1)*(16*(C+4)+1)≤K^2:=by
    have hh:(2*(C+4)+1)*(16*(C+4)+1)≤K:=by dsimp [B] at hBK; linarith
    exact hh.trans (by nlinarith)
  have hKbase:K≤(2:ℝ)^n:=delta_inv_pow_le_base n ha1
  have hl:K^(100/γ)≤(delta n)^(-η):=by
    dsimp [K,a]
    rw [←Real.rpow_mul hd.le]
    have he:-(η*γ/100)*(100/γ) = -η:=by field_simp [hγ.ne']
    rw [he]
  obtain ⟨E⟩:=actual_regular_ratio_failure hs hs1 hst ht2 hK64 hKn hKbase hC hKC hKabs hKabs2 hl hM D hP hCover (le_of_not_gt h)
  exact (hN n ((le_max_left _ _).trans hn)).false E

/-- Enlarge the row-nonconcentration constant without changing any
actual point, tube or incidence. -/
def NiceConfig.enlarge {n M:ℕ}{s A C K:ℝ}(D:NiceConfig n s A C M)(h:A≤K):NiceConfig n s K C M:=
  {P:=D.P,U:=D.U,rows:=D.rows,P_pos:=D.P_pos,P_box:=D.P_box,row_sub:=D.row_sub,row_card:=D.row_card,
    row_nc:=fun p hp=>slopeNC_enlarge (delta_pos n) h (D.row_nc p hp),row_inc:=D.row_inc}

/-- Transfer in the dimension exponent while retaining the actual
point set and midpoint count. The exact error is |t-u| in both scales. -/
theorem pointNC_change_exponent {d t u B ε:ℝ}(hd:0<d)(hd1:d≤1)(ht:0≤t)(hu:0≤u)
    (hB:0≤B)(hε:0≤ε)(hdim:|t-u|≤ε){P:Finset GridPoint}(hP:pointNC d t B P):
    pointNC d u (max 1 B*d^(-ε)) P:=by
  intro p r hr
  have hrp:0<r:=hd.trans_le hr
  by_cases hr1:r≤1
  · have htu:u+(-ε)≤t:=by have h:=neg_le_of_abs_le hdim; linarith
    have h1:r^t≤r^(u+(-ε)):=Real.rpow_le_rpow_of_exponent_ge hrp hr1 htu
    rw [Real.rpow_add hrp] at h1
    have h2:r^(-ε)≤d^(-ε):=Real.rpow_le_rpow_of_nonpos hd hr (by linarith)
    calc
      _ ≤ B*r^t*P.card:=hP p r hr
      _ ≤ max 1 B*(r^u*r^(-ε))*P.card:=by gcongr; exact le_max_right _ _
      _ ≤ _:=by
        rw [show max 1 B*d^(-ε)*r^u= max 1 B*(r^u*d^(-ε)) by ring]
        gcongr
  · have h1:1≤r:=le_of_not_ge hr1
    have h2:1≤r^u:=Real.one_le_rpow h1 hu
    have h3:1≤d^(-ε):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
    have h4:1≤max 1 B*d^(-ε)*r^u:=by
      calc
        (1:ℝ)=1*1*1:=by ring
        _ ≤ _:=by gcongr; exact le_max_left _ _
    calc
      _ ≤ (P.card:ℝ):=by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right h4 (show 0≤(P.card:ℝ) by positivity)

end
end R532.OS29
