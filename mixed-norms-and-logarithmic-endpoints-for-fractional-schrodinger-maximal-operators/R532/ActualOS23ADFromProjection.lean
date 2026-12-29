module
public import R532.ActualOS23ParameterArithmetic

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- The actual RW AD branch interface, with the loss exponent before C₀.
This declaration is definitionally identical to RWADLocalGain. -/
def os23ADLocalGain (s γ ε C₀ c:ℝ)(N₀:ℕ):Prop:=
  ∀n ≥ N₀,∀t A C:ℝ,s  ≤  t→t ≤ 2-s→1 ≤ A→A ≤ (delta n)^(-γ)→
    C+2 ≤ C₀→∀M:ℕ,0 < M→∀D:NiceConfig n s A C M,
    (delta n)^(γ-t) ≤ (D.P.card:ℝ)→(D.P.card:ℝ) ≤ (delta n)^(-t)→
    rwADRegularParent D.P n t ((delta n)^(-γ))→
    c*(delta n)^(-(s+t)/2+ε) ≤ (D.U.card:ℝ)/M

def os23ADInput (s ε:ℝ):Prop:=
  ∃γ:ℝ,0 < γ∧∀C₀:ℕ,0 < C₀→∃c:ℝ,0 < c∧∃N₀:ℕ,os23ADLocalGain s γ ε C₀ c N₀

/-- OS23 Theorem 5.7, in its required compact middle-dimension range,
from the positive projection result of Corollary 4.9. All multiscale
combinatorics and constants are actual; the only unproved premise here
is the positive projection family, to be discharged by the independent
proof of that corollary. -/
theorem os23_AD_of_projection {s ε:ℝ}(hs:0 < s)(hs1:s < 1)(hε:0 < ε)
    (hProj:∀η > 0,os23PositivePointwise s η):os23ADInput s ε:=by
  let ε₀:=min ε (s/4)
  have hε₀:0 < ε₀:=lt_min hε (by positivity)
  have hεE:ε₀ ≤ ε:=min_le_left _ _
  have hεs : ε₀  ≤  s/4:=min_le_right _ _
  let η:=ε₀/8
  have hη:0 < η:=by positivity
  obtain ⟨e,he,hE⟩:=os23_uniform_signed hs hη (hProj (η/2) (by positivity))
  obtain ⟨ζ,hζ,hζe,hζε,l,hl,j,hjp,hjε,κ,hκ,hκ1,hκA,hκB,hκloss⟩:=os23_choose_parameters hε₀ he
  let γ:=κ/(j+2:ℝ)
  have hγ:0 < γ:=by positivity
  refine ⟨γ,hγ,?_⟩
  intro C₀ hC₀
  let Cmax:ℝ:=C₀+4*j+2
  let W:ℝ:=2*Cmax+1
  have hCmax:0 ≤ Cmax:=by dsimp [Cmax];positivity
  have hW:1 ≤ W:=by dsimp [W];linarith
  obtain ⟨N,hN⟩:=hE W hW
  let F:ℝ:=12*(j+2:ℝ)+4+3*(2*(C₀:ℝ)+1)+(2*Cmax+1)
  have hF:0 ≤ F:=by dsimp [F];positivity
  obtain ⟨N1,hN1⟩:=dyadic_poly_eventual hκ F hF 1
  let N₂:=max (j+1) (max N N1)
  refine ⟨1/(3:ℝ)^l,by positivity,(j+1)*N₂,?_⟩
  intro n hn t A C hst ht hA hAγ hC₀' M hM D hMass hUp hReg
  let m:=n/(j+1)
  let k:=n-m*j
  have hmN:N₂ ≤ m:=(Nat.le_div_iff_mul_le (by omega : 0 < j+1)).2 (by simpa [Nat.mul_comm] using hn)
  have hmj:j+1 ≤ m:=(le_max_left _ _).trans hmN
  have hm:0 < m:=by omega
  have hnEq:n=k+m*j:=by
    have hh: m*(j+1) ≤ n:=Nat.div_mul_le_self _ _
    dsimp [k];rw [Nat.mul_succ] at hh;omega
  have hmk:m ≤ k:=by
    have hh:m*(j+1) ≤ n:=Nat.div_mul_le_self _ _
    dsimp [k];rw [Nat.mul_succ] at hh;omega
  have hnUpper:n ≤ m*(j+2):=by
    have hr:n%(j+1)<j+1:=Nat.mod_lt _ (by omega)
    have he:=Nat.mod_add_div n (j+1)
    change n%(j+1)+(j+1)*m=n at he
    have hh:n%(j+1) ≤ m:=hr.le.trans hmj
    nlinarith
  have hnm:m ≤ n:=by omega
  have hC:0 ≤ C:=by
    obtain ⟨p,hp⟩:=D.P_pos
    obtain ⟨T,hT⟩:=Finset.card_pos.mp (by rw [D.row_card p hp];exact hM)
    have hh:0 ≤ C*delta n:=(abs_nonneg _).trans (D.row_inc p hp T hT).1
    exact nonneg_of_mul_nonneg_left hh (delta_pos n)
  let K:ℝ:=(delta m)^(-κ)
  let Λ:ℝ:=(delta m)^(-ζ)
  let R:ℝ:=(delta n)^(-γ)
  have hKp:0 < K:=Real.rpow_pos_of_pos (delta_pos m) _
  have hΛp:0 < Λ:=Real.rpow_pos_of_pos (delta_pos m) _
  have hR:0 < R:=Real.rpow_pos_of_pos (delta_pos n) _
  have hRk:R ≤ K:=by
    apply os23_delta_depth_compare
    have hh:(n:ℝ) ≤ (m:ℝ)*(j+2):=by exact_mod_cast hnUpper
    calc
      _  ≤  γ*((m:ℝ)*(j+2)):=mul_le_mul_of_nonneg_left hh hγ.le
      _ = _:=by dsimp [γ];field_simp
  have hΛ:1 ≤ Λ:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos m) (delta_le_one m) (by linarith)
  have hKbound:F*((m:ℝ)+3) ≤ K:=by
    simpa [K,pow_one] using hN1 m (by omega)
  have hK:4 ≤ K:=by
    have hm':0 ≤ (m:ℝ):=by positivity
    have hF4:4 ≤ F:=by dsimp [F];nlinarith
    nlinarith
  have hCk:2*Cmax+1 ≤ K:=by
    have hF':2*Cmax+1 ≤ F:=by dsimp [F];nlinarith
    exact hF'.trans (le_trans (le_mul_of_one_le_right hF (by linarith [Nat.cast_nonneg (α:=ℝ) m])) hKbound)
  have hRow:3*(2*C+1) ≤ K:=by
    have hF':3*(2*C+1) ≤ F:=by dsimp [F];nlinarith
    exact hF'.trans (le_trans (le_mul_of_one_le_right hF (by linarith [Nat.cast_nonneg (α:=ℝ) m])) hKbound)
  have hJ:(2*(6*n:ℕ)+1:ℝ) ≤ K:=by
    have hh:(n:ℝ) ≤ (m:ℝ)*(j+2):=by exact_mod_cast hnUpper
    have hF':12*(j+2:ℝ)+1 ≤ F:=by dsimp [F];nlinarith
    have h := mul_le_mul_of_nonneg_right hF' (show 0 ≤ (m:ℝ)+3 by positivity)
    push_cast
    linarith [h,hKbound]
  have hKbase:K ≤ (2:ℝ)^n:=(delta_inv_pow_le_base m hκ1).trans (pow_le_pow_right₀ (by norm_num) hnm)
  have hMbound:(M:ℝ) ≤ (2:ℝ)^(2*n):=by
    calc
      _  ≤  3*(2*C+1)/delta n:=nice_row_absolute hC D
      _  ≤  (2:ℝ)^n/delta n:=div_le_div_of_nonneg_right (hRow.trans hKbase) (delta_pos n).le
      _ = _:=by rw [div_eq_mul_inv,←Real.rpow_neg_one,delta_inv_base,←pow_add];congr 1;omega
  let D₀:=D.restrictUsed
  have hU:D₀.U.card ≤ 2^(6*n):=by
    have hMnat:M ≤ 2^(2*n):=by exact_mod_cast hMbound
    calc
      _  ≤  (2^n:ℕ)^2*M:=nice_used_card D
      _  ≤  (2^n:ℕ)^2*2^(2*n):=Nat.mul_le_mul_left _ hMnat
      _ = 2^(4*n):=by rw [←pow_mul,←pow_add];congr 1;omega
      _  ≤  _:=pow_le_pow_right₀ (by decide) (by omega)
  have hP:D₀.P.card ≤ 2^(6*n):=(gridBox_card n D.P D.P_box).trans
    (by rw [←pow_mul];exact pow_le_pow_right₀ (by decide) (by omega))
  have hMass':(delta n)^(-t)/R ≤ D.P.card:=by
    have heq:(delta n)^(-t)/R=(delta n)^(γ-t):=by
      dsimp [R];rw [←Real.rpow_sub (delta_pos n)];congr 1;ring
    exact heq.symm ▸ hMass
  have hReg':regularCover n t R D.P:=os23_regular_rwAD.mpr hReg
  have hAabs:K^(4+12*j+21)*Λ ≤ (delta m)^(-e):=by
    dsimp [K,Λ];rw [delta_rpow_nat_pow,←Real.rpow_add (delta_pos m)]
    exact Real.rpow_le_rpow_of_exponent_ge (delta_pos m) (delta_le_one m) (by linarith)
  have hMassAbs:K^(3+11*j+37)*Λ ≤ (delta m)^(-e):=by
    dsimp [K,Λ];rw [delta_rpow_nat_pow,←Real.rpow_add (delta_pos m)]
    exact Real.rpow_le_rpow_of_exponent_ge (delta_pos m) (delta_le_one m) (by linarith)
  have hRegAbs:R ≤ (delta m)^(-e):=hRk.trans
    (Real.rpow_le_rpow_of_exponent_ge (delta_pos m) (delta_le_one m) (by
      have hka:κ ≤ κ*((4+12*j+21:ℕ):ℝ):=le_mul_of_one_le_right hκ.le (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j])
      linarith))
  let σ:ℝ:=(t-s)/2+η
  let v:ℝ:=t-σ
  have hv:v ≤ 1:=by dsimp [v,σ];linarith
  have hGrow:(delta m)^(-(t-σ)) ≤ Λ^l:=by
    dsimp [Λ];rw [delta_rpow_nat_pow]
    exact Real.rpow_le_rpow_of_exponent_ge (delta_pos m) (delta_le_one m) (by dsimp [v] at hv;linarith)
  have hAt:=hN m (by omega) t ⟨hst,ht⟩
  let D₁:=D₀.castDepth hnEq
  have hD₁P:D₁.P=D.P:=by rw [NiceConfig.castDepth_P];rfl
  have hD₁U:D₁.U=D₀.U:=NiceConfig.castDepth_U D₀ hnEq
  have hReg₁:regularCover (k+m*j) t R D₁.P:=by rwa [hD₁P,←hnEq]
  have hMass₁:(delta (k+m*j))^(-t)/R ≤ D₁.P.card:=by rwa [hD₁P,←hnEq]
  have hU₁:D₁.U.card ≤ 2^(6*n):=by rwa [hD₁U]
  have hP₁:D₁.P.card ≤ 2^(6*n):=by rwa [hD₁P]
  have hCmax':C+4*j+2 ≤ Cmax:=by dsimp [Cmax];linarith
  have hBound:=os23_fixed_ratio hmk hs.le hs1.le hR hRk hK hJ hΛ hGrow hAt hRegAbs hAabs hMassAbs hCk
    (by dsimp [W];linarith) hA (hAγ.trans hRk) hC hCmax' hM D₁ hReg₁ hMass₁ hU₁ hP₁
  have hBound':(1/(3:ℝ)^l)*(delta m)^(-(v*(j:ℝ)-(l:ℝ)-κ*((3+11*j+77+18*l)*j+3:ℕ)-2*ζ*j)) ≤ (D₀.U.card:ℝ)/M:=by
    rw [←os23_block_arithmetic m j l v κ ζ]
    simpa [hD₁U,v,K,Λ] using hBound
  have hMono:(D₀.U.card:ℝ)/M ≤ (D.U.card:ℝ)/M:=div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card D.used_subset) (by positivity)
  let u:ℝ:=(s+t)/2-ε₀
  have hu:0 ≤ u:=by dsimp [u];linarith
  have hu1:u ≤ 1:=by dsimp [u];linarith
  have hFinalExp:u*(j+2:ℝ) ≤ v*j-l-κ*((3+11*j+77+18*l)*j+3:ℕ)-2*ζ*j:=by
    have hDiff:v-u=ε₀-η:=by dsimp [v,u,σ];ring
    have hjnon:0 ≤ (j:ℝ):=by positivity
    have hmul:=mul_le_mul_of_nonneg_right hζε hjnon
    have hh:=mul_le_mul_of_nonneg_right (show ε₀*7/8 ≤ v-u by dsimp [η] at hDiff;linarith) hjnon
    nlinarith
  have hCompare:(delta n)^(-u) ≤ (delta m)^(-(v*(j:ℝ)-(l:ℝ)-κ*((3+11*j+77+18*l)*j+3:ℕ)-2*ζ*j)):=by
    apply os23_delta_depth_compare
    calc
      _  ≤  u*((m:ℝ)*(j+2)):=mul_le_mul_of_nonneg_left (by exact_mod_cast hnUpper) hu
      _ = (u*(j+2))*(m:ℝ):=by ring
      _  ≤  _:=mul_le_mul_of_nonneg_right hFinalExp (by positivity)
  calc
    _  ≤  (1/(3:ℝ)^l)*(delta n)^(-u):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by dsimp [u];linarith)) (by positivity)
    _  ≤  _:= (mul_le_mul_of_nonneg_left hCompare (by positivity)).trans (hBound'.trans hMono)

end
end R532.OS29
