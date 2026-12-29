module
public import R532.ActualWWGlobalCFJLZLocalConfig
public import R532.ActualWWGlobalTransport

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- The precise uniform grid input needed here, at an absolute
two-ends threshold equal to the mesh. This is a direct specialization
of WWGridIncidenceAt; no physical CFJLZ conclusion is assumed. -/
def WWCFJLZGridGain (t γ e c:ℝ):Prop:=
  ∀n:ℕ,∀Γ:ℝ,1 ≤ Γ → ∀M:ℕ,0<M → ∀D:NiceConfig n 0 1 6 M,
    (∀q:GridPoint,∀r:ℝ,delta n ≤ r → ((D.P.filter (fun p=>gridDist (delta n) q p ≤ r)).card:ℝ) ≤ 140*(r/delta n)^t) →
    (∀p ∈ D.P,∀a r:ℝ,delta n ≤ r → ((wwGlobalHorizontalWindow (delta n) (D.rows p) a r).card:ℝ) ≤ Γ*(r/delta n)^(min t (2-t))) →
    (∀p ∈ D.P,∀a r:ℝ,delta n ≤ r → ((wwGlobalHorizontalWindow (delta n) (D.rows p) a r).card:ℝ) ≤ 4160*r^γ*(D.rows p).card) →
    c*(delta n)^e*wwGlobalQuantity (delta n) t Γ M D.P.card ≤ D.U.card

theorem wwCFJLZ_local_transfer {d h R t γ Γ u M N Nc J K:ℝ}
    (hd:0<d)(hh:0<h)(hR:0<R)(hScale:8*R*h=d)(ht:0<t)(ht2:t<2)
    (hΓ:0<Γ)(hu:0<u)(hM:0 ≤ M)(hN:0 ≤ N)(hNc:0 ≤ Nc)(hJ:0 ≤ J)(hK:1 ≤ K)
    (hMR:u*R^γ/130 ≤ M)
    (hNR:N ≤ (J+1)*(23040*K*R^(-t))*Nc):
    wwGlobalQuantity d t Γ u N ≤ ((10^9:ℝ)*(J+1)*K*R^(-(t+3*γ)/2))*wwGlobalQuantity h t Γ M Nc:=by
  let L:=130*R^(-γ)
  let P:=(J+1)*(23040*K*R^(-t))
  let Z:=(10^9:ℝ)*(J+1)*K*R^(-(t+3*γ)/2)
  have hL:0 ≤ L:=by unfold L;positivity
  have hP:0 ≤ P:=by unfold P;positivity [show 0 ≤ K by linarith]
  have hZ:0 ≤ Z:=by unfold Z;positivity [show 0 ≤ K by linarith]
  have hMR':u ≤ L*M:=by
    unfold L
    rw [Real.rpow_neg hR.le]
    have H:=mul_le_mul_of_nonneg_right hMR (show 0 ≤ 130*(R^γ)⁻¹ by positivity)
    convert H using 1
    · field_simp [(Real.rpow_pos_of_pos hR γ).ne'] <;> ring
    · ring
  apply wwGlobal_quantity_transfer hd hh hΓ hΓ hu.le hM hN hNc hL hP (by norm_num:0 ≤ (1:ℝ)) hZ hMR' hNR (by simp)
  have hE:d/h=8*R:=by rw [←hScale];field_simp [hh.ne']
  rw [hE,Real.mul_rpow (by norm_num) hR.le]
  have h8:(8:ℝ)^t ≤ 64:=(Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2.le).trans_eq (by rw [Real.rpow_two];norm_num)
  have hPower:(R^(-γ))^3*(R^(-t))^2*R^t=(R^(-(t+3*γ)/2))^2:=by
    rw [←Real.rpow_mul_natCast hR.le,←Real.rpow_mul_natCast hR.le,←Real.rpow_mul_natCast hR.le,
      ←Real.rpow_add hR,←Real.rpow_add hR]
    congr 1;push_cast;ring
  calc
    _ ≤ L^3*P^2*1*(64*R^t):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hR.le _)) (by positivity)
    _ = (130^3*23040^2*64:ℝ)*(J+1)^2*K^2*((R^(-γ))^3*(R^(-t))^2*R^t):=by unfold L P;ring
    _ ≤ (10^9:ℝ)^2*(J+1)^2*K^2*((R^(-γ))^3*(R^(-t))^2*R^t):=by
      gcongr <;> norm_num
    _= Z^2:=by unfold Z;rw [hPower];ring

theorem wwCFJLZ_local_gain (n m J:ℕ)(Q:TubeLabel)(P U:Finset GridPoint){t γ Γ u K e c:ℝ}
    (ht:0<t)(ht2:t<2)(hγ:0 ≤ γ)(hγ1:γ ≤ 1)(hΓ:1 ≤ Γ)(hu:0<u)(hK:1 ≤ K)
    (he:0 ≤ e)(he1:e ≤ 1)(hc:0<c)(hWW:WWCFJLZGridGain t γ e c)
    (hQ:|gridX (delta n) Q| ≤ 1)(hSmall:4*delta m ≤ 1)(hP:P.Nonempty)
    (hBox:∀p ∈ P,inBox (n+m) p)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (n+m) ≤ r → ((P.filter (fun p=>gridDist (delta (n+m)) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta (n+m))^t)
    (R:WWCFJLZLocalRows n m J (min t (2-t)) γ Γ 260 (u*(delta n)^γ/65) Q P U):
    c*(delta (n+m))^e*wwGlobalQuantity (delta (n+m)) t Γ u P.card ≤
       ((8*10^9:ℝ)*(J+1)*K*(delta n)^(-(t+3*γ)/2))*(tubeFiber m U Q).card:=by
  have hβ:0 ≤ min t (2-t):=le_min ht.le (by linarith)
  have hX:0<u*(delta n)^γ/65:=by positivity [delta_pos n]
  obtain ⟨M,hM,hMX,D,hMass,hKT',hAbs,hRel,hU⟩:=wwCFJLZ_local_config n m J Q P U ht ht2 hβ hγ hγ1
    (by linarith:0 ≤ Γ) (by norm_num:0 ≤ (260:ℝ)) hX hK hQ hSmall hP hBox hKT R
  have hRec:=hWW (m+3) Γ hΓ M hM D hKT' hAbs (fun p hp a r hr=>by
    have H:=hRel p hp a r hr
    norm_num at H ⊢;exact H)
  have hScale:8*delta n*delta (m+3)=delta (n+m):=by simpa using wwGlobal_chart_scale n m 0 (Nat.zero_le m)
  have H:=wwCFJLZ_local_transfer (γ:=γ) (delta_pos (n+m)) (delta_pos (m+3)) (delta_pos n) hScale ht ht2
    (by linarith:0<Γ) hu (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) P.card) (Nat.cast_nonneg (α:=ℝ) D.P.card)
    (Nat.cast_nonneg (α:=ℝ) J) hK (by linarith only [hMX]) hMass
  have hn0:0 < delta n:=delta_pos _
  have hm0:0 < delta (m+3):=delta_pos _
  have hd:(delta (n+m))^e ≤ 8*(delta (m+3))^e:=by
    rw [←hScale,Real.mul_rpow (by positivity [hn0]) hm0.le]
    have h8:(8*delta n)^e ≤ 8:=by
      calc
        _ ≤ (8:ℝ)^e:=Real.rpow_le_rpow (by positivity [hn0]) (by linarith [delta_le_one n]) he
        _ ≤ _ :=(Real.rpow_le_rpow_of_exponent_le (by norm_num) he1).trans_eq (Real.rpow_one _)
    exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hm0.le _)
  let Z:=(10^9:ℝ)*(J+1)*K*(delta n)^(-(t+3*γ)/2)
  have hZ:0 ≤ Z:=by unfold Z;positivity [show 0 ≤ K by linarith,hn0]
  have H':wwGlobalQuantity (delta (n+m)) t Γ u P.card ≤ Z*wwGlobalQuantity (delta (m+3)) t Γ M D.P.card:=H
  calc
    _ ≤ (c*(8*(delta (m+3))^e))*(Z*wwGlobalQuantity (delta (m+3)) t Γ M D.P.card):=
      mul_le_mul (mul_le_mul_of_nonneg_left hd hc.le) H' (wwGlobalQuantity_nonneg (Nat.cast_nonneg _)) (by positivity [hm0])
    _ = 8*Z*(c*(delta (m+3))^e*wwGlobalQuantity (delta (m+3)) t Γ M D.P.card):=by ring
    _ ≤ 8*Z*(D.U.card:ℝ):=mul_le_mul_of_nonneg_left hRec (by positivity)
    _ ≤ 8*Z*((tubeFiber m U Q).card:ℝ):=mul_le_mul_of_nonneg_left (by exact_mod_cast hU) (by positivity)
    _ = _:=by unfold Z;ring

end
end R532.OS29
