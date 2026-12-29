module
public import R532.OS29.ScaleProduct

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem nice_row_absolute {n M:ℕ}{s A C:ℝ}(hC:0≤C)(D:NiceConfig n s A C M):
    (M:ℝ)≤3*(2*C+1)/delta n:=by
  let d:=delta n
  have hd:=delta_pos n
  obtain ⟨p,hp⟩:=D.P_pos
  let S:=D.rows p
  have hS:∀T∈S,incidence d C p T∧|gridX d T|≤1:=D.row_inc p hp
  have hslopes:((S.image Prod.fst).card:ℝ)≤2/d+1:=by
    simpa using integer_interval_count d hd 0 1 (by norm_num)
      (S.image Prod.fst) (fun x hx=>by obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hx; simpa [gridX] using (hS T hT).2)
  calc
    _ = (S.card:ℝ):=by dsimp [S]; rw [D.row_card p hp]
    _ ≤ (2*C+1)*((S.image Prod.fst).card:ℝ):=tube_card_from_slopes hd hC p S (fun T hT=>(hS T hT).1)
    _ ≤ (2*C+1)*(2/d+1):=mul_le_mul_of_nonneg_left hslopes (by positivity)
    _ ≤ (2*C+1)*(3/d):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h:d≤1:=delta_le_one n
      apply (le_div_iff₀ hd).2
      change (2/d+1)*d≤3
      have hd' : d ≠ 0 := hd.ne'
      have heq : (2/d+1)*d=2+d := by field_simp [hd'] <;> ring
      rw [heq]
      linarith
    _ = _:=by ring

/-- Classical incidence ratio at a single scale, with explicit powers
of the loss parameter. -/
theorem nice_ratio_basic {n M:ℕ}{s t A B C K:ℝ}{i j:ℕ}
    (hs:0≤s)(hs1:s≤1)(hst:s≤t)(hA:1≤A)(hB:0≤B)(hC:1≤C)(hK:1≤K)(hM:0<M)
    (hAi:A≤K^i)(hBj:B≤K^j)(hKC:8*C≤K)(hKn:(n+1:ℝ)≤K)(hK2:2≤K)
    (D:NiceConfig n s A C M)(hP:pointNC (delta n) t B D.P):
    (delta n)^(-s)/K^(i+j+3)≤(D.U.card:ℝ)/M:=by
  let d:=delta n
  let v:=d^(-s)
  have hd:=delta_pos n
  have hv:0<v:=Real.rpow_pos_of_pos hd _
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  have hKp:0<K:=by linarith
  have hh:=actual_A5 n hs hst hA hB hC hMp.le hMp.le D.P D.P_pos D.U D.rows hP
    (fun p hp q hq=>box_dist_le_one (D.P_box p hp) (D.P_box q hq)) D.row_sub D.row_nc
    (fun p hp=>by rw [D.row_card p hp]; exact ⟨le_rfl,le_rfl⟩) D.row_inc
  have hCoef: A*(8*C*d)^s*((n+1:ℝ)*B*2^s)≤K^(i+j+3)*d^s:=by
    rw [Real.mul_rpow (by positivity : 0≤8*C) hd.le]
    have hCpow:(8*C)^s≤K:=loss_rpow_le hK (by linarith) hKC hs1
    have h2:(2:ℝ)^s≤K:=loss_rpow_le hK (by norm_num) hK2 hs1
    calc
      _ ≤ K^i*(K*d^s)*(K*K^j*K):=by gcongr
      _ = K^(i+j+3)*d^s:=by rw [pow_add,pow_add]; ring
  have h1: (M:ℝ)^2≤(D.U.card:ℝ)*(K^(i+j+3)*d^s)*M:=by
    calc
      _ ≤ (D.U.card:ℝ)*(A*(8*C*d)^s*M*((n+1:ℝ)*B*2^s)):=hh
      _ = (D.U.card:ℝ)*(A*(8*C*d)^s*((n+1:ℝ)*B*2^s))*M:=by ring
      _ ≤ _:=by gcongr
  have h2:(M:ℝ)≤(D.U.card:ℝ)*(K^(i+j+3)*d^s):=by
    apply (mul_le_mul_iff_left₀ hMp).mp
    simpa [pow_two] using h1
  have hInv:=abs_rpow_inverse hd (s:=s)
  apply (le_div_iff₀ hMp).2
  have h:0<K^(i+j+3)*d^s:=by positivity
  apply (mul_le_mul_iff_left₀ h).mp
  calc
    _ = (M:ℝ):=by field_simp; rw [mul_comm (d^s)] at hInv; nlinarith
    _ ≤ _:=h2

/-- If a nice configuration has a small normalized tube ratio,
the actual large-multiplicity estimate controls its row cardinality.
γ=(t-s)/4 is the genuine improvement of the elementary method. -/
theorem nice_row_bound_from_ratio {n M:ℕ}{s t A B C K b:ℝ}{i j:ℕ}
    (hs:0≤s)(hs1:s≤1)(hst:s<t)(ht2:t≤2)(hA:1≤A)(hB:0≤B)(hC:1≤C)
    (hK:4≤K)(hM:0<M)(hb:0≤b)
    (hAi:A≤K^i)(hBj:B≤K^j)(hKC:8*C≤K)(hKabs:3*(2*C+1)≤K)
    (hKabs2:(2*C+1)*(16*C+1)≤K^2)
    (hKn:(n+1:ℝ)≤K)(hKbase:K≤(2:ℝ)^n)
    (D:NiceConfig n s A C M)(hP:pointNC (delta n) t B D.P)
    (hRatio:(D.U.card:ℝ)/M≤K^b*(delta n)^(-s)):
    (M:ℝ)≤K^((b+i+j+4)/((t-s)/4))*(delta n)^(-s):=by
  let d:=delta n
  let v:=d^(-s)
  let x:=M*d^s
  let γ:=(t-s)/4
  have hd:=delta_pos n
  have hv:0<v:=Real.rpow_pos_of_pos hd _
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  have hKp:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hγ:0<γ:=by dsimp [γ]; linarith
  have hx:0<x:=by dsimp [x]; positivity
  have hInv:d^s*v=1:=abs_rpow_inverse hd
  have he:(M:ℝ)=x*v:=by dsimp only [x]; rw [mul_assoc,hInv,mul_one]
  have hExp:0≤(b+i+j+4:ℝ)/γ:=by positivity
  by_cases hSmall:x≤1
  · rw [he]
    exact mul_le_mul_of_nonneg_right (hSmall.trans (Real.one_le_rpow hK1 hExp)) hv.le
  · have hx1:1≤x:=(lt_of_not_ge hSmall).le
    have hMbound:=nice_row_absolute (by linarith) D
    have hMbound':(M:ℝ)≤K/d:=hMbound.trans (div_le_div_of_nonneg_right hKabs hd.le)
    have hds:d^s≤1:=Real.rpow_le_one hd.le (delta_le_one n) hs
    have hxup:x≤d^(-2:ℝ):=by
      calc
        _ ≤ (M:ℝ)*1:=mul_le_mul_of_nonneg_left hds hMp.le
        _ ≤ K/d:=by simpa using hMbound'
        _ ≤ (2:ℝ)^n/d:=div_le_div_of_nonneg_right hKbase hd.le
        _ = _:=by rw [←delta_inv_base n,div_eq_mul_inv,←Real.rpow_neg_one d,←Real.rpow_add hd]; congr 1; ring
    have hGain:=actual_A5_multiplicity_gain n hs hst.le ht2 hA hB hC hMp hMp.le hx1 hxup D.P D.P_pos D.U D.rows hP
      (fun p hp q hq=>box_dist_le_one (D.P_box p hp) (D.P_box q hq)) D.row_sub D.row_nc
      (fun p hp=>by rw [D.row_card p hp]; exact ⟨le_rfl,le_rfl⟩) D.row_inc
    have hCpow:(8*C)^s≤K:=loss_rpow_le hK1 (by linarith) hKC hs1
    have h2pow:(2:ℝ)^((s+t)/2)≤K:=by
      have hh:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show (s+t)/2≤2 by linarith)
      norm_num at hh; linarith
    have hCoef: A*(8*C)^s*((n+1:ℝ)*B*2^((s+t)/2))+(2*C+1)*(16*C+1)≤K^(i+j+4):=by
      have h1:A*(8*C)^s*((n+1:ℝ)*B*2^((s+t)/2))≤K^(i+j+3):=by
        calc
          _ ≤ K^i*K*(K*K^j*K):=by gcongr
          _ = _:=by rw [pow_add,pow_add]; ring
      calc
        _ ≤ K^(i+j+3)+K^2:=add_le_add h1 hKabs2
        _ ≤ 2*K^(i+j+3):=by
          have hh:K^2≤K^(i+j+3):=pow_growth hK1 (by omega)
          linarith
        _ ≤ K*K^(i+j+3):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _:=by rw [show i+j+4=(i+j+3)+1 by omega,pow_add]; ring
    have h1:(M:ℝ)^2*x^γ≤(D.U.card:ℝ)*K^(i+j+4)*x:=hGain.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoef (by positivity)) hx.le)
    have h2:x^γ≤((D.U.card:ℝ)/M)*K^(i+j+4)*d^s:=by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hMp)).mp
      calc
        _ ≤ (D.U.card:ℝ)*K^(i+j+4)*x:=by simpa [mul_comm] using h1
        _ = _:=by dsimp [x]; field_simp
    have h3:x^γ≤K^(b+i+j+4:ℝ):=by
      calc
        _ ≤ (K^b*v)*K^(i+j+4:ℕ)*d^s:=h2.trans (by gcongr)
        _ = _:=by
          rw [←Real.rpow_natCast]
          have hcast:((i+j+4:ℕ):ℝ)=(i:ℝ)+(j:ℝ)+4:=by push_cast; ring
          rw [hcast,show K^b*v*K^((i:ℝ)+(j:ℝ)+4)*d^s=(K^b*K^((i:ℝ)+(j:ℝ)+4))*(d^s*v) by ring,hInv,mul_one,←Real.rpow_add hKp]
          congr 1; ring
    have h4:x≤K^((b+i+j+4:ℝ)/γ):=by
      have hh:=Real.rpow_le_rpow (Real.rpow_pos_of_pos hx _).le h3 (by positivity : 0≤γ⁻¹)
      rw [←Real.rpow_mul hx.le, mul_inv_cancel₀ hγ.ne',Real.rpow_one,←Real.rpow_mul hKp.le] at hh
      simpa [div_eq_mul_inv] using hh
    rw [he]
    exact mul_le_mul_of_nonneg_right h4 hv.le

end
end R532.OS29
