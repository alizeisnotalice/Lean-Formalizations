module
public import R532.OS29.NiceRatio

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual midpoint refinement, with retained point mass and both
relative nonconcentration bounds. All rows are the original refined tubes. -/
structure RegularRefinement {n M:ℕ}{s t K C:ℝ}(D:NiceConfig (n+n) s K C M) where
  restricted : NiceConfig (n+n) s K C M
  restrict_U : restricted.U=D.U
  restrict_rows : restricted.rows=D.rows
  decomposition : ScaleDecomposition (n:=n) (m:=n) (K:=K) restricted
  point_sub : decomposition.fineP⊆D.P
  point_mass : (D.P.card:ℝ)≤K^11*decomposition.fineP.card
  coarse_nc : pointNC (delta n) t (K^8) decomposition.coarse.Q
  local_nc : ∀q∈decomposition.coarse.Q,∀hq:q∈decomposition.coarse.Q,
    pointNC (delta n) t (K^9) (decomposition.locals q hq).Local.P

theorem actual_regular_refinement {n M:ℕ}{s t K C:ℝ}
    (hs:0≤s)(hs1:s≤1)(ht:0≤t)(ht2:t≤2)(hK:64≤K)
    (hKn:(12*n+1:ℝ)≤K)(hC:0≤C)(hM:0<M)
    (D:NiceConfig (n+n) s K C M)(hU:D.U.card≤2^(6*n))
    (hP:pointNC (delta (n+n)) t K D.P)
    (hCover:((D.P.image (coarseLabel n)).card:ℝ)≤K*(delta n)^(-t)):
    Nonempty (RegularRefinement (t:=t) D):=by
  let d:=delta n
  have hd:=delta_pos n
  have hK1:1≤K:=by linarith
  have hKp:0<K:=by linarith
  obtain ⟨Q,hQsub,hQ0,hQlb,hQnc,hFib⟩:=actual_coarse_heavy_points n ht hK1 D.P D.P_pos
    (by simpa [two_mul] using hP) (by simpa [two_mul] using D.P_box) hCover
  let P:=D.P.filter (fun p=>coarseLabel n p∈Q)
  have hsub:P⊆D.P:=Finset.filter_subset _ _
  have hImg:P.image (coarseLabel n)=Q:=by
    ext q
    constructor
    · intro hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq; exact (Finset.mem_filter.mp hp).2
    · intro hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hQsub hq)
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hq⟩,rfl⟩
  have hP0:P.Nonempty:=by rw [←hImg] at hQ0; exact Finset.Nonempty.of_image hQ0
  let E:NiceConfig (n+n) s K C M:=
    ⟨P,D.U,D.rows,hP0,fun p hp=>D.P_box p (hsub hp),fun p hp=>D.row_sub p (hsub hp),
      fun p hp=>D.row_card p (hsub hp),fun p hp=>D.row_nc p (hsub hp),fun p hp=>D.row_inc p (hsub hp)⟩
  have hPcard:E.P.card≤2^(6*n):=by
    have h:=gridBox_card (n+n) E.P E.P_box
    calc
      _ ≤ (2^(n+n):ℕ)^2:=h
      _ = 2^(4*n):=by rw [←pow_mul]; congr 1; omega
      _ ≤ _:=pow_le_pow_right₀ (by decide) (by omega)
  obtain ⟨F⟩:=actual_OS29_Prop52 n n (6*n) M (K:=K) hs hs1 hK1 hC (by linarith)
    (by push_cast; linarith) hM E hPcard hU
  have hQ' : F.coarse.Q⊆Q:=by simpa only [E,hImg] using F.coarse.Q_sub
  have hQmass:(Q.card:ℝ)≤K^3*F.coarse.Q.card:=by simpa only [E,hImg] using F.coarse.Q_mass
  have h3:(3:ℝ)^t≤9:=by
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) ht2
    norm_num at h; exact h
  have h2:(2:ℝ)^t≤4:=by
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ht2
    norm_num at h; exact h
  have hQnc':pointNC d t (K^5) Q:=pointNC_enlarge hd (by
    calc
      _ ≤ 36*K^3:=by nlinarith [mul_le_mul_of_nonneg_left h3 (show 0≤4*K^3 by positivity)]
      _ ≤ K^2*K^3:=mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _:=by ring) hQnc
  have hQnew:pointNC d t (K^8) F.coarse.Q:=by
    have h:=pointNC_subset hQ' (show 0≤K^5 by positivity) (fun r hr=>hd.le.trans hr) hQmass hQnc'
    convert h using 1 <;> ring
  have hFiberEq:∀q∈Q,pointFiber n E.P q=pointFiber n D.P q:=by
    intro q hq; ext p; simp only [pointFiber,E,P,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hq⟩,h.2⟩⟩
  have hLocal : ∀q∈F.coarse.Q,∀hq:q∈F.coarse.Q,
      pointNC d t (K^9) (F.locals q hq).Local.P:=by
    intro q hq hq'
    let L:=F.locals q hq'
    have hLsub:L.P⊆pointFiber n D.P q:=by
      rw [←hFiberEq q (hQ' hq)]
      exact L.P_sub.trans (F.coarse.Good_sub q hq)
    have hsub':L.Local.P⊆localPoints n D.P q:=by rw [L.local_points]; exact Finset.image_subset_image hLsub
    have hcard:L.Local.P.card=L.P.card:=by
      rw [L.local_points]
      apply Finset.card_image_of_injOn
      intro p hp p' hp' he
      exact localLabel_injective ((Finset.mem_filter.mp (hLsub hp)).2.trans (Finset.mem_filter.mp (hLsub hp')).2.symm) he
    have hmass:((localPoints n D.P q).card:ℝ)≤K^5*L.Local.P.card:=by
      rw [pointFiber_local_card,hcard,←hFiberEq q (hQ' hq)]
      exact L.P_mass
    have hNC:pointNC d t (K^4) (localPoints n D.P q):=pointNC_enlarge hd (by
      calc
        _ ≤ 8*K^2:=by nlinarith [mul_le_mul_of_nonneg_left h2 (show 0≤2*K^2 by positivity)]
        _ ≤ K^2*K^2:=mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _:=by ring) (hFib q (hQ' hq)).2.2
    have h:=pointNC_subset hsub' (show 0≤K^4 by positivity) (fun r hr=>hd.le.trans hr) hmass hNC
    convert h using 1 <;> ring
  have hMass: (D.P.card:ℝ)≤K^11*F.fineP.card:=by
    have hQlb':d^(-t)/(2*K^4)≤F.coarse.Q.card:=by
      apply (div_le_iff₀ (by positivity)).2
      have h: d^(-t)≤(2*K)*Q.card:=(div_le_iff₀ (by positivity)).mp hQlb |> fun h=>by simpa [mul_comm] using h
      calc
        _ ≤ (2*K)*Q.card:=h
        _ ≤ (2*K)*(K^3*F.coarse.Q.card):=mul_le_mul_of_nonneg_left hQmass (by positivity)
        _ = _:=by ring
    have hEach:∀q∈F.coarse.Q,d^t*D.P.card/(2*K^6)≤(pointFiber n F.fineP q).card:=by
      intro q hq
      rw [F.fiber_exact q hq hq]
      apply (div_le_iff₀ (by positivity)).2
      have hh: d^t*D.P.card≤(2*K)*(pointFiber n D.P q).card:=by
        have h:=(div_le_iff₀ (by positivity : 0<2*K)).mp (hFib q (hQ' hq)).1
        simpa [mul_comm] using h
      have hMassLocal:((pointFiber n D.P q).card:ℝ)≤K^5*(F.locals q hq).P.card:=by
        rw [←hFiberEq q (hQ' hq)]
        exact (F.locals q hq).P_mass
      calc
        _ ≤ (2*K)*(pointFiber n D.P q).card:=hh
        _ ≤ (2*K)*(K^5*(F.locals q hq).P.card):=mul_le_mul_of_nonneg_left hMassLocal (by positivity)
        _ = _:=by ring
    have hSum:(F.coarse.Q.card:ℝ)*(d^t*D.P.card/(2*K^6))≤F.fineP.card:=by
      calc
        _ = ∑q∈F.coarse.Q,d^t*D.P.card/(2*K^6):=by simp [nsmul_eq_mul]
        _ ≤ ∑q∈F.coarse.Q,((pointFiber n F.fineP q).card:ℝ):=Finset.sum_le_sum hEach
        _ = _:=by simpa only [F.fine_img] using pointFiber_card_sum n F.fineP
    have hLow:(D.P.card:ℝ)/(4*K^10)≤F.fineP.card:=by
      calc
        _ = (d^(-t)/(2*K^4))*(d^t*D.P.card/(2*K^6)):=by
          have hi:=abs_rpow_inverse hd (s:=t)
          field_simp [hKp.ne']; nlinarith
        _ ≤ (F.coarse.Q.card:ℝ)*(d^t*D.P.card/(2*K^6)):=mul_le_mul_of_nonneg_right hQlb' (by positivity)
        _ ≤ _:=hSum
    have h: (D.P.card:ℝ)≤(F.fineP.card:ℝ)*(4*K^10):=(div_le_iff₀ (by positivity)).mp hLow
    calc
      _ ≤ (F.fineP.card:ℝ)*(4*K^10):=h
      _ ≤ (F.fineP.card:ℝ)*(K*K^10):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = _:=by ring
  exact ⟨⟨E,rfl,rfl,F,F.fine_sub.trans hsub,hMass,hQnew,hLocal⟩⟩

end
end R532.OS29
