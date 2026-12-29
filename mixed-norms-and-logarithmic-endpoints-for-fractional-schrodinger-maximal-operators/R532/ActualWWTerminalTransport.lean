module
public import R532.ActualWWUniformTerminal
public import R532.ActualWWInternalInduction

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Exact mass retention changes the incidence quantity by at most
the square of the loss: both the point and row count are retained
in the same selected frame. -/
theorem ww_actual_mass_quantity {d t Γ M P m p L:ℝ}
    (hd:0 < d)(hΓ:0 < Γ)(hM:0 ≤ M)(hP:0 ≤ P)(hm:0 ≤ m)(hp:0 ≤ p)(hL:1 ≤ L)
    (hSub:m ≤ M)(hPsub:p ≤ P)(hMass:M*P ≤ L*m*p):
    wwIncidenceQuantity d t Γ M P ≤ L^2*wwIncidenceQuantity d t Γ m p:=by
  by_cases h:P=0
  · unfold wwIncidenceQuantity
    rw[h,mul_zero]
    positivity
  have HP:0<P:=lt_of_le_of_ne hP (Ne.symm h)
  have hM':M ≤ L*m := by
    apply (mul_le_mul_iff_of_pos_right HP).mp
    exact hMass.trans (mul_le_mul_of_nonneg_left hPsub (by positivity))
  unfold wwIncidenceQuantity
  have hRad:0 ≤ d^t/Γ:=div_nonneg (Real.rpow_nonneg hd.le _) hΓ.le
  have hS:Real.sqrt (M^3*d^t/Γ)*P = Real.sqrt M*(M*P)*Real.sqrt (d^t/Γ):=by
    rw[show M^3*d^t/Γ=M^2*(M*(d^t/Γ)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hM,Real.sqrt_mul hM]
    ring
  have hs:Real.sqrt (m^3*d^t/Γ)*p = Real.sqrt m*(m*p)*Real.sqrt (d^t/Γ):=by
    rw[show m^3*d^t/Γ=m^2*(m*(d^t/Γ)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm,Real.sqrt_mul hm]
    ring
  rw[hS,hs]
  have hR:Real.sqrt M ≤ L*Real.sqrt m:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw[Real.sq_sqrt hM,mul_pow,Real.sq_sqrt hm]
    exact hM'.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (zero_le_one.trans hL)]) hm)
  have hMass':M*P ≤ L*(m*p):=hMass.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hR hMass'
    (mul_nonneg hM hP) (by positivity)) (Real.sqrt_nonneg _)).trans_eq (by ring)

theorem ww_actual_uniform_terminal_config {w N M:ℕ}{s A C u A₀:ℝ}
    {D:NiceConfig (w*N) s A C M}(H:WWUniformGridShade D){b:ℕ}(hb:b≤N)
    (hu:0≤u)(hA:1≤A₀)
    (hLocal:∀p∈H.P,∀q∈wwNodeSet (2^w) (H.S p) (N-b),
      let R:=(H.S p).filter (fun i=>i/(2^w)^(N-b)=q)
      (R.card:ℝ)=(delta (w*(N-b)))^(-u) ∧
      ∀a r:ℝ,delta (w*N) ≤ r → r ≤ delta (w*b) →
        ((R.filter (fun i:ℕ=>|delta (w*N)*(i:ℝ)-a|≤r)).card:ℝ) ≤ A₀*(r/delta (w*b))^u*R.card):
    ∃E:NiceConfig (w*N) u (5*A₀*(delta (w*b))^(-u)) C (wwLeafProduct H.g N),
      E.P=H.P ∧ E.U⊆D.U ∧ ∀p∈E.P,E.rows p⊆D.rows p:=by
  have hRows:∀p∈H.P,H.rows p⊆D.rows p:=by
    intro p hp T hT
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
    exact H.F_mem p hp i hi
  let E:NiceConfig (w*N) u (5*A₀*(delta (w*b))^(-u)) C (wwLeafProduct H.g N):=
    {P:=H.P,U:=H.P.biUnion H.rows,rows:=H.rows,P_pos:=H.P_pos,
     P_box:=fun p hp=>D.P_box p (H.P_sub hp),
     row_card:=fun p hp=>H.row_card hp,row_sub:=fun p hp T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hT⟩,
     row_inc:=fun p hp T hT=>D.row_inc p (H.P_sub hp) T (hRows p hp hT),
     row_nc:=by
       intro p hp
       apply ww_actual_uniform_terminal_row H hb hu hA (Real.rpow_nonneg (delta_pos _).le _) hp (hLocal p hp)
       obtain ⟨i,hi⟩:=H.S_pos p hp
       have hq:i/(2^w)^(N-b)∈wwNodeSet (2^w) (H.S p) (N-b):=Finset.mem_image_of_mem _ hi
       rw[←(hLocal p hp _ hq).1]
       exact_mod_cast Finset.card_filter_le _ _}
  refine ⟨E,rfl,?_,hRows⟩
  intro T hT
  obtain ⟨p,hp,hT'⟩:=Finset.mem_biUnion.mp hT
  exact D.row_sub p (H.P_sub hp) (hRows p hp hT')

end
end R532.OS29
