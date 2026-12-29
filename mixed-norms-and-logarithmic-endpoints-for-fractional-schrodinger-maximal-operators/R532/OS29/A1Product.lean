module
public import R532.OS29.A1Coarse

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3800000

/-- Actual Appendix A.1–A.6 reduction with explicit polynomial losses.
Every fine row, coarse point, selected tube and product incidence is
constructed from the original fine-grid family. -/
theorem actual_A1_product (n J:ℕ){s t K C:ℝ}
    (hs:0<s)(hs1:s<1)(hst:s<t)(ht2:t≤2)(hC:1≤C)
    (hK:64≤K)(hKbase:K≤(2:ℝ)^n)(hKindex:(6*n+1:ℝ)≤K)(hKC:8*(C+4)≤K)
    (hSmall:C*delta n≤1/2)(hJ:C+3≤J)(hJbox:(J:ℤ)≤gridBase n)(hJcount:(2*J+1:ℝ)≤K)
    (D:A1Input n s t K C):
    ∃P:RealProductConfig n s (t-s) (K^110), (P.tubes.card:ℝ)≤K^110*((delta n)^(-s))^2:=by
  obtain ⟨B⟩:=actual_A1_coarse n hs.le hs1.le hst.le ht2 hC hK hKbase hKindex hKC D
  let τ:=t-s
  let d:=delta n
  let v:=d^(-s)
  let z:=d^(-τ)
  let w:=d^(-t)
  let U:=D.U.image (coarseLabel n)
  let Q:=B.Q
  let R:=B.V
  let fine:=fun T=> (D.U.filter fun u=>coarseLabel n u=T).card
  let m:=v/K^5
  let M:=K^16*v
  let L:=m*Q.card
  let F:=K*v^4
  let E₀:=K^5*(8*(C+4)*d)^s*M*((n+1:ℝ)*K^6*2^s)*((Q.card:ℝ)^2)
  let G₀:=K^5*(8*(C+4)*d)^s*M*((n+1:ℝ)*K^6*2^(s+τ))*((Q.card:ℝ)^2)
  have hτ:0<τ:=sub_pos.mpr hst
  have hτ2:τ≤2:=by dsimp [τ]; linarith
  have hstτ:s+τ=t:=by dsimp [τ]; ring
  have hdp:=delta_pos n
  have hv:0<v:=Real.rpow_pos_of_pos hdp _
  have hz:0<z:=Real.rpow_pos_of_pos hdp _
  have hw:0<w:=Real.rpow_pos_of_pos hdp _
  have hKp:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hQp:0<(Q.card:ℝ):=by exact_mod_cast B.Q_pos.card_pos
  have hwz:w=v*z:=by dsimp [w,v,z,τ]; rw [←Real.rpow_add hdp]; congr 1; ring
  have hInv:d^s*v=1:=abs_rpow_inverse hdp
  have hds:d^s=1/v:=by apply (eq_div_iff hv.ne').2; simpa using hInv
  have hPow:(8*(C+4)*d)^s≤K*d^s:=by
    rw [Real.mul_rpow (by positivity) hdp.le]
    exact mul_le_mul_of_nonneg_right (loss_rpow_le hK1 (by linarith) hKC hs1.le) (by positivity)
  have hN:(n+1:ℝ)≤K:=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h2s:(2:ℝ)^s≤K:=loss_rpow_le hK1 (by norm_num) (by linarith) hs1.le
  have h2τ:(2:ℝ)^τ≤4:=by
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hτ2
    norm_num at h; exact h
  have h2st:(2:ℝ)^(s+τ)≤K:=by
    rw [hstτ]
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ht2
    norm_num at h
    linarith
  have hFine:∑T∈U,(fine T:ℝ)≤F:=by
    have hh:(∑T∈U,(fine T:ℝ))=(D.U.card:ℝ):=by dsimp [U,fine]; exact_mod_cast (Finset.card_eq_sum_card_image (coarseLabel n) D.U).symm
    rw [hh]; exact D.tube_count
  have hQbox:∀q∈Q,inBox n q:=by
    intro q hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (B.Q_sub hq)
    exact coarseLabel_box n (D.point_box p hp)
  obtain ⟨T₀,hT₀,hFib,hFineT,hEnergyT⟩:=actual_common_coarse_tube n hs.le hτ.le hstτ.le
    (loss_one_le hK1 5) (loss_pos hK1 6) (by linarith : 1≤C+4) (show 0<m by positivity) (show 0<M by positivity)
    (show 0<F by positivity) Q B.Q_pos U R fine hFine B.Q_nc
    (fun p hp q hq=>box_dist_le_one (hQbox p hp) (hQbox q hq))
    B.V_sub B.V_nc (fun p hp=>⟨B.V_lower p hp,B.V_upper p hp⟩) B.V_inc
  change L/(2*U.card)≤(fiber Q R T₀).card at hFib
  change (fine T₀:ℝ)≤16*F*E₀/L^2 at hFineT
  change (∑p∈fiber Q R T₀,∑q∈fiber Q R T₀,positiveWeight d τ (gridDist d p q))≤16*G₀*E₀/L^2 at hEnergyT
  have hE0:0≤E₀:=by dsimp [E₀,M]; positivity
  have hG0:0≤G₀:=by dsimp [G₀,M]; positivity
  have hE₀:E₀≤K^30*(Q.card:ℝ)^2:=by
    dsimp [E₀,M]
    calc
      _ ≤ K^5*(K*d^s)*(K^16*v)*(K*K^6*K)*((Q.card:ℝ)^2):=by gcongr
      _ = K^30*((Q.card:ℝ)^2)*(d^s*v):=by ring
      _ = _:=by rw [hInv,mul_one]
  have hG₀:G₀≤K^30*(Q.card:ℝ)^2:=by
    dsimp [G₀,M]
    calc
      _ ≤ K^5*(K*d^s)*(K^16*v)*(K*K^6*K)*((Q.card:ℝ)^2):=by gcongr
      _ = K^30*((Q.card:ℝ)^2)*(d^s*v):=by ring
      _ = _:=by rw [hInv,mul_one]
  have hUp:0<(U.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr ⟨T₀,hT₀⟩
  have hLlow:(v/K^5)*(w/K^3)≤L:=mul_le_mul_of_nonneg_left B.Q_lower (by positivity)
  have hUup:2*(U.card:ℝ)≤K^2*v^2:=by
    calc
      _ ≤ 2*(K*v^2):=mul_le_mul_of_nonneg_left D.tube_cover (by norm_num)
      _ ≤ K*(K*v^2):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _:=by ring
  let Q₁:=fiber Q R T₀
  have hQ₁lo:z/K^10≤Q₁.card:=by
    calc
      _ = ((v/K^5)*(w/K^3))/(K^2*v^2):=by rw [hwz]; field_simp <;> ring
      _ ≤ ((v/K^5)*(w/K^3))/(2*U.card):=div_le_div_of_nonneg_left (by positivity) (by positivity) hUup
      _ ≤ L/(2*U.card):=div_le_div_of_nonneg_right hLlow (by positivity)
      _ ≤ _:=hFib
  have hQ₁p:0<(Q₁.card:ℝ):=(by positivity : 0<z/K^10).trans_le hQ₁lo
  have hQ₁0:Q₁.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hQ₁p)
  have hfineT:(fine T₀:ℝ)≤K^42*v^2:=by
    calc
      _ ≤ 16*F*E₀/L^2:=hFineT
      _ ≤ 16*F*(K^30*(Q.card:ℝ)^2)/L^2:=by gcongr
      _ = 16*K^41*v^2:=by dsimp [F,L,m]; field_simp <;> ring
      _ ≤ K*(K^41*v^2):=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _:=by ring
  have henergyBound:∑p∈Q₁,∑q∈Q₁,positiveWeight d τ (gridDist d p q)≤K^73*z^2:=by
    calc
      _ ≤ 16*G₀*E₀/L^2:=hEnergyT
      _ ≤ 16*(K^30*(Q.card:ℝ)^2)*(K^30*(Q.card:ℝ)^2)/L^2:=by gcongr
      _ = 16*K^70*(Q.card:ℝ)^2/v^2:=by dsimp [L,m]; field_simp <;> ring
      _ ≤ 16*K^70*(K*w)^2/v^2:=by gcongr; exact B.Q_upper
      _ = 16*K^72*z^2:=by rw [hwz]; field_simp <;> ring
      _ ≤ K*(K^72*z^2):=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _:=by ring
  let e:=K^73*z^2/(Q₁.card:ℝ)
  have he:0≤e:=by positivity
  have heBound:e≤K^83*z:=by
    have hh: e≤K^73*z^2/(z/K^10):=div_le_div_of_nonneg_left (by positivity) (by positivity) hQ₁lo
    exact hh.trans_eq (by field_simp <;> ring)
  obtain ⟨Q₂,hQ₂sub,hQ₂half,hQ₂growth⟩:=energy_prune Q₁ hQ₁0 (gridDist d) hdp hτ.le he
    (henergyBound.trans_eq (by dsimp [e]; field_simp))
  have hQ₂lo:z/K^11≤Q₂.card:=by
    calc
      _ ≤ (z/K^10)/2:=by
        rw [div_div]
        exact div_le_div_of_nonneg_left hz.le (by positivity) (by rw [show K^11=K^10*K by ring]; gcongr; linarith)
      _ ≤ (Q₁.card:ℝ)/2:=by gcongr
      _ ≤ _:=hQ₂half
  have hQ₂p:0<(Q₂.card:ℝ):=(by positivity : 0<z/K^11).trans_le hQ₂lo
  have hQ₂0:Q₂.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hQ₂p)
  have hMem:∀q∈Q₁,q∈Q∧T₀∈R q:=by
    intro q hq
    simpa only [Q₁,fiber,Finset.mem_filter] using hq
  have hQ₂Q:Q₂⊆Q:=fun q hq=>(hMem q (hQ₂sub hq)).1
  have hQ₂V:∀q∈Q₂,T₀∈R q:=fun q hq=>(hMem q (hQ₂sub hq)).2
  have hQ₂nc:pointNC d τ (K^98) Q₂:=by
    intro u r hr
    let S:=Q₂.filter (fun q=>gridDist d u q≤r)
    have hrp:0<r:=hdp.trans_le hr
    by_cases hS:S.Nonempty
    · obtain ⟨p,hp⟩:=hS
      have hp':=Finset.mem_filter.mp hp
      have hsub:S⊆Q₂.filter (fun q=>gridDist d p q≤2*r):=by
        intro q hq
        have hq':=Finset.mem_filter.mp hq
        have h:=gridDist_triangle d p u q
        rw [gridDist_symm d p u] at h
        exact Finset.mem_filter.mpr ⟨hq'.1,by linarith [hp'.2,hq'.2]⟩
      have hC':(S.card:ℝ)≤2*e*(2*r)^τ:=(by exact_mod_cast Finset.card_le_card hsub : (S.card:ℝ)≤_).trans
        (hQ₂growth p hp'.1 (2*r) (by linarith))
      have hzQ:z≤K^11*Q₂.card:=by have h:=(div_le_iff₀ (show 0<K^11 by positivity)).1 hQ₂lo; linarith
      calc
        _ ≤ 2*e*(2*r)^τ:=hC'
        _ ≤ 2*(K^83*z)*(4*r^τ):=by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hrp.le]; gcongr
        _ ≤ 2*(K^83*(K^11*Q₂.card))*(4*r^τ):=by gcongr
        _ = (8*K^94)*r^τ*Q₂.card:=by ring
        _ ≤ _:=by
          have hh:8*K^94≤K^98:=calc
            _ ≤ K*K^94:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ ≤ _:=by rw [show K*K^94=K^95 by ring]; exact pow_growth hK1 (by omega)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
    · change (S.card:ℝ)≤_
      rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,Nat.cast_zero]; positivity
  have hQ₂inc:∀q∈Q₂,incidence d (C+4) q T₀∧|gridX d T₀|≤1:=
    fun q hq=>B.V_inc q (hQ₂Q hq) T₀ (hQ₂V q hq)
  have hT₀slope:|gridX d T₀|≤1:=by obtain ⟨q,hq⟩:=hQ₂0; exact (hQ₂inc q hq).2
  have hPsel:∀q∈Q₂,∃P'⊆pointFiber n D.P q,P'.Nonempty∧((pointFiber n D.P q).card:ℝ)/K^23≤P'.card∧
      ∀p∈P',v/K^21≤(((B.fineRows p).filter fun T=>coarseLabel n T=T₀).card:ℝ):=by
    intro q hq
    have hW:=B.V_rich q (hQ₂Q hq) T₀ (hQ₂V q hq)
    obtain ⟨P',hP'sub,hP'0,hP'l,hRich⟩:=actual_rich_fine_points n hs.le (loss_one_le hK1 2)
      (show 0<v/K^20 by positivity) (show 0<v^2 by positivity) (show (0:ℝ)<1 by norm_num)
      D.P q (B.Q_sub (hQ₂Q hq)) B.fineRows T₀
      (fun p hp=>(B.fine_good p hp).2.2.2.1)
      (fun p hp=>(B.fine_good p hp).2.2.1) (by simpa using hW)
    have hl:((pointFiber n D.P q).card:ℝ)/(2*K^22)≤P'.card:=by
      have hEq:((pointFiber n D.P q).card:ℝ)/(2*K^22)=
          v/K^20/1*((pointFiber n D.P q).card:ℝ)/(2*(K^2*delta n^s*v^2)):=by
        change _ = v/K^20/1*((pointFiber n D.P q).card:ℝ)/(2*(K^2*d^s*v^2))
        rw [hds]
        field_simp <;> ring
      rw [hEq]
      exact hP'l
    refine ⟨P',hP'sub,hP'0,?_,?_⟩
    · apply le_trans _ hl
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by
          rw [show K^23=K^22*K by ring]
          have h:=mul_le_mul_of_nonneg_left (show 2≤K by linarith) (show 0≤K^22 by positivity)
          linarith)
    · intro p hp
      apply le_trans _ (hRich p hp).1
      rw [div_div,mul_one]
      exact div_le_div_of_nonneg_left hv.le (by positivity)
        (by
          rw [show K^21=K^20*K by ring]
          exact mul_le_mul_of_nonneg_left (show 2≤K by linarith) (show 0≤K^20 by positivity))
  have hGood':∀q:GridPoint,∃P':Finset GridPoint,∀hq:q∈Q₂,
      P'⊆pointFiber n D.P q∧P'.Nonempty∧((pointFiber n D.P q).card:ℝ)/K^23≤P'.card∧
      ∀p∈P',v/K^21≤(((B.fineRows p).filter fun T=>coarseLabel n T=T₀).card:ℝ):=by
    intro q; by_cases hq:q∈Q₂
    · obtain ⟨P',hP',hP'0,hP'l,hR⟩:=hPsel q hq
      exact ⟨P',fun _=>⟨hP',hP'0,hP'l,hR⟩⟩
    · exact ⟨∅,fun hp=>False.elim (hq hp)⟩
  choose Good hGood using hGood'
  have hGoodP:∀q∈Q₂,∀p∈Good q,p∈D.P:=fun q hq p hp=>
    (Finset.mem_filter.mp ((hGood q hq).1 hp)).1
  have hEnergy:∀q∈Q₂,directionEnergy d s ((Good q).image (localLabel n)) T₀≤K^57*((Good q).card:ℝ)^2:=by
    intro q hq
    have hh:=directionEnergy_mono hdp s (P:=localPoints n D.P q) (Q:=(Good q).image (localLabel n)) (Finset.image_subset_image (hGood q hq).1) T₀
    have hcap:=B.V_energy q (hQ₂Q hq) T₀ (hQ₂V q hq)
    have hCard:((pointFiber n D.P q).card:ℝ)≤K^23*(Good q).card:=by
      have h:=(div_le_iff₀ (show 0<K^23 by positivity)).1 (hGood q hq).2.2.1
      linarith
    calc
      _ ≤ K^11*((pointFiber n D.P q).card:ℝ)^2:=hh.trans hcap
      _ ≤ K^11*(K^23*(Good q).card)^2:=by gcongr
      _ = _:=by ring
  have hKY:4*(K^98*(2+2*(C+4))^τ)≤K^110:=by
    have hh:1≤2+2*(C+4):=by linarith
    have hx:2+2*(C+4)≤K:=by linarith
    have hpow:(2+2*(C+4))^τ≤K^2:=by
      calc
        _ ≤ (2+2*(C+4))^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le hh hτ2
        _ ≤ _:=by rw [Real.rpow_two]; gcongr
    calc
      _ ≤ 4*(K^98*K^2):=by gcongr
      _ ≤ K*(K^98*K^2):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = K^101:=by ring
      _ ≤ _:=pow_growth hK1 (by omega)
  have hKX:4*max 1 (4*K^57*4^s)≤K^110:=by
    have h4:(4:ℝ)^s≤4:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) hs1.le
    have hMax: max 1 (4*K^57*4^s)≤16*K^57:=max_le (by nlinarith [loss_one_le hK1 57])
      (by nlinarith [mul_le_mul_of_nonneg_left h4 (show 0≤4*K^57 by positivity)])
    calc
      _ ≤ 4*(16*K^57):=mul_le_mul_of_nonneg_left hMax (by norm_num)
      _ ≤ K*K^57:=by nlinarith [mul_le_mul_of_nonneg_right hK (show 0≤K^57 by positivity)]
      _ = K^58:=by ring
      _ ≤ _:=pow_growth hK1 (by omega)
  obtain ⟨P,hPsub⟩:=real_product_from_common n J hs.le hτ.le (loss_one_le hK1 2) (loss_one_le hK1 98) (by linarith : 0≤C)
    (by linarith : 1≤C+4) (show 0<v/K^21 by positivity) (show 0<v^2 by positivity) (show 0≤K^57 by positivity)
    (loss_one_le hK1 110) hSmall hJ hJbox Q₂ hQ₂0 (fun q hq=>hQbox q (hQ₂Q hq)) T₀ hT₀slope hQ₂nc
    (fun q hq=>(hQ₂inc q hq).1) Good (fun q hq=>(hGood q hq).2.1)
    (fun q hq p hp=>⟨D.point_box p (hGoodP q hq p hp),(Finset.mem_filter.mp ((hGood q hq).1 hp)).2⟩)
    D.U B.fineRows (fun q hq p hp=>(B.fine_good p (hGoodP q hq p hp)).1.trans (D.row_sub p (hGoodP q hq p hp)))
    (fun q hq p hp=>(B.fine_good p (hGoodP q hq p hp)).2.2.2.1)
    (fun q hq p hp=>(B.fine_good p (hGoodP q hq p hp)).2.2.2.2)
    (fun q hq p hp=>(B.fine_good p (hGoodP q hq p hp)).2.2.1)
    (fun q hq p hp T hT=>(D.row_inc p (hGoodP q hq p hp) T ((B.fine_good p (hGoodP q hq p hp)).1 hT)).1)
    (fun q hq p hp=>(hGood q hq).2.2.2 p hp) hEnergy hKY hKX
    (div_le_div_of_nonneg_left hv.le (by positivity) (pow_growth hK1 (by omega)))
    (by change K^2*d^s*v^2≤K^110*v; rw [hds]; calc
      _ = K^2*v:=by field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_right (pow_growth hK1 (by omega)) hv.le)
    (by change K^2*d^s*v^2/(v/K^21)≤K^110; rw [hds]; calc
      _ = K^23:=by field_simp <;> ring
      _ ≤ _:=pow_growth hK1 (by omega))
  refine ⟨P,?_⟩
  calc
    _ ≤ ((rowExpansion n J (D.U.filter fun T=>coarseLabel n T=T₀)).card:ℝ):=by exact_mod_cast Finset.card_le_card hPsub
    _ ≤ (2*J+1:ℝ)*(fine T₀):=by exact_mod_cast rowExpansion_card n J (D.U.filter fun T=>coarseLabel n T=T₀)
    _ ≤ K*(K^42*v^2):=by gcongr
    _ = K^43*v^2:=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (pow_growth hK1 (by omega)) (by positivity)

end
end R532.OS29
