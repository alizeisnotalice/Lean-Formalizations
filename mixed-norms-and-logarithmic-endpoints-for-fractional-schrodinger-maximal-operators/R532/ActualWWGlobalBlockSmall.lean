module
public import R532.ActualWWGlobalBlockCounts

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4200000

theorem wwGlobal_parent_window_count {n:ℕ}{C:ℝ}(hC:0 ≤  C)(p:GridPoint)(Q:Finset TubeLabel)
    (hNear:∀q ∈ Q,incidence (delta n) C p q)(a r:ℝ)(hr:0 ≤  r)(hr':r ≤ 2*delta n):
    ((Q.filter (fun q=>|gridX (delta n) q-a| ≤  r)).card:ℝ) ≤ 5*(2*C+1):=by
  let V:=Q.filter (fun q=>|gridX (delta n) q-a| ≤  r)
  let J:=V.image Prod.fst
  have hJ:∀i ∈ J,|delta n*(i:ℝ)-a| ≤  r:=by
    intro i hi
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hT).2
  have hCount:=integer_interval_count (delta n) (delta_pos _) a r hr J hJ
  have hJ5:(J.card:ℝ) ≤ 5:=hCount.trans (by
    have H:2*r/delta n ≤ 4:=(div_le_iff₀ (delta_pos _)).mpr (by linarith)
    linarith)
  have hV:(V.card:ℝ) ≤ (2*C+1)*J.card:=by
    rw [Finset.card_eq_sum_card_image Prod.fst V,Nat.cast_sum]
    calc
      _ ≤ ∑i ∈ J,(2*C+1):=Finset.sum_le_sum (fun i _=>tube_intercept_count (delta_pos _) hC p i V (fun T hT=>hNear T (Finset.mem_filter.mp hT).1))
      _=_:=by simp [mul_comm];ring
  exact hV.trans ((mul_le_mul_of_nonneg_left hJ5 (by linarith)).trans_eq (by ring))

/-- For radii below the original parent side, at most five horizontal
parent columns, each with bounded intercept multiplicity, occur.
This is the additional sub-parent gamma needed in the original (3.94). -/
theorem wwGlobal_nested_window_small {n j:ℕ}{C A θ:ℝ}(hC:0 ≤  C)(hA:0 ≤  A)(p:GridPoint)
    (Q:Finset TubeLabel)(W:TubeLabel → Finset TubeLabel)
    (hNear:∀q ∈ Q,incidence (delta n) C p q)
    (hP:∀q ∈ Q,∀v ∈ W q,coarseLabel j v=q)
    (hLocal:∀q ∈ Q,∀a r:ℝ,delta (n+j) ≤  r → r ≤  delta n → 
      (((W q).filter (fun v=>|gridX (delta (n+j)) v-a| ≤  r)).card:ℝ) ≤  A*(r/delta n)^θ)
    (a r:ℝ)(hr:delta (n+j) ≤  r)(hr':r ≤  delta n):
    (((Q.biUnion W).filter (fun v=>|gridX (delta (n+j)) v-a| ≤  r)).card:ℝ) ≤ 
      5*(2*C+1)*A*(r/delta n)^θ:=by
  let Q':=Q.filter (fun q=>|gridX (delta n) q-a| ≤  r+delta n)
  have hSub:=wwGlobal_nested_window (n:=n) Q W hP a r
  have hQcard:(Q'.card:ℝ) ≤ 5*(2*C+1):=
    wwGlobal_parent_window_count hC p Q hNear a (r+delta n) (by linarith [delta_pos (n+j),delta_pos n]) (by linarith)
  have hCount:(((Q.biUnion W).filter (fun v=>|gridX (delta (n+j)) v-a| ≤  r)).card:ℝ) ≤ 
    (Q'.card:ℝ)*(A*(r/delta n)^θ):=by
    calc
      _ ≤ ((Q'.biUnion (fun q=>(W q).filter (fun v=>|gridX (delta (n+j)) v-a| ≤  r))).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
      _ ≤ ∑q ∈ Q',(((W q).filter (fun v=>|gridX (delta (n+j)) v-a| ≤  r)).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑q ∈ Q',A*(r/delta n)^θ:=Finset.sum_le_sum (fun q hq=>hLocal q (Finset.mem_filter.mp hq).1 a r hr hr')
      _=_:=by simp
  exact hCount.trans ((mul_le_mul_of_nonneg_right hQcard (mul_nonneg hA (Real.rpow_nonneg (div_nonneg ((delta_pos (n+j)).le.trans hr) (delta_pos n).le) _))).trans_eq (by ring))

/-- Exact exponent split used by the hereditary repair. The fine
reference row density from the original uniform profile handles
the case s≥β; when s<β, the α-ratio itself handles the difference. -/
theorem wwGlobal_caseC_small_gamma {α h s β Γ:ℝ}
    (hα:0<α)(hαh:α ≤  h)(hh: h ≤ 1)(hs:0 ≤  s)(hβ:0 ≤  β)
    (hΓ:1 ≤ Γ)(hΓfine:α^(β-s) ≤ Γ):
    h^(min s β) ≤  h^β*α^(s-β)*Γ:=by
  have hh0:0<h:=hα.trans_le hαh
  by_cases H:s ≤  β
  · rw [min_eq_left H]
    have hR:h^(s-β) ≤  α^(s-β):=Real.rpow_le_rpow_of_nonpos hα hαh (by linarith)
    calc
      _=h^β*h^(s-β):=by rw [←Real.rpow_add hh0];congr 1;ring
      _ ≤  h^β*α^(s-β):=mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hh0.le _)
      _ ≤ _:=le_mul_of_one_le_right (by positivity) hΓ
  · rw [min_eq_right (le_of_not_ge H)]
    have H':1 ≤  α^(s-β)*Γ:=by
      calc
        _=α^(s-β)*α^(β-s):=by rw [←Real.rpow_add hα,show s-β+(β-s)=0 by ring,Real.rpow_zero]
        _ ≤ _:=mul_le_mul_of_nonneg_left hΓfine (Real.rpow_nonneg hα.le _)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hh0.le _) H'

end
end R532.OS29
