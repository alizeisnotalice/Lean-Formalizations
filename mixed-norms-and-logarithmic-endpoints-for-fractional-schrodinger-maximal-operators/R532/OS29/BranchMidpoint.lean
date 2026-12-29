module
public import R532.OS29.BranchSchedule

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem branch_local_ancestor_count {w m c d j:ℕ}(hw:0 < w)(hcj:c ≤ j)(hjd:j ≤ d)(hd:d ≤ m)
    {P:Finset GridPoint}(hP:P.Nonempty)(hU:∀j ≤ m,branchUniformAt P (w*j))
    {q:GridPoint}(hq:q∈branchNodes w m P c):
    (((branchLocal w m P c d q).image (coarseLabel (w*(d-j)))).card:ℝ)=
      (R532.rwBranchCount (2^w) m P j:ℝ)/(R532.rwBranchCount (2^w) m P c:ℝ):=by
  let L:=branchLocal w m P c d q
  let Q:=L.image (coarseLabel (w*(d-j)))
  have hU':∀j ≤ m,R532.rwUniformAt P ((2^w)^(m-j)):=fun j hj=>branch_uniform_peer (hU (m-j) (by omega))
  have hCard:=R532.rwBranchLocalNodes_card (by positivity : 0 < (2^w:ℕ)) (hcj.trans hjd) hd hP hU' hq
  change (L.card:ℝ)=(R532.rwBranchCount (2^w) m P d:ℝ)/(R532.rwBranchCount (2^w) m P c:ℝ) at hCard
  have hNpos:∀i,0 < (R532.rwBranchCount (2^w) m P i:ℝ):=fun i=>by exact_mod_cast R532.rwBranchCount_pos hP i
  have hf:∀p∈Q,((pointFiber (w*(d-j)) L p).card:ℝ)=
      (R532.rwBranchCount (2^w) m P d:ℝ)/(R532.rwBranchCount (2^w) m P j:ℝ):=by
    intro p hp
    have hp':p∈L.image (R532.rwParent ((2^w)^(d-j))):=by rwa [branch_rw_parent]
    have h:=R532.rwBranchLocalNodes_fiber (by positivity : 0 < (2^w:ℕ)) hcj hjd hd hP hU' (q:=q) hp'
    rw [branch_rw_parent] at h
    exact h
  have hsum:(L.card:ℝ)=(Q.card:ℝ)*((R532.rwBranchCount (2^w) m P d:ℝ)/(R532.rwBranchCount (2^w) m P j:ℝ)):=by
    calc
      _ = ∑p∈Q,((pointFiber (w*(d-j)) L p).card:ℝ):=(pointFiber_card_sum _ L).symm
      _ = ∑p∈Q,(R532.rwBranchCount (2^w) m P d:ℝ)/(R532.rwBranchCount (2^w) m P j:ℝ):=Finset.sum_congr rfl hf
      _ = _:=by simp [nsmul_eq_mul]
  rw [hCard] at hsum
  apply (mul_right_cancel₀ (show ((R532.rwBranchCount (2^w) m P d:ℝ)/(R532.rwBranchCount (2^w) m P j:ℝ))≠0 by exact div_ne_zero (hNpos d).ne' (hNpos j).ne'))
  calc
    _ = _:=hsum.symm
    _ = _:=by field_simp [(hNpos c).ne',(hNpos j).ne']

theorem branch_local_midpoint_cover {v m c d:ℕ}(hv:0 < v)(hm:0 < m)(hcd:c < d)(hd:d ≤ m)
    {P:Finset GridPoint}(hP:P.Nonempty)(hU:∀j ≤ m,branchUniformAt P ((2*v)*j))
    {q:GridPoint}(hq:q∈branchNodes (2*v) m P c)
    {u ε:ℝ}(hu:0 ≤ u)(hu2:u ≤ 2)(hε:0 ≤ ε)
    (hLin:branchAffine (branchNormalizedProfile (2*v) m hm P) ((c:ℝ)/m) ((d:ℝ)/m) u ε):
    (((branchLocal (2*v) m P c d q).image (coarseLabel (v*(d-c)))).card:ℝ)≤
      ((2:ℝ)^(2*v))^2*(delta ((2*v)*(d-c)))^(-ε)*(delta (v*(d-c)))^(-u):=by
  let w:=2*v
  let l:=d-c
  let j:=c+(l+1)/2
  let L:=branchLocal w m P c d q
  have hw:0 < w:=by dsimp [w]; omega
  have hl:0 < l:=by dsimp [l]; omega
  have hcj:c ≤ j:=by dsimp [j]; omega
  have hjd:j ≤ d:=by dsimp [j,l]; omega
  have hS:1 < (2^w:ℕ):=one_lt_pow₀ (by decide) hw.ne'
  have hMid1:w*(d-j) ≤ v*l:=by
    dsimp [w]
    rw [Nat.mul_comm 2 v,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp [j,l]
    omega
  have hMid2:w*(j-c) ≤ v*l+w:=by
    change (2*v)*(j-c) ≤ v*l+2*v
    rw [Nat.mul_comm 2 v,Nat.mul_assoc,←Nat.mul_add]
    apply Nat.mul_le_mul_left
    dsimp [j,l]
    omega
  have hCard:(((L.image (coarseLabel (v*l))).card):ℝ)≤
      (((L.image (coarseLabel (w*(d-j)))).card):ℝ):=by
    rw [show v*l=w*(d-j)+(v*l-w*(d-j)) by omega,←branch_coarse_image]
    exact_mod_cast Finset.card_image_le
  rw [branch_local_ancestor_count hw hcj hjd hd hP hU hq] at hCard
  have hUpper:=branch_value_upper_error hm hcj hjd hd hLin
  let Z:=1/((2^w:ℕ):ℝ)
  have hZ:0 < Z:=by dsimp [Z]; positivity
  have hZ1:Z ≤ 1:=by dsimp [Z]; apply (div_le_iff₀ (by positivity)).2; simpa using (show (1:ℝ) ≤ ((2^w:ℕ):ℝ) by exact_mod_cast hS.le)
  have hExp:-(u*(j-c:ℕ)+ε*(d-c:ℕ)) ≤ R532.rwBranchValue (2^w) m P c-R532.rwBranchValue (2^w) m P j:=by linarith
  have hR:=Real.rpow_le_rpow_of_exponent_ge hZ hZ1 hExp
  rw [R532.rwBranchValue_powRatio hS hP] at hR
  have hPows:Z^(-(u*(j-c:ℕ)+ε*(d-c:ℕ)))=(delta (w*(j-c)))^(-u)*(delta (w*l))^(-ε):=by
    rw [show -(u*(j-c:ℕ)+ε*(d-c:ℕ))=(-u)*(j-c:ℕ)+(-ε)*(d-c:ℕ) by ring,
      Real.rpow_add hZ,branch_scaled_power,branch_scaled_power]
  rw [hPows] at hR
  have hPower:(delta (w*(j-c)))^(-u) ≤ ((2:ℝ)^w)^2*(delta (v*l))^(-u):=by
    rw [delta_rpow,delta_rpow,←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    have hA:(w*(j-c):ℕ) ≤ v*l+w:=hMid2
    have hA':((w*(j-c):ℕ):ℝ) ≤ (v*l+w:ℕ):=by exact_mod_cast hA
    have hB:=mul_le_mul_of_nonneg_left hA' hu
    have hC:=mul_le_mul_of_nonneg_right hu2 (show 0 ≤ (w:ℝ) by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast at hB ⊢
    nlinarith only [hB,hC]
  change (((L.image (coarseLabel (v*l))).card):ℝ) ≤ ((2:ℝ)^w)^2*(delta (w*l))^(-ε)*(delta (v*l))^(-u)
  calc
    _ ≤ _:=hCard
    _ ≤ _:=hR
    _ ≤ (((2:ℝ)^w)^2*(delta (v*l))^(-u))*(delta (w*l))^(-ε):=mul_le_mul_of_nonneg_right hPower (by positivity [Real.rpow_nonneg (delta_pos (w*l)).le (-ε)])
    _ = _:=by ring

end
end R532.OS29
