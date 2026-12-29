module
public import R532.OS29.BranchGridNC
public import R532.ActualRWBranchLocalNodes

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def branchNodes (w m:ℕ)(P:Finset GridPoint)(j:ℕ):Finset GridPoint:=
    R532.rwBranchNodes (2^w) m P j

def branchLocal (w m:ℕ)(P:Finset GridPoint)(c d:ℕ)(q:GridPoint):Finset GridPoint:=
    R532.rwBranchLocalNodes (2^w) m P c d q

theorem branch_nodes_eq (w m:ℕ)(P:Finset GridPoint)(j:ℕ):
    branchNodes w m P j=P.image (coarseLabel (w*(m-j))):=by
  simp only [branchNodes,R532.rwBranchNodes,branch_rw_parent]

theorem branch_local_eq (w m:ℕ)(P:Finset GridPoint)(c d:ℕ)(q:GridPoint):
    branchLocal w m P c d q=(pointFiber (w*(d-c)) (branchNodes w m P d) q).image (localLabel (w*(d-c))):=by
  unfold branchLocal R532.rwBranchLocalNodes pointFiber branchNodes
  rw [branch_rw_parent]
  congr 1
  funext p
  simp [R532.rwTubeRemainder,localLabel,gridBase,pow_mul]

theorem branch_scaled_power (w k:ℕ)(u:ℝ):
    (1/((2^w:ℕ):ℝ))^(u*(k:ℝ))=(delta (w*k))^u:=by
  rw [mul_comm u,Real.rpow_mul (by positivity),Real.rpow_natCast,←branch_rw_scale]
  simp [R532.rwScale,div_eq_mul_inv,inv_pow]

theorem branch_value_error {w m c d j:ℕ}{P:Finset GridPoint}{u ε:ℝ}(hm:0 < m)
    (hcj:c ≤ j)(hjd:j ≤ d)(hd:d ≤ m)
    (hLower:∀x∈Icc ((c:ℝ)/m) ((d:ℝ)/m),
      branchNormalizedProfile w m hm P ((c:ℝ)/m)+u*(x-(c:ℝ)/m)-ε*((d:ℝ)/m-(c:ℝ)/m)
        ≤branchNormalizedProfile w m hm P x):
    u*(j-c:ℕ)-ε*(d-c:ℕ) ≤ R532.rwBranchValue (2^w) m P j-R532.rwBranchValue (2^w) m P c:=by
  have hm':0 < (m:ℝ):=by exact_mod_cast hm
  have h1:(c:ℝ) ≤ j:=by exact_mod_cast hcj
  have h2:(j:ℝ) ≤ d:=by exact_mod_cast hjd
  have hh:=hLower ((j:ℝ)/m) ⟨div_le_div_of_nonneg_right h1 hm'.le,div_le_div_of_nonneg_right h2 hm'.le⟩
  rw [branch_normalized_value hm P (hcj.trans (hjd.trans hd)),branch_normalized_value hm P (hjd.trans hd)] at hh
  have h:=mul_le_mul_of_nonneg_right hh hm'.le
  field_simp [hm'.ne'] at h
  push_cast [Nat.cast_sub hcj,Nat.cast_sub (hcj.trans hjd)]
  nlinarith only [h]

theorem branch_value_upper_error {w m c d j:ℕ}{P:Finset GridPoint}{u ε:ℝ}(hm:0 < m)
    (hcj:c ≤ j)(hjd:j ≤ d)(hd:d ≤ m)
    (hLin:branchAffine (branchNormalizedProfile w m hm P) ((c:ℝ)/m) ((d:ℝ)/m) u ε):
    R532.rwBranchValue (2^w) m P j-R532.rwBranchValue (2^w) m P c ≤ u*(j-c:ℕ)+ε*(d-c:ℕ):=by
  have hm':0 < (m:ℝ):=by exact_mod_cast hm
  have h1:(c:ℝ) ≤ j:=by exact_mod_cast hcj
  have h2:(j:ℝ) ≤ d:=by exact_mod_cast hjd
  have hh:=(abs_le.mp (hLin ((j:ℝ)/m) ⟨div_le_div_of_nonneg_right h1 hm'.le,div_le_div_of_nonneg_right h2 hm'.le⟩)).2
  rw [branch_normalized_value hm P (hcj.trans (hjd.trans hd)),branch_normalized_value hm P (hjd.trans hd)] at hh
  have h:=mul_le_mul_of_nonneg_right hh hm'.le
  field_simp [hm'.ne'] at h
  push_cast [Nat.cast_sub hcj,Nat.cast_sub (hcj.trans hjd)]
  nlinarith only [h]

theorem branch_local_density_from_lower {w m c d:ℕ}(hw:0 < w)(hm:0 < m)(hcd:c < d)(hd:d ≤ m)
    {P:Finset GridPoint}(hP:P.Nonempty)(hU:∀j ≤ m,branchUniformAt P (w*j))
    {q:GridPoint}(hq:q∈branchNodes w m P c)
    {u ε:ℝ}(hu:0 ≤ u)(hu2:u ≤ 2)(hε:0 ≤ ε)
    (hLower:∀x∈Icc ((c:ℝ)/m) ((d:ℝ)/m),
      branchNormalizedProfile w m hm P ((c:ℝ)/m)+u*(x-(c:ℝ)/m)-ε*((d:ℝ)/m-(c:ℝ)/m)
        ≤branchNormalizedProfile w m hm P x):
    pointNC (delta (w*(d-c))) u (25*((2:ℝ)^w)^2*(delta (w*(d-c)))^(-ε))
      (branchLocal w m P c d q):=by
  have hS:1 < (2^w:ℕ):=one_lt_pow₀ (by decide) hw.ne'
  have hU':∀j ≤ m,R532.rwUniformAt P ((2^w)^(m-j)):=fun j hj=>branch_uniform_peer (hU (m-j) (by omega))
  let L:=branchLocal w m P c d q
  let A:=(delta (w*(d-c)))^(-ε)
  have hA:1 ≤ A:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith)
  have hLpos:L.Nonempty:=R532.rwBranchLocalNodes_nonempty (by positivity) hcd.le hd hq
  apply branch_gridNC_from_dyadic hu hu2 hA L
  intro k hk p hp
  let j:=c+k
  have hcj:c ≤ j:=by dsimp [j]; omega
  have hjd:j ≤ d:=by dsimp [j]; omega
  have hkj:j-c=k:=by dsimp [j]; omega
  have hdk:d-j=d-c-k:=by dsimp [j]; omega
  have hp':p∈L.image (R532.rwParent ((2^w)^(d-j))):=by rwa [branch_rw_parent,hdk]
  have hf:=R532.rwBranchLocalNodes_fiber (by positivity : 0 < (2^w:ℕ)) hcj hjd hd hP hU' (q:=q) hp'
  rw [branch_rw_parent,hdk] at hf
  have hCard:=R532.rwBranchLocalNodes_card (by positivity : 0 < (2^w:ℕ)) hcd.le hd hP hU' hq
  let Z:=1/((2^w:ℕ):ℝ)
  have hZ:0 < Z:=by dsimp [Z]; positivity
  have hZ1:Z ≤ 1:=by dsimp [Z]; apply (div_le_iff₀ (by positivity)).2; simpa using (show (1:ℝ) ≤ ((2^w:ℕ):ℝ) by exact_mod_cast hS.le)
  have hLow:=branch_value_error hm hcj hjd hd hLower
  rw [hkj] at hLow
  have hRpow:=Real.rpow_le_rpow_of_exponent_ge hZ hZ1 hLow
  rw [R532.rwBranchValue_powRatio hS hP] at hRpow
  have hPow:Z^(u*(k:ℕ)-ε*(d-c:ℕ))=A*(delta (w*k))^u:=by
    rw [sub_eq_add_neg,Real.rpow_add hZ,show -(ε*(d-c:ℕ))=(-ε)*(d-c:ℕ) by ring]
    rw [branch_scaled_power,branch_scaled_power]
    exact mul_comm _ _
  rw [hPow] at hRpow
  have hNpos:∀i,0 < (R532.rwBranchCount (2^w) m P i:ℝ):=fun i=>by exact_mod_cast R532.rwBranchCount_pos hP i
  change ((pointFiber (w*(d-c-k)) L p).card:ℝ) ≤ A*(delta (w*k))^u*L.card
  change ((pointFiber (w*(d-c-k)) L p).card:ℝ)=(R532.rwBranchCount (2^w) m P d:ℝ)/(R532.rwBranchCount (2^w) m P j:ℝ) at hf
  change (L.card:ℝ)=(R532.rwBranchCount (2^w) m P d:ℝ)/(R532.rwBranchCount (2^w) m P c:ℝ) at hCard
  rw [hf,hCard]
  have H:=mul_le_mul_of_nonneg_right hRpow (show 0 ≤ (R532.rwBranchCount (2^w) m P d:ℝ)/(R532.rwBranchCount (2^w) m P c:ℝ) by positivity)
  convert H using 1
  field_simp [(hNpos c).ne',(hNpos j).ne']

end
end R532.OS29
