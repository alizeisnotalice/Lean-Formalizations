module
public import R532.DW24.ThresholdContact

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def dwProfile (T m:ℕ)(P:Finset GridPoint):ℕ → ℝ:=R532.rwBranchValue (2^T) m P

theorem dwProfile_step {T m j:ℕ}(hT:0 < T)(hj:j < m){P:Finset GridPoint}(hP:P.Nonempty):
    0 ≤ dwProfile T m P (j+1)-dwProfile T m P j ∧ dwProfile T m P (j+1)-dwProfile T m P j ≤ 2:=
  R532.rwBranchValue_step (one_lt_pow₀ (by norm_num) hT.ne') hj hP

theorem dwProfile_increment {T m i j:ℕ}(hT:0 < T)(hij:i ≤ j)(hjm:j ≤ m){P:Finset GridPoint}(hP:P.Nonempty):
    0 ≤ dwProfile T m P j-dwProfile T m P i ∧ 
      dwProfile T m P j-dwProfile T m P i ≤ 2*((j:ℝ)-i):=by
  induction j, hij using Nat.le_induction with
  |base=>simp
  |succ j hj ih=>
    have h:=dwProfile_step (m:=m) hT (j:=j) (by omega) hP
    have hI:=ih (by omega)
    push_cast
    constructor  <;> linarith only [h.1,h.2,hI.1,hI.2]

theorem dwProfile_zero {T m:ℕ}{P:Finset GridPoint}(hP:P.Nonempty)(hBox:∀p∈P,inBox (T*m) p):
    dwProfile T m P 0=0:=by
  apply R532.rwBranchValue_zero (by positivity) hP
  intro p hp
  simpa [inBox,gridBase,pow_mul] using hBox p hp

theorem dwProfile_count {T m j:ℕ}(hT:0 < T){P:Finset GridPoint}(hP:P.Nonempty):
    (2:ℝ)^((T:ℝ)*dwProfile T m P j)=(branchNodes T m P j).card:=by
  have hT':0 < (T:ℝ):=by exact_mod_cast hT
  have hLg:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hCount:0 < (R532.rwBranchCount (2^T) m P j:ℝ):=by exact_mod_cast R532.rwBranchCount_pos hP j
  rw [Real.rpow_def_of_pos (by norm_num)]
  unfold dwProfile R532.rwBranchValue
  have hLog:Real.log (((2^T:ℕ):ℝ))=(T:ℝ)*Real.log 2:=by push_cast;rw [Real.log_pow]
  rw [hLog,show Real.log 2*((T:ℝ)*(Real.log (R532.rwBranchCount (2^T) m P j:ℝ)/((T:ℝ)*Real.log 2)))=
      Real.log (R532.rwBranchCount (2^T) m P j:ℝ) by field_simp [hT'.ne',hLg.ne']]
  rw [Real.exp_log hCount];rfl

theorem dwProfile_cover_lower {T m:ℕ}{s η:ℝ}(hT:0 < T){P:Finset GridPoint}(hP:P.Nonempty)
    (hCover:∀j ≤ m,(delta (T*j))^(-s)*(delta (T*m))^η ≤ ((branchNodes T m P j).card:ℝ)):
    ∀j ≤ m,s*(j:ℝ)-η*m ≤ dwProfile T m P j:=by
  intro j hj
  have hh:=hCover j hj
  rw [←dwProfile_count hT hP,delta_rpow,delta_rpow,←Real.rpow_add (by norm_num : 0 < (2:ℝ))] at hh
  have hT':0 < (T:ℝ):=by exact_mod_cast hT
  have hE:(-(-s)*(T*j:ℕ)+-η*(T*m:ℕ)) ≤ (T:ℝ)*dwProfile T m P j:=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hh
  apply (mul_le_mul_iff_right₀ hT').mp
  push_cast at hE
  nlinarith only [hE]

/-- Exact local relative nonconcentration from integer prefix slope:
this is the actual uniform reference tree, not an assigned density. -/
theorem dwLocal_density {T m c d:ℕ}{u:ℝ}(hT:0 < T)(hcd:c < d)(hd:d ≤ m)
    {P:Finset GridPoint}(hP:P.Nonempty)(hU:∀j ≤ m,branchUniformAt P (T*j))
    {q:GridPoint}(hq:q∈branchNodes T m P c)(hu:0 ≤ u)(hu2:u ≤ 2)
    (hLower:∀j,c ≤ j → j ≤ d → u*((j:ℝ)-c) ≤ dwProfile T m P j-dwProfile T m P c):
    pointNC (delta (T*(d-c))) u (25*((2:ℝ)^T)^2) (branchLocal T m P c d q):=by
  have hS:1 < (2^T:ℕ):=one_lt_pow₀ (by norm_num) hT.ne'
  have hU':∀j ≤ m,R532.rwUniformAt P ((2^T)^(m-j)):=fun j hj=>branch_uniform_peer (hU (m-j) (by omega))
  let L:=branchLocal T m P c d q
  have hL0:L.Nonempty:=R532.rwBranchLocalNodes_nonempty (by positivity) hcd.le hd hq
  have h:=branch_gridNC_from_dyadic (w:=T) (l:=d-c) hu hu2 (show 1 ≤ (1:ℝ) by norm_num) L (fun k hk p hp=>?_ )
  · simpa only [mul_one] using h
  · let j:=c+k
    have hcj:c ≤ j:=by dsimp [j];omega
    have hjd:j ≤ d:=by dsimp [j];omega
    have hkj:j-c=k:=by dsimp [j];omega
    have hdk:d-j=d-c-k:=by dsimp [j];omega
    have hp':p∈L.image (R532.rwParent ((2^T)^(d-j))):=by rwa [branch_rw_parent,hdk]
    have hf:=R532.rwBranchLocalNodes_fiber (by positivity : 0 < (2^T:ℕ)) hcj hjd hd hP hU' (q:=q) hp'
    rw [branch_rw_parent,hdk] at hf
    have hCard:=R532.rwBranchLocalNodes_card (by positivity : 0 < (2^T:ℕ)) hcd.le hd hP hU' hq
    let Z:=1/((2^T:ℕ):ℝ)
    have hZ:0 < Z:=by dsimp [Z];positivity
    have hZ1:Z ≤ 1:=by dsimp [Z];apply (div_le_iff₀ (by positivity)).mpr;simpa using (show (1:ℝ) ≤ ((2^T:ℕ):ℝ) by exact_mod_cast hS.le)
    have hLow:=hLower j hcj hjd
    have hkj':(j:ℝ)-c=(k:ℝ):=by dsimp [j];push_cast;ring
    rw [hkj'] at hLow
    have hRpow:=Real.rpow_le_rpow_of_exponent_ge hZ hZ1 hLow
    unfold dwProfile at hRpow
    rw [R532.rwBranchValue_powRatio hS hP,branch_scaled_power] at hRpow
    have hNpos:∀i,0 < (R532.rwBranchCount (2^T) m P i:ℝ):=fun i=>by exact_mod_cast R532.rwBranchCount_pos hP i
    change ((pointFiber (T*(d-c-k)) L p).card:ℝ) ≤ 1*(delta (T*k))^u*L.card
    change ((pointFiber (T*(d-c-k)) L p).card:ℝ)=(R532.rwBranchCount (2^T) m P d:ℝ)/(R532.rwBranchCount (2^T) m P j:ℝ) at hf
    change (L.card:ℝ)=(R532.rwBranchCount (2^T) m P d:ℝ)/(R532.rwBranchCount (2^T) m P c:ℝ) at hCard
    rw [hf,hCard,one_mul]
    have H:=mul_le_mul_of_nonneg_right hRpow (show 0 ≤ (R532.rwBranchCount (2^T) m P d:ℝ)/(R532.rwBranchCount (2^T) m P c:ℝ) by positivity)
    convert H using 1
    field_simp [(hNpos c).ne',(hNpos j).ne']

theorem dwLocal_uniform {T m c d k:ℕ}(hT:0 < T)(hcd:c ≤ d)(hd:d ≤ m)(hk:k ≤ d-c)
    {P:Finset GridPoint}(hP:P.Nonempty)(hU:∀j ≤ m,branchUniformAt P (T*j))
    {q:GridPoint}(hq:q∈branchNodes T m P c):
    branchUniformAt (branchLocal T m P c d q) (T*k):=by
  let L:=branchLocal T m P c d q
  have hL0:L.Nonempty:=R532.rwBranchLocalNodes_nonempty (by positivity) hcd hd hq
  have hU':∀j ≤ m,R532.rwUniformAt P ((2^T)^(m-j)):=fun j hj=>branch_uniform_peer (hU (m-j) (by omega))
  let j:=d-k
  have hcj:c ≤ j:=by dsimp [j];omega
  have hjd:j ≤ d:=Nat.sub_le _ _
  have he:d-j=k:=by dsimp [j];omega
  have hLimg:(L.image (coarseLabel (T*k))).Nonempty:=hL0.image _
  obtain ⟨p,hp⟩:=hLimg
  have hCard (x:GridPoint)(hx:x∈L.image (coarseLabel (T*k))):((pointFiber (T*k) L x).card:ℝ)=
      (R532.rwBranchCount (2^T) m P d:ℝ)/(R532.rwBranchCount (2^T) m P j:ℝ):=by
    have hx':x∈L.image (R532.rwParent ((2^T)^(d-j))):=by rwa [branch_rw_parent,he]
    have hh:=R532.rwBranchLocalNodes_fiber (by positivity : 0 < (2^T:ℕ)) hcj hjd hd hP hU' (q:=q) hx'
    rwa [branch_rw_parent,he] at hh
  refine ⟨(pointFiber (T*k) L p).card,?_ ,?_⟩
  · apply Finset.card_pos.mpr
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  · intro x hx
    exact_mod_cast (hCard x hx).trans (hCard p hp).symm

end
end R532.OS29
