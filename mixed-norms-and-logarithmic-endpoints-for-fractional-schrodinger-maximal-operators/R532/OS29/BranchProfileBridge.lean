module
public import R532.OS29.BranchUniformTree
public import R532.ActualRWBranchInput
public import R532.ActualRWMultiScaleFinal

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem branch_rw_parent (w j:ℕ):R532.rwParent ((2^w)^j)=coarseLabel (w*j):=by
  funext p
  simp [R532.rwParent,coarseLabel,gridBase,pow_mul]

theorem branch_rw_scale (w j:ℕ):R532.rwScale (2^w) j=delta (w*j):=by
  unfold R532.rwScale
  rw [Nat.cast_pow,←pow_mul,Nat.cast_ofNat]
  rw [←delta_inv_base,Real.rpow_neg_one,inv_inv]

theorem branch_uniform_peer {P:Finset GridPoint}{w j:ℕ}(h:branchUniformAt P (w*j)):
    R532.rwUniformAt P ((2^w)^j):=by
  rw [R532.rwUniformAt,branch_rw_parent]
  exact h

theorem branch_point_fiber_general {n m:ℕ}{s B:ℝ}(hB:0 ≤ B)
    {P:Finset GridPoint}(hP:pointNC (delta (n+m)) s B P)(q:GridPoint):
    ((pointFiber m P q).card:ℝ) ≤ B*(delta n)^s*P.card:=by
  by_cases hF:(pointFiber m P q).Nonempty
  · obtain ⟨p,hp⟩:=hF
    have hsub:pointFiber m P q⊆P.filter (fun z=>gridDist (delta (n+m)) p z ≤ delta n):=by
      intro z hz
      obtain ⟨hpP,hpq⟩:=Finset.mem_filter.mp hp
      obtain ⟨hzP,hzq⟩:=Finset.mem_filter.mp hz
      have hpO:=offsets_general n m p
      have hzO:=offsets_general n m z
      rw [hpq] at hpO; rw [hzq] at hzO
      refine Finset.mem_filter.mpr ⟨hzP,?_⟩
      unfold gridDist
      exact max_le (abs_le.mpr ⟨by linarith [hpO.1,hpO.2.1,hzO.1,hzO.2.1],by linarith [hpO.1,hpO.2.1,hzO.1,hzO.2.1]⟩)
        (abs_le.mpr ⟨by linarith [hpO.2.2.1,hpO.2.2.2,hzO.2.2.1,hzO.2.2.2],by linarith [hpO.2.2.1,hpO.2.2.2,hzO.2.2.1,hzO.2.2.2]⟩)
    have hd:delta (n+m) ≤ delta n:=by rw [delta_add]; simpa using mul_le_mul_of_nonneg_left (delta_le_one m) (delta_pos n).le
    exact (by exact_mod_cast Finset.card_le_card hsub : ((pointFiber m P q).card:ℝ) ≤ _).trans (hP p _ hd)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (delta_pos n).le _)) (by positivity)

def branchNormalizedProfile (w m:ℕ)(hm:0 < m)(P:Finset GridPoint):ℝ→ℝ:=
    R532.rwBranchScaleProfile (R532.rwBranchActualProfile (2^w) m P) m (by exact_mod_cast hm)

theorem branch_normalized_value {w m:ℕ}(hm:0 < m)(P:Finset GridPoint){j:ℕ}(hj:j ≤ m):
    branchNormalizedProfile w m hm P ((j:ℝ)/m)=R532.rwBranchValue (2^w) m P j/m:=by
  have hm':0 < (m:ℝ):=by exact_mod_cast hm
  have hj':(j:ℝ) ≤ m:=by exact_mod_cast hj
  unfold branchNormalizedProfile
  rw [R532.rwBranchScaleProfile_inside _ ⟨by positivity,(div_le_iff₀ hm').2 (by simpa using hj')⟩,
    show (m:ℝ)*(j/m)=j by field_simp [hm'.ne'],R532.rwBranchActualProfile,R532.rwBranchInterp_integer _ hj]

theorem branch_profile_actual {w m:ℕ}(hw:0 < w)(hm:0 < m){P:Finset GridPoint}(hP:P.Nonempty)
    (hBox:∀p∈P,inBox (w*m) p)(hU:∀j ≤ m,branchUniformAt P (w*j))
    {t ρ B:ℝ}(hB:0 < B)(hBexp:B ≤ (delta (w*m))^(-ρ))
    (hNC:pointNC (delta (w*m)) t B P):
    let f:=branchNormalizedProfile w m hm P
    LipschitzWith 2 f ∧ f 0=0 ∧ ∀x∈Icc (0:ℝ) 1,t*x-ρ ≤ f x:=by
  intro f
  have hS:1 < (2^w:ℕ):=one_lt_pow₀ (by decide) (Nat.ne_of_gt hw)
  have hSr:1 < ((2^w:ℕ):ℝ):=by exact_mod_cast hS
  have hLog:0 < Real.log ((2^w:ℕ):ℝ):=Real.log_pos hSr
  have hm':0 < (m:ℝ):=by exact_mod_cast hm
  have hULog:Real.log B/Real.log ((2^w:ℕ):ℝ) ≤ ρ*m:=by
    have h:=Real.log_le_log hB hBexp
    rw [←branch_rw_scale,Real.log_rpow (R532.rwScale_pos (by positivity : 0 < (2^w:ℕ)) m),R532.rwBranchScale_log hS] at h
    apply (div_le_iff₀ hLog).2
    nlinarith
  have hU':∀j ≤ m,R532.rwUniformAt P ((2^w)^(m-j)):=fun j hj=>branch_uniform_peer (hU (m-j) (by omega))
  have hBox':∀p∈P,0 ≤ p.1∧p.1 < ((2^w)^m:ℕ)∧0 ≤ p.2∧p.2 < ((2^w)^m:ℕ):=by
    intro p hp; simpa [inBox,gridBase,pow_mul] using hBox p hp
  refine ⟨R532.rwBranchScaleProfile_lip hm' (R532.rwBranchActualProfile_lip hS hP),?_,?_⟩
  · change branchNormalizedProfile w m hm P 0=0
    rw [show (0:ℝ)=((0:ℕ):ℝ)/m by simp,branch_normalized_value hm P (Nat.zero_le m),
      R532.rwBranchValue_zero (by positivity) hP hBox',zero_div]; simp
  · have hLower:∀j ≤ m,t*j-ρ*m ≤ R532.rwBranchValue (2^w) m P j:=by
      intro j hj
      apply (show t*j-ρ*m ≤ t*j-Real.log B/Real.log ((2^w:ℕ):ℝ) by linarith).trans
      apply R532.rwBranchValue_lower_of_density hS hj hP (hU' j hj) hB
      intro q
      rw [branch_rw_parent,branch_rw_scale]
      have h: w*j+w*(m-j)=w*m:=by rw [←Nat.mul_add]; congr 1; omega
      have hh:=branch_point_fiber_general (n:=w*j) (m:=w*(m-j)) hB.le (by rwa [h]) q
      exact hh
    intro x hx
    have hX:(m:ℝ)*x∈Icc (0:ℝ) (m:ℝ):=⟨by positivity [hx.1],by nlinarith [hx.2]⟩
    have hL:=R532.rwBranchInterp_lower (R532.rwBranchValue (2^w) m P) m hLower ((m:ℝ)*x) hX
    change t*x-ρ ≤ R532.rwBranchScaleProfile (R532.rwBranchActualProfile (2^w) m P) m hm' x
    rw [R532.rwBranchScaleProfile_inside _ hx]
    apply (le_div_iff₀ hm').2
    exact (by nlinarith only [hL] : (t*x-ρ)*m ≤ R532.rwBranchInterp (R532.rwBranchValue (2^w) m P) m (m*x))

end
end R532.OS29
