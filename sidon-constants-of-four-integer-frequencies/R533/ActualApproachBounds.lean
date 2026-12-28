module
public import R533.ActualFullSupportStrict
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem affine_relation_length_ge_four {m:ℕ}{n k:Fin m→ℤ}(hn:Function.Injective n)
    (hk:affineRelation n k)(hK:∃i,k i≠0):
    Even (relationLength k)∧4≤relationLength k:=by
  classical
  obtain ⟨hpn,hL⟩:=relationLength_balance k hk.1
  constructor
  · exact ⟨∑i,(k i).toNat,by omega⟩
  · by_contra! hBad
    have hp:=relationLength_pos hK
    have hpos:∑i,(k i).toNat=1:=by omega
    have hneg:∑i,(-k i).toNat=1:=by omega
    obtain ⟨a,ha⟩:=nat_sum_one_single _ hpos
    obtain ⟨b,hb⟩:=nat_sum_one_single _ hneg
    have hab:a≠b:=by
      intro h
      have h₁:=ha a
      have h₂:=hb a
      simp[h] at h₁ h₂
      omega
    have hk'(i:Fin m):k i=(if i=a then (1:ℤ) else 0)-(if i=b then (1:ℤ) else 0):=by
      have h₁:=ha i
      have h₂:=hb i
      split_ifs at * <;> omega
    have H:=hk.2
    simp_rw[hk',sub_mul,Finset.sum_sub_distrib] at H
    simp[Finset.sum_ite_eq',eq_comm] at H
    exact hab (hn (by linarith))

theorem actual_shortest_length_even {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4→ℤ}(h:shortestAffineRelation (fourTuple A B H) k):
    Even (relationLength k)∧4≤relationLength k:=
  affine_relation_length_ge_four (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) h.1 h.2.1

theorem normalized_cL_positive {A B H:ℕ}(hn:normalizedTuple A B H):
    0<actualCL (oneDimensionalRows (fourTuple A B H)):=by
  let n:=fourTuple A B H
  have hS:=sidonConstant_isLeast (by decide :0<4) n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)
  have h₁:=sidonBound_one_le (by decide :0<4) n hS.1
  have he:=sidonConstant_inverse_actualCL (by decide :0<4) n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)
  have h:=show 0<(sidonConstant n)⁻¹ by positivity
  rw[he,inv_inv] at h
  exact h

theorem normalized_cL_rough {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4→ℤ}(h:shortestAffineRelation (fourTuple A B H) k):
    1-5*π^2/(2*(relationLength k:ℝ)^2)≤
      actualCL (oneDimensionalRows (fourTuple A B H))∧
    actualCL (oneDimensionalRows (fourTuple A B H))≤1-2/(relationLength k:ℝ)^2:=by
  obtain ⟨K,BasisB,hB⟩:=normalized_four_basis_exists hn
  obtain ⟨b,hb⟩:=shortest_completes_basis hB h
  have hD:=transverseDistance_pos k b h.2.1 (affineBasis_not_proportional hb)
  have hL:=actual_shortest_length_even hn h
  let l:ℝ:=relationLength k
  have hl:4≤l:=by unfold l;exact_mod_cast hL.2
  have hlp:0<l:=by linarith
  let D:=transverseDistance k b
  have hDhalf:l/2≤D:=shortest_relation_D_ge_half h hb
  have H:=actual_two_row_bound hn hb.1 hL.2 hD
  have hCos:=Real.one_sub_sq_div_two_le_cos (x:=π/l)
  have hE:π^2/(2*D^2)≤2*π^2/l^2:=by
    have hs: (l/2)^2≤D^2:=pow_le_pow_left₀ (by positivity) hDhalf 2
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr hs)]
  have hcosUp:=Real.cos_le_one_sub_mul_cos_sq (x:=π/l)
    (by rw[abs_of_nonneg (by positivity)];exact div_le_self Real.pi_pos.le (by linarith))
  constructor
  · change 1-5*π^2/(2*l^2)≤_
    have he: (π/l)^2/2+2*π^2/l^2=5*π^2/(2*l^2):=by field_simp <;> ring
    rw[←he]
    linarith[H.1]
  · refine H.2.trans ?_
    change cos (π/l)≤1-2/l^2
    have he:2/π^2*(π/l)^2=2/l^2:=by field_simp
    simpa only[he] using hcosUp

/-- Quantitative two-sided l^{-2} law for the true Sidon constant,
whenever the shortest length is at least 10. -/
theorem actual_growing_relation_bounds {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4→ℤ}(h:shortestAffineRelation (fourTuple A B H) k)
    (hl:10≤relationLength k):
    2/(relationLength k:ℝ)^2≤sidonConstant (fourTuple A B H)-1∧
    sidonConstant (fourTuple A B H)-1≤5*π^2/(relationLength k:ℝ)^2:=by
  let c:=actualCL (oneDimensionalRows (fourTuple A B H))
  let l:ℝ:=relationLength k
  have hl':10≤l:=by unfold l;exact_mod_cast hl
  have hlp:0<l:=by linarith
  obtain ⟨hlo,hup⟩:=normalized_cL_rough hn h
  change 1-5*π^2/(2*l^2)≤c at hlo
  change c≤1-2/l^2 at hup
  have hc:0<c:=normalized_cL_positive hn
  have hc1:c≤1:=by linarith[show 0≤2/l^2 by positivity]
  have hhalf:1/2≤c:=by
    have hh:5*π^2/(2*l^2)≤1/2:=by
      apply (div_le_iff₀ (by positivity)).2
      have hp:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
      have hL:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) hl' 2
      nlinarith
    linarith
  have hS:=sidonConstant_inverse_actualCL (by decide :0<4) (fourTuple A B H)
    (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)
  change sidonConstant (fourTuple A B H)=c⁻¹ at hS
  rw[hS,show c⁻¹-1=(1-c)/c by field_simp]
  constructor
  · apply (le_div_iff₀ hc).2
    calc
      _≤(2/l^2)*1:=mul_le_mul_of_nonneg_left hc1 (by positivity)
      _≤_:=by linarith
  · apply (div_le_iff₀ hc).2
    calc
      _≤5*π^2/(2*l^2):=by linarith
      _=(5*π^2/l^2)*(1/2):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- Fixed shortest length: exact rate O_l(H^{-2}) for the true constants. -/
theorem actual_fixed_relation_upper {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4→ℤ}(hk:shortestAffineRelation (fourTuple A B H) k)
    (hH:4*relationLength k≤H):
    0≤sidonConstant (fourTuple A B H)-(cos (π/relationLength k))⁻¹∧
    sidonConstant (fourTuple A B H)-(cos (π/relationLength k))⁻¹≤
      π^2*(relationLength k:ℝ)^2/(2*(H:ℝ)^2):=by
  obtain ⟨K,BasisB,hB⟩:=normalized_four_basis_exists hn
  obtain ⟨b,hb⟩:=shortest_completes_basis hB hk
  let l:ℝ:=relationLength k
  let D:=transverseDistance k b
  let c:=actualCL (oneDimensionalRows (fourTuple A B H))
  let C:=cos (π/l)
  have hL:=actual_shortest_length_even hn hk
  have hl:4≤l:=by unfold l;exact_mod_cast hL.2
  have hlp:0<l:=by linarith
  have hD:0<D:=transverseDistance_pos k b hk.2.1 (affineBasis_not_proportional hb)
  have hDH:(H:ℝ)≤l*D/2:=normalized_four_HD_lower hn hb
  have hH':4*l≤(H:ℝ):=by unfold l;exact_mod_cast hH
  have hD8:8≤D:=by
    by_contra! h
    nlinarith[mul_pos hlp (sub_pos.mpr h)]
  have hC:1/2≤C:=by
    have hAngle:π/l≤π/4:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hl
    have H:=Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤π/l)
      (show π/4≤π by linarith[Real.pi_pos]) hAngle
    rw[Real.cos_pi_div_four] at H
    have hs:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hCorr:1/2+1/8≤C:=by
    have hAngle:π/l≤π/4:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hl
    have H:=Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤π/l)
      (show π/4≤π by linarith[Real.pi_pos]) hAngle
    rw[Real.cos_pi_div_four] at H
    nlinarith[Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  have hErr:π^2/(2*D^2)≤1/8:=by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith[pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) hD8 2]
  obtain ⟨hLC,hUC⟩:=actual_two_row_bound hn hb.1 hL.2 hD
  change C-π^2/(2*D^2)≤c at hLC
  change c≤C at hUC
  have hc:1/2≤c:=by linarith
  have hcp:0<c:=by linarith
  have hCp:0<C:=by linarith
  have hS:=sidonConstant_inverse_actualCL (by decide :0<4) (fourTuple A B H)
    (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)
  change sidonConstant (fourTuple A B H)=c⁻¹ at hS
  rw[hS]
  change 0≤c⁻¹-C⁻¹∧c⁻¹-C⁻¹≤π^2*l^2/(2*(H:ℝ)^2)
  rw[show c⁻¹-C⁻¹=(C-c)/(c*C) by field_simp <;> ring]
  have hprod:0<c*C:=by positivity
  refine ⟨div_nonneg (sub_nonneg.mpr hUC) hprod.le,?_⟩
  have hcd:1/4≤c*C:=by
    have H:=mul_le_mul hc hC (by norm_num : (0:ℝ)≤1/2) hcp.le
    norm_num at H
    exact H
  have hDH':2*(H:ℝ)/l≤D:=(div_le_iff₀ hlp).2 (by nlinarith)
  have hHpos:0<(H:ℝ):=by linarith
  have hDsq:(2*(H:ℝ)/l)^2≤D^2:=pow_le_pow_left₀ (by positivity) hDH' 2
  calc
    _≤(π^2/(2*D^2))/(1/4):=
      (div_le_div_of_nonneg_right (by linarith) hprod.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hcd)
    _=2*π^2/D^2:=by field_simp <;> ring
    _≤2*π^2/(2*(H:ℝ)/l)^2:=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDsq
    _=_:=by field_simp <;> ring

end
end R533.Actual
