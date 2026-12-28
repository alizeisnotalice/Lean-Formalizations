module
public import R533.ActualTwoRowTaylor

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem transverseDistance_pos {m:ℕ}(k b:Fin m→ℤ)(hk:∃j,k j≠0)
    (hInd:¬∃lam:ℝ,∀i,(b i:ℝ)=lam*(k i:ℝ)):0<transverseDistance k b:=by
  obtain ⟨lam,v,hD,_,_,_⟩:=transverseDistance_dual k b hk
  rw[←hD]
  have hnn:0≤rowDistance k b lam:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  by_contra! h
  have he:rowDistance k b lam=0:=le_antisymm h hnn
  apply hInd
  refine ⟨lam,fun i=>?_⟩
  have hi:|(b i:ℝ)-lam*(k i:ℝ)|≤rowDistance k b lam:=
    Finset.single_le_sum (f:=fun j=>|(b j:ℝ)-lam*(k j:ℝ)|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)
  rw[he] at hi
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))

theorem relationDot_shift {m:ℕ}(k:Fin m→ℤ)(x v:Fin m→ℝ)(h:ℝ):
    relationDot k (fun i=>x i+h*v i)=relationDot k x+h*relationDot k v:=by
  unfold relationDot
  simp_rw[mul_add,Finset.sum_add_distrib,show ∀i,(k i:ℝ)*(h*v i)=h*((k i:ℝ)*v i) by intro;ring,←Finset.mul_sum]

/-- The true one-row maximum can be moved along the actual optimizing
transverse vector. The loss is quadratic, because the derivative at the
common maximizer is exactly zero. -/
theorem two_row_phase_loss {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)
    (hD:0<transverseDistance k b)(w:Fin m→ℝ)(hw:probabilityWeights w)(t s:ℝ):
    ∃x:Fin m→ℝ,∃y:Fin m→ℝ,
      phaseCongruent (relationDot k x) t∧
      (∀x':Fin m→ℝ,phaseCongruent (relationDot k x') t→cosineWeight w x'≤cosineWeight w x)∧
      phaseCongruent (relationDot k y) t∧phaseCongruent (relationDot b y) s∧
      cosineWeight w x-π^2/(2*transverseDistance k b^2)≤cosineWeight w y:=by
  have hk:∃i,k i≠0:=by
    by_contra! H
    have h0:relationLength k=0:=by simp[relationLength,H]
    omega
  obtain ⟨x,hx,hMax⟩:=row_maximum k hl w t
  obtain ⟨lam,v,hEq,hkv,hv,hbv⟩:=transverseDistance_dual k b hk
  let d:=wrappedAngle (s-relationDot b x)
  let h:=d/transverseDistance k b
  let y:Fin m→ℝ:=fun i=>x i+h*v i
  have hd:|d|≤π:=abs_le.mpr (wrappedAngle_mem _)
  have hMove:|h|≤π/transverseDistance k b:=by
    unfold h
    rw[abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right hd hD.le
  have hkY:relationDot k y=relationDot k x:=by rw[show relationDot k y=relationDot k x+h*relationDot k v from relationDot_shift _ _ _ _,hkv,mul_zero,add_zero]
  have hbY:phaseCongruent (relationDot b y) s:=by
    rw[show relationDot b y=relationDot b x+h*relationDot b v from relationDot_shift _ _ _ _,hbv]
    have hmul:h*transverseDistance k b=d:=div_mul_cancel₀ _ hD.ne'
    rw[hmul]
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (s-relationDot b x),?_⟩
    unfold d
    rw[wrappedAngle_eq]
    push_cast
    ring
  have hT:=row_taylor_at_max k w x v hw hv hkv
    (fun z hz=>hMax z (phaseCongruent_trans hz hx)) h
  have hsq:h^2≤(π/transverseDistance k b)^2:=by rw[←sq_abs h];exact pow_le_pow_left₀ (abs_nonneg _) hMove 2
  have hf:π^2/(2*transverseDistance k b^2)=(π/transverseDistance k b)^2/2:=by field_simp <;> ring
  refine ⟨x,y,hx,hMax,hkY.symm ▸ hx,hbY,?_⟩
  rw[hf]
  exact le_trans (by linarith) hT

theorem actual_two_row_bound {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hL:rankTwoAffineLattice (fourTuple A B H) k b)
    (hl:4≤relationLength k)(hD:0<transverseDistance k b):
    cos (π/relationLength k)-π^2/(2*transverseDistance k b^2)≤
      actualCL (oneDimensionalRows (fourTuple A B H))∧
    actualCL (oneDimensionalRows (fourTuple A B H))≤cos (π/relationLength k):=by
  let n:=fourTuple A B H
  have hcop:Nat.gcd A (Nat.gcd B H)=1:=hn.2.2.2.1
  let S:Set ℝ:={v|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=v}
  have hN:S.Nonempty:=by
    refine ⟨actualPhaseF (oneDimensionalRows n) (relationWeight k) (fun _=>0),relationWeight k,(fun _=>0),relationWeight_probability k (by omega),rfl⟩
  have hlow:cos (π/relationLength k)-π^2/(2*transverseDistance k b^2)∈lowerBounds S:=by
    rintro z ⟨w,φ,hw,rfl⟩
    obtain ⟨x,y,hx,hMax,hky,hby,hLoss⟩:=two_row_phase_loss k b hl hD w hw (relationDot k φ) (relationDot b φ)
    obtain ⟨z,hz,hcz⟩:=rank_one_uniform_lower k hl w hw (relationDot k φ)
    have hφ:phaseOrbit n φ y:=(normalized_twoRow_phaseOrbit hcop hL φ y).2 ⟨hky,hby⟩
    have hY:= (actualPhaseF_isGreatest (oneDimensionalRows n) w φ).2
      ⟨y,(oneDimensionalOrbit_eq n φ y).2 hφ,rfl⟩
    linarith[hMax z hz]
  have hS:BddBelow S:=⟨_,hlow⟩
  constructor
  · exact le_csInf hN hlow
  · have hk:∃i,k i≠0:=by
      by_contra! H
      have h0:relationLength k=0:=by simp[relationLength,H]
      omega
    obtain ⟨i,hi⟩:=hk
    let φ:Fin 4→ℝ:=Pi.single i (π/(k i:ℝ))
    have hφ:relationDot k φ=π:=by
      unfold relationDot φ
      rw[←dotProduct,dotProduct_single]
      field_simp[show (k i:ℝ)≠0 by exact_mod_cast hi]
    have hw:probabilityWeights (relationWeight k):=relationWeight_probability k (by omega)
    have H:=actualPhaseF_isGreatest (oneDimensionalRows n) (relationWeight k) φ
    obtain ⟨x,hx,hx'⟩:=H.1
    have hxL:= (normalized_twoRow_phaseOrbit hcop hL φ x).1 ((oneDimensionalOrbit_eq _ _ _).1 hx)
    rw[hφ] at hxL
    exact (csInf_le hS ⟨relationWeight k,φ,hw,rfl⟩).trans
      (hx' ▸ (relation_repeated_upper k hl x hxL.1).1)
end
end R533.Actual
