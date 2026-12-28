module
public import R533.ActualDistanceBreakpoints

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

/-- A genuine missing-coordinate root correction. With first-row coefficient
zero, the last phase can realize every second right side while remaining
in the angular interval [-π/g,π/g]. -/
theorem missing_coordinate_root {m:ℕ}(k b:Fin m→ℤ)(j:Fin m)(hk:k j=0)
    {g:ℤ}(hg:0<g)(hb:b j=g)(x:Fin m→ℝ)(s:ℝ):
    ∃y:Fin m→ℝ,(∀i,i≠j→y i=x i)∧
      relationDot k y=relationDot k x∧phaseCongruent (relationDot b y) s∧
      |y j|≤π/(g:ℝ):=by
  classical
  let z:=Function.update x j 0
  let d:=wrappedAngle (s-relationDot b z)
  let y:=Function.update x j (d/(g:ℝ))
  have hgR:0<(g:ℝ):=by exact_mod_cast hg
  refine ⟨y,fun i hi=>by simp[y,hi],?_,?_,?_⟩
  · unfold relationDot
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:i=j
    · simp[hi,hk]
    · simp[y,hi]
  · have H:relationDot b y=relationDot b z+d:=by
      unfold relationDot
      rw[←Finset.sum_erase_add _ _ (Finset.mem_univ j),←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have he:∑i ∈ Finset.univ.erase j,(b i:ℝ)*y i=
        ∑i ∈ Finset.univ.erase j,(b i:ℝ)*z i:=by
        apply Finset.sum_congr rfl
        intro i hi
        have hn: i≠j:=(Finset.mem_erase.mp hi).1
        simp[y,z,hn]
      rw[he]
      simp[y,z,hb]
      field_simp <;> ring
    rw[H]
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (s-relationDot b z),?_⟩
    unfold d
    rw[wrappedAngle_eq]
    push_cast
    ring
  · simp only[y,Function.update_self,abs_div,abs_of_pos hgR]
    exact div_le_div_of_nonneg_right (abs_le.mpr (wrappedAngle_mem _)) hgR.le

/-- Literal equality half of Lemma 3.1: a missing coordinate with g≥l.
The full normalized-frequency torus and actual c_L are used. -/
theorem actual_missing_large_equal {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(h:affineBasis (fourTuple A B H) k b)
    (hl:4≤relationLength k)(j:Fin 4)(hk:k j=0){g:ℤ}(hg:0<g)(hb:b j=g)
    (hgl:(relationLength k:ℤ)≤g):
    actualCL (oneDimensionalRows (fourTuple A B H))=cos (π/relationLength k):=by
  have hK:=affineBasis_first_nonzero h
  have hD:=transverseDistance_pos k b hK (affineBasis_not_proportional h)
  have hu:actualCL (oneDimensionalRows (fourTuple A B H))≤cos (π/relationLength k):=
    (actual_two_row_bound hn h.1 hl hD).2
  apply le_antisymm hu
  let n:=fourTuple A B H
  let S:Set ℝ:={v|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=v}
  have hN:S.Nonempty:=⟨actualPhaseF (oneDimensionalRows n) (relationWeight k) (fun _=>0),
    relationWeight k,(fun _=>0),relationWeight_probability k (by omega),rfl⟩
  apply le_csInf hN
  rintro v ⟨w,φ,hw,rfl⟩
  obtain ⟨x,hx,hcos⟩:=rank_one_equal_angle k hl (relationDot k φ)
  obtain ⟨y,hY,hky,hby,habs⟩:=missing_coordinate_root k b j hk hg hb x (relationDot b φ)
  have hky':phaseCongruent (relationDot k y) (relationDot k φ):=hky.symm ▸ hx
  have horbit:phaseOrbit n φ y:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 h.1 _ _).2 ⟨hky',hby⟩
  have hG:=actualPhaseF_isGreatest (oneDimensionalRows n) w φ
  have hL:0<(relationLength k:ℝ):=by exact_mod_cast (show 0<relationLength k by omega)
  have hg':0<(g:ℝ):=by exact_mod_cast hg
  have hgl':(relationLength k:ℝ)≤(g:ℝ):=by exact_mod_cast hgl
  have hangle:π/(g:ℝ)≤π/relationLength k:=div_le_div_of_nonneg_left Real.pi_pos.le hL hgl'
  have hpi:π/relationLength k≤π:=div_le_self Real.pi_pos.le (by exact_mod_cast (show 1≤relationLength k by omega))
  have hc(i:Fin 4):cos (π/relationLength k)≤cos (y i):=by
    by_cases hi:i=j
    · subst i
      rw[←Real.cos_abs (y j)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi (habs.trans hangle)
    · rw[hY i hi]
      exact hcos i
  have H:cos (π/relationLength k)≤cosineWeight w y:=by
    unfold cosineWeight
    have hh:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (hc i) (hw.1 i)
    rw[←Finset.sum_mul,hw.2,one_mul] at hh
    exact hh
  exact H.trans (hG.2 ⟨y,(oneDimensionalOrbit_eq n φ y).2 horbit,rfl⟩)

end
end R533.Actual
