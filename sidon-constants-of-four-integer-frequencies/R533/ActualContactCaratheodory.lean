module
public import R533.ActualContactRealParameter
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
namespace R533.Actual
open Complex Finset Set Real Filter Metric
open scoped BigOperators ComplexConjugate Topology
noncomputable section

theorem fourContactW_sum (x:Fin 3→ℝ):∑i,fourContactW x i=1:=by
  rw[Fin.sum_univ_succ]
  simp[fourContactW]

theorem fourContact_mass (p:FourContactParam)(hp:∀i,0≤fourContactW (contactX p) i):
    coefficientMass (fourContactCoefficients (contactX p) (contactU p))=1:=by
  unfold coefficientMass fourContactCoefficients
  have hN(i:Fin 4):‖fourContactV (contactU p) i‖=1:=fourContactV_norm _ (fun j=>cis_norm _) i
  simp_rw[fourContactW_real,norm_mul,hN,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simp_rw[abs_of_nonneg (hp _)]
  exact fourContactW_sum _

theorem contact_weight_path_positive (p v:FourContactParam)(hp:∀i,0<fourContactW (contactX p) i):
    ∃ε:ℝ,0<ε∧∀t,|t|<ε→∀i,0<fourContactW (contactX (p+t•v)) i:=by
  have hc(i:Fin 4):Continuous (fun t:ℝ=>fourContactW (contactX (p+t•v)) i):=by
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only[fourContactW,Fin.cases_zero]
      exact continuous_const.sub (continuous_finsetSum _ fun j _=>by
        change Continuous (fun t:ℝ=>p (.inl j)+t*v (.inl j))
        fun_prop)
    · change Continuous (fun t:ℝ=>p (.inl j)+t*v (.inl j))
      fun_prop
  have hEv:∀ᶠ t in 𝓝 (0:ℝ),∀i,0<fourContactW (contactX (p+t•v)) i:=
    eventually_all.2 fun i=>
      (hc i).continuousAt.eventually (lt_mem_nhds (by simpa using hp i))
  obtain ⟨ε,hε,hE⟩:=Metric.eventually_nhds_iff.1 hEv
  refine ⟨ε,hε,fun t ht=>hE ?_⟩
  simpa [Real.dist_eq] using ht

theorem fourContact_real_eq (n:Fin 4→ℤ)(p:FourContactParam){z:ℂ}(hz:‖z‖=1):
    contactRealValue (fourContactE n) p z=‖evalLaurent n (fourContactCoefficients (contactX p) (contactU p)) z‖^2:=by
  unfold contactRealValue contactComplexValue
  rw[fourContactE_actual n (contactX p) (contactU p) z (fun j=>cis_norm _) hz]
  exact Complex.ofReal_re _

theorem fourContact_active_convexHull {A B H:ℕ}(hn:normalizedTuple A B H)
    (p:FourContactParam)(hp:∀i,0<fourContactW (contactX p) i)
    (hOpt:circleNorm (fourTuple A B H) (fourContactCoefficients (contactX p) (contactU p))=
      (sidonConstant (fourTuple A B H))⁻¹):
    let E:=fourContactE (fourTuple A B H)
    let T:ℝ:=(sidonConstant (fourTuple A B H))⁻¹^2
    0∈convexHull ℝ (contactRealGradient E p '' {z∈unitCircle|contactRealValue E p z=T}):=by
  let n:=fourTuple A B H
  let E:=fourContactE n
  let T:ℝ:=(sidonConstant n)⁻¹^2
  let a:=fourContactCoefficients (contactX p) (contactU p)
  have hi:=fourTuple_injective hn.1 hn.2.1 hn.2.2.1
  have hS:=sidonConstant_pos (by decide:0<4) n hi
  have haNe (i:Fin 4):a i≠0:=by
    unfold a fourContactCoefficients
    rw[fourContactW_real]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hp i).ne') (by
      intro hh
      have hN:=fourContactV_norm (contactU p) (fun j=>cis_norm _) i
      simp[hh] at hN)
  have hK:IsCompact unitCircle:=by rw[unitCircle_eq_sphere];exact isCompact_sphere _ _
  have hFinite:{z∈unitCircle|contactRealValue E p z=T}.Finite:=by
    refine (actual_contact_active_finite hn a T (haNe 0) (haNe 3)).subset ?_
    intro z hz
    refine ⟨hz.1,?_⟩
    rw[←fourContact_real_eq n p hz.1]
    exact hz.2
  apply compact_envelope_active_convexHull hK (contactRealValue E) (contactRealGradient E p) p T
  · intro z hz
    rw[fourContact_real_eq n p hz]
    have H:=circleNorm_bound n a z hz
    rw[hOpt] at H
    exact pow_le_pow_left₀ (norm_nonneg _) H 2
  · exact hFinite
  · intro v
    exact Complex.continuous_re.comp_continuousOn (contactComplexValue_continuousOn E p v)
  · intro v
    let D:ℝ × ℂ→ℝ:=fun q=>∑j,contactRealGradient E (p+q.1•v) q.2 j*v j
    refine ⟨D,?_,?_,?_⟩
    · unfold D
      apply continuousOn_finsetSum
      intro j _
      apply ContinuousOn.mul _ continuousOn_const
      cases j with
      | inl j=>exact Complex.continuous_re.comp_continuousOn (contactComplexValue_continuousOn (E.partialR j) p v)
      | inr j=>
        have hC:=contactComplexValue_continuousOn (E.eulerU (some j)) p v
        exact Complex.continuous_re.comp_continuousOn (hC.mul (continuousOn_const (c:=Complex.I)))
    · intro z hz t
      apply contactReal_directional_derivative
      intro hh;have h:‖z‖=1:=hz;simp [hh] at h
    · intro z hz
      simp[D]
  · intro v
    obtain ⟨ε,hε,hP⟩:=contact_weight_path_positive p v hp
    refine ⟨ε,hε,fun t ht hte=>?_⟩
    let b:=fourContactCoefficients (contactX (p+t•v)) (contactU (p+t•v))
    have hm:coefficientMass b=1:=fourContact_mass _ fun i=>(hP t (by rwa[abs_of_pos ht]) i).le
    have hB:1≤sidonConstant n*circleNorm n b:=by
      obtain h:coefficientMass b≤sidonConstant n*circleNorm n b:=
        (sidonConstant_isLeast (by decide:0<4) n hi).1 b _ (circleNorm_bound n b)
      rwa[hm] at h
    have hL:(sidonConstant n)⁻¹≤circleNorm n b:=by
      rw[←one_div,div_le_iff₀ hS,mul_comm];exact hB
    obtain ⟨z,hz,hZ⟩:=circleNorm_attain n b
    refine ⟨z,hz,?_⟩
    rw[fourContact_real_eq n _ hz,hZ]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hS.le) hL 2

/-- The actual Carathéodory selection, with no more than six distinct
circle points and strictly positive weights. -/
theorem contact_caratheodory {S:Set ℂ}(G:ℂ→FourContactParam)(h:0∈convexHull ℝ (G '' S)):
    ∃m:ℕ,0<m∧m≤6∧∃z:Fin m→ℂ,∃w:Fin m→ℝ,
      Function.Injective z∧(∀i,z i∈S)∧(∀i,0<w i)∧∑i,w i=1∧∑i,w i•G (z i)=0:=by
  obtain ⟨ι,inst,g,w,hg,hAff,hw,hs,he⟩:=eq_pos_convex_span_of_mem_convexHull h
  letI:Fintype ι:=inst
  have hDim:=hAff.card_le_finrank_succ
  have hDim' := (Submodule.finrank_le (vectorSpan ℝ (Set.range g)))
  have hRank:Module.finrank ℝ FourContactParam=5:=by simp[FourContactParam,Module.finrank_pi]
  have h6:Fintype.card ι≤6:=by
    calc
      _≤Module.finrank ℝ (↥(vectorSpan ℝ (Set.range g)))+1:=hDim
      _≤Module.finrank ℝ FourContactParam+1:=Nat.add_le_add_right hDim' 1
      _=6:=by rw[hRank]
  have hN:0<Fintype.card ι:=by
    by_contra! hh
    have h0:Fintype.card ι=0:=by omega
    haveI:IsEmpty ι:=Fintype.card_eq_zero_iff.1 h0
    simp at hs
  have hZ(i:ι):∃z∈S,G z=g i:=hg ⟨i,rfl⟩
  choose z hz hG using hZ
  let e:=Fintype.equivFin ι
  refine ⟨Fintype.card ι,hN,h6,z∘e.symm,w∘e.symm,?_,?_,?_,?_,?_⟩
  · apply Function.Injective.comp _ e.symm.injective
    intro i j hij
    apply hAff.injective
    rw[←hG i,←hG j,hij]
  · exact fun i=>hz _
  · exact fun i=>hw _
  · simpa using (e.symm.sum_comp w).trans hs
  · have H:∑i:ι,w i•G (z i)=0:=by simp_rw[hG];exact he
    simpa[Function.comp_def] using (e.symm.sum_comp (fun i=>w i•G (z i))).trans H

end
end R533.Actual
