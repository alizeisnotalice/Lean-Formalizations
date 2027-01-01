module
public import R604.PublicPaperVocabulary
public import R604.HelperPlaneZariskiCone
public import R604.ActualPlaneSlopeCarrierDimension
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualConeSlice

theorem actual_cone_slice_complexity {n D:ℕ}{S:Set (Ambient n)}(hS:SemialgebraicComplexity D S)(p:Fin n):
    ∃E:ℕ,SemialgebraicComplexity E (actualConeSlice S p):=by
  obtain ⟨a,ha,hD,rfl⟩:=hS
  let B:=SAExpr.conj a (SAExpr.eqZero (MvPolynomial.X p-1))
  refine ⟨max B.size B.degree,B,le_max_left _ _,le_max_right _ _,?_⟩
  ext x
  simp [B,actualConeSlice,SAExpr.denotation,SAExpr.holds,sub_eq_zero]

theorem actual_cone_slice_dimension {n k:ℕ}{S:Set (Ambient n)}(hCone:actualRealCone S)
    (hDim:realDimensionLE S (k+1))(p:Fin n):realDimensionLE (actualConeSlice S p) k:=by
  intro j hj
  rintro ⟨e,hI⟩
  let U:=interior (coordinateProjection e '' actualConeSlice S p)
  have hU:IsOpen U:=isOpen_interior
  have hn:∀i:Fin j,e i≠p:=by
    intro i hi
    have hAll:∀y∈U,y i=1:=by
      intro y hy
      obtain ⟨x,hx,rfl⟩:=interior_subset hy
      change x (e i)=1
      rw [hi];exact hx.2
    let q:MvPolynomial (Fin j) ℝ:=MvPolynomial.X i-1
    have hq:q≠0:=by
      intro h
      have H:=congrArg (fun p:MvPolynomial (Fin j) ℝ=>saEval p 0) h
      simp [q,saEval] at H
    have hSub:U⊆{x|saEval q x=0}:=by
      intro y hy
      simp [q,saEval,hAll y hy]
    have hN:=hI.mono (interior_maximal hSub hU)
    rw [actualPolynomial_zero_emptyInterior q hq] at hN
    exact Set.not_nonempty_empty hN
  let f:Fin (j+1)↪Fin n:=⟨Fin.snoc e p,by
    intro a b h
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last=>rfl
      | cast i=>simp [Fin.snoc_last,Fin.snoc_castSucc] at h;exact (hn i h.symm).elim
    | cast i=>
      induction b using Fin.lastCases with
      | last=>simp [Fin.snoc_last,Fin.snoc_castSucc] at h;exact (hn i h).elim
      | cast l=>simp only [Fin.snoc_castSucc] at h;exact congrArg Fin.castSucc (e.injective h)⟩
  let Z:Set (Ambient (j+1)):={y| y (Fin.last j)≠0 ∧ (y (Fin.last j))⁻¹ • wallPrefix y∈U}
  have hZopen:IsOpen Z:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hcont:ContinuousAt (fun y:Ambient (j+1)=>(y (Fin.last j))⁻¹ • wallPrefix y) z:=
      (((ambientCoordCLM (Fin.last j)).continuous.continuousAt).inv₀ hz.1).smul
      ((cadFreeCoordinateCLM (Fin.castLEEmb (Nat.le_succ j))).continuous.continuousAt)
    exact Filter.inter_mem ((ambientCoordCLM (Fin.last j)).continuous.continuousAt.eventually_ne hz.1)
      (hcont.preimage_mem_nhds (hU.mem_nhds hz.2))
  have hZne:Z.Nonempty:=by
    obtain ⟨x,hx⟩:=hI
    refine ⟨concatAmbient x (scalarPoint 1),?_⟩
    have hlast:concatAmbient x (scalarPoint 1) (Fin.last j)=1:=by
      have he:Fin.last j=Fin.natAdd j (0:Fin 1):=Fin.ext rfl
      rw [he]; simp [concatAmbient,scalarPoint]
    change _≠0 ∧ _∈U
    rw [hlast,actual_concat_prefix,inv_one,one_smul]
    exact ⟨one_ne_zero,hx⟩
  have hSub:Z⊆coordinateProjection f '' S:=by
    intro y hy
    obtain ⟨x,hx,hX⟩:=interior_subset hy.2
    let r:=y (Fin.last j)
    refine ⟨r•x,hCone x hx.1 r,?_⟩
    ext i
    induction i using Fin.lastCases with
    | last =>
      change r*x (Fin.snoc (α:=fun _=>Fin n) (fun i=>e i) p (Fin.last j))=r
      rw [Fin.snoc_last,hx.2,mul_one]
    | cast l =>
      change r*x (Fin.snoc (α:=fun _=>Fin n) (fun i=>e i) p l.castSucc)=y l.castSucc
      rw [Fin.snoc_castSucc]
      have H:=congrArg (fun z:Ambient j=>z l) hX
      change x (e l)=r⁻¹*y (Fin.castAdd 1 l) at H
      rw [H,←mul_assoc,mul_inv_cancel₀ hy.1,one_mul]
      rfl
  have hJ:k+1<j+1:=by omega
  exact hDim (j+1) hJ ⟨f,hZne.mono (interior_maximal hSub hZopen)⟩

end
end R604
