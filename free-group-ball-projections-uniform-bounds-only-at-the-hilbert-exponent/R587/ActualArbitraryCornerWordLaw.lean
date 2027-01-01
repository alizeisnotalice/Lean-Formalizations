module
public import R587.OriginalScopeArbitraryVocabulary
public import R587.ActualArbitraryCornerExpansion
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open PaperGenerator Set
open scoped CStarAlgebra ComplexOrder ENNReal
universe u
variable {E J:Type u}[Group E][DecidableEq E][DecidableEq J]
variable {n:ℕ}

theorem gaps_injective {w:List (J×Bool)}{b:Bool}:
    Function.Injective (Choice.gaps (E:=E) (J:=J) (w:=w) (b:=b)):=by
  intro C
  induction C with
  | last g hg=>
    intro D he
    cases D with
    | last h hh=>
      change [g]=[h] at he
      have h0:g=h:=List.cons.inj he |>.1
      subst h
      rfl
  | @next a w b g hg C ih=>
    intro D he
    cases D with
    | next h hh D=>
      change g::C.gaps=h::D.gaps at he
      obtain ⟨h1,h2⟩:=List.cons.inj he
      subst h
      have he:=ih h2
      subst D
      rfl

theorem groupWord_injective {w:List (J×Bool)}{b:Bool}:
    Function.Injective (Choice.groupWord (E:=E) (J:=J) (w:=w) (b:=b)):=by
  intro C D h
  apply gaps_injective
  exact (C.groupWord_injective_data D h).2

theorem mappedWord_injective {f:Fin n→J}(hf:Function.Injective f):
    Function.Injective (fun w:List (Fin n×Bool)=>w.map (labeledToken f)):=
  List.map_injective_iff.mpr (labeledToken_injective hf)

theorem factor_disjoint {f:Fin n→J}(hf:Function.Injective f){w v:List (Fin n×Bool)}(hne:w≠v):
    Disjoint (choiceSet (E:=E) (w.map (labeledToken f)) false)
      (choiceSet (E:=E) (v.map (labeledToken f)) false):=by
  rw [Set.disjoint_left]
  rintro x ⟨C,rfl⟩ ⟨D,hD⟩
  exact hne (mappedWord_injective hf ((C.groupWord_injective_data D hD.symm).1))

def actualDegreeProduct (D:ProjectionData E)(f:Fin n→J)(m:Fin n→ℕ):GroupVNType (G E J):=
  ↑(freePrefixProduct (degreePoly D f m) n:CornerType (projected D))

theorem actualDegreeProduct_support (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (m:Fin n→ℕ):
    groupColumnSupported (actualDegreeProduct D f m)
      (⋃w∈paperPrefixBlocks m n,choiceSet (w.map (labeledToken f)) false):=by
  intro g hg
  change groupVNCoeffCLM g (actualDegreeProduct D f m)=0
  unfold actualDegreeProduct
  rw [degreePoly_prefix_expansion D hf m le_rfl]
  rw [show groupVNCoeffCLM g (prefixScale D m n•(∑w∈paperPrefixBlocks m n,factor D f w false))=
    prefixScale D m n•groupVNCoeffCLM g (∑w∈paperPrefixBlocks m n,factor D f w false) from
      (groupVNCoeffCLM g).toLinearMap.map_smul_of_tower _ _,map_sum]
  have h:∀w∈paperPrefixBlocks m n,groupVNCoeffCLM g (factor D f w false)=0:=by
    intro w hw
    apply gapFactor_support D
    intro he
    exact hg (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,he⟩⟩)
  simp [Finset.sum_eq_zero h]

theorem actualDegreeProduct_coeff (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (m:Fin n→ℕ){w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n)
    (C:Choice E J (w.map (labeledToken f)) false):
    groupVNCoeffCLM C.groupWord (actualDegreeProduct D f m)=
      prefixScale D m n•groupVNCoeffCLM C.groupWord (factor D f w false):=by
  unfold actualDegreeProduct
  rw [degreePoly_prefix_expansion D hf m le_rfl]
  rw [show groupVNCoeffCLM C.groupWord (prefixScale D m n•(∑w∈paperPrefixBlocks m n,factor D f w false))=
    prefixScale D m n•groupVNCoeffCLM C.groupWord (∑w∈paperPrefixBlocks m n,factor D f w false) from
      (groupVNCoeffCLM C.groupWord).toLinearMap.map_smul_of_tower _ _,map_sum]
  congr 1
  apply Finset.sum_eq_single_of_mem w hw
  intro v hv hne
  apply gapFactor_support D
  intro h
  exact Set.disjoint_left.mp (factor_disjoint (E:=E) hf hne.symm) ⟨C,rfl⟩ h

theorem polyScale_pos (D:ProjectionData E)(m:ℕ):0<polyScale D m:=by
  unfold polyScale
  split_ifs
  · norm_num
  · apply mul_pos
    · apply inv_pos.mpr
      apply Real.sqrt_pos.mpr
      linarith [cornerSigma_nonneg D.t_pos D.t_lt_one]
    · exact pow_pos (inv_pos.mpr (cornerRoot_pos D.t_pos (by linarith [D.t_lt_one]))) _

theorem prefixScale_pos (D:ProjectionData E)(m:Fin n→ℕ)(l:ℕ):0<prefixScale D m l:=by
  induction l with
  | zero=>norm_num [prefixScale]
  | succ l ih=>
    rw [prefixScale]
    apply mul_pos ih
    split_ifs
    · exact polyScale_pos D _
    · norm_num

def skeletonMass (D:ProjectionData E)(f:Fin n→J)(m:Fin n→ℕ)(w:List (Fin n×Bool)):ℝ:=
  (prefixScale D m n)^2*choiceMass D (w.map (labeledToken f)) false

theorem skeletonMass_pos (D:ProjectionData E)(f:Fin n→J)(m:Fin n→ℕ)(w:List (Fin n×Bool)):
    0<skeletonMass D f m w:=
  mul_pos (pow_pos (prefixScale_pos D m n) _) (choiceMass_pos D _ _)

theorem actual_skeleton_coeff_squared (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (m:Fin n→ℕ){w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n)
    (C:Choice E J (w.map (labeledToken f)) false):
    ‖groupVNCoeffCLM C.groupWord (actualDegreeProduct D f m)‖^2=
      skeletonMass D f m w*C.weight D:=by
  rw [actualDegreeProduct_coeff D hf m hw C,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change _=_
  rw [show factor D f w false=gapFactor D (w.map (labeledToken f)) false from rfl,gapFactor_sq_mass]
  unfold skeletonMass
  ring

theorem actual_skeleton_total_mass (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (m:Fin n→ℕ){w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n):
    HasSum (fun C:Choice E J (w.map (labeledToken f)) false=>
      ‖groupVNCoeffCLM C.groupWord (actualDegreeProduct D f m)‖^2) (skeletonMass D f m w):=by
  simp_rw [actual_skeleton_coeff_squared D hf m hw]
  simpa using (choiceWeight_hasSum D (w.map (labeledToken f)) false).mul_left (skeletonMass D f m w)

theorem actual_conditional_skeleton (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (m:Fin n→ℕ){w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n)
    (C:Choice E J (w.map (labeledToken f)) false):
    ‖groupVNCoeffCLM C.groupWord (actualDegreeProduct D f m)‖^2/
      (∑'T:Choice E J (w.map (labeledToken f)) false,‖groupVNCoeffCLM T.groupWord (actualDegreeProduct D f m)‖^2)
      =C.weight D:=by
  rw [(actual_skeleton_total_mass D hf m hw).tsum_eq,actual_skeleton_coeff_squared D hf m hw,
    mul_comm,mul_div_cancel_right₀ _ (skeletonMass_pos D f m w).ne']

/- Ordered flags: each includes the initial gap's law and ends with
the terminal gap's law. At adjacent inverse u letters the flag is true. -/
-- Definition is in the shared original-scope vocabulary.

theorem gaps_length {w:List (J×Bool)}{b:Bool}(C:Choice E J w b):
    C.gaps.length=w.length+1:=by
  induction C with
  | last=>rfl
  | next _ _ _ ih=>simp [Choice.gaps,ih,Nat.add_comm]

theorem gapFlags_length (w:List (J×Bool))(b:Bool):(flags w b).length=w.length+1:=by
  induction w generalizing b with
  | nil=>rfl
  | cons a w ih=>simp [flags,ih,Nat.add_comm]

theorem choiceWeight_product (D:ProjectionData E){w:List (J×Bool)}{b:Bool}(C:Choice E J w b):
    C.weight D=(List.zipWith (gapWeight D) (flags w b) C.gaps).prod:=by
  induction C with
  | last g h=>simp [Choice.weight,Choice.gaps,flags]
  | next g h C ih=>simp [Choice.weight,Choice.gaps,flags,ih]

/-- Literal arbitrary-E projection word-law theorem. Every group
coefficient is on an exact signed skeleton with the prescribed count.
For each such skeleton, the actual normalized conditional law is the
product of the individual squared gap measures, including endpoints.
The factorization is on every admissible gap vector (disallowed
inverse-identity gaps have zero centered probability). -/
theorem actual_arbitrary_degree_word_law (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (m:Fin n→ℕ):
    (∀g:G E J,groupVNCoeffCLM g (actualDegreeProduct D f m)≠0 →
      ∃w:List (Fin n×Bool),w∈paperPrefixBlocks m n ∧
        (∀i:Fin n,(w.filter (fun a=>a.1=i)).length=m i) ∧
        ∃C:Choice E J (w.map (labeledToken f)) false,C.groupWord=g) ∧
    (∀w∈paperPrefixBlocks m n,
      ∃A:ℝ,0<A ∧
        HasSum (fun C:Choice E J (w.map (labeledToken f)) false=>
          ‖groupVNCoeffCLM C.groupWord (actualDegreeProduct D f m)‖^2) A ∧
        ∀C:Choice E J (w.map (labeledToken f)) false,
          ‖groupVNCoeffCLM C.groupWord (actualDegreeProduct D f m)‖^2/A=
          (List.zipWith (gapWeight D) (flags (w.map (labeledToken f)) false) C.gaps).prod):=by
  constructor
  · intro g hg
    have h:g∈⋃w∈paperPrefixBlocks m n,choiceSet (w.map (labeledToken f)) false:=by
      by_contra hn
      exact hg (actualDegreeProduct_support D hf m g hn)
    obtain ⟨w,hw⟩:=mem_iUnion.mp h
    obtain ⟨hm,hw⟩:=mem_iUnion.mp hw
    obtain ⟨C,hC⟩:=hw
    refine ⟨w,hm,?_,C,hC⟩
    intro i
    simpa [paperBlockFilter,i.isLt] using paperPrefixBlocks_count m hm i
  · intro w hw
    refine ⟨skeletonMass D f m w,skeletonMass_pos D f m w,actual_skeleton_total_mass D hf m hw,?_⟩
    intro C
    rw [←choiceWeight_product]
    exact (actual_skeleton_total_mass D hf m hw).tsum_eq ▸ actual_conditional_skeleton D hf m hw C

end ArbitraryGap
end R587
