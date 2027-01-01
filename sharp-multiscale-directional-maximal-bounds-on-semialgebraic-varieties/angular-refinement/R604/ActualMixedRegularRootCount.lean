module
public import R604.ActualMixedPurePowerCount

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

/-- Invertible lower triangular differential of the augmenting map
(parameter, polynomial equations plus parameter times pure powers). -/
def regularPerturbBlockEquiv (A:E≃L[ℝ]E)(b:E):(ℝ×E)≃L[ℝ](ℝ×E) where
  toLinearEquiv:={
    toFun:=fun z=>(z.1,A z.2+z.1 • b)
    invFun:=fun z=>(z.1,A.symm (z.2-z.1 • b))
    left_inv:=by intro z;ext <;> simp
    right_inv:=by intro z;ext <;> simp
    map_add':=by
      intro z w
      apply Prod.ext
      · rfl
      · simp [map_add,add_smul];abel
    map_smul':=by
      intro c z
      apply Prod.ext
      · rfl
      · simp [map_smul,smul_add,mul_smul]
  }
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

theorem regularPerturb_map_derivative {F B:E→E}{x:E}
    (A:E≃L[ℝ]E)(hF:HasFDerivAt F A.toContinuousLinearMap x)
    (hB:DifferentiableAt ℝ B x):
    HasFDerivAt (fun z:ℝ×E=>(z.1,F z.2+z.1 • B z.2))
      (regularPerturbBlockEquiv A (B x)).toContinuousLinearMap (0,x):=by
  have hf:HasFDerivAt (fun z:ℝ×E=>F z.2)
      (A.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E)) (0,x):=
    hF.comp (0,x) (hasFDerivAt_snd (𝕜:=ℝ))
  have hb:=hB.hasFDerivAt.comp ((0:ℝ),x) (hasFDerivAt_snd (𝕜:=ℝ))
  have hd:= (hasFDerivAt_fst (𝕜:=ℝ) (p:=((0:ℝ),x))).smul hb
  have hh:=(hasFDerivAt_fst (𝕜:=ℝ) (p:=((0:ℝ),x))).prodMk (hf.add hd)
  convert hh using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · simp [regularPerturbBlockEquiv,add_comm]

/-- Every actual nondegenerate root persists under small analytic
perturbations by δB, with a genuine continuously varying root. -/
theorem actual_regular_root_perturbation {F B:E→E}{x:E}(A:E≃L[ℝ]E)
    (hRoot:F x=0)(hF:AnalyticAt ℝ F x)
    (hD:HasFDerivAt F A.toContinuousLinearMap x)
    (hB:AnalyticAt ℝ B x):
    ∃g:ℝ→E,g 0=x∧ContinuousAt g 0∧
      ∀ᶠδ in 𝓝 (0:ℝ),F (g δ)+δ • B (g δ)=0:=by
  let z:ℝ×E:=(0,x)
  let G:ℝ×E→ℝ×E:=fun w=>(w.1,F w.2+w.1 • B w.2)
  let L:=regularPerturbBlockEquiv A (B x)
  have hFst:AnalyticAt ℝ (fun w:ℝ×E=>w.1) z:=
    (ContinuousLinearMap.fst ℝ ℝ E).analyticAt z
  have hSnd:AnalyticAt ℝ (fun w:ℝ×E=>w.2) z:=
    (ContinuousLinearMap.snd ℝ ℝ E).analyticAt z
  have hG:AnalyticAt ℝ G z:=
    hFst.prod ((hF.comp hSnd).add (hFst.smul (hB.comp hSnd)))
  have hDG:HasFDerivAt G L.toContinuousLinearMap z:=
    regularPerturb_map_derivative A hD hB.differentiableAt
  have hStrict:HasStrictFDerivAt G L.toContinuousLinearMap z:=by
    rw [←hDG.fderiv]
    exact hG.hasStrictFDerivAt
  let H:=hStrict.localInverse G L z
  have hGz:G z=(0,0):=by simp [G,z,hRoot]
  have hH:AnalyticAt ℝ H (0,0):=by
    rw [←hGz]
    exact (hStrict.toOpenPartialHomeomorph G).analyticAt_symm'
      hStrict.mem_toOpenPartialHomeomorph_source hG hDG.fderiv
  let g:ℝ→E:=fun δ=>(H (δ,0)).2
  have hg:g 0=x:=by
    change (H (0,0)).2=x
    rw [←hGz]
    change (hStrict.localInverse G L z (G z)).2=x
    rw [hStrict.localInverse_apply_image]
  have hEmb:AnalyticAt ℝ (fun δ:ℝ=>(δ,(0:E))) 0:=analyticAt_id.prod analyticAt_const
  have hHE:AnalyticAt ℝ (fun δ:ℝ=>H (δ,0)) 0:=hH.comp (f:=fun δ:ℝ=>(δ,(0:E))) hEmb
  have hGA:AnalyticAt ℝ g 0:=
    ((ContinuousLinearMap.snd ℝ ℝ E).analyticAt (H (0,0))).comp (f:=fun δ:ℝ=>H (δ,0)) hHE
  have hRight:=hStrict.eventually_right_inverse
  rw [hGz] at hRight
  have hLocal:∀ᶠδ in 𝓝 (0:ℝ),G (H (δ,0))=(δ,0):=
    hEmb.continuousAt.tendsto.eventually hRight
  refine ⟨g,hg,hGA.continuousAt,?_⟩
  filter_upwards [hLocal] with δ hδ
  have hfst:(H (δ,0)).1=δ:=congrArg Prod.fst hδ
  have hs:F (H (δ,0)).2+(H (δ,0)).1 • B (H (δ,0)).2=0:=congrArg Prod.snd hδ
  rw [hfst] at hs
  exact hs

def actualPolynomialSystem {n:ℕ}(P:Fin n→MvPolynomial (Fin n) ℝ)(x:Ambient n):Ambient n:=
  WithLp.toLp 2 (fun i=>saEval (P i) x)

def actualPurePowerVector {n:ℕ}(K:Fin n→ℕ)(x:Ambient n):Ambient n:=
  WithLp.toLp 2 (fun i=>x i^(K i))

theorem actualPolynomialSystem_analytic {n:ℕ}(P:Fin n→MvPolynomial (Fin n) ℝ)(x:Ambient n):
    AnalyticAt ℝ (actualPolynomialSystem P) x:=by
  apply analyticAt_ambient_of_coord
  intro i
  exact analytic_saEval_of_coord id x (fun j=>ambientCoordinate_analytic j x) (P i)

theorem actualPurePowerVector_analytic {n:ℕ}(K:Fin n→ℕ)(x:Ambient n):
    AnalyticAt ℝ (actualPurePowerVector K) x:=by
  apply analyticAt_ambient_of_coord
  intro i
  exact (ambientCoordinate_analytic i x).pow (K i)

def actualRegularPolynomialRoots {n:ℕ}(P:Fin n→MvPolynomial (Fin n) ℝ):Set (Ambient n):=
  {x|actualPolynomialSystem P x=0∧
    ∃A:Ambient n≃L[ℝ]Ambient n,HasFDerivAt (actualPolynomialSystem P) A.toContinuousLinearMap x}

theorem actual_regular_polynomial_root_perturbation {n:ℕ}
    (P:Fin n→MvPolynomial (Fin n) ℝ)(K:Fin n→ℕ)(x:Ambient n)
    (hx:x∈actualRegularPolynomialRoots P):
    ∃g:ℝ→Ambient n,g 0=x∧ContinuousAt g 0∧
      ∀ᶠδ in 𝓝 (0:ℝ),∀i,saEval (P i) (g δ)+δ*(g δ i)^(K i)=0:=by
  obtain ⟨hRoot,A,hD⟩:=hx
  obtain ⟨g,hg,hCont,hE⟩:=actual_regular_root_perturbation A hRoot
    (actualPolynomialSystem_analytic P x) hD (actualPurePowerVector_analytic K x)
  refine ⟨g,hg,hCont,?_⟩
  filter_upwards [hE] with δ hδ i
  exact congrArg (fun z:Ambient n=>z i) hδ

end
end R604
