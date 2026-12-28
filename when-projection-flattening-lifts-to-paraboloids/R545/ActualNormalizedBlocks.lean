module
public import R545.ActualBlockSlice
public import R543.ActualPerturbedProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace InnerProduct
noncomputable section
set_option maxHeartbeats 6000000

def normalizedBlocks {d n b:ℕ}(P:Fin b → EVec d→L[ℝ] EVec n):Prop :=
  ∑i, (P i).comp (ContinuousLinearMap.adjoint (P i))=ContinuousLinearMap.id ℝ (EVec n)

theorem normalizedBlocks_sum_sq {d n b:ℕ}(P:Fin b → EVec d→L[ℝ] EVec n)
    (hP:normalizedBlocks P) (θ:EVec n):
    ∑i,‖(ContinuousLinearMap.adjoint (P i)) θ‖^2=‖θ‖^2:=by
  have hEq:∑i,P i ((ContinuousLinearMap.adjoint (P i)) θ)=θ:=by
    have hh:=congrArg (fun A:EVec n→L[ℝ] EVec n=>A θ) hP
    simpa only [_root_.sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using hh
  calc
    _ = ∑i,⟪θ,P i ((ContinuousLinearMap.adjoint (P i)) θ)⟫:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw[←ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
    _ = _:=by rw[←inner_sum,hEq,real_inner_self_eq_norm_sq]

theorem normalizedBlocks_opNorm {d n b:ℕ}(P:Fin b → EVec d→L[ℝ] EVec n)
    (hP:normalizedBlocks P) (i:Fin b):‖P i‖ ≤ 1:=by
  rw[←ContinuousLinearMap.adjoint.norm_map (P i)]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro θ
  have hh:‖(ContinuousLinearMap.adjoint (P i)) θ‖^2 ≤ ‖θ‖^2:=by
    rw[←normalizedBlocks_sum_sq P hP θ]
    exact Finset.single_le_sum (fun j _=>sq_nonneg ‖(ContinuousLinearMap.adjoint (P j)) θ‖) (Finset.mem_univ i)
  simpa only[one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg θ)).mp hh

theorem normalizedBlocks_normal {d n b:ℕ}(hb:0 < b) (P:Fin b → EVec d→L[ℝ] EVec n)
    (hP:normalizedBlocks P) (θ:EVec n) (hθ:‖θ‖=1):
    ∃i:Fin b,1/(Real.sqrt (b:ℝ)) ≤ ‖(ContinuousLinearMap.adjoint (P i)) θ‖:=by
  by_contra! h
  letI : Nonempty (Fin b):=⟨⟨0,hb⟩⟩
  have hb':0 < (b:ℝ):=by exact_mod_cast hb
  have hs:0 < Real.sqrt (b:ℝ):=Real.sqrt_pos.2 hb'
  have hsq:∀i:Fin b,‖(ContinuousLinearMap.adjoint (P i)) θ‖^2 < (1/Real.sqrt (b:ℝ))^2:=fun i=>
    pow_lt_pow_left₀ (h i) (norm_nonneg _) (by norm_num)
  have hsum:∑i,‖(ContinuousLinearMap.adjoint (P i)) θ‖^2 < ∑_:Fin b,(1/Real.sqrt (b:ℝ))^2:=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>hsq i)
  rw[normalizedBlocks_sum_sq P hP,hθ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hright:(b:ℝ)*(1/Real.sqrt (b:ℝ))^2=1:=by
    rw[div_pow,one_pow,Real.sq_sqrt hb'.le];field_simp
  rw[hright] at hsum
  norm_num at hsum

def blockSum {d n b:ℕ}(P:Fin b → EVec d→L[ℝ] EVec n) (E:Fin b → EVec d → EVec n)
    (x:Fin b → EVec d):EVec n:=∑i,(P i (x i)+E i (x i))

def blockSlice {d n b:ℕ}(P:Fin (b+1) → EVec d→L[ℝ] EVec n) (E:Fin (b+1) → EVec d → EVec n)
    (i:Fin (b+1)) (z:Fin b → EVec d) (x:EVec d):EVec n:=
    P i x+E i x+∑j:Fin b,(P (i.succAbove j) (z j)+E (i.succAbove j) (z j))

theorem blockSlice_eq {d n b:ℕ}(P:Fin (b+1) → EVec d→L[ℝ] EVec n) (E:Fin (b+1) → EVec d → EVec n)
    (i:Fin (b+1)) (z:Fin b → EVec d) (x:EVec d):
    blockSum P E ((MeasurableEquiv.piFinSuccAbove (fun _:Fin (b+1)=>EVec d) i).symm (x,z))=
      blockSlice P E i z x:=by
  unfold blockSum blockSlice
  rw[Fin.sum_univ_succAbove _ i]
  simp[MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Actual row-normalized finite product of arbitrary compact input laws:
the chosen large-normal block is selected before all other variables. -/
theorem actual_normalized_block_ANC {d n b:ℕ}
    (μ:Fin (b+1) → Measure (EVec d))[∀i,IsProbabilityMeasure (μ i)]
    (K:Fin (b+1) → Set (EVec d)) (hK:∀i,IsCompact (K i)) (hFull:∀i,μ i (K i)ᶜ=0)
    {ell:NNReal}{ρ C r₀:ℝ}(hell:(ell:ℝ) ≤ 1) (hρ:0 < ρ) (hC:1 ≤ C)
    (hpert:∀i,∀(e:EVec d),‖e‖=1 → ∀ (b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → ∀ (z:EVec d) (r t:ℝ), 0 < r → r ≤ r₀ → 0 < t → t < 1 → μ i (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ i (ball z (2*r)))
    (P:Fin (b+1) → EVec d→L[ℝ] EVec n) (hP:normalizedBlocks P)
    (E:Fin (b+1) → EVec d → EVec n)
    (hE:∀i x y,dist (E i x) (E i y) ≤ (ell:ℝ)/(2*Real.sqrt (b+1:ℝ))*dist x y):
    wideEuclideanANC ((Measure.pi μ).map (blockSum P E)) 6 r₀
      (fun t=>C*(Real.sqrt (b+1:ℝ)*t)^ρ*(9:ℝ)^d):=by
  have hb:0 < (b+1:ℝ):=by positivity
  have hs:0 < Real.sqrt (b+1:ℝ):=Real.sqrt_pos.2 hb
  have hs1:1 ≤ Real.sqrt (b+1:ℝ):=by
    calc
      (1:ℝ)=Real.sqrt 1:=Real.sqrt_one.symm
      _ ≤ _:=Real.sqrt_le_sqrt (by linarith [show 0≤(b:ℝ) by positivity])
  have EL (i:Fin (b+1)):LipschitzWith 1 (E i):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh:(ell:ℝ)/(2*Real.sqrt (b+1:ℝ))≤1:=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [hell,hs1])
    simpa using (hE i x y).trans (mul_le_mul_of_nonneg_right hh dist_nonneg)
  have hH:Measurable (blockSum P E):=by
    unfold blockSum
    exact (continuous_finsetSum _ (fun i _=>((P i).continuous.add (EL i).continuous).comp (continuous_apply i))).measurable
  intro z r hr hr₀ t ht ht1 θ hθ a
  obtain ⟨i,hi⟩:=normalizedBlocks_normal (by omega : 0 < b+1) P hP θ hθ
  let equiv:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (b+1)=>EVec d) i
  let ν:=Measure.pi (fun j:Fin b=>μ (i.succAbove j))
  let A:=ball z r∩euclideanSlab θ a (t*r)
  let V:=ball z (6*r)
  have hA:MeasurableSet A:=measurableSet_ball.inter (euclideanSlab_measurable _ _ _)
  have hV:MeasurableSet V:=measurableSet_ball
  have hM:Measure.map equiv.symm ((μ i).prod ν)=Measure.pi μ:=
    ((measurePreserving_piFinSuccAbove μ i).symm equiv).map_eq
  change ((Measure.pi μ).map (blockSum P E)) A ≤ _ * ((Measure.pi μ).map (blockSum P E)) V
  rw[Measure.map_apply hH hA,Measure.map_apply hH hV,←hM,
    Measure.map_apply equiv.symm.measurable (hH hA),Measure.map_apply equiv.symm.measurable (hH hV),
    Measure.prod_apply_symm (equiv.symm.measurable (hH hA)),
    Measure.prod_apply_symm (equiv.symm.measurable (hH hV))]
  rw[←lintegral_const_mul _ (measurable_measure_prodMk_right (μ:=μ i) (equiv.symm.measurable (hH hV)))]
  apply lintegral_mono
  intro y
  let F:=blockSlice P E i y
  have hF:LipschitzWith 2 F:=by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    have h:= (P i).le_opNorm (x-x')
    rw[map_sub,←dist_eq_norm,←dist_eq_norm] at h
    have h1:dist (P i x) (P i x') ≤ dist x x':=
      h.trans (by simpa using mul_le_mul_of_nonneg_right (normalizedBlocks_opNorm P hP i) dist_nonneg)
    have h2:dist (E i x) (E i x') ≤ dist x x':=by simpa using (EL i).dist_le_mul x x'
    change dist (F x) (F x') ≤ _
    dsimp[F,blockSlice]
    rw[dist_add_right]
    exact (dist_add_add_le _ _ _ _).trans (by linarith)
  let v:EVec d:=(ContinuousLinearMap.adjoint (P i)) θ
  let s:ℝ:=‖v‖
  let κ:ℝ:=1/Real.sqrt (b+1:ℝ)
  have hκ:0 < κ:=by dsimp[κ];positivity
  have hκs:κ ≤ s:=by simpa [κ,s,v] using hi
  have hs':0 < s:=hκ.trans_le hκs
  let e:EVec d:=s⁻¹ • v
  have he:‖e‖=1:=by dsimp[e];rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hs'.ne']
  let err:EVec d → ℝ:=fun x=>⟪θ,E i x⟫/s
  have herr:LipschitzWith ell err:=by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    have hh:=abs_real_inner_le_norm θ (E i x-E i x')
    rw[hθ,one_mul,inner_sub_right,←dist_eq_norm] at hh
    change |err x-err x'| ≤ _
    dsimp[err]
    rw[←sub_div,abs_div,abs_of_pos hs',div_le_iff₀ hs']
    have hsmall: (ell:ℝ)/(2*Real.sqrt (b+1:ℝ)) ≤ (ell:ℝ)*s:=by
      have h0:(ell:ℝ)/(2*Real.sqrt (b+1:ℝ)) ≤ (ell:ℝ)*κ:=by
        dsimp[κ];field_simp[hs.ne'];nlinarith
      exact h0.trans (mul_le_mul_of_nonneg_left hκs (by positivity))
    exact hh.trans ((hE i x x').trans (by
      simpa only[mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right hsmall (dist_nonneg (x:=x) (y:=x'))))
  let c:ℝ:=(⟪θ,∑j:Fin b,(P (i.succAbove j) (y j)+E (i.succAbove j) (y j))⟫-a)/s
  have hEq (x:EVec d):⟪θ,F x⟫-a=s*affinePerturbed e c err x:=by
    dsimp[F,blockSlice,e,c,err,affinePerturbed,v]
    rw[inner_add_right,inner_add_right,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
    field_simp[hs'.ne'] <;> ring
  have eqA:((fun x=>(x,y))⁻¹' (equiv.symm⁻¹' ((blockSum P E)⁻¹' A)))=F⁻¹'A:=by
    ext x;change blockSum P E (equiv.symm (x,y))∈A ↔ F x∈A
    rw[blockSlice_eq]
  have eqV:((fun x=>(x,y))⁻¹' (equiv.symm⁻¹' ((blockSum P E)⁻¹' V)))=F⁻¹'V:=by
    ext x;change blockSum P E (equiv.symm (x,y))∈V ↔ F x∈V
    rw[blockSlice_eq]
  change (μ i) ((fun x=>(x,y))⁻¹' (equiv.symm⁻¹' ((blockSum P E)⁻¹' A)))≤
    ENNReal.ofReal (C*(Real.sqrt (b+1:ℝ)*t)^ρ*(9:ℝ)^d)*
      (μ i) ((fun x=>(x,y))⁻¹' (equiv.symm⁻¹' ((blockSum P E)⁻¹' V)))
  rw[eqA,eqV]
  have hh:=actual_block_slice (μ i) (K i) (hK i) (hFull i) hρ hC (hpert i)
    F hF θ hθ e he err herr c a hs' hκ hκs hEq z hr hr₀ ht ht1
  simpa [A,V,κ,div_eq_mul_inv,mul_comm t,hs.ne'] using hh

end
end R545.Actual
