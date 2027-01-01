module
public import R587.ActualCornerSignBlocks
public import R587.ActualPaperCornerWaveProduct
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set Complex
open scoped CStarAlgebra ComplexOrder
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable {n k:ℕ}

def paperPolynomialScale (k:ℕ)(m:ℕ):ℝ:=
  if m=0 then 1 else (Real.sqrt (1+cornerSigma ((k:ℝ)⁻¹)))⁻¹*((cornerRoot ((k:ℝ)⁻¹))⁻¹)^m

theorem paperSignBlock_nodup {n:ℕ}(i:Fin n)(m:ℕ):
    ((allCornerSigns m).map (fun w=>w.map (fun b=>(i,!b)))).Nodup:=by
  apply (allCornerSigns_nodup m).map
  apply List.map_injective_iff.mpr
  intro a b h
  have H:=congrArg Prod.snd h
  simpa using H

theorem paperSignBlock_zero {n:ℕ}(i:Fin n):paperSignBlock i 0={[]}:=by simp [paperSignBlock,allCornerSigns]

theorem paperSignBlock_sum (D:SmallRadialProjection k)(i:Fin n)(m:ℕ):
    ∑w∈paperSignBlock i m,gapChoiceFactor D w false=
      ((allCornerSigns m).map (cornerWord (paperProjection n D).val (cornerOrient (paperFiniteU n k) i.val) ((k:ℝ)⁻¹))).sum:=by
  unfold paperSignBlock
  rw [List.sum_toFinset _ (paperSignBlock_nodup i m), List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply,paperCornerTokenWord_crosswalk,List.map_map]
  have he:((fun a:Fin n×Bool=>paperCornerToken a) ∘ fun b:Bool=>(i,!b))=(fun b:Bool=>(i.val,b)):=by
    funext b
    simp [Function.comp_def,paperCornerToken]
  rw [he,cornerTokenWord_same,one_div]

theorem actual_paper_polynomial_sign_expansion (D:SmallRadialProjection k)(i:Fin n)(m:ℕ):
    ((Polynomial.aeval (cornerPaperRadial n D i.val) (cornerScalarPoly (cornerSigma ((k:ℝ)⁻¹)) m):CornerType (paperProjection n D)):PaperVN n k)=
      paperPolynomialScale k m•(∑w∈paperSignBlock i m,gapChoiceFactor D w false):=by
  unfold cornerPaperRadial
  rw [actualCorner_aeval_P,actualCornerRadial_coe]
  cases m with
  | zero=>simp [cornerChebP,paperPolynomialScale,paperSignBlock_zero,gapChoiceFactor,paperGapElement_false]
  | succ m=>
    have hU₁:cornerOrient (paperFiniteU n k) i.val false*cornerOrient (paperFiniteU n k) i.val true=1:=(paperFiniteU n k i.val).property.2
    have hU₂:cornerOrient (paperFiniteU n k) i.val true*cornerOrient (paperFiniteU n k) i.val false=1:=(paperFiniteU n k i.val).property.1
    rw [cornerChebP_expansion _ _ (inv_pos.mpr D.k_pos) (by linarith [paperCorner_t_lt_one D]) (paperProjection n D).idem hU₁ hU₂ m,
      paperSignBlock_sum D i (m+1),paperPolynomialScale,if_neg (by omega)]

theorem gapChoiceFactor_concat (D:SmallRadialProjection k)(u v:List (Fin n×Bool))
    (hSep:∀a∈u,∀b∈v,a.1≠b.1):
    gapChoiceFactor D u false*gapChoiceFactor D v false=gapChoiceFactor D (u++v) false:=by
  simp only [paperCornerTokenWord_crosswalk,List.map_append]
  let Q:PaperVN n k:=(paperProjection n D).val
  have hQ:Q*Q=Q:=(paperProjection n D).idem
  cases u with
  | nil=>simpa only [List.map_nil,List.nil_append,cornerTokenWord] using cornerTokenWord_left Q hQ (paperFiniteU n k) (1/(k:ℝ)) (v.map paperCornerToken)
  | cons a u=>
    cases v with
    | nil=>simpa only [List.map_nil,List.append_nil,cornerTokenWord] using cornerTokenWord_right Q hQ (paperFiniteU n k) (1/(k:ℝ)) ((a::u).map paperCornerToken)
    | cons b v=>
      simp only [List.map_cons]
      apply cornerTokenWord_concat Q hQ (paperFiniteU n k)
      have hLast:((paperCornerToken a::u.map paperCornerToken).getLast (by simp))=paperCornerToken ((a::u).getLast (by simp)):=by
        change ((a::u).map paperCornerToken).getLast _ = paperCornerToken ((a::u).getLast _)
        exact List.getLast_map _
      rw [hLast]
      intro he
      have he':((a::u).getLast (by simp)).1=b.1:=Fin.ext he
      exact hSep _ (List.getLast_mem _) b (by simp) he'

theorem paperPrefixBlocks_product_sum (D:SmallRadialProjection k)(m:Fin n→ℕ){l:ℕ}(hl:l<n):
    ((∑w∈paperPrefixBlocks m l,gapChoiceFactor D w false):PaperVN n k)*
      (∑v∈paperSignBlock ⟨l,hl⟩ (m ⟨l,hl⟩),gapChoiceFactor D v false)=
      ∑w∈paperPrefixBlocks m (l+1),gapChoiceFactor D w false:=by
  classical
  rw [paperPrefixBlocks_succ m hl,Finset.sum_biUnion]
  · simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_image (fun a ha b hb he=>List.append_cancel_left he)]
    apply Finset.sum_congr rfl
    intro v hv
    apply gapChoiceFactor_concat D
    intro a ha b hb he
    have hA:=paperPrefixBlocks_label m hu a ha
    have hB: b.1=⟨l,hl⟩:=(paperSignBlock_mem _ _).mp hv |>.2 b hb
    rw [he,hB] at hA
    exact (lt_irrefl l hA)
  · intro u hu v hv hne
    exact paperPrefixBlocks_images_disjoint m hl hu hv hne

end PaperGenerator
end R587
