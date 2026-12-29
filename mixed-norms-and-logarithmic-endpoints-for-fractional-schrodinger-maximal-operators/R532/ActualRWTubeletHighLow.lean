module
public import R532.ActualRWTubeletRowCount

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwTubeletActive (δ w:ℝ)(U W V:ℕ)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β:ℝ)(B:ℤ×ℤ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  (rwTubeletPatch δ w U W P T B).filter
    (fun a=>2≤(rwTubeletRichParents δ w U W V P v β a.1 B a.2).card)

def rwTubeletT (U:ℕ)(T:Finset (ℤ×ℤ))(B:ℤ×ℤ):Finset (ℤ×ℤ):=
  (T.filter (fun t=>rwParent U t=B)).image (rwTubeRemainder U)

def rwTubeletAggWeight (J:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(v:((ℤ×ℤ)×(ℤ×ℤ))→ℝ)(u:ℤ×ℤ):ℝ:=
  ∑a∈J.filter (fun a=>a.2=u),v a

def rwTubeletIncidence (J:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(T:Finset (ℤ×ℤ))
    (v:((ℤ×ℤ)×(ℤ×ℤ))→ℝ)(w L:ℝ):ℝ:=
  ∑a∈J,v a*((T.filter (fun t=>|rwCornerResidual w a.2 t| ≤L*w)).card:ℝ)

theorem rwTubeletIncidence_aggregation (J:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(T:Finset (ℤ×ℤ))
    (v:((ℤ×ℤ)×(ℤ×ℤ))→ℝ)(w L:ℝ):
    rwTubeletIncidence J T v w L=
      ∑u∈J.image Prod.snd,rwTubeletAggWeight J v u*((T.filter (fun t=>|rwCornerResidual w u t| ≤L*w)).card:ℝ):=by
  unfold rwTubeletIncidence rwTubeletAggWeight
  rw [←Finset.sum_fiberwise_of_maps_to (s:=J) (t:=J.image Prod.snd) (g:=Prod.snd)
    (fun p hp=>Finset.mem_image_of_mem _ hp)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem rwTubeletAgg_square (J:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(v:((ℤ×ℤ)×(ℤ×ℤ))→ℝ)
    (hMultiplicity:∀u,(J.filter (fun a=>a.2=u)).card≤11):
    (∑u∈J.image Prod.snd,(rwTubeletAggWeight J v u)^2)≤11*(∑a∈J,(v a)^2):=by
  conv_rhs => rw [←Finset.sum_fiberwise_of_maps_to (s:=J) (t:=J.image Prod.snd) (g:=Prod.snd)
    (fun p hp=>Finset.mem_image_of_mem _ hp),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  unfold rwTubeletAggWeight
  have H:=sq_sum_le_card_mul_sum_sq (s:=J.filter (fun a=>a.2=u)) (f:=v)
  exact H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMultiplicity u)
    (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))

theorem rwTubeletT_card (U:ℕ)(T:Finset (ℤ×ℤ))(B:ℤ×ℤ):
    (rwTubeletT U T B).card=(T.filter (fun t=>rwParent U t=B)).card:=by
  unfold rwTubeletT
  exact Finset.card_image_of_injOn
    (fun t ht s hs h=>rwTubeRemainder_inj (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hs).2 h)

theorem rwTubeletT_total (U:ℕ)(T:Finset (ℤ×ℤ)):
    (∑B∈T.image (rwParent U),(rwTubeletT U T B).card)=T.card:=by
  simp_rw [rwTubeletT_card]
  exact (Finset.card_eq_sum_card_image (rwParent U) T).symm

/-- The true high-low integral inequality after collapsing the bounded
number of original spatial patches represented by each normalized cell. -/
theorem rwTubelet_highlow_single:
    ∃A B:ℝ,0<A∧0<B∧∀δ>0,∀w>0,∀U W V S:ℕ,0<U→0<W→0<S→
      (U:ℝ)*w=1→(W:ℝ)*δ=w→∀P T:Finset (ℤ×ℤ),∀v:ℤ×ℤ→ℝ,∀β:ℝ,∀C:ℤ×ℤ,
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      |((U:ℝ)*δ)*C.1| ≤1→
      let J:=rwTubeletActive δ w U W V P T v β C
      let L:=rwTubeletT U T C
      let N(a:(ℤ×ℤ)×(ℤ×ℤ)):ℝ:=(rwTubeletRichParents δ w U W V P v β a.1 C a.2).card
      rwTubeletIncidence J L N w 15 ≤A*Real.sqrt (((S:ℝ)/w)*L.card*∑a∈J,(N a)^2)+
        B/(S:ℝ)*rwTubeletIncidence J L N w ((S:ℝ)+2):=by
  obtain ⟨A,B,hA,hB,H⟩:=rw_actual_residual_high_low
  refine ⟨A*Real.sqrt 11,B,by positivity,hB,?_⟩
  intro δ hδ w hw U W V S hU hW hS hUw hScale P T v β C hP hC
  let J:=rwTubeletActive δ w U W V P T v β C
  let L:=rwTubeletT U T C
  let N(a:(ℤ×ℤ)×(ℤ×ℤ)):ℝ:=(rwTubeletRichParents δ w U W V P v β a.1 C a.2).card
  let F:=J.image Prod.snd
  let g:=rwTubeletAggWeight J N
  have hg:∀u∈F,0≤g u:=fun u hu=>Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
  have hF:∀u∈F,rwCell w u⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ):=by
    intro u hu
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hu
    obtain ⟨haP,_⟩:=Finset.mem_filter.mp ha
    obtain ⟨haI,_⟩:=Finset.mem_filter.mp haP
    obtain ⟨p,hp,hEq⟩:=Finset.mem_image.mp haI
    have hU':rwTubeletLabel δ w U C p=u:=(congrArg Prod.snd hEq).trans he
    rw [←hU']
    exact rwTubeletLabel_strip hδ hw hU hUw C (hP p hp)
  have hL:∀t∈L,|w*t.1| ≤1:=by
    intro t ht
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
    exact rwTubeRemainder_slope hw hU hUw a
  have hM:∀u,(J.filter (fun a=>a.2=u)).card≤11:=fun u=>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (rwTubeletPatch_label_multiplicity hδ hw hU hW hUw hScale P T C u hC)
  have hSq:=rwTubeletAgg_square J N hM
  have hE:=H w hw S hS F L g hg hF hL
  change (∑u∈F,g u*((L.filter (fun t=>|rwCornerResidual w u t| ≤15*w)).card:ℝ))≤
    A*Real.sqrt (((S:ℝ)/w)*L.card*∑u∈F,(g u)^2)+
      B/(S:ℝ)*(∑u∈F,g u*((L.filter (fun t=>|rwCornerResidual w u t| ≤((S:ℝ)+2)*w)).card:ℝ)) at hE
  rw [←rwTubeletIncidence_aggregation J L N w 15,←rwTubeletIncidence_aggregation J L N w ((S:ℝ)+2)] at hE
  apply hE.trans
  apply add_le_add _ le_rfl
  have hQ:0≤((S:ℝ)/w)*L.card:=by positivity
  have hS':0≤∑a∈J,(N a)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hC':((S:ℝ)/w)*L.card*(11*∑a∈J,(N a)^2)=
    11*(((S:ℝ)/w)*L.card*∑a∈J,(N a)^2):=by ring
  have hB':=mul_le_mul_of_nonneg_left hSq hQ
  rw [hC'] at hB'
  have hR:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB') hA.le
  rw [Real.sqrt_mul (by norm_num : 0≤(11:ℝ)),←mul_assoc] at hR
  exact hR

end
end R532
