module
public import R532.ActualRWPushforwardWeights

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwTubeletLowRows (δ w:ℝ)(U W V S:ℕ)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β:ℝ)(t:ℤ×ℤ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  (rwTubeletActive δ w U W V P T v β (rwParent U t)).filter
    (fun a=>|rwCornerResidual w a.2 (rwTubeRemainder U t)| ≤((S:ℝ)+2)*w)

def rwTubeletLowMultiplicity (δ w:ℝ)(U W V S:ℕ)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β:ℝ)(t q:ℤ×ℤ):ℕ:=
  ((rwTubeletLowRows δ w U W V S P T v β t).filter
    (fun a=>q∈rwTubeletRichParents δ w U W V P v β a.1 (rwParent U t) a.2)).card

theorem rwTubeletLowMultiplicity_bound {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K S:ℕ}
    (hV:0<V)(hK:0<K)(hScale:((V*K:ℕ):ℝ)*δ=w)(hS:4≤S)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β:ℝ)(t q:ℤ×ℤ):
    rwTubeletLowMultiplicity δ w U (V*K) V S P T v β t q≤7*S:=by
  let F:=(rwTubeletLowRows δ w U (V*K) V S P T v β t).filter
    (fun a=>q∈rwTubeletRichParents δ w U (V*K) V P v β a.1 (rwParent U t) a.2)
  let Q:=rwParent K q
  let A:=F.image Prod.snd
  have hQ:∀a∈F,a.1=Q:=by
    intro a ha
    obtain ⟨haL,hq⟩:=Finset.mem_filter.mp ha
    obtain ⟨hqI,_⟩:=Finset.mem_filter.mp hq
    obtain ⟨p,hp,hpr⟩:=Finset.mem_image.mp hqI
    obtain ⟨hpP,hpQ,hpu⟩:=Finset.mem_filter.mp hp
    rw [←hpQ,←rwParent_compose hV hK,hpr]
  have hCard:A.card=F.card:=Finset.card_image_of_injOn (fun a ha b hb h=>Prod.ext ((hQ a ha).trans (hQ b hb).symm) h)
  have hW:0<V*K:=Nat.mul_pos hV hK
  have hX:∀u∈A,u.1=Q.1:=by
    intro u hu
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨haL,hq⟩:=Finset.mem_filter.mp ha
    obtain ⟨hqI,_⟩:=Finset.mem_filter.mp hq
    obtain ⟨p,hp,hpr⟩:=Finset.mem_image.mp hqI
    obtain ⟨hpP,hpQ,hpu⟩:=Finset.mem_filter.mp hp
    rw [←hpu]
    exact rwTubeletLabel_x hδ hw hW hScale (hpQ.trans (hQ a ha))
  have hY:∀u∈A,|rwCornerResidual w u (rwTubeRemainder U t)| ≤((S:ℝ)+2)*w:=by
    intro u hu
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have H:=rwResidual_row_card hw A Q.1 (rwTubeRemainder U t) (show 0≤(S:ℝ)+2 by positivity) hX hY
  rw [hCard] at H
  have hSr:4≤(S:ℝ):=by exact_mod_cast hS
  have H':(F.card:ℝ)≤7*(S:ℝ):=by linarith only [H,hSr]
  exact_mod_cast H'

theorem rwTubeletLowMultiplicity_mass {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K S R:ℕ}
    (hU:0<U)(hUw:(U:ℝ)*w=1)(hS:4≤S)(hR:0<R)(hVR:S*R=V)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)(β:ℝ)(t q:ℤ×ℤ)(hT:|δ*t.1| ≤1):
    β*(rwTubeletLowMultiplicity δ w U (V*K) V S P T v β t q:ℝ)≤
      rwFourCoarseMass (P.image (rwParent S)) (rwWeightedParentMass P v S) ((S:ℝ)*δ) R (rwParent S t) q:=by
  let W:=V*K
  let F:=(rwTubeletLowRows δ w U W V S P T v β t).filter
    (fun a=>q∈rwTubeletRichParents δ w U W V P v β a.1 (rwParent U t) a.2)
  let B:=rwParent U t
  let f(p:ℤ×ℤ):((ℤ×ℤ)×(ℤ×ℤ)):=(rwParent W p,rwTubeletLabel δ w U B p)
  let A:=P.filter (fun p=>rwParent V p=q∧f p∈F)
  have hMap:∀p∈A,f p∈F:=fun p hp=>(Finset.mem_filter.mp hp).2.2
  have hMass:∀a∈F,β≤rwWeightedParentMass (rwTubeletPointSet δ w U W P a.1 B a.2) v V q:=
    fun a ha=>(Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
  have hSum: (∑a∈F,rwWeightedParentMass (rwTubeletPointSet δ w U W P a.1 B a.2) v V q)=
    ∑p∈A,v p:=by
    rw [←Finset.sum_fiberwise_of_maps_to hMap]
    apply Finset.sum_congr rfl
    intro a ha
    have he:(rwTubeletPointSet δ w U W P a.1 B a.2).filter (fun p=>rwParent V p=q)=
      A.filter (fun p=>f p=a):=by
      ext p
      simp only [rwTubeletPointSet,Finset.mem_filter,A]
      constructor
      · rintro ⟨⟨hp,hQ,hU⟩,hq⟩
        have hE:f p=a:=Prod.ext hQ hU
        exact ⟨⟨hp,hq,hE.symm ▸ ha⟩,hE⟩
      · rintro ⟨⟨hp,hq,hF⟩,hE⟩
        exact ⟨⟨hp,congrArg Prod.fst hE,congrArg Prod.snd hE⟩,hq⟩
    rw [rwWeightedParentMass,he]
  have hSub:A⊆P.filter (fun p=>rwParent V p=q∧
      rwFourIncidence ((S:ℝ)*δ) (rwParent S p) (rwParent S t)):=by
    intro p hp
    obtain ⟨hpP,hpq,hf⟩:=Finset.mem_filter.mp hp
    have hI:|rwCornerResidual w (rwTubeletLabel δ w U B p) (rwTubeRemainder U t)| ≤((S:ℝ)+2)*w:=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    exact Finset.mem_filter.mpr ⟨hpP,hpq,rwTubelet_low_parent_four hδ hw hU hUw hS hT hI⟩
  rw [rwFourCoarseMass_pushforward (show 0<S by omega) hR,hVR]
  change β*(F.card:ℝ)≤_
  calc
    _=∑a∈F,β:=by simp [nsmul_eq_mul,mul_comm]
    _≤∑a∈F,rwWeightedParentMass (rwTubeletPointSet δ w U W P a.1 B a.2) v V q:=Finset.sum_le_sum hMass
    _=∑p∈A,v p:=hSum
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hSub (fun p hp _=>hv p (Finset.mem_filter.mp hp).1)

theorem rwTubeletLow_count_sum (δ w:ℝ)(U W V S:ℕ)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β:ℝ)(t:ℤ×ℤ):
    (∑a∈rwTubeletLowRows δ w U W V S P T v β t,
      (rwTubeletRichParents δ w U W V P v β a.1 (rwParent U t) a.2).card)=
    ∑q∈P.image (rwParent V),rwTubeletLowMultiplicity δ w U W V S P T v β t q:=by
  let F:=rwTubeletLowRows δ w U W V S P T v β t
  let Q:=P.image (rwParent V)
  let R(a:(ℤ×ℤ)×(ℤ×ℤ)):=rwTubeletRichParents δ w U W V P v β a.1 (rwParent U t) a.2
  have hSub:∀a,R a⊆Q:=by
    intro a q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  have hI(a:(ℤ×ℤ)×(ℤ×ℤ)): (R a).card=∑q∈Q,if q∈R a then (1:ℕ) else 0:=by
    rw [←Finset.sum_filter]
    have he:Q.filter (fun q=>q∈R a)=R a:=by ext q;simp only [Finset.mem_filter];exact ⟨And.right,fun h=>⟨hSub a h,h⟩⟩
    rw [he];simp
  change (∑a∈F,(R a).card)=∑q∈Q,(F.filter (fun a=>q∈R a)).card
  simp_rw [hI]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_filter]
  simp

end
end R532
