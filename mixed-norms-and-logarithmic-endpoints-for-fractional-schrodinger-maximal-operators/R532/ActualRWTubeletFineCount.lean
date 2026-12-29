module
public import R532.ActualRWTubeletFineMass

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwTubeletFineRows_card {δ w:ℝ}(hδ:0<δ)(hw:0<w){U W:ℕ}
    (hU:0<U)(hW:5≤W)(hUw:(U:ℝ)*w=1)(hScale:(W:ℝ)*δ=w)
    (P T:Finset (ℤ×ℤ))(t:ℤ×ℤ)(hT:|δ*t.1| ≤1):
    ((rwTubeletFineRows δ w U W P T t).card:ℝ)≤
      63*((P.image (rwParent W)).filter (fun Q=>rwClosedSixIncidence w w Q (rwParent W t))).card:=by
  let F:=rwTubeletFineRows δ w U W P T t
  let G:=(P.image (rwParent W)).filter (fun Q=>rwClosedSixIncidence w w Q (rwParent W t))
  let B:=rwParent U t
  have hRep(a:(ℤ×ℤ)×(ℤ×ℤ))(ha:a∈F):
      ∃p∈P,rwParent W p=a.1∧rwTubeletLabel δ w U B p=a.2∧
        |rwCornerResidual w a.2 (rwTubeRemainder U t)| ≤15*w:=by
    obtain ⟨haJ,hFine⟩:=Finset.mem_filter.mp ha
    obtain ⟨haP,_⟩:=Finset.mem_filter.mp haJ
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp haP
    exact ⟨p,hp,congrArg Prod.fst he,congrArg Prod.snd he,hFine⟩
  have hSub:F.image Prod.fst⊆G:=by
    intro Q hQ
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hQ
    obtain ⟨p,hp,hpQ,hpu,hFine⟩:=hRep a ha
    rw [←hpu] at hFine
    have H:=rwTubelet_fine_parent_six hδ hw hU hUw hW hT hFine
    rw [hScale,hpQ] at H
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,hp,hpQ⟩,H⟩
  have hRow(Q:ℤ×ℤ)(hQ:Q∈F.image Prod.fst):
      ((F.filter (fun a=>a.1=Q)).card:ℝ)≤63:=by
    let J:=F.filter (fun a=>a.1=Q)
    let A:=J.image Prod.snd
    have hCard:A.card=J.card:=Finset.card_image_of_injOn
      (fun a ha b hb he=>Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he)
    have hX:∀u∈A,u.1=Q.1:=by
      intro u hu
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hu
      obtain ⟨haF,haQ⟩:=Finset.mem_filter.mp ha
      obtain ⟨p,hp,hpQ,hpu,hFine⟩:=hRep a haF
      rw [←hpu]
      exact rwTubeletLabel_x hδ hw (show 0<W by omega) hScale (hpQ.trans haQ)
    have hY:∀u∈A,|rwCornerResidual w u (rwTubeRemainder U t)| ≤15*w:=by
      intro u hu
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have H:=rwResidual_row_card hw A Q.1 (rwTubeRemainder U t) (show 0≤(15:ℝ) by norm_num) hX hY
    rw [hCard] at H
    linarith only [H]
  change (F.card:ℝ)≤63*G.card
  rw [Finset.card_eq_sum_card_image Prod.fst F,Nat.cast_sum]
  calc
    _≤∑Q∈F.image Prod.fst,(63:ℝ):=Finset.sum_le_sum hRow
    _=63*(F.image Prod.fst).card:=by simp [nsmul_eq_mul,mul_comm]
    _≤_:=mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hSub) (by norm_num)

theorem rwTubeletFineRows_active_lower {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K:ℕ}(hU:0<U)(hV:0<V)(hK:0<K)
    (hUw:(U:ℝ)*w=1)(hScale:((V*K:ℕ):ℝ)*δ=w)(hW:5≤V*K)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    {t:ℤ×ℤ}(ht:t∈T)(hT:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    {b:ℝ}(hb:0<b){a C:ℝ}(hR:a≤(rwFourRichParents P v δ V b t).card)
    (hC:((P.image (rwParent (V*K))).filter (fun Q=>rwClosedSixIncidence w w Q (rwParent (V*K) t))).card≤C)
    (hSmall:126*C≤a):
    let N(x:(ℤ×ℤ)×(ℤ×ℤ)):ℕ:=(rwTubeletRichParents δ w U (V*K) V P v (b/63) x.1 (rwParent U t) x.2).card
    let F:=(rwTubeletActive δ w U (V*K) V P T v (b/63) (rwParent U t)).filter
      (fun x=>|rwCornerResidual w x.2 (rwTubeRemainder U t)| ≤15*w)
    a/2 ≤∑x∈F,(N x:ℝ):=by
  let N(x:(ℤ×ℤ)×(ℤ×ℤ)):ℕ:=(rwTubeletRichParents δ w U (V*K) V P v (b/63) x.1 (rwParent U t) x.2).card
  let J:=rwTubeletFineRows δ w U (V*K) P T t
  let F:=J.filter (fun x=>2≤N x)
  have hF:F=(rwTubeletActive δ w U (V*K) V P T v (b/63) (rwParent U t)).filter
      (fun x=>|rwCornerResidual w x.2 (rwTubeRemainder U t)| ≤15*w):=by
    unfold F J rwTubeletFineRows rwTubeletActive
    rw [Finset.filter_filter,Finset.filter_filter]
    exact Finset.filter_congr (fun _ _=>and_comm)
  have H:=rwTubelet_fine_rich_count hδ hw hU hV hK hUw hScale P T v hv hP ht hT hb
  have H':((rwFourRichParents P v δ V b t).card:ℝ)≤∑x∈J,(N x:ℝ):=by exact_mod_cast H
  have hAbs:|δ*t.1| ≤1:=abs_le.mpr ⟨hT.1,by linarith only [hT.2,hδ]⟩
  have hCard: (J.card:ℝ)≤63*C:=(rwTubeletFineRows_card hδ hw hU hW hUw hScale P T t hAbs).trans
    (mul_le_mul_of_nonneg_left hC (by norm_num))
  have hE:(∑x∈J.filter (fun x=>¬2≤N x),(N x:ℝ))≤J.card:=by
    calc
      _≤∑x∈J.filter (fun x=>¬2≤N x),(1:ℝ):=Finset.sum_le_sum (fun x hx=>by
        have h: N x≤1:=by have H:¬2≤N x:=(Finset.mem_filter.mp hx).2;omega
        exact_mod_cast h)
      _≤_:=by simp only [Finset.sum_const,nsmul_eq_mul,mul_one];exact_mod_cast Finset.card_filter_le _ _
  have hSum:=Finset.sum_filter_add_sum_filter_not J (fun x=>2≤N x) (fun x=>(N x:ℝ))
  change a/2≤∑x∈_,(N x:ℝ)
  rw [←hF]
  change (∑x∈F,(N x:ℝ))+(∑x∈J.filter (fun x=>¬2≤N x),(N x:ℝ))=∑x∈J,(N x:ℝ) at hSum
  linarith only [hR,H',hCard,hE,hSum,hSmall]

theorem rwTubeletTotalIncidence_perTube (δ w:ℝ)(U W V:ℕ)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β L:ℝ):
    rwTubeletTotalIncidence δ w U W V P T v β L=
    ∑t∈T,∑a∈(rwTubeletActive δ w U W V P T v β (rwParent U t)).filter
      (fun a=>|rwCornerResidual w a.2 (rwTubeRemainder U t)| ≤L*w),
      ((rwTubeletRichParents δ w U W V P v β a.1 (rwParent U t) a.2).card:ℝ):=by
  let J(B:ℤ×ℤ):=rwTubeletActive δ w U W V P T v β B
  let N(B:ℤ×ℤ)(a:(ℤ×ℤ)×(ℤ×ℤ)):ℝ:=(rwTubeletRichParents δ w U W V P v β a.1 B a.2).card
  let f(t:ℤ×ℤ):ℝ:=∑a∈(J (rwParent U t)).filter
      (fun a=>|rwCornerResidual w a.2 (rwTubeRemainder U t)| ≤L*w),N (rwParent U t) a
  change rwTubeletTotalIncidence δ w U W V P T v β L=∑t∈T,f t
  unfold rwTubeletTotalIncidence
  rw [←Finset.sum_fiberwise_of_maps_to (s:=T) (t:=T.image (rwParent U)) (g:=rwParent U)
    (fun t ht=>Finset.mem_image_of_mem _ ht)]
  apply Finset.sum_congr rfl
  intro B hB
  change rwTubeletIncidence (J B) (rwTubeletT U T B) (N B) w L=
    ∑t∈T.filter (fun t=>rwParent U t=B),f t
  unfold rwTubeletIncidence
  let Ls:=rwTubeletT U T B
  have hI(a:(ℤ×ℤ)×(ℤ×ℤ)):N B a*((Ls.filter (fun t=>|rwCornerResidual w a.2 t| ≤L*w)).card:ℝ)=
      ∑t∈Ls,if |rwCornerResidual w a.2 t| ≤L*w then N B a else 0:=by
    rw [←Finset.sum_filter]
    simp [nsmul_eq_mul,mul_comm]
  change (∑a∈J B,N B a*((Ls.filter (fun t=>|rwCornerResidual w a.2 t| ≤L*w)).card:ℝ))=_
  simp_rw [hI]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_filter]
  unfold Ls rwTubeletT
  rw [Finset.sum_image (fun t ht s hs h=>rwTubeRemainder_inj (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hs).2 h)]
  apply Finset.sum_congr rfl
  intro t ht
  unfold f
  rw [(Finset.mem_filter.mp ht).2]

end
end R532
