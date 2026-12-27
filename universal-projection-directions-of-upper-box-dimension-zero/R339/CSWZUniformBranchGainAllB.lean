module

public import R339.CSWZUniformZoomProfile
public import Mathlib
public import R339.CSWZProjectionFromFurst
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! ## R339.CSWZUniformBranchGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- A universal pair of actual local estimates, one from the
critical KT exponent and one from the completely proved regular
sticky argument. Neither estimate is defined through a branching
surrogate for the affine-cell family. -/
def ActualLocalBranchGains (B k m:ℕ)(s η r a ξ:ℝ)(J:ℕ):Prop:=
  ∀h ≥ J,∀U:Finset (Param (k+m)),GridPoints (baseScale B h) U→CubeUniform B h U→
    (∀p∈U,∀i,0 ≤ p i∧p i < 1)→∀C:ℝ,0 < C→C ≤ (baseScale B h)^(-a)→
    ((∀i ≤ h,cubeBranchLog B U h-cubeBranchLog B U i ≤ (k:ℝ)*((h:ℝ)-(i:ℝ))+ξ*(h:ℝ))→
      DenseFurstGain B k m h U s C (cubeBranchLog B U h-(a+η+r)*(h:ℝ))) ∧
    (∀t∈Icc (0:ℝ) ((k+m:ℕ):ℝ),
      (∀i ≤ h,|cubeBranchLog B U i-t*(i:ℝ)| ≤ ξ*(h:ℝ))→
      DenseFurstGain B k m h U s C ((min t (k:ℝ)-r)*(h:ℝ)))

theorem actual_uniform_local_branch_gains {B k m:ℕ}(hB:0 < B)(hk:0 < k)(hm:0 < m)
    {s η r:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hr:0 < r)
    (hKT:PositiveKTFurst B k m s η):
    ∃a ξ:ℝ,0 < a∧a ≤ r∧0 < ξ∧ξ*((k+m:ℕ):ℝ)+ξ*(k:ℝ)+ξ ≤ r∧
      ∃J:ℕ,ActualLocalBranchGains B k m s η r a ξ J:=by
  let D:ℝ:=((k+m:ℕ):ℝ)
  obtain ⟨εK,JK,hεK,hKS⟩:=hKT r hr
  obtain ⟨εR,hεR,JR,hRS⟩:=actual_regular_furst_uniform_exponent hk hm D s r (by positivity) hs hs1 hr
  let ε:=min εK εR
  have hε:0 < ε:=lt_min hεK hεR
  let a:=min r (ε/4)
  let ξ:=min (r/(D+k+1)) (ε/8)
  have ha:0 < a:=lt_min hr (by positivity)
  have har:a ≤ r:=min_le_left _ _
  have hξ:0 < ξ:=lt_min (by positivity) (by positivity)
  have hξr:ξ*(D+k+1) ≤ r:=(le_div_iff₀ (by positivity:D+k+1>0)).mp (min_le_left _ _)
  have hA:a ≤ ε/4:=min_le_right _ _
  have hX:ξ ≤ ε/8:=min_le_right _ _
  obtain ⟨JC,hCS⟩:=actual_branch_local_constants (d:=k+m) (k:=k) hB (D:=D)
    (by positivity) ha.le hξ.le (ε:=ε) (by linarith only [hA,hX,hε]) (by linarith only [hX,hε])
  refine ⟨a,ξ,ha,har,hξ,by change ξ*D+ξ*k+ξ ≤ r;nlinarith only [hξr],max JC (max JK JR),?_⟩
  intro h hh U hUg hU hHalf C hC hCA
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have hJc:JC ≤ h:=(le_max_left _ _).trans hh
  have hJk:JK ≤ h:=((le_max_left _ _).trans (le_max_right _ _)).trans hh
  have hJr:JR ≤ B*h:=((le_max_right _ _).trans (le_max_right _ _)).trans (hh.trans (by simpa using Nat.mul_le_mul_right h (show 1 ≤ B by omega)))
  have Hkpow:(baseScale B h)^(-ε) ≤ (baseScale B h)^(-εK):=
    Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B h) (dyScale_le_one _) (by linarith only [show ε ≤ εK from min_le_left _ _])
  have HRpow:(baseScale B h)^(-ε) ≤ (baseScale B h)^(-εR):=
    Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B h) (dyScale_le_one _) (by linarith only [show ε ≤ εR from min_le_right _ _])
  constructor
  · intro hTail
    have H:=hCS h hJc 0 ⟨le_rfl,by positivity⟩ C hCA
    have hDen:C ≤ Real.exp (macroLog B*(a*(h:ℝ))):=by
      rw [←show (baseScale B h)^(-a)=Real.exp (macroLog B*(a*(h:ℝ))) by rw [baseScale_macroExp];congr 1;ring]
      exact hCA
    have HG:=actual_dense_branch_KT_gain hB hUg hU hHalf s C εK ξ (η+r) (a*(h:ℝ))
      hC (H.1.trans Hkpow) hDen (H.2.1.trans Hkpow) hTail (hKS h hJk)
    convert HG using 1 <;> ring
  · intro t ht hNear
    have H:=hCS h hJc t ht C hCA
    exact actual_dense_branch_regular_gain hB hUg hU hBox s C εR ξ t r ht.1 hξ.le hC.le
      (H.1.trans HRpow) (H.2.2.trans HRpow) hNear (hRS t ht (B*h) hJr)

lemma branchSlope_mem_range {f:ℝ→ℝ}{D:ℝ≥0}(hm:Monotone f)(hL:LipschitzWith D f){a b:ℝ}(hab:a < b):
    branchSlope f a b∈Icc (0:ℝ) (D:ℝ):=by
  unfold branchSlope
  refine ⟨div_nonneg (sub_nonneg.mpr (hm hab.le)) (sub_nonneg.mpr hab.le),?_⟩
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have H:=hL.dist_le_mul b a
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm hab.le)),abs_of_pos (sub_pos.mpr hab)] at H
  exact H

/-- Exact reference-tree zoom transfers each selected interval's
continuous branch estimates to the genuine normalized point set.
No assumption that the daughter subconfiguration fills its cell. -/
theorem actual_zoom_local_branch_gains {B k m j a b:ℕ}(hB:0 < B)(hab:a < b)(hb:b ≤ j)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (f:ℝ→ℝ)(hf:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i)
    {s η r A ξ C:ℝ}{J:ℕ}(hLoc:ActualLocalBranchGains B k m s η r A ξ J)
    (hJ:J ≤ b-a)(hC:0 < C)(hCa:C ≤ (baseScale B (b-a))^(-A))
    {q:Param (k+m)}(hq:q∈cubeParent B a U):
    ((∀x∈Icc (a:ℝ) (b:ℝ),f b-f x ≤ (k:ℝ)*((b:ℝ)-x)+ξ*((b:ℝ)-(a:ℝ)))→
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s C
        (f b-f a-(A+η+r)*((b:ℝ)-(a:ℝ)))) ∧
    (∀t∈Icc (0:ℝ) ((k+m:ℕ):ℝ),
      (∀x∈Icc (a:ℝ) (b:ℝ),|f x-f a-t*(x-a)| ≤ ξ*((b:ℝ)-(a:ℝ)))→
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s C
        ((min t (k:ℝ)-r)*((b:ℝ)-(a:ℝ)))):=by
  let l:=b-a
  let V:=uniformZoomLevel B a l U q
  have hAb:a+l=b:=by unfold l;omega
  have hal:a+l ≤ j:=by rw [hAb];exact hb
  have hAc:a ≤ j:=by omega
  have hG:=uniformZoom_grid_half (B:=B) (n:=j) (U:=U) hal q
  have hVu:CubeUniform B l V:=(uniformZoom_actual hUg hU hAc hq l (by omega)).1
  have H:=hLoc l hJ V hG.1 hVu hG.2 C hC hCa
  have hLog:=uniformZoom_branchLog hB hUg hU hal hq
  have hTerm:cubeBranchLog B V l=f b-f a:=by rw [hLog l le_rfl,hAb,←hf b hb,←hf a hAc]
  have hWidth:(l:ℝ)=(b:ℝ)-(a:ℝ):=by unfold l;exact Nat.cast_sub hab.le
  constructor
  · intro hTail
    have HH:∀i ≤ l,cubeBranchLog B V l-cubeBranchLog B V i ≤ (k:ℝ)*((l:ℝ)-(i:ℝ))+ξ*(l:ℝ):=by
      intro i hi
      have hAi:a+i ≤ b:=by omega
      have hx:(a:ℝ)+(i:ℝ)∈Icc (a:ℝ) (b:ℝ):=⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by exact_mod_cast hAi⟩
      have H0:=hTail _ hx
      rw [hTerm,hLog i hi,←hf (a+i) (hAi.trans hb),←hf a hAc,Nat.cast_add,hWidth]
      linarith only [H0]
    simpa only [hTerm,hWidth,V,l] using H.1 HH
  · intro t ht hNear
    have HH:∀i ≤ l,|cubeBranchLog B V i-t*(i:ℝ)| ≤ ξ*(l:ℝ):=by
      intro i hi
      have hAi:a+i ≤ b:=by omega
      have hx:(a:ℝ)+(i:ℝ)∈Icc (a:ℝ) (b:ℝ):=⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by exact_mod_cast hAi⟩
      have H0:=hNear _ hx
      rw [hLog i hi,←hf (a+i) (hAi.trans hb),←hf a hAc,Nat.cast_add,hWidth]
      convert H0 using 1 <;> congr 2 <;> ring
    simpa only [hWidth,V,l] using H.2 t ht HH
end
end R339.CSWZ

end

/-! ## R339.CSWZBranchSchedule -/

@[expose] public section
namespace R339.CSWZ
open Set Finset Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
/-- List of actual adjacent intervals with given (reverse-order)
integer block widths. The head is the finest block. -/
def macroSchedule : List ℕ→List (ℕ×ℕ)
  | []=>[]
  | l::ls=>(ls.sum,ls.sum+l)::macroSchedule ls

lemma macroSchedule_bounds {ls:List ℕ}{p:ℕ×ℕ}(hp:p∈macroSchedule ls):
    p.1≤p.2∧p.2≤ls.sum:=by
  induction ls with
  |nil=>simp [macroSchedule] at hp
  |cons l ls ih=>
    simp only [macroSchedule,List.mem_cons] at hp
    simp only [List.sum_cons]
    rcases hp with rfl|hp
    · simp only [Prod.fst,Prod.snd];omega
    · have H:=ih hp;omega

lemma macroSchedule_nodup (ls:List ℕ)(hpos:∀l∈ls,0<l):
    (macroSchedule ls).Nodup:=by
  induction ls with
  |nil=>simp [macroSchedule]
  |cons l ls ih=>
    rw [macroSchedule,List.nodup_cons]
    refine ⟨?_,ih (fun w hw=>hpos w (List.mem_cons_of_mem _ hw))⟩
    intro H
    have HP:=macroSchedule_bounds H
    have hL:=hpos l (List.mem_cons_self)
    have HH:=HP.2
    change ls.sum+l≤ls.sum at HH
    omega

/-- A finite family of disjoint real-interior integer intervals
extends to a genuine adjacent integer scale partition with at most
2|L|+1 positive blocks. No interval is split by the extra endpoints. -/
theorem actual_interval_schedule (L:Finset (ℕ×ℕ)):
    ∀n:ℕ,(∀p∈L,p.1<p.2∧p.2≤n)→
    (L:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Ioo (p.1:ℝ) (p.2:ℝ))→
    ∃ls:List ℕ,ls.sum=n∧ls.length≤2*L.card+1∧
      (∀l∈ls,0<l)∧∀p∈L,p∈macroSchedule ls:=by
  induction L using Finset.strongInductionOn with
  | _ L ih=>
    intro n hB hD
    by_cases hL:L.Nonempty
    · obtain ⟨p,hp,hMax⟩:=Finset.exists_max_image L Prod.snd hL
      let a:=p.1
      let b:=p.2
      let L0:=L.erase p
      have hAB:a<b:=(hB p hp).1
      have hBn:b≤n:=(hB p hp).2
      have hSub:L0⊆L:=Finset.erase_subset _ _
      have hSmall:L0⊂L:=Finset.erase_ssubset hp
      have hBefore:∀q∈L0,q.1<q.2∧q.2≤a:=by
        intro q hq
        have hqL:=hSub hq
        have hqN:q≠p:=(Finset.mem_erase.mp hq).1
        refine ⟨(hB q hqL).1,?_⟩
        by_contra! H
        have hQp:q.2≤b:=hMax q hqL
        have hQ:(max (q.1:ℝ) (a:ℝ))<(q.2:ℝ):=max_lt (by exact_mod_cast (hB q hqL).1) (by exact_mod_cast H)
        let x:ℝ:=(max (q.1:ℝ) (a:ℝ)+(q.2:ℝ))/2
        have hX1:(q.1:ℝ)<x:=by unfold x;linarith only [hQ,le_max_left (q.1:ℝ) (a:ℝ)]
        have hX2:(a:ℝ)<x:=by unfold x;linarith only [hQ,le_max_right (q.1:ℝ) (a:ℝ)]
        have hX3:x<(q.2:ℝ):=by unfold x;linarith only [hQ]
        have hX4:x<(b:ℝ):=hX3.trans_le (by exact_mod_cast hQp)
        exact Set.disjoint_left.mp (hD hqL hp hqN) ⟨hX1,hX3⟩ ⟨hX2,hX4⟩
      obtain ⟨ls,hls,hLen,hPos,hMem⟩:=ih L0 hSmall a hBefore (fun x hx y hy hne=>hD (hSub hx) (hSub hy) hne)
      have hCard:L0.card+1=L.card:=Finset.card_erase_add_one hp
      let ws:=(b-a)::ls
      have hwpos:∀l∈ws,0<l:=by
        intro l hl
        rcases List.mem_cons.mp hl with rfl|hl
        · omega
        · exact hPos l hl
      have hws:ws.sum=b:=by unfold ws;simp only [List.sum_cons,hls];omega
      have hWlen:ws.length≤2*L.card:=by unfold ws;simp only [List.length_cons];omega
      have hWmem:∀q∈L,q∈macroSchedule ws:=by
        intro q hq
        by_cases hqp:q=p
        · subst q
          simp only [ws,macroSchedule,List.mem_cons,hls]
          left
          apply Prod.ext
          · rfl
          · change b=a+(b-a);omega
        · have hq0:q∈L0:=Finset.mem_erase.mpr ⟨hqp,hq⟩
          exact List.mem_cons_of_mem _ (hMem q hq0)
      by_cases he:b=n
      · exact ⟨ws,hws.trans he,by omega,hwpos,hWmem⟩
      · let vs:=(n-b)::ws
        refine ⟨vs,?_,?_,?_,?_⟩
        · unfold vs;simp only [List.sum_cons,hws];omega
        · unfold vs;simp only [List.length_cons];omega
        · intro l hl
          rcases List.mem_cons.mp hl with rfl|hl
          · omega
          · exact hwpos l hl
        · intro q hq
          exact List.mem_cons_of_mem _ (hWmem q hq)
    · have hEmpty:L=∅:=Finset.not_nonempty_iff_eq_empty.mp hL
      by_cases hn:n=0
      · exact ⟨[],by simp [hn],by simp,by simp,by simp [hEmpty]⟩
      · exact ⟨[n],by simp,by simp,by intro l hl;have H:l=n:=List.mem_singleton.mp hl;omega,by simp [hEmpty]⟩

def realBranchCell (p:ℕ×ℕ):ℝ×ℝ:=((p.1:ℝ),(p.2:ℝ))
def natBranchCell (p:ℝ×ℝ):ℕ×ℕ:=(⌊p.1⌋₊,⌊p.2⌋₊)

lemma natBranchCell_real (p:ℕ×ℕ):natBranchCell (realBranchCell p)=p:=by
  apply Prod.ext <;> simp [natBranchCell,realBranchCell]

lemma realBranchCell_nat_of_rep {p:ℝ×ℝ}(h:∃a b:ℕ,p=((a:ℝ),(b:ℝ))):
    realBranchCell (natBranchCell p)=p:=by
  obtain ⟨a,b,rfl⟩:=h
  change realBranchCell (natBranchCell (realBranchCell (a,b)))=_
  rw [natBranchCell_real]
  rfl

/-- Transfer genuine real integer-endpoint intervals to a natural
schedule, preserving exact length and disjoint interior geometry. -/
theorem actual_real_interval_schedule (L:Finset (ℝ×ℝ))(n:ℕ)
    (hRep:∀p∈L,∃a b:ℕ,a<b∧b≤n∧p=((a:ℝ),(b:ℝ)))
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    ∃ls:List ℕ,ls.sum=n∧ls.length≤2*L.card+1∧(∀l∈ls,0<l)∧
      (∀p∈L,natBranchCell p∈macroSchedule ls)∧
      (∀p∈L,realBranchCell (natBranchCell p)=p):=by
  let T:=L.image natBranchCell
  have hInv:∀p∈L,realBranchCell (natBranchCell p)=p:=fun p hp=>by
    obtain ⟨a,b,_,_,he⟩:=hRep p hp
    exact realBranchCell_nat_of_rep ⟨a,b,he⟩
  have hB:∀p∈T,p.1<p.2∧p.2≤n:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨a,b,hab,hbn,rfl⟩:=hRep q hq
    simpa [natBranchCell] using (show a<b∧b≤n from ⟨hab,hbn⟩)
  have hDisj:(T:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Ioo (p.1:ℝ) (p.2:ℝ)):=by
    intro p hp q hq hpq
    obtain ⟨p0,hp0,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨q0,hq0,rfl⟩:=Finset.mem_image.mp hq
    have hne:p0≠q0:=fun H=>hpq (congrArg natBranchCell H)
    have H:=hD hp0 hq0 hne
    change Disjoint (Ioo (realBranchCell (natBranchCell p0)).1 (realBranchCell (natBranchCell p0)).2)
      (Ioo (realBranchCell (natBranchCell q0)).1 (realBranchCell (natBranchCell q0)).2)
    rwa [hInv p0 hp0,hInv q0 hq0]
  obtain ⟨ls,hls,hLen,hPos,hMem⟩:=actual_interval_schedule T n hB hDisj
  have hTcard:T.card≤L.card:=Finset.card_image_le
  exact ⟨ls,hls,by omega,hPos,fun p hp=>hMem _ (Finset.mem_image_of_mem _ hp),hInv⟩

lemma list_map_sum_toFinset {A:Type*}(ls:List A)(h:ls.Nodup)(g:A→ℝ):
    (ls.map g).sum=∑p∈ls.toFinset,g p:=by
  induction ls with
  |nil=>simp
  |cons a ls ih=>
    obtain ⟨ha,hn⟩:=List.nodup_cons.mp h
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using ha),ih hn]

/-- The gaps of the adjacent interval schedule carry zero cost.
This proves exactly that summing all prescribed local exponents
recovers the original selected real-interval gain sum. -/
lemma actual_real_interval_schedule_sum (L:Finset (ℝ×ℝ))(ls:List ℕ)
    (hPos:∀l∈ls,0<l)
    (hMem:∀p∈L,natBranchCell p∈macroSchedule ls)
    (hInv:∀p∈L,realBranchCell (natBranchCell p)=p)
    (g:ℝ×ℝ→ℝ):
    ((macroSchedule ls).map (fun p=>if realBranchCell p∈L then g (realBranchCell p) else 0)).sum
      =∑p∈L,g p:=by
  let F:=(macroSchedule ls).toFinset
  let T:=L.image natBranchCell
  let G:=fun p=>if realBranchCell p∈L then g (realBranchCell p) else 0
  have hT:T⊆F:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (hMem q hq)
  have hZero:∀p∈F,p∉T→G p=0:=by
    intro p hp hNot
    unfold G
    apply if_neg
    intro h
    apply hNot
    exact Finset.mem_image.mpr ⟨realBranchCell p,h,natBranchCell_real p⟩
  rw [list_map_sum_toFinset _ (macroSchedule_nodup ls hPos)]
  have H0:(∑p∈T,G p)=(∑p∈F,G p):=Finset.sum_subset hT hZero
  calc
    _=(∑p∈F,G p):=by
      unfold F G
      congr 1
      · ext p
        simp
    _=(∑p∈T,G p):=H0.symm
    _=_:=by
      unfold T
      rw [Finset.sum_image (g:=natBranchCell) (fun x hx y hy he=>by rw [←hInv x hx,←hInv y hy,he])]
      apply Finset.sum_congr rfl
      intro p hp
      simp [G,hInv p hp,hp]


end
end R339.CSWZ

end

/-! ## R339.CSWZFurstDensitySchedule -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma uniformZoomLevel_parent {d B n a l:ℕ}(h:a+l ≤ n)(U:Finset (Param d))(q:Param d):
    uniformZoomLevel B a l (cubeParent B n U) q=uniformZoomLevel B a l U q:=by
  unfold uniformZoomLevel descendants
  rw [cubeParent_nested h]

/-- All adjacent local bounds combine along an arbitrary finite
block schedule, using actual reference cells and density gain. The
same reference tree is used throughout recursive coarse splits. -/
theorem actual_denseGain_schedule {B k m Jbase:ℕ}(hB:0 < B)
    (ls:List ℕ)(hj:ls.sum ≤ Jbase)(U:Finset (Param (k+m)))
    (hUg:GridPoints (baseScale B ls.sum) U)(hU:CubeUniform B ls.sum U)
    (hBox:∀p∈U,p∈unitCube (k+m))(γ C Cmax:ℝ)(g:ℕ×ℕ→ℝ)(hC:1 ≤ C):
    let N:=(B*Jbase+2)*(k+m+k*m)
    let K:=regularStepLoss (k+m) N 0
    let Loss:=Real.log (furstProductLoss k m N)/macroLog B
    K^ls.length*C ≤ Cmax→
    (∀p∈macroSchedule ls,∀q∈cubeParent B p.1 U,
      DenseFurstGain B k m (p.2-p.1) (uniformZoomLevel B p.1 (p.2-p.1) U q) γ Cmax (g p))→
    DenseFurstGain B k m ls.sum U γ C (((macroSchedule ls).map g).sum-(ls.length:ℝ)*Loss):=by
  let N:=(B*Jbase+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N 0
  let Loss:=Real.log (furstProductLoss k m N)/macroLog B
  dsimp only
  intro hReserve hLocal
  induction ls generalizing U C with
  |nil=>
    simpa [macroSchedule] using denseGain_trivial B k m 0 U γ C
  |cons l ls ih=>
    let n:=ls.sum
    let j:=(l::ls).sum
    have hEq:j=n+l:=by unfold j n;simp;omega
    have hn:n ≤ j:=by omega
    let Uc:=cubeParent B n U
    have hUcg:GridPoints (baseScale B n) Uc:=cubeParent_grid B n U
    have hUc:CubeUniform B n Uc:=(cubeUniform_levels hUg hU).1 n hn
    have hBoxc:∀p∈Uc,p∈unitCube (k+m):=by
      intro p hp
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
      exact snap_unit (baseScale_pos B n) (hBox x hx)
    have hK:1 ≤ K:=(regularStepLoss_bounds (k+m) N 0).1
    let C1:=K*C
    have hC1:1 ≤ C1:=one_le_mul_of_one_le_of_one_le hK hC
    have hReserve1:K^ls.length*C1 ≤ Cmax:=by
      calc
        _=K^(l::ls).length*C:=by unfold C1;simp only [List.length_cons,pow_succ];ring
        _ ≤ _:=hReserve
    have hRC:C1 ≤ Cmax:=by
      have H:1 ≤ K^ls.length:=one_le_pow₀ hK
      have H1:C1≤K^ls.length*C1:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right H (show 0≤C1 by linarith only [hC1])
      exact H1.trans hReserve1
    have hLocalc:∀p∈macroSchedule ls,∀q∈cubeParent B p.1 Uc,
      DenseFurstGain B k m (p.2-p.1) (uniformZoomLevel B p.1 (p.2-p.1) Uc q) γ Cmax (g p):=by
      intro p hp q hq
      obtain ⟨hp1,hp2⟩:=macroSchedule_bounds hp
      have hqa:q∈cubeParent B p.1 U:=by
        unfold Uc at hq
        rwa [cubeParent_nested (hp1.trans hp2)] at hq
      have H:=hLocal p (List.mem_cons_of_mem _ hp) q hqa
      unfold Uc
      rw [uniformZoomLevel_parent (show p.1+(p.2-p.1) ≤ n by omega)]
      exact H
    have HC:=ih (show ls.sum ≤ Jbase from hn.trans hj) Uc hUcg hUc hBoxc C1 hC1 hReserve1 hLocalc
    have HF:∀q∈cubeParent B n U,DenseFurstGain B k m (j-n) (uniformZoomLevel B n (j-n) U q) γ (K*C) (g (n,n+l)):=by
      intro q hq
      have H:=hLocal (n,n+l) (by simp only [macroSchedule,List.mem_cons];left;rfl) q hq
      have hLen:j-n=n+l-n:=by rw [hEq]
      simpa only [hLen] using denseGain_mono_constant hRC H
    have H:=actual_denseGain_split (Jbase:=Jbase) hB hn hj U hUg hU hBox γ C
      (((macroSchedule ls).map g).sum-(ls.length:ℝ)*Loss) (g (n,n+l)) hC HC HF
    have hExp:((macroSchedule (l::ls)).map g).sum-((l::ls).length:ℝ)*Loss=
        ((macroSchedule ls).map g).sum-(ls.length:ℝ)*Loss+g (n,n+l)-Loss:=by
      simp only [macroSchedule,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      unfold n
      ring
    rw [hExp]
    exact H

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstIntervalGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual disjoint interval schedule with arbitrary gaps omitted.
The root gain sums only the selected real integer-endpoint intervals;
every gap is a genuine trivial normalized affine-cell estimate. -/
theorem actual_denseGain_interval_family {B k m j Jmax:ℕ}(hB:0 < B)
    (U:Finset (Param (k+m)))(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hBox:∀p∈U,p∈unitCube (k+m))(γ C Cmax:ℝ)(hC:1 ≤ C)
    (L:Finset (ℝ×ℝ))(g:ℝ×ℝ→ℝ)
    (hRep:∀p∈L,∃a b:ℕ,a < b∧b ≤ j∧p=((a:ℝ),(b:ℝ)))
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hCount:2*L.card+1 ≤ Jmax):
    let N:=(B*j+2)*(k+m+k*m)
    let K:=regularStepLoss (k+m) N 0
    let Loss:=Real.log (furstProductLoss k m N)/macroLog B
    K^Jmax*C ≤ Cmax→
    (∀a b:ℕ,realBranchCell (a,b)∈L→∀q∈cubeParent B a U,
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) γ Cmax (g (realBranchCell (a,b))))→
    DenseFurstGain B k m j U γ C ((∑p∈L,g p)-(Jmax:ℝ)*Loss):=by
  let N:=(B*j+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N 0
  let Loss:=Real.log (furstProductLoss k m N)/macroLog B
  dsimp only
  intro hReserve hLocal
  obtain ⟨ls,hls,hLen,hPos,hMem,hInv⟩:=actual_real_interval_schedule L j hRep hD
  let G:=fun p:ℕ×ℕ=>if realBranchCell p∈L then g (realBranchCell p) else 0
  have hK:1 ≤ K:=(regularStepLoss_bounds (k+m) N 0).1
  have hRes:K^ls.length*C ≤ Cmax:=(mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hK (hLen.trans hCount)) (by linarith)).trans hReserve
  have hLoc:∀p∈macroSchedule ls,∀q∈cubeParent B p.1 U,
    DenseFurstGain B k m (p.2-p.1) (uniformZoomLevel B p.1 (p.2-p.1) U q) γ Cmax (G p):=by
    intro p hp q hq
    by_cases h:realBranchCell p ∈ L
    · have H:=hLocal p.1 p.2 h q hq
      simpa only [G,if_pos h] using H
    · simpa only [G,if_neg h] using denseGain_trivial B k m (p.2-p.1) (uniformZoomLevel B p.1 (p.2-p.1) U q) γ Cmax
  have hJ:ls.sum ≤ j:=hls.le
  have hUg':GridPoints (baseScale B ls.sum) U:=by rwa [hls]
  have hU':CubeUniform B ls.sum U:=by rwa [hls]
  have H:=actual_denseGain_schedule (Jbase:=j) hB ls hJ U hUg' hU' hBox γ C Cmax G hC hRes hLoc
  have hSum:((macroSchedule ls).map G).sum=∑p∈L,g p:=actual_real_interval_schedule_sum L ls hPos hMem hInv g
  have hLoss:0 ≤ Loss:=by
    unfold Loss
    have hPos:0<furstProductLoss k m N:=by unfold furstProductLoss furstLoss;positivity
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hPos))) (macroLog_pos hB).le
  have hE:(∑p∈L,g p)-(Jmax:ℝ)*Loss ≤ ((macroSchedule ls).map G).sum-(ls.length:ℝ)*Loss:=by
    rw [hSum]
    have H0:(ls.length:ℝ) ≤ Jmax:=by exact_mod_cast hLen.trans hCount
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right H0 hLoss) _
  rw [hls] at H
  exact denseGain_mono_exponent hB hE H

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchContactMesh -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchGoodMesh (f:ℝ→ℝ)(s eps:ℝ)(L:Finset (ℝ×ℝ))(n:ℕ):Finset (ℝ×ℝ):=
  (branchGrid n).filter fun p=>branchAlmostLinear f s eps p.1 p.2∧Disjoint (Icc p.1 p.2) (gapClosedUnion L)

lemma branchGoodMesh_ae_eventually {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f){s eps:ℝ}(he:0 < eps)
    (L:Finset (ℝ×ℝ))(hL:∀p∈L,branchGap (fun x=>f x-s*x) p.1 p.2):
    ∀ᵐ x:ℝ ∂volume,x∈branchContact (fun y=>f y-s*y) →
      ∀ᶠ n in atTop,x∈gapClosedUnion (branchGoodMesh f s eps L n):=by
  let C:=branchContact (fun y=>f y-s*y)
  have hAE1:∀ᵐ x:ℝ ∂volume,x∉(C∩gapClosedUnion L):=
    ae_iff.mpr (by
      rw [show {x:ℝ|¬ x∉C∩gapClosedUnion L}=C∩gapClosedUnion L by ext x;simp]
      exact branchGap_contact_inter_closed_null L hL)
  have hAE2:∀ᵐ x:ℝ ∂volume,x≠1:=ae_iff.mpr (by simpa using measure_singleton (μ:=volume) (1:ℝ))
  filter_upwards [hf.ae_differentiableAt_real,hAE1,hAE2] with x hd hxL hx1 hxC
  have hx1':x < 1:=lt_of_le_of_ne hxC.1.2 hx1
  have hxO:x∉gapClosedUnion L:=fun H=>hxL ⟨hxC,H⟩
  obtain ⟨r,hr,hrL⟩:=branchContact_uniform_local_linear hxC hx1' hd.hasDerivAt he
  obtain ⟨R,hR,hRO⟩:=Metric.isOpen_iff.mp (gapClosedUnion_closed L).isOpen_compl x hxO
  have hLim:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hSmall:∀ᶠ (n:ℕ) in atTop,1/((n:ℝ)+1) < min r R:=
    hLim.eventually (gt_mem_nhds (lt_min hr hR))
  filter_upwards [hSmall] with n hn
  obtain ⟨p,hp,hxp⟩:=branchGrid_covers n ⟨hxC.1.1,hx1'⟩
  have hW:p.2-p.1=1/((n:ℝ)+1):=by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    exact branchGrid_width n i
  have hLin:=hrL p.1 p.2 (branchGrid_bounds hp).2.1 hxp (by rw [hW];exact hn.trans_le (min_le_left _ _))
  have hDisj:Disjoint (Icc p.1 p.2) (gapClosedUnion L):=by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have hDist:|y-x| ≤ p.2-p.1:=abs_le.mpr ⟨by linarith only [hy.1,hxp.2],by linarith only [hy.2,hxp.1]⟩
    have hyB:y∈Metric.ball x R:=by rw [Metric.mem_ball,Real.dist_eq];exact hDist.trans_lt (hW▸hn.trans_le (min_le_right _ _))
    exact hRO hyB hy'
  exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hLin,hDisj⟩,hxp⟩

/-- Finite-measure almost-everywhere eventual coverage yields a
single finite stage with arbitrarily small uncovered measure. -/
lemma eventual_coverage_measure {E: Set ℝ}(hE:MeasurableSet E)(hEf:volume E≠∞)
    (U:ℕ→Set ℝ)(hU:∀n,MeasurableSet (U n))
    (hAE:∀ᵐ x:ℝ ∂volume,x∈E→∀ᶠ n in atTop,x∈U n)(eps:ℝ≥0∞)(he:0 < eps):
    ∃n,volume (E\U n) < eps:=by
  let T:=fun n:ℕ=>⋃m≥n,E\U m
  have hTm:∀n,MeasurableSet (T n):=fun n=>MeasurableSet.iUnion fun m=>MeasurableSet.iUnion fun (_:n ≤ m)=>hE.diff (hU m)
  have hTE:∀n,T n⊆E:=by
    intro n x hx
    obtain ⟨m,hm,hx⟩:=Set.mem_iUnion₂.mp hx
    exact hx.1
  have hTanti:Antitone T:=by
    intro n m hnm x hx
    obtain ⟨i,hi,hiX⟩:=Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,hnm.trans hi,hiX⟩
  have hZero:volume (⋂n,T n)=0:=by
    have H:∀ᵐ x:ℝ ∂volume,x∉⋂n,T n:=by
      filter_upwards [hAE] with x hX hMem
      have hxE:=hTE 0 (Set.mem_iInter.mp hMem 0)
      obtain ⟨n,hn⟩:=eventually_atTop.mp (hX hxE)
      obtain ⟨m,hm,hx⟩:=Set.mem_iUnion₂.mp (Set.mem_iInter.mp hMem n)
      exact hx.2 (hn m hm)
    have HH:=ae_iff.mp H
    rw [show {x:ℝ|¬ x∉⋂n,T n}=(⋂n,T n) by ext x;simp] at HH
    exact HH
  have hTf:∃n,volume (T n)≠∞:=⟨0,ne_top_of_le_ne_top hEf (measure_mono (hTE 0))⟩
  have hLim:=tendsto_measure_iInter_atTop (μ:=volume) (fun n=>(hTm n).nullMeasurableSet) hTanti hTf
  rw [hZero] at hLim
  obtain ⟨n,hn⟩:=eventually_atTop.mp (hLim.eventually (gt_mem_nhds he))
  exact ⟨n,(measure_mono (fun x hx=>Set.mem_iUnion₂.mpr ⟨n,le_rfl,hx⟩)).trans_lt (hn n le_rfl)⟩

theorem branchGoodMesh_cover {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f){s eps:ℝ}(he:0 < eps)
    (L:Finset (ℝ×ℝ))(hL:∀p∈L,branchGap (fun x=>f x-s*x) p.1 p.2)
    (ω:ℝ≥0∞)(hω:0 < ω):
    ∃n,volume (branchContact (fun y=>f y-s*y)\gapClosedUnion (branchGoodMesh f s eps L n)) < ω:=by
  let C:=branchContact (fun y=>f y-s*y)
  have hC:IsCompact C:=branchContact_compact (hf.continuous.sub (continuous_const.mul continuous_id))
  exact eventual_coverage_measure hC.measurableSet hC.measure_lt_top.ne
    (fun n=>gapClosedUnion (branchGoodMesh f s eps L n))
    (fun n=>(gapClosedUnion_closed _).measurableSet) (branchGoodMesh_ae_eventually hf he L hL) ω hω

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchDecomposition -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchDecomposition (f:ℝ→ℝ)(s eps:ℝ)(L:Finset (ℝ×ℝ)):Prop:=
  (∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)∧
  (L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
  ∀p∈L,branchAlmostLinear f s eps p.1 p.2∨branchAlmostSuperlinear f s eps p.1 p.2

lemma gapClosedUnion_union (L G:Finset (ℝ×ℝ)):
    gapClosedUnion (L∪G)=gapClosedUnion L∪gapClosedUnion G:=by
  ext x
  simp only [gapClosedUnion,Set.mem_iUnion,Finset.mem_union,Set.mem_union]
  constructor
  · rintro ⟨p,hp,hxp⟩
    rcases hp with H|H
    · exact Or.inl ⟨p,H,hxp⟩
    · exact Or.inr ⟨p,H,hxp⟩
  · rintro (⟨p,hp,hxp⟩|⟨p,hp,hxp⟩)
    · exact ⟨p,Or.inl hp,hxp⟩
    · exact ⟨p,Or.inr hp,hxp⟩

lemma branchDecomposition_missing_bound {a ω:ℝ}{C U V:Set ℝ}(ha:0 ≤ a)(ha1:a ≤ 1)(hω:0 ≤ ω)
    (hL:volume ((Icc a 1\C)\U) ≤ ENNReal.ofReal ω)
    (hG:volume (C\V) ≤ ENNReal.ofReal ω):
    volume (Icc (0:ℝ) 1\(U∪V)) ≤ ENNReal.ofReal (a+2*ω):=by
  have hsub:Icc (0:ℝ) 1\(U∪V)⊆Icc 0 a∪(((Icc a 1\C)\U)∪(C\V)):=by
    intro x hx
    by_cases hxa:x ≤ a
    · exact Or.inl ⟨hx.1.1,hxa⟩
    · apply Or.inr
      by_cases hxC:x∈C
      · exact Or.inr ⟨hxC,fun H=>hx.2 (Or.inr H)⟩
      · exact Or.inl ⟨⟨⟨le_of_lt (lt_of_not_ge hxa),hx.1.2⟩,hxC⟩,fun H=>hx.2 (Or.inl H)⟩
  calc
    _ ≤ volume (Icc 0 a∪(((Icc a 1\C)\U)∪(C\V))):=measure_mono hsub
    _ ≤ volume (Icc 0 a)+volume (((Icc a 1\C)\U)∪(C\V)):=measure_union_le _ _
    _ ≤ volume (Icc 0 a)+(volume ((Icc a 1\C)\U)+volume (C\V)):=add_le_add_right (measure_union_le _ _) _
    _ ≤ ENNReal.ofReal a+(ENNReal.ofReal ω+ENNReal.ofReal ω):=by rw [Real.volume_Icc,sub_zero];exact add_le_add_right (add_le_add hL hG) _
    _=_:=by rw [←ENNReal.ofReal_add hω hω,←ENNReal.ofReal_add ha (by positivity),show a+(ω+ω)=a+2*ω by ring]

lemma finite_interval_length_from_missing (L:Finset (ℝ×ℝ))(hL:∀p∈L,p.1 ≤ p.2)
    {loss:ℝ}(hloss:0 ≤ loss)(hMiss:volume (Icc (0:ℝ) 1\gapClosedUnion L) ≤ ENNReal.ofReal loss):
    1-loss ≤ (∑p∈L,(p.2-p.1)):=by
  have hsum:volume (gapClosedUnion L) ≤ ENNReal.ofReal ((∑p∈L,(p.2-p.1))):=by
    unfold gapClosedUnion
    rw [ENNReal.ofReal_sum_of_nonneg (fun p hp=>sub_nonneg.mpr (hL p hp))]
    exact (measure_biUnion_finset_le L (fun p=>Icc p.1 p.2)).trans_eq (Finset.sum_congr rfl fun p hp=>Real.volume_Icc)
  have hCover:Icc (0:ℝ) 1⊆gapClosedUnion L∪(Icc (0:ℝ) 1\gapClosedUnion L):=by
    intro x hx
    by_cases H:x∈gapClosedUnion L
    · exact Or.inl H
    · exact Or.inr ⟨hx,H⟩
  have H:volume (Icc (0:ℝ) 1) ≤ ENNReal.ofReal ((∑p∈L,(p.2-p.1)))+ENNReal.ofReal loss:=
    (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add hsum hMiss))
  rw [Real.volume_Icc,sub_zero,←ENNReal.ofReal_add (Finset.sum_nonneg fun p hp=>sub_nonneg.mpr (hL p hp)) hloss] at H
  have HH:1 ≤ ((∑p∈L,(p.2-p.1)))+loss:=(ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun p hp=>sub_nonneg.mpr (hL p hp)) hloss)).mp H
  linarith

/-- For an individual Lipschitz function, exact future-minimum gaps
and actual almost-linear meshes cover all but a controlled total
length. No decomposition theorem is assumed. -/
theorem actual_branch_decomposition {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)(hf0:f 0=0)
    {s t e0 eps ω:ℝ}(hst:s < t)(he:0 < eps)(hω:0 < ω)
    (hLow:∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ f x):
    ∃ L,branchDecomposition f s eps L ∧ 1-e0/(t-s)-2*ω ≤ (∑p∈L,(p.2-p.1)):=by
  let F:=fun x=>f x-s*x
  let C:=branchContact F
  have hF:Continuous F:=hf.continuous.sub (continuous_const.mul continuous_id)
  obtain ⟨a,ha,haMin,haE⟩:=branchContact_first hf.continuous hf0 hst hLow
  obtain ⟨L,hL,hLd,hLoss⟩:=branchGap_finite_cover hF ha (ENNReal.ofReal ω) (by positivity)
  obtain ⟨n,hGm⟩:=branchGoodMesh_cover hf he L hL (ENNReal.ofReal ω) (by positivity)
  let G:=branchGoodMesh f s eps L n
  let J:=L∪G
  have hGB:∀p∈G,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1:=fun p hp=>branchGrid_bounds (Finset.mem_filter.mp hp).1
  have hJB:∀p∈J,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1:=by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact ⟨(hL p hp).1.1.1,(hL p hp).2.2.1,(hL p hp).2.1.1.2⟩
    · exact hGB p hp
  have hCross:∀p∈L,∀q∈G,Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2):=by
    intro p hp q hq
    have H:Disjoint (Icc q.1 q.2) (gapClosedUnion L):=(Finset.mem_filter.mp hq).2.2
    have hS:Ioo p.1 p.2⊆gapClosedUnion L:=by
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨p,hp,Ioo_subset_Icc_self hx⟩
    exact H.symm.mono hS Ioo_subset_Icc_self
  have hJd:(J:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
    · exact hLd hp hq hpq
    · exact hCross p hp q hq
    · exact (hCross q hq p hp).symm
    · exact branchGrid_pairwise n (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq
  refine ⟨J,⟨hJB,hJd,?_⟩,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact Or.inr (branchGap_almostSuperlinear he.le (hL p hp))
    · exact Or.inl (Finset.mem_filter.mp hp).2.1
  · have hL':volume ((Icc a 1\C)\gapClosedUnion L) ≤ ENNReal.ofReal ω:=
      (measure_mono (diff_subset_diff_right (gapUnion_subset L))).trans hLoss.le
    have hMiss:=branchDecomposition_missing_bound (ω:=ω) ha.1.1 ha.1.2 hω.le hL' hGm.le
    rw [←gapClosedUnion_union] at hMiss
    have H:=finite_interval_length_from_missing J (fun p hp=>(hJB p hp).2.1.le) (by linarith only [ha.1.1,hω]) hMiss
    linarith only [H,haE]

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchStable -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

lemma finite_interval_min_width (L:Finset (ℝ×ℝ))(hL:∀p∈L,p.1 < p.2):
    ∃τ:ℝ,0 < τ∧∀p∈L,τ ≤ p.2-p.1:=by
  induction L using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert p L hp ih=>
    obtain ⟨τ,hτ,hτL⟩:=ih (fun q hq=>hL q (Finset.mem_insert_of_mem hq))
    have hP:0 < p.2-p.1:=sub_pos.mpr (hL p (Finset.mem_insert_self _ _))
    refine ⟨min τ (p.2-p.1),lt_min hτ hP,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hτL q hq)

lemma branchSlope_perturb {f g:ℝ→ℝ}{eps a b:ℝ}(he:0 ≤ eps)(hab:a < b)
    (hNear:∀y∈Icc a b,|g y-f y| ≤ eps/8*(b-a)):
    |branchSlope g a b-branchSlope f a b| ≤ eps/4:=by
  have hw:0 < b-a:=sub_pos.mpr hab
  unfold branchSlope
  rw [←sub_div,show g b-g a-(f b-f a)=(g b-f b)-(g a-f a) by ring,abs_div,abs_of_pos hw]
  apply (div_le_iff₀ hw).mpr
  exact (abs_sub _ _).trans (by linarith only [hNear a ⟨le_rfl,hab.le⟩,hNear b ⟨hab.le,le_rfl⟩])

lemma branchLinear_perturb {f g:ℝ→ℝ}{s eps a b:ℝ}(he:0 ≤ eps)(hab:a < b)
    (h:branchAlmostLinear f s (eps/4) a b)
    (hNear:∀y∈Icc a b,|g y-f y| ≤ eps/8*(b-a)):
    branchAlmostLinear g s eps a b:=by
  have hS:=branchSlope_perturb he hab hNear
  refine ⟨by linarith only [h.1,(abs_le.mp hS).1,he],?_⟩
  intro y hy
  have hS2:|(branchSlope g a b-branchSlope f a b)*(y-a)| ≤ eps/4*(b-a):=by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact mul_le_mul hS (sub_le_sub_right hy.2 _) (sub_nonneg.mpr hy.1) (by positivity)
  have hNear2:|(g y-f y)-(g a-f a)| ≤ eps/4*(b-a):=
    (abs_sub _ _).trans (by linarith only [hNear y hy,hNear a ⟨le_rfl,hab.le⟩])
  rw [show g y-g a-branchSlope g a b*(y-a)=(f y-f a-branchSlope f a b*(y-a))+((g y-f y)-(g a-f a))-(branchSlope g a b-branchSlope f a b)*(y-a) by ring]
  exact ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans (by nlinarith only [h.2 y hy,hS2,hNear2,mul_nonneg he (sub_nonneg.mpr hab.le)])

lemma branchSuperlinear_perturb {f g:ℝ→ℝ}{s eps a b:ℝ}(he:0 ≤ eps)(hab:a < b)
    (h:branchAlmostSuperlinear f s (eps/4) a b)
    (hNear:∀y∈Icc a b,|g y-f y| ≤ eps/8*(b-a)):
    branchAlmostSuperlinear g s eps a b:=by
  have hS:=branchSlope_perturb he hab hNear
  refine ⟨?_,?_⟩
  · rw [show branchSlope g a b-s=(branchSlope g a b-branchSlope f a b)+(branchSlope f a b-s) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hS,h.1,he])
  · intro y hy
    have hY:=(abs_le.mp (hNear y hy)).1
    have hA:=(abs_le.mp (hNear a ⟨le_rfl,hab.le⟩)).2
    nlinarith only [h.2 y hy,hY,hA,mul_nonneg he (sub_nonneg.mpr hab.le)]

lemma branchDecomposition_perturb {f g:ℝ→ℝ}{s eps τ:ℝ}(he:0 ≤ eps)(hτ:0 < τ)
    (L:Finset (ℝ×ℝ))(hL:branchDecomposition f s (eps/4) L)
    (hW:∀p∈L,τ ≤ p.2-p.1)
    (hNear:∀y∈Icc (0:ℝ) 1,|g y-f y| ≤ eps/8*τ):
    branchDecomposition g s eps L:=by
  refine ⟨hL.1,hL.2.1,?_⟩
  intro p hp
  obtain ⟨h0,hP,h1⟩:=hL.1 p hp
  have hN:∀y∈Icc p.1 p.2,|g y-f y| ≤ eps/8*(p.2-p.1):=fun y hy=>
    (hNear y ⟨h0.trans hy.1,hy.2.trans h1⟩).trans (mul_le_mul_of_nonneg_left (hW p hp) (by positivity))
  exact (hL.2.2 p hp).imp (fun H=>branchLinear_perturb he hP H hN) (fun H=>branchSuperlinear_perturb he hP H hN)

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchCompact -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset BoundedContinuousFunction
open scoped Topology Classical BigOperators ENNReal NNReal unitInterval
noncomputable section
set_option maxHeartbeats 4000000

def branchFns (D:ℝ≥0)(t e0:ℝ):Set (I→ᵇℝ):=
  {f|f 0=0∧(∀x:I,t*(x:ℝ)-e0 ≤ f x)∧LipschitzWith D f}

lemma branchFns_closed (D:ℝ≥0)(t e0:ℝ):IsClosed (branchFns D t e0):=by
  have he:branchFns D t e0={f:I→ᵇℝ|f 0=0}∩(⋂x:I,{f|t*(x:ℝ)-e0 ≤ f x})∩
    (⋂x:I,⋂y:I,{f|dist (f x) (f y) ≤ (D:ℝ)*dist x y}):=by
    ext f
    simp only [branchFns,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,lipschitzWith_iff_dist_le_mul,and_assoc]
  rw [he]
  exact ((isClosed_eq (continuous_eval_const (0:I)) continuous_const).inter
    (isClosed_iInter fun x=>isClosed_le continuous_const (continuous_eval_const x))).inter
    (isClosed_iInter fun x=>isClosed_iInter fun y=>isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const)

lemma branchFns_compact (D:ℝ≥0)(t e0:ℝ):IsCompact (branchFns D t e0):=by
  apply arzela_ascoli₂ (Icc (-(D:ℝ)) (D:ℝ)) isCompact_Icc _ (branchFns_closed D t e0)
  · intro f x hf
    have H:=hf.2.2.dist_le_mul x 0
    rw [hf.1,Real.dist_eq,sub_zero] at H
    have hX:dist x 0 ≤ 1:=by
      change dist (x:ℝ) (0:ℝ) ≤ 1
      rw [Real.dist_eq,sub_zero,abs_of_nonneg x.2.1]
      exact x.2.2
    exact abs_le.mp (H.trans (by simpa using mul_le_mul_of_nonneg_left hX D.coe_nonneg))
  · exact Metric.equicontinuous_of_continuity_modulus (fun r=>(D:ℝ)*r)
      (by
        have H:Tendsto (fun r:ℝ=>(D:ℝ)*r) (𝓝 0) (𝓝 ((D:ℝ)*0)):=tendsto_const_nhds.mul tendsto_id
        simpa using H) _
      (fun x y f=>f.2.2.2.dist_le_mul x y)

def branchExtend (f:I→ᵇℝ):ℝ→ℝ:=fun x=>f (Set.projIcc 0 1 zero_le_one x)

lemma branchExtend_of_mem (f:I→ᵇℝ){x:ℝ}(hx:x∈Icc (0:ℝ) 1):
    branchExtend f x=f ⟨x,hx⟩:=by unfold branchExtend;rw [Set.projIcc_of_mem _ hx]

lemma branchExtend_lip {f:I→ᵇℝ}{D:ℝ≥0}(hf:LipschitzWith D f):
    LipschitzWith D (branchExtend f):=by
  unfold branchExtend
  simpa only [mul_one,Function.comp_def] using hf.comp (LipschitzWith.projIcc (show (0:ℝ) ≤ 1 by norm_num))

lemma finite_positive_lower_bound {A:Type*}(L:Finset A)(f:A→ℝ)(h:∀p∈L,0 < f p):
    ∃τ:ℝ,0 < τ∧∀p∈L,τ ≤ f p:=by
  induction L using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert p L hp ih=>
    obtain ⟨τ,hτ,hτL⟩:=ih (fun q hq=>h q (Finset.mem_insert_of_mem hq))
    refine ⟨min τ (f p),lt_min hτ (h p (Finset.mem_insert_self _ _)),?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hτL q hq)

/-- Uniform minimum block length for all Lipschitz functions with
the same lower slope error. This is the compactness component
of the branching-function decomposition, with explicit slack
for later integer rounding. -/
theorem actual_branch_decomposition_uniform (D:ℝ≥0){s t e0 eps ω:ℝ}
    (hst:s < t)(he:0 < eps)(hω:0 < ω):
    ∃τ:ℝ,0 < τ∧∀f:ℝ→ℝ,LipschitzWith D f→f 0=0→
      (∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ f x)→
      ∃L,branchDecomposition f s eps L∧(∀p∈L,τ ≤ p.2-p.1)∧
        1-e0/(t-s)-2*ω ≤ (∑p∈L,(p.2-p.1)):=by
  let A:=branchFns D t e0
  have hA:=branchFns_compact D t e0
  have hEach:∀f:A,∃L:Finset (ℝ×ℝ),∃τ:ℝ,0 < τ∧(∀p∈L,τ ≤ p.2-p.1)∧
      branchDecomposition (branchExtend f.1) s (eps/4) L∧1-e0/(t-s)-2*ω ≤ (∑p∈L,(p.2-p.1)):=by
    intro f
    have hf0:branchExtend f.1 0=0:=by
      rw [branchExtend_of_mem _ unitInterval.zero_mem]
      exact f.2.1
    have hfLow:∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ branchExtend f.1 x:=by
      intro x hx
      rw [branchExtend_of_mem _ hx]
      exact f.2.2.1 ⟨x,hx⟩
    obtain ⟨L,hL,hLen⟩:=actual_branch_decomposition (branchExtend_lip f.2.2.2) hf0 hst (show 0 < eps/4 by positivity) hω hfLow
    obtain ⟨τ,hτ,hW⟩:=finite_interval_min_width L fun p hp=>(hL.1 p hp).2.1
    exact ⟨L,τ,hτ,hW,hL,hLen⟩
  choose L τ hτ hW hDec hLen using hEach
  let U:=fun f:A=>Metric.ball f.1 (eps/8*τ f)
  have hCov:A⊆⋃f:A,U f:=by
    intro g hg
    refine Set.mem_iUnion.mpr ⟨⟨g,hg⟩,?_⟩
    change dist g g < eps/8*τ ⟨g,hg⟩
    rw [dist_self]
    exact mul_pos (by positivity) (hτ _)
  obtain ⟨T,hT⟩:=hA.elim_finite_subcover U (fun _=>isOpen_ball) hCov
  obtain ⟨τ0,hτ0,hMin⟩:=finite_positive_lower_bound T τ (fun p _=>hτ p)
  refine ⟨τ0,hτ0,?_⟩
  intro f hf hf0 hfL
  let g:I→ᵇℝ:=BoundedContinuousFunction.mkOfCompact ⟨fun x=>f (x:ℝ),hf.continuous.comp continuous_subtype_val⟩
  have hg:g∈A:=by
    refine ⟨hf0,fun x=>hfL x x.2,?_⟩
    change LipschitzWith D (fun x:I=>f (x:ℝ))
    simpa only [mul_one,Function.comp_def] using hf.comp (LipschitzWith.subtypeVal (I:Set ℝ))
  obtain ⟨p,hp,hpg⟩:=Set.mem_iUnion₂.mp (hT hg)
  have hd:dist g p.1 < eps/8*τ p:=hpg
  have hNear:∀y∈Icc (0:ℝ) 1,|f y-branchExtend p.1 y| ≤ eps/8*τ p:=by
    intro y hy
    rw [branchExtend_of_mem _ hy]
    change dist (g ⟨y,hy⟩) (p.1 ⟨y,hy⟩) ≤ eps/8*τ p
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans hd.le
  exact ⟨L p,branchDecomposition_perturb he.le (hτ p) (L p) (hDec p) (hW p) hNear,
    fun q hq=>(hMin p hp).trans (hW p q hq),hLen p⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchRounding -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchRounded (n:ℕ)(p:ℝ×ℝ):ℝ×ℝ:=
  ((⌈(n:ℝ)*p.1⌉₊:ℝ)/(n:ℝ),(⌊(n:ℝ)*p.2⌋₊:ℝ)/(n:ℝ))

lemma branchRounded_bounds {n:ℕ}(hn:0 < n){p:ℝ×ℝ}(hp:0 ≤ p.1)(hp':p.1 ≤ p.2):
    p.1 ≤ (branchRounded n p).1 ∧ (branchRounded n p).1 ≤ p.1+1/(n:ℝ)∧
    p.2-1/(n:ℝ) ≤ (branchRounded n p).2 ∧ (branchRounded n p).2 ≤ p.2:=by
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn
  have H0:0 ≤ (n:ℝ)*p.1:=mul_nonneg hnR.le hp
  have H1:0 ≤ (n:ℝ)*p.2:=mul_nonneg hnR.le (hp.trans hp')
  dsimp [branchRounded]
  refine ⟨(le_div_iff₀ hnR).mpr ?_,(div_le_iff₀ hnR).mpr ?_,(le_div_iff₀ hnR).mpr ?_,(div_le_iff₀ hnR).mpr ?_⟩
  · simpa [mul_comm p.1] using Nat.le_ceil ((n:ℝ)*p.1)
  · have H:= (Nat.ceil_lt_add_one H0).le
    rw [add_mul,div_mul_cancel₀ _ hnR.ne']
    simpa [mul_comm p.1] using H
  · rw [sub_mul,div_mul_cancel₀ _ hnR.ne']
    have H:=Nat.lt_floor_add_one ((n:ℝ)*p.2)
    linarith only [H,show p.2*(n:ℝ)=(n:ℝ)*p.2 from mul_comm _ _]
  · simpa [mul_comm p.2] using Nat.floor_le H1

lemma branchLinear_restrict {f:ℝ→ℝ}{s eps a b A B:ℝ}(he:0 ≤ eps)(hab:a < b)
    (hA:a ≤ A)(hAB:A < B)(hB:B ≤ b)(hW:b-a ≤ 2*(B-A))
    (h:branchAlmostLinear f s eps a b):
    branchAlmostLinear f s (8*eps) A B:=by
  have ha:=h.2 A ⟨hA,hAB.le.trans hB⟩
  have hb:=h.2 B ⟨hA.trans hAB.le,hB⟩
  let v:=branchSlope f a b
  have hS:|branchSlope f A B-v| ≤ 4*eps:=by
    unfold branchSlope
    rw [div_sub' (sub_ne_zero.mpr hAB.ne'),mul_comm (B-A) v,abs_div,abs_of_pos (sub_pos.mpr hAB)]
    change |f B-f A-v*(B-A)|/(B-A) ≤ 4*eps
    apply (div_le_iff₀ (sub_pos.mpr hAB)).mpr
    rw [show f B-f A-v*(B-A)=(f B-f a-v*(B-a))-(f A-f a-v*(A-a)) by ring]
    exact (abs_sub _ _).trans (by nlinarith only [ha,hb,mul_le_mul_of_nonneg_left hW he])
  refine ⟨?_,?_⟩
  · have H: s-eps ≤ v:=h.1
    linarith only [H,(abs_le.mp hS).1,he]
  · intro y hy
    have hY:=h.2 y ⟨hA.trans hy.1,hy.2.trans hB⟩
    have hD:|f y-f A-v*(y-A)| ≤ 4*eps*(B-A):=by
      rw [show f y-f A-v*(y-A)=(f y-f a-v*(y-a))-(f A-f a-v*(A-a)) by ring]
      exact (abs_sub _ _).trans (by nlinarith only [hY,ha,mul_le_mul_of_nonneg_left hW he])
    have hE:|(branchSlope f A B-v)*(y-A)| ≤ 4*eps*(B-A):=by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
      exact mul_le_mul hS (sub_le_sub_right hy.2 _) (sub_nonneg.mpr hy.1) (by positivity)
    rw [show f y-f A-branchSlope f A B*(y-A)=(f y-f A-v*(y-A))-(branchSlope f A B-v)*(y-A) by ring]
    exact (abs_sub _ _).trans (by linarith only [hD,hE])

lemma branchSuperlinear_restrict {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)
    {s eps a b A B r:ℝ}(he:0 ≤ eps)(hr:0 ≤ r)
    (hA:a ≤ A)(hAB:A < B)(hB:B ≤ b)(hW:b-a ≤ 2*(B-A))
    (hAerr:A-a ≤ r)(hBerr:b-B ≤ r)(hBudget:2*((D:ℝ)+|s|)*r ≤ eps*(B-A))
    (h:branchAlmostSuperlinear f s eps a b):
    branchAlmostSuperlinear f s (8*eps) A B:=by
  let F:=fun x=>f x-s*x
  have hFa:|F A-F a| ≤ ((D:ℝ)+|s|)*r:=by
    have H:=hf.dist_le_mul A a
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hA)] at H
    unfold F
    rw [show f A-s*A-(f a-s*a)=(f A-f a)-s*(A-a) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hA)]
    exact (add_le_add H (le_rfl)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hAerr D.coe_nonneg,mul_le_mul_of_nonneg_left hAerr (abs_nonneg s)])
  have hFb:|F b-F B| ≤ ((D:ℝ)+|s|)*r:=by
    have H:=hf.dist_le_mul b B
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hB)] at H
    unfold F
    rw [show f b-s*b-(f B-s*B)=(f b-f B)-s*(b-B) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hB)]
    exact (add_le_add H (le_rfl)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hBerr D.coe_nonneg,mul_le_mul_of_nonneg_left hBerr (abs_nonneg s)])
  have hW0:0 < b-a:=by linarith
  have hF:|F b-F a| ≤ eps*(b-a):=by
    have H:=h.1
    unfold branchSlope at H
    rw [div_sub' hW0.ne',abs_div,abs_of_pos hW0] at H
    have H':=(div_le_iff₀ hW0).mp H
    convert H' using 1
    unfold F
    congr 1
    ring
  refine ⟨?_,?_⟩
  · unfold branchSlope
    rw [div_sub' (sub_ne_zero.mpr hAB.ne'),abs_div,abs_of_pos (sub_pos.mpr hAB)]
    apply (div_le_iff₀ (sub_pos.mpr hAB)).mpr
    have H:|F B-F A| ≤ 3*eps*(B-A):=by
      rw [show F B-F A=(F b-F a)-(F b-F B)-(F A-F a) by ring]
      exact ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)).trans (by nlinarith only [hF,hFa,hFb,hBudget,mul_le_mul_of_nonneg_left hW he])
    have heq:f B-f A-(B-A)*s=F B-F A:=by unfold F;ring
    rw [heq]
    exact H.trans (by nlinarith only [mul_nonneg he (sub_nonneg.mpr hAB.le)])
  · intro y hy
    have hY:=h.2 y ⟨hA.trans hy.1,hy.2.trans hB⟩
    have hFa':F A-F a ≤ ((D:ℝ)+|s|)*r:=(abs_le.mp hFa).2
    unfold F at hFa'
    nlinarith only [hY,hFa',hBudget,mul_le_mul_of_nonneg_left hW he,mul_nonneg (add_nonneg D.coe_nonneg (abs_nonneg s)) hr,mul_nonneg he (sub_nonneg.mpr hAB.le)]

lemma finite_interval_sum_le_one (L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (∑p∈L,(p.2-p.1)) ≤ 1:=by
  have hV:volume (gapOpenUnion L)=ENNReal.ofReal (∑p∈L,(p.2-p.1)):=by
    unfold gapOpenUnion
    rw [measure_biUnion_finset hD (fun _ _=>measurableSet_Ioo),ENNReal.ofReal_sum_of_nonneg (fun p hp=>sub_nonneg.mpr (hB p hp).2.1.le)]
    exact Finset.sum_congr rfl fun p hp=>Real.volume_Ioo
  have hSub:gapOpenUnion L⊆Icc (0:ℝ) 1:=by
    intro x hx
    obtain ⟨p,hp,hx⟩:=Set.mem_iUnion₂.mp hx
    exact ⟨(hB p hp).1.trans hx.1.le,hx.2.le.trans (hB p hp).2.2⟩
  have H:=measure_mono (μ:=volume) hSub
  rw [hV,Real.volume_Icc,sub_zero] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp H

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchGridComplete -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

lemma rounded_cell_width {n:ℕ}{τ:ℝ}(hn:0 < n)(hτ:0 < τ)(hSmall:2/(n:ℝ) ≤ τ/2)
    {p:ℝ×ℝ}(hp:0 ≤ p.1)(hW:τ ≤ p.2-p.1):
    τ/2 ≤ (branchRounded n p).2-(branchRounded n p).1∧
    p.2-p.1 ≤ 2*((branchRounded n p).2-(branchRounded n p).1):=by
  have hp':p.1 ≤ p.2:=by linarith
  obtain ⟨ha,hA,hB,hb⟩:=branchRounded_bounds hn hp hp'
  have H: (branchRounded n p).2-(branchRounded n p).1 ≥ p.2-p.1-2/(n:ℝ):=by
    rw [show (2:ℝ)/(n:ℝ)=1/(n:ℝ)+1/(n:ℝ) by ring]
    linarith only [hA,hB]
  exact ⟨by linarith only [H,hW,hSmall],by linarith only [H,hW,hSmall]⟩

lemma rounded_cell_interior_subset {n:ℕ}(hn:0 < n){p:ℝ×ℝ}(hp:0 ≤ p.1)(hp':p.1 ≤ p.2):
    Ioo (branchRounded n p).1 (branchRounded n p).2⊆Ioo p.1 p.2:=by
  obtain ⟨ha,hA,hB,hb⟩:=branchRounded_bounds hn hp hp'
  exact fun x hx=>⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩

lemma rounded_pairwise {n:ℕ}(hn:0 < n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    ((L.image (branchRounded n)):Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro a ha b hb hab
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
  have hpq:p≠q:=fun H=>hab (congrArg (branchRounded n) H)
  exact (hD hp hq hpq).mono (rounded_cell_interior_subset hn (hB p hp).1 (hB p hp).2.1.le)
    (rounded_cell_interior_subset hn (hB q hq).1 (hB q hq).2.1.le)

lemma rounded_injective {n:ℕ}(hn:0 < n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hW:∀p∈L,(branchRounded n p).1 < (branchRounded n p).2):
    Set.InjOn (branchRounded n) (L:Set (ℝ×ℝ)):=by
  intro p hp q hq hE
  by_contra! H
  let x:ℝ:=((branchRounded n p).1+(branchRounded n p).2)/2
  have hx:x∈Ioo (branchRounded n p).1 (branchRounded n p).2:=by
    exact ⟨by unfold x;linarith only [hW p hp],by unfold x;linarith only [hW p hp]⟩
  have hx1:x∈Ioo p.1 p.2:=rounded_cell_interior_subset hn (hB p hp).1 (hB p hp).2.1.le hx
  have hx2:x∈Ioo q.1 q.2:=rounded_cell_interior_subset hn (hB q hq).1 (hB q hq).2.1.le (hE▸hx)
  exact Set.disjoint_left.mp (hD hp hq H) hx1 hx2

lemma rounded_grid_repr {n:ℕ}(hn:0 < n){p:ℝ×ℝ}(hp:p.2 ≤ 1)
    (hW:(branchRounded n p).1 < (branchRounded n p).2):
    ∃a b:ℕ,a < b∧b ≤ n∧branchRounded n p=((a:ℝ)/(n:ℝ),(b:ℝ)/(n:ℝ)):=by
  let a:=⌈(n:ℝ)*p.1⌉₊
  let b:=⌊(n:ℝ)*p.2⌋₊
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn
  have hAB:(a:ℝ) < (b:ℝ):=(div_lt_div_iff_of_pos_right hnR).mp hW
  refine ⟨a,b,by exact_mod_cast hAB,?_,rfl⟩
  exact Nat.floor_le_of_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hnR.le)

lemma rounded_length_sum {n:ℕ}(hn:0 < n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)
    (hInj:Set.InjOn (branchRounded n) (L:Set (ℝ×ℝ))):
    (∑p∈L,(p.2-p.1))-(L.card:ℝ)*2/(n:ℝ) ≤
        ∑p∈L.image (branchRounded n),(p.2-p.1):=by
  rw [Finset.sum_image hInj]
  have H:∀p∈L,p.2-p.1-2/(n:ℝ) ≤ (branchRounded n p).2-(branchRounded n p).1:=by
    intro p hp
    obtain ⟨ha,hA,hB',hb⟩:=branchRounded_bounds hn (hB p hp).1 (hB p hp).2.1.le
    rw [show (2:ℝ)/(n:ℝ)=1/(n:ℝ)+1/(n:ℝ) by ring]
    linarith only [hA,hB']
  calc
    _=∑p∈L,(p.2-p.1-2/(n:ℝ)):=by rw [Finset.sum_sub_distrib];simp [nsmul_eq_mul];ring
    _≤_:=Finset.sum_le_sum H

/-- Uniform dyadic-branching decomposition on the actual integer
grid after scaling to [0,1]. The total uncovered length and the
relative error remain controlled with no finite-size assumption
hidden in the proof. -/
theorem actual_branch_decomposition_grid (D:ℝ≥0){s t e0 eps ω:ℝ}
    (hst:s < t)(he:0 < eps)(hω:0 < ω):
    ∃τ:ℝ,0 < τ∧∃J:ℕ,∀n≥J,0 < n∧
      ∀f:ℝ→ℝ,LipschitzWith D f→f 0=0→
        (∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ f x)→
        ∃L:Finset (ℝ×ℝ),branchDecomposition f s eps L∧
          (∀p∈L,τ ≤ p.2-p.1)∧
          (∀p∈L,∃a b:ℕ,a < b∧b ≤ n∧p=((a:ℝ)/(n:ℝ),(b:ℝ)/(n:ℝ)))∧
          1-e0/(t-s)-3*ω ≤ (∑p∈L,(p.2-p.1)):=by
  obtain ⟨τ,hτ,hDec⟩:=actual_branch_decomposition_uniform D hst (show 0 < eps/8 by positivity) hω
  obtain ⟨J,hJ⟩:=exists_nat_gt (max 1 (max (4/τ) (max (32*((D:ℝ)+|s|+1)/(eps*τ)) (2/(ω*τ)))))
  refine ⟨τ/2,by positivity,J,?_⟩
  intro n hn
  have hJn:(1:ℝ) < n:=(le_max_left _ _).trans_lt (hJ.trans_le (by exact_mod_cast hn))
  have hn0:0 < n:=by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn0
  have h1:4/τ < (n:ℝ):=(le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hJ.trans_le (by exact_mod_cast hn)))
  have hSmall:2/(n:ℝ) ≤ τ/2:=by
    apply (div_le_iff₀ hnR).mpr
    have H:4<(n:ℝ)*τ:=(div_lt_iff₀ hτ).mp h1
    nlinarith only [H]
  have h2:32*((D:ℝ)+|s|+1)/(eps*τ) < (n:ℝ):=(le_max_left _ _).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hJ.trans_le (by exact_mod_cast hn))))
  have hBudget:2*((D:ℝ)+|s|)/(n:ℝ) ≤ (eps/8)*(τ/2):=by
    have H:= (div_lt_iff₀ (mul_pos he hτ)).mp h2
    apply (div_le_iff₀ hnR).mpr
    nlinarith only [H]
  have h3:2/(ω*τ) < (n:ℝ):=(le_max_right _ _).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hJ.trans_le (by exact_mod_cast hn))))
  have hLoss:2/(n:ℝ) ≤ ω*τ:=by
    exact (div_le_iff₀ hnR).mpr (by nlinarith only [(div_lt_iff₀ (mul_pos hω hτ)).mp h3])
  refine ⟨hn0,?_⟩
  intro f hf hf0 hLow
  obtain ⟨L,hL,hW,hLen⟩:=hDec f hf hf0 hLow
  let Z:=L.image (branchRounded n)
  have hR:∀p∈L,τ/2 ≤ (branchRounded n p).2-(branchRounded n p).1∧p.2-p.1 ≤ 2*((branchRounded n p).2-(branchRounded n p).1):=
    fun p hp=>rounded_cell_width hn0 hτ hSmall (hL.1 p hp).1 (hW p hp)
  have hRPos:∀p∈L,(branchRounded n p).1 < (branchRounded n p).2:=fun p hp=>by linarith only [(hR p hp).1,hτ]
  have hZD:=rounded_pairwise hn0 L hL.1 hL.2.1
  refine ⟨Z,⟨?_,hZD,?_⟩,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨ha,hA,hB,hb⟩:=branchRounded_bounds hn0 (hL.1 q hq).1 (hL.1 q hq).2.1.le
    exact ⟨(hL.1 q hq).1.trans ha,hRPos q hq,hb.trans (hL.1 q hq).2.2⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨ha,hA,hB,hb⟩:=branchRounded_bounds hn0 (hL.1 q hq).1 (hL.1 q hq).2.1.le
    rcases hL.2.2 q hq with hLin|hSup
    · have H:=branchLinear_restrict (show 0 ≤ eps/8 by positivity) (hL.1 q hq).2.1 ha (hRPos q hq) hb (hR q hq).2 hLin
      exact Or.inl (by convert H using 2 <;> ring)
    · have hBudget':2*((D:ℝ)+|s|)*(1/(n:ℝ)) ≤ (eps/8)*(τ/2):=by convert hBudget using 1 <;> ring
      have hE:2*((D:ℝ)+|s|)*(1/(n:ℝ)) ≤ (eps/8)*((branchRounded n q).2-(branchRounded n q).1):=
        hBudget'.trans (mul_le_mul_of_nonneg_left (hR q hq).1 (by positivity))
      have H:=branchSuperlinear_restrict hf (show 0 ≤ eps/8 by positivity) (show 0 ≤ 1/(n:ℝ) by positivity)
        ha (hRPos q hq) hb (hR q hq).2 (by linarith only [hA]) (by linarith only [hB]) hE hSup
      exact Or.inr (by convert H using 2 <;> ring)
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact (hR q hq).1
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact rounded_grid_repr hn0 (hL.1 q hq).2.2 (hRPos q hq)
  · have hInj:=rounded_injective hn0 L hL.1 hL.2.1 hRPos
    have hSum:=rounded_length_sum hn0 L hL.1 hInj
    have hCard:(L.card:ℝ)*τ ≤ 1:=by
      have H: (L.card:ℝ)*τ ≤ ∑p∈L,(p.2-p.1):=by simpa [nsmul_eq_mul] using Finset.sum_le_sum hW
      exact H.trans (finite_interval_sum_le_one L hL.1 hL.2.1)
    have hLoss':(L.card:ℝ)*2/(n:ℝ) ≤ ω:=by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg _)).trans (by nlinarith only [mul_le_mul_of_nonneg_right hCard hω.le])
    linarith only [hSum,hLen,hLoss']

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchIntegerComplete -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchNormalize (n:ℝ)(f:ℝ→ℝ):ℝ→ℝ:=fun x=>f (n*x)/n

lemma branchNormalize_lip {n:ℝ}(hn:0 < n){f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f):
    LipschitzWith D (branchNormalize n f):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H:=hf.dist_le_mul (n*x) (n*y)
  rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg hn.le] at H
  unfold branchNormalize
  rw [Real.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos hn]
  exact (div_le_iff₀ hn).mpr (by nlinarith only [H])

lemma branchNormalize_slope {n:ℝ}(hn:0 < n)(f:ℝ→ℝ){a b:ℝ}(hab:a < b):
    branchSlope (branchNormalize n f) a b=branchSlope f (n*a) (n*b):=by
  unfold branchSlope branchNormalize
  have hW:b-a≠0:=sub_ne_zero.mpr hab.ne'
  rw [←sub_div,←mul_sub]
  field_simp [hn.ne',hW]

lemma branchNormalize_linear {n:ℝ}(hn:0 < n){f:ℝ→ℝ}{a b s eps:ℝ}(hab:a < b)
    (h:branchAlmostLinear (branchNormalize n f) s eps a b):
    branchAlmostLinear f s eps (n*a) (n*b):=by
  have hS:=branchNormalize_slope hn f hab
  refine ⟨by rw [←hS];exact h.1,?_⟩
  intro y hy
  let x:=y/n
  have hX:x∈Icc a b:=⟨(le_div_iff₀ hn).mpr (by simpa [mul_comm n a] using hy.1),
    (div_le_iff₀ hn).mpr (by simpa [mul_comm n b] using hy.2)⟩
  have H:=h.2 x hX
  rw [hS] at H
  have hEq:n*x=y:=by unfold x;field_simp
  unfold branchNormalize at H
  rw [hEq] at H
  have hMul:=mul_le_mul_of_nonneg_left H hn.le
  rw [←abs_of_pos hn,←abs_mul] at hMul
  rw [abs_of_pos hn] at hMul -- restore the right side's real positive scale
  have hL:n*(f y/n-f (n*a)/n-branchSlope f (n*a) (n*b)*(x-a))=
      f y-f (n*a)-branchSlope f (n*a) (n*b)*(y-n*a):=by
    unfold x
    field_simp [hn.ne']
    <;> ring
  rw [hL] at hMul
  convert hMul using 1 <;> ring

lemma branchNormalize_superlinear {n:ℝ}(hn:0 < n){f:ℝ→ℝ}{a b s eps:ℝ}(hab:a < b)
    (h:branchAlmostSuperlinear (branchNormalize n f) s eps a b):
    branchAlmostSuperlinear f s eps (n*a) (n*b):=by
  have hS:=branchNormalize_slope hn f hab
  refine ⟨by rw [←hS];exact h.1,?_⟩
  intro y hy
  let x:=y/n
  have hX:x∈Icc a b:=⟨(le_div_iff₀ hn).mpr (by simpa [mul_comm n a] using hy.1),
    (div_le_iff₀ hn).mpr (by simpa [mul_comm n b] using hy.2)⟩
  have H:=h.2 x hX
  have hEq:n*x=y:=by unfold x;field_simp
  unfold branchNormalize at H
  rw [hEq] at H
  have hMul:=mul_le_mul_of_nonneg_left H hn.le
  have hL:n*(f (n*a)/n+s*(x-a)-eps*(b-a))=f (n*a)+s*(y-n*a)-eps*(n*b-n*a):=by
    unfold x
    field_simp [hn.ne']
    <;> ring
  rw [hL,←mul_div_assoc,mul_div_cancel_left₀ _ hn.ne'] at hMul
  exact hMul

def branchScaleCell (n:ℝ)(p:ℝ×ℝ):ℝ×ℝ:=(n*p.1,n*p.2)

lemma branchScaleCell_inj {n:ℝ}(hn:n≠0):Function.Injective (branchScaleCell n):=by
  intro p q H
  apply Prod.ext
  · exact mul_left_cancel₀ hn (congrArg Prod.fst H)
  · exact mul_left_cancel₀ hn (congrArg Prod.snd H)

lemma branchScale_pairwise {n:ℝ}(hn:0 < n)(L:Finset (ℝ×ℝ))
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    ((L.image (branchScaleCell n)):Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro a ha b hb hab
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
  have hpq:p≠q:=fun H=>hab (congrArg (branchScaleCell n) H)
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hP:x/n∈Ioo p.1 p.2:=by
    change n*p.1<x∧x<n*p.2 at hx
    exact ⟨(lt_div_iff₀ hn).mpr (by simpa [mul_comm n p.1] using hx.1),(div_lt_iff₀ hn).mpr (by simpa [mul_comm n p.2] using hx.2)⟩
  have hQ:x/n∈Ioo q.1 q.2:=by
    change n*q.1<x∧x<n*q.2 at hx'
    exact ⟨(lt_div_iff₀ hn).mpr (by simpa [mul_comm n q.1] using hx'.1),(div_lt_iff₀ hn).mpr (by simpa [mul_comm n q.2] using hx'.2)⟩
  exact Set.disjoint_left.mp (hD hp hq hpq) hP hQ

/-- Actual integer-endpoint decomposition on [0,n], with
uniform positive relative block length and the precise normalized
measure-loss rate. This is the form used for the multiscale
Furstenberg gain in CSWZ II §3.5. -/
theorem actual_branch_decomposition_integer (D:ℝ≥0){s t e0 eps ω:ℝ}
    (hst:s < t)(he:0 < eps)(hω:0 < ω):
    ∃τ:ℝ,0 < τ∧∃J:ℕ,∀n≥J,0 < n∧
      ∀f:ℝ→ℝ,LipschitzWith D f→f 0=0→
        (∀x∈Icc (0:ℝ) (n:ℝ),t*x-e0*(n:ℝ) ≤ f x)→
        ∃L:Finset (ℝ×ℝ),
          (∀p∈L,∃a b:ℕ,a < b∧b ≤ n∧p=((a:ℝ),(b:ℝ)))∧
          (L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
          (∀p∈L,τ*(n:ℝ) ≤ p.2-p.1)∧
          (∀p∈L,branchAlmostLinear f s eps p.1 p.2∨branchAlmostSuperlinear f s eps p.1 p.2)∧
          (1-e0/(t-s)-3*ω)*(n:ℝ) ≤ (∑p∈L,(p.2-p.1)):=by
  obtain ⟨τ,hτ,J,hJ⟩:=actual_branch_decomposition_grid D hst he hω
  refine ⟨τ,hτ,J,?_⟩
  intro n hn
  obtain ⟨hn0,hGrid⟩:=hJ n hn
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn0
  refine ⟨hn0,?_⟩
  intro f hf hf0 hLow
  let g:=branchNormalize (n:ℝ) f
  have hg0:g 0=0:=by simp [g,branchNormalize,hf0]
  have hGLow:∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ g x:=by
    intro x hx
    have H:=hLow ((n:ℝ)*x) ⟨mul_nonneg hnR.le hx.1,by simpa using mul_le_mul_of_nonneg_left hx.2 hnR.le⟩
    change t*x-e0 ≤ f ((n:ℝ)*x)/(n:ℝ)
    exact (le_div_iff₀ hnR).mpr (by nlinarith only [H])
  obtain ⟨L,hL,hW,hRep,hLen⟩:=hGrid g (branchNormalize_lip hnR hf) hg0 hGLow
  let Z:=L.image (branchScaleCell (n:ℝ))
  have hZD:=branchScale_pairwise hnR L hL.2.1
  refine ⟨Z,?_,hZD,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨a,b,hab,hb,hqE⟩:=hRep q hq
    refine ⟨a,b,hab,hb,?_⟩
    rw [hqE]
    unfold branchScaleCell
    congr 1 <;> field_simp [hnR.ne']
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have H:=mul_le_mul_of_nonneg_left (hW q hq) hnR.le
    change τ*(n:ℝ) ≤ (n:ℝ)*q.2-(n:ℝ)*q.1
    nlinarith only [H]
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact (hL.2.2 q hq).imp (branchNormalize_linear hnR (hL.1 q hq).2.1) (branchNormalize_superlinear hnR (hL.1 q hq).2.1)
  · have hInj:=branchScaleCell_inj hnR.ne'
    unfold Z
    rw [Finset.sum_image hInj.injOn]
    have hE:(∑p∈L,((branchScaleCell (n:ℝ) p).2-(branchScaleCell (n:ℝ) p).1))=
        (n:ℝ)*(∑p∈L,(p.2-p.1)):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p hp=>by unfold branchScaleCell;ring)
    rw [hE]
    calc
      _≤(∑p∈L,(p.2-p.1))*(n:ℝ):=mul_le_mul_of_nonneg_right hLen hnR.le
      _=_:=by ring

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchGainBudget -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

lemma open_disjoint_right_closed {a b c d:ℝ}(h:Disjoint (Ioo a b) (Ioo c d)):
    Disjoint (Ioc a b) (Ioc c d):=by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  let y:ℝ:=(max a c+x)/2
  have H:max a c < x:=max_lt hx.1 hx'.1
  have hy1:a<y:=by unfold y;linarith only [H, le_max_left a c]
  have hy2:c<y:=by unfold y;linarith only [H, le_max_right a c]
  have hy3:y<x:=by unfold y;linarith only [H]
  exact Set.disjoint_left.mp h ⟨hy1,hy3.trans_le hx.2⟩ ⟨hy2,hy3.trans_le hx'.2⟩

def branchDeficit (D:ℝ)(f:ℝ→ℝ)(x:ℝ):ℝ:=D*x-f x

lemma branchDeficit_mono {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f):Monotone (branchDeficit D f):=by
  intro x y hxy
  have H:=hf.dist_le_mul y x
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)] at H
  unfold branchDeficit
  nlinarith only [(abs_le.mp H).2]

def branchDeficitStieltjes {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f):StieltjesFunction ℝ where
  toFun:=branchDeficit D f
  mono':=branchDeficit_mono hf
  right_continuous':=fun x=>((continuous_const.mul continuous_id).sub hf.continuous).continuousAt.continuousWithinAt

/-- Finite interval deficit budget; proof via actual Stieltjes measure
of the monotone Lipschitz deficit, rather than an assumed scalar
partition identity. -/
theorem branch_deficit_budget {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f){A B:ℝ}(hAB:A ≤ B)
    (L:Finset (ℝ×ℝ))(hB:∀p∈L,A ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ B)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (∑p∈L,((D:ℝ)*(p.2-p.1)-(f p.2-f p.1))) ≤ (D:ℝ)*(B-A)-(f B-f A):=by
  let F:=branchDeficitStieltjes hf
  have hDisj:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioc p.1 p.2):=
    fun p hp q hq hpq=>open_disjoint_right_closed (hD hp hq hpq)
  have hSub:(⋃p∈L,Ioc p.1 p.2)⊆Ioc A B:=by
    intro x hx
    obtain ⟨p,hp,hx⟩:=Set.mem_iUnion₂.mp hx
    exact ⟨(hB p hp).1.trans_lt hx.1,hx.2.trans (hB p hp).2.2⟩
  have H:=measure_mono (μ:=F.measure) hSub
  rw [measure_biUnion_finset hDisj (fun _ _=>measurableSet_Ioc)] at H
  simp_rw [F.measure_Ioc] at H
  rw [←ENNReal.ofReal_sum_of_nonneg (fun p hp=>sub_nonneg.mpr (F.mono (hB p hp).2.1))] at H
  have HH: (∑p∈L,(F p.2-F p.1)) ≤ F B-F A:=(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (F.mono hAB))).mp H
  have hE:∀p:ℝ×ℝ,F p.2-F p.1=(D:ℝ)*(p.2-p.1)-(f p.2-f p.1):=by
    intro p
    change (D:ℝ)*p.2-f p.2-((D:ℝ)*p.1-f p.1)=_
    ring
  have hABeq:F B-F A=(D:ℝ)*(B-A)-(f B-f A):=hE (A,B)
  rw [hABeq] at HH
  simpa only [hE] using HH

theorem branch_low_slope_budget {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f){A B s:ℝ}(hAB:A ≤ B)
    (L S:Finset (ℝ×ℝ))(hS:S⊆L)
    (hB:∀p∈L,A ≤ p.1∧p.1<p.2∧p.2 ≤ B)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLow:∀p∈S,branchSlope f p.1 p.2 ≤ s):
    ((D:ℝ)-s)*(∑p∈S,(p.2-p.1)) ≤ (D:ℝ)*(B-A)-(f B-f A):=by
  have hAll:=branch_deficit_budget hf hAB L (fun p hp=>⟨(hB p hp).1,(hB p hp).2.1.le,(hB p hp).2.2⟩) hD
  have hNonneg:∀p∈L,0 ≤ (D:ℝ)*(p.2-p.1)-(f p.2-f p.1):=by
    intro p hp
    have H:branchDeficit D f p.1 ≤ branchDeficit D f p.2:=branchDeficit_mono hf (hB p hp).2.1.le
    unfold branchDeficit at H
    nlinarith only [H]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑p∈S,((D:ℝ)*(p.2-p.1)-(f p.2-f p.1)):=Finset.sum_le_sum fun p hp=>by
      have H:=hLow p hp
      unfold branchSlope at H
      have H':=(div_le_iff₀ (sub_pos.mpr (hB p (hS hp)).2.1)).mp H
      nlinarith only [H']
    _ ≤ ∑p∈L,((D:ℝ)*(p.2-p.1)-(f p.2-f p.1)):=Finset.sum_le_sum_of_subset_of_nonneg hS (fun p hp _=>hNonneg p hp)
    _ ≤ _:=hAll

/-- The total superlinear-block length is smaller when the terminal
branching exponent is larger than the critical exponent. Actual
intervals and actual Lipschitz slope constraints are retained. -/
theorem high_branch_superlinear_length {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)
    {n s eps t e0:ℝ}(hn:0 ≤ n)(hD:s+eps < (D:ℝ))(hf0:f 0=0)(hfN:(t-e0)*n ≤ f n)
    (L:Finset (ℝ×ℝ))(hB:∀p∈L,0 ≤ p.1∧p.1<p.2∧p.2 ≤ n)
    (hDisj:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    let S:=L.filter fun p=>branchAlmostSuperlinear f s eps p.1 p.2
    (∑p∈S,(p.2-p.1)) ≤ ((D:ℝ)-t+e0)*n/((D:ℝ)-s-eps):=by
  classical
  let S:=L.filter fun p=>branchAlmostSuperlinear f s eps p.1 p.2
  have H:=branch_low_slope_budget hf hn L S (Finset.filter_subset _ _) hB hDisj
    (s:=s+eps) (fun p hp=>by
      have H:=(abs_le.mp (Finset.mem_filter.mp hp).2.1).2
      linarith only [H])
  rw [hf0,sub_zero,sub_zero] at H
  dsimp only
  apply (le_div_iff₀ (by linarith only [hD])).mpr
  nlinarith only [H,hfN]

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchReflection -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchReflect (D n:ℝ)(f:ℝ→ℝ):ℝ→ℝ:=fun y=>D*y-f n+f (n-y)

lemma branchReflect_diff {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)(hfMon:Monotone f)
    (n:ℝ){x y:ℝ}(hxy:x ≤ y):
    0 ≤ branchReflect D n f y-branchReflect D n f x∧branchReflect D n f y-branchReflect D n f x ≤ (D:ℝ)*(y-x):=by
  have H1:f (n-y) ≤ f (n-x):=hfMon (by linarith)
  have H2:=hf.dist_le_mul (n-x) (n-y)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr H1),abs_of_nonneg (by linarith only [hxy])] at H2
  unfold branchReflect
  exact ⟨by nlinarith only [H2],by linarith only [H1]⟩

lemma branchReflect_actual {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)(hfMon:Monotone f)(n:ℝ):
    Monotone (branchReflect D n f)∧LipschitzWith D (branchReflect D n f)∧
    branchReflect D n f 0=0:=by
  have hMon:Monotone (branchReflect D n f):=fun x y hxy=>sub_nonneg.mp (branchReflect_diff hf hfMon n hxy).1
  refine ⟨hMon,?_,by simp [branchReflect]⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hxy:x ≤ y
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hMon hxy)),abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,neg_sub]
    exact (branchReflect_diff hf hfMon n hxy).2
  · have hyx:y ≤ x:=le_of_lt (lt_of_not_ge hxy)
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hMon hyx)),abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (branchReflect_diff hf hfMon n hyx).2

lemma branchReflect_slope {f:ℝ→ℝ}{D n a b:ℝ}(hab:a < b):
    branchSlope f (n-b) (n-a)=D-branchSlope (branchReflect D n f) a b:=by
  unfold branchSlope branchReflect
  have hW:b-a≠0:=sub_ne_zero.mpr hab.ne'
  rw [show n-a-(n-b)=b-a by ring]
  field_simp [hW]
  <;>ring

/-- Actual reflected superlinear block controls the TERMINAL
increment in the original branching function. This is the
Katz–Tao (tail) bound used in the sparse case. -/
lemma branchReflect_superlinear_tail {f:ℝ→ℝ}{D n k eps a b:ℝ}(hab:a < b)
    (h:branchAlmostSuperlinear (branchReflect D n f) (D-k) eps a b):
    |branchSlope f (n-b) (n-a)-k| ≤ eps∧
      ∀x∈Icc (n-b) (n-a),f (n-a)-f x ≤ k*(n-a-x)+eps*(b-a):=by
  refine ⟨?_,?_⟩
  · rw [branchReflect_slope hab,show D-branchSlope (branchReflect D n f) a b-k=-(branchSlope (branchReflect D n f) a b-(D-k)) by ring,abs_neg]
    exact h.1
  · intro x hx
    have HY:n-x∈Icc a b:=⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have H:=h.2 (n-x) HY
    unfold branchReflect at H
    rw [show n-(n-x)=x by ring] at H
    nlinarith only [H]

lemma branchReflect_linear_tail {f:ℝ→ℝ}{D n s eps a b:ℝ}(hab:a < b)
    (h:branchAlmostLinear (branchReflect D n f) s eps a b):
    branchSlope f (n-b) (n-a) ≤ D-s+eps∧
      ∀x∈Icc (n-b) (n-a),|f x-f (n-b)-branchSlope f (n-b) (n-a)*(x-(n-b))| ≤ 2*eps*(b-a):=by
  let g:=branchReflect D n f
  let v:=branchSlope g a b
  have hv:branchSlope f (n-b) (n-a)=D-v:=branchReflect_slope hab
  refine ⟨by rw [hv];linarith only [h.1],?_⟩
  intro x hx
  have HY:n-x∈Icc a b:=⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hY:=h.2 (n-x) HY
  have hB:=h.2 b ⟨hab.le,le_rfl⟩
  change |g (n-x)-g a-v*(n-x-a)| ≤ eps*(b-a) at hY
  change |g b-g a-v*(b-a)| ≤ eps*(b-a) at hB
  have H:|(g (n-x)-g a-v*(n-x-a))-(g b-g a-v*(b-a))| ≤ 2*eps*(b-a):=
    (abs_sub _ _).trans (by linarith only [hY,hB])
  rw [hv]
  convert H using 1
  unfold g branchReflect
  rw [show n-(n-x)=x by ring]
  congr 1
  ring

lemma branchReflect_lower {f:ℝ→ℝ}{D n k e0:ℝ}
    (hTail:∀x∈Icc (0:ℝ) n,f n-f x ≤ k*(n-x)+e0*n):
    ∀y∈Icc (0:ℝ) n,(D-k)*y-e0*n ≤ branchReflect D n f y:=by
  intro y hy
  have H:=hTail (n-y) ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
  unfold branchReflect
  nlinarith only [H]

def branchReflectCell (n:ℝ)(p:ℝ×ℝ):ℝ×ℝ:=(n-p.2,n-p.1)
lemma branchReflectCell_involutive (n:ℝ):Function.Involutive (branchReflectCell n):=by
  intro p
  apply Prod.ext <;> unfold branchReflectCell <;> ring

lemma branchReflect_pairwise (n:ℝ)(L:Finset (ℝ×ℝ))
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    ((L.image (branchReflectCell n)):Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro p hp q hq hpq
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
  have hab:a≠b:=fun H=>hpq (congrArg (branchReflectCell n) H)
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hX:n-x∈Ioo a.1 a.2:=by
    change n-a.2 < x∧x < n-a.1 at hx
    exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hX':n-x∈Ioo b.1 b.2:=by
    change n-b.2 < x∧x < n-b.1 at hx'
    exact ⟨by linarith only [hx'.2],by linarith only [hx'.1]⟩
  exact Set.disjoint_left.mp (hD ha hb hab) hX hX'

/-- Summing real increments over disjoint intervals of a monotone
continuous function cannot exceed the full increment. -/
lemma branch_monotone_increment_budget {f:ℝ→ℝ}(hf:Continuous f)(hm:Monotone f){A B:ℝ}(hAB:A ≤ B)
    (L:Finset (ℝ×ℝ))(hB:∀p∈L,A ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ B)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (∑p∈L,(f p.2-f p.1)) ≤ f B-f A:=by
  let F:StieltjesFunction ℝ:=⟨f,hm,fun x=>hf.continuousAt.continuousWithinAt⟩
  have hDisj:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioc p.1 p.2):=
    fun p hp q hq hpq=>open_disjoint_right_closed (hD hp hq hpq)
  have hSub:(⋃p∈L,Ioc p.1 p.2)⊆Ioc A B:=by
    intro x hx
    obtain ⟨p,hp,hx⟩:=Set.mem_iUnion₂.mp hx
    exact ⟨(hB p hp).1.trans_lt hx.1,hx.2.trans (hB p hp).2.2⟩
  have H:=measure_mono (μ:=F.measure) hSub
  rw [measure_biUnion_finset hDisj (fun _ _=>measurableSet_Ioc)] at H
  simp_rw [F.measure_Ioc] at H
  rw [←ENNReal.ofReal_sum_of_nonneg (fun p hp=>sub_nonneg.mpr (F.mono (hB p hp).2.1))] at H
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (F.mono hAB))).mp H

/-- Small total terminal count forces the sum of lengths of large
slope blocks to be small; the reflected superlinear branch has
large original chord slope. -/
theorem sparse_branch_large_slope_length {f:ℝ→ℝ}(hf:Continuous f)(hm:Monotone f)
    {n k t:ℝ}(hn:0 ≤ n)(hk:0 < k)(hf0:f 0=0)(hfN:f n ≤ t*n)
    (L S:Finset (ℝ×ℝ))(hS:S⊆L)(hB:∀p∈L,0 ≤ p.1∧p.1<p.2∧p.2 ≤ n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLarge:∀p∈S,k ≤ branchSlope f p.1 p.2):
    (∑p∈S,(p.2-p.1)) ≤ (t/k)*n:=by
  have hTotal:=branch_monotone_increment_budget hf hm hn L (fun p hp=>⟨(hB p hp).1,(hB p hp).2.1.le,(hB p hp).2.2⟩) hD
  have hNonneg:∀p∈L,0 ≤ f p.2-f p.1:=fun p hp=>sub_nonneg.mpr (hm (hB p hp).2.1.le)
  have H:k*(∑p∈S,(p.2-p.1)) ≤ f n-f 0:=by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑p∈S,(f p.2-f p.1):=Finset.sum_le_sum fun p hp=>(le_div_iff₀ (sub_pos.mpr (hB p (hS hp)).2.1)).mp (hLarge p hp)
      _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg hS (fun p hp _=>hNonneg p hp)
      _ ≤ _:=hTotal
  rw [hf0,sub_zero] at H
  apply (mul_le_mul_iff_right₀ hk).mp
  have H':k*(t/k)*n=t*n:=by field_simp [hk.ne']
  rw [←mul_assoc,H']
  exact H.trans hfN

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchSparseDecomposition -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

lemma branchReflect_width (n:ℝ)(p:ℝ×ℝ):
    (branchReflectCell n p).2-(branchReflectCell n p).1=p.2-p.1:=by
  unfold branchReflectCell;ring

lemma branchReflect_sum_width (n:ℝ)(L:Finset (ℝ×ℝ)):
    (∑p∈L.image (branchReflectCell n),(p.2-p.1))=∑p∈L,(p.2-p.1):=by
  rw [Finset.sum_image (g:=branchReflectCell n) (fun p _ q _ h=> (branchReflectCell_involutive n).injective h)]
  simp only [branchReflect_width]

lemma branchReflect_integer_bounds (n:ℕ){p:ℝ×ℝ}
    (h:∃a b:ℕ,a < b∧ b≤n∧p=((a:ℝ),(b:ℝ))):
    ∃a b:ℕ,a < b∧b≤n∧branchReflectCell (n:ℝ) p=((a:ℝ),(b:ℝ)):=by
  obtain ⟨a,b,hab,hbn,rfl⟩:=h
  refine ⟨n-b,n-a,by omega,Nat.sub_le _ _,?_⟩
  unfold branchReflectCell
  rw [Nat.cast_sub hbn,Nat.cast_sub (hab.le.trans hbn)]

/-- Sparse-size branching decomposition for actual monotone Lipschitz
functions with a near critical global terminal bound. Reflection is
performed before the integer decomposition, then undone exactly.
The designated superlinear-after-reflection intervals have original
chord slope at least k, but their total length is no more than t/k
times the full depth. Other intervals have nearly linear profile
and slope at most k+ξ. -/
theorem actual_sparse_branch_decomposition (D:ℝ≥0){k t ξ:ℝ}
    (ht:0 < t)(htk:t < k)(hkD:k < (D:ℝ))(hξ:0 < ξ):
    ∃e0 τ:ℝ,0 < e0∧0 < τ∧∃J:ℕ,∀n≥J,0 < n∧
      ∀f:ℝ→ℝ,Monotone f→LipschitzWith D f→f 0=0→
        (∀x∈Icc (0:ℝ) (n:ℝ),f n-f x ≤ k*((n:ℝ)-x)+e0*(n:ℝ))→
        f n ≤ t*(n:ℝ)→
        ∃L S:Finset (ℝ×ℝ),S⊆L∧
          (∀p∈L,∃a b:ℕ,a < b∧b ≤ n∧p=((a:ℝ),(b:ℝ)))∧
          (L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
          (∀p∈L,τ*(n:ℝ) ≤ p.2-p.1)∧
          (1-ξ)*(n:ℝ) ≤ (∑p∈L,(p.2-p.1))∧
          (∑p∈S,(p.2-p.1)) ≤ (t/k)*(n:ℝ)∧
          (∀p∈S,k ≤ branchSlope f p.1 p.2∧∀x∈Icc p.1 p.2,
            f p.2-f x ≤ k*(p.2-x)+ξ*(p.2-p.1))∧
          (∀p∈L\S,0 ≤ branchSlope f p.1 p.2∧branchSlope f p.1 p.2 ≤ k+ξ∧
            ∀x∈Icc p.1 p.2,|f x-f p.1-branchSlope f p.1 p.2*(x-p.1)| ≤ ξ*(p.2-p.1)):=by
  have hk:0 < k:=ht.trans htk
  let ζ:=min (((D:ℝ)-k)/4) (ξ/4)
  have hζ:0 < ζ:=lt_min (by linarith) (by positivity)
  have hζξ:ζ≤ξ/4:=min_le_right _ _
  let s:=(D:ℝ)-k-ζ
  let eps:=ζ/4
  let e0:=ζ*ξ/4
  let ω:=ξ/12
  have hs:s < (D:ℝ)-k:=by unfold s;linarith only [hζ]
  have he:0 < eps:=by unfold eps;positivity
  have he0:0 < e0:=by unfold e0;positivity
  have hω:0 < ω:=by unfold ω;positivity
  have hMiss:e0/((D:ℝ)-k-s)+3*ω ≤ ξ:=by
    rw [show (D:ℝ)-k-s=ζ by unfold s;ring]
    have H:e0/ζ=ξ/4:=by unfold e0;field_simp [hζ.ne'] <;> ring
    unfold ω
    linarith only [H,hξ]
  obtain ⟨τ,hτ,J,hDec⟩:=actual_branch_decomposition_integer D hs he hω (e0:=e0)
  refine ⟨e0,τ,he0,hτ,J,?_⟩
  intro n hn
  obtain ⟨hn0,hDecN⟩:=hDec n hn
  refine ⟨hn0,?_⟩
  intro f hm hf hf0 hfTail hfN
  let g:=branchReflect (D:ℝ) (n:ℝ) f
  obtain ⟨hgM,hg,hg0⟩:=branchReflect_actual hf hm (n:ℝ)
  obtain ⟨L0,hRep0,hDisj0,hW0,hAlt0,hLen0⟩:=hDecN g hg hg0 (branchReflect_lower hfTail)
  let S0:=L0.filter fun p=>branchAlmostSuperlinear g s eps p.1 p.2
  let L:=L0.image (branchReflectCell (n:ℝ))
  let S:=S0.image (branchReflectCell (n:ℝ))
  have hS:S⊆L:=Finset.image_subset_image (Finset.filter_subset _ _)
  have hRep:∀p∈L,∃a b:ℕ,a < b∧b≤n∧p=((a:ℝ),(b:ℝ)):=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact branchReflect_integer_bounds n (hRep0 q hq)
  have hB:∀p∈L,0 ≤ p.1∧p.1<p.2∧p.2≤(n:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)<(b:ℝ);exact_mod_cast hab,by change (b:ℝ)≤(n:ℝ);exact_mod_cast hb⟩
  have hB0:∀p∈L0,p.1<p.2:=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep0 p hp
    change (a:ℝ)<(b:ℝ);exact_mod_cast hab
  have hDisj:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=branchReflect_pairwise n L0 hDisj0
  have hW:∀p∈L,τ*(n:ℝ) ≤ p.2-p.1:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    rw [branchReflect_width]
    exact hW0 q hq
  have hLen:(1-ξ)*(n:ℝ) ≤ ∑p∈L,(p.2-p.1):=by
    unfold L
    rw [branchReflect_sum_width]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hMiss]) (Nat.cast_nonneg n)).trans hLen0
  have hLarge:∀p∈S,k ≤ branchSlope f p.1 p.2∧∀x∈Icc p.1 p.2,
      f p.2-f x ≤ k*(p.2-x)+ξ*(p.2-p.1):=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hqL,hqS⟩:=Finset.mem_filter.mp hq
    have hQ:branchAlmostSuperlinear (branchReflect (D:ℝ) (n:ℝ) f) ((D:ℝ)-(k+ζ)) eps q.1 q.2:=by
      rw [show (D:ℝ)-(k+ζ)=s by unfold s;ring]
      exact hqS
    obtain ⟨hSl,hTa⟩:=branchReflect_superlinear_tail (hB0 q hqL) hQ
    change k ≤ branchSlope f ((n:ℝ)-q.2) ((n:ℝ)-q.1)∧∀x∈Icc ((n:ℝ)-q.2) ((n:ℝ)-q.1),
      f ((n:ℝ)-q.1)-f x ≤ k*((n:ℝ)-q.1-x)+ξ*((n:ℝ)-q.1-((n:ℝ)-q.2))
    refine ⟨by have H:=(abs_le.mp hSl).1;unfold eps at H;linarith only [H,hζ],?_⟩
    intro x hx
    have H:=hTa x hx
    have H1:((n:ℝ)-q.1-x) ≤ q.2-q.1:=by linarith only [hx.1]
    have H2:ζ*((n:ℝ)-q.1-x) ≤ ζ*(q.2-q.1):=mul_le_mul_of_nonneg_left H1 hζ.le
    have H3:(ζ+eps)*(q.2-q.1) ≤ ξ*(q.2-q.1):=
      mul_le_mul_of_nonneg_right (by unfold eps;linarith only [hζξ,hξ]) (sub_nonneg.mpr (hB0 q hqL).le)
    nlinarith only [H,H2,H3]
  refine ⟨L,S,hS,hRep,hDisj,hW,hLen,
    sparse_branch_large_slope_length hf.continuous hm (Nat.cast_nonneg n) hk hf0 hfN L S hS hB hDisj (fun p hp=>(hLarge p hp).1), hLarge,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1
  have hqN:¬branchAlmostSuperlinear g s eps q.1 q.2:=fun H=>(Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,H⟩,rfl⟩)
  have hqLin:branchAlmostLinear (branchReflect (D:ℝ) (n:ℝ) f) s eps q.1 q.2:=(hAlt0 q hq).resolve_right hqN
  obtain ⟨hSlope,hLin⟩:=branchReflect_linear_tail (hB0 q hq) hqLin
  change 0 ≤ branchSlope f ((n:ℝ)-q.2) ((n:ℝ)-q.1)∧branchSlope f ((n:ℝ)-q.2) ((n:ℝ)-q.1)≤k+ξ∧_
  refine ⟨?_,by unfold s eps at hSlope;linarith only [hSlope,hζξ,hξ],?_⟩
  · unfold branchSlope
    exact div_nonneg (sub_nonneg.mpr (hm (by linarith only [hB0 q hq]))) (by linarith only [hB0 q hq])
  · intro x hx
    change x∈Icc ((n:ℝ)-q.2) ((n:ℝ)-q.1) at hx
    have H:=hLin x hx
    rw [branchReflect_width]
    exact H.trans (mul_le_mul_of_nonneg_right (by unfold eps;linarith only [hζξ,hξ]) (sub_nonneg.mpr (hB0 q hq).le))

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchGainAggregate -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2000000

lemma branch_width_budget {n:ℝ}(hn:0 ≤ n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (∑p∈L,(p.2-p.1))≤n:=by
  simpa only [id_eq,sub_zero] using
    branch_monotone_increment_budget (f:=id) continuous_id monotone_id hn L hB hD

lemma branch_increment_nearfull {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)
    {n ξ:ℝ}(hn:0 ≤ n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLen:(1-ξ)*n ≤ ∑p∈L,(p.2-p.1)):
    f n-f 0-(D:ℝ)*ξ*n ≤ ∑p∈L,(f p.2-f p.1):=by
  have H:=branch_deficit_budget hf hn L hB hD
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sub_zero] at H
  have H2:=mul_le_mul_of_nonneg_left hLen (show 0≤(D:ℝ) from D.2)
  nlinarith only [H,H2]

lemma branch_sum_local_gain (L S:Finset (ℝ×ℝ))(hS:S⊆L)(g b:ℝ×ℝ→ℝ)
    {e η:ℝ}
    (hA:∀p∈S,b p-e*(p.2-p.1)-η*(p.2-p.1)≤g p)
    (hB:∀p∈L\S,b p-e*(p.2-p.1)≤g p):
    (∑p∈L,b p)-e*(∑p∈L,(p.2-p.1))-η*(∑p∈S,(p.2-p.1))≤∑p∈L,g p:=by
  have H1:=Finset.sum_le_sum hA
  have H2:=Finset.sum_le_sum hB
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum] at H1
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at H2
  rw [←Finset.sum_sdiff hS (f:=g),←Finset.sum_sdiff hS (f:=b),
    ←Finset.sum_sdiff hS (f:=fun p=>p.2-p.1)]
  nlinarith only [H1,H2]

/-- High-size exponent aggregation: distinct local exponent bounds
on the near-linear and the critical blocks, with actual disjoint
interval coverage and length control. -/
theorem actual_high_gain_sum {n k ξ θ e η:ℝ}
    (hn:0 ≤ n)(hk:0≤k)(he:0≤e)(hη:0≤η)
    (L S:Finset (ℝ×ℝ))(hS:S⊆L)(g:ℝ×ℝ→ℝ)
    (hB:∀p∈L,0 ≤ p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLen:(1-ξ)*n ≤ ∑p∈L,(p.2-p.1))
    (hSLen:(∑p∈S,(p.2-p.1))≤θ*n)
    (hA:∀p∈S,(k-e-η)*(p.2-p.1)≤g p)
    (hLin:∀p∈L\S,(k-e)*(p.2-p.1)≤g p):
    (k-e-η*θ-k*ξ)*n≤∑p∈L,g p:=by
  have H:=branch_sum_local_gain (e := e) (η := η) L S hS g (fun p=>k*(p.2-p.1))
     (fun p hp=>by have H:=hA p hp;nlinarith only [H])
    (fun p hp=>by have H:=hLin p hp;nlinarith only [H])
  rw [←Finset.mul_sum] at H
  have hK:=mul_le_mul_of_nonneg_left hLen hk
  have hE:=mul_le_mul_of_nonneg_left (branch_width_budget hn L hB hD) he
  have hηS:=mul_le_mul_of_nonneg_left hSLen hη
  nlinarith only [H,hK,hE,hηS]

/-- Sparse-size exponent aggregation retains each actual branch
increment; a Lipschitz deficit bound pays for uncovered scales. -/
theorem actual_sparse_gain_sum {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)
    {n ξ θ e η:ℝ}(hn:0 ≤ n)(he:0≤e)(hη:0≤η)
    (L S:Finset (ℝ×ℝ))(hS:S⊆L)(g:ℝ×ℝ→ℝ)
    (hB:∀p∈L,0 ≤ p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLen:(1-ξ)*n ≤ ∑p∈L,(p.2-p.1))
    (hSLen:(∑p∈S,(p.2-p.1))≤θ*n)
    (hA:∀p∈S,f p.2-f p.1-(e+η)*(p.2-p.1)≤g p)
    (hLin:∀p∈L\S,f p.2-f p.1-e*(p.2-p.1)≤g p):
    f n-f 0-(e+η*θ+(D:ℝ)*ξ)*n≤∑p∈L,g p:=by
  have H:=branch_sum_local_gain (e := e) (η := η) L S hS g (fun p=>f p.2-f p.1)
     (fun p hp=>by have H:=hA p hp;nlinarith only [H]) hLin
  have hI:=branch_increment_nearfull hf hn L hB hD hLen
  have hE:=mul_le_mul_of_nonneg_left (branch_width_budget hn L hB hD) he
  have hηS:=mul_le_mul_of_nonneg_left hSLen hη
  nlinarith only [H,hI,hE,hηS]

/-- The integer decomposition has a uniformly bounded number of
blocks; this follows from true disjointness and minimum length. -/
lemma branch_block_count {n τ:ℝ}(hn:0<n)(hτ:0<τ)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0≤p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hW:∀p∈L,τ*n≤p.2-p.1):
    (L.card:ℝ)≤1/τ:=by
  have H:=Finset.sum_le_sum hW
  rw [Finset.sum_const,nsmul_eq_mul] at H
  have H2:=H.trans (branch_width_budget hn.le L hB hD)
  apply (le_div_iff₀ hτ).mpr
  apply (mul_le_mul_iff_left₀ hn).mp
  convert H2 using 1 <;> ring

/-- Explicit positive slack when the critical-block length fraction
is strictly smaller than one. -/
lemma branch_gain_slack {D k η θ:ℝ}(hD:0≤D)(hk:0≤k)(hη:0<η)(hθ:θ<1):
    ∃e ξ ρ:ℝ,0<e∧0<ξ∧0<ρ∧
      e+η*θ+k*ξ≤η-ρ∧e+η*θ+D*ξ≤η-ρ:=by
  let G:=η*(1-θ)
  have hG:0<G:=mul_pos hη (sub_pos.mpr hθ)
  let e:=G/8
  let ξ:=G/(8*(D+k+1))
  let ρ:=G/2
  have hDen:0<8*(D+k+1):=by positivity
  have hξ:0<ξ:=div_pos hG hDen
  have hEq:8*(D+k+1)*ξ=G:=by unfold ξ;field_simp
  have HK:k*ξ≤G/8:=by nlinarith only [hEq,mul_nonneg hD hξ.le,hξ]
  have HD:D*ξ≤G/8:=by nlinarith only [hEq,mul_nonneg hk hξ.le,hξ]
  refine ⟨e,ξ,ρ,by unfold e;positivity,hξ,by unfold ρ;positivity,?_,?_⟩
  · unfold e ρ G at *;nlinarith only [HK,hG]
  · unfold e ρ G at *;nlinarith only [HD,hG]

end
end R339.CSWZ

end

/-! ## R339.CSWZUniformSparseGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 6000000

/-- CSWZ II Lemma 3.5(ii), on genuine uniform reference trees, in
the positive chart. The density and direction constants are
uniform powers of the fine resolution. The explicit KT premise
is the previous current exponent, not the claimed improvement. -/
theorem actual_uniform_sparse_gain {B k m:ℕ}(hB:0 < B)(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(ht:0 < t)(htk:t < (k:ℝ))
    (hKT:PositiveKTFurst B k m s η):
    ∃ε ρ:ℝ,0 < ε∧0 < ρ∧∃J:ℕ,∀j ≥ J,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
        (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
        (∀i ≤ j,cubeBranchLog B U j-cubeBranchLog B U i ≤ (k:ℝ)*((j:ℝ)-(i:ℝ))+ε*(j:ℝ))→
        cubeBranchLog B U j ≤ t*(j:ℝ)→
      DenseFurstGain B k m j U s ((baseScale B j)^(-ε)) (cubeBranchLog B U j-(η-ρ)*(j:ℝ)):=by
  let D:ℝ≥0:=(k+m:ℕ)
  let θ:=t/(k:ℝ)
  have hkR:0 < (k:ℝ):=by exact_mod_cast hk
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hD:0 < (D:ℝ)-(k:ℝ):=by unfold D;push_cast;linarith only [hmR]
  have hθ:θ < 1:=(div_lt_one hkR).mpr htk
  let G:=η*(1-θ)
  have hG:0 < G:=mul_pos hη (sub_pos.mpr hθ)
  let r:=G/16
  have hr:0 < r:=by unfold r;positivity
  obtain ⟨A,ξ,hA,hAr,hξ,hξr,Jlocal,hLocal⟩:=actual_uniform_local_branch_gains hB hk hm hs hs1 hr hKT
  obtain ⟨e0,τ,he0,hτ,JD,hDec⟩:=actual_sparse_branch_decomposition D ht htk (by linarith only [hD]) hξ
  obtain ⟨Jmax,hJmax⟩:=exists_nat_gt (2/τ+1)
  obtain ⟨JB,hBud⟩:=actual_branch_schedule_budget hB k m Jmax Jlocal hA hτ hr
  let ε:=min e0 (A*τ/2)
  have hε:0 < ε:=lt_min he0 (by positivity)
  refine ⟨ε,G/2,hε,by positivity,max JD JB,?_⟩
  intro j hj U hUg hU hHalf hLow hSize
  let f:=branchLine (clampBranch j (cubeBranchLog B U))
  have Hf:=actual_cube_branch_profile hB hUg hU hHalf
  have hf:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i:=Hf.2.2.2.1
  have hMon:Monotone f:=Hf.1
  have hL:LipschitzWith D f:=Hf.2.1
  have hf0:f 0=0:=Hf.2.2.1
  have hF:∀x∈Icc (0:ℝ) (j:ℝ),f j-f x ≤ (k:ℝ)*((j:ℝ)-x)+e0*(j:ℝ):=
    finite_branchLine_terminal_upper (D:=D)
      (fun i hi=>by simpa only [D,NNReal.coe_natCast] using cubeBranchLog_step hB hUg hU hHalf hi)
      (k:ℝ) (e0*(j:ℝ))
      (fun i hi=>by have H:=hLow i hi;have HE:=mul_le_mul_of_nonneg_right (show ε ≤ e0 from min_le_left _ _) (Nat.cast_nonneg (α:=ℝ) j);linarith only [H,HE])
  have hFj:f j ≤ t*(j:ℝ):=by rw [hf j le_rfl];exact hSize
  obtain ⟨hj0,hDecJ⟩:=hDec j ((le_max_left _ _).trans hj)
  obtain ⟨L,S,hS,hRep,hDis,hW,hLen,hSL,hSuper,hNear⟩:=hDecJ f hMon hL hf0 hF hFj
  have hJR:0 < (j:ℝ):=by exact_mod_cast hj0
  have hBounds:∀p∈L,0 ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ (j:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)≤(b:ℝ);exact_mod_cast hab.le,by change (b:ℝ)≤(j:ℝ);exact_mod_cast hb⟩
  have hCount:2*L.card+1 ≤ Jmax:=by
    have H:=branch_block_count hJR hτ L hBounds hDis hW
    have H0:2/τ=2*(1/τ):=by ring
    rw [H0] at hJmax
    have HR:2*(L.card:ℝ)+1≤(Jmax:ℝ):=by linarith only [H,hJmax]
    exact_mod_cast HR

  let C:=(baseScale B j)^(-(A*τ/2))
  let Cmax:=(baseScale B j)^(-(A*τ))
  have HB:=hBud j ((le_max_right _ _).trans hj)
  let e:=ξ+A+r
  let g:=fun p:ℝ×ℝ=>if p∈S then f p.2-f p.1-(e+η)*(p.2-p.1) else f p.2-f p.1-e*(p.2-p.1)
  have hLG:∀a b:ℕ,realBranchCell (a,b)∈L→∀q∈cubeParent B a U,
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s Cmax (g (realBranchCell (a,b))):=by
    intro a b hp q hq
    let p:=realBranchCell (a,b)
    have hRep':a < b ∧ b ≤ j:=by
      obtain ⟨a',b',ha',hb',hEq⟩:=hRep p hp
      have HA:(a:ℝ)=a':=congrArg Prod.fst hEq
      have HB:(b:ℝ)=b':=congrArg Prod.snd hEq
      have ea:a=a':=by exact_mod_cast HA
      have eb:b=b':=by exact_mod_cast HB
      simpa only [ea,eb] using And.intro ha' hb'
    have hWidth:((b-a:ℕ):ℝ)=(b:ℝ)-(a:ℝ):=Nat.cast_sub hRep'.1.le
    have hWide:τ*(j:ℝ) ≤ ((b-a:ℕ):ℝ):=by rw [hWidth];exact hW p hp
    obtain ⟨hJ,hCA⟩:=HB.2.2.2 (b-a) hWide
    have HR:=actual_zoom_local_branch_gains hB hRep'.1 hRep'.2 hUg hU f hf hLocal hJ (Real.rpow_pos_of_pos (baseScale_pos B j) _) hCA hq
    by_cases hs:p∈S
    · have HF:=hSuper p hs
      have HG:=HR.1 HF.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_pos hs]
      unfold e realBranchCell
      nlinarith only [mul_nonneg hξ.le (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast hRep'.1.le))]
    · have H:=hNear p (Finset.mem_sdiff.mpr ⟨hp,hs⟩)
      let t0:=branchSlope f (a:ℝ) (b:ℝ)
      have ht0:t0∈Icc (0:ℝ) ((k+m:ℕ):ℝ):=branchSlope_mem_range hMon hL (show (a:ℝ)<(b:ℝ) by exact_mod_cast hRep'.1)
      have hTup:t0≤(k:ℝ)+ξ:=H.2.1
      have H1:t0-ξ ≤ min t0 (k:ℝ):=le_min (by linarith only [hξ]) (by linarith only [hTup])
      have HG:=HR.2 t0 ht0 H.2.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_neg hs]
      have hChord:f b-f a=t0*((b:ℝ)-(a:ℝ)):=by unfold t0 branchSlope;symm;exact div_mul_cancel₀ _ (sub_pos.mpr (show (a:ℝ) < b by exact_mod_cast hRep'.1)).ne'
      change f b-f a-e*((b:ℝ)-(a:ℝ)) ≤ _
      rw [hChord,←sub_mul]
      have H2:t0-e ≤ min t0 (k:ℝ)-r:=by unfold e;linarith only [H1,hA]
      exact mul_le_mul_of_nonneg_right H2 (sub_nonneg.mpr (show (a:ℝ)≤(b:ℝ) by exact_mod_cast hRep'.1.le))
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have HG:=actual_denseGain_interval_family hB U hUg hU hBox s C Cmax HB.1 L g hRep hDis hCount HB.2.1 hLG
  have Hsum:=actual_sparse_gain_sum (e:=e) (η:=η) (θ:=θ) (ξ:=ξ) hL hJR.le (by unfold e;positivity) hη.le
    L S hS g hBounds hDis hLen hSL
    (fun p hp=>by simp [g,hp])
    (fun p hp=>by simp [g,(Finset.mem_sdiff.mp hp).2])
  have hSlack:e+(D:ℝ)*ξ+r ≤ G/2:=by
    have H1:ξ+(D:ℝ)*ξ ≤ r:=by
      have H:=mul_nonneg hξ.le (show 0 ≤ (k:ℝ) by positivity)
      change ξ+((k+m:ℕ):ℝ)*ξ ≤ r
      nlinarith only [hξr,H]
    unfold e r at *
    linarith only [H1,hAr,hG]
  have hE:cubeBranchLog B U j-(η-G/2)*(j:ℝ) ≤ (∑p∈L,g p)-(Jmax:ℝ)*(Real.log (furstProductLoss k m ((B*j+2)*(k+m+k*m)))/macroLog B):=by
    have H:=HB.2.2.1
    have H1: e+η*θ+(D:ℝ)*ξ+r ≤ η-G/2:=by unfold G at hSlack ⊢;nlinarith only [hSlack]
    have H2:=mul_le_mul_of_nonneg_right H1 hJR.le
    rw [hf j le_rfl,hf0,sub_zero] at Hsum
    calc
      _≤cubeBranchLog B U j-(e+η*θ+(D:ℝ)*ξ+r)*(j:ℝ):=sub_le_sub_left H2 _
      _=cubeBranchLog B U j-(e+η*θ+(D:ℝ)*ξ)*(j:ℝ)-r*(j:ℝ):=by ring
      _≤(∑p∈L,g p)-r*(j:ℝ):=sub_le_sub_right Hsum _
      _≤_:=sub_le_sub_left H _
  have HH:=denseGain_mono_exponent hB hE HG
  exact denseGain_mono_constant (Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B j) (dyScale_le_one _) (by unfold ε;linarith only [min_le_right e0 (A*τ/2)])) HH
end
end R339.CSWZ

end

/-! ## R339.CSWZUniformBranchGainAllB -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- Parameters a and ξ are genuinely uniform over the block base B.
Only the integer start depth can depend on B. This avoids a circular
choice of macro size and uniformization losses in the source
self-improvement. -/
theorem actual_uniform_local_branch_gains_allB {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η r:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hr:0 < r)
    (hKT:PositiveKTFurst 1 k m s η):
    ∃a ξ:ℝ,0 < a∧a ≤ r∧0 < ξ∧ξ*((k+m:ℕ):ℝ)+ξ*(k:ℝ)+ξ ≤ r∧
      ∀B:ℕ,0 < B→∃J:ℕ,ActualLocalBranchGains B k m s η r a ξ J:=by
  let D:ℝ:=((k+m:ℕ):ℝ)
  obtain ⟨εK,JK,hεK,hKS⟩:=hKT r hr
  obtain ⟨εR,hεR,JR,hRS⟩:=actual_regular_furst_uniform_exponent hk hm D s r (by positivity) hs hs1 hr
  let ε:=min εK εR
  have hε:0 < ε:=lt_min hεK hεR
  let a:=min r (ε/4)
  let ξ:=min (r/(D+k+1)) (ε/8)
  have ha:0 < a:=lt_min hr (by positivity)
  have har:a ≤ r:=min_le_left _ _
  have hξ:0 < ξ:=lt_min (by positivity) (by positivity)
  have hξr:ξ*(D+k+1) ≤ r:=(le_div_iff₀ (by positivity:D+k+1>0)).mp (min_le_left _ _)
  have hA:a ≤ ε/4:=min_le_right _ _
  have hX:ξ ≤ ε/8:=min_le_right _ _
  refine ⟨a,ξ,ha,har,hξ,by change ξ*D+ξ*k+ξ≤r;nlinarith only [hξr],?_⟩
  intro B hB
  obtain ⟨JC,hCS⟩:=actual_branch_local_constants (d:=k+m) (k:=k) hB (D:=D)
    (by positivity) ha.le hξ.le (ε:=ε) (by linarith only [hA,hX,hε]) (by linarith only [hX,hε])
  refine ⟨max JC (max JK JR),?_⟩
  intro h hh U hUg hU hHalf C hC hCA
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have hJc:JC ≤ h:=(le_max_left _ _).trans hh
  have hJk:JK≤B*h:=(((le_max_left _ _).trans (le_max_right _ _)).trans hh).trans (by simpa using Nat.mul_le_mul_right h (show 1≤B by omega))
  have hJr:JR ≤ B*h:=((le_max_right _ _).trans (le_max_right _ _)).trans (hh.trans (by simpa using Nat.mul_le_mul_right h (show 1 ≤ B by omega)))
  have Hkpow:(baseScale B h)^(-ε) ≤ (baseScale B h)^(-εK):=
    Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B h) (dyScale_le_one _) (by linarith only [show ε ≤ εK from min_le_left _ _])
  have HRpow:(baseScale B h)^(-ε) ≤ (baseScale B h)^(-εR):=
    Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B h) (dyScale_le_one _) (by linarith only [show ε ≤ εR from min_le_right _ _])
  constructor
  · intro hTail
    have H:=hCS h hJc 0 ⟨le_rfl,by positivity⟩ C hCA
    have hDen:C ≤ Real.exp (macroLog B*(a*(h:ℝ))):=by
      rw [←show (baseScale B h)^(-a)=Real.exp (macroLog B*(a*(h:ℝ))) by rw [baseScale_macroExp];congr 1;ring]
      exact hCA
    have HG:=actual_dense_branch_KT_gain hB hUg hU hHalf s C εK ξ (η+r) (a*(h:ℝ))
      hC (H.1.trans Hkpow) hDen (H.2.1.trans Hkpow) hTail (by
        have HH:=hKS (B*h) hJk
        unfold PositiveKTAt at HH ⊢
        simpa only [baseScale,one_mul] using HH)
    convert HG using 1 <;> ring
  · intro t ht hNear
    have H:=hCS h hJc t ht C hCA
    exact actual_dense_branch_regular_gain hB hUg hU hBox s C εR ξ t r ht.1 hξ.le hC.le
      (H.1.trans HRpow) (H.2.2.trans HRpow) hNear (hRS t ht (B*h) hJr)

end
end R339.CSWZ

end
