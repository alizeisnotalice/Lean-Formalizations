module
public import R532.ActualWWGlobalCoarseKT
public import R532.OS29.ScaleNice

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

def wwGlobalParentSlopes (l:ℕ)(V:Finset TubeLabel):Finset ℤ:=
  V.image (fun T=>(coarseLabel l T).1)

theorem wwGlobal_representatives (l:ℕ)(V:Finset TubeLabel):
    ∃W⊆V.image (coarseLabel l),W.image Prod.fst=wwGlobalParentSlopes l V∧
      Set.InjOn Prod.fst (↑W:Set TubeLabel)∧W.card=(wwGlobalParentSlopes l V).card:=by
  classical
  let P:=wwGlobalParentSlopes l V
  have H:∀a∈P,∃T∈V.image (coarseLabel l),T.1=a:=by
    intro a ha
    obtain ⟨T,hT,hTa⟩:=Finset.mem_image.mp ha
    exact ⟨coarseLabel l T,Finset.mem_image_of_mem _ hT,hTa⟩
  let f:ℤ→TubeLabel:=fun a=>if ha:a∈P then Classical.choose (H a ha) else (0,0)
  have hf:∀a∈P,f a∈V.image (coarseLabel l)∧(f a).1=a:=by
    intro a ha
    unfold f
    rw [dif_pos ha];exact Classical.choose_spec (H a ha)
  let W:=P.image f
  have hInj:Set.InjOn f (↑P:Set ℤ):=by
    intro a ha b hb he
    rw [←(hf a ha).2,←(hf b hb).2,he]
  refine ⟨W,?_,?_,?_,Finset.card_image_of_injOn hInj⟩
  · intro T hT;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hT;exact (hf a ha).1
  · ext a;constructor
    · intro ha;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hT
      rw [(hf b hb).2];exact hb
    · intro ha
      exact Finset.mem_image.mpr ⟨f a,Finset.mem_image_of_mem _ ha,(hf a ha).2⟩
  · intro T hT S hS he
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hS
    change (f a).1=(f b).1 at he
    rw [(hf a ha).2,(hf b hb).2] at he
    rw [he]

theorem wwGlobal_parent_count (l:ℕ)(V:Finset TubeLabel)(k:ℕ)
    (hF:∀a∈wwGlobalParentSlopes l V,(V.filter (fun T=>(coarseLabel l T).1=a)).card≤k):
    V.card≤(wwGlobalParentSlopes l V).card*k:=by
  rw [Finset.card_eq_sum_card_image (fun T:TubeLabel=>(coarseLabel l T).1) V]
  exact (Finset.sum_le_sum hF).trans_eq (by simp [wwGlobalParentSlopes])

theorem wwGlobal_equal_card_subsets {α β:Type*}[DecidableEq α][DecidableEq β](Q:Finset α)(hQ:Q.Nonempty)
    (W:α→Finset β){X:ℝ}(hX:0<X)(hW:∀p∈Q,X≤(W p).card):
    ∃k:ℕ,0<k∧X≤k∧∃V:α→Finset β,∀p∈Q,V p⊆W p∧(V p).card=k:=by
  let k:ℕ:=(Q.image (fun p=>(W p).card)).min' (hQ.image _)
  have hkMem:k∈Q.image (fun p=>(W p).card):=Finset.min'_mem _ _
  obtain ⟨p,hp,hpk⟩:=Finset.mem_image.mp hkMem
  have hkX:X≤(k:ℝ):=hpk ▸ hW p hp
  have hk:0<k:=by exact_mod_cast hX.trans_le hkX
  have hMin:∀p∈Q,k≤(W p).card:=fun p hp=>Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
  have hChoose:∀p,∃V:Finset β,p∈Q→V⊆W p∧V.card=k:=by
    intro p
    by_cases hp:p∈Q
    · obtain ⟨V,hV,hVc⟩:=Finset.exists_subset_card_eq (hMin p hp)
      exact ⟨V,fun _=>⟨hV,hVc⟩⟩
    · exact ⟨∅,fun h=>False.elim (hp h)⟩
  choose V hV using hChoose
  exact ⟨k,hk,hkX,V,hV⟩

theorem wwGlobal_coarse_abs {D β Γ:ℝ}{l:ℕ}(V:Finset TubeLabel)(W:Finset TubeLabel)
    (hW:W⊆V.image (coarseLabel l))(hInj:Set.InjOn Prod.fst (↑W:Set TubeLabel))
    (hAbs:∀a r:ℝ,D≤r→(((wwGlobalParentSlopes l V).filter (fun i:ℤ=>|D*(i:ℝ)-a|≤r)).card:ℝ)≤Γ*(r/D)^β):
    ∀a r:ℝ,D≤r→((W.filter (fun T=>|gridX D T-a|≤r)).card:ℝ)≤Γ*(r/D)^β:=by
  intro a r hr
  let F:=W.filter (fun T=>|gridX D T-a|≤r)
  have hSub:F.image Prod.fst⊆(wwGlobalParentSlopes l V).filter (fun i:ℤ=>|D*(i:ℝ)-a|≤r):=by
    intro i hi
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨hT',hTr⟩:=Finset.mem_filter.mp hT
    obtain ⟨t,ht,ht'⟩:=Finset.mem_image.mp (hW hT')
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,ht,congrArg Prod.fst ht'⟩,hTr⟩
  have hC:(F.image Prod.fst).card=F.card:=Finset.card_image_of_injOn (fun _ hx _ hy h=>hInj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)
  exact (by rw [←hC];exact_mod_cast Finset.card_le_card hSub : (F.card:ℝ)≤_).trans (hAbs a r hr)

/-- Exact coarse relative row NC from uniform actual fine fibres.
No NC below the original threshold is introduced. -/
theorem wwGlobal_coarse_relative (n l:ℕ){β B ρ L:ℝ}{k M:ℕ}(hβ:0≤β)(hβ1:β≤1)(hB:0≤B)(hL:0≤L)(hk:0<k)
    (V U W:Finset TubeLabel)(hV:V⊆U)(hU:U.card=M)(hW:W⊆V.image (coarseLabel l))
    (hInj:Set.InjOn Prod.fst (↑W:Set TubeLabel))
    (hF:∀a∈wwGlobalParentSlopes l V,(V.filter (fun T=>(coarseLabel l T).1=a)).card=k)
    (hMass:(M:ℝ)≤L*k*W.card)
    (hRel:∀a r:ℝ,ρ≤r→((U.filter (fun T=>|gridX (delta (n+l)) T-a|≤r)).card:ℝ)≤B*r^β*U.card):
    ∀a r:ℝ,max ρ (delta n)≤r→((W.filter (fun T=>|gridX (delta n) T-a|≤r)).card:ℝ)≤2*B*L*r^β*W.card:=by
  intro a r hr
  let d:=delta (n+l); let D:=delta n
  have hD:0<D:=delta_pos _
  have hrD:D≤r:=(le_max_right _ _).trans hr
  have hr0:0<r:=hD.trans_le hrD
  have hrρ:ρ≤2*r:=by linarith [(le_max_left ρ D).trans hr]
  let F:=W.filter (fun T=>|gridX D T-a|≤r)
  let A:=F.image Prod.fst
  let S:=V.filter (fun T=>(coarseLabel l T).1∈A)
  have hA:∀i∈A,i∈wwGlobalParentSlopes l V:=by
    intro i hi
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨t,ht,ht'⟩:=Finset.mem_image.mp (hW (Finset.mem_filter.mp hT).1)
    exact Finset.mem_image.mpr ⟨t,ht,congrArg Prod.fst ht'⟩
  have hImg:wwGlobalParentSlopes l S=A:=by
    ext i;constructor
    · intro hi;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi;exact (Finset.mem_filter.mp hT).2
    · intro hi;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp (hA i hi)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hT,hi⟩)
  have hSC:S.card=A.card*k:=by
    rw [Finset.card_eq_sum_card_image (fun T:TubeLabel=>(coarseLabel l T).1) S]
    change ∑i∈wwGlobalParentSlopes l S,(S.filter (fun T=>(coarseLabel l T).1=i)).card=_
    rw [hImg]
    apply Finset.sum_const_nat
    intro i hi
    have H:S.filter (fun T=>(coarseLabel l T).1=i)=V.filter (fun T=>(coarseLabel l T).1=i):=by
      ext T; simp only [S,Finset.mem_filter];constructor
      · tauto
      · rintro ⟨hT,he⟩;exact ⟨⟨hT,he.symm ▸ hi⟩,he⟩
    rw [H];exact hF i (hA i hi)
  have hAC:A.card=F.card:=Finset.card_image_of_injOn (fun _ hx _ hy h=>hInj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)
  have hSub:S⊆U.filter (fun T=>|gridX d T-a|≤2*r):=by
    intro T hT
    obtain ⟨ht,hi⟩:=Finset.mem_filter.mp hT
    obtain ⟨w,hw,he⟩:=Finset.mem_image.mp hi
    have H:|gridX D (coarseLabel l T)-a|≤r:=by
      have hW':|gridX D w-a|≤r:=(Finset.mem_filter.mp hw).2
      simpa [gridX,he] using hW'
    have hOff:=offsets_general n l T
    exact Finset.mem_filter.mpr ⟨hV ht,abs_le.mpr ⟨by linarith [hOff.1,(abs_le.mp H).1],
      by linarith [hOff.2.1,(abs_le.mp H).2]⟩⟩
  have hCard:(S.card:ℝ)≤B*(2*r)^β*M:=by
    have H:=hRel a (2*r) hrρ
    rw [hU] at H
    exact (by exact_mod_cast Finset.card_le_card hSub : (S.card:ℝ)≤_).trans H
  rw [hSC,hAC,Nat.cast_mul] at hCard
  have hPow:(2*r)^β≤2*r^β:=by
    rw [Real.mul_rpow (by norm_num) hr0.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
    have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) hβ1
    rwa [Real.rpow_one] at H
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  apply (le_of_mul_le_mul_right ?_ hkR)
  calc
    _≤B*(2*r)^β*M:=hCard
    _≤B*(2*r^β)*(L*k*W.card):=mul_le_mul (mul_le_mul_of_nonneg_left hPow hB) hMass (Nat.cast_nonneg _) (by positivity)
    _=_:=by ring

theorem wwGlobal_dense_union (l:ℕ)(U W:Finset TubeLabel){H:ℝ}
    (hH:∀T∈W,H≤((tubeFiber l U T).card:ℝ)):
    H*W.card≤(U.card:ℝ):=by
  calc
    _=∑T∈W,H:=by simp [mul_comm]
    _≤∑T∈W,((tubeFiber l U T).card:ℝ):=Finset.sum_le_sum hH
    _≤(U.card:ℝ):=by
      have hZ:∀T∉U.image (coarseLabel l),tubeFiber l U T=∅:=by
        intro T hT
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        apply hT
        obtain ⟨hw,he⟩:=Finset.mem_filter.mp hw
        exact Finset.mem_image.mpr ⟨w,hw,he⟩
      have hEq:(∑T∈W,((tubeFiber l U T).card:ℝ))=
        ∑T∈W∩U.image (coarseLabel l),((tubeFiber l U T).card:ℝ):=by
        rw [Finset.sum_subset Finset.inter_subset_left]
        intro T hT hn
        rw [hZ T (fun h=>hn (Finset.mem_inter.mpr ⟨hT,h⟩))];simp
      rw [hEq,←Nat.cast_sum]
      exact_mod_cast tubeFiber_count_sum l U _ Finset.inter_subset_right

end
end R532.OS29
