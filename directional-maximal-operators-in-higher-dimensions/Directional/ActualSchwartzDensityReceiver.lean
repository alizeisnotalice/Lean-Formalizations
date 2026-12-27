module

public import Directional.ActualSelectionSeparation
public import Directional.BoxFourier
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Convex.Integral

/-! ## Directional.ActualSelectionCompact -/

@[expose] public section
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d k:ℕ}

def avoidBand (h g:Form (EVec d)) (η a:ℝ) (T:Finset (EVec d)):Prop:=
  ∃ u∈T,η*|a|/16 ≤ |g u/h u-a|

/-- Compact finite-intersection extension of the *simultaneous* selection.
The only remaining topological prerequisite is the separately stated
odd-sphere zero principle for its actual dimension. -/
theorem simultaneous_selection_of_oddZero
    (h:Fin k→Form (EVec d)) (H:Set (Finset (EVec d)))
    (hH:∀ T∈H, T.Nonempty ∧ Submodule.span ℝ (↑T:Set (EVec d))=⊤)
    (hh:∀ i T,T∈H→∀ u∈T,h i u≠0) {η:ℝ}(hη:0<η)
    (hNo:∀ i T0 T1,T0∈H→T1∈H→∀ g:Form (EVec d),
        (∀ u∈T0,|g u/h i u-0| ≤ η)→(∀ u∈T1,|g u/h i u-1| ≤ η)→False)
    (hBU:OddSphereZero d k):
    ∃ g:Form (EVec d),g≠0∧∀ i T,T∈H→∀ a:ℝ,a≠0→avoidBand (h i) g η a T:=by
  classical
  let I:=Fin k×{T:Finset (EVec d)//T∈H}×{a:ℝ//a≠0}
  let K:I→Set (EVec d):=fun p=>{v|∃ u∈p.2.1.val,η*|p.2.2.val|/16 ≤ |quotientBy (h p.1) v u-p.2.2.val|}
  have hcl:∀ p:I,IsClosed (K p):=by
    intro p
    have he:K p=⋃ u∈p.2.1.val,{v:EVec d|η*|p.2.2.val|/16 ≤ |quotientBy (h p.1) v u-p.2.2.val|}:=by ext v;simp [K]
    rw [he]
    exact isClosed_biUnion_finset (fun u _=>isClosed_le continuous_const
      (((continuous_id.inner continuous_const).div_const (h p.1 u)).sub continuous_const).abs)
  have hF:∀ J:Finset I,(sphere (0:EVec d) 1∩⋂ p∈J,K p).Nonempty:=by
    intro J
    by_cases hJ:J.Nonempty
    · let U:Finset (Finset (EVec d)):=J.image (fun p=>p.2.1.val)
      have hU:∀ T∈U,T∈H:=by
        intro T ht
        obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp ht
        exact p.2.1.property
      have hUn:U.Nonempty:=hJ.image _
      have hN:0<U.card:=Finset.card_pos.mpr hUn
      let e:Fin U.card≃↑U:=(Finset.equivFin U).symm
      let A:SelectionFamily d U.card:=
        ⟨fun i=>(e i).val,fun i=>(hH _ (hU _ (e i).property)).1,
          fun i=>(hH _ (hU _ (e i).property)).2⟩
      have hA:∀ i j u,u∈A.witnesses j→h i u≠0:=by
        intro i j u hu;exact hh i _ (hU _ (e j).property) u hu
      have hANo:∀ i:Fin k,∀ j l:Fin U.card,∀ g:Form (EVec d),
        (∀ u∈A.witnesses j,|g u/h i u-0| ≤ η)→(∀ u∈A.witnesses l,|g u/h i u-1| ≤ η)→False:=
        fun i j l=>hNo i _ _ (hU _ (e j).property) (hU _ (e l).property)
      obtain ⟨v,hv,hvA⟩:=finite_simultaneous_selection_of_oddZero A hN h hA hη hANo hBU
      refine ⟨v,by simpa [mem_sphere,dist_zero_right] using hv,?_⟩
      apply mem_iInter.mpr;intro p
      apply mem_iInter.mpr;intro hp
      have ht:p.2.1.val∈U:=Finset.mem_image.mpr ⟨p,hp,rfl⟩
      let j:Fin U.card:=e.symm ⟨p.2.1.val,ht⟩
      have he:A.witnesses j=p.2.1.val:=congrArg Subtype.val (e.apply_symm_apply ⟨p.2.1.val,ht⟩)
      have H0:=hvA p.1 j p.2.2.val p.2.2.property
      rw [he] at H0
      exact H0
    · have he:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hJ
      obtain ⟨v,hv,_⟩:=hBU (fun _=>0) continuous_const (by simp)
      refine ⟨v,by simpa [mem_sphere,dist_zero_right] using hv,?_⟩
      simp [he]
  obtain ⟨v,hv,hvK⟩:=(isCompact_sphere (0:EVec d) 1).inter_iInter_nonempty K hcl hF
  let g:Form (EVec d):=(innerSL ℝ v).toLinearMap
  have hvn:‖v‖=1:=by simpa [mem_sphere,dist_zero_right] using hv
  have hgn:g≠0:=by
    intro he
    have H0:=LinearMap.congr_fun he v
    change ⟪v,v⟫_ℝ=0 at H0
    rw [real_inner_self_eq_norm_sq,hvn] at H0
    norm_num at H0
  refine ⟨g,hgn,?_⟩
  intro i T ht a ha
  let p:I:=(i,⟨T,ht⟩,⟨a,ha⟩)
  exact mem_iInter.mp hvK p

/-- A width-r positive interval is covered by uniformly many forbidden
relative windows, including all endpoints. -/
lemma positive_annulus_windows {η r:ℝ}(hη:0<η)(hr:0<r) (N:ℕ)
    (hN:0<N)(hNη:128/η ≤ (N:ℝ)):
    ∃ c:Fin N→ℝ,(∀ i,0<c i) ∧ ∀ x∈Icc r (2*r),∃ i,|x-c i| < η * |c i|/16:=by
  let c:Fin N→ℝ:=fun i=>refinedMid (r/2) (3*r/2) N i
  have hNreal:0<(N:ℝ):=by exact_mod_cast hN
  have hci:∀ i,r≤ c i:=by
    intro i
    have H:=(refinedMid_bounds (by linarith:0<r/2) i (i:=3*r/2)).1
    dsimp [c]
    linarith
  refine ⟨c,fun i=>hr.trans_le (hci i),?_⟩
  intro x hx
  have hx':|x-3*r/2| ≤ r/2:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨i,hi⟩:=refinedMid_cover (by linarith:0<r/2) hN hx'
  refine ⟨i,hi.trans_lt ?_⟩
  rw [abs_of_pos (hr.trans_le (hci i))]
  have H:128≤(N:ℝ)*η:=(div_le_iff₀ hη).mp hNη
  have H1:r/2/(N:ℝ)≤η*r/256:=by
    apply (div_le_iff₀ hNreal).mpr
    nlinarith [mul_le_mul_of_nonneg_left H hr.le]
  exact H1.trans_lt (by nlinarith [hη,hr,hci i,mul_le_mul_of_nonneg_left (hci i) hη.le])

lemma annulus_windows {η r:ℝ}(hη:0<η)(hr:0<r) (N:ℕ)
    (hN:0<N)(hNη:128/η ≤ (N:ℝ)):
    ∃ c:Fin (N+N)→ℝ,(∀ i,c i≠0) ∧ ∀ x:ℝ,r≤ |x|→|x| ≤2*r→
      ∃ i,|x-c i| < η * |c i|/16:=by
  obtain ⟨c,hc,hcov⟩:=positive_annulus_windows hη hr N hN hNη
  let C:Fin (N+N)→ℝ:=Fin.addCases c (fun i=> -c i)
  refine ⟨C,?_ ,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j;simpa [C] using (hc j).ne'
    · intro j;simpa only [C,Fin.addCases_right,neg_ne_zero] using (hc j).ne'
  intro x hxr hxR
  obtain ⟨i,hi⟩:=hcov |x| ⟨hxr,hxR⟩
  by_cases hx:0≤ x
  · refine ⟨Fin.castAdd N i,?_⟩
    simpa [C,abs_of_nonneg hx] using hi
  · refine ⟨Fin.natAdd N i,?_⟩
    rw [abs_of_neg (lt_of_not_ge hx)] at hi
    have he:|-x-c i|=|x-(-c i)|:=by rw [show -x-c i=-(x-(-c i)) by ring,abs_neg]
    simpa only [C,Fin.addCases_right,he,abs_neg] using hi

end
end Directional

end

/-! ## Directional.ActualRankReduction -/

@[expose] public section
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d k:ℕ}

def rankSmall (h:Fin k→Form (EVec d))(η:ℝ)(S U:Set (EVec d)):Prop:=
  Submodule.span ℝ U≠⊤∨∃ i,treeWeight (h i) η U<treeWeight (h i) η S

def selectionCells (η:ℝ):ℕ:=⌈128/η⌉₊+1

/-- Literal rank reduction corollary: one new form, simultaneously for
every old denominator and every positive annular radius, covering by
boundedly many small sets. No arbitrary per-pair change of the new form. -/
theorem rank_reduction_of_oddZero (h:Fin k→Form (EVec d)) {η:ℝ}(hη:0<η)
    (S:Set (EVec d))(hSpan:Submodule.span ℝ S=⊤)(hSn:S.Nonempty)
    (hhn:∀ i u,u∈S→h i u≠0)(hfin:∀ i,treeWeight (h i) η S≠⊤)
    (hBU:OddSphereZero d k):
    ∃ g:Form (EVec d),g≠0∧∀ i (r:ℝ),0<r→
      ∃ F:Fin (selectionCells η+selectionCells η)→Set (EVec d),
      ratioAnnulus (h i) g r S⊆⋃ j,F j ∧ ∀ j,F j⊆S ∧ rankSmall h η S (F j):=by
  classical
  let H:Set (Finset (EVec d)):=
    {T|(↑T:Set (EVec d))⊆S∧Submodule.span ℝ (↑T:Set (EVec d))=⊤∧
      ∀ i,treeWeight (h i) η (↑T:Set (EVec d))=treeWeight (h i) η S}
  have hH:∀ T∈H,T.Nonempty∧Submodule.span ℝ (↑T:Set (EVec d))=⊤:=by
    intro T ht
    refine ⟨?_ ,ht.2.1⟩
    by_contra ht0
    have he:T=∅:=Finset.not_nonempty_iff_eq_empty.mp ht0
    have hb:Submodule.span ℝ (↑T:Set (EVec d))=⊥:=by rw [he,Finset.coe_empty,Submodule.span_empty]
    have hbot:(⊤:Submodule ℝ (EVec d))=⊥:=ht.2.1.symm.trans hb
    -- With d=0 and k=0 a nonempty zero-only family would contradict the odd-zero interface.
    obtain ⟨v,hv,_⟩:=hBU (fun _=>0) continuous_const (by simp)
    have hmem:v∈(⊥:Submodule ℝ (EVec d)):=by rw [←hbot];exact Submodule.mem_top
    have hz:v=0:=by simpa using hmem
    rw [hz,norm_zero] at hv
    norm_num at hv
  have hHH:∀ i T,T∈H→∀ u∈T,h i u≠0:=fun i T ht u hu=>hhn i u (ht.1 hu)
  have hNo:∀ i T0 T1,T0∈H→T1∈H→∀ g:Form (EVec d),
        (∀ u∈T0,|g u/h i u-0| ≤ η)→(∀ u∈T1,|g u/h i u-1| ≤ η)→False:=
    fun i T0 T1 h0 h1=>actual_rank_witness_no_separation h η S hfin hhn hSn i h0.1 h1.1 (h0.2.2 i) (h1.2.2 i)
  obtain ⟨g,hg,hSel⟩:=simultaneous_selection_of_oddZero h H hH hHH hη hNo hBU
  refine ⟨g,hg,?_⟩
  intro i r hr
  let N:=selectionCells η
  have hN:0<N:=by simp [N,selectionCells]
  have hNη:128/η≤(N:ℝ):=by
    unfold N selectionCells
    push_cast
    linarith [Nat.le_ceil (128/η)]
  obtain ⟨c,hc,hcov⟩:=annulus_windows hη hr N hN hNη
  let F:Fin (N+N)→Set (EVec d):=fun j=>{u∈S | |g u/h i u-c j| <η*|c j|/16}
  have hF:∀ j,F j⊆S:=fun j u hu=>hu.1
  refine ⟨F,?_ ,?_⟩
  · intro u hu
    obtain ⟨j,hj⟩:=hcov (g u/h i u) hu.2.2.1 hu.2.2.2
    exact mem_iUnion.mpr ⟨j,hu.1,hj⟩
  · intro j
    refine ⟨hF j,?_⟩
    unfold rankSmall
    by_cases hsp:Submodule.span ℝ (F j)=⊤
    swap
    · exact Or.inl hsp
    by_cases hex:∃ l,treeWeight (h l) η (F j)<treeWeight (h l) η S
    · exact Or.inr hex
    exfalso
    have hEq:∀ l,treeWeight (h l) η (F j)=treeWeight (h l) η S:=fun l=>
      le_antisymm (treeWeight_mono (hF j)) (le_of_not_gt (fun H=>hex ⟨l,H⟩))
    obtain ⟨T,hT,hTs,hTe⟩:=actual_simultaneous_finite_witness h η (F j) (fun l=>by rw [hEq];exact hfin l)
    have htH:T∈H:=⟨hT.trans (hF j),hTs.trans hsp,fun l=>(hTe l).trans (hEq l)⟩
    obtain ⟨u,hu,havoid⟩:=hSel i T htH (c j) (hc j)
    exact (not_lt_of_ge havoid) (hT hu).2

/-- Uniform finite list of dyadic slices covering a positive band whose
outer-to-inner radius ratio is at most 2^N. Both endpoint conventions
are handled, not just open annuli. -/
lemma dyadic_band_indices {r M:ℝ}(hr:0<r)(N:ℕ)(hM:M≤(2:ℝ)^N):
    ∃ a:Fin (N+2)→ℤ,∀ x:ℝ,r≤ x→x≤ M*r→∃ i,(2:ℝ)^(a i)<x ∧ x≤2^(a i+1):=by
  obtain ⟨j,hj⟩:=exists_mem_Ioc_zpow hr (by norm_num:1<(2:ℝ))
  refine ⟨fun i=>j+i.val,?_⟩
  intro x hxl hxu
  obtain ⟨l,hl⟩:=exists_mem_Ioc_zpow (hr.trans_le hxl) (by norm_num:1<(2:ℝ))
  have hlo:j≤ l:=by
    by_contra! H
    have hm:(2:ℝ)^(l+1)≤2^j:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hl.2.trans hm) (hj.1.trans_le hxl)
  have hU:x≤(2:ℝ)^(j+(N:ℤ)+1):=by
    calc
      x≤ M*r:=hxu
      _≤(2:ℝ)^N * r:=mul_le_mul_of_nonneg_right hM hr.le
      _≤(2:ℝ)^N * (2:ℝ)^(j+1):=mul_le_mul_of_nonneg_left hj.2 (by positivity)
      _=_:=by rw [←zpow_natCast,←zpow_add₀ (by norm_num)];congr 1;omega
  have hhi:l≤ j+(N:ℤ)+1:=by
    by_contra! H
    have hm:(2:ℝ)^(j+(N:ℤ)+1)≤2^l:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hU.trans hm) hl.1
  let i:Fin (N+2):=⟨Int.toNat (l-j),by omega⟩
  have he:j+(i.val:ℤ)=l:=by dsimp [i];omega
  refine ⟨i,?_⟩
  change (2:ℝ)^(j+(i.val:ℤ))<x ∧ x≤2^(j+(i.val:ℤ)+1)
  rw [he];exact hl

def ratioInterval (H G:Form (EVec d))(r M:ℝ)(S:Set (EVec d)):Set (EVec d):=
  {u∈S|H u≠0∧r≤ |G u/H u|∧ |G u/H u| ≤ M*r}

lemma complexity_ratioInterval (H G:Form (EVec d))(S:Set (EVec d)){b N:ℕ}{r M:ℝ}
    (hr:0<r)(hM:M≤(2:ℝ)^N)(hOld:∀ l,Complexity d b (ratioSlice H G l S)):
    Complexity d (b+(N+2)) (ratioInterval H G r M S):=by
  obtain ⟨a,ha⟩:=dyadic_band_indices hr N hM
  apply complexity_finite_cover (N+2) (fun i=>ratioSlice H G (a i) S) (fun i=>hOld _)
  intro u hu
  obtain ⟨i,hi⟩:=ha _ hu.2.2.1 hu.2.2.2
  exact mem_iUnion.mpr ⟨i,hu.1,hu.2.1,hi.1,hi.2⟩

lemma ratioInterval_reverse (H G:Form (EVec d))(S:Set (EVec d)){r M:ℝ}(hr:0<r)(hM:0<M):
    ratioInterval H G r M S⊆ratioInterval G H (1/(M*r)) M S:=by
  intro u hu
  have hg:G u≠0:=by intro he;have H0:=hu.2.2.1;rw [he,zero_div,abs_zero] at H0;linarith
  have hq:0 < |G u/H u| :=hr.trans_le hu.2.2.1
  have he:|H u/G u|=1/|G u/H u| :=by rw [abs_div,abs_div];field_simp [abs_ne_zero.mpr hg,abs_ne_zero.mpr hu.2.1]
  refine ⟨hu.1,hg,?_⟩
  rw [he]
  constructor
  · exact one_div_le_one_div_of_le hq hu.2.2.2
  · have H0:=one_div_le_one_div_of_le hr hu.2.2.1
    have he:M*(1/(M*r))=1/r:=by field_simp [hM.ne',hr.ne']
    rwa [he]

end
end Directional

end

/-! ## Directional.ActualDependentCover -/

@[expose] public section
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {d k:ℕ}

def allPairSlices (h:Fin k→Form (EVec d))(S:Set (EVec d))(b:ℕ):Prop:=
  ∀ i j,i≠j→∀ l:ℤ,Complexity d b (ratioSlice (h i) (h j) l S)
def allNewAnnuli (h:Fin k→Form (EVec d))(g:Form (EVec d))(S:Set (EVec d))(b:ℕ):Prop:=
  ∀ i r,0<r → Complexity d b (ratioAnnulus (h i) g r S)

/-- A nonzero dependent new form completes the construction using only
boundedly many comparable-coefficient old bands and dominant-term new
annuli. The uniform bound does not depend on any coefficients or scales. -/
theorem actual_dependent_cover (h:Fin k→Form (EVec d))(g:Form (EVec d))
    (hk:0<k)(hg:g≠0)(hgdep:g∈Submodule.span ℝ (range h))
    (S:Set (EVec d))(hhn:∀ i u,u∈S→h i u≠0)
    (b c:ℕ)(hOld:allPairSlices h S b)(hNew:allNewAnnuli h g S c):
    Complexity d (max (b+(2*k+2)) c+k*k+2*k+1) S:=by
  classical
  obtain ⟨a,ha⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hgdep
  have hEval:∀ u:EVec d,g u=∑ j:Fin k,a j*h j u:=by
    intro u
    have H:=LinearMap.congr_fun ha u
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using H.symm
  let M:ℝ:=2*(k:ℝ)
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hMp:0<M:=by dsimp [M];positivity
  have hM2:M≤(2:ℝ)^(2*k):=by
    unfold M
    have H:=Nat.two_mul_sq_add_one_le_two_pow_two_mul k
    have H1:2*k≤2*k^2+1:=by nlinarith
    exact_mod_cast H1.trans H
  let O:Fin k×Fin k→Set (EVec d):=fun q=>
    if q.1≠q.2 ∧ a q.1≠0 ∧ a q.2≠0 then
      ratioInterval (h q.1) (h q.2) (|a q.1| /(M * |a q.2|)) M S else ∅
  let N:Fin k×Fin 2→Set (EVec d):=fun q=>
    if a q.1≠0 then ratioAnnulus (h q.1) g (if q.2=0 then |a q.1| /2 else |a q.1|) S else ∅
  let B:=max (b+(2*k+2)) c
  have hO:∀ q,Complexity d B (O q):=by
    intro q
    unfold O
    split_ifs with hq
    · have hr:0 < |a q.1| /(M * |a q.2|):=div_pos (abs_pos.mpr hq.2.1) (mul_pos hMp (abs_pos.mpr hq.2.2))
      exact complexity_mono_cost (complexity_ratioInterval (h q.1) (h q.2) S hr hM2 (hOld q.1 q.2 hq.1)) (le_max_left ..)
    · exact complexity_empty d B
  have hN:∀ q,Complexity d B (N q):=by
    intro q
    unfold N
    split_ifs with hq
    · have hr:0 < |a q.1| /2:=div_pos (abs_pos.mpr hq) (by norm_num)
      exact complexity_mono_cost (hNew q.1 _ hr) (le_max_right ..)
    · exact complexity_mono_cost (hNew q.1 _ (abs_pos.mpr hq)) (le_max_right ..)
    · exact complexity_empty d B
  have hcover:S⊆(⋃ q,O q)∪⋃ q,N q:=by
    intro u hu
    let A:Fin k→ℝ:=fun j=>a j*h j u
    let amax:ℝ:=Finset.univ.sup' ⟨⟨0,hk⟩,Finset.mem_univ _⟩ (fun j=>|A j|)
    obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' (show (Finset.univ:Finset (Fin k)).Nonempty from ⟨⟨0,hk⟩,Finset.mem_univ _⟩) (fun j=>|A j|)
    have hi':amax=|A i| :=hi
    have hmax:∀ j,|A j| ≤ amax:=fun j=>Finset.le_sup' (fun j=>|A j|) (Finset.mem_univ j)
    have hpos:0<amax:=by
      by_cases H:0<amax
      · exact H
      exfalso
      have h0:∀ j,A j=0:=fun j=>abs_eq_zero.mp (le_antisymm ((hmax j).trans (le_of_not_gt H)) (abs_nonneg _))
      have ha0:∀ j,a j=0:=fun j=>(mul_eq_zero.mp (h0 j)).resolve_right (hhn j u hu)
      apply hg
      rw [←ha];simp [ha0]
    have hi0:a i≠0:=by
      intro he
      rw [hi',show A i=0 by simp [A,he],abs_zero] at hpos
      exact lt_irrefl _ hpos
    by_cases hcomp:∃ j:Fin k,j≠i∧amax/M≤ |A j|
    · obtain ⟨j,hji,hj⟩:=hcomp
      have hj0:a j≠0:=by
        intro he;rw [show A j=0 by simp [A,he],abs_zero] at hj
        exact (not_lt_of_ge hj) (div_pos hpos hMp)
      have hjI:i≠j:=Ne.symm hji
      have hratio:|a i| /(M * |a j|)≤ |h j u/h i u| ∧ |h j u/h i u| ≤ M*(|a i| /(M * |a j|)):=by
        rw [abs_div,div_le_div_iff₀ (mul_pos hMp (abs_pos.mpr hj0)) (abs_pos.mpr (hhn i u hu))]
        have H:|a i| *|h i u| ≤ |a j| *|h j u| *M:=by
          rw [div_le_iff₀ hMp,hi'] at hj
          simpa [A,abs_mul] using hj
        constructor
        · nlinarith
        · have H0:=hmax j
          rw [hi'] at H0
          simp only [A,abs_mul] at H0
          have he:M*(|a i| /(M * |a j|))=|a i| /|a j| :=by field_simp [hMp.ne',abs_ne_zero.mpr hj0] <;> ring
          rw [he,div_le_div_iff₀ (abs_pos.mpr (hhn i u hu)) (abs_pos.mpr hj0)]
          nlinarith
      apply Or.inl
      refine mem_iUnion.mpr ⟨(i,j),?_⟩
      have hq:i≠j∧a i≠0∧a j≠0:=⟨hjI,hi0,hj0⟩
      change u∈(if i≠j∧a i≠0∧a j≠0 then ratioInterval (h i) (h j) (|a i|/(M*|a j|)) M S else ∅)
      rw [if_pos hq]
      exact ⟨hu,hhn i u hu,hratio.1,hratio.2⟩
    · push_neg at hcomp
      let R:=∑ j∈Finset.univ.erase i,A j
      have hR:|R| ≤ amax/2:=by
        calc
          _≤∑ j∈Finset.univ.erase i,|A j| :=Finset.abs_sum_le_sum_abs _ _
          _≤∑ _j∈Finset.univ.erase i,amax/M:=
            Finset.sum_le_sum (fun j hj=>(hcomp j (Finset.mem_erase.mp hj).1).le)
          _=((k-1:ℕ):ℝ)*(amax/M):=by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          _≤ amax/2:=by
            have hk1:((k-1:ℕ):ℝ)≤ k:=by exact_mod_cast Nat.sub_le k 1
            have H:=mul_le_mul_of_nonneg_right hk1 (div_nonneg hpos.le hMp.le)
            exact H.trans_eq (by dsimp [M];field_simp [hkR.ne'] <;> ring)
      have hSum:g u=A i+R:=by
        rw [hEval]
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hBounds:amax/2≤ |g u| ∧ |g u| ≤2*amax:=by
        have H1:=abs_add_le (A i) R
        rw [←hi'] at H1
        have H2:=abs_sub (A i+R) R
        rw [add_sub_cancel_right,←hi'] at H2
        rw [hSum]
        exact ⟨by linarith,by linarith⟩
      have hI:|a i| /2≤ |g u/h i u| ∧ |g u/h i u| ≤2 * |a i| :=by
        rw [abs_div]
        have hu0:0 < |h i u| :=abs_pos.mpr (hhn i u hu)
        constructor
        · apply (le_div_iff₀ hu0).mpr
          rw [hi',show |A i|=|a i| *|h i u| by simp [A,abs_mul]] at hBounds
          linarith [hBounds.1]
        · apply (div_le_iff₀ hu0).mpr
          rw [hi',show |A i|=|a i| *|h i u| by simp [A,abs_mul]] at hBounds
          nlinarith [hBounds.2]
      apply Or.inr
      by_cases hmid:|g u/h i u| ≤ |a i|
      · refine mem_iUnion.mpr ⟨(i,0),?_⟩
        change u∈(if a i≠0 then ratioAnnulus (h i) g (if (0:Fin 2)=0 then |a i|/2 else |a i|) S else ∅)
        rw [if_pos hi0,if_pos rfl]
        exact ⟨hu,hhn i u hu,hI.1,by linarith⟩
      · refine mem_iUnion.mpr ⟨(i,1),?_⟩
        change u∈(if a i≠0 then ratioAnnulus (h i) g (if (1:Fin 2)=0 then |a i|/2 else |a i|) S else ∅)
        rw [if_pos hi0,if_neg (show (1:Fin 2)≠0 by decide)]
        exact ⟨hu,hhn i u hu,(lt_of_not_ge hmid).le,hI.2⟩
  have hOU:Complexity d (B+k*k) (⋃ q,O q):=by
    have H:=complexity_finset_union (Finset.univ:Finset (Fin k×Fin k)) O (fun q _=>hO q)
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Finset.mem_univ, iUnion_true] using H
  have hNU:Complexity d (B+k*2) (⋃ q,N q):=by
    have H:=complexity_finset_union (Finset.univ:Finset (Fin k×Fin 2)) N (fun q _=>hN q)
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Finset.mem_univ, iUnion_true] using H
  apply complexity_hereditary _ hcover
  apply Complexity.union
  · exact complexity_mono_cost hOU (by omega)
  · exact complexity_mono_cost hNU (by omega)

end
end Directional

end

/-! ## Directional.ActualComplexityHelpers -/

@[expose] public section
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d k:ℕ}

def rankSum (h:Fin k→Form (EVec d))(η:ℝ)(S:Set (EVec d)):ℕ:=
  ∑ i:Fin k,(treeWeight (h i) η S).toNat
lemma rank_of_adaptive_bound (η:ℝ)(S:Set (EVec d)){R:ℕ}
    (hS:adaptiveWeight η S≤(R:ℕ∞))(l:Form (EVec d)):treeWeight l η S≤(R:ℕ∞):=
  (le_iSup (fun h=>treeWeight h η S) l).trans hS
lemma rank_finite_of_bound (η:ℝ)(S:Set (EVec d)){R:ℕ}
    (hS:adaptiveWeight η S≤(R:ℕ∞))(l:Form (EVec d)):treeWeight l η S≠⊤:=
  (lt_of_le_of_lt (rank_of_adaptive_bound η S hS l) (ENat.coe_lt_top R)).ne
lemma rankSum_bound (h:Fin k→Form (EVec d))(η:ℝ)(S:Set (EVec d)){R:ℕ}
    (hS:adaptiveWeight η S≤(R:ℕ∞)):rankSum h η S≤ k*R:=by
  unfold rankSum
  calc
    _≤∑ _i:Fin k,R:=Finset.sum_le_sum (fun i _=>ENat.toNat_le_of_le_coe (rank_of_adaptive_bound η S hS (h i)))
    _=_:=by simp

lemma rankSum_strict (h:Fin k→Form (EVec d))(η:ℝ){S U:Set (EVec d)}(hU:U⊆S)
    (hf:∀ i,treeWeight (h i) η S≠⊤)(hdrop:∃ i,treeWeight (h i) η U<treeWeight (h i) η S):
    rankSum h η U<rankSum h η S:=by
  obtain ⟨i,hi⟩:=hdrop
  have hfi:treeWeight (h i) η U≠⊤:=(hi.trans_le le_top).ne
  have hlt:(treeWeight (h i) η U).toNat<(treeWeight (h i) η S).toNat:=by
    apply ENat.coe_lt_coe.mp
    rwa [ENat.coe_toNat hfi,ENat.coe_toNat (hf i)]
  unfold rankSum
  exact Finset.sum_lt_sum (fun j _=>ENat.toNat_le_toNat (treeWeight_mono hU) (hf j)) ⟨i,Finset.mem_univ _,hlt⟩

lemma allPairSlices_hereditary (h:Fin k→Form (EVec d)){S U:Set (EVec d)}(hU:U⊆S)
    {b:ℕ}(hOld:allPairSlices h S b):allPairSlices h U b:=
  fun i j hij l=>complexity_hereditary (hOld i j hij l) (fun u hu=>⟨hU hu.1,hu.2⟩)

lemma complexity_ambient_small (d b:ℕ)(hd:d≤1)(S:Set (EVec d)):Complexity d b S:=by
  by_cases h0:d=0
  · subst d;exact Complexity.axis S 0 (fun u _=>⟨0,Subsingleton.elim _ _⟩)
  · have h1:d=1:=by omega
    subst d
    let v:EVec 1:=EuclideanSpace.single 0 1
    refine Complexity.axis S v (fun u _=>⟨u 0,?_⟩)
    ext i
    have he:i=0:=Subsingleton.elim _ _
    subst i
    simp [v,PiLp.ofLp_single,Pi.single_apply]

/-- Genuine proper span reduction: choose coordinates on the actual span
and pull back every allowed linear test to the smaller Euclidean space. -/
theorem complexity_proper_span {η:ℝ}{R B:ℕ}
    (hSmall:∀ m<d,∀ S:Set (EVec m),adaptiveWeight η S≤(R:ℕ∞) → Complexity m B S)
    {S:Set (EVec d)}(hS:adaptiveWeight η S≤(R:ℕ∞))
    (hsp:Submodule.span ℝ S≠⊤):Complexity d B S:=by
  let W:=Submodule.span ℝ S
  let m:=Module.finrank ℝ W
  have hm:m<d:=by
    have H:=Submodule.finrank_lt hsp
    rw [finrank_euclideanSpace_fin] at H
    exact H
  let T:EVec m≃ₗ[ℝ]W:=LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin])
  let A:EVec m→ₗ[ℝ]EVec d:=W.subtype.comp T.toLinearMap
  have hA:Function.Injective A:=Subtype.val_injective.comp T.injective
  let U:=A⁻¹' S
  have he:A '' U=S:=by
    ext u;constructor
    · rintro ⟨v,hv,rfl⟩;exact hv
    · intro hu
      let w:W:=⟨u,Submodule.subset_span hu⟩
      refine ⟨T.symm w,?_,?_⟩
      · change A (T.symm w)∈S
        change ((T (T.symm w)):EVec d)∈S
        rw [T.apply_symm_apply];exact hu
      · change ((T (T.symm w)):EVec d)=u
        rw [T.apply_symm_apply]
  rw [←he]
  exact Complexity.linearImage A hA U (hSmall m hm U (rank_bound_preimage η A hA hS))

lemma full_span_nonempty {S:Set (EVec d)}(hd:0<d)(hsp:Submodule.span ℝ S=⊤):S.Nonempty:=by
  by_contra H
  have he:S=∅:=not_nonempty_iff_eq_empty.mp H
  rw [he,Submodule.span_empty] at hsp
  have hvec:EuclideanSpace.single ⟨0,hd⟩ (1:ℝ) ∈(⊥:Submodule ℝ (EVec d)):=by rw [hsp];trivial
  have hz:EuclideanSpace.single (⟨0,hd⟩:Fin d) (1:ℝ)=(0:EVec d):=by simpa using hvec
  have H:=congrArg (fun v:EVec d=>v (⟨0,hd⟩:Fin d)) hz
  simp [PiLp.ofLp_single,Pi.single_apply] at H

lemma zero_set_proper_span (g:Form (EVec d))(hg:g≠0)(S:Set (EVec d)):
    Submodule.span ℝ {u∈S|g u=0}≠⊤:=by
  intro he
  have H:Submodule.span ℝ {u∈S|g u=0}≤ LinearMap.ker g:=
    Submodule.span_le.mpr (fun _ hu=>LinearMap.mem_ker.mpr hu.2)
  rw [he] at H
  apply hg
  ext u
  exact LinearMap.mem_ker.mp (H Submodule.mem_top)

/-- A basis of genuine coordinate functionals is an invertible linear
coordinate map on the actual Euclidean space. -/
def formCoordinates (h:Fin d→Form (EVec d)):EVec d→ₗ[ℝ]EVec d:=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap.comp (LinearMap.pi h)
lemma formCoordinates_apply (h:Fin d→Form (EVec d))(u:EVec d)(i:Fin d):
    formCoordinates h u i=h i u:=rfl
lemma formCoordinates_injective (h:Fin d→Form (EVec d))(hli:LinearIndependent ℝ h):
    Function.Injective (formCoordinates h):=by
  have hsp:Submodule.span ℝ (range h)=⊤:=hli.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin,Subspace.dual_finrank_eq,finrank_euclideanSpace_fin])
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hZ:∀ i,h i u=0:=by
    intro i
    have H:=congrArg (fun w:EVec d=>w i) (LinearMap.mem_ker.mp hu)
    exact H
  let g:Form (EVec d):=(innerSL ℝ u).toLinearMap
  have hg:g∈Submodule.span ℝ (range h):=by rw [hsp];exact Submodule.mem_top
  obtain ⟨a,ha⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
  have H:=LinearMap.congr_fun ha u
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hZ,mul_zero,Finset.sum_const_zero] at H
  change 0=⟪u,u⟫_ℝ at H
  rw [real_inner_self_eq_norm_sq] at H
  exact norm_eq_zero.mp (by nlinarith)
def formCoordinateEquiv (h:Fin d→Form (EVec d))(hli:LinearIndependent ℝ h):EVec d≃ₗ[ℝ]EVec d:=
  LinearEquiv.ofBijective (formCoordinates h) ⟨formCoordinates_injective h hli,
    LinearMap.injective_iff_surjective.mp (formCoordinates_injective h hli)⟩

lemma formCoordinateEquiv_form (h:Fin d→Form (EVec d))(hli:LinearIndependent ℝ h)(i:Fin d):
    (coordForm i).comp (formCoordinateEquiv h hli).toLinearMap=h i:=by ext u;rfl

lemma complexity_full_coordinates {d b:ℕ}(hd:2≤ d)(h:Fin d→Form (EVec d))
    (hli:LinearIndependent ℝ h)(S:Set (EVec d))(hn:∀ i u,u∈S→h i u≠0)
    (hOld:allPairSlices h S b):Complexity d (b+1) S:=by
  apply Complexity.slice hd (formCoordinateEquiv h hli)
  · intro i
    have he:coordinateZero (fun j=>(coordForm j).comp (formCoordinateEquiv h hli).toLinearMap) i S=∅:=by
      ext u
      change (u∈S∧((coordForm i).comp (formCoordinateEquiv h hli).toLinearMap) u=0)↔u∈∅
      rw [formCoordinateEquiv_form]
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun H=>hn i u H.1 H.2
    rw [he];exact complexity_empty d b
  · intro i j hij l
    rw [formCoordinateEquiv_form,formCoordinateEquiv_form]
    exact hOld i j hij.ne l

lemma ratioSlice_subset_annulus (H G:Form (EVec d))(S:Set (EVec d))(l:ℤ):
    ratioSlice H G l S⊆ratioAnnulus H G ((2:ℝ)^l) S:=by
  intro u hu
  refine ⟨hu.1,hu.2.1,hu.2.2.1.le,?_⟩
  rw [mul_comm (2:ℝ),←zpow_add_one₀ (by norm_num)]
  exact hu.2.2.2

lemma ratioSlice_reverse_subset_annulus (H G:Form (EVec d))(S:Set (EVec d))(l:ℤ):
    ratioSlice G H l S⊆ratioAnnulus H G (1/(2:ℝ)^(l+1)) S:=by
  intro u hu
  have hI:u∈ratioInterval G H ((2:ℝ)^l) 2 S:=ratioSlice_subset_annulus G H S l hu
  have hR:=ratioInterval_reverse G H S (r:=(2:ℝ)^l) (M:=2) (by positivity) (by norm_num) hI
  rw [show (2:ℝ)*2^l=2^(l+1) by rw [zpow_add_one₀ (by norm_num),mul_comm]] at hR
  exact hR

lemma allPairSlices_snoc (h:Fin k→Form (EVec d))(g:Form (EVec d))(S:Set (EVec d))
    {b c:ℕ}(hOld:allPairSlices h S b)(hNew:allNewAnnuli h g S c):
    allPairSlices (Fin.snoc h g) S (max b c):=by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · -- last versus an old coordinate
    intro j
    refine Fin.lastCases ?_ ?_ j
    · intro H l;exact False.elim (H rfl)
    · intro j H l
      simp only [Fin.snoc_last,Fin.snoc_castSucc]
      exact complexity_mono_cost (complexity_hereditary (hNew j _ (by positivity)) (ratioSlice_reverse_subset_annulus (h j) g S l)) (le_max_right ..)
  · intro i j
    refine Fin.lastCases ?_ ?_ j
    · intro H l
      simp only [Fin.snoc_last,Fin.snoc_castSucc]
      exact complexity_mono_cost (complexity_hereditary (hNew i _ (by positivity)) (ratioSlice_subset_annulus (h i) g S l)) (le_max_right ..)
    · intro j H l
      simp only [Fin.snoc_castSucc]
      exact complexity_mono_cost (hOld i j (fun he=>H (congrArg Fin.castSucc he)) l) (le_max_left ..)
end
end Directional

end

/-! ## Directional.ActualComplexityInduction -/

@[expose] public section
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

/-- A bound at one stage of the three-parameter recursion: ambient
dimension d, number k of independent forms, old slice cost b and sum of
depth-plus-one ranks s. The bound is uniform over all forms and sets. -/
def PartialComplexityBound (d R k b s C:ℕ)(η:ℝ):Prop:=
  ∀ (S:Set (EVec d))(h:Fin k→Form (EVec d)),Submodule.span ℝ S=⊤→
    adaptiveWeight η S≤(R:ℕ∞)→LinearIndependent ℝ h→(∀ i u,u∈S→h i u≠0)→
    allPairSlices h S b → rankSum h η S≤ s → Complexity d C S

theorem partial_complexity_induction (hd:2≤ d){η:ℝ}(hη:0<η)
    (R Bproper:ℕ)
    (hProper:∀ S:Set (EVec d),Submodule.span ℝ S≠⊤→adaptiveWeight η S≤(R:ℕ∞) → Complexity d Bproper S)
    (hBU:∀ k<d,OddSphereZero d k):
    ∀ a k:ℕ,a+k=d→0<k→∀ b s:ℕ,∃ C:ℕ,PartialComplexityBound d R k b s C η:=by
  classical
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ihA=>
    intro k hak hk b s
    by_cases ha:a=0
    · have he:k=d:=by omega
      subst k
      exact ⟨b+1,fun S h _ _ hli hn hOld _=>complexity_full_coordinates hd h hli S hn hOld⟩
    · have hkd:k<d:=by omega
      induction s using Nat.strong_induction_on with
      | ind s ihS=>
        have hSmallPkg:∃ B:ℕ,Bproper≤ B∧
            ∀ (S:Set (EVec d))(h:Fin k→Form (EVec d)),
              adaptiveWeight η S≤(R:ℕ∞)→LinearIndependent ℝ h→(∀ i u,u∈S→h i u≠0)→
              allPairSlices h S b → rankSum h η S≤ s→
              ∀ U⊆S,rankSmall h η S U → Complexity d B U:=by
          by_cases hs:s=0
          · refine ⟨Bproper,le_rfl,?_⟩
            intro S h hR hl hn hOld hsum U hU hu
            rcases hu with hspan|hdrop
            · exact hProper U hspan ((adaptiveWeight_mono hU).trans hR)
            · exfalso
              have H:=rankSum_strict h η hU (fun i=>rank_finite_of_bound η S hR (h i)) hdrop
              omega
          · obtain ⟨B0,hB0⟩:=ihS (s-1) (by omega)
            refine ⟨max Bproper B0,le_max_left ..,?_⟩
            intro S h hR hli hn hOld hsum U hU hu
            have hUR:adaptiveWeight η U≤(R:ℕ∞):=(adaptiveWeight_mono hU).trans hR
            by_cases hspan:Submodule.span ℝ U=⊤
            · have hdrop:∃ i,treeWeight (h i) η U<treeWeight (h i) η S:=hu.resolve_left (fun hn=>hn hspan)
              have H:=rankSum_strict h η hU (fun i=>rank_finite_of_bound η S hR (h i)) hdrop
              have hsum':rankSum h η U≤ s-1:=by omega
              exact complexity_mono_cost (hB0 U h hspan hUR hli (fun i u hu=>hn i u (hU hu))
                (allPairSlices_hereditary h hU hOld) hsum') (le_max_right ..)
            · exact complexity_mono_cost (hProper U hspan hUR) (le_max_left ..)
        obtain ⟨B,hBp,hB⟩:=hSmallPkg
        let N:=selectionCells η+selectionCells η
        let Cnew:=B+N
        let b':=max b Cnew
        obtain ⟨Cnext,hNext⟩:=ihA (a-1) (by omega) (k+1) (by omega) (by omega) b' ((k+1)*R)
        let Cdep:=max (b+(2*k+2)) Cnew+k*k+2*k+1
        let Cind:=max Bproper Cnext+1
        refine ⟨max Cdep Cind,?_⟩
        intro S h hspan hR hli hn hOld hsum
        have hSn:=full_span_nonempty (show 0<d by omega) hspan
        obtain ⟨g,hg,hSel⟩:=rank_reduction_of_oddZero h hη S hspan hSn hn
          (fun i=>rank_finite_of_bound η S hR (h i)) (hBU k hkd)
        have hNew:allNewAnnuli h g S Cnew:=by
          intro i r hr
          obtain ⟨F,hcov,hSmall⟩:=hSel i r hr
          exact complexity_finite_cover N F (fun j=>hB S h hR hli hn hOld hsum (F j) (hSmall j).1 (hSmall j).2) hcov
        by_cases hdep:g∈Submodule.span ℝ (range h)
        · exact complexity_mono_cost (actual_dependent_cover h g hk hg hdep S hn b Cnew hOld hNew) (le_max_left ..)
        · let U:Set (EVec d):={u∈S|g u≠0}
          let Z:Set (EVec d):={u∈S|g u=0}
          have hU:U⊆S:=fun _ hu=>hu.1
          have hZ:Z⊆S:=fun _ hu=>hu.1
          have hZR:adaptiveWeight η Z≤(R:ℕ∞):=(adaptiveWeight_mono hZ).trans hR
          have hUR:adaptiveWeight η U≤(R:ℕ∞):=(adaptiveWeight_mono hU).trans hR
          have hZc:Complexity d Bproper Z:=hProper Z (zero_set_proper_span g hg S) hZR
          let hnew:Fin (k+1)→Form (EVec d):=Fin.snoc h g
          have hHli:LinearIndependent ℝ hnew:=linearIndependent_finSnoc.mpr ⟨hli,hdep⟩
          have hHn:∀ i u,u∈U→hnew i u≠0:=by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · intro u hu;change ((Fin.snoc h g:Fin (k+1)→Form (EVec d)) (Fin.last k)) u≠0;rw [Fin.snoc_last];exact hu.2
            · intro i u hu;change ((Fin.snoc h g:Fin (k+1)→Form (EVec d)) i.castSucc) u≠0;rw [Fin.snoc_castSucc];exact hn i u hu.1
          have hPair:allPairSlices hnew U b':=
            allPairSlices_hereditary _ hU (allPairSlices_snoc h g S hOld hNew)
          have hUc:Complexity d (max Bproper Cnext) U:=by
            by_cases hUsp:Submodule.span ℝ U=⊤
            · exact complexity_mono_cost (hNext U hnew hUsp hUR hHli hHn hPair
                (rankSum_bound hnew η U hUR)) (le_max_right ..)
            · exact complexity_mono_cost (hProper U hUsp hUR) (le_max_left ..)
          have hSU:S=Z∪U:=by
            ext u;constructor
            · intro hu;by_cases he:g u=0
              · exact Or.inl ⟨hu,he⟩
              · exact Or.inr ⟨hu,he⟩
            · rintro (hu|hu);exact hu.1;exact hu.1
          rw [hSU]
          exact complexity_mono_cost (Complexity.union (complexity_mono_cost hZc (le_max_left ..)) hUc) (le_max_right ..)

/-- Full structural proposition, once the exact odd-zero principle has
been proved for every target dimension below ambient. The recursive
uniform constant is built before choosing a direction family. -/
theorem actual_complexity_of_oddZero {η:ℝ}(hη:0<η)(R:ℕ)
    (hBU:∀ d k:ℕ,k<d→OddSphereZero d k):
    ∀ d:ℕ,∃ C:ℕ,∀ S:Set (EVec d),adaptiveWeight η S≤(R:ℕ∞) → Complexity d C S:=by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih=>
    by_cases hd:d≤1
    · exact ⟨0,fun S _=>complexity_ambient_small d 0 hd S⟩
    have hd2:2≤ d:=by omega
    have hPkg:∀ m:Fin d,∃ C:ℕ,∀ S:Set (EVec m.val),adaptiveWeight η S≤(R:ℕ∞) → Complexity m.val C S:=fun m=>ih m.val m.isLt
    choose C hC using hPkg
    let B:=Finset.univ.sup C
    have hSmall:∀ m<d,∀ S:Set (EVec m),adaptiveWeight η S≤(R:ℕ∞) → Complexity m B S:=by
      intro m hm S hS
      exact complexity_mono_cost (hC ⟨m,hm⟩ S hS) (Finset.le_sup (f:=C) (Finset.mem_univ _))
    have hProper:∀ S:Set (EVec d),Submodule.span ℝ S≠⊤→adaptiveWeight η S≤(R:ℕ∞) → Complexity d B S:=
      fun S hs hR=>complexity_proper_span hSmall hR hs
    obtain ⟨C1,hC1⟩:=partial_complexity_induction hd2 hη R B hProper (hBU d) (d-1) 1 (by omega) (by omega) 0 R
    refine ⟨max B C1+1,?_⟩
    intro S hR
    by_cases hsp:Submodule.span ℝ S=⊤
    · let g:Form (EVec d):=coordForm ⟨0,by omega⟩
      have hg:g≠0:=by
        intro he
        have H:=LinearMap.congr_fun he (EuclideanSpace.single (⟨0,by omega⟩:Fin d) (1:ℝ))
        change (EuclideanSpace.single (⟨0,by omega⟩:Fin d) (1:ℝ)) ⟨0,by omega⟩=0 at H
        simp [PiLp.ofLp_single,Pi.single_apply] at H
      let h:Fin 1→Form (EVec d):=fun _=>g
      have hli:LinearIndependent ℝ h:=linearIndependent_unique_iff.mpr hg
      let U:Set (EVec d):={u∈S|g u≠0}
      let Z:Set (EVec d):={u∈S|g u=0}
      have hU:U⊆S:=fun _ hu=>hu.1
      have hZ:Z⊆S:=fun _ hu=>hu.1
      have hUR:adaptiveWeight η U≤(R:ℕ∞):=(adaptiveWeight_mono hU).trans hR
      have hZR:adaptiveWeight η Z≤(R:ℕ∞):=(adaptiveWeight_mono hZ).trans hR
      have hZc:Complexity d B Z:=hProper Z (zero_set_proper_span g hg S) hZR
      have hn:∀ i u,u∈U→h i u≠0:=fun _ u hu=>hu.2
      have hOld:allPairSlices h U 0:=fun i j hij=>False.elim (hij (Subsingleton.elim _ _))
      have hUc:Complexity d (max B C1) U:=by
        by_cases hUsp:Submodule.span ℝ U=⊤
        · exact complexity_mono_cost (hC1 U h hUsp hUR hli hn hOld (by simpa using rankSum_bound h η U hUR)) (le_max_right ..)
        · exact complexity_mono_cost (hProper U hUsp hUR) (le_max_left ..)
      have he:S=Z∪U:=by
        ext u;constructor
        · intro hu;by_cases h:g u=0
          · exact Or.inl ⟨hu,h⟩
          · exact Or.inr ⟨hu,h⟩
        · rintro (hu|hu);exact hu.1;exact hu.1
      rw [he]
      exact Complexity.union (complexity_mono_cost hZc (le_max_left ..)) hUc
    · exact complexity_mono_cost (hProper S hsp hR) (by omega)
end
end Directional

end

/-! ## Directional.ActualBorsukUlam -/

@[expose] public section
namespace Directional.Borsuk
open Set Finset Metric
open scoped BigOperators InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000
variable {d k:ℕ}

/-- Globally continuous regularized radial normalization. On the
cross-polytope boundary's subdivision vertices it is true unit normalization. -/
def radialUnit (d:ℕ)(x:EVec d):EVec d:=(max (d:ℝ)⁻¹ ‖x‖)⁻¹ • x
lemma radialUnit_continuous {d:ℕ}(hd:0<d):Continuous (radialUnit d):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  exact ((continuous_const.max continuous_norm).inv₀ (fun x=>
    ne_of_gt ((inv_pos.mpr hdR).trans_le (le_max_left _ _)))).smul continuous_id
lemma radialUnit_odd (d:ℕ)(x:EVec d):radialUnit d (-x)= -radialUnit d x:=by
  simp [radialUnit,norm_neg,smul_neg]
lemma radialUnit_norm {d:ℕ}(hd:0<d)(x:EVec d)(h:1≤(d:ℝ)*‖x‖):
    ‖radialUnit d x‖=1:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hLower:(d:ℝ)⁻¹≤‖x‖:=by rw [inv_eq_one_div,div_le_iff₀ hdR,mul_comm];exact h
  have hN:0<‖x‖:=(inv_pos.mpr hdR).trans_le hLower
  rw [radialUnit,max_eq_right hLower,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hN.ne']

lemma faceGeom_vertex_good {A:Type*}[DecidableEq A]{δ:ℝ}{x:A→EVec d}{s:Finset A}
    (h:FaceGeom x δ s){a:A}(ha:a∈s):‖x a‖≤1 ∧ 1≤(d:ℝ)*‖x a‖:=by
  obtain ⟨_,⟨v,hv,hx⟩,_⟩:=h
  refine ⟨(hx a ha).1,?_⟩
  have H:=abs_real_inner_le_norm v (x a)
  rw [(hx a ha).2,abs_one] at H
  exact H.trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

/-- Borsuk--Ulam proved from a finite antipodal chain tower, actual
barycentric mesh contraction, compactness and an odd signed indexing.
No Borsuk--Ulam, degree or Tucker premise is assumed. -/
theorem actual_oddSphereZero {d k:ℕ}(hk:k<d):OddSphereZero d k:=by
  classical
  intro F hF hOdd
  have hd:0<d:=by omega
  let e:EVec d:=EuclideanSpace.single (⟨0,hd⟩:Fin d) (1:ℝ)
  have he:‖e‖=1:=by simp [e,EuclideanSpace.single, PiLp.norm_single]
  by_cases hk0:k=0
  · subst k
    refine ⟨e,he,?_⟩
    funext i
    exact Fin.elim0 i
  have hk1:0<k:=by omega
  by_contra hnone
  have nozero:∀ v:EVec d,‖v‖=1→F v≠0:=fun v hv hz=>hnone ⟨v,hv,hz⟩
  have hsphere:(Metric.sphere (0:EVec d) 1).Nonempty:=⟨e,by simpa [mem_sphere,dist_zero_right] using he⟩
  obtain ⟨u,hu,hMin⟩:=
    (isCompact_sphere (0:EVec d) 1).exists_isMinOn hsphere hF.norm.continuousOn
  have hU:‖u‖=1:=by simpa [mem_sphere,dist_zero_right] using hu
  let c:ℝ:=‖F u‖/2
  have hc:0<c:=half_pos (norm_pos_iff.mpr (nozero _ hU))
  have hScore:∀ v:EVec d,‖v‖=1→c<‖F v‖:=by
    intro v hv
    have hV:v∈Metric.sphere (0:EVec d) 1:=by simpa [mem_sphere,dist_zero_right] using hv
    have H:=hMin hV
    change ‖F u‖≤‖F v‖ at H
    dsimp [c];linarith [norm_pos_iff.mpr (nozero _ hU)]
  let G:EVec d→Fin k→ℝ:=F ∘ radialUnit d
  have hG:Continuous G:=hF.comp (radialUnit_continuous hd)
  have hGodd:∀v,G (-v)= -G v:=by
    intro v
    change F (radialUnit d (-v))= -F (radialUnit d v)
    rw [radialUnit_odd,hOdd]
  have hClose:= (isCompact_closedBall (0:EVec d) 1).uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨ε,hε,hClose'⟩:=Metric.uniformContinuousOn_iff.mp hClose c hc
  obtain ⟨δ,hδ,⟨M⟩⟩:=arbitrarily_fine_realized hk hε
  let f:M.A→Label k:=fun a=>scoreLabel hk1 c (G (M.x a))
  have hGood:∀ j≤ k,∀ s∈(M.H j).support,∀ a∈s,(eligible c (G (M.x a))).Nonempty:=by
    intro j hj s hs a ha
    have H:=faceGeom_vertex_good (M.geom j hj s hs) ha
    exact eligible_nonempty hk1 hc _ (hScore _ (radialUnit_norm hd _ H.2))
  apply no_small_odd_labels M.e M.invol M.H M.tower f
  · intro j hj s hs a ha
    change scoreLabel hk1 c (G (M.x (M.e a)))=flip k (scoreLabel hk1 c (G (M.x a)))
    rw [M.anti,hGodd]
    exact scoreLabel_anti hk1 hc _ (hGood j hj s hs a ha)
  · intro j hj s hs b hb hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨a',ha',hf'⟩:=Finset.mem_image.mp hn
    have H:=M.geom j hj s hs
    have ha1: M.x a∈closedBall (0:EVec d) 1:=by simpa [mem_closedBall,dist_zero_right] using (faceGeom_vertex_good H ha).1
    have ha2: M.x a'∈closedBall (0:EVec d) 1:=by simpa [mem_closedBall,dist_zero_right] using (faceGeom_vertex_good H ha').1
    have hD:dist (M.x a) (M.x a')<ε:=by
      rw [dist_eq_norm]
      exact (H.2.2 _ ha _ ha').trans_lt hδ
    have hd':‖G (M.x a)-G (M.x a')‖<c:=by
      rw [←dist_eq_norm]
      exact hClose' _ ha1 _ ha2 hD
    exact scoreLabel_no_opposite hk1 hc _ _ (hGood j hj s hs a ha) (hGood j hj s hs a' ha') hd' hf'.symm

end
end Directional.Borsuk

end

/-! ## Directional.ActualAxisRescale -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]
  [MeasurableSpace V][BorelSpace V][FiniteDimensional ℝ V]

lemma actual_lineAverage_rescale (f:V→ℝ≥0∞)(x v:V){a t:ℝ}(ha:a≠0)(ht:0<t):
    lineAverage f x (a•v) t=lineAverage f x v (|a| *t):=by
  let I:=Icc (-t) t
  let J:=Icc (-(|a| *t)) (|a| *t)
  let B:ℝ≃ₗ[ℝ]ℝ:=scaleEquiv a ha
  have hB:B ⁻¹' J=I:=by
    ext s
    change a*s∈Icc (-(|a| *t)) (|a| *t)↔s∈Icc (-t) t
    change (- (|a| *t)≤ a*s ∧ a*s≤|a| *t)↔(-t≤ s∧s≤ t)
    rw [←abs_le,abs_mul,mul_le_mul_iff_of_pos_left (abs_pos.mpr ha),abs_le]
  let bm:=B.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap:Measure.map (fun s:ℝ=>a*s) volume=ENNReal.ofReal |a|⁻¹ • volume:=by
    have H:=(Measure.map_addHaar_smul (μ:=(volume:Measure ℝ)) ha)
    simpa only [Module.finrank_self,pow_one,abs_inv,smul_eq_mul] using H
  have hmapR:Measure.map bm (volume.restrict I)=ENNReal.ofReal |a|⁻¹ • volume.restrict J:=by
    change Measure.map (fun s:ℝ=>a*s) (volume.restrict I)=_
    have he:(fun s:ℝ=>a*s) ⁻¹' J=I:=hB
    have hm:Measurable (fun s:ℝ=>a*s):=measurable_const.mul measurable_id
    rw [←he,←Measure.restrict_map hm (measurableSet_Icc:MeasurableSet J),
      hmap,Measure.restrict_smul]
  let F:ℝ→ℝ≥0∞:=fun s=>f (x+s•v)
  have hI:∫⁻ s in I,F (a*s)=ENNReal.ofReal |a|⁻¹*(∫⁻ s in J,F s):=by
    have H:=bm.measurableEmbedding.lintegral_map (μ:=volume.restrict I) F
    rw [hmapR,lintegral_smul_measure] at H
    exact H.symm
  have hEq:∀ s:ℝ,f (x+s•(a•v))=F (a*s):=by intro s;simp only [F,smul_smul,mul_comm]
  unfold lineAverage
  simp_rw [hEq]
  change (ENNReal.ofReal (2*t))⁻¹*(∫⁻ s in I,F (a*s))=
    (ENNReal.ofReal (2*(|a| *t)))⁻¹*(∫⁻ s in J,F s)
  rw [hI,←mul_assoc]
  have ha0:0 < |a| :=abs_pos.mpr ha
  have ht2:0≤2*t:=by positivity
  rw [show 2*(|a| *t)=2*t*|a| by ring,ENNReal.ofReal_mul ht2,
    ENNReal.mul_inv,ENNReal.ofReal_inv_of_pos ha0]
  all_goals first | rfl | exact Or.inr ENNReal.ofReal_ne_top | exact Or.inl ENNReal.ofReal_ne_top

lemma actual_lineMax_rescale (f:V→ℝ≥0∞)(v x:V){a:ℝ}(ha:a≠0):
    lineMax {a•v} f x=lineMax {v} f x:=by
  rw [lineMax_singleton,lineMax_singleton]
  apply le_antisymm
  · refine iSup_le (fun t=>?_ )
    rw [actual_lineAverage_rescale _ _ _ ha t.property]
    exact le_iSup (fun r:{r:ℝ//0<r}=>lineAverage f x v r.val) ⟨|a| *t.val,mul_pos (abs_pos.mpr ha) t.property⟩
  · refine iSup_le (fun t=>?_ )
    have ha0:0 < |a| :=abs_pos.mpr ha
    let r:{r:ℝ//0<r}:=⟨t.val/|a|,div_pos t.property ha0⟩
    have H:=le_iSup (fun r:{r:ℝ//0<r}=>lineAverage f x (a•v) r.val) r
    rw [actual_lineAverage_rescale _ _ _ ha r.property] at H
    have he:|a| *r.val=t.val:=by dsimp [r];field_simp
    rwa [he] at H

def axisStrongC (p:ℝ):ℝ:=(1+(ENNReal.ofReal ((realStrongC p)^p)).toReal)^p⁻¹

/-- The actual base of the complexity induction, including arbitrary
multiples of one physical axis. A separate zero direction costs only the
identity operator. -/
theorem actual_axis_set_strong (μ:Measure V)[μ.IsAddHaarMeasure] (S:Set V)
    (hS:S.Countable)(v:V)(ha:∀ u∈S,∃ a:ℝ,u=a•v){p:ℝ}(hp:1<p):
    1≤ axisStrongC p∧ StrongEnergy (lineMax S) μ p (axisStrongC p):=by
  classical
  let B:=ENNReal.ofReal ((realStrongC p)^p)
  let C:ℝ:=(1+B.toReal)^p⁻¹
  have hp0:0<p:=by linarith
  have hB:B≠⊤:=ENNReal.ofReal_ne_top
  have hC:1≤ C:=Real.one_le_rpow (by linarith [ENNReal.toReal_nonneg (a:=B)]) (inv_nonneg.mpr hp0.le)
  change 1≤ C∧StrongEnergy (lineMax S) μ p C
  refine ⟨hC,?_⟩
  intro f hf hfE
  refine ⟨actual_lineMax_countable_aeMeasurable μ hS hf,?_⟩
  obtain ⟨hM,hME⟩:=actual_single_axis_strong μ v hp f hf hfE
  have hE:ENNReal.ofReal (C^p)=1+B:=by
    unfold C
    rw [Real.rpow_inv_rpow (by positivity) hp0.ne',ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg,
      ENNReal.ofReal_one,ENNReal.ofReal_toReal hB]
  have hle:∀ x,lineMax S f x^p≤ f x^p+lineMax {v} f x^p:=by
    intro x
    rw [lineMax_as_singletons,ennreal_rpow_isup _ hp0]
    apply iSup_le
    intro u
    obtain ⟨a,ha⟩:=ha u.val u.property
    by_cases h0:a=0
    · rw [ha,h0,zero_smul,lineMax_singleton_zero]
      exact le_self_add
    · rw [ha,actual_lineMax_rescale _ _ _ h0]
      exact le_add_self
  rw [hE,add_mul,one_mul]
  calc
    _≤∫⁻ x,f x^p+lineMax {v} f x^p ∂μ:=lintegral_mono hle
    _=(∫⁻ x,f x^p ∂μ)+(∫⁻ x,lineMax {v} f x^p ∂μ):=
      lintegral_add_left' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf) _
    _≤_:=add_le_add_right hME _
end
end Directional

end

/-! ## Directional.ActualSubspaceStrong -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
variable {d m:ℕ}

lemma actual_lineAverage_affine_image (A:EVec m→ₗ[ℝ]EVec d)
    (f:EVec d→ℝ≥0∞)(z:EVec d)(x u:EVec m)(t:ℝ):
    lineAverage f (A x+z) (A u) t=lineAverage (fun y=>f (A y+z)) x u t:=by
  unfold lineAverage
  congr 1
  apply lintegral_congr
  intro s
  congr 1
  rw [map_add,map_smul]
  abel

lemma actual_lineMax_affine_image (A:EVec m→ₗ[ℝ]EVec d)
    (f:EVec d→ℝ≥0∞)(z:EVec d)(x:EVec m)(S:Set (EVec m)):
    lineMax (A '' S) f (A x+z)=lineMax S (fun y=>f (A y+z)) x:=by
  apply le_antisymm
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    obtain ⟨v,hv,he⟩:=u.property
    rw [←he,actual_lineAverage_affine_image]
    exact lineAverage_le _ _ _ hv t.property
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    rw [←actual_lineAverage_affine_image]
    have hm:A u.val∈(A '' S):=⟨u.val,u.property,rfl⟩
    exact lineAverage_le _ _ _ hm t.property

/-- True disintegration along the range of an injective linear map
gives the same strong constant in every containing Euclidean ambient
space, independent of angles or conditioning. -/
theorem actual_strong_line_linear_image (A:EVec m→ₗ[ℝ]EVec d)
    (hA:Function.Injective A)(S:Set (EVec m))(hS:S.Countable)
    {p C:ℝ}(hp:1<p)(hC:1≤ C)
    (hs:StrongEnergy (lineMax S) volume p C):
    StrongEnergy (lineMax (A '' S)) volume p C:=by
  classical
  intro f hf hfE
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have hImg:(A '' S).Countable:=hS.image A
  have hfg:lineMax (A '' S) f=ᵐ[volume]lineMax (A '' S) g:=
    actual_countable_axis_ae_invariant volume hImg hf.ae_eq_mk
  have hMg:Measurable (lineMax (A '' S) g):=actual_lineMax_countable_measurable _ hImg hg
  refine ⟨hMg.aemeasurable.congr hfg.symm,?_⟩
  have hMenergy:(∫⁻ x,lineMax (A '' S) f x^p)=(∫⁻ x,lineMax (A '' S) g x^p):=
    lintegral_congr_ae (hfg.fun_comp (fun x=>x^p))
  have hFenergy:(∫⁻ x,f x^p)=(∫⁻ x,g x^p):=
    lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun x=>x^p))
  rw [hMenergy,hFenergy]
  let P:=LinearMap.range A
  let Q:=Pᗮ
  let B:EVec m≃ₗ[ℝ]P:=LinearEquiv.ofInjective A hA
  let T:(EVec m×Q)≃ₗ[ℝ]EVec d:=(LinearEquiv.prodCongr B (LinearEquiv.refl ℝ Q)).trans
    (P.prodEquivOfIsCompl Q P.isCompl_orthogonal)
  have hT:∀ y:EVec m,∀ z:Q,T (y,z)=A y+z.val:=fun _ _=>rfl
  let L:=T.symm.toContinuousLinearEquiv
  let e:=L.toHomeomorph.toMeasurableEquiv
  let ν:Measure Q:=Measure.addHaar
  let ρ:Measure (EVec m×Q):=volume.prod ν
  letI :ν.IsAddHaarMeasure:=by dsimp [ν];infer_instance
  letI :ρ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let μ':Measure (EVec m×Q):=volume.map L
  letI :μ'.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L volume
  let c:=Measure.addHaarScalarFactor μ' ρ
  have he:μ'=c•ρ:=Measure.isAddLeftInvariant_eq_smul μ' ρ
  let G:EVec m×Q→ℝ≥0∞:=fun z=>g (T z)
  let M:EVec m×Q→ℝ≥0∞:=fun z=>lineMax (A '' S) g (T z)
  have hG:Measurable G:=hg.comp T.toContinuousLinearEquiv.continuous.measurable
  have hM:Measurable M:=hMg.comp T.toContinuousLinearEquiv.continuous.measurable
  have hMeq:∀ y:EVec m,∀ z:Q,M (y,z)=lineMax S (fun x=>G (x,z)) y:=by
    intro y z
    unfold M
    rw [hT,actual_lineMax_affine_image]
    rfl
  let K:=ENNReal.ofReal (C^p)
  have hK:0<K:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hC) _)
  have hSlice:∀ z:Q,(∫⁻ y,M (y,z)^p)≤ K*(∫⁻ y,G (y,z)^p):=by
    intro z
    by_cases hGfin:(∫⁻ y,G (y,z)^p)=⊤
    · rw [hGfin,ENNReal.mul_top]
      exact le_top
      exact hK.ne'
    · have hSmeas:Measurable (fun y=>G (y,z)):=hG.comp (measurable_id.prodMk measurable_const)
      simp_rw [hMeq]
      exact (hs _ hSmeas.aemeasurable hGfin).2
  have hE:(∫⁻ z,M z^p ∂ρ)≤ K*(∫⁻ z,G z^p ∂ρ):=by
    have hm1:Measurable (fun z=>M z^p):=ENNReal.continuous_rpow_const.measurable.comp hM
    have hm2:Measurable (fun z=>G z^p):=ENNReal.continuous_rpow_const.measurable.comp hG
    rw [show ρ=volume.prod ν from rfl,lintegral_prod_symm' _ hm1,
      lintegral_prod_symm' _ hm2,←lintegral_const_mul' _ _]
    · exact lintegral_mono hSlice
    · exact ENNReal.ofReal_ne_top
  have hTransport (f0:EVec d→ℝ≥0∞):(∫⁻ x,f0 x)=(c:ℝ≥0∞)*(∫⁻ z,f0 (T z) ∂ρ):=by
    have H:=e.measurableEmbedding.lintegral_map (μ:=volume) (fun z=>f0 (T z))
    have hmap : Measure.map e volume=μ' := rfl
    have he' (x:EVec d) : e x = T.symm x := rfl
    rw [hmap,he,lintegral_smul_measure] at H
    simp_rw [he',LinearEquiv.apply_symm_apply] at H
    exact H.symm
  rw [hTransport (fun x=>lineMax (A '' S) g x^p),hTransport (fun x=>g x^p)]
  change (c:ℝ≥0∞)*(∫⁻ z,M z^p ∂ρ)≤ K*((c:ℝ≥0∞)*(∫⁻ z,G z^p ∂ρ))
  rw [←mul_assoc,mul_comm K (c:ℝ≥0∞),mul_assoc]
  exact mul_le_mul_right hE _
end
end Directional

end

/-! ## Directional.ActualComplexityNorm -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000

lemma actual_lineMax_union {d:ℕ}(S T:Set (EVec d))(f:EVec d→ℝ≥0∞)(x:EVec d):
    lineMax (S∪T) f x=max (lineMax S f x) (lineMax T f x):=by
  apply le_antisymm
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    rcases u.property with hs|ht
    · exact (lineAverage_le _ _ _ hs t.property).trans (le_max_left _ _)
    · exact (lineAverage_le _ _ _ ht t.property).trans (le_max_right _ _)
  · exact max_le (lineMax_mono subset_union_left _ _) (lineMax_mono subset_union_right _ _)

lemma actual_strong_line_subset {d:ℕ}{S T:Set (EVec d)}(hST:S⊆T)(hS:S.Countable)
    {p C:ℝ}(hp:0≤ p)(h:StrongEnergy (lineMax T) volume p C):
    StrongEnergy (lineMax S) volume p C:=by
  intro f hf hfE
  refine ⟨actual_lineMax_countable_aeMeasurable volume hS hf,?_⟩
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (lineMax_mono hST f x) hp)).trans (h f hf hfE).2

lemma actual_strong_line_const_mono {d:ℕ}(S:Set (EVec d)){p C D:ℝ}(hp:0≤ p)(hC:0≤ C)(hCD:C≤ D)
    (h:StrongEnergy (lineMax S) volume p C):
    StrongEnergy (lineMax S) volume p D:=by
  intro f hf hfE
  obtain ⟨h1,h2⟩:=h f hf hfE
  exact ⟨h1,h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hC hCD hp)) _)⟩

lemma actual_strong_line_union {d:ℕ}(S T:Set (EVec d))(hS:S.Countable)(hT:T.Countable)
    {p C:ℝ}(hp:1<p)(hC:1≤ C)
    (hs:StrongEnergy (lineMax S) volume p C)(ht:StrongEnergy (lineMax T) volume p C):
    StrongEnergy (lineMax (S∪T)) volume p (2*C):=by
  intro f hf hfE
  obtain ⟨hSm,hSe⟩:=hs f hf hfE
  obtain ⟨hTm,hTe⟩:=ht f hf hfE
  refine ⟨actual_lineMax_countable_aeMeasurable volume (hS.union hT) hf,?_⟩
  have hp0:0<p:=by linarith
  have H (x:EVec d):(lineMax (S∪T) f x)^p≤(lineMax S f x)^p+(lineMax T f x)^p:=by
    rw [actual_lineMax_union]
    rcases le_total (lineMax S f x) (lineMax T f x) with h|h
    · rw [max_eq_right h];exact le_add_self
    · rw [max_eq_left h];exact le_self_add
  have hK:ENNReal.ofReal (C^p)+ENNReal.ofReal (C^p)≤ ENNReal.ofReal ((2*C)^p):=by
    rw [←ENNReal.ofReal_add (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _),
      Real.mul_rpow (by norm_num) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by
      have H:2≤(2:ℝ)^p:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) hp.le
      nlinarith [mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (show 0≤ C by linarith) p)])
  calc
    _≤∫⁻ x,(lineMax S f x)^p+(lineMax T f x)^p:=lintegral_mono H
    _=(∫⁻ x,(lineMax S f x)^p)+(∫⁻ x,(lineMax T f x)^p):=
      lintegral_add_left' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hSm) _
    _≤ ENNReal.ofReal (C^p)*(∫⁻ x,f x^p)+ENNReal.ofReal (C^p)*(∫⁻ x,f x^p):=add_le_add hSe hTe
    _=(ENNReal.ofReal (C^p)+ENNReal.ofReal (C^p))*(∫⁻ x,f x^p):=by rw [add_mul]
    _≤_:=mul_le_mul_left hK _

/-- Exact finite-set localization interface for the standard coordinate
slices; the genuine Fourier multiplier estimate proves this proposition.
There is no implicit assumption of that estimate in the final theorem. -/
def FiniteLocalization (d:ℕ)(p K:ℝ):Prop:=
  ∀ S:Set (EVec d),S.Finite→∀ C:ℝ,1≤ C→
    (∀ i:Fin d,StrongEnergy (lineMax (coordinateZero coordForm i S)) volume p C)→
    (∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l S)) volume p C)→
    StrongEnergy (lineMax S) volume p (K*C)

lemma localization_countable {d:ℕ}{p K:ℝ}(hp:1<p)(hLoc:FiniteLocalization d p K)
    (S:Set (EVec d))(hS:S.Countable){C:ℝ}(hC:1≤ C)
    (hz:∀ i:Fin d,StrongEnergy (lineMax (coordinateZero coordForm i S)) volume p C)
    (hs:∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l S)) volume p C):
    StrongEnergy (lineMax S) volume p (K*C):=by
  apply actual_countable_strong_line volume hS (by linarith)
  intro W hW
  apply hLoc (↑W:Set (EVec d)) W.finite_toSet C hC
  · intro i
    have H:coordinateZero coordForm i (↑W:Set (EVec d))⊆coordinateZero coordForm i S:=fun u hu=>⟨hW hu.1,hu.2⟩
    exact actual_strong_line_subset H (hS.mono (fun _ hu=>hW hu.1)) (by linarith) (hz i)
  · intro i j hij l
    have H:ratioSlice (coordForm i) (coordForm j) l (↑W:Set (EVec d))⊆ratioSlice (coordForm i) (coordForm j) l S:=fun u hu=>⟨hW hu.1,hu.2⟩
    exact actual_strong_line_subset H (hS.mono (fun _ hu=>hW hu.1)) (by linarith) (hs i j hij l)

lemma image_coordinateZero {d:ℕ}(U:EVec d≃ₗ[ℝ]EVec d)(S:Set (EVec d))(i:Fin d):
    U '' coordinateZero (fun j=>(coordForm j).comp U.toLinearMap) i S=coordinateZero coordForm i (U '' S):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,hy.1,rfl⟩,hy.2⟩
  · rintro ⟨⟨y,hy,rfl⟩,hzero⟩;exact ⟨y,⟨hy,hzero⟩,rfl⟩
lemma image_ratioSlice {d:ℕ}(U:EVec d≃ₗ[ℝ]EVec d)(S:Set (EVec d))(i j:Fin d)(l:ℤ):
    U '' ratioSlice ((coordForm i).comp U.toLinearMap) ((coordForm j).comp U.toLinearMap) l S=
      ratioSlice (coordForm i) (coordForm j) l (U '' S):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,hy.1,rfl⟩,hy.2⟩
  · rintro ⟨⟨y,hy,rfl⟩,h0⟩;exact ⟨y,⟨hy,h0⟩,rfl⟩

lemma actual_strong_line_image_equiv {d:ℕ}(U:EVec d≃ₗ[ℝ]EVec d)(S:Set (EVec d))
    {p C:ℝ}(h:StrongEnergy (lineMax S) volume p C):
    StrongEnergy (lineMax (U '' S)) volume p C:=by
  apply actual_strong_line_conjugation U.symm (U '' S) volume volume
  have he:U.symm '' (U '' S)=S:=by rw [image_image];simp
  rw [he];exact h

def complexityStrongC (p K:ℝ)(b:ℕ):ℝ:=axisStrongC p*K^b
lemma axisStrongC_ge_one {p:ℝ}(hp:1<p):1≤ axisStrongC p:=by
  unfold axisStrongC
  exact Real.one_le_rpow (by linarith [ENNReal.toReal_nonneg (a:=ENNReal.ofReal ((realStrongC p)^p))]) (by positivity)
lemma complexityStrongC_ge_one {p K:ℝ}(hp:1<p)(hK:1≤ K)(b:ℕ):1≤ complexityStrongC p K b:=by
  unfold complexityStrongC
  exact one_le_mul_of_one_le_of_one_le (axisStrongC_ge_one hp) (one_le_pow₀ hK)
lemma complexityStrongC_succ (p K:ℝ)(b:ℕ):
    complexityStrongC p K (b+1)=K*complexityStrongC p K b:=by unfold complexityStrongC;rw [pow_succ];ring

/-- Analytic complexity induction preserving the one uniform constant
across arbitrary containing subspaces and ill-conditioned coordinate
maps. Only the finite Fourier localization lemma is an input. -/
theorem actual_complexity_strong_of_localization {D:ℕ}{p K:ℝ}(hp:1<p)(hK:2≤ K)
    (hLoc:∀ d,2≤ d→d≤ D→FiniteLocalization d p K):
    ∀ {d b:ℕ}{S:Set (EVec d)},d≤ D→S.Countable → Complexity d b S→
      StrongEnergy (lineMax S) volume p (complexityStrongC p K b):=by
  intro d b S hd hSc hComp
  have hp0:0≤ p:=by linarith
  have hK1:1≤ K:=by linarith
  induction hComp with
  |@axis d b S v h=>
    have hA:=actual_axis_set_strong volume S hSc v h hp
    exact actual_strong_line_const_mono _ hp0 (by linarith [hA.1])
      (by unfold complexityStrongC;have H:=one_le_pow₀ (n:=b) hK1; nlinarith [mul_le_mul_of_nonneg_left H (by linarith [hA.1]:0≤ axisStrongC p)]) hA.2
  |@widen d b S h ih=>
    apply actual_strong_line_const_mono S hp0 (by linarith [complexityStrongC_ge_one hp hK1 b]) ?_ (ih hd hSc)
    rw [complexityStrongC_succ]
    have H:=complexityStrongC_ge_one hp hK1 b
    nlinarith
  |@union d b S T hs ht ihs iht=>
    have HS:=ihs hd (hSc.mono subset_union_left)
    have HT:=iht hd (hSc.mono subset_union_right)
    have HC:=complexityStrongC_ge_one hp hK1 b
    apply actual_strong_line_const_mono _ hp0 (by linarith [HC]) ?_
      (actual_strong_line_union S T (hSc.mono subset_union_left) (hSc.mono subset_union_right) hp HC HS HT)
    rw [complexityStrongC_succ]
    exact mul_le_mul_of_nonneg_right hK (by linarith)
  |@linearImage d m b A hA S hS ih=>
    have hm:m≤ d:=by
      have H:=LinearMap.finrank_le_finrank_of_injective hA
      simpa only [finrank_euclideanSpace_fin] using H
    have hsP:S⊆A ⁻¹' (A '' S):=fun u hu=>⟨u,hu,rfl⟩
    have hc:S.Countable:=(hSc.preimage hA).mono hsP
    exact actual_strong_line_linear_image A hA S hc hp (complexityStrongC_ge_one hp hK1 b) (ih (hm.trans hd) hc)
  |@slice d b hd2 U S hzero hslice ihz ihs=>
    have HT: (U '' S).Countable:=hSc.image U
    have hZ:∀ i:Fin d,StrongEnergy (lineMax (coordinateZero coordForm i (U '' S))) volume p (complexityStrongC p K b):=by
      intro i
      rw [←image_coordinateZero U S i]
      exact actual_strong_line_image_equiv U _ (ihz i hd (hSc.mono (fun _ h=>h.1)))
    have hS:∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l (U '' S))) volume p (complexityStrongC p K b):=by
      intro i j hij l
      rw [←image_ratioSlice U S i j l]
      exact actual_strong_line_image_equiv U _ (ihs i j hij l hd (hSc.mono (fun _ h=>h.1)))
    have H:=localization_countable hp (hLoc d hd2 hd) (U '' S) HT (complexityStrongC_ge_one hp hK1 b) hZ hS
    rw [complexityStrongC_succ]
    exact actual_strong_line_conjugation U S volume volume H
end
end Directional

end

/-! ## Directional.ActualOrthantReceiver -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

def signCoord (s:Bool):ℝ:=if s then 1 else -1
lemma signCoord_sq (s:Bool):signCoord s*signCoord s=1:=by cases s<;>norm_num [signCoord]
lemma signCoord_abs (s:Bool):|signCoord s| =1:=by cases s<;>norm_num [signCoord]
lemma signCoord_ne_zero (s:Bool):signCoord s≠0:=by intro H;simpa [H] using signCoord_abs s

def reflectAxes (s:Fin d→Bool):EVec d≃ₗ[ℝ]EVec d where
  toFun x:=(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i=>signCoord (s i)*x i)
  invFun x:=(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i=>signCoord (s i)*x i)
  map_add' x y:=by ext i;change signCoord (s i)*(x i+y i)=signCoord (s i)*x i+signCoord (s i)*y i;ring
  map_smul' a x:=by ext i;change signCoord (s i)*(a*x i)=a*(signCoord (s i)*x i);ring
  left_inv x:=by ext i;change signCoord (s i)*(signCoord (s i)*x i)=x i;rw [←mul_assoc,signCoord_sq,one_mul]
  right_inv x:=by ext i;change signCoord (s i)*(signCoord (s i)*x i)=x i;rw [←mul_assoc,signCoord_sq,one_mul]

lemma reflectAxes_apply (s:Fin d→Bool)(x:EVec d)(i:Fin d):
    reflectAxes s x i=signCoord (s i)*x i:=rfl
lemma reflectAxes_abs (s:Fin d→Bool)(x:EVec d)(i:Fin d):
    |coordForm i (reflectAxes s x)| =|coordForm i x|:=by
  change |signCoord (s i)*x i| =|x i|
  rw [abs_mul,signCoord_abs,one_mul]
lemma reflectAxes_ratio_abs (s:Fin d→Bool)(x:EVec d)(i j:Fin d):
    |coordForm j (reflectAxes s x)/coordForm i (reflectAxes s x)| =
      |coordForm j x/coordForm i x|:=by rw [abs_div,abs_div,reflectAxes_abs,reflectAxes_abs]
lemma reflectAxes_coord_nonzero (s:Fin d→Bool)(x:EVec d)(i:Fin d):
    coordForm i (reflectAxes s x)≠0↔coordForm i x≠0:=by
  change signCoord (s i)*x i≠0↔x i≠0
  simp [signCoord_ne_zero]

def orthantPart (S:Set (EVec d))(s:Fin d→Bool):Set (EVec d):=
  {x∈S|∀ i,0<signCoord (s i)*x i}

lemma orthant_image_positive (S:Set (EVec d))(s:Fin d→Bool):
    ∀ x∈reflectAxes s '' orthantPart S s,∀ i:Fin d,0<x i:=by
  rintro _ ⟨x,hx,rfl⟩ i
  exact hx.2 i

lemma image_ratioSlice_reflection (S:Set (EVec d))(s:Fin d→Bool)(i j:Fin d)(l:ℤ):
    reflectAxes s '' ratioSlice (coordForm i) (coordForm j) l S=
      ratioSlice (coordForm i) (coordForm j) l (reflectAxes s '' S):=by
  ext x;constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,hu.1,rfl⟩,(reflectAxes_coord_nonzero s u i).mpr hu.2.1,?_⟩
    rw [reflectAxes_ratio_abs]
    exact hu.2.2
  · rintro ⟨⟨u,hu,rfl⟩,hn,hlo,hhi⟩
    rw [reflectAxes_ratio_abs] at hlo hhi
    exact ⟨u,⟨hu,(reflectAxes_coord_nonzero s u i).mp hn,hlo,hhi⟩,rfl⟩

theorem actual_axis_sign_cover (S:Set (EVec d)):
    S=(⋃ i:Fin d,coordinateZero coordForm i S)∪⋃ s:Fin d→Bool,orthantPart S s:=by
  classical
  ext x;constructor
  · intro hx
    by_cases h0:∃ i:Fin d,x i=0
    · obtain ⟨i,hi⟩:=h0
      exact Or.inl (mem_iUnion.mpr ⟨i,hx,hi⟩)
    · push_neg at h0
      let s:Fin d→Bool:=fun i=>decide (0<x i)
      apply Or.inr
      refine mem_iUnion.mpr ⟨s,hx,?_⟩
      intro i
      by_cases hp:0<x i
      · simp [s,signCoord,hp]
      · have hn:x i<0:=lt_of_le_of_ne (le_of_not_gt hp) (h0 i)
        simpa [s,signCoord,hp] using hn
  · rintro (hx|hx)
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact hi.1
    · obtain ⟨s,hs⟩:=mem_iUnion.mp hx;exact hs.1

theorem actual_finiteStrong_union {I:Type*}(J:Finset I)(F:I→Set (EVec d)){p C:ℝ}
    (hp:1<p)(hC:1≤ C)(hFc:∀ i∈J,(F i).Countable)
    (hF:∀ i∈J,StrongEnergy (lineMax (F i)) volume p C):
    StrongEnergy (lineMax (⋃ i∈J,F i)) volume p ((2:ℝ)^J.card*C):=by
  classical
  induction J using Finset.induction_on with
  |empty=>
    have he:(⋃ i∈(∅:Finset I),F i)=∅:=by simp
    rw [he,Finset.card_empty,pow_zero,one_mul]
    intro f hf hfE
    have H:lineMax (∅:Set (EVec d)) f=(fun _=>0):=by funext x;unfold lineMax;simp
    rw [H]
    exact ⟨aemeasurable_const,by simp [ENNReal.zero_rpow_of_pos (show 0<p by linarith)]⟩
  |insert a J ha ih=>
    have h1:=ih (fun i hi=>hFc i (Finset.mem_insert_of_mem hi)) (fun i hi=>hF i (Finset.mem_insert_of_mem hi))
    have hCc:1≤(2:ℝ)^J.card*C:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC
    have hD:C≤(2:ℝ)^J.card*C:=by
      nth_rw 1 [←one_mul C];exact mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by linarith)
    have h0:=actual_strong_line_const_mono (F a) (by linarith) (by linarith) hD (hF a (Finset.mem_insert_self ..))
    have hc:(⋃ i∈J,F i).Countable:=J.finite_toSet.countable.biUnion (fun i hi=>hFc i (Finset.mem_insert_of_mem hi))
    have hU:=actual_strong_line_union (F a) (⋃ i∈J,F i) (hFc a (Finset.mem_insert_self ..)) hc hp hCc h0 h1
    have he:(⋃ i∈insert a J,F i)=F a∪⋃ i∈J,F i:=by ext x;simp [Finset.mem_insert,or_and_right,exists_or]
    rw [he,Finset.card_insert_of_notMem ha,pow_succ]
    rw [show (2:ℝ)^J.card*2*C=2*((2:ℝ)^J.card*C) by ring]
    exact hU

/-- Finite positive-orthant multiplier localization, as used in §6.
The ratio without absolute values agrees with the literal slices on
strictly positive points, so the interface keeps the exact dyadic indices. -/
def FinitePositiveLocalization (d:ℕ)(p K:ℝ):Prop:=
  ∀ S:Set (EVec d),S.Finite→(∀ u∈S,∀ i:Fin d,0<u i)→∀ C:ℝ,1≤ C→
    (∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l S)) volume p C)→
    StrongEnergy (lineMax S) volume p (K*C)

/-- Reflection and coordinate-zero partition turn the actual positive
orthant estimate into the full standard-coordinate estimate without
altering the geometry of line averages. -/
theorem finiteLocalization_of_positive {p K:ℝ}(hp:1<p)(hK:1≤ K)
    (hLoc:FinitePositiveLocalization d p K):
    FiniteLocalization d p ((2:ℝ)^(d+2^d+1)*K):=by
  classical
  intro S hSf C hC hzero hslice
  let B:=K*C
  have hB:1≤ B:=one_le_mul_of_one_le_of_one_le hK hC
  have hCB:C≤ B:=by dsimp [B];nth_rw 1 [←one_mul C];exact mul_le_mul_of_nonneg_right hK (by linarith)
  have hZ:∀ i:Fin d,StrongEnergy (lineMax (coordinateZero coordForm i S)) volume p B:=
    fun i=>actual_strong_line_const_mono _ (by linarith) (by linarith) hCB (hzero i)
  have hP:∀ s:Fin d→Bool,StrongEnergy (lineMax (orthantPart S s)) volume p B:=by
    intro s
    let T:=orthantPart S s
    let U:=reflectAxes s
    have hTS:T⊆S:=fun _ hu=>hu.1
    have hTc:T.Finite:=hSf.subset hTS
    have hUF:(U '' T).Finite:=hTc.image U
    have hUp:∀ u∈U '' T,∀ i:Fin d,0<u i:=orthant_image_positive S s
    have hUslice:∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l (U '' T))) volume p C:=by
      intro i j hij l
      have he:U '' ratioSlice (coordForm i) (coordForm j) l T=ratioSlice (coordForm i) (coordForm j) l (U '' T):=
        image_ratioSlice_reflection T s i j l
      rw [←he]
      have hsub:ratioSlice (coordForm i) (coordForm j) l T⊆ratioSlice (coordForm i) (coordForm j) l S:=fun _ hu=>⟨hTS hu.1,hu.2⟩
      exact actual_strong_line_image_equiv U _ (actual_strong_line_subset hsub
        (hTc.countable.mono (fun _ hu=>hu.1)) (by linarith) (hslice i j hij l))
    exact actual_strong_line_conjugation U T volume volume (hLoc _ hUF hUp C hC hUslice)
  have hZc:(⋃ i:Fin d,coordinateZero coordForm i S).Countable:=
    countable_iUnion (fun i=>hSf.countable.mono (fun _ hu=>hu.1))
  have hPc:(⋃ s:Fin d→Bool,orthantPart S s).Countable:=
    countable_iUnion (fun s=>hSf.countable.mono (fun _ hu=>hu.1))
  have hZU:StrongEnergy (lineMax (⋃ i:Fin d,coordinateZero coordForm i S)) volume p ((2:ℝ)^d*B):=by
    have H:=actual_finiteStrong_union (Finset.univ:Finset (Fin d)) (fun i=>coordinateZero coordForm i S)
      hp hB (fun i _=>hSf.countable.mono (fun _ hu=>hu.1)) (fun i _=>hZ i)
    simpa using H
  have hPU:StrongEnergy (lineMax (⋃ s:Fin d→Bool,orthantPart S s)) volume p ((2:ℝ)^(2^d:ℕ)*B):=by
    have H:=actual_finiteStrong_union (Finset.univ:Finset (Fin d→Bool)) (fun s=>orthantPart S s)
      hp hB (fun s _=>hSf.countable.mono (fun _ hu=>hu.1)) (fun s _=>hP s)
    simpa [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using H
  let L:ℝ:=(2:ℝ)^(d+2^d:ℕ)*B
  have hL:1≤ L:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
  have hZL:(2:ℝ)^d*B≤ L:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right d (2^d))) (by linarith)
  have hPL:(2:ℝ)^(2^d:ℕ)*B≤ L:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left (2^d) d)) (by linarith)
  rw [actual_axis_sign_cover S]
  have H:=actual_strong_line_union _ _ hZc hPc hp hL
    (actual_strong_line_const_mono _ (by linarith) (by positivity) hZL hZU)
    (actual_strong_line_const_mono _ (by linarith) (by positivity) hPL hPU)
  rw [show ((2:ℝ)^(d+2^d+1)*K)*C=2*L by unfold L B;rw [pow_succ];ring]
  exact H
end
end Directional

end

/-! ## Directional.ActualLineMonotone -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}

lemma actual_lineMax_input_mono (S:Set (EVec d)){f g:EVec d→ℝ≥0∞}(hfg:∀ x,f x≤ g x)(x:EVec d):
    lineMax S f x≤ lineMax S g x:=by
  unfold lineMax
  apply iSup_mono
  intro u
  apply iSup_mono
  intro t
  exact mul_le_mul_right (lintegral_mono (fun s=>hfg _)) _

theorem actual_lineMax_iSup_monotone (S:Set (EVec d))(F:ℕ→EVec d→ℝ≥0∞)
    (hF:∀ n,Measurable (F n))(hmono:Monotone F)(x:EVec d):
    lineMax S (fun y=>⨆ n,F n y) x=⨆ n,lineMax S (F n) x:=by
  apply le_antisymm
  · unfold lineMax
    apply iSup_le
    intro u
    apply iSup_le
    intro t
    have hMeas:∀ n,Measurable (fun s:ℝ=>F n (x+s•u.val)):=fun n=>(hF n).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable
    have hMo:Monotone (fun (n:ℕ) (s:ℝ)=>F n (x+s•u.val)):=fun n m hnm s=>hmono hnm _
    unfold lineAverage
    rw [lintegral_iSup hMeas hMo,ENNReal.mul_iSup]
    exact iSup_le (fun n=>(lineAverage_le S _ x u.property t.property).trans
      (le_iSup (fun n=>lineMax S (F n) x) n))
  · exact iSup_le (fun n=>actual_lineMax_input_mono S (fun y=>le_iSup (fun n=>F n y) n) x)

def lineTailInf (F:ℕ→EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):ℝ≥0∞:=⨅ k:{k:ℕ//n≤ k},F k.val x
lemma lineTailInf_mono (F:ℕ→EVec d→ℝ≥0∞):Monotone (lineTailInf F):=by
  intro n m hnm x
  apply le_iInf
  intro k
  exact iInf_le (fun k:{k:ℕ//n≤ k}=>F k.val x) ⟨k.val,hnm.trans k.property⟩
lemma lineTailInf_le (F:ℕ→EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):
    lineTailInf F n x≤ F n x:=iInf_le (fun k:{k:ℕ//n≤ k}=>F k.val x) ⟨n,le_rfl⟩
lemma lineTailInf_measurable (F:ℕ→EVec d→ℝ≥0∞)(hF:∀ n,Measurable (F n))(n:ℕ):
    Measurable (lineTailInf F n):=Measurable.iInf (fun k=>hF k.val)

lemma line_liminf_domination (F:ℕ→EVec d→ℝ≥0∞)(g:EVec d→ℝ≥0∞)
    (x:EVec d)(hx:Tendsto (fun n=>F n x) atTop (𝓝 (g x))):
    g x≤⨆ n,lineTailInf F n x:=by
  by_contra! h
  obtain ⟨c,hc,hg⟩:=exists_between h
  have he:∀ᶠ n:ℕ in atTop,c<F n x:=hx.eventually (Ioi_mem_nhds hg)
  obtain ⟨N,hN⟩:=eventually_atTop.mp he
  have H:c≤ lineTailInf F N x:=le_iInf (fun k=>(hN k.val k.property).le)
  exact (not_lt_of_ge (H.trans (le_iSup (fun n=>lineTailInf F n x) N))) hc

/-- Fatou transfer for the whole true (countable-axis) maximal operator,
using its monotone continuity and representative invariance. This works
without a uniform scalar bound on the approximants or local line
integrability assumed on individual exceptional lines. -/
theorem actual_lineMax_fatou_bound (S:Set (EVec d))(hS:S.Countable)
    (F:ℕ→EVec d→ℝ≥0∞)(g:EVec d→ℝ≥0∞)(hF:∀ n,Measurable (F n))
    (hg:AEMeasurable g volume)(hLim:∀ᵐ x∂volume,Tendsto (fun n=>F n x) atTop (𝓝 (g x)))
    {p:ℝ}(hp:0<p)(B:ℝ≥0∞)
    (hBound:∀ n,(∫⁻ x,lineMax S (F n) x^p)≤ B):
    (∫⁻ x,lineMax S g x^p)≤ B:=by
  let G:=fun x:EVec d=>⨆ n,lineTailInf F n x
  let g':EVec d→ℝ≥0∞:=fun x=>min (g x) (G x)
  have hG:Measurable G:=Measurable.iSup (lineTailInf_measurable F hF)
  have hgg:g=ᵐ[volume]g':=by
    filter_upwards [hLim] with x hx
    exact (min_eq_left (line_liminf_domination F g x hx)).symm
  have hM:=actual_countable_axis_ae_invariant volume hS hgg
  have hE:(∫⁻ x,lineMax S g x^p)=(∫⁻ x,lineMax S g' x^p):=lintegral_congr_ae (hM.fun_comp (fun t=>t^p))
  rw [hE]
  have hle:(∫⁻ x,lineMax S g' x^p)≤∫⁻ x,lineMax S G x^p:=
    lintegral_mono (fun x=>ENNReal.rpow_le_rpow (actual_lineMax_input_mono S (fun x=>min_le_right _ _) x) hp.le)
  apply hle.trans
  have hEq:(fun x=>lineMax S G x^p)=(fun x=>⨆ n,lineMax S (lineTailInf F n) x^p):=by
    funext x
    rw [show lineMax S G x=⨆ n,lineMax S (lineTailInf F n) x from
      actual_lineMax_iSup_monotone S _ (lineTailInf_measurable F hF) (lineTailInf_mono F) x,
      ennreal_rpow_isup _ hp]
  rw [hEq]
  have hMeas:∀ n,Measurable (fun x=>lineMax S (lineTailInf F n) x^p):=fun n=>
    ENNReal.continuous_rpow_const.measurable.comp (actual_lineMax_countable_measurable S hS (lineTailInf_measurable F hF n))
  have hMono:Monotone (fun n x=>lineMax S (lineTailInf F n) x^p):=fun n m hnm x=>
    ENNReal.rpow_le_rpow (actual_lineMax_input_mono S (fun y=>lineTailInf_mono F hnm y) x) hp.le
  rw [lintegral_iSup hMeas hMono]
  exact iSup_le (fun n=>(lintegral_mono (fun x=>ENNReal.rpow_le_rpow
    (actual_lineMax_input_mono S (lineTailInf_le F n) x) hp.le)).trans (hBound n))
end
end Directional

end

/-! ## Directional.ActualPositiveMollifier -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace Convolution ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}

def realCompactSchwartz (g:EVec d→ℝ)(hc:ContDiff ℝ ∞ g)(hs:HasCompactSupport g):SchwartzMap (EVec d) ℝ where
  toFun:=g
  smooth':=hc
  decay':=by
    intro k n
    let w:EVec d→ℝ:=fun x=>‖x‖^k*‖iteratedFDeriv ℝ n g x‖
    have hW:Continuous w:=(continuous_norm.pow _).mul (hc.continuous_iteratedFDeriv (m:=n) (by exact_mod_cast (le_top:(n:ℕ∞)≤⊤))).norm
    have hC:HasCompactSupport w:=(hs.iteratedFDeriv (𝕜:=ℝ) n).norm.mul_left
    obtain ⟨C,hC⟩:=hC.exists_bound_of_continuous hW
    exact ⟨C,fun x=>by simpa only [w,Real.norm_of_nonneg (by positivity:0≤‖x‖^k*‖iteratedFDeriv ℝ n g x‖)] using hC x⟩

def positiveInputBump (d:ℕ)(n:ℕ):ContDiffBump (0:EVec d) where
  rIn:=(1/((n:ℝ)+1))/2
  rOut:=1/((n:ℝ)+1)
  rIn_pos:=by positivity
  rIn_lt_rOut:=half_lt_self (by positivity)

def positiveMollified (g:EVec d→ℝ)(n:ℕ):EVec d→ℝ:=
  (positiveInputBump d n).normed volume ⋆[lsmul ℝ ℝ,volume] g

lemma positiveMollified_locallyIntegrable (g:EVec d→ℝ)(hg:Measurable g){M:ℝ}(hM:∀ x,‖g x‖≤ M):
    LocallyIntegrable g volume:=by
  rw [locallyIntegrable_iff]
  intro S hs
  exact (integrableOn_const (C:=M) hs.measure_lt_top.ne).mono' hg.aestronglyMeasurable.restrict (Eventually.of_forall hM)

lemma positiveMollified_smooth (g:EVec d→ℝ)(hLoc:LocallyIntegrable g volume)(n:ℕ):
    ContDiff ℝ ∞ (positiveMollified g n):=
  (positiveInputBump d n).hasCompactSupport_normed.contDiff_convolution_left _
    (positiveInputBump d n).contDiff_normed hLoc
lemma positiveMollified_compact (g:EVec d→ℝ)(hC:HasCompactSupport g)(n:ℕ):
    HasCompactSupport (positiveMollified g n):=
  (positiveInputBump d n).hasCompactSupport_normed.convolution _ hC

def positiveBumpMeasure (d:ℕ)(n:ℕ):Measure (EVec d):=
  volume.withDensity (fun x=>ENNReal.ofReal ((positiveInputBump d n).normed volume x))
instance positiveBumpMeasure_probability (d:ℕ)(n:ℕ):IsProbabilityMeasure (positiveBumpMeasure d n):=by
  constructor
  unfold positiveBumpMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((positiveInputBump d n).integrable_normed (μ:=volume))
      (Eventually.of_forall ((positiveInputBump d n).nonneg_normed (μ:=volume))),
      (positiveInputBump d n).integral_normed (μ:=volume),ENNReal.ofReal_one]

lemma positiveMollified_eq_prob (g:EVec d→ℝ)(n:ℕ)(x:EVec d):
    positiveMollified g n x=∫z,g (x-z) ∂positiveBumpMeasure d n:=by
  unfold positiveMollified positiveBumpMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((positiveInputBump d n).continuous_normed.measurable.ennreal_ofReal) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal ((positiveInputBump d n).nonneg_normed (μ:=volume) _)]
  rfl

lemma positiveMollified_nonneg (g:EVec d→ℝ)(hg0:∀ x,0≤ g x)(n:ℕ)(x:EVec d):
    0≤ positiveMollified g n x:=by
  rw [positiveMollified_eq_prob]
  exact integral_nonneg (fun z=>hg0 (x-z))

/-- True normalized positive convolution contracts every p≥1 energy
for bounded nonnegative measurable input, with actual Jensen and Tonelli. -/
theorem positiveMollified_energy (g:EVec d→ℝ)(hg:Measurable g)(hg0:∀ x,0≤ g x)
    {M:ℝ}(hM:∀ x,g x≤ M)(hM0:0≤ M){p:ℝ}(hp:1≤ p)(n:ℕ):
    (∫⁻ x,ENNReal.ofReal (positiveMollified g n x)^p)≤∫⁻ x,ENNReal.ofReal (g x)^p:=by
  let ν:=positiveBumpMeasure d n
  letI :IsProbabilityMeasure ν:=positiveBumpMeasure_probability d n
  have Hx(x:EVec d):ENNReal.ofReal (positiveMollified g n x)^p ≤
      ∫⁻ z,ENNReal.ofReal (g (x-z))^p ∂ν:=by
    let F:EVec d→ℝ:=fun z=>g (x-z)
    have hF:Measurable F:=hg.comp (measurable_const.sub measurable_id)
    have hF0:∀ z,0≤ F z:=fun z=>hg0 _
    have hFm:∀ z,F z≤ M:=fun z=>hM _
    have hFi:Integrable F ν:=(integrable_const M).mono' hF.aestronglyMeasurable
      (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (hF0 z)];exact hFm z)
    have hFpi:Integrable (fun z=>F z^p) ν:=(integrable_const (M^p)).mono'
      (hF.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hF0 z) _)];exact Real.rpow_le_rpow (hF0 z) (hFm z) (by linarith))
    have hJ:((∫ z,F z ∂ν)^p)≤∫ z,F z^p ∂ν:=
      (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
      (Eventually.of_forall hF0) hFi hFpi
    rw [positiveMollified_eq_prob,ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hF0) (by linarith)]
    apply (ENNReal.ofReal_le_ofReal hJ).trans_eq
    rw [ofReal_integral_eq_lintegral_ofReal hFpi (Eventually.of_forall (fun z=>Real.rpow_nonneg (hF0 z) _))]
    apply lintegral_congr
    intro z
    exact (ENNReal.ofReal_rpow_of_nonneg (hg0 (x-z)) (by linarith :0≤ p)).symm
  have hA:(∫⁻ x,ENNReal.ofReal (positiveMollified g n x)^p)≤∫⁻ x,∫⁻ z,ENNReal.ofReal (g (x-z))^p ∂ν:=
    lintegral_mono Hx
  let J:EVec d×EVec d→ℝ≥0∞:=fun z=>ENNReal.ofReal (g (z.1-z.2))^p
  have hJ:Measurable J:=ENNReal.continuous_rpow_const.measurable.comp (hg.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  change (∫⁻ x,ENNReal.ofReal (positiveMollified g n x)^p)≤∫⁻ x,∫⁻ z,J (x,z) ∂ν at hA
  rw [←lintegral_prod _ hJ.aemeasurable,lintegral_prod_symm' _ hJ] at hA
  have hT:∀ z,(∫⁻ x,J (x,z))=(∫⁻ x,ENNReal.ofReal (g x)^p):=by
    intro z
    exact (measurePreserving_add_right volume (-z)).lintegral_comp_emb
      (MeasurableEquiv.addRight (-z)).measurableEmbedding (fun x=>ENNReal.ofReal (g x)^p)
  simp_rw [hT,lintegral_const,measure_univ, mul_one] at hA
  exact hA

theorem positiveMollified_ae_tendsto (g:EVec d→ℝ)(hLoc:LocallyIntegrable g volume):
    ∀ᵐ x∂volume,Tendsto (fun n=>positiveMollified g n x) atTop (𝓝 (g x)):=by
  have hr:Tendsto (fun n=>(positiveInputBump d n).rOut) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hr2:∀ᶠ n in (atTop:Filter ℕ),(positiveInputBump d n).rOut≤2*(positiveInputBump d n).rIn:=
    Eventually.of_forall (fun n=>by unfold positiveInputBump;dsimp;ring_nf;exact le_rfl)
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=volume) hr hr2 hLoc
end
end Directional

end

/-! ## Directional.ActualSchwartzDensityReceiver -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace Convolution ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}

lemma clip_real_compact (f:EVec d→ℝ≥0∞)(n:ℕ):HasCompactSupport (fun x=>(clip f n x).toReal):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:EVec d) (n:ℝ))
  intro x hx
  by_contra h
  have he:¬‖x‖≤(n:ℝ):=by simpa [mem_closedBall,dist_zero_right] using h
  exact hx (by simp [clip,he])
lemma clip_real_nonneg (f:EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):0≤(clip f n x).toReal:=ENNReal.toReal_nonneg
lemma clip_real_le (f:EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):(clip f n x).toReal≤(n:ℝ):=by
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (clip_bound f n x)
lemma clip_real_exact (f:EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):
    ENNReal.ofReal ((clip f n x).toReal)=clip f n x:=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (clip_bound f n x))

/-- Remove every smoothness, positivity-regularization and finite-support
restriction from a nonnegative Schwartz energy estimate. The extension
uses actual normalized bump convolutions (exact Lp contraction), a.e.
differentiation, monotone clipping, and true countable parallel-line
representative invariance. -/
theorem actual_strong_line_of_nonnegative_schwartz (S:Set (EVec d))(hS:S.Countable)
    {p C:ℝ}(hp:1<p)
    (h:∀ f:SchwartzMap (EVec d) ℝ,(∀ x,0≤ f x)→
      (∫⁻ x,lineMax S (fun y=>ENNReal.ofReal (f y)) x^p)≤
        ENNReal.ofReal (C^p)*(∫⁻ x,ENNReal.ofReal (f x)^p)):
    StrongEnergy (lineMax S) volume p C:=by
  classical
  intro f hf hfE
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have hfg:lineMax S f=ᵐ[volume]lineMax S g:=
    actual_countable_axis_ae_invariant volume hS hf.ae_eq_mk
  refine ⟨(actual_lineMax_countable_measurable S hS hg).aemeasurable.congr hfg.symm,?_⟩
  have hE1:(∫⁻ x,lineMax S f x^p)=(∫⁻ x,lineMax S g x^p):=lintegral_congr_ae (hfg.fun_comp (fun t=>t^p))
  have hE2:(∫⁻ x,f x^p)=(∫⁻ x,g x^p):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun t=>t^p))
  rw [hE1,hE2]
  have hp0:0<p:=by linarith
  let B:=ENNReal.ofReal (C^p)*(∫⁻ x,g x^p)
  have hClip:∀ n,(∫⁻ x,lineMax S (clip g n) x^p)≤ B:=by
    intro n
    let b:EVec d→ℝ:=fun x=>(clip g n x).toReal
    have hb:Measurable b:=(clip_measurable hg n).ennreal_toReal
    have hb0:∀ x,0≤ b x:=clip_real_nonneg g n
    have hbLe:∀ x,b x≤(n:ℝ):=clip_real_le g n
    have hbNorm:∀ x,‖b x‖≤(n:ℝ):=fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hb0 x)];exact hbLe x
    have hbLoc:=positiveMollified_locallyIntegrable b hb hbNorm
    have hbComp:HasCompactSupport b:=clip_real_compact g n
    let F:ℕ→EVec d→ℝ≥0∞:=fun j x=>ENNReal.ofReal (positiveMollified b j x)
    let G:ℕ→SchwartzMap (EVec d) ℝ:=fun j=>realCompactSchwartz (positiveMollified b j)
      (positiveMollified_smooth b hbLoc j) (positiveMollified_compact b hbComp j)
    have hGF:∀ j x,ENNReal.ofReal (G j x)=F j x:=fun _ _=>rfl
    have hGn:∀ j x,0≤ G j x:=fun j x=>positiveMollified_nonneg b hb0 j x
    have hF:∀ j,Measurable (F j):=fun j=>(positiveMollified_smooth b hbLoc j).continuous.measurable.ennreal_ofReal
    have hLim:∀ᵐ x∂volume,Tendsto (fun j=>F j x) atTop (𝓝 (clip g n x)):=by
      filter_upwards [positiveMollified_ae_tendsto b hbLoc] with x hx
      have hB:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
      change Tendsto (fun j=>F j x) atTop (𝓝 (ENNReal.ofReal (b x))) at hB
      rwa [clip_real_exact g n x] at hB
    apply actual_lineMax_fatou_bound S hS F (clip g n) hF (clip_measurable hg n).aemeasurable hLim hp0 B
    intro j
    have hJ:=h (G j) (hGn j)
    have hEq:(fun y=>ENNReal.ofReal (G j y))=F j:=funext (hGF j)
    rw [hEq] at hJ
    change (∫⁻ x,lineMax S (F j) x^p)≤ ENNReal.ofReal (C^p)*(∫⁻ x,F j x^p) at hJ
    have hE:∫⁻ x,F j x^p≤∫⁻ x,ENNReal.ofReal (b x)^p:=
      positiveMollified_energy b hb hb0 hbLe (by positivity) hp.le j
    have hEb:(fun x=>ENNReal.ofReal (b x)^p)=(fun x=>clip g n x^p):=funext (fun x=>congrArg (fun t:ℝ≥0∞=>t^p) (clip_real_exact g n x))
    rw [hEb] at hE
    exact hJ.trans (mul_le_mul_right (hE.trans (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (clip_le g n x) hp0.le))) _)
  have hEq:(fun x=>lineMax S g x^p)=(fun x=>⨆ n,lineMax S (clip g n) x^p):=by
    funext x
    have he:g=(fun y=>⨆ n,clip g n y):=funext (fun y=>(clip_iSup g y).symm)
    conv_lhs=>rw [he]
    rw [actual_lineMax_iSup_monotone S _ (clip_measurable hg) (clip_mono g),ennreal_rpow_isup _ hp0]
  rw [hEq]
  have hm:∀ n,Measurable (fun x=>lineMax S (clip g n) x^p):=fun n=>
    ENNReal.continuous_rpow_const.measurable.comp
      (actual_lineMax_countable_measurable S hS (clip_measurable hg n))
  have hmono:Monotone (fun n x=>lineMax S (clip g n) x^p):=fun n m hnm x=>
    ENNReal.rpow_le_rpow (actual_lineMax_input_mono S (fun y=>clip_mono g hnm y) x) hp0.le
  rw [lintegral_iSup hm hmono]
  exact iSup_le hClip
end
end Directional

end
