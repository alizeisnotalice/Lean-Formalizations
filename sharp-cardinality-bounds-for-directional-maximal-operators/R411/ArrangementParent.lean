module

public import R411.ChanDoubleSample

/-! ## R411.ChanSampleVertices -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000

/-- Exact marginal count for the coordinates at distinct positions of an
iid finite sample. All untouched coordinates remain freely variable. -/
theorem chanSampleRestriction_sum {H : Type} [Fintype H] {d N : ℕ}
    (g : Fin d ↪ Fin N) (f : (Fin d→H)→ℝ) :
    (∑ x : Fin N→H,f (x ∘ g))=(Fintype.card H:ℝ)^(N-d)*∑ z : Fin d→H,f z := by
  let U := (range g)ᶜ
  let e : Fin d ⊕ U ≃ Fin N :=
    (Equiv.sumCongr (Equiv.ofInjective g g.injective) (Equiv.refl U)).trans
      (Equiv.Set.sumCompl (range g))
  let E : (Fin N→H) ≃ (Fin d→H)×(U→H) :=
    (Equiv.arrowCongr e.symm (Equiv.refl H)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have he (x : Fin N→H) : (E x).1=x ∘ g := by
    funext j
    rfl
  have H := E.sum_comp (fun p : (Fin d→H)×(U→H)=>f p.1)
  simp_rw [he] at H
  rw [H,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun]
  have hc : Fintype.card U=N-d := by
    unfold U
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  rw [hc,Nat.cast_pow,← Finset.mul_sum]

def chanVertexIndicator {d : ℕ} {H : Type} (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (g : Fin d→H) : ℝ :=
  if ∃ x∈interior C,chanVertexPoint a c g=some x then 1 else 0

/-- Unique d-tuple vertices among the distinct positions of a finite
sample. This counts ordered labelled hyperplane tuples (and is an
upper bound on the unlabelled geometric vertex count). -/
def chanSampleVertexWeight {d N : ℕ} {H : Type} (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (x : Fin N→H) : ℝ :=
  ∑ g : Fin d ↪ Fin N,chanVertexIndicator a c C (x ∘ g)

theorem chanSampleVertexWeight_nonneg {d N : ℕ} {H : Type} (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (x : Fin N→H) : 0≤chanSampleVertexWeight a c C x :=
  Finset.sum_nonneg (fun g _=>by unfold chanVertexIndicator; split_ifs <;> norm_num)

theorem chanSampleVertexWeight_moment {d N : ℕ} {H : Type} [Fintype H]
    (a : H→DVec d) (c : H→ℝ) (C : Set (DVec d)) :
    (∑ x : Fin N→H,chanSampleVertexWeight a c C x)≤
      (N:ℝ)^d*(Fintype.card H:ℝ)^(N-d)*chanVertexWeight a c C (fun _=>1) := by
  unfold chanSampleVertexWeight
  rw [Finset.sum_comm]
  simp_rw [chanSampleRestriction_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard : Fintype.card (Fin d ↪ Fin N)≤N^d := by
    have HH := Fintype.card_le_of_injective (fun g : Fin d ↪ Fin N=>(g : Fin d→Fin N))
      (fun a b h=>Function.Embedding.ext (fun i=>congrFun h i))
    simpa using! HH
  have hV : (∑ z : Fin d→H,chanVertexIndicator a c C z)=chanVertexWeight a c C (fun _=>1) := by
    unfold chanVertexIndicator chanVertexWeight
    simp
  rw [hV]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (mul_nonneg (by positivity) (chanVertexWeight_nonneg _ _ _ _ (fun _=>by norm_num))) |>.trans_eq (by push_cast; ring)

end
end R411

end

/-! ## R411.ChanNetVertex -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def chanPatternCap (n k N:ℕ) : ℕ := ((n+1)*(2*N+1)^n)^(2*k)

theorem chanPool_simplex_bound {n k N:ℕ} {H:Type} [Fintype H]
    (a:H→DVec n) (A:Finset (Finset H)) (hA:A⊆chanSimplexCrossFamily (k:=k) a)
    (x y:Fin N→H) :
    (A.image (chanPoolPattern x y)).card ≤ chanPatternCap n k N := by
  let L (p:Fin N×Bool) := if p.2 then y p.1 else x p.1
  have hs : A.image (chanPoolPattern x y) ⊆ chanSimplexCrossFamily (k:=k) (a ∘ L) := by
    intro S hS
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨z,hz⟩ := (Finset.mem_filter.mp (hA hR)).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,z,?_⟩
    rw [←hz]
    ext p
    simp [chanSimplexSignCross,chanPoolPattern,L,Function.comp_def]
  have H := (Finset.card_le_card hs).trans (chanSimplexCrossFamily_card (k:=k) (a ∘ L))
  have hC : (∑ j∈Finset.range (n+1), (Fintype.card (Fin N×Bool)).choose j) ≤ (n+1)*(2*N+1)^n := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm N 2]
    have H := Finset.sum_le_sum (s:=Finset.range (n+1)) (g:=fun _=>(2*N+1)^n) (fun j hj=>
      (Nat.choose_le_pow (2*N) j).trans ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
        (Nat.pow_le_pow_right (by omega : 0<2*N+1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))))
    simpa [nsmul_eq_mul] using! H
  exact H.trans (Nat.pow_le_pow_left hC _)

def chanHeavySimplexFamily {n k:ℕ} {H:Type} [Fintype H] (a:H→DVec n) (r:ℝ) :
    Finset (Finset H) :=
  (chanSimplexCrossFamily (k:=k) a).filter (fun S=>(Fintype.card H:ℝ)/r ≤ S.card)

/-- A common unweighted finite sample hits every heavy simplex crossing pattern
and has at most twice the expected vertex count. The proof is actual finite
counting/Markov, on the same sample space as the double-sampling net. -/
theorem chanUniform_net_vertex {d k N m:ℕ} {H:Type} [Fintype H] [Nonempty H]
    (a:H→DVec d) (c:H→ℝ) (C : Set (DVec d)) (r:ℝ) (hr:0<r)
    (hdN:d ≤ N) (hN:4*r ≤ N) (hm:(m:ℝ) ≤ (N:ℝ)/(4*r)) (hmN:m ≤ N)
    (hGrowth:8*chanPatternCap (d+1) k N ≤ 2^m) :
    ∃ x:Fin N→H, (∀ z:Fin k→DVec (d+1),
      (Fintype.card H:ℝ)/r ≤ (chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z).card →
      ∃ i,x i∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z) ∧
      chanSampleVertexWeight a c C x ≤ 2*((N:ℝ)/(Fintype.card H:ℝ))^d*chanVertexWeight a c C (fun _=>1) := by
  classical
  let af (h:H) := actualChartFrequency (c h) (a h)
  let A := chanHeavySimplexFamily (k:=k) af r
  let Bad:=chanBadFirst N A
  let Good:Finset (Fin N→H):=Finset.univ\Bad
  let K:ℝ := (Fintype.card H:ℝ)^N
  let V:=chanVertexWeight a c C (fun _=>1)
  let E:=((N:ℝ)/(Fintype.card H:ℝ))^d * V
  have hK:0<K := by dsimp[K];positivity
  have hV:0 ≤ V := chanVertexWeight_nonneg _ _ _ _ (fun _=>by norm_num)
  have hE:0 ≤ E := by dsimp[E];positivity
  have hcard:4*Bad.card ≤ Fintype.card (Fin N→H) :=
    chanDoubleSample_net N m (chanPatternCap (d+1) k N) A r hr
      (fun R hR=>(Finset.mem_filter.mp hR).2) hN hm hmN
      (fun x y=>chanPool_simplex_bound af A (Finset.filter_subset _ _) x y) hGrowth
  have hGood:(1/2:ℝ)*K ≤ (Good.card:ℝ) := by
    have hcard' : 4*Bad.card ≤ (Fintype.card H)^N := by simpa using! hcard
    have Hc : (4:ℝ)*(Bad.card:ℝ) ≤ K := by
      dsimp [K]
      exact_mod_cast hcard'
    have hsub:Bad.card ≤ (Finset.univ : Finset (Fin N→H)).card := Finset.card_le_card (Finset.subset_univ _)
    rw [show Good=Finset.univ\Bad from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ Bad),Nat.cast_sub hsub,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    change (1/2:ℝ)*K ≤ _
    linarith
  have hM : (∑ x:Fin N→H,chanSampleVertexWeight a c C x) ≤ K*E := by
    apply (chanSampleVertexWeight_moment a c C).trans_eq
    dsimp[K,E,V]
    rw [div_pow]
    have he:(Fintype.card H:ℝ)^N=(Fintype.card H:ℝ)^(N-d)*(Fintype.card H:ℝ)^d := by
      rw [←pow_add,Nat.sub_add_cancel hdN]
    rw [he]
    field_simp [(show (Fintype.card H:ℝ)≠0 by positivity)] <;> ring
  have hExists : ∃ x∈Good,chanSampleVertexWeight a c C x ≤ 2*E := by
    by_cases hEx : ∃ x∈Good,chanSampleVertexWeight a c C x ≤ 2*E
    · exact hEx
    exfalso
    have hFail : ∀ i ∈ Good, 2*E < chanSampleVertexWeight a c C i := fun i hi => lt_of_not_ge (fun he => hEx ⟨i,hi,he⟩)
    have hGne:Good.Nonempty := Finset.card_pos.mp (by
      have H':0<(Good.card:ℝ) := lt_of_lt_of_le (by positivity : 0<(1/2:ℝ)*K) hGood;exact_mod_cast H')
    have Hlt : (Good.card:ℝ)*(2*E)<∑ x∈Good,chanSampleVertexWeight a c C x := by
      rw [←nsmul_eq_mul,←Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hGne hFail
    have Hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
      (fun x _ _=>chanSampleVertexWeight_nonneg a c C x)
    have hle := mul_le_mul_of_nonneg_right hGood (show 0 ≤ 2*E by positivity)
    nlinarith only [Hlt,Hle.trans hM,hle]
  obtain ⟨x,hx,hxV⟩ := hExists
  refine ⟨x,?_,by simpa [E,V,mul_assoc] using! hxV⟩
  intro z hz
  let R := chanSimplexSignCross af z
  have hR:R∈A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,rfl⟩,hz⟩
  by_cases he : ∃ i,x i∈R
  · exact he
  exfalso
  have hMiss : chanMisses R x := fun i hi => he ⟨i,hi⟩
  have hxB:x∈Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,R,hR,hMiss⟩
  exact (Finset.mem_sdiff.mp hx).2 hxB
end
end R411

end

/-! ## R411.ChanWeightedSample -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Integer copies retain multiplicities exactly. A tuple of copies is
equivalent to a base tuple and an independent choice of each copy label. -/
def chanCopyTupleEquiv {d : ℕ} {H : Type} (m : H→ℕ) :
    (Fin d→Σ h : H,Fin (m h)) ≃ (Σ g : Fin d→H, ∀ j : Fin d,Fin (m (g j))) where
  toFun f := ⟨fun j=>(f j).1,fun j=>(f j).2⟩
  invFun g j := ⟨g.1 j,g.2 j⟩
  left_inv f := by funext j;change ⟨(f j).1,(f j).2⟩=f j;cases f j;rfl
  right_inv := by rintro ⟨g,h⟩;rfl

theorem chanVertexWeight_copies {d : ℕ} {H : Type} [Fintype H]
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (m:H→ℕ) :
    chanVertexWeight (a ∘ (Sigma.fst : (Σ h:H,Fin (m h))→H)) (c ∘ Sigma.fst) C (fun _=>1) =
      chanVertexWeight a c C (fun h=>m h) := by
  classical
  unfold chanVertexWeight
  simp only [Finset.prod_const_one]
  let F : (Fin d→H)→ℝ := fun g=>if ∃ x∈interior C,chanVertexPoint a c g=some x then 1 else 0
  let E := chanCopyTupleEquiv (d:=d) m
  have Hs := E.sum_comp (fun p : Σ g : Fin d→H,∀ j : Fin d,Fin (m (g j)) => F p.1)
  change (∑ f:Fin d→Σ h:H,Fin (m h),F (fun j=>(f j).1))=_ at Hs
  have hf (g:Fin d→Σ h:H,Fin (m h)) :
      chanVertexPoint (a ∘ (Sigma.fst : (Σ h:H,Fin (m h))→H)) (c ∘ Sigma.fst) g =
        chanVertexPoint a c (fun j=>(g j).1) := rfl
  simp_rw [hf]
  change (∑ f:Fin d→Σ h:H,Fin (m h),F (fun j=>(f j).1))=_
  rw [Hs,Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  apply Finset.sum_congr rfl
  intro g hg
  unfold F
  split_ifs <;> ring

lemma chanVertexWeight_mono {d : ℕ} {H : Type} [Fintype H]
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w w':H→ℝ)
    (hw:∀ h,0≤w h) (hle:∀ h,w h≤w' h) :
    chanVertexWeight a c C w≤chanVertexWeight a c C w' := by
  unfold chanVertexWeight
  apply Finset.sum_le_sum
  intro g hg
  split_ifs
  · exact Finset.prod_le_prod₀ (fun j _=>hw _) (fun j _=>hle _)
  · exact le_rfl

theorem chanVertexWeight_scale {d : ℕ} {H : Type} [Fintype H]
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w:H→ℝ) (T:ℝ) :
    chanVertexWeight a c C (fun h=>T*w h)= T^d*chanVertexWeight a c C w := by
  unfold chanVertexWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  split_ifs
  · rw [Finset.prod_mul_distrib]
    simp
  · ring

lemma chanCopy_crossCount {d k:ℕ} {H:Type} [Fintype H]
    (a:H→DVec d) (z:Fin k→DVec d) (m:H→ℕ) :
    (chanSimplexSignCross (a ∘ (Sigma.fst : (Σ h:H,Fin (m h))→H)) z).card =
      ∑ h∈chanSimplexSignCross a z,m h := by
  classical
  unfold chanSimplexSignCross
  rw [Finset.card_filter]
  change (∑ g:Σ h:H,Fin (m h),ite ((∃ i,0 < inner ℝ (a g.1) (z i)) ∧ (∃ j,inner ℝ (a g.1) (z j)<0)) 1 0)=_
  rw [Fintype.sum_sigma]
  try dsimp only
  try simp_rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  split_ifs <;> simp_all [chanSimplexSignCross]

end
end R411

end

/-! ## R411.ChanWeightedNet -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

lemma chanWeightCopies_exists {H:Type} [Fintype H] [Nonempty H] (w:H→ℝ) (hw:∀ h,0 < w h) :
    ∃ (T:ℝ) (m:H→ℕ),0 < T ∧ (∀ h,T*w h ≤ m h) ∧ (∀ h,(m h:ℝ)≤2*T*w h) ∧ (∀ h,0 < m h) := by
  obtain ⟨h,hh,hmin⟩ := (Finset.univ : Finset H).exists_min_image w Finset.univ_nonempty
  let T:ℝ := (w h)⁻¹
  let m (g:H) := ⌈T*w g⌉₊
  have hT:0 < T:=inv_pos.mpr (hw h)
  have hT1 (g:H):1 ≤ T*w g := by
    dsimp [T]
    rw [←div_eq_inv_mul,le_div_iff₀ (hw h),one_mul]
    exact hmin g (Finset.mem_univ g)
  refine ⟨T,m,hT,fun g=>Nat.le_ceil _,?_,?_⟩
  · intro g
    have H := Nat.ceil_lt_add_one (mul_nonneg hT.le (hw g).le)
    dsimp [m]
    linarith [hT1 g]
  · intro g
    have H : 0 < (m g:ℝ) := (zero_lt_one.trans_le (hT1 g)).trans_le (Nat.le_ceil _)
    exact_mod_cast H

theorem chanWeighted_net_vertex {d k N m:ℕ} {H:Type} [Fintype H] [Nonempty H]
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w:H→ℝ) (hw:∀ h,0 < w h)
    (r:ℝ) (hr:0 < r) (hdN:d≤N) (hN:4*r≤N) (hm:(m:ℝ)≤(N:ℝ)/(4*r)) (hmN:m≤N)
    (hGrowth:8*chanPatternCap (d+1) k N≤2^m) :
    ∃ x:Fin N→H,
      (∀ z:Fin k→DVec (d+1), 2*(∑ h,w h)/r ≤
          ∑ h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z,w h →
        ∃ i,x i∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z)
      ∧ chanSampleVertexWeight a c C x ≤
         2*(2*(N:ℝ)/(∑ h,w h))^d*chanVertexWeight a c C w := by
  classical
  obtain ⟨T,kcopy,hT,hlo,hhi,hpos⟩:=chanWeightCopies_exists w hw
  let K:=Σ h:H,Fin (kcopy h)
  letI : Nonempty K := ⟨⟨Classical.choice (inferInstance : Nonempty H),
      ⟨0,hpos _⟩⟩⟩
  let a' : K→DVec d:=a ∘ Sigma.fst
  let c' : K→ℝ:=c ∘ Sigma.fst
  let W:=∑ h,w h
  let M:ℝ:=Fintype.card K
  have hW:0 < W := Finset.sum_pos (fun h _=>hw h) Finset.univ_nonempty
  have hM:0 < M := by dsimp[M];positivity
  have hcard:M=∑ h,(kcopy h:ℝ) := by
    dsimp[M,K]
    rw [Fintype.card_sigma,Nat.cast_sum]
    simp
  have hML:T*W≤M := by
    rw [hcard,Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _=>hlo h)
  have hMH:M≤2*T*W := by
    rw [hcard,Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _=>hhi h)
  obtain ⟨y,hy,hyV⟩:=chanUniform_net_vertex (k:=k) a' c' C r hr hdN hN hm hmN hGrowth
  let x:Fin N→H:=Sigma.fst ∘ y
  refine ⟨x,?_,?_⟩
  · intro z hz
    let af (h:H):=actualChartFrequency (c h) (a h)
    have hC : ((chanSimplexSignCross (fun g:K=>actualChartFrequency (c' g) (a' g)) z).card:ℝ) =
        ∑ h∈chanSimplexSignCross af z,(kcopy h:ℝ) := by
      change ((chanSimplexSignCross (af ∘ (Sigma.fst : K→H)) z).card:ℝ)=_
      rw [chanCopy_crossCount,Nat.cast_sum]
    have hMass : T*(2*W/r) ≤ ∑ h∈chanSimplexSignCross af z,(kcopy h:ℝ) := by
      refine (mul_le_mul_of_nonneg_left hz hT.le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun h _=>hlo h)
    have hHeavy:M/r≤((chanSimplexSignCross (fun g:K=>actualChartFrequency (c' g) (a' g)) z).card:ℝ) := by
      rw [hC]
      exact (div_le_div_of_nonneg_right hMH hr.le).trans ((show 2*T*W/r=T*(2*W/r) by ring).le.trans hMass)
    obtain ⟨i,hi⟩ := hy z hHeavy
    exact ⟨i,by simpa [x,a',c',chanSimplexSignCross] using! hi⟩
  · have hSample : chanSampleVertexWeight a' c' C y=chanSampleVertexWeight a c C x := by rfl
    rw [hSample] at hyV
    have hVcopy : chanVertexWeight a' c' C (fun _=>1) =
        chanVertexWeight a c C (fun h=>(kcopy h:ℝ)) := by exact chanVertexWeight_copies a c C kcopy
    rw [hVcopy] at hyV
    have hV : chanVertexWeight a c C (fun h=>(kcopy h:ℝ)) ≤
        (2*T)^d*chanVertexWeight a c C w := by
      refine (chanVertexWeight_mono a c C _ (fun h=>2*T*w h) (fun _=>by positivity) hhi).trans_eq ?_
      exact chanVertexWeight_scale a c C w (2*T)
    let V:=chanVertexWeight a c C w
    have hV0:0≤V := chanVertexWeight_nonneg a c C w (fun h=>(hw h).le)
    refine hyV.trans ?_
    change 2*((N:ℝ)/M)^d*chanVertexWeight a c C (fun h=>kcopy h)≤2*(2*(N:ℝ)/W)^d*V
    calc
      _≤2*((N:ℝ)/M)^d*((2*T)^d*V) := mul_le_mul_of_nonneg_left hV (by positivity)
      _=2*((N:ℝ)/M*(2*T))^d*V := by rw [mul_pow];ring
      _≤_ := by
        apply mul_le_mul_of_nonneg_right _ hV0
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply pow_le_pow_left₀ (by positivity)
        rw [div_mul_eq_mul_div,div_le_div_iff₀ hM hW]
        nlinarith [mul_le_mul_of_nonneg_left hML (show 0≤(2:ℝ)*N by positivity)]

end
end R411

end

/-! ## R411.ChanCutParameters -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def chanSampleCutCost (d N:ℕ) (K W X:ℝ) :=
  K*(2*(2*(N:ℝ)/W)^d*X+((N:ℝ)+1)^(d-1))

def chanVertexCoeff (d b:ℕ) (K:ℝ) := 2*(16*K/(b:ℝ))^((d:ℝ)⁻¹)
def chanBoundaryCoeff (d b:ℕ) (K:ℝ) := 2*(8*K/(b:ℝ))^(((d-1:ℕ):ℝ)⁻¹)+(b:ℝ)⁻¹

lemma chanFailedCost_inverse {d b N:ℕ} (hd:2≤d) (hb:0<b)
    {K W X:ℝ} (hK:0<K) (hW:0<W) (hX:0≤X)
    (hFail:(b:ℝ)/4 < chanSampleCutCost d (N+1) K W X) :
    W/((N:ℝ)+1) ≤ chanVertexCoeff d b K*X^((d:ℝ)⁻¹)+chanBoundaryCoeff d b K*W := by
  let U:ℝ := (N:ℝ)+1
  have hU:0<U := by dsimp[U];positivity
  have hdR:0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hdR':0<((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have hbR:0<(b:ℝ) := by exact_mod_cast hb
  have hV:0≤chanVertexCoeff d b K*X^((d:ℝ)⁻¹) := by unfold chanVertexCoeff; positivity
  have hB:0≤chanBoundaryCoeff d b K*W := by unfold chanBoundaryCoeff; positivity
  have hF:(b:ℝ)/4 < K*(2*(2*U/W)^d*X+(U+1)^(d-1)) := by
    simpa [chanSampleCutCost,U,Nat.cast_add,Nat.cast_one] using! hFail
  by_cases hA:(b:ℝ)/8 < K*(2*(2*U/W)^d*X)
  · have H : (b:ℝ)/(16*K) ≤ (2*U/W)^d*X := by
      apply (div_le_iff₀ (by positivity : 0<16*K)).mpr
      nlinarith only [hA]
    have HR:=Real.rpow_le_rpow (by positivity : 0≤(b:ℝ)/(16*K)) H (inv_nonneg.mpr hdR.le)
    rw [Real.mul_rpow (by positivity) hX,←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤2*U/W),
      mul_inv_cancel₀ hdR.ne',Real.rpow_one] at HR
    let A:ℝ := ((b:ℝ)/(16*K))^((d:ℝ)⁻¹)
    have hAP:0<A := Real.rpow_pos_of_pos (by positivity) _
    have hInv:A⁻¹=(16*K/(b:ℝ))^((d:ℝ)⁻¹) := by
      dsimp[A]
      rw [←Real.inv_rpow (by positivity : 0≤(b:ℝ)/(16*K)),inv_div]
    have hBound:W/U≤2*A⁻¹*X^((d:ℝ)⁻¹) := by
      apply (div_le_iff₀ hU).mpr
      have H := (le_div_iff₀ hW).mp (show A ≤ 2*U*X^((d:ℝ)⁻¹)/W by
        convert HR using 1 <;> ring)
      have H2 := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hAP.le)
      rw [←mul_assoc,inv_mul_cancel₀ hAP.ne',one_mul] at H2
      convert H2 using 1 <;> ring
    rw [hInv] at hBound
    exact hBound.trans (le_add_of_nonneg_right hB)
  · have hD : (b:ℝ)/(8*K) ≤ (U+1)^(d-1) := by
      apply (div_le_iff₀ (by positivity : 0<8*K)).mpr
      nlinarith only [hF,not_lt.mp hA]
    have HR:=Real.rpow_le_rpow (by positivity : 0≤(b:ℝ)/(8*K)) hD (inv_nonneg.mpr hdR'.le)
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤U+1),
      mul_inv_cancel₀ hdR'.ne',Real.rpow_one] at HR
    let A:ℝ := ((b:ℝ)/(8*K))^(((d-1:ℕ):ℝ)⁻¹)
    have hAP : 0<A := Real.rpow_pos_of_pos (by positivity) _
    have hInv:A⁻¹=(8*K/(b:ℝ))^(((d-1:ℕ):ℝ)⁻¹) := by
      dsimp[A]
      rw [←Real.inv_rpow (by positivity : 0≤(b:ℝ)/(8*K)),inv_div]
    have hU1:1≤U := by dsimp[U];linarith [Nat.cast_nonneg (α:=ℝ) N]
    have hA2:A≤2*U := (show A≤U+1 from HR).trans (by linarith)
    have hBound:W/U≤2*A⁻¹*W := by
      apply (div_le_iff₀ hU).mpr
      have H := mul_le_mul_of_nonneg_left hA2 (inv_nonneg.mpr hAP.le)
      rw [inv_mul_cancel₀ hAP.ne'] at H
      nlinarith only [mul_le_mul_of_nonneg_right H hW.le]
    rw [hInv] at hBound
    refine hBound.trans ?_
    unfold chanBoundaryCoeff
    nlinarith [mul_nonneg (inv_nonneg.mpr hbR.le) hW.le]

/-- Maximal affordable sample length; loss of a single extra sample
forces either the genuine interior vertex term or the boundary term.
No monotonicity nor generic position is needed for this numeric choice. -/
theorem chanSampleCutCost_choose {d b:ℕ} (hd:2≤d) (hb:0<b)
    {K W X:ℝ} (hK:0<K) (hW:0<W) (hX:0≤X) (hB:K≤(b:ℝ)/4) :
    ∃ N≤b,chanSampleCutCost d N K W X≤(b:ℝ)/4 ∧
      W/((N:ℝ)+1)≤chanVertexCoeff d b K*X^((d:ℝ)⁻¹)+chanBoundaryCoeff d b K*W := by
  classical
  let S := (Finset.range (b+1)).filter (fun N=>chanSampleCutCost d N K W X≤(b:ℝ)/4)
  have hZ:0∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    simpa [chanSampleCutCost,zero_pow (show d≠0 by omega)] using! hB
  obtain ⟨N,hN,hmax⟩:=S.exists_max_image (fun N=>N) ⟨0,hZ⟩
  have hNb:N≤b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hN).1)
  refine ⟨N,hNb,(Finset.mem_filter.mp hN).2,?_⟩
  by_cases h:N=b
  · have hbR:0<(b:ℝ) := by exact_mod_cast hb
    have H : W/((N:ℝ)+1)≤(b:ℝ)⁻¹*W := by
      rw [h,←div_eq_inv_mul]
      exact div_le_div_of_nonneg_left hW.le hbR (by linarith)
    refine H.trans ?_
    unfold chanVertexCoeff chanBoundaryCoeff
    have Ah:0≤2*(16*K/(b:ℝ))^((d:ℝ)⁻¹)*X^((d:ℝ)⁻¹) := by positivity
    have Bh:0≤2*(8*K/(b:ℝ))^(((d-1:ℕ):ℝ)⁻¹)*W := by positivity
    linarith
  · have hF:(b:ℝ)/4<chanSampleCutCost d (N+1) K W X := by
      by_contra! hle
      have hmem:N+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hle⟩
      have H:=hmax _ hmem
      omega
    exact chanFailedCost_inverse hd hb hK hW hX hF
end
end R411

end

/-! ## R411.ChanLocalNet -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

/-- A sample of affordable arrangement complexity such that every simplex
not crossed by sampled hyperplanes has controlled true weight. The
boundary cost is separated from the local interior-vertex cost. -/
theorem chanLocalWeightedNet {d b m k:ℕ} {H:Type} [Fintype H] [Nonempty H]
    (hd:2  ≤  d) (hb:0 < b) (hm:d  ≤  m)
    (hGrowth:∀ N  ≤  b,8*chanPatternCap (d+1) k N  ≤  2^m)
    (K:ℝ) (hK:0 < K) (hKb:K  ≤  (b:ℝ)/4)
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w:H→ℝ) (hw:∀ h,0 < w h) :
    ∃ (N:ℕ) (x:Fin N→H),
      K*(chanSampleVertexWeight a c C x+((N:ℝ)+1)^(d-1)) ≤ (b:ℝ)/4 ∧
      ∀ z:Fin k→DVec (d+1),
        (∀ i,x i∉chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z) →
        (∑ h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z,w h) ≤ 
        16*(m:ℝ)*(chanVertexCoeff d b K*(chanVertexWeight a c C w)^((d:ℝ)⁻¹)+
          chanBoundaryCoeff d b K*(∑ h,w h)) := by
  classical
  let W:=∑ h,w h
  let X:=chanVertexWeight a c C w
  let V:=chanVertexCoeff d b K*X^((d:ℝ)⁻¹)+chanBoundaryCoeff d b K*W
  have hW:0 < W := Finset.sum_pos (fun h _=>hw h) Finset.univ_nonempty
  have hX:0 ≤ X := chanVertexWeight_nonneg a c C w (fun h=>(hw h).le)
  obtain ⟨N,hN,hAffordable,hInv⟩:=chanSampleCutCost_choose hd hb hK hW hX hKb
  have hm0:0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hV:0 ≤ V := (by positivity : 0 ≤ W/((N:ℝ)+1)).trans hInv
  by_cases hNm:m  ≤  N
  · have hN0:0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    let r:ℝ:=(N:ℝ)/(4*(m:ℝ))
    have hr:0 < r:=by dsimp[r];positivity
    have hrN:4*r ≤ N := by
      dsimp[r]
      rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (4:ℝ)*(m:ℝ))]
      have hm1:1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith only [mul_le_mul_of_nonneg_left hm1 hN0.le]
    have hrm:(m:ℝ) ≤ (N:ℝ)/(4*r) := by
      rw [le_div_iff₀ (by positivity : 0 < 4*r)]
      dsimp[r]
      have hE : 4*((N:ℝ)/(4*(m:ℝ))) = (N:ℝ)/(m:ℝ) := by field_simp <;> ring
      rw [hE,mul_comm,div_mul_cancel₀ _ hm0.ne']
    obtain ⟨x,hNet,hVertex⟩:=chanWeighted_net_vertex (k:=k) a c C w hw r hr
      (hm.trans hNm) hrN hrm hNm (hGrowth _ hN)
    refine ⟨N,x,?_,?_⟩
    · refine (mul_le_mul_of_nonneg_left (add_le_add_left hVertex _) hK.le).trans ?_
      exact hAffordable
    · intro z hz
      have hMass : (∑ h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z,w h)<2*W/r := by
        apply lt_of_not_ge
        intro h
        obtain ⟨i,hi⟩:=hNet z h
        exact hz i hi
      refine hMass.le.trans ?_
      have hU : (N:ℝ)+1 ≤ 2*N := by
        have HH:1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        linarith
      have H : W/(N:ℝ) ≤ 2*(W/((N:ℝ)+1)) := by
        rw [←mul_div_assoc,div_le_div_iff₀ hN0 (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hU hW.le]
      have hrEq:2*W/r=8*(m:ℝ)*(W/(N:ℝ)) := by
        dsimp[r]
        field_simp <;> ring
      rw [hrEq]
      exact (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hInv (by norm_num))) (by positivity)).trans_eq (by ring)
  · refine ⟨0,Fin.elim0,?_,?_⟩
    · have H : chanSampleVertexWeight a c C (Fin.elim0 : Fin 0→H)=0 := by
        unfold chanSampleVertexWeight
        have hEmpty:IsEmpty (Fin d ↪ Fin 0) := by
          constructor;intro e;exact Fin.elim0 (e ⟨0,by omega⟩)
        letI := hEmpty
        simp
      simpa [H] using! hKb
    · intro z hz
      have H : (∑ h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z,w h) ≤ W :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun h _ _=>(hw h).le)
      refine H.trans ?_
      have hM:((N:ℝ)+1) ≤ m := by exact_mod_cast (show N+1 ≤ m by omega)
      have hW' : W ≤ (m:ℝ)*(W/((N:ℝ)+1)) := by
        rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hM hW.le]
      exact (hW'.trans (mul_le_mul_of_nonneg_left hInv hm0.le)).trans (by nlinarith [mul_nonneg hm0.le hV])

end
end R411

end

/-! ## R411.ChanGeometryBridge -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

lemma chanCrossMask_mono {d:ℕ} {A B:Set (DVec d)} (hAB:A⊆B) :
    actualCrossMask A⊆actualCrossMask B := by
  rintro ξ ⟨x,hx,y,hy,hxneg,hypos⟩
  exact ⟨x,interior_mono hAB hx,y,interior_mono hAB hy,hxneg,hypos⟩

def chanChartNormal {d:ℕ} (ξ:DVec (d+1)) : DVec d :=
  (WithLp.equiv 2 _).symm (fun j=>ξ j.succ)

lemma chanChartFrequency_reconstruct {d:ℕ} (ξ:DVec (d+1)) :
    actualChartFrequency (ξ 0) (chanChartNormal ξ)=ξ := by
  ext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

lemma chanChartEval_normal {d:ℕ} (ξ:DVec (d+1)) (p:DVec d) :
    actualChartEval ξ p=ξ 0+inner ℝ (chanChartNormal ξ) p := by
  nth_rw 1 [←chanChartFrequency_reconstruct ξ]
  exact actualChartEval_frequency _ _ _

/-- Strict crossing of a subset of a simplex forces both signs on the
actual simplex vertices. -/
theorem chanCrossMask_simplex_subset {d k:ℕ} {C:Set (DVec d)}
    (z:Fin k→DVec d) (hC:C⊆convexHull ℝ (range z))
    {ξ:DVec (d+1)} (hCross:ξ∈actualCrossMask C) :
    (∃ j,0 < actualChartEval ξ (z j)) ∧ (∃ j,actualChartEval ξ (z j) < 0) := by
  obtain ⟨x,hx,y,hy,hxneg,hypos⟩:=hCross
  constructor
  · by_contra! h
    let B : Set (DVec d):={p|inner ℝ (chanChartNormal ξ) p ≤ -ξ 0}
    have hConv : Convex ℝ B := convex_halfSpace_le ((innerSL ℝ (chanChartNormal ξ)).toLinearMap.isLinear) _
    have hSub : range z⊆B := by
      rintro _ ⟨i,rfl⟩
      have H := h i
      rw [chanChartEval_normal] at H
      change inner ℝ (chanChartNormal ξ) (z i) ≤ -ξ 0
      linarith
    have hyB := (convexHull_min hSub hConv) (hC (interior_subset hy))
    change inner ℝ (chanChartNormal ξ) y ≤ -ξ 0 at hyB
    rw [chanChartEval_normal] at hypos
    linarith
  · by_contra! h
    let B : Set (DVec d):={p|-ξ 0 ≤ inner ℝ (chanChartNormal ξ) p}
    have hConv : Convex ℝ B := convex_halfSpace_ge ((innerSL ℝ (chanChartNormal ξ)).toLinearMap.isLinear) _
    have hSub : range z⊆B := by
      rintro _ ⟨i,rfl⟩
      have H := h i
      rw [chanChartEval_normal] at H
      change -ξ 0 ≤ inner ℝ (chanChartNormal ξ) (z i)
      linarith
    have hxB := (convexHull_min hSub hConv) (hC (interior_subset hx))
    change -ξ 0 ≤ inner ℝ (chanChartNormal ξ) x at hxB
    rw [chanChartEval_normal] at hxneg
    linarith

end
end R411

end

/-! ## R411.ArrangementFaces -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ)

def value (j:Fin F)(x:DVec d):ℝ := c j+inner ℝ (a j) x

/-- Encode the three possible strict signs. None means equality. -/
def sign (x:ℝ):Option Bool := if 0<x then some true else if x<0 then some false else none

lemma sign_none {x:ℝ}:sign x=none ↔ x=0 := by unfold sign;split_ifs with h h' <;> simp_all <;> linarith
lemma sign_pos {x:ℝ}:sign x=some true ↔ 0<x := by unfold sign;split_ifs <;> simp_all
lemma sign_neg {x:ℝ}:sign x=some false ↔ x<0 := by unfold sign;split_ifs <;> simp_all <;> linarith

def signVector (x:DVec d):Fin F→Option Bool := fun j=> sign (value a c j x)

def exactFace (σ:Fin F→Option Bool):Set (DVec d) := {x | signVector a c x = σ}

def weakSign (σ:Option Bool)(x:ℝ):Prop :=
  match σ with
  | none => x=0
  | some true=>0≤x
  | some false=>x≤0

def closedFace (σ:Fin F→Option Bool):Set (DVec d):={x|∀ j,weakSign (σ j) (value a c j x)}

def below (τ σ:Fin F→Option Bool):Prop := ∀ j,τ j=none ∨ τ j=σ j
def strictBelow (τ σ:Fin F→Option Bool):Prop := below τ σ ∧ τ≠σ

lemma value_mix (j:Fin F)(x y:DVec d)(r s:ℝ)(h:r+s=1):
    value a c j (r•x+s•y)=r*value a c j x+s*value a c j y := by
  unfold value
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have H:=congrArg (fun u:ℝ=>u*c j) h
  try dsimp at H
  nlinarith only [H]
lemma value_ray (j:Fin F)(x y:DVec d)(t:ℝ):
    value a c j (x+t•(y-x))=value a c j x+t*(value a c j y-value a c j x) := by
  unfold value
  rw [inner_add_right,real_inner_smul_right,inner_sub_right]
  ring

lemma weakSign_iff {x:ℝ}{σ:Option Bool}:weakSign σ x↔sign x=none ∨ sign x=σ := by
  cases σ with
  | none=> simp [weakSign,sign_none]
  | some b=>
      cases b <;> simp only [weakSign,sign_none,sign_pos,sign_neg]
      · exact le_iff_eq_or_lt
      · constructor
        · intro h;rcases eq_or_lt_of_le h with h|h;exact Or.inl h.symm;exact Or.inr h
        · rintro (rfl|h) <;> linarith

lemma mem_closedFace {σ:Fin F→Option Bool}{x:DVec d}:
    x∈closedFace a c σ↔below (signVector a c x) σ:=by
  exact forall_congr' fun _=>weakSign_iff

lemma exact_mem_closed {σ:Fin F→Option Bool}{x:DVec d}(hx:x∈exactFace a c σ):x∈closedFace a c σ:=by
  apply (mem_closedFace a c).2
  intro j;exact Or.inr (congrFun hx j)

lemma below_refl (σ:Fin F→Option Bool):below σ σ:=fun _=>Or.inr rfl
lemma below_trans {ρ τ σ:Fin F→Option Bool}(h:below ρ τ)(h':below τ σ):below ρ σ:=by
  intro j
  rcases h j with h0|h1
  · exact Or.inl h0
  · rw [h1];exact h' j

lemma closedFace_subset {τ σ:Fin F→Option Bool}(h:below τ σ):closedFace a c τ⊆closedFace a c σ:=by
  intro x hx;apply (mem_closedFace a c).2
  exact below_trans ((mem_closedFace a c).1 hx) h

lemma strictBelow_exists {τ σ:Fin F→Option Bool}(h:strictBelow τ σ):
    ∃ j,τ j=none ∧ σ j≠none:=by
  by_contra! H
  apply h.2
  funext j
  rcases h.1 j with e|e
  · exact e.trans (H j e).symm
  · exact e

lemma exactFace_zero {σ:Fin F→Option Bool}{x:DVec d}(hx:x∈exactFace a c σ)(j:Fin F):
    value a c j x=0↔σ j=none:=by
  rw [←sign_none,←show signVector a c x=σ from hx]
  rfl
lemma exactFace_pos {σ:Fin F→Option Bool}{x:DVec d}(hx:x∈exactFace a c σ)(j:Fin F):
    0<value a c j x↔σ j=some true :=by
  rw [←sign_pos,←show signVector a c x=σ from hx]
  rfl
lemma exactFace_neg {σ:Fin F→Option Bool}{x:DVec d}(hx:x∈exactFace a c σ)(j:Fin F):
    value a c j x<0↔σ j=some false :=by
  rw [←sign_neg,←show signVector a c x=σ from hx]
  rfl

lemma closedFace_closed (σ:Fin F→Option Bool):IsClosed (closedFace a c σ):=by
  rw [show closedFace a c σ= ⋂ j,{x:DVec d|weakSign (σ j) (value a c j x)} from by ext x; simp [closedFace]]
  apply isClosed_iInter
  intro j
  have H:Continuous (value a c j):=continuous_const.add (continuous_const.inner continuous_id)
  cases eq:σ j with
  | none=> simpa [weakSign,eq] using! (isClosed_eq H continuous_const : IsClosed {x|value a c j x=(0:ℝ)})
  | some b=>cases b
            · simpa [weakSign,eq] using! (isClosed_le H continuous_const : IsClosed {x|value a c j x≤(0:ℝ)})
            · simpa [weakSign,eq] using! (isClosed_le continuous_const H : IsClosed {x|(0:ℝ)≤value a c j x})

lemma closedFace_convex (σ:Fin F→Option Bool):Convex ℝ (closedFace a c σ):=by
  rw [convex_iff_add_mem]
  intro x hx y hy r s r0 s0 rs j
  rw [value_mix a c j x y r s rs]
  have X:=hx j; have Y:=hy j
  cases e:σ j with
  | none=> simp [e,weakSign] at X Y ⊢;simp [X,Y]
  | some b=>cases b
            · simp [e,weakSign] at X Y ⊢;exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos r0 X) (mul_nonpos_of_nonneg_of_nonpos s0 Y)
            · simp [e,weakSign] at X Y ⊢;exact add_nonneg (mul_nonneg r0 X) (mul_nonneg s0 Y)

/-- An actual interior-in-the-face point plus a closed-face point is
strictly sign-compatible when the former has positive barycentric weight. -/
lemma mix_exact {σ:Fin F→Option Bool}{x y:DVec d}(hx:x∈exactFace a c σ)
    (hy:y∈closedFace a c σ){r s:ℝ}(r0:0<r)(s0:0≤ s)(rs:r+s=1):
    r•x+s•y∈exactFace a c σ:=by
  change signVector a c _=σ
  funext j
  unfold signVector
  rw [value_mix a c j x y r s rs]
  have Y:=hy j
  cases e:σ j with
  | none=>rw [sign_none];have X:=(exactFace_zero a c hx j).2 e;simp [weakSign,e] at Y;simp [X,Y]
  | some b=>cases b
            · rw [sign_neg];have X:=(exactFace_neg a c hx j).2 e;simp [weakSign,e] at Y
              exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg r0 X) (mul_nonpos_of_nonneg_of_nonpos s0 Y)
            · rw [sign_pos];have X:=(exactFace_pos a c hx j).2 e;simp [weakSign,e] at Y
              exact add_pos_of_pos_of_nonneg (mul_pos r0 X) (mul_nonneg s0 Y)

end
end R411.Arrangement

end

/-! ## R411.ArrangementRank -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ)

def normalSpan (σ:Fin F→Option Bool):Submodule ℝ (DVec d) :=
  Submodule.span ℝ (a '' {j|σ j=none})

def normalRank (σ:Fin F→Option Bool):ℕ:=Module.finrank ℝ (normalSpan a σ)

lemma normalRank_le (σ:Fin F→Option Bool):normalRank a σ≤d:=by
  simpa [normalRank,finrank_euclideanSpace_fin] using! Submodule.finrank_le (normalSpan a σ)

lemma normalSpan_mono {τ σ:Fin F→Option Bool}(h:below τ σ):normalSpan a σ≤normalSpan a τ:=by
  apply Submodule.span_mono
  rintro v ⟨j,hj,rfl⟩
  refine ⟨j,?_,rfl⟩
  rcases h j with H|H;exact H;exact H.trans hj

lemma diff_orthogonal {σ:Fin F→Option Bool}{x y:DVec d}(hx:x∈closedFace a c σ)
    (hy:y∈closedFace a c σ):y-x∈(normalSpan a σ)ᗮ:=by
  rw [Submodule.mem_orthogonal]
  intro v hv
  apply Submodule.span_induction (p:=fun w _=>inner ℝ w (y-x)=0) ?_ ?_ ?_ ?_ hv
  · rintro v ⟨j,hj,rfl⟩
    change σ j=none at hj
    have X:=hx j;have Y:=hy j
    simp [weakSign,hj] at X Y
    rw [inner_sub_right]
    unfold value at X Y
    linarith
  · simp
  · intro x y _ _ h₁ h₂
    rw [inner_add_left,h₁,h₂,add_zero]
  · intro r x _ h
    rw [real_inner_smul_left,h,mul_zero]

lemma strict_normalSpan {τ σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈exactFace a c σ)(hy:y∈exactFace a c τ)(h:strictBelow τ σ):
    normalSpan a σ<normalSpan a τ:=by
  apply lt_of_le_of_ne (normalSpan_mono a h.1)
  intro E
  obtain ⟨j,hj,hs⟩:=strictBelow_exists h
  have vmem:a j∈normalSpan a τ:=Submodule.subset_span ⟨j,hj,rfl⟩
  have vOrth: y-x∈(normalSpan a σ)ᗮ :=
    diff_orthogonal a c (exact_mem_closed a c hx) (closedFace_subset a c h.1 (exact_mem_closed a c hy))
  have inn:inner ℝ (a j) (y-x)=0:=((Submodule.mem_orthogonal _ _).mp vOrth) _ (by rwa [E])
  rw [inner_sub_right] at inn
  have Y: value a c j y=0:=(exactFace_zero a c hy j).2 hj
  have X: value a c j x≠0:=fun e=>hs ((exactFace_zero a c hx j).1 e)
  apply X;unfold value at *;linarith

lemma strict_normalRank {τ σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈exactFace a c σ)(hy:y∈exactFace a c τ)(h:strictBelow τ σ):
    normalRank a σ<normalRank a τ :=
  Submodule.finrank_lt_finrank_of_lt (strict_normalSpan a c hx hy h)

lemma face_eq_singleton_of_rank {σ:Fin F→Option Bool}(hr:normalRank a σ=d)
    {x y:DVec d}(hx:x∈closedFace a c σ)(hy:y∈closedFace a c σ):
    x=y:=by
  have top:(normalSpan a σ)=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rwa [finrank_euclideanSpace_fin]
  have hyx:=diff_orthogonal a c hx hy
  rw [top,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at hyx
  exact (sub_eq_zero.mp hyx).symm

end
end R411.Arrangement

end

/-! ## R411.ArrangementRay -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ)

/-- Along a line whose endpoints have all face equalities, the set of
parameters satisfying the strict signs is open in ℝ. Equations do not
need to be made strict. -/
lemma sign_ray_open {σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈closedFace a c σ)(hy:y∈closedFace a c σ) :
    IsOpen {t:ℝ|x+t•(y-x)∈exactFace a c σ}:=by
  let U (j:Fin F):Set ℝ := match σ j with
    | none=>univ
    | some true=>{t|0<value a c j (x+t•(y-x))}
    | some false=>{t|value a c j (x+t•(y-x))<0}
  have eq:{t:ℝ|x+t•(y-x)∈exactFace a c σ}=⋂ j,U j:=by
    ext t
    change signVector a c (x+t•(y-x))=σ↔_
    rw [funext_iff,mem_iInter]
    apply forall_congr';intro j
    unfold U signVector
    cases h:σ j with
    | none=>
      have X:=hx j;have Y:=hy j
      simp [h,weakSign] at X Y
      simp [sign_none,value_ray,X,Y]
    | some b=>cases b <;> simp [sign_neg,sign_pos]
  rw [eq];apply isOpen_iInter_of_finite
  intro j
  have cv:Continuous (fun t:ℝ=>value a c j (x+t•(y-x))) :=
    continuous_const.add (continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const)))
  unfold U
  cases h:σ j with
  | none=>exact isOpen_univ
  | some b=>cases b
            · exact isOpen_lt cv continuous_const
            · exact isOpen_lt continuous_const cv

/-- Coning step. Every point of a bounded closed face, other than its
chosen strict point, is between that point and a proper lower face. -/
theorem ray_boundary {σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈exactFace a c σ)(hy:y∈closedFace a c σ)(ne:y≠x)
    (R:ℝ)(hb:∀ z∈closedFace a c σ,‖z‖≤R):
    ∃ t:ℝ,1≤t ∧ x+t•(y-x)∈closedFace a c σ ∧
      strictBelow (signVector a c (x+t•(y-x))) σ :=by
  let f:ℝ→DVec d:=fun t=>x+t•(y-x)
  let A: Set ℝ := {t|0≤t ∧ f t∈closedFace a c σ}
  have hX:=exact_mem_closed a c hx
  have hR:0≤R:=(norm_nonneg x).trans (hb x hX)
  have nn:0<‖y-x‖:=norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let T:ℝ:=(R+‖x‖+1)/‖y-x‖
  have tBound (t:ℝ)(ht:t∈A):t<T:=by
    have H:=norm_sub_le (f t) x
    rw [show f t-x=t•(y-x) by dsimp[f];abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at H
    have Z:=hb _ ht.2
    apply (lt_div_iff₀ nn).mpr
    linarith
  have As:A⊆Icc 0 T:=fun t ht=>⟨ht.1,(tBound t ht).le⟩
  have cf:Continuous f:=continuous_const.add (continuous_id.smul continuous_const)
  have hA:IsClosed A:=isClosed_Ici.inter ((closedFace_closed a c σ).preimage cf)
  have compactA:IsCompact A:=isCompact_Icc.of_isClosed_subset hA As
  have in1:(1:ℝ)∈A:=by
    refine ⟨by norm_num,?_⟩
    change x+1•(y-x)∈_
    simpa using! hy
  obtain ⟨t,ht,most⟩:=compactA.exists_isMaxOn ⟨1,in1⟩ continuousOn_id
  refine ⟨t,most in1,ht.2,mem_closedFace a c |>.1 ht.2,?_⟩
  intro E
  have Uopen:=sign_ray_open a c hX hy
  have tmem:t∈{s:ℝ|x+s•(y-x)∈exactFace a c σ}:=E
  obtain ⟨ε,εp,Hε⟩:=Metric.isOpen_iff.mp Uopen _ tmem
  have he:t+ε/2∈Metric.ball t ε:=by
    rw [Metric.mem_ball,Real.dist_eq]
    have H: t+ε/2-t=ε/2:=by ring
    rw [H,abs_of_pos (by positivity)]
    linarith
  have ec:=Hε he
  have New:t+ε/2∈A:=⟨by linarith [ht.1],exact_mem_closed a c ec⟩
  have contradiction:=most New
  change t+ε/2≤t at contradiction
  linarith

/-- The radial exit is unique, with no generic-position or facet-count
assumption. It lies on any new active hyperplane of the proper face. -/
lemma radial_exit_unique {σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈exactFace a c σ){t u:ℝ}(tp:0<t)(up:0<u)
    (ht:x+t•(y-x)∈closedFace a c σ)(hu:x+u•(y-x)∈closedFace a c σ)
    (st:strictBelow (signVector a c (x+t•(y-x))) σ)
    (su:strictBelow (signVector a c (x+u•(y-x))) σ):t=u :=by
  have bound {r s:ℝ}(rp:0<r)(hr:strictBelow (signVector a c (x+r•(y-x))) σ)
      (hs:x+s•(y-x)∈closedFace a c σ):s≤r:=by
    obtain ⟨j,j0,js⟩:=strictBelow_exists hr
    have V:value a c j (x+r•(y-x))=0:=sign_none.mp j0
    rw [value_ray] at V
    have W:=hs j
    rw [value_ray] at W
    cases h:σ j with
    | none=>exact False.elim (js h)
    | some b=>cases b
              · have H: value a c j x<0:=(exactFace_neg a c hx j).2 h
                simp only [h,weakSign] at W
                have Z:0<value a c j y-value a c j x := by
                  by_contra! Z;nlinarith only [V,H,mul_nonpos_of_nonneg_of_nonpos rp.le Z]
                exact le_of_not_gt fun rlt=>by
                  nlinarith only [W,V,mul_pos (sub_pos.mpr rlt) Z]
              · have H:0<value a c j x:=(exactFace_pos a c hx j).2 h
                simp only [h,weakSign] at W
                have Z:value a c j y-value a c j x<0 := by
                  by_contra! Z;nlinarith only [V,H,mul_nonneg rp.le Z]
                exact le_of_not_gt fun rlt=>by
                  nlinarith only [W,V,mul_neg_of_pos_of_neg (sub_pos.mpr rlt) Z]
  exact le_antisymm (bound up su ht) (bound tp st hu)
end
end R411.Arrangement

end

/-! ## R411.ArrangementChains -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

/-- Finite strata whose closed chambers lie entirely in the parent cell.
The witness point belongs to the actual strict-sign stratum. -/
def Face := {σ:Fin F→Option Bool // (exactFace a c σ).Nonempty ∧ closedFace a c σ⊆C}

instance : Fintype (Face a c C) := by unfold Face;exact Fintype.ofFinite _

def center (s:Face a c C):DVec d := s.2.1.choose
lemma center_exact (s:Face a c C):center a c C s∈exactFace a c s.val:=s.2.1.choose_spec
lemma center_closed (s:Face a c C):center a c C s∈closedFace a c s.val :=
  exact_mem_closed a c (center_exact a c C s)
lemma center_parent (s:Face a c C):center a c C s∈C:=s.2.2 (center_closed a c C s)

def Proper (r s:Face a c C):Prop := strictBelow r.val s.val
def Chain (S:Finset (Face a c C)):Prop :=
  ∀ r∈S,∀ s∈S,r≠s → Proper a c C r s ∨ Proper a c C s r

lemma proper_rank {r s:Face a c C}(h:Proper a c C r s):
    normalRank a s.val<normalRank a r.val:=
  strict_normalRank a c (center_exact a c C s) (center_exact a c C r) h

lemma proper_trans {r s t:Face a c C}(h:Proper a c C r s)(h':Proper a c C s t):Proper a c C r t:=by
  refine ⟨below_trans h.1 h'.1,?_⟩
  intro E
  have H:=proper_rank a c C h;have I:=proper_rank a c C h'
  change r.val=t.val at E
  rw [E] at H
  omega

lemma chain_card {S:Finset (Face a c C)}(h:Chain a c C S):S.card≤d+1:=by
  let fn (s:Face a c C):ℕ:=normalRank a s.val
  have inj : Set.InjOn fn S:=by
    intro r hr s hs eq
    by_contra ne
    rcases h r hr s hs ne with E|E
    · have H:=proper_rank a c C E;change normalRank a r.val=normalRank a s.val at eq;omega
    · have H:=proper_rank a c C E;change normalRank a r.val=normalRank a s.val at eq;omega
  have subset:S.image fn⊆Finset.range (d+1):=by
    intro n hn
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hn
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (normalRank_le a _)
  rw [←Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card subset).trans_eq (Finset.card_range _)

def chainSimplex (S:Finset (Face a c C)):Set (DVec d) :=
  convexHull ℝ (center a c C '' (S:Set (Face a c C)))

lemma chainSimplex_closed (S:Finset (Face a c C)):IsClosed (chainSimplex a c C S) :=
  (S.finite_toSet.image _).isClosed_convexHull (𝕜:=ℝ)

lemma chainSimplex_mono {S T:Finset (Face a c C)}(h:S⊆T):
    chainSimplex a c C S⊆chainSimplex a c C T :=
  convexHull_mono (Set.image_mono h)

lemma chainSimplex_subset {S:Finset (Face a c C)}(h:Convex ℝ C):
    chainSimplex a c C S⊆C:=convexHull_min (by rintro _ ⟨r,_,rfl⟩;exact center_parent a c C r) h

lemma chainSimplex_face {S:Finset (Face a c C)}{s:Face a c C}
    (h:∀ t∈S,below t.val s.val):
    chainSimplex a c C S⊆closedFace a c s.val:=by
  apply convexHull_min _ (closedFace_convex a c _)
  rintro v ⟨t,ht,rfl⟩
  exact closedFace_subset a c (h t ht) (center_closed a c C t)

/-- Every point of every bounded closed stratum is in the convex hull of
the centers of one actual nested sign-stratum chain. No triangulation
existence assumption or paper-level black box is used. -/
theorem chain_cover (R:ℝ)(hb:∀ z∈C,‖z‖≤R)(s:Face a c C)
    (x:DVec d)(hx:x∈closedFace a c s.val):
    ∃ S:Finset (Face a c C),s∈S ∧ Chain a c C S ∧
      (∀ t∈S,below t.val s.val) ∧ x∈chainSimplex a c C S :=by
  have H (n:ℕ): ∀ s:Face a c C, d-normalRank a s.val=n→
      ∀ x∈closedFace a c s.val,∃ S:Finset (Face a c C),s∈S ∧ Chain a c C S ∧
      (∀ t∈S,below t.val s.val) ∧ x∈chainSimplex a c C S :=by
    induction n using Nat.strong_induction_on with
    | ind n IH =>
      intro s hn x hx
      by_cases X:x=center a c C s
      · subst x
        refine ⟨{s},Finset.mem_singleton_self _,?_,?_,subset_convexHull _ _ ⟨s,Finset.mem_singleton_self _,rfl⟩⟩
        · intro r hr t ht ne;exfalso;apply ne;rw [Finset.mem_singleton.mp hr,Finset.mem_singleton.mp ht]
        · intro t ht;rw [Finset.mem_singleton.mp ht];exact below_refl _
      · let u:=center a c C s
        obtain ⟨t,ht,hy,sb⟩ := ray_boundary a c (center_exact a c C s) hx X R
          (fun x hx=>hb x (s.2.2 hx))
        let y:=u+t•(x-u)
        let σ:=signVector a c y
        have hσ:below σ s.val:=sb.1
        let r:Face a c C:=⟨σ,⟨y,rfl⟩,fun z hz=> s.2.2 (closedFace_subset a c hσ hz)⟩
        have prop:Proper a c C r s:=sb
        have hrank:=proper_rank a c C prop
        have hrbound:=normalRank_le a r.val
        have lower:d-normalRank a r.val<n:=by omega
        have yr:y∈closedFace a c r.val:=exact_mem_closed a c (show y∈exactFace a c r.val from rfl)
        obtain ⟨S,hr,hch,hbelow,hS⟩:=IH _ lower r rfl y yr
        have hneq (v:Face a c C)(hv:v∈S):v≠s:=by
          intro eq
          have H:=normalSpan_mono a (hbelow v hv)
          have rank:=Submodule.finrank_mono H
          change normalRank a r.val≤normalRank a v.val at rank
          rw [eq] at rank;omega
        have hp (v:Face a c C)(hv:v∈S):Proper a c C v s:=
          ⟨below_trans (hbelow v hv) hσ,fun eq=>hneq v hv (Subtype.ext eq)⟩
        let T:=insert s S
        refine ⟨T,Finset.mem_insert_self _ _,?_,?_,?_⟩
        · intro v hv w hw ne
          change v∈insert s S at hv
          change w∈insert s S at hw
          rcases Finset.mem_insert.mp hv with eq|hv
          · subst v;right;exact hp w ((Finset.mem_insert.mp hw).resolve_left ne.symm)
          · rcases Finset.mem_insert.mp hw with eq|hw
            · subst w;exact Or.inl (hp v hv)
            · exact hch v hv w hw ne
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl|hv
          · exact below_refl _
          · exact (hp v hv).1
        · have uT:u∈chainSimplex a c C T:=subset_convexHull _ _ ⟨s,Finset.mem_insert_self _ _,rfl⟩
          have yT:y∈chainSimplex a c C T:=chainSimplex_mono a c C (Finset.subset_insert _ _) hS
          have t0:0<t:=by linarith
          have f1:0≤1-1/t:=sub_nonneg.mpr ((div_le_one t0).mpr ht)
          have f2:0≤1/t:=by positivity
          have Z: (1-1/t)•u+(1/t)•y=x:=by
            dsimp only [y]
            rw [smul_add,smul_smul,one_div,inv_mul_cancel₀ t0.ne',one_smul]
            module
          rw [←Z]
          exact (convex_convexHull ℝ _) uT yT f1 f2 (by ring)
  exact H _ s rfl x hx

end
end R411.Arrangement

end

/-! ## R411.ArrangementIndependent -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma proper_of_rank_le {S:Finset (Face a c C)} (h:Chain a c C S)
    {r s:Face a c C}(hr:r∈S)(hs:s∈S)(ne:r≠s)(le:normalRank a s.val≤normalRank a r.val):
    Proper a c C r s := by
  rcases h r hr s hs ne with H|H
  · exact H
  · have L:=proper_rank a c C H;omega

lemma rank_le_below {S:Finset (Face a c C)} (h:Chain a c C S)
    {r s:Face a c C}(hr:r∈S)(hs:s∈S)(le:normalRank a s.val≤normalRank a r.val):
    below r.val s.val:=by
  by_cases eq:r=s
  · rw [eq];exact below_refl _
  · exact (proper_of_rank_le a c C h hr hs eq le).1

/-- The centers of nested actual sign strata are affinely independent.
The supporting equation which first becomes active in the next stratum
annihilates all lower centers but not the upper center. -/
theorem chain_independent {S:Finset (Face a c C)}(h:Chain a c C S):
    AffineIndependent ℝ (fun s:S=>center a c C s.val) :=by
  rw [affineIndependent_iff]
  intro T w hw hu
  by_contra! H
  obtain ⟨r,hr,hwr⟩:=H
  let U:=T.filter (fun i=>w i≠0)
  have Une:U.Nonempty:=⟨r,Finset.mem_filter.mpr ⟨hr,hwr⟩⟩
  let rank (i:S):ℕ:=normalRank a i.val.val
  obtain ⟨e,he,hmin⟩:=U.exists_min_image rank Une
  have heT: e∈T:=(Finset.mem_filter.mp he).1
  have he0:w e≠0:=(Finset.mem_filter.mp he).2
  have sumU : ∑ i∈U,w i=0:=by
    rw [←hw]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro x xT xU
      by_contra h;exact xU (Finset.mem_filter.mpr ⟨xT,h⟩))
  have sumUV : ∑ i∈U,w i•center a c C i.val=0:=by
    rw [←hu]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro x xT xU
      have h:w x=0:=by by_contra h;exact xU (Finset.mem_filter.mpr ⟨xT,h⟩)
      simp [h])
  let V:=U.erase e
  have vnon:V.Nonempty:=by
    by_contra! H
    have eq:V=∅:=H
    have P:=Finset.sum_erase_add _ w he
    change (∑ i∈V,w i)+w e=∑ i∈U,w i at P
    rw [eq,Finset.sum_empty,zero_add,sumU] at P
    exact he0 P
  obtain ⟨f,hf,hfmin⟩:=V.exists_min_image rank vnon
  have hfU: f∈U:=(Finset.mem_erase.mp hf).2
  have fe:f≠e:=(Finset.mem_erase.mp hf).1
  have prop:=proper_of_rank_le a c C h f.property e.property
    (show f.val≠e.val from fun eq=>fe (Subtype.ext eq)) (hmin f hfU)
  obtain ⟨j,hj,hne⟩:=strictBelow_exists prop
  have eN:value a c j (center a c C e.val)≠0:=
    fun z=>hne ((exactFace_zero a c (center_exact a c C e.val) j).1 z)
  have others (i:S)(hi:i∈V):value a c j (center a c C i.val)=0:=by
    have below:=rank_le_below a c C h i.property f.property (hfmin i hi)
    have zero:i.val.val j=none:=by rcases below j with h|h;exact h;exact h.trans hj
    exact (exactFace_zero a c (center_exact a c C i.val) j).2 zero
  have Sum: ∑ i∈U,w i*value a c j (center a c C i.val)=0:=by
    simp only [value,mul_add,Finset.sum_add_distrib,←Finset.sum_mul]
    rw [sumU,zero_mul,zero_add]
    have EE:=congrArg (fun v:DVec d=>inner ℝ (a j) v) sumUV
    beta_reduce at EE
    rw [inner_sum,inner_zero_right] at EE
    simpa only [real_inner_smul_right] using! EE
  have p:=Finset.sum_erase_add _ (fun i=>w i*value a c j (center a c C i.val)) he
  change (∑ i∈V,w i*value a c j (center a c C i.val))+w e*value a c j (center a c C e.val)=_ at p
  have z:(∑ i∈V,w i*value a c j (center a c C i.val))=0:=
    Finset.sum_eq_zero fun i hi=>by rw [others i hi,mul_zero]
  rw [z,zero_add,Sum] at p
  exact (mul_ne_zero he0 eN) p

end
end R411.Arrangement

end

/-! ## R411.ArrangementPositive -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma sign_weighted_sum {S:Finset (Face a c C)} (w:Face a c C→ℝ)(hw:∑ i∈S,w i=1)(j:Fin F):
    value a c j (∑ i∈S,w i•center a c C i)=∑ i∈S,w i*value a c j (center a c C i):=by
  simp only [value,inner_sum,real_inner_smul_right,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hw,one_mul]

def IsTop (S:Finset (Face a c C))(r:Face a c C):Prop :=
  r∈S ∧ ∀ j∈S,below j.val r.val

lemma exists_top {S:Finset (Face a c C)}(h:Chain a c C S)(hn:S.Nonempty):
    ∃ r,IsTop a c C S r:=by
  obtain ⟨r,hr,hmin⟩:=S.exists_min_image (fun s=>normalRank a s.val) hn
  exact ⟨r,hr,fun j hj=>rank_le_below a c C h hj hr (hmin j hj)⟩

/-- Every strictly positive convex combination of a chain of centers has
exactly the signs of its unique outermost stratum. -/
lemma weighted_top_exact {S:Finset (Face a c C)}{r:Face a c C}(rt:IsTop a c C S r)
    (w:Face a c C→ℝ)(wp:∀ s∈S,0<w s)(ws:∑ i∈S,w i=1):
    (∑ i∈S,w i•center a c C i)∈exactFace a c r.val:=by
  change signVector a c _=r.val
  funext j
  unfold signVector
  rw [sign_weighted_sum a c C w ws j]
  have weak (i:Face a c C)(hi:i∈S):weakSign (r.val j) (value a c j (center a c C i)) :=
    closedFace_subset a c (rt.2 i hi) (center_closed a c C i) j
  cases h:r.val j with
  | none=>
    rw [sign_none]
    apply Finset.sum_eq_zero
    intro i hi
    have W:=weak i hi
    simp [h,weakSign] at W
    simp [W]
  | some b=>cases b
            · rw [sign_neg]
              have val:(value a c j (center a c C r))<0:=(exactFace_neg a c (center_exact a c C r) j).2 h
              rw [←Finset.sum_erase_add _ _ rt.1]
              have rest:(∑ i∈S.erase r,w i*value a c j (center a c C i))≤0:=by
                apply Finset.sum_nonpos
                intro i hi
                have W:=weak i (Finset.mem_erase.mp hi).2
                simp [h,weakSign] at W
                exact mul_nonpos_of_nonneg_of_nonpos ((wp i (Finset.mem_erase.mp hi).2).le) W
              linarith [mul_neg_of_pos_of_neg (wp r rt.1) val]
            · rw [sign_pos]
              have val:0<value a c j (center a c C r):=(exactFace_pos a c (center_exact a c C r) j).2 h
              rw [←Finset.sum_erase_add _ _ rt.1]
              have rest:0≤∑ i∈S.erase r,w i*value a c j (center a c C i):=by
                apply Finset.sum_nonneg
                intro i hi
                have W:=weak i (Finset.mem_erase.mp hi).2
                simp [h,weakSign] at W
                exact mul_nonneg ((wp i (Finset.mem_erase.mp hi).2).le) W
              linarith [mul_pos (wp r rt.1) val]

lemma erase_top_proper {S:Finset (Face a c C)}{r s:Face a c C}(rt:IsTop a c C S r)
    (hs:s∈S.erase r):Proper a c C s r:=
  ⟨rt.2 s (Finset.mem_erase.mp hs).2,fun eq=>(Finset.mem_erase.mp hs).1 (Subtype.ext eq)⟩

lemma chain_subset {S T:Finset (Face a c C)}(h:Chain a c C S)(hs:T⊆S):Chain a c C T :=
  fun r hr s hsr ne=>h r (hs hr) s (hs hsr) ne

lemma weighted_erase {S:Finset (Face a c C)}{r:Face a c C}(hr:r∈S)(hne:(S.erase r).Nonempty)
    (w:Face a c C→ℝ)(wp:∀ i∈S,0<w i)(ws:∑ i∈S,w i=1):
    ∃ t:ℝ,0<t ∧ t=1-w r ∧ ∀ z:DVec d,
      z=∑ i∈S,w i•center a c C i →
      z=center a c C r+t•((∑ i∈S.erase r,(w i/t)•center a c C i)-center a c C r) :=by
  let t:ℝ:=1-w r
  have sum:∑ i∈S.erase r,w i=t:=by
    have h:=Finset.sum_erase_add _ w hr;rw [ws] at h;dsimp[t];linarith
  have tp:0<t:=by rw [←sum];exact Finset.sum_pos (fun i hi=>wp i (Finset.mem_erase.mp hi).2) hne
  refine ⟨t,tp,rfl,?_⟩
  intro z hz
  rw [hz,←Finset.sum_erase_add _ _ hr,smul_sub,Finset.smul_sum]
  have eq (i:Face a c C):t*(w i/t)=w i:=by field_simp
  simp only [smul_smul,eq]
  have ht:1-t=w r:=by dsimp[t];ring
  rw [←ht,sub_smul,one_smul]
  abel

end
end R411.Arrangement

end

/-! ## R411.ArrangementDisjoint -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma erase_average {S:Finset (Face a c C)}{r:Face a c C}(h:Chain a c C S)
    (rt:IsTop a c C S r)(hn:(S.erase r).Nonempty)
    (w:Face a c C→ℝ)(wp:∀ i∈S,0<w i)(ws:∑ i∈S,w i=1):
    ∃ t:ℝ,0<t ∧ t=1-w r ∧ ∑ i∈S.erase r,w i/t=1 ∧
      (∀ i∈S.erase r,0<w i/t) ∧
      (let y := ∑ i∈S.erase r,(w i/t)•center a c C i;
        y∈closedFace a c r.val ∧ strictBelow (signVector a c y) r.val ∧
        ∑ i∈S,w i•center a c C i=center a c C r+t•(y-center a c C r)):=by
  obtain ⟨t,tp,te,hz⟩:=weighted_erase a c C rt.1 hn w wp ws
  have wsum:∑ i∈S.erase r,w i=t:=by
    have H:=Finset.sum_erase_add _ w rt.1
    rw [ws] at H;linarith
  have p:∀ i∈S.erase r,0<w i/t:=fun i hi=>div_pos (wp i (Finset.mem_erase.mp hi).2) tp
  have s: ∑ i∈S.erase r,w i/t=1:=by rw [←Finset.sum_div,wsum,div_self tp.ne']
  obtain ⟨l,ltop⟩:=exists_top a c C (chain_subset a c C h (Finset.erase_subset _ _)) hn
  let y:=∑ i∈S.erase r,(w i/t)•center a c C i
  have E:y∈exactFace a c l.val:=weighted_top_exact a c C ltop (fun i=>w i/t) p s
  have sb:strictBelow l.val r.val:=erase_top_proper a c C rt ltop.1
  refine ⟨t,tp,te,s,p,closedFace_subset a c sb.1 (exact_mem_closed a c E),?_,hz _ rfl⟩
  change signVector a c y=l.val at E
  rw [E];exact sb

/-- Strictly positive barycentric representations in two equally long
chains identify the chain. Radial exit uniqueness and induction remove
the common top stratum. -/
theorem chain_positive_unique {S T:Finset (Face a c C)}(hS:Chain a c C S)(hT:Chain a c C T)
    (cs:S.card=T.card)(v w:Face a c C→ℝ)(vp:∀ i∈S,0<v i)(wp:∀ i∈T,0<w i)
    (vs:∑ i∈S,v i=1)(ws:∑ i∈T,w i=1)
    (eq:∑ i∈S,v i•center a c C i=∑ i∈T,w i•center a c C i):S=T:=by
  have H(n:ℕ): ∀ S T:Finset (Face a c C),S.card=n→T.card=n→
      Chain a c C S→Chain a c C T→∀ v w:Face a c C→ℝ,(∀ i∈S,0<v i)→(∀ i∈T,0<w i)→
      (∑ i∈S,v i=1)→(∑ i∈T,w i=1)→
      (∑ i∈S,v i•center a c C i=∑ i∈T,w i•center a c C i)→S=T:=by
    induction n using Nat.strong_induction_on with
    | ind n IH=>
      intro S T sN tN hS hT v w vp wp vs ws eq
      have sNe:S.Nonempty:=by by_contra! hh;rw [hh,Finset.sum_empty] at vs;norm_num at vs
      have tNe:T.Nonempty:=by by_contra! hh;rw [hh,Finset.sum_empty] at ws;norm_num at ws
      obtain ⟨r,rt⟩:=exists_top a c C hS sNe
      obtain ⟨q,qt⟩:=exists_top a c C hT tNe
      have e₁:=weighted_top_exact a c C rt v vp vs
      have e₂:=weighted_top_exact a c C qt w wp ws
      change signVector a c _=r.val at e₁
      change signVector a c _=q.val at e₂
      have rq:r=q:=Subtype.ext (e₁.symm.trans ((congrArg (signVector a c) eq).trans e₂))
      subst q
      by_cases one:n=1
      · have s:S={r}:=Finset.card_eq_one.mp (sN.trans one) |>.choose_spec.trans (by
          have e: r=(Finset.card_eq_one.mp (sN.trans one)).choose:=Finset.mem_singleton.mp ((Finset.card_eq_one.mp (sN.trans one)).choose_spec ▸ rt.1)
          rw [e])
        have t:T={r}:=Finset.card_eq_one.mp (tN.trans one) |>.choose_spec.trans (by
          have e: r=(Finset.card_eq_one.mp (tN.trans one)).choose:=Finset.mem_singleton.mp ((Finset.card_eq_one.mp (tN.trans one)).choose_spec ▸ qt.1)
          rw [e])
        exact s.trans t.symm
      have sc:0<n:=by rw [←sN];exact Finset.card_pos.mpr sNe
      have smallS:(S.erase r).card=n-1:=by rw [Finset.card_erase_of_mem rt.1,sN]
      have smallT:(T.erase r).card=n-1:=by rw [Finset.card_erase_of_mem qt.1,tN]
      have sn:(S.erase r).Nonempty:=Finset.card_pos.mp (by omega)
      have tn:(T.erase r).Nonempty:=Finset.card_pos.mp (by omega)
      obtain ⟨α,αp,_,vsum,vpos,ymem,yproper,ey⟩:=erase_average a c C hS rt sn v vp vs
      obtain ⟨β,βp,_,wsum,wpos,zmem,zproper,ez⟩:=erase_average a c C hT qt tn w wp ws
      let u:=center a c C r
      let x:=∑ i∈S,v i•center a c C i
      let y:=∑ i∈S.erase r,(v i/α)•center a c C i
      let z:=∑ i∈T.erase r,(w i/β)•center a c C i
      change x=u+α•(y-u) at ey
      change _=u+β•(z-u) at ez
      have exz:x=u+β•(z-u):=eq.trans ez
      have yRay:y=u+α⁻¹•(x-u):=by
        rw [ey,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ αp.ne',one_smul];abel
      have zRay:z=u+β⁻¹•(x-u):=by
        rw [exz,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ βp.ne',one_smul];abel
      change y∈closedFace a c r.val at ymem
      change z∈closedFace a c r.val at zmem
      change strictBelow (signVector a c y) r.val at yproper
      change strictBelow (signVector a c z) r.val at zproper
      have E:=radial_exit_unique a c (center_exact a c C r) (inv_pos.mpr αp) (inv_pos.mpr βp)
        (yRay ▸ ymem) (zRay ▸ zmem) (yRay ▸ yproper) (zRay ▸ zproper)
      have same:y=z:=by rw [yRay,zRay,E]
      have eraseEq:=IH (n-1) (by omega) (S.erase r) (T.erase r) smallS smallT
        (chain_subset a c C hS (Finset.erase_subset _ _))
        (chain_subset a c C hT (Finset.erase_subset _ _))
        (fun i=>v i/α) (fun i=>w i/β) vpos wpos vsum wsum same
      rw [←Finset.insert_erase rt.1,←Finset.insert_erase qt.1,eraseEq]
  exact H S.card S T rfl cs.symm hS hT v w vp wp vs ws eq

end
end R411.Arrangement

end

/-! ## R411.ArrangementTriangulate -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma center_range (S:Finset (Face a c C)):
    range (fun x:S=>center a c C x.val)=center a c C '' (S:Set (Face a c C)):=by
  ext x;constructor
  · rintro ⟨y,rfl⟩;exact ⟨y.val,y.property,rfl⟩
  · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,hy⟩,rfl⟩

lemma short_chain_interior_empty {S:Finset (Face a c C)}(chain:Chain a c C S)
    (small:S.card<d+1):interior (chainSimplex a c C S)=∅:=by
  by_contra! non
  have he:(interior (chainSimplex a c C S)).Nonempty:=non
  unfold chainSimplex at he
  rw [←center_range a c C S] at he
  have hA:affineSpan ℝ (range (fun x:S=>center a c C x.val))=⊤:=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp he
  have E:= (chain_independent a c C chain).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hA
  simp only [Fintype.card_coe,finrank_euclideanSpace_fin] at E
  omega

lemma interior_positive {S:Finset (Face a c C)}(chain:Chain a c C S)(size:S.card=d+1)
    {x:DVec d}(hx:x∈interior (chainSimplex a c C S)):
    ∃ w:Face a c C→ℝ,(∀ i∈S,0<w i) ∧ (∑ i∈S,w i=1) ∧
      x=∑ i∈S,w i•center a c C i :=by
  have ind:=chain_independent a c C chain
  let b : AffineBasis S ℝ (DVec d):=
    ⟨fun x=>center a c C x.val,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa only [Fintype.card_coe,finrank_euclideanSpace_fin] using! size)⟩
  have sub :range b=center a c C '' (S:Set (Face a c C)):=center_range a c C S
  have pos:∀ i,0<b.coord i x:=by
    rw [chainSimplex,←sub,b.interior_convexHull] at hx
    exact hx
  let w (i:Face a c C):ℝ := if h:i∈S then b.coord ⟨i,h⟩ x else 0
  have conv (i:S):w i.val=b.coord i x:=dif_pos i.property
  refine ⟨w,fun i hi=>by simpa [w,hi] using! pos ⟨i,hi⟩,?_,?_⟩
  · rw [←Finset.sum_attach]
    simp only [conv,Finset.attach_eq_univ,b.sum_coord_apply_eq_one]
  · have H:=b.affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)] at H
    rw [←Finset.sum_attach]
    simp only [conv,Finset.attach_eq_univ]
    exact H.symm

theorem chain_interiors_disjoint {S T:Finset (Face a c C)}(hS:Chain a c C S)(hT:Chain a c C T)
    (sc:S.card=d+1)(tc:T.card=d+1)(ne:S≠T):
    Disjoint (interior (chainSimplex a c C S)) (interior (chainSimplex a c C T)):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,vp,vs,xv⟩:=interior_positive a c C hS sc hx
  obtain ⟨w,wp,ws,xw⟩:=interior_positive a c C hT tc hy
  exact ne (chain_positive_unique a c C hS hT (sc.trans tc.symm) v w vp wp vs ws (xv.symm.trans xw))

def FullChain := {S:Finset (Face a c C)//Chain a c C S ∧ S.card=d+1}
instance : Fintype (FullChain a c C) := by unfold FullChain;exact Fintype.ofFinite _

def FullCover : Set (DVec d):=⋃ T:FullChain a c C,chainSimplex a c C T.val
def SmallChain := {S:Finset (Face a c C)//Chain a c C S ∧ S.card<d+1}
instance : Fintype (SmallChain a c C) := by unfold SmallChain;exact Fintype.ofFinite _
def ShortCover : Set (DVec d):=⋃ T:SmallChain a c C,chainSimplex a c C T.val

lemma fullCover_closed:IsClosed (FullCover a c C):=isClosed_iUnion_of_finite fun _=>chainSimplex_closed a c C _
lemma shortCover_closed:IsClosed (ShortCover a c C):=isClosed_iUnion_of_finite fun _=>chainSimplex_closed a c C _

lemma finite_union_empty_interior {ι:Type*}[Fintype ι](A:ι→Set (DVec d))
    (hc:∀ i,IsClosed (A i))(he:∀ i,interior (A i)=∅):
    interior (⋃ i,A i)=∅:=by
  have H (S:Finset ι):interior (⋃ i∈S,A i)=∅:=by
    induction S using Finset.induction_on with
    | empty=> simp
    | insert i S hi IH=>
      rw [Finset.set_biUnion_insert]
      rw [interior_union_isClosed_of_interior_empty (hc i) IH,he i]
  simpa using! H Finset.univ

lemma shortCover_interior_empty:interior (ShortCover a c C)=∅:=
  finite_union_empty_interior (fun T:SmallChain a c C=>chainSimplex a c C T.val)
    (fun _=>chainSimplex_closed a c C _) (fun T=> short_chain_interior_empty a c C T.2.1 T.2.2)

/-- The full flag simplices alone cover a genuine closed convex parent.
Lower-dimensional flags used in the radial proof have empty interior;
finite closedness then includes the boundary without extra pieces. -/
theorem fullCover_eq (hC:Convex ℝ C)(hc:IsClosed C)(hi:(interior C).Nonempty)
    (R:ℝ)(hb:∀ z∈C,‖z‖≤R)
    (scope:∀ x∈C,closedFace a c (signVector a c x)⊆C):FullCover a c C=C :=by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨T,hT⟩:=mem_iUnion.mp hx
    exact chainSimplex_subset a c C hC hT
  · have all:C⊆FullCover a c C∪ShortCover a c C:=by
      intro x hx
      let r:Face a c C:=⟨signVector a c x,⟨x,rfl⟩,scope x hx⟩
      obtain ⟨S,hr,hch,hs,hx⟩:=chain_cover a c C R hb r x (exact_mem_closed a c (show x∈exactFace a c r.val from rfl))
      by_cases eq:S.card=d+1
      · exact Or.inl (mem_iUnion.mpr ⟨⟨S,hch,eq⟩,hx⟩)
      · have small:S.card<d+1:=lt_of_le_of_ne (chain_card a c C hch) eq
        exact Or.inr (mem_iUnion.mpr ⟨⟨S,hch,small⟩,hx⟩)
    have I:interior C⊆FullCover a c C:=by
      let U:=interior C\FullCover a c C
      have Uopen:IsOpen U:=isOpen_interior.sdiff (fullCover_closed a c C)
      have Usub:U⊆ShortCover a c C:=fun x hx=>(all (interior_subset hx.1)).resolve_left hx.2
      have Uzero:U=∅:=by
        apply subset_antisymm _ (empty_subset _)
        have B:=interior_maximal Usub Uopen
        rwa [shortCover_interior_empty] at B
      intro x hx
      by_contra! H
      have h:x∈U:=⟨hx,H⟩
      rw [Uzero] at h;exact h
    have closureeq := hC.closure_interior_eq_closure_of_nonempty_interior hi
    rw [hc.closure_eq] at closureeq
    have hs:closure (interior C)⊆FullCover a c C:=closure_minimal I (fullCover_closed a c C)
    intro x hx;exact hs (by rwa [closureeq])

end
end R411.Arrangement

end

/-! ## R411.ArrangementFlags -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma rank_inj {S:Finset (Face a c C)}(h:Chain a c C S):
    Set.InjOn (fun s:Face a c C=>normalRank a s.val) S :=by
  intro r hr s hs eq
  by_contra ne
  rcases h r hr s hs ne with e|e
  · have L:=proper_rank a c C e;change normalRank a r.val=normalRank a s.val at eq;omega
  · have L:=proper_rank a c C e;change normalRank a r.val=normalRank a s.val at eq;omega

lemma fullRank_image (S:FullChain a c C):
    S.val.image (fun s=>normalRank a s.val)=Finset.range (d+1):=by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (normalRank_le a _))
  · rw [Finset.card_image_of_injOn (rank_inj a c C S.2.1),S.2.2,Finset.card_range]

lemma exists_at_rank (S:FullChain a c C)(k:Fin (d+1)):
    ∃ s∈S.val,normalRank a s.val=k.val:=by
  apply Finset.mem_image.mp
  rw [fullRank_image a c C S];exact Finset.mem_range.mpr k.isLt

def atRank (S:FullChain a c C)(k:Fin (d+1)):Face a c C:=
  Classical.choose (exists_at_rank a c C S k)
lemma atRank_mem (S:FullChain a c C)(k:Fin (d+1)):atRank a c C S k∈S.val:=
  (Classical.choose_spec (exists_at_rank a c C S k)).1
lemma atRank_rank (S:FullChain a c C)(k:Fin (d+1)):normalRank a (atRank a c C S k).val=k.val:=
  (Classical.choose_spec (exists_at_rank a c C S k)).2

lemma atRank_proper (S:FullChain a c C){i j:Fin (d+1)}(lt:i<j):
    Proper a c C (atRank a c C S j) (atRank a c C S i):=by
  apply proper_of_rank_le a c C S.2.1 (atRank_mem a c C S j) (atRank_mem a c C S i)
  · intro eq;have R:=congrArg (fun s:Face a c C=>normalRank a s.val) eq
    beta_reduce at R
    rw [atRank_rank,atRank_rank] at R
    have l:i.val<j.val:=lt
    omega
  · rw [atRank_rank,atRank_rank];exact le_of_lt lt

lemma atRank_below (S:FullChain a c C){i j:Fin (d+1)}(le:i≤j):
    below (atRank a c C S j).val (atRank a c C S i).val:=by
  by_cases eq:i=j
  · subst j; exact below_refl _
  · exact (atRank_proper a c C S (lt_of_le_of_ne le eq)).1

lemma atRank_all (S:FullChain a c C):range (atRank a c C S)=(S.val:Set (Face a c C)):=by
  ext s
  constructor
  · rintro ⟨i,rfl⟩;exact atRank_mem a c C S i
  · intro h
    let j:Fin (d+1):=⟨normalRank a s.val,Nat.lt_succ_of_le (normalRank_le a _)⟩
    refine ⟨j,rank_inj a c C S.2.1 (atRank_mem a c C S j) h ?_⟩
    change normalRank a (atRank a c C S j).val=normalRank a s.val
    rw [atRank_rank]

def enters (S:FullChain a c C)(i:Fin d)(j:Fin F):Prop :=
  (atRank a c C S i.succ).val j=none ∧ (atRank a c C S i.castSucc).val j≠none

lemma exists_enters (S:FullChain a c C)(i:Fin d):∃ j,enters a c C S i j :=
  strictBelow_exists (atRank_proper a c C S (Fin.castSucc_lt_succ (i:=i)))

/-- Prioritize active parent-wall normals whenever the flag gains one.
This ensures that every flag with a boundary vertex has at least one
parent wall among its selected ordered normals. -/
def selected (wall:Finset (Fin F))(S:FullChain a c C)(i:Fin d):Fin F :=
  if h:∃ j∈wall,enters a c C S i j then Classical.choose h
  else Classical.choose (exists_enters a c C S i)
lemma selected_enters (wall:Finset (Fin F))(S:FullChain a c C)(i:Fin d):
    enters a c C S i (selected a c C wall S i):=by
  unfold selected
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact Classical.choose_spec (exists_enters a c C S i)
lemma selected_wall (wall:Finset (Fin F))(S:FullChain a c C)(i:Fin d)
    (h:∃ j∈wall,enters a c C S i j):
    selected a c C wall S i∈wall:=by
  unfold selected;rw [dif_pos h];exact (Classical.choose_spec h).1

lemma enters_not_span (S:FullChain a c C)(i:Fin d){j:Fin F}(h:enters a c C S i j):
    a j∉normalSpan a (atRank a c C S i.castSucc).val:=by
  let r:=atRank a c C S i.castSucc
  let s:=atRank a c C S i.succ
  have sb:=atRank_proper a c C S (Fin.castSucc_lt_succ (i:=i))
  intro mem
  have O:=diff_orthogonal a c (center_closed a c C r) (closedFace_subset a c sb.1 (center_closed a c C s))
  have K:=((Submodule.mem_orthogonal _ _).mp O) _ mem
  rw [inner_sub_right] at K
  have Z:value a c j (center a c C s)=0:=(exactFace_zero a c (center_exact a c C s) j).2 h.1
  have N:value a c j (center a c C r)≠0:=fun eq=>h.2 ((exactFace_zero a c (center_exact a c C r) j).1 eq)
  apply N;unfold value at *;linarith
lemma enters_mem_span (S:FullChain a c C)(i:Fin d){j:Fin F}(h:enters a c C S i j):
    a j∈normalSpan a (atRank a c C S i.succ).val:=Submodule.subset_span ⟨j,h.1,rfl⟩

lemma enters_span_step (S:FullChain a c C)(i:Fin d){j:Fin F}(h:enters a c C S i j):
    normalSpan a (atRank a c C S i.succ).val=
      normalSpan a (atRank a c C S i.castSucc).val ⊔ ℝ ∙ a j :=by
  let V:=normalSpan a (atRank a c C S i.castSucc).val
  let W:=normalSpan a (atRank a c C S i.succ).val
  let U:=V⊔ℝ∙a j
  have vs:V≤W:=normalSpan_mono a (atRank_below a c C S (Fin.castSucc_lt_succ (i:=i)).le)
  have us:U≤W:=sup_le vs ((Submodule.span_singleton_le_iff_mem _ _).mpr (enters_mem_span a c C S i h))
  have l:V<U:=by
    apply lt_of_le_of_ne le_sup_left
    intro eq
    have m:a j∈U:=Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    change a j∈ V⊔ℝ∙a j at m
    rw [←eq] at m
    exact enters_not_span a c C S i h m
  have lr:=Submodule.finrank_lt_finrank_of_lt l
  apply le_antisymm _ us
  by_contra! neg
  have L:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne us (fun eq=>neg eq.symm.le))
  have vR:Module.finrank ℝ V=i.val:=atRank_rank a c C S i.castSucc
  have wR:Module.finrank ℝ W=i.val+1:=atRank_rank a c C S i.succ
  omega
end
end R411.Arrangement

end

/-! ## R411.ArrangementBasisCode -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))(wall:Finset (Fin F))

lemma selected_injective (S:FullChain a c C): Function.Injective (selected a c C wall S):=by
  intro i j eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with less|greater
  · have le:i.succ≤j.castSucc:=by
      change i.val<j.val at less
      change i.val+1≤j.val;omega
    have mem:=enters_mem_span a c C S i (selected_enters a c C wall S i)
    have M:=normalSpan_mono a (atRank_below a c C S le) mem
    rw [eq] at M
    exact enters_not_span a c C S j (selected_enters a c C wall S j) M
  · have le:j.succ ≤ i.castSucc:=by
      change j.val < i.val at greater
      change j.val+1 ≤ i.val;omega
    have mem:=enters_mem_span a c C S j (selected_enters a c C wall S j)
    have M:=normalSpan_mono a (atRank_below a c C S le) mem
    rw [←eq] at M
    exact enters_not_span a c C S i (selected_enters a c C wall S i) M

def tuple (S:FullChain a c C):Fin d↪Fin F:=⟨selected a c C wall S,selected_injective a c C wall S⟩

lemma selected_vertex_zero (S:FullChain a c C)(i:Fin d):
    value a c (selected a c C wall S i) (center a c C (atRank a c C S (Fin.last d)))=0:=by
  have L: i.succ≤Fin.last d:=by change i.val+1≤d;omega
  have B:=atRank_below a c C S L (selected a c C wall S i)
  have z:=(selected_enters a c C wall S i).1
  have h:(atRank a c C S (Fin.last d)).val (selected a c C wall S i)=none:=B.elim id (fun H=>H.trans z)
  exact (exactFace_zero a c (center_exact a c C _) _).2 h

lemma normalSpan_zero (S:FullChain a c C):normalSpan a (atRank a c C S 0).val=⊥:=by
  apply Submodule.finrank_eq_zero.mp
  exact atRank_rank a c C S 0
lemma normalSpan_top (S:FullChain a c C):normalSpan a (atRank a c C S (Fin.last d)).val=⊤:=by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_euclideanSpace_fin]
  exact atRank_rank a c C S (Fin.last d)

lemma selected_same_spans {S T:FullChain a c C}(eq:tuple a c C wall S=tuple a c C wall T):
    ∀ i:Fin (d+1),normalSpan a (atRank a c C S i).val=normalSpan a (atRank a c C T i).val:=by
  intro i
  induction i using Fin.induction with
  | zero=>rw [normalSpan_zero,normalSpan_zero]
  | succ i ih=>
    have h: selected a c C wall S i=selected a c C wall T i :=congrArg (fun f:Fin d↪Fin F=>f i) eq
    rw [enters_span_step a c C S i (selected_enters a c C wall S i),
      enters_span_step a c C T i (selected_enters a c C wall T i),ih,h]

/-- The selected d labelled hyperplanes have exactly one common point,
namely the last rank stratum vertex. -/
theorem selected_vertex_unique (S:FullChain a c C):
    ∃! x:DVec d,∀ i:Fin d,value a c (tuple a c C wall S i) x=0:=by
  refine ⟨center a c C (atRank a c C S (Fin.last d)),selected_vertex_zero a c C wall S,?_⟩
  intro y hy
  let x:=center a c C (atRank a c C S (Fin.last d))
  have Eq (i:Fin d):inner ℝ (selected a c C wall S i |> a) (y-x)=0:=by
    have H:=hy i
    change value a c (selected a c C wall S i) y=0 at H
    have X:=selected_vertex_zero a c C wall S i
    change value a c (selected a c C wall S i) x=0 at X
    unfold value at H X
    rw [inner_sub_right];linarith
  have orth (i:Fin (d+1)):∀ v∈normalSpan a (atRank a c C S i).val,inner ℝ v (y-x)=0:=by
    induction i using Fin.induction with
    | zero=>intro v hv;rw [normalSpan_zero,Submodule.mem_bot] at hv;simp [hv]
    | succ i ih=>
      intro v hv
      rw [enters_span_step a c C S i (selected_enters a c C wall S i)] at hv
      obtain ⟨s,hs,t,ht,rfl⟩:=Submodule.mem_sup.mp hv
      obtain ⟨r,rfl⟩:=Submodule.mem_span_singleton.mp ht
      rw [inner_add_left,real_inner_smul_left,ih s hs,Eq,mul_zero,add_zero]
  have J:=orth (Fin.last d)
  rw [normalSpan_top] at J
  have K:=J (y-x) (Submodule.mem_top)
  rwa [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at K

end
end R411.Arrangement

end

/-! ## R411.ArrangementCodeInjective -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))(wall:Finset (Fin F))

def signs (S:FullChain a c C):Fin d→Bool :=
  fun i=>decide ((atRank a c C S i.castSucc).val (selected a c C wall S i)=some true)

def code (S:FullChain a c C):(Fin d↪Fin F)×(Fin d→Bool):=(tuple a c C wall S,signs a c C wall S)

lemma same_entry_sign {S T:FullChain a c C}(eq:code a c C wall S=code a c C wall T)(i:Fin d):
    (atRank a c C S i.castSucc).val (selected a c C wall S i)=
      (atRank a c C T i.castSucc).val (selected a c C wall T i):=by
  have e:=congrArg (fun z=>z.2 i) eq
  change decide ((atRank a c C S i.castSucc).val (selected a c C wall S i)=some true)=
    decide ((atRank a c C T i.castSucc).val (selected a c C wall T i)=some true) at e
  have nS:=(selected_enters a c C wall S i).2
  have nT:=(selected_enters a c C wall T i).2
  cases hS:(atRank a c C S i.castSucc).val (selected a c C wall S i) <;>
    cases hT:(atRank a c C T i.castSucc).val (selected a c C wall T i)
  all_goals try exact False.elim (nS hS)
  all_goals try exact False.elim (nT hT)
  case some.some b b' =>
    cases b <;> cases b' <;> simp_all

lemma sign_pos_mul {r x:ℝ}(rp:0<r):sign (r*x)=sign x:=by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [sign_neg.mpr (mul_neg_of_pos_of_neg rp h),sign_neg.mpr h]
  · simp [h,sign_none.mpr rfl]
  · rw [sign_pos.mpr (mul_pos rp h),sign_pos.mpr h]

lemma same_nonzero_ratio {u v:ℝ}(same:sign u=sign v)(nz:u≠0):∃ t:ℝ,0<t ∧ v=t*u:=by
  have nv:v≠0:=fun h=>nz (sign_none.mp (same.trans (sign_none.mpr h)))
  refine ⟨v/u,?_,by field_simp⟩
  rcases lt_or_gt_of_ne nz with neg|pos
  · exact div_pos_of_neg_of_neg (sign_neg.mp (same.symm.trans (sign_neg.mpr neg))) neg
  · exact div_pos (sign_pos.mp (same.symm.trans (sign_pos.mpr pos))) pos

/-- One reverse flag step: the common next face and equal normal span at
the preceding face, with one newly active normal and its common sign,
force all preceding signs to agree. -/
lemma same_step {S T:FullChain a c C}(eq:code a c C wall S=code a c C wall T)
    (i:Fin d)(H:atRank a c C S i.succ=atRank a c C T i.succ):
    atRank a c C S i.castSucc=atRank a c C T i.castSucc:=by
  let r:=atRank a c C S i.castSucc
  let s:=atRank a c C T i.castSucc
  let h:=atRank a c C S i.succ
  let j:=selected a c C wall S i
  let V:=normalSpan a r.val
  let x:=center a c C r
  let y:=center a c C s
  let z:=center a c C h
  have tuples:=congrArg Prod.fst eq
  have idx:j=selected a c C wall T i:=congrArg (fun f:Fin d↪Fin F=>f i) tuples
  have spans:V=normalSpan a s.val:=selected_same_spans a c C wall tuples i.castSucc
  have bS:below h.val r.val:=atRank_below a c C S (Fin.castSucc_lt_succ (i:=i)).le
  have bT:below h.val s.val:=by dsimp[h,s];rw [H];exact atRank_below a c C T (Fin.castSucc_lt_succ (i:=i)).le
  have hx:=center_exact a c C r
  have hy:=center_exact a c C s
  have hz:=center_exact a c C h
  have xz:=diff_orthogonal a c (center_closed a c C r) (closedFace_subset a c bS (center_closed a c C h))
  have yz:=diff_orthogonal a c (center_closed a c C s) (closedFace_subset a c bT (center_closed a c C h))
  change z-x∈Vᗮ at xz
  change z-y∈(normalSpan a s.val)ᗮ at yz
  rw [←spans] at yz
  have xne:value a c j x≠0:=fun e=>(selected_enters a c C wall S i).2 ((exactFace_zero a c hx j).1 e)
  have signSame:sign (value a c j x)=sign (value a c j y):=by
    have e:=same_entry_sign a c C wall eq i
    rw [←idx] at e
    exact (congrFun hx j).trans (e.trans (congrFun hy j).symm)
  obtain ⟨t,tp,te⟩:=same_nonzero_ratio signSame xne
  have jz:value a c j z=0:=(exactFace_zero a c hz j).2 (selected_enters a c C wall S i).1
  apply Subtype.ext
  funext l
  by_cases zero:h.val l=none
  · have M:a l∈normalSpan a h.val:=Submodule.subset_span ⟨l,zero,rfl⟩
    rw [show normalSpan a h.val=V⊔ℝ∙a j from enters_span_step a c C S i (selected_enters a c C wall S i)] at M
    obtain ⟨v,hv,w,hw,E⟩:=Submodule.mem_sup.mp M
    obtain ⟨b,rfl⟩:=Submodule.mem_span_singleton.mp hw
    have vx:inner ℝ v (z-x)=0:=((Submodule.mem_orthogonal _ _).mp xz) v hv
    have vy:inner ℝ v (z-y)=0:=((Submodule.mem_orthogonal _ _).mp yz) v hv
    have lz:value a c l z=0:=(exactFace_zero a c hz l).2 zero
    have eval (X:DVec d) (hV:inner ℝ v (z-X)=0):
        value a c l X=b*value a c j X:=by
      have eq:inner ℝ (a l) (z-X)=b*inner ℝ (a j) (z-X):=by rw [←E,inner_add_left,real_inner_smul_left,hV,zero_add]
      rw [inner_sub_right,inner_sub_right] at eq
      unfold value at *
      have K:=congrArg (fun t:ℝ=>b*t) jz
      change b*(c j+inner ℝ (a j) z)=b*0 at K
      nlinarith only [eq,lz,K]
    have e1:=eval x vx; have e2:=eval y vy
    change r.val l=s.val l
    rw [←congrFun hx l,←congrFun hy l]
    change sign (value a c l x)=sign (value a c l y)
    rw [e1,e2,te,mul_left_comm,sign_pos_mul tp]
  · change r.val l=s.val l
    exact ((bS l).resolve_left zero).symm.trans ((bT l).resolve_left zero)

theorem code_injective:Function.Injective (code a c C wall):=by
  intro S T eq
  have tupleEq:=congrArg Prod.fst eq
  have vertEq:atRank a c C S (Fin.last d)=atRank a c C T (Fin.last d):=by
    obtain ⟨z,hz,uniq⟩:=selected_vertex_unique a c C wall S
    let x:=center a c C (atRank a c C S (Fin.last d))
    let y:=center a c C (atRank a c C T (Fin.last d))
    have z₁:x=z:=uniq _ (selected_vertex_zero a c C wall S)
    have z₂:y=z:=uniq _ (by change ∀ i:Fin d,value a c (tuple a c C wall S i) y=0;change tuple a c C wall S=tuple a c C wall T at tupleEq;rw [tupleEq];exact selected_vertex_zero a c C wall T)
    apply Subtype.ext
    have eS:signVector a c x=(atRank a c C S (Fin.last d)).val:=center_exact a c C _
    have eT:signVector a c y=(atRank a c C T (Fin.last d)).val:=center_exact a c C _
    exact eS.symm.trans ((congrArg (signVector a c) (z₁.trans z₂.symm)).trans eT)
  have all (i:Fin (d+1)):atRank a c C S i=atRank a c C T i:=by
    induction i using Fin.reverseInduction with
    | last=>exact vertEq
    | cast i ih=>exact same_step a c C wall eq i ih
  apply Subtype.ext
  have E:=congrArg Set.range (funext all)
  rw [atRank_all,atRank_all] at E
  exact Finset.coe_inj.mp E
end
end R411.Arrangement

end

/-! ## R411.ArrangementCount -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))(wall:Finset (Fin F))

lemma no_selected_wall_means_no_vertex_wall (hA:∀ j∈wall,a j≠0) (S:FullChain a c C)
    (hN:∀ i,selected a c C wall S i∉wall) (j:Fin F)(hj:j∈wall):
    ∀ i:Fin (d+1),(atRank a c C S i).val j≠none:=by
  intro i
  induction i using Fin.induction with
  | zero=>
    intro eq
    have M:a j∈normalSpan a (atRank a c C S 0).val:=Submodule.subset_span ⟨j,eq,rfl⟩
    rw [normalSpan_zero,Submodule.mem_bot] at M
    exact hA j hj M
  | succ i ih=>
    intro eq
    exact hN i (selected_wall a c C wall S i ⟨j,hj,eq,ih⟩)


def boundaryTuples : Finset (Fin d↪Fin F):=
  Finset.univ.filter (fun e=>∃ i,e i∈wall)

def interiorTuples : Finset (Fin d↪Fin F):=
  Finset.univ.filter (fun e=>(∀ i,e i∉wall) ∧ ∃ x∈interior C,chanVertexPoint a c e=some x)

lemma selected_vertex_point (S:FullChain a c C):
    chanVertexPoint a c (tuple a c C wall S)=some (center a c C (atRank a c C S (Fin.last d))) :=by
  have uniq:=selected_vertex_unique a c C wall S
  change ∃! x:DVec d,∀ j:Fin d,c (tuple a c C wall S j)+inner ℝ (a (tuple a c C wall S j)) x=0 at uniq
  unfold chanVertexPoint
  rw [dif_pos uniq]
  apply congrArg some
  exact uniq.unique (Classical.choose_spec uniq.exists) (selected_vertex_zero a c C wall S)

/-- The actual full-chain count is controlled by labeled interior
vertex tuples plus boundary-incident tuples, times at most 2^d signs. -/
theorem fullChain_count (hA:∀ j∈wall,a j≠0)
    (interior_test:∀ x∈C,(∀ j∈wall,value a c j x≠0)→x∈interior C):
    Fintype.card (FullChain a c C)≤
      ((interiorTuples a c C wall).card+(boundaryTuples (d:=d) wall).card)*2^d:=by
  let U:Finset ((Fin d↪Fin F)×(Fin d→Bool)):=
    ((interiorTuples a c C wall)∪(boundaryTuples (d:=d) wall)).product Finset.univ
  have inc (S:FullChain a c C):code a c C wall S∈U:=by
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    change tuple a c C wall S∈interiorTuples a c C wall∪boundaryTuples wall
    by_cases h:∃ i,selected a c C wall S i∈wall
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · push_neg at h
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,h,center a c C (atRank a c C S (Fin.last d)),?_,selected_vertex_point a c C wall S⟩
      apply interior_test _ (center_parent a c C _)
      intro j hj H
      exact no_selected_wall_means_no_vertex_wall a c C wall hA S h j hj (Fin.last d)
        ((exactFace_zero a c (center_exact a c C _) j).1 H)
  have b := Finset.card_le_card_of_injOn (code a c C wall) (s:=Finset.univ) (t:=U)
    (fun S _=>inc S) (code_injective a c C wall).injOn
  rw [Finset.card_univ,show U.card=((interiorTuples a c C wall)∪boundaryTuples (d:=d) wall).card*2^d by
    change (((interiorTuples a c C wall)∪boundaryTuples (d:=d) wall) ×ˢ (Finset.univ:Finset (Fin d→Bool))).card=_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]] at b
  exact b.trans (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))

/-- Charging one wall-containing tuple to one selected position, one
wall label, and the remaining d−1 coordinates. -/
theorem boundaryTuple_count {r:ℕ} :
    (boundaryTuples (d:=r+1) wall).card≤(r+1)*wall.card*F^r:=by
  let B:=boundaryTuples (d:=r+1) wall
  have ex (g:B):∃ i:Fin (r+1),g.val i∈wall:=(Finset.mem_filter.mp g.property).2
  let i (g:B):Fin (r+1):=Classical.choose (ex g)
  let j (g:B):wall:=⟨g.val (i g),Classical.choose_spec (ex g)⟩
  let f (g:B):Fin r→Fin F:=fun k=>g.val ((i g).succAbove k)
  let code (g:B):Fin (r+1)×wall×(Fin r→Fin F):=(i g,j g,f g)
  have inj:Function.Injective code:=by
    intro g h eq
    have I:i g=i h:=congrArg Prod.fst eq
    have J:g.val (i g)=h.val (i h):=congrArg (fun p=>p.2.1.val) eq
    have Feq:f g=f h:=congrArg (fun p=>p.2.2) eq
    apply Subtype.ext;apply Function.Embedding.ext
    intro k
    by_cases same:k=i g
    · rw [same,I]
      rwa [I] at J
    · obtain ⟨l,rfl⟩:=Fin.exists_succAbove_eq same
      have E:=congrFun Feq l
      change g.val ((i g).succAbove l)=h.val ((i h).succAbove l) at E
      rwa [←I] at E
  have H:=Fintype.card_le_of_injective code inj
  simpa [B,Fintype.card_fun,mul_assoc] using! H

end
end R411.Arrangement

end

/-! ## R411.ArrangementParent -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {d N W : ℕ} (A:Fin N→DVec d)(b:Fin N→ℝ)(P:Fin W→DVec d)(e:Fin W→ℝ)

def combinedA:Fin (N+W)→DVec d:=Fin.addCases A P
def combinedC:Fin (N+W)→ℝ:=Fin.addCases b e

def wallSet (N W:ℕ):Finset (Fin (N+W)):=Finset.univ.map (Fin.natAddEmb N)

@[simp] lemma combinedA_sample (j:Fin N):combinedA A P (Fin.castAdd W j)=A j:=by simp [combinedA]
@[simp] lemma combinedC_sample (j:Fin N):combinedC b e (Fin.castAdd W j)=b j:=by simp [combinedC]
@[simp] lemma combinedA_wall (j:Fin W):combinedA A P (Fin.natAdd N j)=P j:=by simp [combinedA]
@[simp] lemma combinedC_wall (j:Fin W):combinedC b e (Fin.natAdd N j)=e j:=by simp [combinedC]

lemma wallSet_card:(wallSet N W).card=W:=by simp [wallSet]
lemma wallSet_mem (j:Fin (N+W)):j∈wallSet N W↔N≤j.val:=by
  constructor
  · intro h;obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp h;change N≤N+k.val;omega
  · intro h
    let k:Fin W:=⟨j.val-N,by omega⟩
    refine Finset.mem_map.mpr ⟨k,Finset.mem_univ _,?_⟩
    apply Fin.ext;change N+(j.val-N)=j.val;omega

lemma combined_wall_nonzero (hp:∀ j,P j≠0):∀ j∈wallSet N W,combinedA A P j≠0:=by
  intro j hj;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hj
  change combinedA A P (Fin.natAdd N i)≠0
  simpa using! hp i

lemma parent_scope (x:DVec d)(hx:x∈geometryPolytope P e):
    closedFace (combinedA A P) (combinedC b e) (signVector (combinedA A P) (combinedC b e) x)⊆geometryPolytope P e:=by
  intro y hy j
  have W:=hy (Fin.natAdd N j)
  simp only [signVector,value,combinedA_wall,combinedC_wall] at W
  have X:=hx j
  rcases eq_or_lt_of_le X with h|h
  · rw [sign_none.mpr h.symm] at W
    exact W.ge
  · rw [sign_pos.mpr h] at W
    exact W

lemma parent_interior_test (x:DVec d)(hx:x∈geometryPolytope P e)
    (hn:∀ j∈wallSet N W,value (combinedA A P) (combinedC b e) j x≠0):
    x∈interior (geometryPolytope P e):=by
  apply geometryPolytope_strict_interior
  intro i
  have J:=hn (Fin.natAdd N i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  simp only [value,combinedA_wall,combinedC_wall] at J
  exact lt_of_le_of_ne (hx i) J.symm

/-- Reindex a no-wall tuple into the independently labeled sample.
The equality of actual affine systems preserves the *unique-point*
indicator, not just a cardinal bound on tuples. -/
theorem interiorTuple_sample_count :
    ((interiorTuples (combinedA A P) (combinedC b e) (geometryPolytope P e) (wallSet N W)).card:ℝ)
      ≤ chanSampleVertexWeight A b (geometryPolytope P e) (id:Fin N→Fin N):=by
  let G:=interiorTuples (combinedA A P) (combinedC b e) (geometryPolytope P e) (wallSet N W)
  let target:Finset (Fin d↪Fin N):=Finset.univ.filter (fun g=>∃ x∈interior (geometryPolytope P e),chanVertexPoint A b (g:Fin d→Fin N)=some x)
  have scope (g:G)(i:Fin d): (g.val i).val<N := by
    have H:=(Finset.mem_filter.mp g.property).2.1 i
    exact lt_of_not_ge (fun h=>H ((wallSet_mem _).2 h))
  let lift (g:G):Fin d↪Fin N:=⟨fun i=>(g.val i).castLT (scope g i),fun i j he=>g.val.injective (Fin.ext (congrArg (fun k:Fin N=>k.val) he))⟩
  have HL (g:G)(i:Fin d):Fin.castAdd W (lift g i)=g.val i:=Fin.ext rfl
  have point (g:G):chanVertexPoint A b (lift g)=chanVertexPoint (combinedA A P) (combinedC b e) (g.val:Fin d→Fin (N+W)):=by
    have hc (i:Fin d):combinedC b e (g.val i)=b (lift g i):=by rw [←HL];simp
    have ha (i:Fin d):combinedA A P (g.val i)=A (lift g i):=by rw [←HL];simp
    unfold chanVertexPoint
    simp_rw [hc,ha]
  have M (g:G): lift g∈target:=by
    apply Finset.mem_filter.mpr
    obtain ⟨x,hx,he⟩:=(Finset.mem_filter.mp g.property).2.2
    exact ⟨Finset.mem_univ _,x,hx,(point g).trans he⟩
  let f (g:G):target:=⟨lift g,M g⟩
  have injective:Function.Injective f:=by
    intro g h eq
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    have E:lift g i=lift h i:=congrArg (fun t:target=>t.val i) eq
    exact (HL g i).symm.trans ((congrArg (Fin.castAdd W) E).trans (HL h i))
  have count:=Fintype.card_le_of_injective f injective
  simp only [Fintype.card_coe] at count
  unfold chanSampleVertexWeight chanVertexIndicator
  have H:(∑ g : Fin d↪Fin N,if ∃ x∈interior (geometryPolytope P e),chanVertexPoint A b (g:Fin d→Fin N)=some x then (1:ℝ) else 0)=target.card:=
    Finset.sum_boole _ _
  have L:(G.card:ℝ)≤target.card:=by exact_mod_cast count
  simpa only [Function.id_comp,H] using! L
end
end R411.Arrangement

end
