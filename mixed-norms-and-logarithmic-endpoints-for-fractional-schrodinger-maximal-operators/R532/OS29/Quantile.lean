module
public import R532.OS29.ProjectionGood
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def cumulative (S:Finset ℝ)(w:ℝ→ℝ)(x:ℝ):ℝ:=∑y∈S.filter (·≤x),w y
def before (S:Finset ℝ)(w:ℝ→ℝ)(x:ℝ):ℝ:=∑y∈S.filter (·<x),w y

theorem cumulative_mono {S:Finset ℝ}{w:ℝ→ℝ}(hw:∀x∈S,0≤w x){a b:ℝ}(h:a≤b):
    cumulative S w a≤cumulative S w b:=by
  unfold cumulative
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.trans h⟩
  · exact fun x hx _=>hw x (Finset.mem_filter.mp hx).1

theorem before_add {S:Finset ℝ}{w:ℝ→ℝ}{x:ℝ}(hx:x∈S):
    before S w x+w x=cumulative S w x:=by
  unfold before cumulative
  have h: S.filter (·≤x)=insert x (S.filter (·<x)):=by
    ext y; simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hy,h⟩; rcases lt_or_eq_of_le h with h|h; exact Or.inr ⟨hy,h⟩; exact Or.inl h
    · rintro (rfl|⟨hy,h⟩); exact ⟨hx,le_rfl⟩; exact ⟨hy,h.le⟩
  rw [h,Finset.sum_insert (by simp),add_comm]

theorem exists_quantile {S:Finset ℝ}(hS:S.Nonempty){w:ℝ→ℝ}(hw:∀x∈S,0≤w x)
    {t:ℝ}(ht:0<t)(htW:t≤∑y∈S,w y):
    ∃x∈S,before S w x<t∧t≤cumulative S w x:=by
  let T:=S.filter (fun x=>t≤cumulative S w x)
  have hm:S.max' hS∈T:=by
    refine Finset.mem_filter.mpr ⟨Finset.max'_mem _ _,?_⟩
    have hAll:S.filter (·≤S.max' hS)=S:=Finset.filter_true_of_mem (fun y hy=>Finset.le_max' _ _ hy)
    simpa [cumulative,hAll] using htW
  have hT:T.Nonempty:=⟨_,hm⟩
  let x:=T.min' hT
  have hx:=Finset.mem_filter.mp (Finset.min'_mem T hT)
  refine ⟨x,hx.1,?_,hx.2⟩
  by_contra h
  let R:=S.filter (·<x)
  have hR:R.Nonempty:=by
    by_contra hn
    have he:R=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    have h0:before S w x=0:=by change ∑y∈R,w y=0; rw [he]; simp
    linarith
  let y:=R.max' hR
  have hy:=Finset.mem_filter.mp (Finset.max'_mem R hR)
  have hset:S.filter (·≤y)=R:=by
    ext a; simp only [Finset.mem_filter,R]
    exact ⟨fun ha=>⟨ha.1,ha.2.trans_lt hy.2⟩,fun ha=>⟨ha.1,Finset.le_max' _ _ (Finset.mem_filter.mpr ha)⟩⟩
  have heq:cumulative S w y=before S w x:=by unfold cumulative before; rw [hset]
  have hyT:y∈T:=Finset.mem_filter.mpr ⟨hy.1,heq.symm ▸ le_of_not_gt h⟩
  have hxy:=Finset.min'_le T y hyT
  exact (not_lt_of_ge hxy) hy.2

theorem interval_mass_identity (S:Finset ℝ)(w:ℝ→ℝ){a b:ℝ}(hab:a≤b):
    cumulative S w b-before S w a=∑x∈S.filter (fun x=>a≤x∧x≤b),w x:=by
  let A:=S.filter (·<a)
  let B:=S.filter (fun x=>a≤x∧x≤b)
  have hDisj:Disjoint A B:=Finset.disjoint_left.mpr fun x hx hy=>
    (not_lt_of_ge (Finset.mem_filter.mp hy).2.1) (Finset.mem_filter.mp hx).2
  have h:S.filter (·≤b)=A∪B:=by
    ext x
    simp only [Finset.mem_filter,Finset.mem_union,A,B]
    constructor
    · rintro ⟨hx,hxb⟩; by_cases h:x<a; exact Or.inl ⟨hx,h⟩; exact Or.inr ⟨hx,le_of_not_gt h,hxb⟩
    · rintro (⟨hx,hxa⟩|⟨hx,hxa,hxb⟩); exact ⟨hx,hxa.le.trans hab⟩; exact ⟨hx,hxb⟩
  unfold cumulative before
  rw [h,Finset.sum_union hDisj]
  change _ + _ - _ = _
  ring

/-- Deterministic quantiles with spacing h and atom bound h; this does not
replace the projected physical set by a probability surrogate. -/
theorem actual_line_quantiles (S:Finset ℝ)(hS:S.Nonempty)(w:ℝ→ℝ)
    (hw:∀x∈S,0≤w x){h:ℝ}(hh:0<h)(hatom:∀x∈S,w x≤h)
    (N:ℕ)(hN:(N:ℝ)*h≤∑y∈S,w y):
    ∃X⊆S,X.card=N ∧
      ∀a b:ℝ,a≤b→((X.filter (fun x=>a≤x∧x≤b)).card:ℝ)≤
        (∑x∈S.filter (fun x=>a≤x∧x≤b),w x)/h+1:=by
  let kset:=Finset.range N
  have hQ:∀k∈kset,∃x∈S,before S w x<((k:ℝ)+1)*h∧((k:ℝ)+1)*h≤cumulative S w x:=by
    intro k hk
    have hk':k+1≤N:=Finset.mem_range.mp hk
    exact exists_quantile hS hw (by positivity)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk' : (k:ℝ)+1≤N) hh.le).trans hN)
  let f:ℕ→ℝ:=fun k=>if hk:k∈kset then (hQ k hk).choose else 0
  have hf:∀k∈kset,f k∈S ∧ before S w (f k)<((k:ℝ)+1)*h∧((k:ℝ)+1)*h≤cumulative S w (f k):=by
    intro k hk; unfold f; rw [dif_pos hk]; exact (hQ k hk).choose_spec
  have hinj:Set.InjOn f kset:=by
    intro a ha b hb he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hab|hba
    · have h1:((a:ℝ)+1)*h≤((b:ℝ)+1)*h-h:=by
        have hcast:(a:ℝ)+1≤b:=by exact_mod_cast hab
        nlinarith [mul_nonneg (sub_nonneg.mpr hcast) hh.le]
      have hc:=before_add (w:=w) (hf a ha).1
      have h3:((b:ℝ)+1)*h≤cumulative S w (f a):=by rw [he]; exact (hf b hb).2.2
      linarith [(hf a ha).2.1,hatom (f a) (hf a ha).1]
    · have h1:((b:ℝ)+1)*h≤((a:ℝ)+1)*h-h:=by
        have hcast:(b:ℝ)+1≤a:=by exact_mod_cast hba
        nlinarith [mul_nonneg (sub_nonneg.mpr hcast) hh.le]
      have hc:=before_add (w:=w) (hf b hb).1
      have h3:((a:ℝ)+1)*h≤cumulative S w (f b):=by rw [←he]; exact (hf a ha).2.2
      linarith [(hf b hb).2.1,hatom (f b) (hf b hb).1]
  let X:=kset.image f
  refine ⟨X,?_,?_,?_⟩
  · intro x hx; obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hx; exact (hf k hk).1
  · rw [Finset.card_image_of_injOn hinj,Finset.card_range]
  · intro a b hab
    let K:=kset.filter (fun k=>a≤f k∧f k≤b)
    have hEq:X.filter (fun x=>a≤x∧x≤b)=K.image f:=by
      ext x; simp only [Finset.mem_filter,Finset.mem_image,X,K]
      constructor
      · rintro ⟨⟨k,hk,rfl⟩,h⟩; exact ⟨k,⟨hk,h⟩,rfl⟩
      · rintro ⟨k,⟨hk,h⟩,rfl⟩; exact ⟨⟨k,hk,rfl⟩,h⟩
    rw [hEq,Finset.card_image_of_injOn (hinj.mono (by exact Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    by_cases hK:K.Nonempty
    · let lo:=K.min' hK
      let hi:=K.max' hK
      have hlo:=Finset.mem_filter.mp (Finset.min'_mem K hK)
      have hhi:=Finset.mem_filter.mp (Finset.max'_mem K hK)
      have hbefore:before S w a≤before S w (f lo):=by
        unfold before
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.trans_le hlo.2.1⟩
        · exact fun y hy _=>hw y (Finset.mem_filter.mp hy).1
      have hcum:=cumulative_mono hw hhi.2.2
      have hmass:((hi:ℝ)-(lo:ℝ))*h≤∑x∈S.filter (fun x=>a≤x∧x≤b),w x:=by
        rw [←interval_mass_identity S w hab]
        linarith [(hf lo hlo.1).2.1,(hf hi hhi.1).2.2]
      have hcard:K.card≤hi+1-lo:=by
        calc
          _ ≤ (Finset.Icc lo hi).card:=Finset.card_le_card (by
            intro k hk
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk,Finset.le_max' _ _ hk⟩)
          _ = _:=Nat.card_Icc lo hi
      have hmin:lo≤hi:=Finset.min'_le _ _ (Finset.max'_mem _ _)
      have hcard':(K.card:ℝ)≤(hi:ℝ)+1-lo:=by
        have hca:(K.card:ℝ)≤((hi+1-lo:ℕ):ℝ):=by exact_mod_cast hcard
        rw [Nat.cast_sub (by omega : lo≤hi+1),Nat.cast_add,Nat.cast_one] at hca
        exact hca
      have hm:((hi:ℝ)-(lo:ℝ))≤(∑x∈S.filter (fun x=>a≤x∧x≤b),w x)/h:=(le_div_iff₀ hh).2 hmass
      linarith
    · have h0:K=∅:=Finset.not_nonempty_iff_eq_empty.mp hK
      rw [h0,Finset.card_empty,Nat.cast_zero]
      have hm:0≤∑x∈S.filter (fun x=>a≤x∧x≤b),w x:=Finset.sum_nonneg fun x hx=>hw x (Finset.mem_filter.mp hx).1
      positivity

end
end R532.OS29
