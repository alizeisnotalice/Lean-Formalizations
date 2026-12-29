module
public import R532.ActualABCSignedDirectionNC
public import R532.ActualABCNearTwo
@[expose] public section
namespace R532.OS29
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1000000

theorem abcFloor_grid {d:ℝ}(hd:0 < d)(x:ℤ):spFloor d (d*(x:ℝ))=x:=by
  unfold spFloor
  rw[mul_comm,mul_div_cancel_right₀ _ hd.ne',Int.floor_intCast]

def abcCompressReal (n:ℕ)(s m:ℤ)(b:ℝ):ℝ:=
  delta n*((abcCompressIndex n s m (spFloor (delta n) b):ℤ):ℝ)

theorem abcCompressReal_grid (n:ℕ)(s m x:ℤ):
    abcCompressReal n s m (delta n*(x:ℝ))=delta n*(abcCompressIndex n s m x:ℝ):=by
  rw[abcCompressReal,abcFloor_grid (delta_pos n)]

theorem abcCompressGraph_dense (n:ℕ){s m:ℤ}(hm:0 < m)
    (A:Finset ℝ)(X:Finset ℤ)(G:Finset (ℝ×ℝ))
    (hG:G⊆A×ˢabcPhysical (delta n) X):
    let G':=G.image (fun p:ℝ×ℝ=>(p.1,abcCompressReal n s m p.2))
    G'⊆A×ˢabcPhysical (delta n) (X.image (abcCompressIndex n s m)) ∧
    (G.card:ℝ) ≤ (m:ℝ)*G'.card:=by
  dsimp only
  let f(p:ℝ×ℝ):ℝ×ℝ:=(p.1,abcCompressReal n s m p.2)
  have hd:=delta_pos n
  refine ⟨?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp (hG hp)
    obtain ⟨x,hx,hEq⟩:=Finset.mem_image.mp hb
    refine Finset.mem_product.mpr ⟨ha,?_⟩
    change abcCompressReal n s m p.2∈_
    rw[←hEq,abcCompressReal_grid]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
  · have he:@Finset.image (ℝ×ℝ) (ℝ×ℝ) (Classical.decEq _) f G=G.image (fun p:ℝ×ℝ=>(p.1,abcCompressReal n s m p.2)):=by ext z;simp only[f,Finset.mem_image]
    rw[←he]
    apply abc_image_card_lower G f (m:=(m:ℝ))
    intro q hq
    let Gq:=@Finset.filter (ℝ×ℝ) (fun p=>f p=q) (Classical.decPred _) G
    have hmem:∀p:ℝ×ℝ,p∈Gq↔p∈G∧f p=q:=by intro p;simp only[Gq,Finset.mem_filter]
    let H:=X.filter (fun x=>abcCompressIndex n s m x=spFloor (delta n) q.2)
    have hInj:Set.InjOn (fun p:ℝ×ℝ=>spFloor (delta n) p.2) (↑Gq:Set (ℝ×ℝ)):=by
      intro p hp r hr he
      have hpG: p∈G:=((hmem p).mp hp).1
      have hrG: r∈G:=((hmem r).mp hr).1
      have hpB: p.2∈abcPhysical (delta n) X:=(Finset.mem_product.mp (hG hpG)).2
      have hrB: r.2∈abcPhysical (delta n) X:=(Finset.mem_product.mp (hG hrG)).2
      have h1:p.1=r.1:=by simpa [f] using congrArg Prod.fst (((hmem p).mp hp).2.trans ((hmem r).mp hr).2.symm)
      have h2:p.2=r.2:=by
        change spFloor (delta n) p.2=spFloor (delta n) r.2 at he
        obtain ⟨x,hx,hex⟩:=Finset.mem_image.mp hpB
        obtain ⟨y,hy,hey⟩:=Finset.mem_image.mp hrB
        rw[←hex,←hey,abcFloor_grid hd,abcFloor_grid hd] at he
        rw[←hex,←hey,he]
      exact Prod.ext h1 h2
    have hSub:Gq.image (fun p:ℝ×ℝ=>spFloor (delta n) p.2)⊆H:=by
      intro z hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨ha,hb⟩:=Finset.mem_product.mp (hG ((hmem p).mp hp).1)
      obtain ⟨x,hx,hEq⟩:=Finset.mem_image.mp hb
      have hqEq:abcCompressReal n s m p.2=q.2:=congrArg Prod.snd ((hmem p).mp hp).2
      rw[←hEq,abcCompressReal_grid] at hqEq
      rw[←hEq,abcFloor_grid hd]
      refine Finset.mem_filter.mpr ⟨hx,?_⟩
      rw[←hqEq,abcFloor_grid hd]
    have hC: (Gq.card:ℝ) ≤ H.card:=by
      exact_mod_cast (show Gq.card ≤ H.card from by rw[←Finset.card_image_of_injOn hInj];exact Finset.card_le_card hSub)
    exact hC.trans (abcCompress_fiber n s m hm X (spFloor (delta n) q.2))

theorem abcCompressGraph_projection (n:ℕ){s m y:ℤ}(hm:0 < m)(hs:s=1∨s= -1)
    (hy:1 ≤ delta n*(m*s*y:ℤ)∧delta n*(m*s*y:ℤ) ≤ 2)
    (A:Finset ℝ)(X:Finset ℤ)(G:Finset (ℝ×ℝ))
    (hG:G⊆A×ˢabcPhysical (delta n) X):
    let c:=delta n*(y:ℝ)
    let c':=delta n*(m*s*y:ℤ)
    let G':=G.image (fun p:ℝ×ℝ=>(p.1,abcCompressReal n s m p.2))
    spN (delta n) (G'.image (fun p=>p.1+c'*p.2)) ≤ 9*spN (delta n) (G.image (fun p=>p.1+c*p.2)):=by
  dsimp only
  let d:=delta n
  let c:=d*(y:ℝ)
  let c':=d*(m*s*y:ℤ)
  let G':=G.image (fun p:ℝ×ℝ=>(p.1,abcCompressReal n s m p.2))
  have hd:=delta_pos n
  have hmR:0 < (m:ℝ):=by exact_mod_cast hm
  have hc':0 ≤ c':=by linarith [hy.1]
  have hc2:c' ≤ 2:=hy.2
  let shift:ℝ:= -c'*(abcReflectShift s)/(m:ℝ)
  apply abc_near_translate_bound_two (a:=shift) hd
  intro z hz
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨_,hb⟩:=Finset.mem_product.mp (hG hq)
  obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hb
  refine ⟨q.1+c*q.2,Finset.mem_image_of_mem _ hq,?_⟩
  change |q.1+c'*abcCompressReal n s m q.2+shift-(q.1+c*q.2)| ≤ 2*d
  rw[←he,abcCompressReal_grid]
  have hSS:(s:ℝ)^2=1:=by rcases hs with rfl|rfl <;> norm_num
  have hce:c'=m*s*c:=by dsimp[c',c];push_cast;ring
  have heReal:q.1+c'*(d*(abcCompressIndex n s m x:ℝ))+shift-(q.1+c*(d*(x:ℝ)))=
      c'*(d*(abcCompressIndex n s m x:ℝ)-(s*(d*(x:ℝ))+abcReflectShift s)/(m:ℝ)):=by
    dsimp[shift]
    rw[hce]
    field_simp
    rcases hs with rfl|rfl <;> norm_num <;> ring
  rw[heReal,abs_mul,abs_of_nonneg hc']
  have HH:=mul_le_mul_of_nonneg_left (abcCompress_error n (x:=x) hm hs) hc'
  exact HH.trans (mul_le_mul_of_nonneg_right hc2 hd.le)
end
end R532.OS29
