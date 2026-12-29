module
public import R532.ActualABCWeakTheorem

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1200000
variable {G:Type*}[AddCommGroup G]

def abcSymFiber (A:Finset G)(z:G):Finset G:=A.filter (fun a=>a+z∈A)
def abcSym (A:Finset G)(τ:ℝ):Finset G:=(A-A).filter (fun z=>τ*A.card≤((abcSymFiber A z).card:ℝ))

theorem abcSymFiber_le (A:Finset G)(z:G):(abcSymFiber A z).card≤A.card:=Finset.card_filter_le _ _

theorem abcSymFiber_diff (A:Finset G)(z:G):
    ((A×ˢA).filter (fun p=>p.1-p.2=z)).card=(abcSymFiber A z).card:=by
  let F:=(A×ˢA).filter (fun p=>p.1-p.2=z)
  have hImg:F.image Prod.snd=abcSymFiber A z:=by
    ext a; constructor
    · intro ha
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨hp,he⟩:=Finset.mem_filter.mp hp
      obtain ⟨h1,h2⟩:=Finset.mem_product.mp hp
      refine Finset.mem_filter.mpr ⟨h2,?_⟩
      rwa [show p.2+z=p.1 by rw[←he];abel]
    · intro ha
      obtain ⟨ha,haz⟩:=Finset.mem_filter.mp ha
      exact Finset.mem_image.mpr ⟨(a+z,a),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haz,ha⟩,by change a+z-a=z;abel⟩,rfl⟩
  have hInj:Set.InjOn Prod.snd (↑F:Set (G×G)):=by
    intro p hp q hq he
    have hp':p.1-p.2=z:=(Finset.mem_filter.mp hp).2
    have hq':q.1-q.2=z:=(Finset.mem_filter.mp hq).2
    exact Prod.ext (sub_left_inj.mp (by rw [he] at hp';exact hp'.trans hq'.symm)) he
  rw[←hImg,Finset.card_image_of_injOn hInj]

theorem abcSymFiber_sum (A:Finset G):
    ∑z∈A-A,((abcSymFiber A z).card:ℝ)=(A.card:ℝ)^2:=by
  have he:(A×ˢA).image (fun p=>p.1-p.2)=A-A:=by
    ext z;constructor
    · intro hz;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
      exact Finset.mem_sub.mpr ⟨_,(Finset.mem_product.mp hp).1,_,(Finset.mem_product.mp hp).2,rfl⟩
    · intro hz;obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hz
      exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have H:=Finset.card_eq_sum_card_image (fun p:G×G=>p.1-p.2) (A×ˢA)
  rw [he,Finset.card_product] at H
  simp_rw [abcSymFiber_diff] at H
  exact_mod_cast (show ∑z∈A-A,(abcSymFiber A z).card=A.card^2 by rw [pow_two,←H])

theorem abcSym_card (A:Finset G)(hA:A.Nonempty){τ:ℝ}(hτ:0<τ):
    (abcSym A τ).card≤(A.card:ℝ)/τ:=by
  have ha:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have H:τ*(A.card:ℝ)*(abcSym A τ).card≤(A.card:ℝ)^2:=by
    calc
      _=∑z∈abcSym A τ,τ*(A.card:ℝ):=by simp [nsmul_eq_mul,mul_comm]
      _≤∑z∈abcSym A τ,((abcSymFiber A z).card:ℝ):=Finset.sum_le_sum (fun z hz=>(Finset.mem_filter.mp hz).2)
      _≤∑z∈A-A,((abcSymFiber A z).card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)
      _=_:=abcSymFiber_sum A
  apply (le_div_iff₀ hτ).2
  apply le_of_mul_le_mul_right _ ha
  nlinarith only [H]

theorem abcSym_mem_of_fiber (A:Finset G)(hA:A.Nonempty){τ:ℝ}(hτ:0<τ)(z:G)
    (h:τ*A.card≤((abcSymFiber A z).card:ℝ)):z∈abcSym A τ:=by
  have ha:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hf:0<((abcSymFiber A z).card:ℝ):=(mul_pos hτ ha).trans_le h
  obtain ⟨a,ha'⟩:=Finset.card_pos.mp (by exact_mod_cast hf)
  have ha0:a∈A:=(Finset.mem_filter.mp ha').1
  have haz:a+z∈A:=(Finset.mem_filter.mp ha').2
  exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨a+z,haz,a,ha0,by abel⟩,h⟩

/-- A true dense symmetry-difference graph between arbitrary actual
symmetry shifts. This is the self-improvement seed in asymmetric BSG. -/
theorem abcSym_difference_graph (A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hτ1:τ≤1)(hBsym:B⊆abcSym A τ):
    ∃E⊆B×ˢB,(τ^2/2)*(B.card:ℝ)^2≤(E.card:ℝ) ∧
      ∀p∈E,p.1-p.2∈abcSym A (τ^2/2):=by
  let H(a:G)(b:G):=a+b∈A
  let E:Finset (G×G):=(B×ˢB).filter (fun p=>(τ^2/2)*(A.card:ℝ)≤((bsgCommonA A H p.1 p.2).card:ℝ))
  have ha:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hSum:τ*(A.card:ℝ)*B.card≤bsgEdgeCount A B H:=by
    have hF:∀b∈B,τ*(A.card:ℝ)≤((bsgNbrA A H b).card:ℝ):=by
      intro b hb
      have he: bsgNbrA A H b=abcSymFiber A b:=by ext z;simp only [bsgNbrA,abcSymFiber,Finset.mem_filter,H]
      rw [he]
      exact (Finset.mem_filter.mp (hBsym hb)).2
    have hh:=Finset.sum_le_sum hF
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    have hEq:∑b∈B,((bsgNbrA A H b).card:ℝ)=bsgEdgeCount A B H:=by
      simp only [bsgNbrA,bsgEdgeCount,bsgNbrB,bsgCard_filter_real,H]
      exact Finset.sum_comm
    rw[hEq] at hh
    linarith only [hh]
  have hCS:(bsgEdgeCount A B H)^2≤(A.card:ℝ)*∑p∈B×ˢB,((bsgCommonA A H p.1 p.2).card:ℝ):=by
    rw[bsgCommon_sum,bsgEdgeCount]
    exact sq_sum_le_card_mul_sum_sq
  have hLow:τ^2*(A.card:ℝ)*(B.card:ℝ)^2≤∑p∈B×ˢB,((bsgCommonA A H p.1 p.2).card:ℝ):=by
    have hh:=pow_le_pow_left₀ (by positivity : 0≤τ*(A.card:ℝ)*B.card) hSum 2
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [hh,hCS]
  have hUp:∑p∈B×ˢB,((bsgCommonA A H p.1 p.2).card:ℝ)≤(A.card:ℝ)*E.card+(τ^2/2)*(A.card:ℝ)*(B.card:ℝ)^2:=by
    have hEach:∀p∈B×ˢB,((bsgCommonA A H p.1 p.2).card:ℝ)≤
        (if p∈E then (A.card:ℝ) else 0)+(τ^2/2)*(A.card:ℝ):=by
      intro p hp
      by_cases he:p∈E
      · rw[if_pos he]
        have Hsub:bsgCommonA A H p.1 p.2⊆A:=by intro z hz;simp only [bsgCommonA,Finset.mem_filter] at hz;exact hz.1
        have H':((bsgCommonA A H p.1 p.2).card:ℝ)≤A.card:=by exact_mod_cast Finset.card_le_card Hsub
        linarith only [H',show 0≤(τ^2/2)*(A.card:ℝ) by positivity]
      · rw[if_neg he,zero_add]
        exact (lt_of_not_ge (fun h=>he (Finset.mem_filter.mpr ⟨hp,h⟩))).le
    refine (Finset.sum_le_sum hEach).trans_eq ?_
    rw [Finset.sum_add_distrib,←Finset.sum_filter,show (B×ˢB).filter (fun p=>p∈E)=E by
      ext p;exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩]
    simp [nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
    ring
  refine ⟨E,Finset.filter_subset _ _,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ha
    linarith only [hUp,hLow]
  · intro p hp
    have hgood:τ^2/2*(A.card:ℝ)≤((bsgCommonA A H p.1 p.2).card:ℝ):=(Finset.mem_filter.mp hp).2
    let f:G→G:=fun a=>a+p.2
    have hMap: (bsgCommonA A H p.1 p.2).image f⊆abcSymFiber A (p.1-p.2):=by
      intro a ha
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
      have hz':z∈A∧z+p.1∈A∧z+p.2∈A:=by simpa only [bsgCommonA,Finset.mem_filter,H] using hz
      refine Finset.mem_filter.mpr ⟨hz'.2.2,?_⟩
      rw[show f z+(p.1-p.2)=z+p.1 by dsimp[f];abel]
      exact hz'.2.1
    have hi:Function.Injective f:=fun a b h=>add_right_cancel h
    have hC:=Finset.card_le_card hMap
    rw [Finset.card_image_of_injective _ hi] at hC
    exact abcSym_mem_of_fiber A hA (by positivity) _ (hgood.trans (by exact_mod_cast hC))

end
end R532
