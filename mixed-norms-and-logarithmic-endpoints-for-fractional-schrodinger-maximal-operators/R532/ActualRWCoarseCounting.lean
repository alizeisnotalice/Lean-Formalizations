module
public import R532.ActualRWCoarseIncidence

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- The actual finite coarse incidence density transfer, with the full
initial restricted incidence relation and arbitrary coarse tube subset.
The proof constructs the refined relation rather than assuming its
uniform multiplicities. This is the counting argument in RW23
Proposition 4.3 (coarse growth and coverage) before the geometric
rescaling of the specific tubes. -/
theorem rw_coarse_counting_refinement {P Q B C:Type*}
    [DecidableEq P][DecidableEq Q][DecidableEq B][DecidableEq C]
    (R:Finset (P×Q))(cp:P→B)(cq:Q→C)(M:ℕ)(hM:0<M)
    (hFine:∀p∈R.image Prod.fst,(R.filter (fun x=>x.1=p)).card=M):
    ∃R'⊆R,∃b t:ℕ,0<b∧0<t∧
      R.card≤(2*(Nat.log 2 R.card+1))^5*R'.card∧
      let k:P×Q→B×C:=fun x=>(cp x.1,cq x.2)
      let W:=R'.image k
      (∀W'⊆W,(R'.filter (fun x=>k x∈W')).card=b*W'.card)∧
      (∀p∈W.image Prod.fst,(W.filter (fun w=>w.1=p)).card=t)∧
      ∀p∈W.image Prod.fst,∀V:Finset C,∀a:ℝ,0≤a→
        (∀q∈R.image Prod.fst,((R.filter (fun x=>x.1=q∧cq x.2∈V)).card:ℝ)≤a*(M:ℝ))→
        ((W.filter (fun w=>w.1=p∧w.2∈V)).card:ℝ)≤
          ((2*(Nat.log 2 R.card+1):ℕ):ℝ)^5*a*(t:ℝ):=by
  obtain ⟨R',hR',P',hP',I,b,t,hI,hb,ht,hLoss,hPuni,hRpoint,hRest⟩:=
    rw_coarse_incidence_uniform R cp cq
  let k:P×Q→B×C:=fun x=>(cp x.1,cq x.2)
  let W:=R'.image k
  change (∀w∈W,(R'.filter (fun x=>k x=w)).card=b)∧
    (∀p∈W.image Prod.fst,(W.filter (fun w=>w.1=p)).card=t)∧
    ∀W'⊆W,(R'.filter (fun x=>k x∈W')).card=b*W'.card at hRest
  obtain ⟨hFiber,hDeg,hLift⟩:=hRest
  refine ⟨R',hR',b,t,hb,ht,hLoss,hLift,hDeg,?_⟩
  intro p hp V a ha hLocal
  let U:=W.image Prod.fst
  let D:=2*(Nat.log 2 R.card+1)
  have hPsub:U⊆P'.image cp:=by
    intro q hq
    obtain ⟨w,hw,he⟩:=Finset.mem_image.mp hq
    obtain ⟨x,hx,hxw⟩:=Finset.mem_image.mp hw
    have hxP:=hRpoint x hx
    exact Finset.mem_image.mpr ⟨x.1,hxP,by rw [←he,←hxw]⟩
  have hUpos:0<U.card:=Finset.card_pos.mpr ⟨p,hp⟩
  have hC_R:R.card=(R.image Prod.fst).card*M:=by
    rw [Finset.card_eq_sum_card_image Prod.fst R]
    exact Finset.sum_const_nat hFine
  have hC_P:P'.card=(P'.image cp).card*I:=by
    rw [Finset.card_eq_sum_card_image cp P']
    exact Finset.sum_const_nat hPuni
  have hC_W:W.card=U.card*t:=by
    rw [Finset.card_eq_sum_card_image Prod.fst W]
    exact Finset.sum_const_nat hDeg
  have hC_R':R'.card=W.card*b:=by
    rw [Finset.card_eq_sum_card_image k R']
    exact Finset.sum_const_nat hFiber
  have hPI:U.card*I≤(R.image Prod.fst).card:=
    (Nat.mul_le_mul_right I (Finset.card_le_card hPsub)).trans (hC_P ▸ Finset.card_le_card hP')
  have H:U.card*(I*M)≤U.card*(D^5*(b*t)):=by
    calc
      _=(U.card*I)*M:=by ring
      _≤_:=Nat.mul_le_mul_right M hPI
      _=R.card:=hC_R.symm
      _≤D^5*R'.card:=hLoss
      _=_:=by rw [hC_R',hC_W];ring
  have hIM:I*M≤D^5*(b*t):=(Nat.le_of_mul_le_mul_left H hUpos)
  let W':=W.filter (fun w=>w.1=p∧w.2∈V)
  let F:=P'.filter (fun q=>cp q=p)
  let Z:=R.filter (fun x=>x.1∈F∧cq x.2∈V)
  let R'' :=R'.filter (fun x=>k x∈W')
  have hSub:R''⊆Z:=by
    intro x hx
    obtain ⟨hxR,hxW⟩:=Finset.mem_filter.mp hx
    obtain ⟨hxW',hxP,hxV⟩:=Finset.mem_filter.mp hxW
    exact Finset.mem_filter.mpr ⟨hR' hxR,⟨Finset.mem_filter.mpr ⟨hRpoint x hxR,hxP⟩,hxV⟩⟩
  have hC_R'':R''.card=b*W'.card:=hLift W' (Finset.filter_subset _ _)
  have hZmap:(↑Z:Set (P×Q)).MapsTo Prod.fst F:=fun x hx=>(Finset.mem_filter.mp hx).2.1
  have hZF(q:P)(hq:q∈F):
      ((Z.filter (fun x=>x.1=q)).card:ℝ)≤a*(M:ℝ):=by
    have hS:Z.filter (fun x=>x.1=q)⊆R.filter (fun x=>x.1=q∧cq x.2∈V):=by
      intro x hx
      obtain ⟨hxZ,hxq⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxZ).1,⟨hxq,(Finset.mem_filter.mp hxZ).2.2⟩⟩
    exact (by exact_mod_cast Finset.card_le_card hS :
      ((Z.filter (fun x=>x.1=q)).card:ℝ)≤(R.filter (fun x=>x.1=q∧cq x.2∈V)).card).trans
      (hLocal q (hP' (Finset.mem_filter.mp hq).1))
  have hC_F:F.card=I:=hPuni p (hPsub hp)
  have hZ:(Z.card:ℝ)≤(I:ℝ)*a*M:=by
    rw [Finset.card_eq_sum_card_fiberwise hZmap,Nat.cast_sum]
    calc
      _≤∑ q∈F,a*(M:ℝ):=Finset.sum_le_sum hZF
      _=_:=by simp [hC_F,mul_assoc]
  have hCount:(b:ℝ)*(W'.card:ℝ)≤(D:ℝ)^5*a*((b:ℝ)*t):=by
    have hR'' :(R''.card:ℝ)≤(Z.card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    rw [hC_R'',Nat.cast_mul] at hR''
    have H':(I:ℝ)*M≤(D:ℝ)^5*((b:ℝ)*t):=by exact_mod_cast hIM
    exact hR''.trans (hZ.trans (by
      have hMul:=mul_le_mul_of_nonneg_right H' ha
      nlinarith only [hMul]))
  change (W'.card:ℝ)≤(D:ℝ)^5*a*(t:ℝ)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : 0<(b:ℝ))
  nlinarith only [hCount]

end
end R532
