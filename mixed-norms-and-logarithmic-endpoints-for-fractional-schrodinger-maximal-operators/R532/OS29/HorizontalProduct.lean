module
public import R532.OS29.RowFamily

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2700000

def realGridBox (n:ℕ)(K:ℤ)(X:Finset ℝ):Prop:=
    ∀x∈X,∃j:ℤ,0≤j∧j<K*gridBase n∧x=delta n*(j:ℝ)

theorem lineNC_enlarge {d s A B:ℝ}(hd:0<d)(hAB:A≤B){X:Finset ℝ}(hNC:lineNC d s A X):
    lineNC d s B X:=by
  intro u r hr
  exact (hNC u r hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans_le hr).le _)) (by positivity))

/-- From the genuine good-direction property of a coarse square and
its actual rich fine points, construct a horizontal product row. -/
theorem actual_horizontal_product (n J:ℕ){s A C m M E:ℝ}
    (hs:0≤s)(hA:1≤A)(hC:0≤C)(hm:0<m)(hM:0<M)(hE:0≤E)
    (hSmall:C*delta n≤1/2)(hJ:C+3≤J)(hJbox:(J:ℤ)≤gridBase n)
    (P:Finset GridPoint)(Q:GridPoint)(hP0:P.Nonempty)
    (hPQ:∀p∈P,coarseLabel n p=Q)(hPbox:∀p∈P,inBox (2*n) p)
    (T₀:TubeLabel)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta (2*n)) s A (rows p))
    (hInj:∀p∈P,Set.InjOn (gridX (delta (2*n))) (rows p))
    (hMrow:∀p∈P,(rows p).card≤M)
    (hshape:∀p∈P,∀T∈rows p,incidence (delta (2*n)) C p T)
    (hRich:∀p∈P,m≤(((rows p).filter fun T=>coarseLabel n T=T₀).card:ℝ))
    (hEnergy:directionEnergy (delta n) s (P.image (localLabel n)) T₀≤E*(P.card:ℝ)^2):
    ∃X:Finset ℝ,realGridBox n 4 X ∧
      (delta n)^(-s)/(2*max 1 (4*E*4^s))≤X.card ∧ (X.card:ℝ)≤(delta n)^(-s) ∧
      lineNC (delta n) s (4*max 1 (4*E*4^s)) X ∧
      ∀x∈X,∃R⊆rowExpansion n J (U.filter fun T=>coarseLabel n T=T₀),
        m≤(R.card:ℝ)∧(R.card:ℝ)≤A*(delta n)^s*M∧
        slopeNC (delta n) s (A*(delta n)^s*M/m) R∧
        ∀T∈R,|T.1|≤gridBase n∧|T.2|≤6*gridBase n∧
          |gridX (delta n) T*gridY (delta n) Q+gridY (delta n) T-x|≤2*delta n:=by
  let D:=delta n
  let L:=P.image (localLabel n)
  let a:=gridX D T₀
  let c:=chartOffset n T₀ Q
  let f:=chartRoundedLocal n T₀ Q
  have hLcard:L.card=P.card:=Finset.card_image_of_injOn (fun p hp q hq he=>localLabel_injective ((hPQ p hp).trans (hPQ q hq).symm) he)
  have hPp:0<(P.card:ℝ):=by exact_mod_cast hP0.card_pos
  have hL0:L.Nonempty:=hP0.image _
  have hEnergy':∑p∈L,∑q∈L,positiveWeight D s (projectedDist D a p q)≤(E*P.card)*L.card:=by
    rw [hLcard]
    exact hEnergy.trans_eq (by ring)
  obtain ⟨S,hSL,hSl,hSu,hSNC⟩:=project_energy_thin (delta_pos n) (delta_le_one n) hs
    (show 0≤E*P.card by positivity) L hL0 a f (fun p hp=>chartRoundedLocal_error n T₀ Q p) hEnergy'
  have hcst:4*(E*P.card)*4^s/L.card=4*E*4^s:=by rw [hLcard]; field_simp
  rw [hcst] at hSl hSNC
  let X:=S.image (fun x=>x+c)
  have hXcard:X.card=S.card:=Finset.card_image_of_injOn (fun _ _ _ _ h=>add_right_cancel h)
  have hRepr:∀x∈X,∃p∈P,gridX D (rowPoint n T₀ p)=x:=by
    intro x hx
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨l,hl,he⟩:=Finset.mem_image.mp (hSL hu)
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hl
    refine ⟨p,hp,?_⟩
    have hh:=chartRoundedLocal_actual n T₀ (hPQ p hp)
    dsimp [f] at he
    rw [he] at hh
    exact hh.symm
  refine ⟨X,?_,by simpa [hXcard] using hSl,by simpa [hXcard] using hSu,
    lineNC_translate S hSNC c,?_⟩
  · intro x hx
    obtain ⟨p,hp,hx'⟩:=hRepr x hx
    have hr: (rowPoint n T₀ p).1=shearXIndex n T₀ p:=rfl
    have hh:0<(((rows p).filter fun T=>coarseLabel n T=T₀).card:ℝ):=hm.trans_le (hRich p hp)
    obtain ⟨T,hT⟩:=Finset.card_pos.mp (by exact_mod_cast hh)
    obtain ⟨hT',hct⟩:=Finset.mem_filter.mp hT
    have hbox:=rawRow_bounds n hC hSmall hct (hPbox p hp) (hshape p hp T hT')
    exact ⟨shearXIndex n T₀ p,hbox.1,hbox.2.1,hx'.symm⟩
  · intro x hx
    obtain ⟨p,hp,hx'⟩:=hRepr x hx
    obtain ⟨R,hRsub,hRl,hRu,hRnc,hRbox⟩:=actual_row_family n J hs hA hC hSmall hm hM hJ hJbox
      p (hPbox p hp) T₀ U (rows p) (hsub p hp) (hNC p hp) (hInj p hp) (hMrow p hp) (hshape p hp) (hRich p hp)
    refine ⟨R,hRsub,hRl,hRu,hRnc,?_⟩
    intro T hT
    obtain ⟨ha,hb,hc⟩:=hRbox T hT
    refine ⟨ha,hb,?_⟩
    have he:gridY D (rowPoint n T₀ p)=gridY D Q:=by
      unfold gridY rowPoint
      rw [hPQ p hp]
    unfold incidence at hc
    rwa [he,hx'] at hc

end
end R532.OS29
