module
public import R532.OS29.A1Product

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2600000

def gridIndex (n:ℕ)(x:ℝ):ℕ:=⌊x/delta n⌋.toNat

def natGridNC (d s K:ℝ)(P:Finset ℕ):Prop:=
    ∀r≥d,∀x∈P,((P.filter (fun y:ℕ=>|d*(x:ℝ)-d*(y:ℝ)|≤r)).card:ℝ)≤K*r^s*P.card

def tubeGridNC (d s K:ℝ)(P:Finset TubeLabel):Prop:=
    ∀r≥d,∀p∈P,((P.filter (fun q=>gridDist d p q≤r)).card:ℝ)≤K*r^s*P.card

theorem gridIndex_coord {n:ℕ}{x:ℝ}{j:ℤ}(hj:0≤j)(hx:x=delta n*(j:ℝ)):
    gridIndex n x=j.toNat∧delta n*(gridIndex n x:ℝ)=x:=by
  have h: x/delta n=(j:ℝ):=by rw [hx]; field_simp [ne_of_gt (delta_pos n)]
  have he:gridIndex n x=j.toNat:=by unfold gridIndex; rw [h,Int.floor_intCast]
  refine ⟨he,?_⟩
  rw [he,hx]
  have hcast:((j.toNat:ℕ):ℝ)=(j:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hj
  rw [hcast]

theorem gridIndex_mem_range {n:ℕ}{k:ℕ}{S:Finset ℝ}(hS:realGridBox n (k:ℤ) S):
    S.image (gridIndex n)⊆Finset.range (k*2^n):=by
  intro j hj
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hj
  obtain ⟨i,hi,hi',he⟩:=hS x hx
  rw [(gridIndex_coord hi he).1]
  apply Finset.mem_range.mpr
  have h:(i.toNat:ℤ)<((k*2^n:ℕ):ℤ):=by rw [Int.toNat_of_nonneg hi]; simpa [gridBase] using hi'
  exact_mod_cast h

theorem gridIndex_inj {n:ℕ}{k:ℤ}{S:Finset ℝ}(hS:realGridBox n k S):
    Set.InjOn (gridIndex n) S:=by
  intro x hx y hy he
  obtain ⟨i,hi,hi',hxi⟩:=hS x hx
  obtain ⟨j,hj,hj',hyj⟩:=hS y hy
  have hx':= (gridIndex_coord hi hxi).2
  have hy':= (gridIndex_coord hj hyj).2
  rw [he,hy'] at hx'; exact hx'.symm

theorem gridIndex_image_coord {n:ℕ}{k:ℤ}{S:Finset ℝ}(hS:realGridBox n k S)
    {i:ℕ}(hi:i∈S.image (gridIndex n)):delta n*(i:ℝ)∈S:=by
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hi
  obtain ⟨j,hj,hj',h⟩:=hS x hx
  rw [(gridIndex_coord hj h).2]; exact hx

theorem gridIndex_NC {n:ℕ}{s K:ℝ}{k:ℤ}{S:Finset ℝ}
    (hS:realGridBox n k S)(hNC:lineNC (delta n) s K S):
    natGridNC (delta n) s K (S.image (gridIndex n)):=by
  intro r hr i hi
  let d:=delta n
  have hf:=gridIndex_inj hS
  have hCoord:∀x∈S,d*(gridIndex n x:ℝ)=x:=by
    intro x hx; obtain ⟨j,hj,_,he⟩:=hS x hx
    exact (gridIndex_coord hj he).2
  have hEq:(S.image (gridIndex n)).filter (fun j:ℕ=>|d*(i:ℝ)-d*(j:ℝ)|≤r)=
      (S.filter (fun x=>|x-d*(i:ℝ)|≤r)).image (gridIndex n):=by
    ext y; simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      rw [hCoord x hx,abs_sub_comm] at h
      exact ⟨x,⟨hx,h⟩,rfl⟩
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      refine ⟨⟨x,hx,rfl⟩,?_⟩
      rw [hCoord x hx,abs_sub_comm]; exact h
  change (((S.image (gridIndex n)).filter fun j:ℕ=>|d*(i:ℝ)-d*(j:ℝ)|≤r).card:ℝ)≤K*r^s*(S.image (gridIndex n)).card
  rw [hEq,Finset.card_image_of_injOn hf,Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  exact hNC _ _ hr

theorem slopeNC_to_tubeGridNC {d s K:ℝ}{S:Finset TubeLabel}(h:slopeNC d s K S):
    tubeGridNC d s K S:=by
  intro r hr p hp
  have hsub:S.filter (fun q=>gridDist d p q≤r)⊆S.filter (fun q=>|gridX d q-gridX d p|≤r):=by
    intro q hq
    obtain ⟨hq',hr'⟩:=Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hq',?_⟩
    rw [abs_sub_comm (gridX d q) (gridX d p)]
    exact (le_max_left _ _).trans hr'
  exact (by exact_mod_cast Finset.card_le_card hsub : ((S.filter fun q=>gridDist d p q≤r).card:ℝ)≤_).trans (h _ _ hr)

structure NatProductConfig (n:ℕ)(s τ K:ℝ) where
  Y : Finset ℕ
  X : ℕ→Finset ℕ
  R : ℕ→ℕ→Finset TubeLabel
  Y_box : Y⊆Finset.range (2^n)
  Y_pos : (delta n)^(-τ)/K≤Y.card
  Y_nc : natGridNC (delta n) τ K Y
  X_box : ∀y∈Y,X y⊆Finset.range (4*2^n)
  X_pos : ∀y∈Y,(delta n)^(-s)/K≤(X y).card
  X_upper : ∀y∈Y,((X y).card:ℝ)≤K*(delta n)^(-s)
  X_nc : ∀y∈Y,natGridNC (delta n) s K (X y)
  R_pos : ∀y∈Y,∀x∈X y,(delta n)^(-s)/K≤(R y x).card
  R_upper : ∀y∈Y,∀x∈X y,((R y x).card:ℝ)≤K*(delta n)^(-s)
  R_nc : ∀y∈Y,∀x∈X y,tubeGridNC (delta n) s K (R y x)
  R_box : ∀y∈Y,∀x∈X y,∀T∈R y x,|T.1|≤gridBase n∧|T.2|≤6*gridBase n
  R_residual : ∀y∈Y,∀x∈X y,∀T∈R y x,
    |gridX (delta n) T*(delta n*(y:ℝ))+gridY (delta n) T-delta n*(x:ℝ)|≤2*delta n

def NatProductConfig.tubes {n:ℕ}{s τ K:ℝ}(D:NatProductConfig n s τ K):Finset TubeLabel:=
    D.Y.biUnion fun y=>(D.X y).biUnion (D.R y)

theorem realProduct_to_nat {n:ℕ}{s τ K:ℝ}(D:RealProductConfig n s τ K):
    ∃N:NatProductConfig n s τ K,N.tubes⊆D.tubes:=by
  let Y:=D.Y.image (gridIndex n)
  let X:=fun y:ℕ=>(D.X (delta n*(y:ℝ))).image (gridIndex n)
  let R:=fun y x:ℕ=>D.R (delta n*(y:ℝ)) (delta n*(x:ℝ))
  have hY:∀y∈Y,delta n*(y:ℝ)∈D.Y:=fun y hy=>gridIndex_image_coord D.Y_box hy
  have hX:∀y∈Y,∀x∈X y,delta n*(x:ℝ)∈D.X (delta n*(y:ℝ)):=
    fun y hy x hx=>gridIndex_image_coord (D.X_box _ (hY y hy)) hx
  have hYcard:Y.card=D.Y.card:=Finset.card_image_of_injOn (gridIndex_inj D.Y_box)
  have hXcard:∀y∈Y,(X y).card=(D.X (delta n*(y:ℝ))).card:=fun y hy=>Finset.card_image_of_injOn
    (gridIndex_inj (D.X_box _ (hY y hy)))
  let N:NatProductConfig n s τ K :=
    { Y:=Y,X:=X,R:=R,
      Y_box:=by simpa using gridIndex_mem_range (k:=1) D.Y_box,
      Y_pos:=by rw [hYcard]; exact D.Y_pos,
      Y_nc:=gridIndex_NC D.Y_box D.Y_nc,
      X_box:=fun y hy=>gridIndex_mem_range (k:=4) (D.X_box _ (hY y hy)),
      X_pos:=fun y hy=>by rw [hXcard y hy]; exact D.X_pos _ (hY y hy),
      X_upper:=fun y hy=>by rw [hXcard y hy]; exact D.X_upper _ (hY y hy),
      X_nc:=fun y hy=>gridIndex_NC (D.X_box _ (hY y hy)) (D.X_nc _ (hY y hy)),
      R_pos:=fun y hy x hx=>D.R_pos _ (hY y hy) _ (hX y hy x hx),
      R_upper:=fun y hy x hx=>D.R_upper _ (hY y hy) _ (hX y hy x hx),
      R_nc:=fun y hy x hx=>slopeNC_to_tubeGridNC (D.R_nc _ (hY y hy) _ (hX y hy x hx)),
      R_box:=fun y hy x hx T hT=>D.R_box _ (hY y hy) _ (hX y hy x hx) T hT,
      R_residual:=fun y hy x hx T hT=>D.R_residual _ (hY y hy) _ (hX y hy x hx) T hT }
  refine ⟨N,?_⟩
  intro T hT
  obtain ⟨y,hy,hT'⟩:=Finset.mem_biUnion.mp hT
  obtain ⟨x,hx,hT''⟩:=Finset.mem_biUnion.mp hT'
  exact Finset.mem_biUnion.mpr ⟨delta n*(y:ℝ),hY y hy,Finset.mem_biUnion.mpr ⟨delta n*(x:ℝ),hX y hy x hx,hT''⟩⟩

end
end R532.OS29
