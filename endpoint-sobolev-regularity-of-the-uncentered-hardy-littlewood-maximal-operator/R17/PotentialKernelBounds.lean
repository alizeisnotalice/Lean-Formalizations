module

public import R17.PrefixGlobalReceiver
public import R17.MarkovGradient
public import R17.MovingBall
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import R17.AverageDerivative

/-! ## R17.GridReceiverSup -/

@[expose] public section

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

/-- Literal receiver cube of the source, measured in coordinate norm. -/
def receiverCube (s:ℝ) (q:LatticeIndex d M):Set (X d):=
  {x|∀i,|x i-gridCenter s q.1 i|≤24*s}

def gridGoodPoint (s:ℕ→ℝ) (z₀:LatticeIndex d M) (N:ℕ) (x:X d):Prop:=
  ∀l≤ N,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x

lemma gridGoodPoint_ae (s:ℕ→ℝ) (hs:∀k,0< s k) (z₀:LatticeIndex d M) (N:ℕ):
    ∀ᵐx∂(volume:Measure (X d)),gridGoodPoint s z₀ N x:=by
  have H:∀ᵐx∂(volume:Measure (X d)),∀l:ℕ,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x:=
    ae_all_iff.mpr (fun l=>paddedHat_differentiable_ae (hs l) z₀)
  filter_upwards [H] with x hx
  exact fun l _ z=>hx l z

def gridExpectedCost (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (j:ℕ) (x:X d):ℝ:=
  ∑i,marginals (fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x) u j i*
    gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i

lemma gridExpectedCost_nonneg (s:ℕ→ℝ) (hs:∀k,0< s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤ u i) (j:ℕ) (x:X d):
    0≤ gridExpectedCost s τ z₀ lab Θ ν u j x:=by
  unfold gridExpectedCost
  exact sum_nonneg (fun i _=>mul_nonneg
    (marginals_nonneg _ u hu (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l x) j i)
    (gridMixedCost_nonneg (hs j) z₀ lab _ _ j x i))

lemma gridExpectedCost_cap (s:ℕ→ℝ) (hs:∀k,0< s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (j:ℕ) (x:X d)
    (hx:∀i,|x i|< s j*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat (s j) z₀ z) x):
    gridExpectedCost s τ z₀ lab Θ ν u j x≤ rowCap d:=by
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  have hP:∀l,RowStochastic (P l):=fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have H:∀i,gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i≤ rowCap d:=
    gridMixedCost_cap (hs j) hτ z₀ lab _ _ _ hx hd
  change (∑i,marginals P u j i*gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i)≤_
  refine (sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (H i) (marginals_nonneg P u hu hP j i))).trans_eq ?_
  rw [←sum_mul,marginals_mass _ _ hP j,hum,one_mul]

/-- Supremum of actual costs on differentiability-good points in the
literal receiver cube. Capping outside the padded interior is harmless
there, and makes the sup globally finite even at zero-mass boundary cells. -/
def gridReceiverSup (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ):ℝ:=
    sSup (insert 0 ((fun x=>min (rowCap d) (gridExpectedCost s τ z₀ lab Θ ν u j x)) ''
      (receiverCube (s k) q ∩ {x|gridGoodPoint s z₀ N x})))

lemma gridReceiverSup_bound (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ) {B:ℝ} (hB:0≤ B)
    (h:∀x∈receiverCube (s k) q,gridGoodPoint s z₀ N x→ gridExpectedCost s τ z₀ lab Θ ν u j x≤ B):
    gridReceiverSup s τ z₀ lab Θ ν u N k q j≤ B:=by
  unfold gridReceiverSup
  apply csSup_le (insert_nonempty _ _)
  intro v hv
  rcases mem_insert_iff.mp hv with rfl|h'
  · exact hB
  · obtain ⟨x,hx,rfl⟩:=h'
    exact (min_le_right _ _).trans (h x hx.1 hx.2)

lemma gridReceiverSup_ge (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ) {x:X d}
    (hx:x∈receiverCube (s k) q) (hd:gridGoodPoint s z₀ N x)
    (hcap:gridExpectedCost s τ z₀ lab Θ ν u j x≤ rowCap d):
    gridExpectedCost s τ z₀ lab Θ ν u j x≤ gridReceiverSup s τ z₀ lab Θ ν u N k q j:=by
  unfold gridReceiverSup
  apply le_csSup
  · refine ⟨rowCap d,?_⟩
    intro t ht
    rcases mem_insert_iff.mp ht with rfl|ht
    · unfold rowCap;positivity
    · obtain ⟨x,hx,rfl⟩:=ht
      exact min_le_left _ _
  · apply Set.mem_insert_of_mem
    exact ⟨x,⟨hx,hd⟩,min_eq_right hcap⟩

def spatialReceiverCharge (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M):ℝ:=
  pastDecay (gridReceiverSup s τ z₀ lab Θ ν u N k q) (k+1)

/-- Every actual positive terminal path pays the source double-weight
spatial receiver sup via the geometric pre-birth budget. Constants are
uniform in number of levels, number of grid cells and birth time. -/
theorem path_spatialReceiverCharge {N m:ℕ} (hm:m≤ N)
    (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d) (hθ:∀k q,‖θ k q‖=1)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    (hyin:∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s k*(M:ℝ))
    (hxin:∀k (hk:k≤ N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤ k,∀i,|x i|< s l*(M:ℝ)):
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    let K:=C+rowCap d*C
    (∑k∈Finset.Icc m N,spatialReceiverCharge s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩))≤
      K*(52+4*(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+8*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k):=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
  let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  let c:=fun k=>∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k)
  have hC:0≤ C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤ K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hQ:∀k,RowStochastic (Q k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have hc0:∀k,0≤ c k:=fun k=>sum_nonneg (fun i _=>mul_nonneg
    (marginals_nonneg Q u hu hQ k i) (add_nonneg (gridMixedRate_nonneg _ _ _ _ _ _ _ _) (spatialDefect_nonneg _ _ _)))
  have hc5:∀k,c k≤5:=by
    intro k
    unfold c
    calc
      _≤∑i,marginals Q u k i*5:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (by linarith [gridMixedRate_le_one (s:=s k) hτ z₀ lab (Θ k) k y i,spatialDefect_le_four (a k) (θ k) (hθ k) (p ⟨min k N,by omega⟩)])
        (marginals_nonneg Q u hu hQ k i)
      _=5:=by rw [←sum_mul,marginals_mass _ _ hQ,hum,one_mul]
  have Hlocal:∀k≤ N,spatialReceiverCharge s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩)≤
    K*pastDecay (fun j=>pastDecay c (j+1)) (k+1):=by
    intro k hk
    unfold spatialReceiverCharge
    rw [pastDecay_sum_formula,pastDecay_sum_formula,mul_sum]
    apply sum_le_sum
    intro j hj
    have hjk:j≤ k:=by have H:=mem_range.mp hj;omega
    have he:(p ⟨min k N,by omega⟩)=p ⟨k,by omega⟩:=by congr 1;apply Fin.ext;exact min_eq_left hk
    have Hsup:gridReceiverSup s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩) j≤ K*pastDecay c (j+1):=by
      apply gridReceiverSup_bound _ _ _ _ _ _ _ _ _ _ _ (mul_nonneg hK (pastDecay_nonneg c hc0 _))
      intro x hx hd
      rw [he] at hx
      exact pathNeighborhood_cost s hs hhalf hτ z₀ lab a θ ν u hu p hp hk x hx
        (hxin k hk x hx) (fun l hl=>hyin l (hl.trans hk)) (fun l hl=>hd l (hl.trans hk)) hjk
    have H:=mul_le_mul_of_nonneg_left Hsup (show 0≤(1/2:ℝ)^(k-j) by positivity)
    convert H using 1 <;> ring
  change _≤ K*_
  refine (sum_le_sum (fun k hk=>Hlocal k (Finset.mem_Icc.mp hk).2)).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK
  have H:=double_pastDecay_suffix c hc0 (by norm_num:0≤(5:ℝ)) hc5 m (N+1-m)
  have heq:Finset.Icc m N=Finset.Ico m (N+1):=by ext k;simp only [Finset.mem_Icc,Finset.mem_Ico];omega
  rw [←sum_Ico_eq_sum_range (fun k=>pastDecay (fun j=>pastDecay c (j+1)) (k+1)) m (N+1),
      ←sum_Ico_eq_sum_range c m (N+1),←heq] at H
  have HR:=actualTerminalPath_rates hm s hs hhalf hτ z₀ lab a θ ν hν u hu hum p hp hyin
  change (∑k∈Finset.Icc m N,c k)≤3+(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+2*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k at HR
  change _≤52+4*(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+8*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k
  linarith only [H,HR]

end
end R17

end

/-! ## R17.GlobalAngularCharge -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

lemma adjacent_mass_telescope (A:ℕ→ℝ) (L:ℕ) :
    ∀N,(∑k∈range N,(A (k+L)-A (k+L+1)))=A L-A (N+L) := by
  intro N
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,ih]
    rw [show N+1+L=N+L+1 by omega]
    ring

/-- Sliding defect cost for any finite range at gap L. The sequence
can be extended to coarser grids; there is no artificial initial-level
exception, and the cost is at most L times the total mass bound. -/
lemma sliding_mass_defect_bound (A:ℕ→ℝ) {V:ℝ} (h0:∀k,0≤ A k) (hV:∀k,A k≤ V) (N:ℕ):
    ∀L,(∑k∈range N,(A k-A (k+L)))≤(L:ℝ)*V := by
  intro L
  induction L with
  | zero=>simp
  | succ L ih =>
    have he:∀k,A k-A (k+(L+1))=(A k-A (k+L))+(A (k+L)-A (k+L+1)):=by
      intro k
      rw [show k+(L+1)=k+L+1 by omega]
      ring
    simp_rw [he]
    rw [sum_add_distrib,adjacent_mass_telescope,Nat.cast_succ]
    linarith [h0 (N+L),hV L,ih]

/-- Full global source spatial-angular defect budget for the actual
finite Euclidean grid, with genuine Bochner moments and local max-mass
choices at every level. All coarser grids used for the eleven-level
comparison are legitimate extensions of the same padded box. -/
theorem actual_global_angular_charge {v:X d→X d} (hv:Integrable v volume)
    (e:X d) (he:‖e‖=1) {s₀:ℝ} (hs:0< s₀) {M:ℕ} (hM:0< M)
    (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (N:ℕ):
    (∑k∈range N,∑q:LatticeIndex d M,gridMass (physicalScale s₀ k) q.1 v*
      gridAngularDefect e s₀ M k v q)≤
      (8*(2048^d:ℝ)/(1/3)^d)*11*(∫y,‖v y‖ ∂volume) := by
  let A:=fun k=>totalGridMass s₀ M k v
  let V:=∫y,‖v y‖ ∂volume
  have h0:∀k,0≤ A k:=fun k=>totalGridMass_nonneg _ _ _ _
  have hV:∀k,A k≤ V:=fun k=>gridMass_sum_le hv (physicalScale_pos hs k) M
  refine (sum_le_sum (fun k _=>gridAngularDefect_paid hv e he hs hM hbox k)).trans ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sliding_mass_defect_bound A h0 hV N 11) (by positivity)

end
end R17

end

/-! ## R17.GlobalGridReceiver -/

@[expose] public section

namespace R17
open Finset Real MeasureTheory Metric
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma prefixCoeff_congr_before {J:Type*} [Fintype J] [DecidableEq J]
    (w w':ℕ→J→J→ℝ) (N:ℕ) (h:∀k< N,∀p q,w k p q=w' k p q):
    ∀k≤ N,∀p:Fin (k+1)→J,prefixCoeff w k p=prefixCoeff w' k p:=by
  intro k
  induction k with
  | zero=>intro _ p;rfl
  | succ k ih=>
    intro hk p
    rw [prefixCoeff,prefixCoeff,ih (by omega),h k (by omega)]

lemma terminal_ancestor_label {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (f:ℕ→LatticeIndex d M→ℝ) {k:ℕ} (hk:k≤ N):
    ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) (prefixAt le_rfl p)=
      f k (p ⟨min k N,by omega⟩):=by
  rw [prefixAt_ancestor (prefixLabelObservable f k) (N-k) N (by omega) le_rfl p]
  unfold prefixLabelObservable prefixLabel prefixAt
  congr 1
  apply congrArg p
  apply Fin.ext
  simp only [Fin.val_last]
  omega

lemma terminal_ancestor_mark {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) {k:ℕ} (hk:k≤ N):
    ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) (prefixAt le_rfl p)=
      pathMarkCost p θ ε k:=by
  rw [prefixAt_ancestor (prefixMarkedObservable θ ε k) (N-k) N (by omega) le_rfl p]
  unfold prefixMarkedObservable pathMarkCost terminalMarked
  simp only [hk,true_and]
  congr 1
  refine prefixMarked_congr θ ε (show N-(N-k)=min k N by omega) _ _ ?_
  intro j
  rfl

/-- The actual global source weighted history estimate (4.6), at the
true finite padded grid. The only remaining spatial premises are the
vector mass conservation and positivity of the actual padding on
positive terminal paths. -/
theorem gridReceiver_global {N:ℕ}
    (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (w:ℕ→LatticeIndex d M→LatticeIndex d M→ℝ)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hweights:∀k< N,∀p q,w k p q=interpolationCoeff (s k) p.1 q.1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k p,(∑q,(w k p q*a (k+1) q) • θ (k+1) q)=a k p • θ k p)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (hpad:∀p:Fin (N+1)→LatticeIndex d M,
      prefixCoeff w N p≠0→0< a N (p (Fin.last N))→
      (∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s k*(M:ℝ))∧
      (∀k (hk:k≤ N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤ k,∀i,|x i|< s l*(M:ℝ))):
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    let K:=C+rowCap d*C
    (∑k∈range (N+1),∑q,a k q*spatialReceiverCharge s τ z₀ lab Θ ν u N k q)≤
      (52*K)*(∑q,a N q)+(4*(1+2/(τ/16)^2)*K)*
        (∑k∈range (N+1),∑q,a k q*spatialDefect (a k) (θ k) q)+
      (8*K)*((∑q,a 0 q)+(2/(τ/8)^2)*(∑q,a N q)):=by
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  let f:=fun k q=>spatialReceiverCharge s τ z₀ lab Θ ν u N k q
  let e:=fun k q=>spatialDefect (a k) (θ k) q
  have hC:0≤ C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤ K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hg:∀k p,a k p≤∑q,w k p q*a (k+1) q:=fun k p=>
    refinement_scalar_le (w k p) (a (k+1)) (θ (k+1)) (a k p) (θ k p)
      (hw k p) (ha (k+1)) (hθ (k+1)) (hθ k p) (hvec k p)
  refine prefixGlobal_receiver w a θ hw ha hc hg hθ hvec (show 0<τ/8 by positivity) N f e
    (52*K) (4*(1+2/(τ/16)^2)*K) (8*K) (mul_nonneg (by norm_num) hK) ?_
  intro m hm q hq
  obtain ⟨p,he,hp⟩:=prefixBirthLaw_positive w a hw ha hg N m q hq
  have hsupport:=terminalBirthMass_positive_support prefixParent (actualPrefixMass w a (N:=N))
    prefixLevel N (fun _ _ h=>prefixParent_level h) (actualPrefixMass_nonneg w a hw ha)
    (fun p q h=>actualPrefixMass_growth w a hw hg p (by
      have H:=prefixParent_level h;have hN:prefixLevel q≤ N:=Nat.le_of_lt_succ q.1.isLt;omega)) m q hq
  rw [he,prefixAt_mass] at hsupport
  have haN:0< a N (p (Fin.last N)):=by
    have H:=hsupport.2
    unfold prefixMass at H
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (prefixCoeff_nonneg w hw N p) h]
  have hpad':=hpad p hp haN
  have hp':prefixCoeff (fun k p q=>interpolationCoeff (s k) p.1 q.1) N p≠0:=by
    rw [←prefixCoeff_congr_before w _ N hweights N le_rfl p]
    exact hp
  rw [he]
  have Hf:(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,f k (p ⟨min k N,by omega⟩):=sum_congr rfl fun k hk=>terminal_ancestor_label p f (mem_Icc.mp hk).2
  have He:(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,e k (p ⟨min k N,by omega⟩):=sum_congr rfl fun k hk=>terminal_ancestor_label p e (mem_Icc.mp hk).2
  have Hm:(∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ (τ/8) k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,pathMarkCost p θ (τ/8) k:=sum_congr rfl fun k hk=>terminal_ancestor_mark p θ (τ/8) (mem_Icc.mp hk).2
  rw [Hf,He,Hm]
  refine (path_spatialReceiverCharge hm s hs hhalf hτ z₀ lab a θ hθ ν hν u hu hum p hp' hpad'.1 hpad'.2).trans_eq ?_
  change K*(52+4*(1+2/(τ/16)^2)*(∑k∈Icc m N,e k (p ⟨min k N,by omega⟩))+8*∑k∈Icc m N,pathMarkCost p θ (τ/8) k)=_
  ring

end
end R17

end

/-! ## R17.ActualForwardGrid -/

@[expose] public section

namespace R17
open Finset Real Metric MeasureTheory
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)]

def forwardScale (s₀:ℝ) (N k:ℕ):ℝ:=s₀*(2:ℝ)^N/(2:ℝ)^k

lemma forwardScale_pos {s₀:ℝ} (hs:0< s₀) (N k:ℕ):0< forwardScale s₀ N k:=by unfold forwardScale;positivity

lemma forwardScale_half (s₀:ℝ) (N k:ℕ):forwardScale s₀ N (k+1)=forwardScale s₀ N k/2:=by
  unfold forwardScale
  rw [pow_succ]
  ring

lemma forwardScale_physical (s₀:ℝ) {N k:ℕ} (hk:k≤ N):
    forwardScale s₀ N k=physicalScale s₀ (N-k):=by
  unfold forwardScale physicalScale
  have H:(2:ℝ)^N=2^(N-k)*2^k:=(congrArg (fun n:ℕ=>(2:ℝ)^n) (Nat.sub_add_cancel hk).symm).trans (pow_add _ _ _)
  rw [H]
  field_simp [(by positivity : (0:ℝ)<2^k).ne']

def forwardMass (s₀:ℝ) (N:ℕ) (v:X d→X d) (k:ℕ) (q:LatticeIndex d M):ℝ:=
  gridMass (physicalScale s₀ (N-k)) q.1 v

def forwardDirection (e:X d) (s₀:ℝ) (N:ℕ) (v:X d→X d) (k:ℕ) (q:LatticeIndex d M):X d:=
  gridDirection e (physicalScale s₀ (N-k)) q.1 v

/-- Beyond the finite terminal scale use the identity transport,
rather than postulating any fictitious fine cells outside our box.
All actual paths through N have the exact original hat weights. -/
def forwardWeight (s₀:ℝ) (N:ℕ) (k:ℕ) (p q:LatticeIndex d M):ℝ:=
    if k< N then interpolationCoeff (forwardScale s₀ N k) p.1 q.1 else if p=q then 1 else 0

lemma forwardWeight_nonneg (s₀:ℝ) (N k:ℕ) (p q:LatticeIndex d M):
    0≤ forwardWeight s₀ N k p q:=by
  unfold forwardWeight
  split_ifs
  · exact interpolationCoeff_nonneg _ _ _
  · norm_num
  · norm_num

lemma forwardWeight_column {s₀:ℝ} (hs:0< s₀) (hM:0< M) (N k:ℕ) (q:LatticeIndex d M):
    (∑p:LatticeIndex d M,forwardWeight s₀ N k p q)=1:=by
  unfold forwardWeight
  by_cases hk:k< N
  · simp_rw [if_pos hk]
    exact interpolationBox_column (forwardScale_pos hs N k) hM q
  · simp [hk,sum_ite_eq']

theorem forwardGrid_vector {v:X d→X d} (hv:Integrable v volume)
    (e:X d) {s₀:ℝ} (hs:0< s₀) (N k:ℕ)
    (hbox:∀y,v y≠0→∀i,|y i|≤ s₀*(M:ℝ))
    (p:LatticeIndex d M):
    (∑q,(forwardWeight s₀ N k p q*forwardMass s₀ N v (k+1) q) •
      forwardDirection e s₀ N v (k+1) q)=
      forwardMass s₀ N v k p • forwardDirection e s₀ N v k p:=by
  unfold forwardMass forwardDirection
  simp_rw [mul_smul,gridDirection_vector]
  by_cases hk:k< N
  · simp_rw [forwardWeight,if_pos hk,forwardScale_physical s₀ hk.le]
    have he:N-k=N-(k+1)+1:=by omega
    rw [he]
    exact (actual_gridVector_refine hv hs hbox (N-(k+1)) p).symm
  · have h0:N-k=0:=by omega
    have h1:N-(k+1)=0:=by omega
    simp_rw [forwardWeight,if_neg hk,h0,h1,ite_smul,one_smul,zero_smul]
    rw [sum_ite_eq]
    simp

lemma gridMass_positive_support {v:X d→X d} {s:ℝ} {p:Fin d→ℤ}
    (h:0< gridMass s p v):
    ∃y,v y≠0∧tensorHat s p y≠0:=by
  by_contra H
  have H0:∀y,tensorHat s p y • v y=0:=by
    intro y
    by_cases hy:v y=0
    · rw [hy,smul_zero]
    · have hz:tensorHat s p y=0:=by by_contra hn;exact H ⟨y,hy,hn⟩
      rw [hz,zero_smul]
  unfold gridMass gridVector at h
  simp_rw [H0,integral_zero,norm_zero] at h
  exact lt_irrefl _ h

lemma gridMass_centerBound {v:X d→X d} {s s₀:ℝ} (hs:0< s)
    {B:ℕ} (hbox:∀y,v y≠0→∀i,|y i|≤ s₀*(B:ℝ)) {q:Fin d→ℤ}
    (hm:0< gridMass s q v) (i:Fin d):
    |gridCenter s q i|≤ s+s₀*(B:ℝ):=by
  obtain ⟨y,hy,hhat⟩:=gridMass_positive_support hm
  have H:=tensorHat_support_coordinate hs hhat i
  have H':|gridCenter s q i-y i|< s:=by rw [abs_sub_comm];exact H
  have Htri:=abs_add_le (gridCenter s q i-y i) (y i)
  rw [sub_add_cancel] at Htri
  exact Htri.trans (add_le_add H'.le (hbox y hy i))

/-- Genuine padding of every positive terminal path. The endpoint
has positive actual vector mass so its hat meets the true input
support. All earlier ancestors and receiver cubes are then safely
inside the finite box by the exact path-centre drop. -/
theorem actualForward_padding {v:X d→X d} {s₀:ℝ} (hs:0< s₀) (N B:ℕ)
    (hbox:∀y,v y≠0→∀i,|y i|≤ s₀*(B:ℝ))
    (hM:(B:ℝ)+30*(2:ℝ)^N< M)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (forwardWeight s₀ N) N p≠0)
    (hm:0< forwardMass s₀ N v N (p (Fin.last N))):
    let s:=forwardScale s₀ N
    (∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s k*(M:ℝ))∧
    (∀k (hk:k≤ N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤ k,∀i,|x i|< s l*(M:ℝ)):=by
  let s:=forwardScale s₀ N
  have hpos:∀k,0< s k:=forwardScale_pos hs N
  have hhalf:∀k,s (k+1)=s k/2:=forwardScale_half s₀ N
  have hN:s N=s₀:=by change forwardScale s₀ N N=s₀;rw [forwardScale_physical s₀ le_rfl];simp [physicalScale]
  have hsB:∀k,s k≤ s₀*(2:ℝ)^N:=fun k=>by
    have H:=halvingScale_mono s hpos hhalf (Nat.zero_le k)
    simpa [s,forwardScale] using H
  have hs0:∀k≤ N,s₀≤ s k:=fun k hk=>by rw [←hN];exact halvingScale_mono s hpos hhalf hk
  have hM0:0≤(M:ℝ):=Nat.cast_nonneg _
  have hmargin:s₀*(B:ℝ)+30*(s₀*(2:ℝ)^N)< s₀*(M:ℝ):=by
    nlinarith only [mul_lt_mul_of_pos_left hM hs]
  have hp':prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0:=by
    rw [←prefixCoeff_congr_before (forwardWeight s₀ N) _ N
      (fun l hl p q=>by unfold forwardWeight;rw [if_pos hl]) N le_rfl p]
    exact hp
  have hcenter:∀i,|gridCenter (s N) (p (Fin.last N)).1 i|≤ s₀+s₀*(B:ℝ):=by
    intro i
    unfold forwardMass at hm
    simp only [Nat.sub_self,physicalScale,pow_zero,mul_one] at hm
    rw [hN]
    exact gridMass_centerBound hs hbox hm i
  have hbase:s₀≤ s₀*(2:ℝ)^N:=by
    exact (hs0 0 (Nat.zero_le _)).trans (hsB 0)
  refine ⟨?_,?_⟩
  · intro k hk i
    refine (hcenter i).trans_lt ((show s₀+s₀*(B:ℝ)< s₀*(M:ℝ) by linarith [hbase,hmargin]).trans_le ?_)
    exact mul_le_mul_of_nonneg_right (hs0 k hk) hM0
  · intro k hk x hx l hl i
    have H1:=refinementPath_center_drop s hpos hhalf N p hp' k hk i
    have H2:=abs_add_le (x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i)
      (gridCenter (s k) (p ⟨k,by omega⟩).1 i-gridCenter (s N) (p (Fin.last N)).1 i)
    rw [sub_add_sub_cancel] at H2
    have H3:=abs_add_le (x i-gridCenter (s N) (p (Fin.last N)).1 i)
      (gridCenter (s N) (p (Fin.last N)).1 i)
    rw [sub_add_cancel] at H3
    have H4:|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k:=hx i
    have H5:=hcenter i
    have H6:=hsB k
    have H7:=hpos N
    refine (show |x i|< s₀*(M:ℝ) by
      linarith only [H1,H2,H3,H4,H5,H6,H7,hbase,hmargin,hs]).trans_le ?_
    exact mul_le_mul_of_nonneg_right (hs0 l (hl.trans hk)) hM0

lemma sum_reverse_levels (f:ℕ→ℝ) (N:ℕ):
    (∑k∈range (N+1),f (N-k))=∑k∈range (N+1),f k:=by
  refine sum_bij (fun k _=>N-k) ?_ ?_ ?_ ?_
  · intro k hk
    apply mem_range.mpr
    change N-k< N+1
    omega
  · intro k hk l hl he
    have hk':=mem_range.mp hk
    have hl':=mem_range.mp hl
    change N-k=N-l at he
    omega
  · intro k hk
    have hk':=mem_range.mp hk
    exact ⟨N-k,mem_range.mpr (by omega),by change N-(N-k)=k;omega⟩
  · intro k hk;rfl

end
end R17

end

/-! ## R17.GridBadSup -/

@[expose] public section

namespace R17
open Finset Real Metric Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridLabelMarginal (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (n:I) (x:X d):ℝ:=
  marginals (fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x) u (k+1) n

def gridBadLabelSup (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (q:LatticeIndex d M) (n:I):ℝ:=
  sSup ((gridLabelMarginal s τ z₀ lab Θ ν u k n) '' receiverCube (s k) q)

lemma receiverCube_nonempty {s:ℝ} (hs:0≤ s) (q:LatticeIndex d M):
    (receiverCube s q).Nonempty:=⟨gridCenter s q.1,fun i=>by simp;positivity⟩

lemma gridLabelMarginal_bounds (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (k:ℕ) (n:I) (x:X d):
    0≤ gridLabelMarginal s τ z₀ lab Θ ν u k n x∧gridLabelMarginal s τ z₀ lab Θ ν u k n x≤1:=by
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  have hP:∀k,RowStochastic (P k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have hmn:=marginals_nonneg P u hu hP (k+1)
  exact ⟨hmn n,(single_le_sum (fun j _=>hmn j) (Finset.mem_univ n)).trans_eq
    ((marginals_mass P u hP (k+1)).trans hum)⟩

lemma gridBadLabelSup_ge (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (k:ℕ) (q:LatticeIndex d M) (n:I)
    {x:X d} (hx:x∈receiverCube (s k) q):
    gridLabelMarginal s τ z₀ lab Θ ν u k n x≤ gridBadLabelSup s τ z₀ lab Θ ν u k q n:=by
  unfold gridBadLabelSup
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k n y).2
  · exact ⟨x,hx,rfl⟩

lemma grid_active_own_near {s:ℝ} (hs:0< s) (q z:LatticeIndex d M)
    {x:X d} (hx:x∈receiverCube s q) (hz:tensorHat s z.1 x≠0):
    z∈gridNeighborhood 80 q:=by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro i
  have H:=tensorHat_support_coordinate hs hz i
  have Hu:|x i-gridCenter s q.1 i|≤24*s:=hx i
  have H1:|gridCenter s q.1 i-gridCenter s z.1 i|≤25*s:=by
    refine (abs_sub_le _ (x i) _).trans ?_
    rw [abs_sub_comm (gridCenter s q.1 i) (x i)]
    change |x i-gridCenter s z.1 i|< s at H
    linarith only [Hu,H]
  unfold gridCenter at H1
  rw [←mul_sub,abs_mul,abs_of_pos hs] at H1
  have H2:= (mul_le_mul_iff_of_pos_left hs).mp (show s*|(q.1 i:ℝ)-(z.1 i:ℝ)|≤ s*25 by linarith only [H1])
  have H3:|q.1 i-z.1 i|≤(25:ℤ):=by exact_mod_cast H2
  exact H3.trans (by norm_num)

theorem gridBadLabelSup_charge (s:ℕ→ℝ) (hs:∀k,0< s k) {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40)
    (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (k:ℕ) (q:LatticeIndex d M)
    (hpad:∀x∈receiverCube (s k) q,∀i,|x i|< s k*(M:ℝ)):
    let Θ:=fun l=>preferredDirection (a l) (θ l)
    (∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),gridBadLabelSup s τ z₀ lab Θ ν u k q n)≤
      (Fintype.card I:ℝ)*spatialDefect (a k) (θ k) q/(τ/16)^2:=by
  let Θ:=fun l=>preferredDirection (a l) (θ l)
  let Y:=receiverCube (s k) q
  letI:Nonempty Y:=(receiverCube_nonempty (hs k).le q).to_subtype
  let ζ:=fun (x:Y) n=>gridLabelMarginal s τ z₀ lab Θ ν u k n x
  have hζ:∀x n,0≤ζ x n∧ζ x n≤1:=fun x n=>gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k n x
  have hzero:spatialDefect (a k) (θ k) q≤(τ/16)^2→∀x:Y,∀n,1/4<‖lab n-θ k q‖→ζ x n=0:=by
    intro hE x n hn
    let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l (x:X d)
    let φ:=fun z=>paddedHat (s k) z₀ z (x:X d)
    have hnear:∀z,φ z≠0→‖Θ k z-θ k q‖≤τ/16:=by
      intro z hz
      have hz':tensorHat (s k) z.1 x≠0:=by
        change paddedHat (s k) z₀ z (x:X d)≠0 at hz
        rwa [paddedHat_eq_interior (hs k) z₀ z (hpad x x.property)] at hz
      have H:=spatialDefect_dominates (a k) (θ k) (grid_active_own_near (hs k) q z x.property hz')
      nlinarith [H.trans hE,norm_nonneg (Θ k z-θ k q)]
    have Hrow:∀j,P k j n=0:=by
      intro j
      unfold P gridMixedRow
      split_ifs
      · exact forcedRow_far_zero hτ hτmax lab (Θ k) (ν k) φ (θ k q) hnear (hν k) j n hn
      · exact replacementRow_far_zero hτ hτmax lab (Θ k) (ν k) φ (θ k q) hnear (hν k) j n hn
    change rowPush (marginals P u k) (P k) n=0
    exact marginal_far_zero_after_row n Hrow
  have H:=badLabel_sup_charge lab (θ k q) ζ hζ (spatialDefect_nonneg _ _ _) hτ hzero
  refine (le_of_eq ?_).trans H
  apply Finset.sum_congr rfl
  intro n _
  unfold gridBadLabelSup
  congr 1
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,rfl⟩

end
end R17

end

/-! ## R17.ActualForwardWeights -/

@[expose] public section

namespace R17
open Finset Real MeasureTheory Metric
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def angularGridConstant (d:ℕ):ℝ:=(8*(2048^d:ℝ)/(1/3)^d)*11
def historyGridConstant (d:ℕ) (τ:ℝ):ℝ:=
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  K*(52+4*(1+2/(τ/16)^2)*angularGridConstant d+8*(1+2/(τ/8)^2))

lemma angularGridConstant_nonneg (d:ℕ):0≤ angularGridConstant d:=by unfold angularGridConstant;positivity

/-- Literal complete source (4.5) and (4.6) for the actual finite
grid and smooth-gradient vector moments (indeed arbitrary integrable
vector field). The constants are independent of its support, the
number of scales, and the lattice box. -/
theorem actualForward_weights {v:X d→X d} (hv:Integrable v volume) (e:X d) (he:‖e‖=1)
    {s₀:ℝ} (hs:0< s₀) (N B:ℕ) (hbox:∀y,v y≠0→∀i,|y i|≤ s₀*(B:ℝ))
    (hM:(B:ℝ)+30*(2:ℝ)^N< M)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40) (z₀:LatticeIndex d M)
    (lab:I→X d) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N v k) (forwardDirection e s₀ N v k) z‖≤τ/16):
    let s:=forwardScale s₀ N
    let a:=forwardMass (M:=M) s₀ N v
    let θ:=forwardDirection (M:=M) e s₀ N v
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    (∑k∈range (N+1),∑q,a k q*spatialReceiverCharge s τ z₀ lab Θ ν u N k q)≤
        historyGridConstant d τ*(∫y,‖v y‖ ∂volume) ∧
    (∑k∈range (N+1),∑q,a k q*(∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),
        gridBadLabelSup s τ z₀ lab Θ ν u k q n))≤
        ((Fintype.card I:ℝ)/(τ/16)^2*angularGridConstant d)*(∫y,‖v y‖ ∂volume):=by
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N v
  let θ:=forwardDirection (M:=M) e s₀ N v
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let w:=forwardWeight (d:=d) (M:=M) s₀ N
  let V:=∫y,‖v y‖ ∂volume
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  have hC:0≤ C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤ K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hM0:0< M:=by
    have H:(0:ℝ)<(M:ℝ):=lt_of_le_of_lt (by positivity : 0≤(B:ℝ)+30*(2:ℝ)^N) hM
    exact_mod_cast H
  have hbox':∀y,v y≠0→∀i,|y i|≤ s₀*(M:ℝ):=fun y hy i=>
    (hbox y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hA:∀k,∑q,a k q≤ V:=fun k=>gridMass_sum_le hv (physicalScale_pos hs (N-k)) M
  have hA0:∀k q,0≤ a k q:=fun k q=>gridMass_nonneg _ _ _
  have hθ:∀k q,‖θ k q‖=1:=fun k q=>gridDirection_unit e he _ _ _
  have hAng:(∑k∈range (N+1),∑q,a k q*spatialDefect (a k) (θ k) q)≤ angularGridConstant d*V:=by
    have H:=actual_global_angular_charge hv e he hs hM0 hbox' (N+1)
    have Hrev:=sum_reverse_levels (fun k=>∑q:LatticeIndex d M,gridMass (physicalScale s₀ k) q.1 v*
      gridAngularDefect e s₀ M k v q) N
    change _≤ angularGridConstant d*V at H
    change (∑k∈range (N+1),∑q:LatticeIndex d M,gridMass (physicalScale s₀ (N-k)) q.1 v*
      gridAngularDefect e s₀ M (N-k) v q)≤_
    rw [Hrev]
    exact H
  constructor
  · have H:=gridReceiver_global s (forwardScale_pos hs N) (forwardScale_half s₀ N) hτ z₀ lab w a θ
      (forwardWeight_nonneg s₀ N) hA0 (forwardWeight_column hs hM0 N)
      (fun k hk p q=>by unfold w forwardWeight;rw [if_pos hk]) hθ
      (fun k p=>forwardGrid_vector hv e hs N k hbox' p) ν hν u hu hum
      (fun p hp hm=>actualForward_padding hs N B hbox hM p hp hm)
    change _≤ historyGridConstant d τ*V
    refine H.trans ?_
    have H1:=mul_le_mul_of_nonneg_left (hA N) (mul_nonneg (by norm_num : 0≤(52:ℝ)) hK)
    have H2:=mul_le_mul_of_nonneg_left hAng (mul_nonneg (by positivity : 0≤4*(1+2/(τ/16)^2)) hK)
    have H3:=mul_le_mul_of_nonneg_left (add_le_add (hA 0) (mul_le_mul_of_nonneg_left (hA N)
      (by positivity : 0≤2/(τ/8)^2))) (mul_nonneg (by norm_num:0≤(8:ℝ)) hK)
    refine (add_le_add (add_le_add H1 H2) H3).trans_eq ?_
    unfold historyGridConstant K C
    ring
  · have hterm:∀k∈range (N+1),∀q,a k q*(∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),
        gridBadLabelSup s τ z₀ lab Θ ν u k q n)≤
          (Fintype.card I:ℝ)/(τ/16)^2*(a k q*spatialDefect (a k) (θ k) q):=by
      intro k hk q
      have hkN:k≤ N:=by have H:=mem_range.mp hk;omega
      by_cases h:a k q=0
      · simp [h]
      · have hpos:0< a k q:=lt_of_le_of_ne (hA0 k q) (Ne.symm h)
        have hpad:∀x∈receiverCube (s k) q,∀i,|x i|< s k*(M:ℝ):=by
          intro x hx i
          have hs':0< s k:=forwardScale_pos hs N k
          have hsc:s₀≤ s k:=by
            dsimp [s]
            rw [forwardScale_physical s₀ hkN]
            exact by
              simpa [physicalScale] using (physicalScale_mono hs (l:=0) (k:=N-k) (Nat.zero_le _))
          have hsc2:s k≤ s₀*(2:ℝ)^N:=by
            have H:=halvingScale_mono s (forwardScale_pos hs N) (forwardScale_half s₀ N) (Nat.zero_le k)
            simpa [s,forwardScale] using H
          have hcenter:|gridCenter (s k) q.1 i|≤ s k+s₀*(B:ℝ):=by
            have H:0< gridMass (s k) q.1 v:=by dsimp [s];rw [forwardScale_physical s₀ hkN];exact hpos
            exact gridMass_centerBound hs' hbox H i
          have Htri:=abs_add_le (x i-gridCenter (s k) q.1 i) (gridCenter (s k) q.1 i)
          rw [sub_add_cancel] at Htri
          have Hx:|x i-gridCenter (s k) q.1 i|≤24*s k:=hx i
          have Hmargin:=mul_lt_mul_of_pos_left hM hs
          exact (show |x i|< s₀*(M:ℝ) by nlinarith only [Htri,Hx,hcenter,hsc,hsc2,Hmargin,hs']).trans_le
            (mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg _))
        have H:=gridBadLabelSup_charge s (forwardScale_pos hs N) hτ hτmax z₀ lab a θ ν hν u hu hum k q hpad
        refine (mul_le_mul_of_nonneg_left H hpos.le).trans_eq ?_
        ring
    refine (sum_le_sum (fun k hk=>sum_le_sum (fun q _=>hterm k hk q))).trans ?_
    simp_rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hAng (by positivity :0≤(Fintype.card I:ℝ)/(τ/16)^2)).trans_eq (by ring)

end
end R17

end
/-! ## R17.SmallMeshCover -/

@[expose] public section

namespace R17
open Finset Real Metric Set MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)]

abbrev Subcell (d:ℕ):=Fin d→Fin (d+1)

def subcellCenter (s:ℝ) (p:LatticeIndex d M) (j:Subcell d):X d:=
  WithLp.toLp 2 (fun i=>gridCenter s p.1 i+(s/(d:ℝ))*((j i).val:ℝ))

lemma subcellCenter_near {s:ℝ} (hs:0< s) (hd:0< d) (p:LatticeIndex d M) (j:Subcell d) (i:Fin d):
    |subcellCenter s p j i-gridCenter s p.1 i|≤ s:=by
  unfold subcellCenter
  simp only [PiLp.toLp_apply]
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  have hj:(j i).val≤ d:=Nat.le_of_lt_succ (j i).isLt
  have Hd:0<(d:ℝ):=by exact_mod_cast hd
  have Hj:((j i).val:ℝ)≤(d:ℝ):=by exact_mod_cast hj
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ Hd).mpr
  exact mul_le_mul_of_nonneg_left Hj hs.le

/-- Every point in the honest padded interior is covered by a ball of
radius one mesh scale centred at a finite subcell of a coarse cube.
The number of subcells per coarse cell is (d+1)^d; this avoids any
dimension-dependent receiver radius in the angular comparison. -/
theorem smallMeshCover_exists {s:ℝ} (hs:0< s) (hd:0< d) (x:X d)
    (hx:∀i,|x i|< s*(M:ℝ)):
    ∃p:LatticeIndex d M,∃j:Subcell d,
      x∈closedBall (subcellCenter s p j) s∧∀i,|x i-gridCenter s p.1 i|≤ s:=by
  let p₀:Fin d→ℤ:=fun i=>⌊x i/s⌋
  have hp:p₀∈gridBox d M:=by
    rw [gridBox_mem]
    intro i
    have H:|x i/s|<(M:ℝ):=by rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs];simpa [mul_comm] using hx i
    have HH:=abs_lt.mp H
    constructor
    · change -(M:ℤ)≤⌊x i/s⌋
      rw [Int.le_floor]
      exact_mod_cast HH.1.le
    · change ⌊x i/s⌋≤(M:ℤ)
      have Hf:=Int.floor_le (x i/s)
      have HH':((⌊x i/s⌋:ℤ):ℝ)≤(M:ℝ):=Hf.trans HH.2.le
      exact_mod_cast HH'
  let p:LatticeIndex d M:=⟨p₀,hp⟩
  let t:=fun i:Fin d=>x i/s-(p₀ i:ℝ)
  have ht:∀i,0≤ t i∧t i<1:=fun i=>⟨sub_nonneg.mpr (Int.floor_le _),by unfold t p₀;linarith [Int.lt_floor_add_one (x i/s)]⟩
  have Hd:0<(d:ℝ):=by exact_mod_cast hd
  let J:=fun i:Fin d=>⌊(d:ℝ)*t i⌋
  have hJ:∀i,0≤ J i∧J i<(d:ℤ):=by
    intro i
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg Hd.le (ht i).1),?_⟩
    rw [Int.floor_lt]
    simpa using mul_lt_mul_of_pos_left (ht i).2 Hd
  let j:Subcell d:=fun i=>⟨(J i).toNat,by have H:=hJ i;omega⟩
  have hjcast:∀i,((j i).val:ℝ)=(J i:ℝ):=by
    intro i
    exact_mod_cast Int.toNat_of_nonneg (hJ i).1
  have Hc:∀i,|x i-subcellCenter s p j i|≤ s/(d:ℝ):=by
    intro i
    have He:x i-subcellCenter s p j i=(s/(d:ℝ))*((d:ℝ)*t i-(J i:ℝ)):=by
      unfold subcellCenter gridCenter t
      simp only [PiLp.toLp_apply]
      change x i-(s*(p₀ i:ℝ)+s/(d:ℝ)*((j i).val:ℝ))=_
      rw [hjcast]
      field_simp [hs.ne',Hd.ne']
      ring
    rw [He,abs_mul,abs_of_pos (div_pos hs Hd)]
    have HH:|(d:ℝ)*t i-(J i:ℝ)|≤1:=by
      have H1:=Int.floor_le ((d:ℝ)*t i)
      have H2:=Int.lt_floor_add_one ((d:ℝ)*t i)
      change (J i:ℝ)≤(d:ℝ)*t i at H1
      change (d:ℝ)*t i<(J i:ℝ)+1 at H2
      exact abs_le.mpr ⟨by linarith [H1],by linarith [H2]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left HH (div_nonneg hs.le Hd.le)
  refine ⟨p,j,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    refine (euclidean_norm_le_coord_sum _).trans ?_
    have H:=sum_le_sum (s:=univ) (fun i:Fin d=>fun _=>Hc i)
    refine H.trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [Hd.ne']
  · intro i
    have he:x i-gridCenter s p.1 i=s*t i:=by unfold gridCenter t;change x i-s*(p₀ i:ℝ)=s*(x i/s-(p₀ i:ℝ));field_simp [hs.ne'] <;> ring
    rw [he,abs_mul,abs_of_pos hs,abs_of_nonneg (ht i).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht i).2.le hs.le

/-- The literal finite local hat partition based on a coordinate
neighborhood, so all covering subcells have the same coarse
neighborhood regardless of ambient dimension. -/
theorem gridNeighborhood_partition_coord {s:ℝ} (hs:0< s)
    {p:LatticeIndex d M} {x:X d} {R:ℝ} {L:ℕ}
    (hx:∀i,|x i|< s*(M:ℝ)) (hR:∀i,|x i-gridCenter s p.1 i|≤ s*R)
    (hL:R+1≤(L:ℝ)):
    (∑q∈gridNeighborhood L p,tensorHat s q.1 x)=1:=by
  have H:=subtype_hat_partition hs hx
  rw [←H]
  apply sum_subset (subset_univ _)
  intro z hz hnot
  by_contra Hnz
  apply hnot
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro i
  have H1:=tensorHat_support_coordinate hs Hnz i
  have H2:=abs_sub_le (gridCenter s p.1 i) (x i) (gridCenter s z.1 i)
  rw [abs_sub_comm (gridCenter s p.1 i) (x i)] at H2
  change |x i-gridCenter s z.1 i|< s at H1
  have Hb:|gridCenter s p.1 i-gridCenter s z.1 i|≤ s*(L:ℝ):=by
    refine H2.trans ((add_le_add (hR i) H1.le).trans ?_)
    calc
      s*R+s=s*(R+1):=by ring
      _≤ s*(L:ℝ):=mul_le_mul_of_nonneg_left hL hs.le
  unfold gridCenter at Hb
  rw [←mul_sub,abs_mul,abs_of_pos hs] at Hb
  have Hb':|(p.1 i:ℝ)-(z.1 i:ℝ)|≤(L:ℝ):=(mul_le_mul_iff_of_pos_left hs).mp Hb
  exact_mod_cast Hb'

end
end R17

end

/-! ## R17.LayercakeStrong -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {X₀:Type*} [MeasurableSpace X₀] {μ:Measure X₀} [SFinite μ]

lemma power_layercake {f:X₀→ℝ} (hf:Measurable f) (hfn:∀x,0≤ f x)
    {p:ℝ} (hp:1< p):
    (∫⁻ x,ENNReal.ofReal (f x^p) ∂μ)=
      ∫⁻ t in Ioi (0:ℝ), μ {x|t< f x}*ENNReal.ofReal (p*t^(p-1)) ∂volume := by
  have hfI : ∀t:ℝ,0< t→IntervalIntegrable (fun x:ℝ=>p*x^(p-1)) volume 0 t :=
    fun t ht=>(intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=t)
      (by linarith : -1< p-1)).const_mul p
  have hfN : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),0≤ p*t^(p-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _)
  have H:=lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hfn)
    hf.aemeasurable hfI hfN
  have he (x:X₀) : intervalIntegral (fun t:ℝ=>p*t^(p-1)) 0 (f x) volume=f x^p:=by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1< p-1))]
    have hz:p-1+1=p:=by ring
    rw [hz,Real.zero_rpow (by linarith:p≠0),sub_zero]
    field_simp [show p≠0 by linarith]
  simpa only [he] using H

lemma truncated_power_integral {p a:ℝ} (hp:1< p) (ha:0≤ a) :
    (∫⁻ t in Set.Ioc 0 a,ENNReal.ofReal (t^(p-2)) ∂volume)=
      ENNReal.ofReal (a^(p-1)/(p-1)) := by
  have hI:= (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a)
    (by linarith : -1< p-2)).1
  have hN:∀ᵐ t ∂(volume:Measure ℝ).restrict (Set.Ioc 0 a),0≤ t^(p-2):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [←ofReal_integral_eq_lintegral_ofReal hI hN,
    ←intervalIntegral.integral_of_le ha,integral_rpow (Or.inl (by linarith:-1< p-2))]
  rw [show p-2+1=p-1 by ring,Real.zero_rpow (by linarith:p-1≠0),sub_zero]

/-- Actual strong L^p receiver for a weak tail bound after truncation.
The proof is on literal measures via layer cake and Tonelli, all
exponents and constants explicit, including p→1+. -/
theorem strong_from_truncated_tail {f G:X₀→ℝ}
    (hf:Measurable f) (hg:Measurable G) (hfn:∀x,0≤ f x) (hgn:∀x,0≤ G x)
    {p C:ℝ} (hp:1< p) (hC:0≤ C)
    (hTail:∀t:ℝ,0< t→μ {x|t< G x}≤
      ENNReal.ofReal (C/t)*(∫⁻x in {x|t/2< f x},ENNReal.ofReal (f x) ∂μ)):
    (∫⁻x,ENNReal.ofReal (G x^p) ∂μ)≤
      ENNReal.ofReal (C*p*(2:ℝ)^(p-1)/(p-1))*
        ∫⁻x,ENNReal.ofReal (f x^p) ∂μ := by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hpp:0< p:=by linarith
  let A:ℝ→X₀→ℝ≥0∞:=fun t x=>({x:X₀|t/2< f x}).indicator
    (fun x=>ENNReal.ofReal (f x)*ENNReal.ofReal (t^(p-2))) x
  have hAm : Measurable (Function.uncurry A) := by
    have hS : MeasurableSet {q:ℝ×X₀|q.1/2< f q.2}:=
      measurableSet_lt (measurable_fst.div_const 2) (hf.comp measurable_snd)
    exact (((hf.comp measurable_snd).ennreal_ofReal.mul
      ((measurable_fst.pow_const (p-2)).ennreal_ofReal)).indicator hS)
  rw [power_layercake hg hgn hp]
  have hbound : (∫⁻ t,μ {x:X₀|t< G x}*ENNReal.ofReal (p*t^(p-1)) ∂ν)≤
      ∫⁻t,ENNReal.ofReal (C*p)*(∫⁻x,A t x ∂μ) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0< t:=ht
    refine mul_le_mul_left (hTail t ht0) _ |>.trans_eq ?_
    have he: (C/t)*(p*t^(p-1))=C*p*t^(p-2):=by
      have h := Real.rpow_sub ht0 (p-1) 1
      rw [Real.rpow_one] at h
      rw [show p-1-1=p-2 by ring] at h
      rw [h]
      field_simp <;> ring
    have hAint : (∫⁻x,A t x ∂μ)=
        (∫⁻x in {x|t/2< f x},ENNReal.ofReal (f x) ∂μ)*ENNReal.ofReal (t^(p-2)) := by
      unfold A
      rw [lintegral_indicator (measurableSet_lt measurable_const hf),
        lintegral_mul_const _ hf.ennreal_ofReal]
    rw [hAint]
    have h1:ENNReal.ofReal (C/t)*ENNReal.ofReal (p*t^(p-1))=
        ENNReal.ofReal (C*p)*ENNReal.ofReal (t^(p-2)):=by
      rw [←ENNReal.ofReal_mul (div_nonneg hC ht0.le),he,
        ENNReal.ofReal_mul (mul_nonneg hC hpp.le)]
    calc
      _ = (ENNReal.ofReal (C/t)*ENNReal.ofReal (p*t^(p-1)))*
            (∫⁻x in {x|t/2< f x},ENNReal.ofReal (f x) ∂μ) := by ac_rfl
      _ = _ := by rw [h1];ac_rfl
  refine hbound.trans_eq ?_
  rw [lintegral_const_mul _ hAm.lintegral_prod_right,
      lintegral_lintegral_swap hAm.aemeasurable]
  have he (x:X₀):(∫⁻ t,A t x ∂ν)=
      ENNReal.ofReal ((2:ℝ)^(p-1)/(p-1))*ENNReal.ofReal (f x^p) := by
    have hEq : (fun t:ℝ=>A t x)=
        fun t=>ENNReal.ofReal (f x)*({t:ℝ|t/2< f x}).indicator
          (fun t=>ENNReal.ofReal (t^(p-2))) t := by
      funext t
      by_cases ht:t/2< f x
      · simp [A,ht]
      · simp [A,ht]
    have hmeas : Measurable (fun t:ℝ=>({t:ℝ|t/2< f x}).indicator
        (fun t=>ENNReal.ofReal (t^(p-2))) t) :=
      ((measurable_id.pow_const (p-2)).ennreal_ofReal.indicator
        (measurableSet_lt (measurable_id.div_const (2:ℝ)) measurable_const) : _)
    rw [hEq,lintegral_const_mul _ hmeas]
    have hSet : MeasurableSet {t:ℝ|t/2< f x}:=measurableSet_lt (measurable_id.div_const (2:ℝ)) measurable_const
    rw [lintegral_indicator hSet]
    have hs : {t:ℝ|t/2< f x} ∩ Ioi 0=Set.Ioo 0 (2*f x) := by
      ext t
      simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    rw [show ν.restrict {t:ℝ|t/2< f x}=volume.restrict (Set.Ioo 0 (2*f x)) by
      unfold ν;rw [Measure.restrict_restrict hSet,hs]]
    rw [restrict_Ioo_eq_restrict_Ioc, truncated_power_integral hp (mul_nonneg (by norm_num) (hfn x))]
    have hreal : f x*((2*f x)^(p-1)/(p-1))=(2:ℝ)^(p-1)/(p-1)*f x^p := by
      by_cases hz:f x=0
      · simp [hz,Real.zero_rpow (by linarith:p≠0)]
      · have hfp:0< f x:=lt_of_le_of_ne (hfn x) (Ne.symm hz)
        rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) (hfn x)]
        have he' := Real.rpow_add hfp (1:ℝ) (p-1)
        rw [Real.rpow_one,show 1+(p-1)=p by ring] at he'
        calc
          _ = ((2:ℝ)^(p-1)/(p-1))*(f x*f x^(p-1)) := by ring
          _ = _ := by rw [he']
    rw [←ENNReal.ofReal_mul (hfn x),hreal,
      ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith))]
  simp_rw [he]
  rw [lintegral_const_mul _ ((hf.pow_const _).ennreal_ofReal),←mul_assoc,
    ←ENNReal.ofReal_mul (mul_nonneg hC hpp.le)]
  congr 1
  ring

end
end R17

end

/-! ## R17.RadialPower -/

@[expose] public section

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter Module
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual nonnegative radial integral formula with genuine Euclidean
Haar/polar normalization. Unlike a Bochner identity, this remains
valid before any integrability assertion, and so can establish it. -/
theorem radial_lintegral (f:ℝ→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x:X d,f ‖x‖ ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(d-1))*f t ∂volume := by
  let μ:Measure (X d):=volume
  let k:=d-1
  have hdim : finrank ℝ (X d)=d:=finrank_euclideanSpace_fin
  have H1 : (∫⁻ x:X d,f ‖x‖ ∂μ)=
      ∫⁻ x:({(0:X d)}ᶜ:Set (X d)),f ‖x.1‖ ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x=>f ‖x‖),
      restrict_compl_singleton]
  let F:sphere (0:X d) 1 × Ioi (0:ℝ)→ℝ≥0∞:=fun p=>f p.2
  have hF:Measurable F:=hf.comp (measurable_subtype_coe.comp measurable_snd)
  have H2 : (∫⁻ x:({(0:X d)}ᶜ:Set (X d)),f ‖x.1‖ ∂(μ.comap (↑)))=
      ∫⁻ p,F p ∂(μ.toSphere.prod (volumeIoiPow k)) := by
    have H:=μ.measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at H
    simpa only [F,homeomorphUnitSphereProd_apply_snd_coe,k] using H.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F
  have H3 : (∫⁻ p,F p ∂(μ.toSphere.prod (volumeIoiPow k)))=
      μ.toSphere univ*(∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k) := by
    rw [lintegral_prod F hF.aemeasurable]
    change (∫⁻ a:sphere (0:X d) 1,∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k ∂μ.toSphere)=_
    rw [lintegral_const,mul_comm]
  have H4 : (∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k)=
      ∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^k)*f t ∂volume := by
    unfold volumeIoiPow
    exact (lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun t:Ioi (0:ℝ)=>ENNReal.ofReal ((t:ℝ)^k)) from (measurable_subtype_coe.pow_const k).ennreal_ofReal)
      (show Measurable (fun t:Ioi (0:ℝ)=>f (t:ℝ)) from hf.comp measurable_subtype_coe)).trans <|
      lintegral_subtype_comap measurableSet_Ioi (fun t=>ENNReal.ofReal (t^k)*f t)
  change (∫⁻ x:X d,f ‖x‖ ∂μ)=_
  rw [H1,H2,H3,H4,Measure.toSphere_apply_univ,hdim]

/-- Actual punctured-ball radial power integral. The exponent may be
negative, and finiteness is derived from the precise q+d>0 threshold. -/
theorem radial_power_inside {q R:ℝ} (hR:0< R) (hq:0< q+(d:ℝ)) :
    (∫⁻x in {x:X d|0<‖x‖ ∧ ‖x‖< R},ENNReal.ofReal (‖x‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let f:ℝ→ℝ≥0∞:=(Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^q))
  have hf:Measurable f:=((measurable_id.pow_const q).ennreal_ofReal.indicator measurableSet_Ioo)
  have he : (∫⁻x in {x:X d|0<‖x‖ ∧ ‖x‖< R},ENNReal.ofReal (‖x‖^q) ∂volume)=
    ∫⁻x:X d,f ‖x‖ ∂volume := by
    rw [←lintegral_indicator (show MeasurableSet {x:X d|0<‖x‖ ∧ ‖x‖< R} from
      (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const))]
    apply lintegral_congr
    intro x
    change ({x:X d|‖x‖∈Ioo 0 R}).indicator (fun x=>ENNReal.ofReal (‖x‖^q)) x=
      (Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^q)) ‖x‖
    by_cases hx:‖x‖∈Ioo 0 R
    · rw [indicator_of_mem (show x∈{x:X d|‖x‖∈Ioo 0 R} from hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (show x∉{x:X d|‖x‖∈Ioo 0 R} from hx),indicator_of_notMem hx]
  rw [he,radial_lintegral f hf]
  congr 1
  have hh : (fun t:ℝ=>ENNReal.ofReal (t^(d-1))*f t)=
      (Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)) := by
    funext t
    by_cases ht:t∈Ioo 0 R
    · simp [f,indicator_of_mem ht]
    · simp [f,indicator_of_notMem ht]
  rw [hh,lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self,restrict_Ioo_eq_restrict_Ioc]
  have hd:d≠0 := by obtain ⟨i⟩:=‹Nonempty (Fin d)›; exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
  have hI : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 R),
      ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)=ENNReal.ofReal (t^(q+(d:ℝ)-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [←ENNReal.ofReal_mul (pow_nonneg ht.1.le _),←Real.rpow_natCast,
      ←Real.rpow_add ht.1,hcast]
    congr 2
    ring
  rw [lintegral_congr_ae hI]
  have hInt:=truncated_power_integral (p:=q+(d:ℝ)+1) (a:=R) (by linarith) hR.le
  rw [show q+(d:ℝ)+1-2=q+(d:ℝ)-1 by ring,
    show q+(d:ℝ)+1-1=q+(d:ℝ) by ring] at hInt
  exact hInt

/-- True exterior integral of a sufficiently decaying radial power,
including its exact dimension-dependent coefficient. -/
theorem radial_power_outside {q R:ℝ} (hR:0< R) (hq:q+(d:ℝ)<0):
    (∫⁻x in {x:X d|R<‖x‖},ENNReal.ofReal (‖x‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (-R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let f:ℝ→ℝ≥0∞:=(Ioi R).indicator (fun t=>ENNReal.ofReal (t^q))
  have hf:Measurable f:=((measurable_id.pow_const q).ennreal_ofReal.indicator measurableSet_Ioi)
  have he : (∫⁻x in {x:X d|R<‖x‖},ENNReal.ofReal (‖x‖^q) ∂volume)=
    ∫⁻x:X d,f ‖x‖ ∂volume := by
    rw [←lintegral_indicator (show MeasurableSet {x:X d|R<‖x‖} from measurableSet_lt measurable_const measurable_norm)]
    apply lintegral_congr
    intro x
    change ({x:X d|‖x‖∈Ioi R}).indicator (fun x=>ENNReal.ofReal (‖x‖^q)) x=
      (Ioi R).indicator (fun t=>ENNReal.ofReal (t^q)) ‖x‖
    by_cases hx:‖x‖∈Ioi R
    · rw [indicator_of_mem (show x∈{x:X d|‖x‖∈Ioi R} from hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (show x∉{x:X d|‖x‖∈Ioi R} from hx),indicator_of_notMem hx]
  rw [he,radial_lintegral f hf]
  congr 1
  have hh : (fun t:ℝ=>ENNReal.ofReal (t^(d-1))*f t)=
      (Ioi R).indicator (fun t=>ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)) := by
    funext t
    by_cases ht:t∈Ioi R
    · simp [f,indicator_of_mem ht]
    · simp [f,indicator_of_notMem ht]
  rw [hh,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hR.le)]
  have hd:d≠0 := by obtain ⟨i⟩:=‹Nonempty (Fin d)›; exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
  have hI : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioi R),
      ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)=ENNReal.ofReal (t^(q+(d:ℝ)-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0< t:=hR.trans ht
    rw [←ENNReal.ofReal_mul (pow_nonneg ht0.le _),←Real.rpow_natCast,
      ←Real.rpow_add ht0,hcast]
    congr 2
    ring
  rw [lintegral_congr_ae hI,←ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by linarith:q+(d:ℝ)-1 < -1) hR)]
  · rw [integral_Ioi_rpow_of_lt (by linarith:q+(d:ℝ)-1 < -1) hR,
      show q+(d:ℝ)-1+1=q+(d:ℝ) by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hR.trans ht).le _

end
end R17

end

/-! ## R17.PotentialNorm -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialExponent (d:ℕ):ℝ := (d:ℝ)/((d:ℝ)-2⁻¹)

lemma potentialExponent_gt_one (hd:1≤ d) : 1< potentialExponent d := by
  have hd' : (1:ℝ)≤ d:=by exact_mod_cast hd
  unfold potentialExponent
  exact (lt_div_iff₀ (by linarith)).2 (by norm_num <;> linarith)

lemma potentialExponent_identities (hd:1≤ d):
    let p:=potentialExponent d
    (1-(d:ℝ))*p+(d:ℝ)=p/2 ∧ -(d:ℝ)*p+(d:ℝ)= -p/2 := by
  have hd' : (1:ℝ)≤ d:=by exact_mod_cast hd
  dsimp only
  have H : potentialExponent d*((d:ℝ)-2⁻¹)=d :=
    div_mul_cancel₀ _ (by norm_num <;> linarith)
  norm_num at H
  constructor <;> nlinarith [H]

/-- Translation-invariant punctured-ball moment identity centered at any
actual point y, not a formal radial surrogate. -/
theorem radial_power_inside_translate {q R:ℝ} (hR:0< R) (hq:0< q+(d:ℝ))
    (y:X d) :
    (∫⁻x in {x:X d|0<‖x-y‖ ∧ ‖x-y‖< R},ENNReal.ofReal (‖x-y‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let F:X d→ℝ≥0∞:=({x:X d|0<‖x‖ ∧ ‖x‖< R} : Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x‖^q))
  have hF : Measurable F := (measurable_norm.pow_const q).ennreal_ofReal.indicator
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))
  have hmeas : MeasurableSet {x:X d|0<‖x-y‖ ∧ ‖x-y‖< R}:=
    (measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const)
  rw [←lintegral_indicator hmeas]
  change (∫⁻ x:X d,({x:X d|0<‖x-y‖ ∧ ‖x-y‖< R}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x ∂volume)=_
  have he : (fun x:X d=>({x:X d|0<‖x-y‖ ∧ ‖x-y‖< R}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x)=(fun x=>F (x+(-y))) := by
    funext x
    unfold F
    simp only [sub_eq_add_neg]
    by_cases hx : 0<‖x + -y‖ ∧ ‖x + -y‖< R
    · rw [indicator_of_mem (show x∈{x:X d|0<‖x+ -y‖∧‖x+ -y‖< R} from hx)]
      rw [indicator_of_mem (show x+ -y∈{x:X d|0<‖x‖∧‖x‖< R} from hx)]
    · rw [indicator_of_notMem (show x∉{x:X d|0<‖x+ -y‖∧‖x+ -y‖< R} from hx)]
      rw [indicator_of_notMem (show x+ -y∉{x:X d|0<‖x‖∧‖x‖< R} from hx)]
  rw [he]
  have H := (measurePreserving_add_right (volume:Measure (X d)) (-y)).lintegral_comp_emb
    (measurableEmbedding_addRight _) F
  change (∫⁻x:X d,F (x+ -y) ∂volume)=∫⁻x:X d,F x ∂volume at H
  rw [H]
  unfold F
  rw [lintegral_indicator (show MeasurableSet {x:X d|0<‖x‖∧‖x‖< R} from
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))]
  exact radial_power_inside hR hq

/-- Translation-invariant exterior radial power integral. -/
theorem radial_power_outside_translate {q R:ℝ} (hR:0< R) (hq:q+(d:ℝ)<0)
    (y:X d) :
    (∫⁻x in {x:X d|R<‖x-y‖},ENNReal.ofReal (‖x-y‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (-R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let F:X d→ℝ≥0∞:=({x:X d|R<‖x‖}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x‖^q))
  have hmeas : MeasurableSet {x:X d|R<‖x-y‖}:=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm
  rw [←lintegral_indicator hmeas]
  have he : (fun x:X d=>({x:X d|R<‖x-y‖}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x)=(fun x=>F (x+(-y))) := by
    funext x
    unfold F
    simp only [sub_eq_add_neg]
    by_cases hx : R<‖x + -y‖
    · rw [indicator_of_mem (show x∈{x:X d|R<‖x+ -y‖} from hx)]
      rw [indicator_of_mem (show x+ -y∈{x:X d|R<‖x‖} from hx)]
    · rw [indicator_of_notMem (show x∉{x:X d|R<‖x+ -y‖} from hx)]
      rw [indicator_of_notMem (show x+ -y∉{x:X d|R<‖x‖} from hx)]
  rw [he]
  have H := (measurePreserving_add_right (volume:Measure (X d)) (-y)).lintegral_comp_emb
    (measurableEmbedding_addRight _) F
  change (∫⁻x:X d,F (x+ -y) ∂volume)=∫⁻x:X d,F x ∂volume at H
  rw [H]
  unfold F
  rw [lintegral_indicator (show MeasurableSet {x:X d|R<‖x‖} from
    measurableSet_lt measurable_const measurable_norm)]
  exact radial_power_outside hR hq

end
end R17

end

/-! ## R17.CenterAveraging -/

@[expose] public section

namespace R17
open MeasureTheory Metric Set Real Filter
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A literal center in the admissible closed ball gives an available
average, using the rescaled center parameter. -/
theorem band_ge_center {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ}
    (hJ:IsCompact J) (α:ℝ) (x c:X d) {r:ℝ} (hr:0< r) (hrJ:r∈J)
    (h:‖x-c‖≤ r*α) :
    unitAvg g c r≤ signedBand J α g x := by
  let b:=r⁻¹ • (x-c)
  have hb:‖b‖≤α:=by
    dsimp [b]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr h
  have Hp : (r,b)∈bandParam J α := ⟨hrJ,by simpa [mem_closedBall,dist_zero_right] using hb⟩
  have he : x-r • b=c := by simp [b,smul_smul,hr.ne']
  have H:=band_ge_value g hg hJ α x Hp
  simpa [bandValue,he] using H

/-- Genuine center trajectory for the source's smoothing velocities. -/
def velocity (w b : X d) (ε:ℝ) (z:X d) : X d:=w+ε • (b-z)

/-- Pointwise difference of ACTUAL band values controls the moving-center
difference, then the literal derivative integral. This proves the
path geometry/FTC part of §3 for every admissible averaging velocity. -/
theorem band_move_one_velocity {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {α r t ε:ℝ}
    (hr:0< r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    {x b w z:X d} (hb:‖b‖≤α) (hz:‖z‖≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r) :
    (intervalIntegral (fun l : ℝ=>unitAvgDerivative g
        ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume) ≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  rw [←unitAvg_move_FTC hg hS]
  apply sub_le_sub _ (le_of_eq hm)
  apply band_ge_center hg.continuous hJ α _ _ hr hrJ
  have H:=translated_center_admissible hr he ht hle hb hz (w:=w)
  have hh : x+t • w-(x-r • b+t • velocity w b ε z)=
      r • b+t • w-t • (w+ε • (b-z)) := by unfold velocity; abel
  rw [hh]
  exact H

/-- Probability average over a true nonempty compact interior center ball.
This law is a genuine restricted normalized Lebesgue measure. -/
def centerLaw (d:ℕ) (ρ:ℝ):Measure (X d) :=
  (volume (closedBall (0:X d) ρ))⁻¹ • volume.restrict (closedBall 0 ρ)

theorem centerLaw_probability (d:ℕ) {ρ:ℝ} (hρ:0<ρ) :
    IsProbabilityMeasure (centerLaw d ρ) := by
  constructor
  unfold centerLaw
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  have hp : volume (closedBall (0:X d) ρ)≠0 :=
    ((measure_ball_pos (volume:Measure (X d)) 0 hρ).trans_le
      (measure_mono ball_subset_closedBall)).ne'
  exact ENNReal.inv_mul_cancel hp measure_closedBall_lt_top.ne

theorem centerLaw_ae_mem (d:ℕ) (ρ:ℝ) :
    ∀ᵐ z ∂centerLaw d ρ, z∈closedBall (0:X d) ρ := by
  unfold centerLaw
  have h : ∀ᵐ z ∂(volume : Measure (X d)).restrict (closedBall 0 ρ), z∈closedBall 0 ρ :=
    ae_restrict_mem measurableSet_closedBall
  exact Measure.ae_smul_measure h _

/-- Actual shifted average inequality integrated over a probability law
of admissible interior points. This is a theorem for the continuum
center band itself, no assumed maximal gradient inequality. -/
theorem band_move_probability {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {α r t ε:ℝ}
    (hr:0< r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    {x b w:X d} (hb:‖b‖≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r)
    (ν:Measure (X d)) [IsProbabilityMeasure ν]
    (hz:∀ᵐ z ∂ν,‖z‖≤α) :
    (∫ z, intervalIntegral (fun l : ℝ=>unitAvgDerivative g
        ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume ∂ν) ≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  have H : (fun z:X d=>intervalIntegral (fun l : ℝ=>unitAvgDerivative g
      ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume) =
    fun z=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-unitAvg g (x-r • b) r := by
    funext z
    exact (unitAvg_move_FTC hg hS (x-r • b) (velocity w b ε z) r t).symm
  rw [H]
  -- actual boundedness of g supplies integrability for any probability law
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hg.continuous
  have hB0 : 0≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hAvg : ∀ c:X d, |unitAvg g c r|≤ B := by
    intro c
    unfold unitAvg R136.ballAvg
    rw [abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
    apply (div_le_iff₀ (unitVolume_real_pos d)).mpr
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hM : (∫ u in ball (0:X d) 1,‖g (c+r • u)‖ ∂volume)≤
        ∫ _u in ball (0:X d) 1,B ∂volume := by
      apply setIntegral_mono_on
      · have hgC : Continuous (fun u : X d => g (c+r • u)) := hg.continuous.comp (by fun_prop)
        exact (hgC.norm.continuousOn.integrableOn_compact
            (isCompact_closedBall (0:X d) 1)).mono_set ball_subset_closedBall
      · exact integrableOn_const measure_ball_lt_top.ne
      · exact measurableSet_ball
      · exact fun u _=>hB _
    simpa [setIntegral_const,smul_eq_mul,Measure.real_def,mul_comm] using hM
  have hC : Continuous (fun z:X d=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-
      unitAvg g (x-r • b) r) := by
    apply Continuous.sub _ continuous_const
    exact (continuous_unitAvg g hg.continuous).comp
      (show Continuous (fun z:X d=>((x-r • b)+t • velocity w b ε z,r)) by unfold velocity;fun_prop)
  have hI : Integrable (fun z:X d=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-
      unitAvg g (x-r • b) r) ν := by
    apply (integrable_const (2*B)).mono' hC.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hAvg ((x-r • b)+t • velocity w b ε z),hAvg (x-r • b)])
  have hmon : ∀ᵐ z ∂ν,unitAvg g ((x-r • b)+t • velocity w b ε z) r-
        unitAvg g (x-r • b) r ≤ signedBand J α g (x+t • w)-signedBand J α g x := by
    filter_upwards [hz] with z hz'
    rw [unitAvg_move_FTC hg hS]
    exact band_move_one_velocity hg hS hJ hr hrJ ht he hle hb hz' hm
  simpa [integral_const, Measure.real_def,measure_univ,ENNReal.toReal_one] using integral_mono_ae hI (integrable_const _) hmon

end
end R17

end

/-! ## R17.KernelTranslation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

lemma integral_translate_abs_eq (f:X d→ℝ) (h:X d):
    (∫ x,|f (x+h)| ∂volume)=∫ x,|f x| ∂volume := by
  exact (measurePreserving_add_right (volume:Measure (X d)) h).integral_comp
    (measurableEmbedding_addRight _) (fun x=>|f x|)

/-- Actual L¹ translation modulus of a compactly supported Lipschitz density.
Both the small-translation and large-translation bounds hold globally. -/
theorem compact_lip_L1_translation {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) :
    ∃ C:ℝ,0≤ C ∧ ∀ h:X d,
      (∫ x,|f (x+h)-f x| ∂volume)≤ C*min 1 ‖h‖ := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  let W:=closedBall (0:X d) (R+1)
  let C₁:ℝ:=(volume W).toReal*(K:ℝ)
  let C₂:ℝ:=2*∫ x,|f x| ∂volume
  have h1 : 0≤ C₁:=mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg
  have h2 :0≤ C₂:=mul_nonneg (by norm_num) (integral_nonneg fun _=>abs_nonneg _)
  refine ⟨max C₁ C₂,h1.trans (le_max_left _ _),?_⟩
  intro h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun x=>f (x+h)) volume :=
    ((measurePreserving_add_right (volume:Measure (X d)) h).integrable_comp_emb
      (measurableEmbedding_addRight _)).mpr hfi
  have hdiff:Integrable (fun x=>|f (x+h)-f x|) volume := (hi.sub hfi).abs
  by_cases hh:‖h‖≤1
  · rw [min_eq_right hh]
    have hs : ∀ x, |f (x+h)-f x|≤ W.indicator (fun _=>(K:ℝ)*‖h‖) x := by
      intro x
      by_cases hx:x∈W
      · rw [indicator_of_mem hx]
        exact by simpa [Real.dist_eq,dist_eq_norm] using hf.dist_le_mul (x+h) x
      · rw [indicator_of_notMem hx]
        have hn : R+1<‖x‖ := lt_of_not_ge (by intro H;apply hx;simpa [W] using H)
        have hxR : x∉closedBall (0:X d) R := by
          intro H
          have h' : ‖x‖≤ R:=by simpa using H
          linarith
        have hyR : x+h∉closedBall (0:X d) R := by
          intro H
          have h':‖x+h‖≤ R:=by simpa using H
          have ht:‖x‖≤‖x+h‖+‖h‖:=by simpa using norm_sub_le (x+h) h
          linarith
        have hx0 : f x=0 := by
          by_contra hfn
          exact hxR (hR (subset_tsupport f hfn))
        have hy0 : f (x+h)=0 := by
          by_contra hfn
          exact hyR (hR (subset_tsupport f hfn))
        simp [hx0,hy0]
    have hI : Integrable (W.indicator (fun _=>(K:ℝ)*‖h‖)) volume := by
      rw [integrable_indicator_iff (show MeasurableSet W from measurableSet_closedBall)]
      exact integrableOn_const measure_closedBall_lt_top.ne
    have hmono:=integral_mono hdiff hI hs
    rw [integral_indicator (show MeasurableSet W from measurableSet_closedBall),setIntegral_const,
      smul_eq_mul] at hmono
    have H:(∫ x,|f (x+h)-f x| ∂volume)≤ C₁*‖h‖:=by
      simpa [C₁,Measure.real_def,mul_assoc] using hmono
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [min_eq_left (le_of_not_ge hh),mul_one]
    have hmono := integral_mono hdiff (hi.abs.add hfi.abs) (fun x=>abs_sub _ _)
    change (∫ x,|f (x+h)-f x| ∂volume)≤(∫ x,|f (x+h)|+|f x| ∂volume) at hmono
    rw [integral_add hi.abs hfi.abs,integral_translate_abs_eq] at hmono
    exact (show (∫ x,|f (x+h)-f x| ∂volume)≤ C₂ by dsimp [C₂];linarith).trans (le_max_right _ _)

/-- Actual spatial kernel after averaging translations in a centre
velocity. κ can be discontinuous; compact Lipschitz density permits
the needed translated-kernel estimate without differentiating κ. -/
def centerKernel (f κ:X d→ℝ) (u:ℝ) (y:X d):ℝ :=
    ∫ z,f z*κ (y+u • z) ∂volume

theorem centerKernel_shift_identity (f κ:X d→ℝ) {u:ℝ} (hu:u≠0)
    (y h:X d):
    centerKernel f κ u (y+h)=∫ z,f (z-u⁻¹ • h)*κ (y+u • z) ∂volume := by
  let k:=u⁻¹ • h
  let H:X d→ℝ:=fun z=>f (z-k)*κ (y+u • z)
  have hc : (fun z=>f z*κ (y+h+u • z))=(fun z=>H (z+k)) := by
    funext z
    dsimp [H,k]
    rw [add_sub_cancel_right,smul_add,smul_smul,mul_inv_cancel₀ hu,one_smul]
    congr 1
    abel
  unfold centerKernel
  rw [hc]
  exact (measurePreserving_add_right (volume:Measure (X d)) k).integral_comp
    (measurableEmbedding_addRight _) H

theorem centerKernel_integrable {f κ:X d→ℝ} {B:ℝ} (hB:0≤ B)
    (hκ:Measurable κ) (hKb:∀z,‖κ z‖≤ B) (hf:Integrable f volume)
    (u:ℝ) (y:X d):
    Integrable (fun z=>f z*κ (y+u • z)) volume := by
  apply (hf.norm.mul_const B).mono'
  · exact (hf.aestronglyMeasurable.mul (hκ.comp (by fun_prop)).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)

theorem centerKernel_modulus {f κ:X d→ℝ} {K:ℝ≥0} {B:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀ y,‖κ y‖≤ B) :
    ∃ C:ℝ,0≤ C ∧ ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤
        B*C*min 1 (‖h‖/|u|) := by
  obtain ⟨C,hC,hmod⟩ := compact_lip_L1_translation hf hS
  refine ⟨C,hC,?_⟩
  intro u hu y h
  rw [centerKernel_shift_identity f κ hu,centerKernel]
  let k:=u⁻¹ • h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun z=>f (z-k)) volume := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      ((measurePreserving_add_right (volume:Measure (X d)) (-k)).integrable_comp_emb
        (measurableEmbedding_addRight _)).mpr hfi
  have h1:=centerKernel_integrable hB hκ hKb hi u y
  have h2:=centerKernel_integrable hB hκ hKb hfi u y
  rw [←integral_sub h1 h2,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI : Integrable (fun z=>|f (z-k)-f z| *B) volume :=
    (hi.sub hfi).abs.mul_const B
  have hdiff:Integrable (fun z=>‖f (z-k)*κ (y+u • z)-f z*κ (y+u • z)‖) volume :=
    (h1.sub h2).norm
  have hm:=integral_mono hdiff hI (fun z=>by
    rw [←sub_mul,norm_mul,Real.norm_eq_abs (f (z-k)-f z)]
    exact mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _))
  rw [integral_mul_const] at hm
  have he : ‖-k‖=‖h‖/|u| := by
    dsimp [k]
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]
  have hh := hmod (-k)
  rw [he] at hh
  have H := mul_le_mul_of_nonneg_right hh hB
  have heq : (fun z=>|f (z+-k)-f z|)=(fun z=>|f (z-k)-f z|) := by funext z;simp only [sub_eq_add_neg]
  rw [heq] at H
  exact hm.trans (by linarith)

end
end R17

end

/-! ## R17.SweptKernel -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

/-- Total-mass size bound, using actual Bochner integral and no regularity
of the averaging kernel except measurable boundedness. -/
theorem centerKernel_abs_le {f κ:X d→ℝ} {B:ℝ}
    (hf:Integrable f volume) (hκ:Measurable κ) (hB:0≤ B) (hKb:∀ y,‖κ y‖≤ B)
    (u:ℝ) (y:X d) :
    |centerKernel f κ u y|≤ B*(∫ z,‖f z‖ ∂volume) := by
  rw [←Real.norm_eq_abs,centerKernel]
  have hI:=centerKernel_integrable hB hκ hKb hf u y
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm := integral_mono hI.norm (hf.norm.mul_const B) (fun z=>by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _))
  rw [integral_mul_const,mul_comm] at hm
  exact hm

lemma centerKernel_measurable_param {f κ:X d→ℝ} (hf:Measurable f) (hκ:Measurable κ):
    Measurable (fun p:ℝ×X d=>centerKernel f κ p.1 p.2) := by
  have h : Measurable (fun q:(ℝ×X d)×X d=> f q.2*κ (q.1.2+q.1.1 • q.2)) := by
    exact (hf.comp measurable_snd).mul (hκ.comp (by fun_prop))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The literal kernel integrated along admissible trajectories, with
signed centre velocity already absorbed in v. -/
def sweptKernel (f κ:X d→ℝ) (ε:ℝ) (v y:X d) (t:ℝ):ℝ :=
  ∫ l in Ioc 0 t,centerKernel f κ (ε*l) (y+l • v) ∂volume

lemma sweptKernel_integrable {f κ:X d→ℝ} {B:ℝ} (hf:Integrable f volume)
    (hfm:Measurable f) (hκ:Measurable κ) (hB:0≤ B) (hKb:∀y,‖κ y‖≤ B)
    (ε:ℝ) (v y:X d) (t:ℝ):
    IntegrableOn (fun l:ℝ=>centerKernel f κ (ε*l) (y+l • v)) (Ioc 0 t) volume := by
  apply (integrableOn_const (C:=B*(∫z,‖f z‖ ∂volume)) measure_Ioc_lt_top.ne).mono'
  · exact ((centerKernel_measurable_param hfm hκ).comp
      (show Measurable (fun l:ℝ=>(ε*l,y+l • v)) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun l=>by
      rw [Real.norm_eq_abs];exact centerKernel_abs_le hf hκ hB hKb (ε*l) _

/-- Uniform one-half-Hölder modulus of the actual time-integrated
centre-smoothed kernel. The proof splits at λ=√‖h‖ (equivalent to the
source's min(1,‖h‖/λ) integral), and uses no fictitious derivative of κ. -/
theorem sweptKernel_half_holder {f κ:X d→ℝ} {K:ℝ≥0} {B ε:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀y,‖κ y‖≤ B) (he:0<ε):
    ∃ C:ℝ,0≤ C ∧ ∀ v y h:X d,∀{t:ℝ},0≤ t → t≤1 →
      |sweptKernel f κ ε v (y+h) t-sweptKernel f κ ε v y t|≤
      B*C*(1+ε⁻¹)*Real.sqrt ‖h‖ := by
  obtain ⟨C,hC,hmod⟩:=centerKernel_modulus hf hS hκ hB hKb
  refine ⟨C,hC,?_⟩
  intro v y h t ht ht1
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hfm := hf.continuous.measurable
  let A:ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+h+l • v)
  let A':ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+l • v)
  have hI := sweptKernel_integrable hfi hfm hκ hB hKb ε v (y+h) t
  have hI' := sweptKernel_integrable hfi hfm hκ hB hKb ε v y t
  let ρ:=Real.sqrt ‖h‖
  have hρ:0≤ρ:=Real.sqrt_nonneg _
  have hρ2:ρ^2=‖h‖:=Real.sq_sqrt (norm_nonneg _)
  let F:ℝ→ℝ:=fun l=>(Ioc 0 ρ).indicator (fun _=>B*C) l+B*C*(ρ/ε)
  have hF : IntegrableOn F (Ioc 0 t) volume := by
    apply Integrable.add
    · apply Integrable.integrableOn
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · exact integrableOn_const measure_Ioc_lt_top.ne
  have hdom : ∀ l∈Ioc 0 t,‖A l-A' l‖≤ F l := by
    intro l hl
    have hlp:0< l:=hl.1
    have he' : 0<ε*l:=mul_pos he hlp
    have HH := hmod he'.ne' (y+l • v) h
    rw [show y+l • v+h=y+h+l • v by abel,abs_of_pos he'] at HH
    change |A l-A' l|≤_ at HH
    rw [Real.norm_eq_abs]
    refine HH.trans ?_
    by_cases hx:l≤ρ
    · dsimp [F]
      rw [indicator_of_mem (show l∈Ioc 0 ρ from ⟨hlp,hx⟩)]
      have H := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (‖h‖/(ε*l))) (mul_nonneg hB hC)
      linarith [mul_nonneg (mul_nonneg hB hC) (div_nonneg hρ he.le)]
    · dsimp [F]
      rw [indicator_of_notMem (show l∉Ioc 0 ρ from fun h=>hx h.2),zero_add]
      have H : ‖h‖/(ε*l)≤ρ/ε:=by
        apply (div_le_div_iff₀ he' he).mpr
        rw [←hρ2]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) (mul_nonneg he.le hρ)]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans H) (mul_nonneg hB hC)
  have hm:=setIntegral_mono_on (hI.sub hI').norm hF measurableSet_Ioc hdom
  unfold sweptKernel
  rw [←integral_sub hI hI',←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (hm.trans ?_)
  have hcut : (∫ l in Ioc 0 t,(Ioc 0 ρ).indicator (fun _=>B*C) l ∂volume)≤ B*C*ρ := by
    have hJ: Integrable ((Ioc 0 ρ).indicator (fun _=>B*C)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    have hp:0≤ᵐ[(volume:Measure ℝ)] (Ioc 0 ρ).indicator (fun _=>B*C) :=
      Eventually.of_forall fun l=>indicator_nonneg (fun _ _=>mul_nonneg hB hC) l
    have H := setIntegral_le_integral (s:=Ioc 0 t) hJ hp
    have Htot:(∫ x,(Ioc 0 ρ).indicator (fun _=>B*C) x ∂volume)=B*C*ρ := by
      rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real_def,
        Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ρ-0),sub_zero,smul_eq_mul]
      ring
    exact H.trans_eq Htot
  have hconst : (∫ _l in Ioc 0 t,B*C*(ρ/ε) ∂volume)≤ B*C*(ρ/ε) := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ t-0),sub_zero,
      smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) ht1
  unfold F
  rw [integral_add]
  · have heq : B*C*(1+ε⁻¹)*ρ=B*C*ρ+B*C*(ρ/ε) := by ring
    rw [heq];linarith
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  · exact integrableOn_const measure_Ioc_lt_top.ne

end
end R17

end

/-! ## R17.KernelExplicit -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

/-- Explicit modulus constant controlled by the real support radius,
Lipschitz modulus and L¹ norm; this is essential for uniformity across
the actual maximizing centers and velocities. -/
def translationConstant (f:X d→ℝ) (K:ℝ≥0) (R:ℝ):ℝ :=
  max ((volume (closedBall (0:X d) (R+1))).toReal*(K:ℝ)) (2*∫ x,|f x| ∂volume)

theorem compact_lip_L1_translation_explicit {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (R:ℝ) (hR:tsupport f⊆closedBall 0 R) :
    ∀ h:X d,
      (∫ x,|f (x+h)-f x| ∂volume)≤ translationConstant f K R*min 1 ‖h‖ := by
  let W:=closedBall (0:X d) (R+1)
  let C₁:ℝ:=(volume W).toReal*(K:ℝ)
  let C₂:ℝ:=2*∫ x,|f x| ∂volume
  change ∀ h:X d, (∫ x,|f (x+h)-f x| ∂volume)≤ max C₁ C₂*min 1 ‖h‖
  intro h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun x=>f (x+h)) volume :=
    ((measurePreserving_add_right (volume:Measure (X d)) h).integrable_comp_emb
      (measurableEmbedding_addRight _)).mpr hfi
  have hdiff:Integrable (fun x=>|f (x+h)-f x|) volume := (hi.sub hfi).abs
  by_cases hh:‖h‖≤1
  · rw [min_eq_right hh]
    have hs : ∀ x, |f (x+h)-f x|≤ W.indicator (fun _=>(K:ℝ)*‖h‖) x := by
      intro x
      by_cases hx:x∈W
      · rw [indicator_of_mem hx]
        exact by simpa [Real.dist_eq,dist_eq_norm] using hf.dist_le_mul (x+h) x
      · rw [indicator_of_notMem hx]
        have hn : R+1<‖x‖ := lt_of_not_ge (by intro H;apply hx;simpa [W] using H)
        have hxR : x∉closedBall (0:X d) R := by
          intro H
          have h' : ‖x‖≤ R:=by simpa using H
          linarith
        have hyR : x+h∉closedBall (0:X d) R := by
          intro H
          have h':‖x+h‖≤ R:=by simpa using H
          have ht:‖x‖≤‖x+h‖+‖h‖:=by simpa using norm_sub_le (x+h) h
          linarith
        have hx0 : f x=0 := by
          by_contra hfn
          exact hxR (hR (subset_tsupport f hfn))
        have hy0 : f (x+h)=0 := by
          by_contra hfn
          exact hyR (hR (subset_tsupport f hfn))
        simp [hx0,hy0]
    have hI : Integrable (W.indicator (fun _=>(K:ℝ)*‖h‖)) volume := by
      rw [integrable_indicator_iff (show MeasurableSet W from measurableSet_closedBall)]
      exact integrableOn_const measure_closedBall_lt_top.ne
    have hmono:=integral_mono hdiff hI hs
    rw [integral_indicator (show MeasurableSet W from measurableSet_closedBall),setIntegral_const,
      smul_eq_mul] at hmono
    have H:(∫ x,|f (x+h)-f x| ∂volume)≤ C₁*‖h‖:=by
      simpa [C₁,Measure.real_def,mul_assoc] using hmono
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [min_eq_left (le_of_not_ge hh),mul_one]
    have hmono := integral_mono hdiff (hi.abs.add hfi.abs) (fun x=>abs_sub _ _)
    change (∫ x,|f (x+h)-f x| ∂volume)≤(∫ x,|f (x+h)|+|f x| ∂volume) at hmono
    rw [integral_add hi.abs hfi.abs,integral_translate_abs_eq] at hmono
    exact (show (∫ x,|f (x+h)-f x| ∂volume)≤ C₂ by dsimp [C₂];linarith).trans (le_max_right _ _)

theorem centerKernel_modulus_explicit {f κ:X d→ℝ} {K:ℝ≥0} {B:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀ y,‖κ y‖≤ B) :
    ∀ (R:ℝ),tsupport f⊆closedBall 0 R → ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤
        B*translationConstant f K R*min 1 (‖h‖/|u|) := by
  intro R hR
  have hmod:=compact_lip_L1_translation_explicit hf hS R hR
  intro u hu y h
  rw [centerKernel_shift_identity f κ hu,centerKernel]
  let k:=u⁻¹ • h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun z=>f (z-k)) volume := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      ((measurePreserving_add_right (volume:Measure (X d)) (-k)).integrable_comp_emb
        (measurableEmbedding_addRight _)).mpr hfi
  have h1:=centerKernel_integrable hB hκ hKb hi u y
  have h2:=centerKernel_integrable hB hκ hKb hfi u y
  rw [←integral_sub h1 h2,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI : Integrable (fun z=>|f (z-k)-f z| *B) volume :=
    (hi.sub hfi).abs.mul_const B
  have hdiff:Integrable (fun z=>‖f (z-k)*κ (y+u • z)-f z*κ (y+u • z)‖) volume :=
    (h1.sub h2).norm
  have hm:=integral_mono hdiff hI (fun z=>by
    rw [←sub_mul,norm_mul,Real.norm_eq_abs (f (z-k)-f z)]
    exact mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _))
  rw [integral_mul_const] at hm
  have he : ‖-k‖=‖h‖/|u| := by
    dsimp [k]
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]
  have hh := hmod (-k)
  rw [he] at hh
  have H := mul_le_mul_of_nonneg_right hh hB
  have heq : (fun z=>|f (z+-k)-f z|)=(fun z=>|f (z-k)-f z|) := by funext z;simp only [sub_eq_add_neg]
  rw [heq] at H
  exact hm.trans (by linarith)


theorem sweptKernel_half_holder_explicit {f κ:X d→ℝ} {K:ℝ≥0} {B ε:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀y,‖κ y‖≤ B) (he:0<ε):
    ∀ (R:ℝ),tsupport f⊆closedBall 0 R → ∀ v y h:X d,∀{t:ℝ},0≤ t → t≤1 →
      |sweptKernel f κ ε v (y+h) t-sweptKernel f κ ε v y t|≤
      B*translationConstant f K R*(1+ε⁻¹)*Real.sqrt ‖h‖ := by
  intro R hR
  let C:=translationConstant f K R
  have hC:0≤ C := by
    dsimp [C,translationConstant]
    exact (mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg).trans (le_max_left _ _)
  have hmod : ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤ B*C*min 1 (‖h‖/|u|) :=
    centerKernel_modulus_explicit hf hS hκ hB hKb R hR
  intro v y h t ht ht1
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hfm := hf.continuous.measurable
  let A:ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+h+l • v)
  let A':ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+l • v)
  have hI := sweptKernel_integrable hfi hfm hκ hB hKb ε v (y+h) t
  have hI' := sweptKernel_integrable hfi hfm hκ hB hKb ε v y t
  let ρ:=Real.sqrt ‖h‖
  have hρ:0≤ρ:=Real.sqrt_nonneg _
  have hρ2:ρ^2=‖h‖:=Real.sq_sqrt (norm_nonneg _)
  let F:ℝ→ℝ:=fun l=>(Ioc 0 ρ).indicator (fun _=>B*C) l+B*C*(ρ/ε)
  have hF : IntegrableOn F (Ioc 0 t) volume := by
    apply Integrable.add
    · apply Integrable.integrableOn
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · exact integrableOn_const measure_Ioc_lt_top.ne
  have hdom : ∀ l∈Ioc 0 t,‖A l-A' l‖≤ F l := by
    intro l hl
    have hlp:0< l:=hl.1
    have he' : 0<ε*l:=mul_pos he hlp
    have HH := hmod he'.ne' (y+l • v) h
    rw [show y+l • v+h=y+h+l • v by abel,abs_of_pos he'] at HH
    change |A l-A' l|≤_ at HH
    rw [Real.norm_eq_abs]
    refine HH.trans ?_
    by_cases hx:l≤ρ
    · dsimp [F]
      rw [indicator_of_mem (show l∈Ioc 0 ρ from ⟨hlp,hx⟩)]
      have H := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (‖h‖/(ε*l))) (mul_nonneg hB hC)
      linarith [mul_nonneg (mul_nonneg hB hC) (div_nonneg hρ he.le)]
    · dsimp [F]
      rw [indicator_of_notMem (show l∉Ioc 0 ρ from fun h=>hx h.2),zero_add]
      have H : ‖h‖/(ε*l)≤ρ/ε:=by
        apply (div_le_div_iff₀ he' he).mpr
        rw [←hρ2]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) (mul_nonneg he.le hρ)]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans H) (mul_nonneg hB hC)
  have hm:=setIntegral_mono_on (hI.sub hI').norm hF measurableSet_Ioc hdom
  unfold sweptKernel
  rw [←integral_sub hI hI',←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (hm.trans ?_)
  have hcut : (∫ l in Ioc 0 t,(Ioc 0 ρ).indicator (fun _=>B*C) l ∂volume)≤ B*C*ρ := by
    have hJ: Integrable ((Ioc 0 ρ).indicator (fun _=>B*C)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    have hp:0≤ᵐ[(volume:Measure ℝ)] (Ioc 0 ρ).indicator (fun _=>B*C) :=
      Eventually.of_forall fun l=>indicator_nonneg (fun _ _=>mul_nonneg hB hC) l
    have H := setIntegral_le_integral (s:=Ioc 0 t) hJ hp
    have Htot:(∫ x,(Ioc 0 ρ).indicator (fun _=>B*C) x ∂volume)=B*C*ρ := by
      rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real_def,
        Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ρ-0),sub_zero,smul_eq_mul]
      ring
    exact H.trans_eq Htot
  have hconst : (∫ _l in Ioc 0 t,B*C*(ρ/ε) ∂volume)≤ B*C*(ρ/ε) := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ t-0),sub_zero,
      smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) ht1
  unfold F
  rw [integral_add]
  · have heq : B*C*(1+ε⁻¹)*ρ=B*C*ρ+B*C*(ρ/ε) := by ring
    rw [heq];linarith
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  · exact integrableOn_const measure_Ioc_lt_top.ne

end
end R17

end

/-! ## R17.PotentialKernel -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual segment representation kernel of source §5.3. This definition
uses a fixed spatial bump, not the more convenient translation-invariant
approximation; its singularity on the diagonal is harmless. -/
def potentialIntegral (ψ:X d→ℝ) (x y:X d):ℝ :=
    ∫ t in Ioc (0:ℝ) 1, t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x)) ∂volume

def potentialKernel (ψ:X d→ℝ) (x y:X d):X d :=
    potentialIntegral ψ x y • (x-y)

lemma potentialIntegral_measurable {ψ:X d→ℝ} (hψ:Measurable ψ):
    Measurable (fun p:X d×X d=>potentialIntegral ψ p.1 p.2) := by
  have H:Measurable (fun p:(X d×X d)×ℝ=>p.2^(-(d:ℝ)-1)*
      ψ (p.1.1+p.2⁻¹ • (p.1.2-p.1.1))) :=
    (measurable_snd.pow_const _).mul (hψ.comp (measurable_fst.fst.add
      (measurable_snd.inv.smul (measurable_fst.snd.sub measurable_fst.fst))))
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 1))).measurable

lemma potentialKernel_measurable {ψ:X d→ℝ} (hψ:Measurable ψ):
    Measurable (fun p:X d×X d=>potentialKernel ψ p.1 p.2) :=
  (potentialIntegral_measurable hψ).smul (measurable_fst.sub measurable_snd)

/-- A genuinely integrable improper kernel integral controlled from a
strict cutoff. This avoids invoking an integrable representation
before the singularity has been dealt with. -/
lemma cutoff_integral_bound {F:ℝ→ℝ} (hF:Measurable F) {a q B:ℝ}
    (ha:0< a) (hq:q< -1) (hB:0≤ B)
    (hz:∀t∈Ioc (0:ℝ) 1,t≤ a→F t=0)
    (hb:∀t∈Ioc (0:ℝ) 1,a< t→|F t|≤ B*t^q) :
    IntegrableOn F (Ioc (0:ℝ) 1) volume ∧
    |∫ t in Ioc (0:ℝ) 1,F t ∂volume|≤ B*(-a^(q+1)/(q+1)) := by
  let G:ℝ→ℝ:=(Ioi a).indicator (fun t=>B*t^q)
  have hGi:Integrable G volume:=by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt hq ha).const_mul B
  have hGn:∀t,0≤ G t:=fun t=>indicator_nonneg (fun v hv=>mul_nonneg hB (Real.rpow_nonneg (ha.trans (show a< v from hv)).le _)) t
  have hdom : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),‖F t‖≤ G t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    by_cases h:a< t
    · rw [show G t=B*t^q from indicator_of_mem h _]
      exact hb t ht h
    · rw [hz t ht (le_of_not_gt h),abs_zero]
      exact hGn t
  have hFi:IntegrableOn F (Ioc (0:ℝ) 1) volume:=hGi.integrableOn.mono' hF.aestronglyMeasurable hdom
  refine ⟨hFi,?_⟩
  have H := (norm_integral_le_integral_norm F).trans (integral_mono_ae hFi.norm hGi.integrableOn hdom)
  rw [Real.norm_eq_abs] at H
  refine H.trans ?_
  calc
    (∫ t in Ioc (0:ℝ) 1,G t ∂volume)≤∫ t,G t ∂volume :=
      setIntegral_le_integral hGi (Eventually.of_forall hGn)
    _ = B*(-a^(q+1)/(q+1)) := by
      unfold G
      rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_Ioi_rpow_of_lt hq ha]

lemma potential_bump_zero {ψ:X d→ℝ} {R:ℝ}
    (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R) {x y:X d}
    (hx:‖x‖≤ R) {t a:ℝ} (ht:0< t) (hta:t≤ a)
    (hcut:2*R*a<‖x-y‖) : ψ (x+t⁻¹ • (y-x))=0 := by
  by_contra hne
  have hs:=hS (subset_tsupport ψ hne)
  have hnorm : ‖x+t⁻¹ • (y-x)‖≤ R := by simpa using hs
  have H := norm_sub_le (x+t⁻¹ • (y-x)) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),norm_sub_rev] at H
  have H' : t⁻¹*‖x-y‖≤2*R := by linarith
  rw [inv_mul_eq_div,div_le_iff₀ ht] at H'
  exact (not_lt_of_ge (H'.trans (mul_le_mul_of_nonneg_left hta (by positivity)))) hcut

/-- Scalar coefficient has the exact r^{-d} bound from the actual
fixed bump and nonzero-distance lower time cutoff. -/
lemma potentialIntegral_estimate {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y:X d} (hx:‖x‖≤ R) (hxy:x≠y) :
    IntegrableOn (fun t:ℝ=>t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))) (Ioc 0 1) volume ∧
    |potentialIntegral ψ x y|≤ B*((‖x-y‖/(4*R))^(-(d:ℝ)))/(d:ℝ) := by
  have hd:0<(d:ℝ) := by
    obtain ⟨i⟩:=‹Nonempty (Fin d)›
    exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  let a:=‖x-y‖/(4*R)
  have hr:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ha:0< a:=div_pos hr (by positivity)
  have hcut:2*R*a<‖x-y‖:=by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [mul_pos hr hR])
  have hF : Measurable (fun t:ℝ=>t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))) :=
    (measurable_id.pow_const _).mul (hψ.comp (measurable_const.add (measurable_id.inv.smul measurable_const)))
  have hB' : ∀ t∈Ioc (0:ℝ) 1,a< t→
      |t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))|≤ B*t^(-(d:ℝ)-1) := by
    intro t ht _
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.1.le _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hbound _) (Real.rpow_nonneg ht.1.le _)
  have H:=cutoff_integral_bound hF ha (show -(d:ℝ)-1< -1 by linarith) hB
    (fun t ht hta=>by rw [potential_bump_zero hR hS hx ht.1 hta hcut,mul_zero]) hB'
  refine ⟨H.1,?_⟩
  unfold potentialIntegral
  refine H.2.trans_eq ?_
  rw [show -(d:ℝ)-1+1= -(d:ℝ) by ring,neg_div_neg_eq]
  ring

end
end R17

end
/-! ## R17.PotentialKernelBounds -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialSizeConstant (d:ℕ) (B R:ℝ):ℝ :=
  B*(4*R)^(d:ℝ)/(d:ℝ)
def potentialDiffConstant (d:ℕ) (B L R:ℝ):ℝ :=
  potentialSizeConstant d B R+2*L*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)

lemma potentialIntegral_bound_power {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y:X d} (hx:‖x‖≤ R) (hxy:x≠y) :
    |potentialIntegral ψ x y|≤ potentialSizeConstant d B R*‖x-y‖^(-(d:ℝ)) := by
  have H:=(potentialIntegral_estimate hψ hB hR hS hbound hx hxy).2
  refine H.trans_eq ?_
  rw [Real.div_rpow (norm_nonneg _) (by positivity),Real.rpow_neg (by positivity : 0≤4*R)]
  unfold potentialSizeConstant
  rw [div_inv_eq_mul]
  ring

theorem potentialKernel_size {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y:X d} (hx:‖x‖≤ R) (hxy:x≠y) :
    ‖potentialKernel ψ x y‖≤ potentialSizeConstant d B R*‖x-y‖^(1-(d:ℝ)) := by
  unfold potentialKernel
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right
    (potentialIntegral_bound_power hψ hB hR hS hbound hx hxy) (norm_nonneg _)).trans_eq ?_
  have hpow : ‖x-y‖^(-(d:ℝ))*‖x-y‖=‖x-y‖^(1-(d:ℝ)) := by
    calc
      _ = ‖x-y‖^(-(d:ℝ))*‖x-y‖^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]; congr 1; ring
  rw [mul_assoc,hpow]

theorem potentialIntegral_difference {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y y':X d} (hx:‖x‖≤ R)
    (hfar:2*‖y-y'‖<‖x-y‖) :
    |potentialIntegral ψ x y-potentialIntegral ψ x y'|≤
      (L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*‖x-y‖^(-(d:ℝ)-1) := by
  have hr:0<‖x-y‖:=(by positivity:0≤2*‖y-y'‖).trans_lt hfar
  have hxy:x≠y:=sub_ne_zero.mp (norm_ne_zero_iff.mp hr.ne')
  have htri:‖x-y‖≤‖x-y'‖+‖y-y'‖:=by
    have H:=norm_add_le (x-y') (y'-y)
    rw [show x-y'+(y'-y)=x-y by abel,norm_sub_rev y' y] at H
    exact H
  have hr':0<‖x-y'‖:=by linarith
  have hxy':x≠y':=sub_ne_zero.mp (norm_ne_zero_iff.mp hr'.ne')
  have hI:=(potentialIntegral_estimate hψ.continuous.measurable hB hR hS hbound hx hxy).1
  have hI':=(potentialIntegral_estimate hψ.continuous.measurable hB hR hS hbound hx hxy').1
  let a:=‖x-y‖/(8*R)
  have ha:0< a:=div_pos hr (by positivity)
  have hcut:2*R*a<‖x-y‖ := by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [mul_pos hr hR])
  have hcut':2*R*a<‖x-y'‖ := by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2
      (by nlinarith only [mul_pos (show 0<‖x-y'‖*4-‖x-y‖ by linarith) hR])
  let F:ℝ→ℝ:=fun t=>t^(-(d:ℝ)-1)*(ψ (x+t⁻¹ • (y-x))-ψ (x+t⁻¹ • (y'-x)))
  have hF:Measurable F := by
    unfold F
    exact (measurable_id.pow_const _).mul
      ((hψ.continuous.measurable.comp (measurable_const.add (measurable_id.inv.smul measurable_const))).sub
        (hψ.continuous.measurable.comp (measurable_const.add (measurable_id.inv.smul measurable_const))))
  have hFbound:∀t∈Ioc (0:ℝ) 1,a< t→|F t|≤((L:ℝ)*‖y-y'‖)*t^(-(d:ℝ)-2):=by
    intro t ht _
    unfold F
    have H:=hψ.dist_le_mul (x+t⁻¹ • (y-x)) (x+t⁻¹ • (y'-x))
    rw [Real.dist_eq,dist_eq_norm,add_sub_add_left_eq_sub,←smul_sub,
      show y-x-(y'-x)=y-y' by abel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)] at H
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    have he : t^(-(d:ℝ)-1)*t⁻¹=t^(-(d:ℝ)-2) := by
      rw [←Real.rpow_neg_one,←Real.rpow_add ht.1]
      congr 1
      ring
    calc
      t^(-(d:ℝ)-1)*((L:ℝ)*(t⁻¹*‖y-y'‖))=
        ((L:ℝ)*‖y-y'‖)*(t^(-(d:ℝ)-1)*t⁻¹):=by ring
      _=_:=by rw [he]
  have hDz:∀t∈Ioc (0:ℝ) 1,t≤ a→F t=0:=by
    intro t ht hta
    unfold F
    rw [potential_bump_zero hR hS hx ht.1 hta hcut,
      potential_bump_zero hR hS hx ht.1 hta hcut',sub_self,mul_zero]
  have hd:0≤(d:ℝ):=Nat.cast_nonneg _
  have H:=cutoff_integral_bound hF (a:=a) (q:= -(d:ℝ)-2)
    ha (by linarith) (show 0≤(L:ℝ)*‖y-y'‖ by positivity) hDz hFbound
  have heq : potentialIntegral ψ x y-potentialIntegral ψ x y'=
      ∫ t in Ioc (0:ℝ) 1,F t ∂volume:=by
    unfold potentialIntegral F
    simp_rw [mul_sub]
    rw [integral_sub hI hI']
  rw [heq]
  refine H.2.trans_eq ?_
  rw [show -(d:ℝ)-2+1= -((d:ℝ)+1) by ring,neg_div_neg_eq]
  dsimp [a]
  rw [Real.div_rpow (norm_nonneg _) (by positivity),Real.rpow_neg (by positivity : 0≤8*R),div_inv_eq_mul]
  rw [show -((d:ℝ)+1)= -(d:ℝ)-1 by ring]
  ring

/-- Actual far-field modulus of the source kernel. The proof directly
compares Lipschitz bump values; it does not assert regularity on the
singular diagonal. -/
theorem potentialKernel_difference {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y y':X d} (hx:‖x‖≤ R)
    (hfar:2*‖y-y'‖<‖x-y‖) :
    ‖potentialKernel ψ x y-potentialKernel ψ x y'‖≤
      potentialDiffConstant d B (L:ℝ) R*‖y-y'‖*‖x-y‖^(-(d:ℝ)) := by
  have hr:0<‖x-y‖:=(by positivity:0≤2*‖y-y'‖).trans_lt hfar
  have hxy:x≠y:=sub_ne_zero.mp (norm_ne_zero_iff.mp hr.ne')
  have htri:‖x-y'‖≤2*‖x-y‖:=by
    have HH:=norm_add_le (x-y) (y-y')
    rw [show x-y+(y-y')=x-y' by abel] at HH
    linarith
  let a:=potentialIntegral ψ x y
  let b:=potentialIntegral ψ x y'
  have heq : potentialKernel ψ x y-potentialKernel ψ x y'=
      a • (y'-y)+(a-b) • (x-y'):=by
    unfold potentialKernel a b
    rw [sub_smul,←add_sub_assoc,←smul_add]
    congr 2
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_sub_rev y' y]
  have h1:=mul_le_mul_of_nonneg_right
    (potentialIntegral_bound_power hψ.continuous.measurable hB hR hS hbound hx hxy) (norm_nonneg (y-y'))
  have h2:=mul_le_mul
    (potentialIntegral_difference hψ hB hR hS hbound hx hfar) htri (norm_nonneg _) (by positivity)
  refine (add_le_add h1 h2).trans_eq ?_
  unfold potentialDiffConstant
  have hpow : ‖x-y‖^(-(d:ℝ)-1)*‖x-y‖=‖x-y‖^(-(d:ℝ)) := by
    calc
      _ = ‖x-y‖^(-(d:ℝ)-1)*‖x-y‖^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hr]; congr 1; ring
  rw [show ((L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*‖x-y‖^(-(d:ℝ)-1))*
      (2*‖x-y‖)=
      2*(L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*(‖x-y‖^(-(d:ℝ)-1)*‖x-y‖) by ring,hpow]
  ring

end
end R17

end

