module
public import R604.ActualProjectiveGeometry
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section
namespace R604
open Set Metric
open scoped BigOperators
noncomputable section

def gridSlope {k m:ℕ} (q:Fin k→Fin m) (i:Fin k):ℝ:=(q i).val/(m:ℝ)

def gridProjectionPoint {k m:ℕ} (y:Ambient k) (ε:ℝ) (q:Fin k→Fin m):Ambient k:=
  WithLp.toLp 2 (fun i=>y i-ε*(1+gridSlope q i))

def gridDirection {k m:ℕ} (q:Fin k→Fin m):Ambient (k+1):=
  WithLp.toLp 2 (Fin.cases 1 (gridSlope q))

theorem gridSlope_nonneg {k m:ℕ} (q:Fin k→Fin m) (i:Fin k):0≤gridSlope q i:=by unfold gridSlope;positivity

theorem gridSlope_lt_one {k m:ℕ} (hm:0<m) (q:Fin k→Fin m) (i:Fin k):
    gridSlope q i<1:=by
  unfold gridSlope
  apply (div_lt_iff₀ (by exact_mod_cast hm)).mpr
  simpa using (show ((q i).val:ℝ)<(m:ℝ) by exact_mod_cast (q i).isLt)

theorem gridProjectionPoint_mem_ball {k m:ℕ} (hm:0<m) (y:Ambient k) {ρ:ℝ} (hρ:0<ρ)
    (q:Fin k→Fin m):
    gridProjectionPoint y (ρ/(4*((k:ℝ)+1))) q∈ball y ρ:=by
  let ε:=ρ/(4*((k:ℝ)+1))
  have hε:0<ε:=by unfold ε;positivity
  have he:2*ε*((k:ℝ)+1)=ρ/2:=by unfold ε;field_simp;ring
  have hSq:‖gridProjectionPoint y ε q-y‖^2≤(k:ℝ)*(2*ε)^2:=by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc _≤∑i:Fin k,(2*ε)^2:=by
            apply Finset.sum_le_sum
            intro i hi
            have h1:0≤gridSlope q i:=gridSlope_nonneg q i
            have h2:gridSlope q i<1:=gridSlope_lt_one hm q i
            change (y i-ε*(1+gridSlope q i)-y i)^2≤(2*ε)^2
            rw [show y i-ε*(1+gridSlope q i)-y i=-(ε*(1+gridSlope q i)) by ring,neg_sq]
            exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left h2.le hε.le]) 2
         _=_:=by simp [nsmul_eq_mul]
  have hk:(k:ℝ)≤((k:ℝ)+1)^2:=by nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
  have hBound:‖gridProjectionPoint y ε q-y‖^2≤(ρ/2)^2:=by
    apply hSq.trans
    calc _≤((k:ℝ)+1)^2*(2*ε)^2:=mul_le_mul_of_nonneg_right hk (sq_nonneg _)
         _= (2*ε*((k:ℝ)+1))^2:=by ring
         _=_:=by rw [he]
  rw [Metric.mem_ball,dist_eq_norm]
  change ‖gridProjectionPoint y ε q-y‖<ρ
  have H:= (sq_le_sq₀ (norm_nonneg (gridProjectionPoint y ε q-y)) (by positivity:0≤ρ/2)).mp hBound
  linarith

theorem gridProjectionPoint_coord_lt_one {k m:ℕ} (y:Ambient k) (hy:∀i,y i≤1)
    {ε:ℝ} (hε:0<ε) (q:Fin k→Fin m) (i:Fin k):
    gridProjectionPoint y ε q i<1:=by
  change y i-ε*(1+gridSlope q i)<1
  have h:0<ε*(1+gridSlope q i):=mul_pos hε (by linarith [gridSlope_nonneg q i])
  linarith [hy i]

theorem gridProjectionPoint_injective {k m:ℕ} (hm:0<m) (y:Ambient k)
    {ε:ℝ} (hε:0<ε):Function.Injective (gridProjectionPoint (m:=m) y ε):=by
  intro u v huv
  funext i
  apply Fin.ext
  have he:=congrArg (fun p:Ambient k=>p i) huv
  change y i-ε*(1+gridSlope u i)=y i-ε*(1+gridSlope v i) at he
  have hE:gridSlope u i=gridSlope v i:=by nlinarith
  unfold gridSlope at hE
  have hM:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  have hc:= (div_left_inj' hM).mp hE
  exact_mod_cast hc

def slopeNormalize {n k:ℕ} (e:Fin k↪Fin n) (j:Fin n) (y:Ambient k) (ε:ℝ):
    Ambient n→ₗ[ℝ] Ambient (k+1) where
  toFun:=fun x=>WithLp.toLp 2 (Fin.cases (x j) (fun i=>((y i-ε)*x j-x (e i))/ε))
  map_add':=by
    intro x z
    ext i
    induction i using Fin.cases with
    | zero=>rfl
    | succ i=>
      change ((y i-ε)*(x j+z j)-(x (e i)+z (e i)))/ε=
        ((y i-ε)*x j-x (e i))/ε+((y i-ε)*z j-z (e i))/ε
      ring
  map_smul':=by
    intro c x
    ext i
    induction i using Fin.cases with
    | zero=>rfl
    | succ i=>
      change ((y i-ε)*(c*x j)-c*x (e i))/ε=c*(((y i-ε)*x j-x (e i))/ε)
      ring

theorem slopeNormalize_surjective {n k:ℕ} (e:Fin k↪Fin n) (j:Fin n)
    (hj:j∉Set.range e) (y:Ambient k) {ε:ℝ} (hε:0<ε):
    Function.Surjective (slopeNormalize e j y ε) := by
  classical
  intro w
  let x:Ambient n:=WithLp.toLp 2 (fun i=>
    if hi:i∈Set.range e then
      (y (Classical.choose hi)-ε)*w 0-ε*w (Classical.choose hi).succ
    else if i=j then w 0 else 0)
  have hxj:x j=w 0:=by simp [x,hj]
  have hxe (i:Fin k):x (e i)=(y i-ε)*w 0-ε*w i.succ:=by
    let hi:e i∈Set.range e:=⟨i,rfl⟩
    have hc:Classical.choose hi=i:=e.injective (Classical.choose_spec hi)
    change (if hi:e i∈Set.range e then _ else _)=_
    rw [dif_pos hi,hc]
  refine ⟨x,?_⟩
  ext i
  induction i using Fin.cases with
  | zero=>exact hxj
  | succ i=>
    change ((y i-ε)*x j-x (e i))/ε=w i.succ
    rw [hxj,hxe]
    field_simp
    ring

theorem slopeNormalize_grid {n k m:ℕ} (e:Fin k↪Fin n) (j:Fin n)
    (y:Ambient k) {ε:ℝ} (hε:0<ε) (q:Fin k→Fin m) (v:Ambient n)
    (hProj:coordinateProjection e v=gridProjectionPoint y ε q) (hj:v j=1):
    slopeNormalize e j y ε v=gridDirection q:=by
  ext i
  induction i using Fin.cases with
  | zero=>exact hj
  | succ i=>
    have H:=congrArg (fun z:Ambient k=>z i) hProj
    change v (e i)=y i-ε*(1+gridSlope q i) at H
    change ((y i-ε)*v j-v (e i))/ε=gridSlope q i
    rw [hj,H]
    field_simp
    ring

/-- A true grid of size m^k in an actual open coordinate projection of
the original projective carrier. A common canonical anchor is selected
by finite pigeonhole, preserving a 1/n fraction. The surjective
linear chart maps exactly these original vectors to normalized slopes.
No semialgebraic preparation theorem is assumed for this lower step. -/
theorem actual_projective_grid {n k m:ℕ} (hm:0<m) (Z:Set (Ambient n))
    (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z k):
    ∃(V:Finset (Fin k→Fin m)) (v:(Fin k→Fin m)→Ambient n)
      (L:Ambient n→ₗ[ℝ] Ambient (k+1)),
      m^k≤n*V.card ∧ Function.Surjective L ∧
      (∀q∈V,v q∈Z ∧ L (v q)=gridDirection q) ∧
      Function.Injective v := by
  classical
  obtain ⟨e,y,hy⟩:=hDim
  have hy0:y∈coordinateProjection e '' Z:=interior_subset hy
  obtain ⟨y0,hy0,hye⟩:=hy0
  have hy1:∀i,y i≤1:=by
    intro i
    obtain ⟨a,ha,hA,hB⟩:=hRep y0 hy0
    have H:=congrArg (fun z:Ambient k=>z i) hye
    change y0 (e i)=y i at H
    rw [←H]
    exact (le_abs_self _).trans (hA _)
  obtain ⟨ρ,hρ,hBall⟩:=Metric.isOpen_iff.mp isOpen_interior y hy
  let ε:=ρ/(4*((k:ℝ)+1))
  have hε:0<ε:=by unfold ε;positivity
  have hExists(q:Fin k→Fin m):∃v∈Z,coordinateProjection e v=gridProjectionPoint y ε q:=by
    exact interior_subset (hBall (gridProjectionPoint_mem_ball hm y hρ q))
  choose v hvZ hvP using hExists
  have hi(q:Fin k→Fin m):∃j:Fin n,v q j=1 ∧ j∉Set.range e:=by
    obtain ⟨j,hj,hA,hB⟩:=hRep (v q) (hvZ q)
    refine ⟨j,hj,?_⟩
    rintro ⟨i,rfl⟩
    have H:=congrArg (fun z:Ambient k=>z i) (hvP q)
    change v q (e i)=gridProjectionPoint y ε q i at H
    rw [hj] at H
    linarith [gridProjectionPoint_coord_lt_one y hy1 hε q i]
  choose anchor ha hNot using hi
  have hNon:Nonempty (Fin n):=⟨anchor (fun _=>⟨0,hm⟩)⟩
  let C:=fun j:Fin n=>(Finset.univ.filter (fun q:Fin k→Fin m=>anchor q=j))
  obtain ⟨j,hj,hMax⟩:=Finset.exists_max_image Finset.univ (fun j:Fin n=>(C j).card) Finset.univ_nonempty
  have hCount:m^k≤n*(C j).card:=by
    calc _=(Finset.univ:Finset (Fin k→Fin m)).card:=by simp
         _=∑j':Fin n,(C j').card:=Finset.card_eq_sum_card_fiberwise (fun _ _=>Finset.mem_univ _)
         _≤∑j':Fin n,(C j).card:=Finset.sum_le_sum (fun j' h=>hMax j' h)
         _=_:=by simp [nsmul_eq_mul]
  have hC:0<(C j).card:=by
    by_contra! H
    rw [Nat.le_zero.mp H,mul_zero] at hCount
    exact (not_le_of_gt (pow_pos hm _)) hCount
  obtain ⟨q,hq⟩:=Finset.card_pos.mp hC
  have hAnc:anchor q=j:=(Finset.mem_filter.mp hq).2
  have hjNot:j∉Set.range e:=by rw [←hAnc];exact hNot q
  refine ⟨C j,v,slopeNormalize e j y ε,hCount,slopeNormalize_surjective e j hjNot y hε,?_,?_⟩
  · intro q' hq'
    have hA:anchor q'=j:=(Finset.mem_filter.mp hq').2
    exact ⟨hvZ q',slopeNormalize_grid e j y hε q' (v q') (hvP q') (hA ▸ ha q')⟩
  · intro q1 q2 h
    apply gridProjectionPoint_injective hm y hε
    rw [←hvP,←hvP,h]

end
end R604
