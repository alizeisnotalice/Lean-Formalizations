module
public import R564R566.ConsecutiveCramer
public import R564R566.Direction
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Polynomial AddMonoidAlgebra
namespace PTZ.R564R566

abbrev Lattice (d:ℕ) := Fin d→ℤ
abbrev PathAlgebra (d:ℕ) := AddMonoidAlgebra ℤ (Lattice d)

def pathMonomial {d:ℕ} (v:Lattice d) : PathAlgebra d := AddMonoidAlgebra.single v 1

theorem pathMonomial_add {d:ℕ} (v w:Lattice d) :
    pathMonomial (v+w)=pathMonomial v*pathMonomial w := by simp [pathMonomial,AddMonoidAlgebra.single_mul_single]

theorem pathMonomial_zero (d:ℕ) : pathMonomial (0:Lattice d)=1 := by simp [pathMonomial,AddMonoidAlgebra.one_def]

theorem pathMonomial_nsmul {d:ℕ} (n:ℕ) (v:Lattice d) :
    pathMonomial (n • v)=pathMonomial v ^ n := by
  induction n with
  | zero => simp [pathMonomial_zero]
  | succ n ih => rw [succ_nsmul,pathMonomial_add,ih,pow_succ]

def pathEval {d:ℕ} (v:Lattice d) : IntPoly→+*PathAlgebra d :=
    Polynomial.eval₂RingHom (Int.castRingHom _) (pathMonomial v)

theorem pathEval_C {d:ℕ} (v:Lattice d) (a:ℤ) : pathEval v (C a)=a := by simp [pathEval]
theorem pathEval_X {d:ℕ} (v:Lattice d) : pathEval v X=pathMonomial v := by simp [pathEval]

def pathMass (d:ℕ) : PathAlgebra d→+*ℤ :=
    AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1:Multiplicative (Lattice d)→*ℤ)
      (fun _ _=>Commute.all _ _)

theorem pathMass_single {d:ℕ} (v:Lattice d) (a:ℤ) :
    pathMass d (AddMonoidAlgebra.single v a)=a := by simp [pathMass]

theorem pathMass_eval {d:ℕ} (v:Lattice d) (P:IntPoly) : pathMass d (pathEval v P)=P.eval 1 := by
  change pathMass d (P.eval₂ (Int.castRingHom (PathAlgebra d)) (pathMonomial v))=P.eval 1
  rw [Polynomial.hom_eval₂]
  have h : (pathMass d).comp (Int.castRingHom (PathAlgebra d))=RingHom.id ℤ := by
    ext; simp
  rw [h,show pathMass d (pathMonomial v)=1 by simp [pathMonomial,pathMass_single]]
  exact Polynomial.eval₂_id

def pathDirection (d:ℕ) (j:Fin (d+1)) : Lattice d :=
    Fin.cases (diagonal d) axis j

def pathPrefix (d:ℕ) (j:ℕ) : Lattice d := fun i=>if i.val < j then 1 else 0

theorem pathPrefix_start (d:ℕ) : pathPrefix d 0=0 := by ext i; simp [pathPrefix]
theorem pathPrefix_end (d:ℕ) : pathPrefix d d=diagonal d := by ext i; simp [pathPrefix,i.isLt,diagonal]
theorem pathPrefix_succ (d:ℕ) (j:Fin d) : pathPrefix d (j.val+1)=pathPrefix d j.val+axis j := by
  ext i; by_cases h:i=j
  · subst i; simp [pathPrefix,axis]
  · have hi : i.val≠j.val := fun he=>h (Fin.ext he)
    have he : (i.val < j.val+1) ↔ i.val < j.val := by omega
    simp [pathPrefix,axis,h,he]

def pathBase (d:ℕ) (j:Fin (d+1)) : Lattice d :=
    Fin.cases 0 (fun i=>pathPrefix d i.val) j

def pathProduct (d k:ℕ) : PathAlgebra d :=
    ∏ j:Fin (d+1),pathEval (pathDirection d j) (qDet k)

def pathOther (d k:ℕ) (j:Fin (d+1)) : PathAlgebra d :=
    ∏ l ∈ univ.erase j,pathEval (pathDirection d l) (qDet k)

theorem pathOther_mul (d k:ℕ) (j:Fin (d+1)) :
    pathOther d k j * pathEval (pathDirection d j) (qDet k)=pathProduct d k := by
  unfold pathOther pathProduct
  exact prod_erase_mul _ _ (mem_univ j)

def pathCoeff (d k:ℕ) (j:Fin (d+1)) (t:Fin (k+1)) : PathAlgebra d :=
  pathMonomial (pathBase d j)*pathOther d k j*pathEval (pathDirection d j) (qCramer k t)

theorem path_segment_marginal (d k a:ℕ) (ha:a≤k) (j:Fin (d+1)) :
    (∑t:Fin (k+1),pathCoeff d k j t*pathMonomial ((a*t.val) • pathDirection d j)) =
    (a:PathAlgebra d)*pathProduct d k*
      (pathMonomial (pathBase d j+pathDirection d j)-pathMonomial (pathBase d j)) := by
  have h := congrArg (pathEval (pathDirection d j)) (qCramer_identity k a ha)
  simp only [map_sum,map_mul,map_pow,pathEval_C,pathEval_X,map_sub,map_one] at h
  have h' : (∑t:Fin (k+1),pathEval (pathDirection d j) (qCramer k t) *
      pathMonomial ((a*t.val) • pathDirection d j)) =
      (a:PathAlgebra d)*(pathMonomial (pathDirection d j)-1)*pathEval (pathDirection d j) (qDet k) := by
    simpa only [pathMonomial_nsmul,Int.cast_natCast] using h
  calc
    _ = (pathMonomial (pathBase d j)*pathOther d k j)*
        ∑t:Fin (k+1),pathEval (pathDirection d j) (qCramer k t) *
          pathMonomial ((a*t.val) • pathDirection d j) := by
      rw [mul_sum]; apply sum_congr rfl; intro t ht; unfold pathCoeff; ring
    _ = _ := by
      rw [h',pathMonomial_add,←pathOther_mul d k j]
      ring

theorem path_axis_telescope (d:ℕ) :
    (∑ j:Fin d,(pathMonomial (pathPrefix d j.val+axis j)-pathMonomial (pathPrefix d j.val))) =
      pathMonomial (diagonal d)-1 := by
  simp_rw [←pathPrefix_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => pathMonomial (pathPrefix d (j+1))-pathMonomial (pathPrefix d j))]
  have h := Finset.sum_range_sub (f:=fun j=>pathMonomial (pathPrefix d j)) d
  rw [pathPrefix_start,pathPrefix_end,pathMonomial_zero] at h
  exact h

theorem path_signed_marginal (d k a:ℕ) (ha:a≤k) :
    (∑t:Fin (k+1),pathCoeff d k 0 t*pathMonomial ((a*t.val) • pathDirection d 0)) -
    (∑ j:Fin d,∑t:Fin (k+1),pathCoeff d k j.succ t*pathMonomial ((a*t.val) • pathDirection d j.succ)) = 0 := by
  simp_rw [path_segment_marginal d k a ha]
  rw [←mul_sum]
  change (_ * (pathMonomial ((0:Lattice d)+diagonal d)-pathMonomial (0:Lattice d))) -
    (_ * ∑ j:Fin d,(pathMonomial (pathPrefix d j.val+axis j)-pathMonomial (pathPrefix d j.val))) = 0
  rw [path_axis_telescope]
  simp [pathMonomial_zero]

theorem pathOther_mass (d k:ℕ) (j:Fin (d+1)) :
    pathMass d (pathOther d k j)=(vandermondeL k)^d := by
  simp [pathOther,pathMass_eval,qDet_eval]

theorem pathCoeff_mass (d k:ℕ) (j:Fin (d+1)) (t:Fin (k+1)) :
    pathMass d (pathCoeff d k j t)=vandermondeL k ^ d * (qCramer k t).eval 1 := by
  simp [pathCoeff,map_mul,pathMonomial,pathMass_single,pathOther_mass,pathMass_eval]

theorem path_diag_label_mass (d k:ℕ) (hk:0 < k) :
    (∑t:Fin (k+1),(t.val:ℤ)*vandermondeL k*pathMass d (pathCoeff d k 0 t))=
      vandermondeL k ^ (d+2) := by
  simp_rw [pathCoeff_mass]
  have h : (∑t:Fin (k+1),(t.val:ℤ)*vandermondeL k*
      (vandermondeL k ^ d * (qCramer k t).eval 1)) =
      vandermondeL k^(d+1)*∑t:Fin (k+1),(t.val:ℤ)*(qCramer k t).eval 1 := by
    rw [mul_sum]
    apply sum_congr rfl; intro t ht; rw [pow_succ]; ring
  rw [h,qCramer_weighted_eval k hk,qDet_eval,pow_succ,pow_succ (vandermondeL k) (d+1),pow_succ (vandermondeL k) d]

end PTZ.R564R566
