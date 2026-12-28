module
public import R564R566.PathRows
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

def pathMarginalFunctional {d:ℕ} {A:Type*} [AddCommGroup A] (f:Lattice d→A) :
    PathAlgebra d →+ A :=
  (Finsupp.liftAddHom (fun z : Lattice d => {
      toFun := fun a:ℤ=>a • f z
      map_zero' := zero_zsmul _
      map_add' := fun a b=>add_zsmul _ _ _
    })).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem pathMarginalFunctional_single {d:ℕ} {A:Type*} [AddCommGroup A] (f:Lattice d→A)
    (z:Lattice d) (m:ℤ) :
    pathMarginalFunctional f (AddMonoidAlgebra.single z m)=m • f z := by
  simp [pathMarginalFunctional,Finsupp.liftAddHom_apply_single]

theorem signedPath_weight_cancels {d k a:ℕ} {A:Type*} [AddCommGroup A]
    (ha:a≤k) (f:Lattice d→A) :
    (∑ e:SignedPathRow d k,signedPathWeight e • f (signedPathLetter a e))=0 := by
  have h:=congrArg (pathMarginalFunctional f) (signedPath_marginal d k a ha)
  simpa only [map_sum,pathMarginalFunctional_single,map_zero] using h

def initialPathWord (d k:ℕ) : FreeGroup (SignedPathRow d k) :=
  (Finset.univ.toList.map fun e=>FreeGroup.of e ^ signedPathWeight e).prod

theorem initialPathWord_image {d k:ℕ} {A:Type*} [CommGroup A]
    (F:FreeGroup (SignedPathRow d k)→*A) :
    Additive.ofMul (F (initialPathWord d k))=
      ∑ e:SignedPathRow d k,signedPathWeight e • Additive.ofMul (F (FreeGroup.of e)) := by
  classical
  unfold initialPathWord
  rw [map_list_prod,List.map_map]
  change Additive.ofMul ((univ.toList.map (fun e : SignedPathRow d k => F (FreeGroup.of e ^ signedPathWeight e))).prod)=_
  simp [map_zpow,ofMul_prod,ofMul_zpow]

theorem initialPathWord_lcs {d k a:ℕ} (ha:a≤k) :
    normalizedProjection (0:Lattice d) (signedPathLetter (d:=d) (k:=k) a) (initialPathWord d k)
      ∈ freeLC _ 1 := by
  classical
  let π := normalizedProjection (0:Lattice d) (signedPathLetter (d:=d) (k:=k) a)
  let F := Group.Abelianization.of.comp π
  have h:=initialPathWord_image F
  have hh:=signedPath_weight_cancels ha (fun z:Lattice d=>Additive.ofMul
      (Group.Abelianization.of (normalizedLetter 0 z)))
  have h' : Additive.ofMul (F (initialPathWord d k))=0 := by
    rw [h]
    simpa [F,π,normalizedProjection] using hh
  have hF : Group.Abelianization.of (π (initialPathWord d k))=1 := h'
  rw [freeLC,Subgroup.top_lowerCentralSeries_one,←Group.Abelianization.ker_of]
  exact hF

def pathLabelHom (p k:ℕ) [Fact p.Prime] :
    FreeGroup (SignedPathRow (2*p-2) k)→*Multiplicative (ZMod p) :=
  FreeGroup.lift fun e=>Multiplicative.ofAdd (labelQ p (vandermondeL k • signedPathStep e))

theorem initialPathWord_label {p:ℕ} [Fact p.Prime] (hp:2 < p) (k:ℕ) (hk:0 < k)
    (hL:(vandermondeL k:ZMod p)≠0) :
    pathLabelHom p k (initialPathWord (2*p-2) k)≠1 := by
  intro hzero
  have h:=initialPathWord_image (pathLabelHom p k)
  rw [hzero] at h
  have hh : (∑ e : SignedPathRow (2*p-2) k, (signedPathWeight e:ZMod p)*
       labelQ p (vandermondeL k • signedPathStep e))=0 := by
    have he := congrArg (fun x : Additive (Multiplicative (ZMod p)) => x.toMul.toAdd) h
    simpa [pathLabelHom, zsmul_eq_mul] using he.symm
  rw [signedPath_label_sum hp k hk] at hh
  exact (pow_ne_zero _ hL) hh

theorem deepPathWord {p:ℕ} [Fact p.Prime] (hp:2 < p) (k:ℕ) (hk:2≤k)
    (hL:(vandermondeL k:ZMod p)≠0)
    (hFactor:∀ n,1≤n→n < k-1→(2:ZMod p)-(2^(n+1):ℕ)≠0) :
    ∃ w : FreeGroup (SignedPathRow (2*p-2) k),
      (∀ i:Fin (k+1),normalizedProjection (0:Lattice (2*p-2)) (signedPathLetter i.val) w ∈ freeLC _ (k-1))
      ∧ pathLabelHom p k w≠1 := by
  classical
  exact raise_all_levels (I:=Fin (k+1)) (B:=fun _=>Lattice (2*p-2))
    (fun _=>0) (fun e i=>signedPathLetter i.val e) (pathLabelHom p k) (k-1) (by omega)
    hFactor (initialPathWord (2*p-2) k) (fun i=>initialPathWord_lcs (by omega)) (initialPathWord_label hp k (by omega) hL)

end PTZ.R564R566
