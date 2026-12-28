module

public import R543.ActualCurveBoxes
public import R543.ActualPerturbedProduct

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Local first-order chord estimate; it follows either from a genuine
C¹ parameter with Hölder derivative, or from the stationary graph
construction via actual projected integrals. -/
def chordControl {d:ℕ}(g D:ℝ→ EVec d)(a b K ζ:ℝ):Prop :=
  ∀x∈Icc a b,∀y∈Icc a b,∀z∈Icc a b,∀r>0, |x-z| ≤ r → |y-z| ≤ r →
    ‖g x-g y-(x-y)•D z‖ ≤ K*r^ζ*|x-y|

theorem chordControl_of_derivative {d:ℕ}(g D:ℝ→ EVec d){a b K ζ:ℝ}(hK:0 ≤ K)(hζ:0 ≤ ζ)
    (hDer:∀x∈Icc a b,HasDerivWithinAt g (D x) (Icc a b) x)
    (hHolder:∀x∈Icc a b,∀y∈Icc a b,‖D x-D y‖ ≤ K*|x-y|^ζ):
    chordControl g D a b K ζ :=by
  intro x hx y hy z hz r hr hxz hyz
  let S:=Icc a b∩Icc (z-r) (z+r)
  have hS:Convex ℝ S:=(convex_Icc _ _).inter (convex_Icc _ _)
  have hxs:x∈S:=⟨hx,by have h:=abs_le.mp hxz;exact ⟨by linarith,by linarith⟩⟩
  have hys:y∈S:=⟨hy,by have h:=abs_le.mp hyz;exact ⟨by linarith,by linarith⟩⟩
  let F(t:ℝ):EVec d:=g t-t•D z
  have hF:∀t∈S,HasDerivWithinAt F (D t-D z) S t:=by
    intro t ht
    unfold F
    apply ((hDer t ht.1).sub _).mono inter_subset_left
    simpa using (hasDerivAt_id t).smul_const (D z) |>.hasDerivWithinAt
  have hB:∀t∈S,‖D t-D z‖ ≤ K*r^ζ:=by
    intro t ht
    refine (hHolder t ht.1 z hz).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.2.1],by linarith [ht.2.2]⟩) hζ) hK
  have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF hB hS hys hxs
  unfold F at hh
  rw [Real.norm_eq_abs] at hh
  rw [sub_smul]
  exact (show g x-g y-(x•D z-y•D z)=(g x-x•D z)-(g y-y•D z) by abel) ▸ hh

def cellClamp (a b r:ℝ)(i:Fin (curveCellCount a b r))(x:ℝ):ℝ :=
  clampReal (max a (a+(i.val:ℝ)*r)) (min b (a+((i.val:ℝ)+1)*r)) x

theorem cellClamp_mem {a b r:ℝ}(i:Fin (curveCellCount a b r))
    (h:(curveCell a b r i).Nonempty)(x:ℝ):
    cellClamp a b r i x∈curveCell a b r i :=by
  obtain ⟨y,hy⟩:=h
  exact clampReal_mem (hy.1.trans hy.2) x

theorem cellClamp_eq {a b r x:ℝ}(i:Fin (curveCellCount a b r))(hx:x∈curveCell a b r i):
    cellClamp a b r i x=x:=clampReal_eq hx

theorem cellClamp_lipschitz (a b r:ℝ)(i:Fin (curveCellCount a b r))(x y:ℝ):
    |cellClamp a b r i x-cellClamp a b r i y| ≤ |x-y|:=clampReal_lipschitz _ _ _ _

structure PhysicalNormalizedBox {d:ℕ}(g D:ℝ→ EVec d)(a b r u C:ℝ)
    (I:Fin d→ Fin (curveCellCount a b r)) where
  A : EVec d→L[ℝ] EVec d
  v : EVec d
  E : Fin d→ℝ→ EVec d
  lip : ∀i x y,‖E i x-E i y‖ ≤ perturbationSize d*|x-y|
  normBound : ‖A‖ ≤ max 1 ((d:ℝ)*C)
  detBound : u ≤ |LinearMap.det A.toLinearMap|
  agrees : ∀z∈curveBox a b r I, u ≤ |LinearMap.det (columnMap (fun i=>D (z i))).toLinearMap| →
    curveSum g z=v+A (perturbedProduct E z)

 /-- Actual local normalized near-identity graph on a physical good
product box, extended constantly at each cell endpoint. -/
theorem physical_normalized_box {d:ℕ}(hd:0< d)(g D:ℝ→ EVec d){a b r u C K ζ:ℝ}
    (hr:0< r)(hu:0< u)(hu1:u ≤ 1)(hC:0 ≤ C)(hK:0 ≤ K)
    (hBound:∀t∈Icc a b,‖D t‖ ≤ C)(hChord:chordControl g D a b K ζ)
    (hSmall:((d:ℝ)*C^(d-1)/u)*(K*r^ζ) ≤ perturbationSize d)
    (I:Fin d→ Fin (curveCellCount a b r)):
    Nonempty (PhysicalNormalizedBox g D a b r u C I) :=by
  by_cases hGood:∃z∈curveBox a b r I,u ≤ |LinearMap.det (columnMap (fun i=>D (z i))).toLinearMap|
  · obtain ⟨s,hs,hdet⟩:=hGood
    have hs' (i:Fin d):s i∈curveCell a b r (I i):=hs i (mem_univ i)
    let f(i:Fin d):EVec d:=D (s i)
    let A:=columnMap f
    have hne:LinearMap.det A.toLinearMap≠0:=by
      intro hz
      change u ≤ |LinearMap.det A.toLinearMap| at hdet
      rw [hz,abs_zero] at hdet
      linarith
    let T:=columnEquiv f hne
    let B:=T.symm.toContinuousLinearMap
    let E(i:Fin d)(x:ℝ):EVec d:=
      B (g (cellClamp a b r (I i) x)-g (s i)-(cellClamp a b r (I i) x-s i)•f i)
    let v: EVec d:=∑i:Fin d,(g (s i)-A (EuclideanSpace.single i (s i)))
    have hfs:∀i,‖f i‖ ≤ C:=fun i=>hBound _ (curveCell_subset a b r (I i) (hs' i))
    have hB:‖B‖ ≤ (d:ℝ)*C^(d-1)/u:=columnEquiv_inverse_bound hd f hu hC hfs hdet hne
    have hAB (x:EVec d):A (B x)=x:=by
      unfold A B
      rw [←columnEquiv_coe f hne]
      exact T.apply_symm_apply x
    refine ⟨⟨A,v,E,?_,(columnMap_norm_bound f hC hfs).trans (le_max_right _ _),hdet,?_⟩⟩
    · intro i x y
      let x':=cellClamp a b r (I i) x
      let y':=cellClamp a b r (I i) y
      have hx':x'∈curveCell a b r (I i):=cellClamp_mem _ ⟨s i,hs' i⟩ x
      have hy':y'∈curveCell a b r (I i):=cellClamp_mem _ ⟨s i,hs' i⟩ y
      have hdx:=curveCell_diameter hr (I i) hx' (hs' i)
      have hdy:=curveCell_diameter hr (I i) hy' (hs' i)
      have hC' :=hChord x' (curveCell_subset _ _ _ _ hx') y' (curveCell_subset _ _ _ _ hy')
        (s i) (curveCell_subset _ _ _ _ (hs' i)) r hr hdx hdy
      have he:E i x-E i y=B (g x'-g y'-(x'-y')•f i):=by
        unfold E
        rw [←map_sub]
        congr 1
        change g x'-g (s i)-(x'-s i)•f i-(g y'-g (s i)-(y'-s i)•f i)=_
        simp_rw [sub_smul]
        abel
      rw [he]
      calc
        _ ≤ ‖B‖*‖g x'-g y'-(x'-y')•f i‖:=B.le_opNorm _
        _ ≤ ((d:ℝ)*C^(d-1)/u)*(K*r^ζ*|x'-y'|):=mul_le_mul hB hC' (norm_nonneg _) (by positivity)
        _ = (((d:ℝ)*C^(d-1)/u)*(K*r^ζ))*|x'-y'|:=by ring
        _ ≤ perturbationSize d*|x'-y'|:=mul_le_mul_of_nonneg_right hSmall (abs_nonneg _)
        _ ≤ _:=mul_le_mul_of_nonneg_left (cellClamp_lipschitz a b r (I i) x y) (perturbationSize_nonneg _)
    · intro z hz hdet'
      unfold curveSum perturbedProduct v
      rw [map_sum]
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hz':z i∈curveCell a b r (I i):=hz i (mem_univ i)
      unfold perturbedRow E
      rw [cellClamp_eq _ hz',map_add,hAB]
      have hOne: ∀t:ℝ,A (EuclideanSpace.single i t)=t•f i:=by
        intro t
        rw [show EuclideanSpace.single i t=t•EuclideanSpace.basisFun (Fin d) ℝ i by
          rw [EuclideanSpace.basisFun_apply];ext j; by_cases hj:j=i <;> simp [hj,PiLp.single_apply],
          map_smul]
        exact congrArg (fun y:EVec d=>t•y) (columnMap_basis f i)
      simp_rw [hOne,sub_smul]
      abel
  · let A: EVec d→L[ℝ] EVec d:=ContinuousLinearMap.id ℝ _
    refine ⟨⟨A,0,fun _ _=>0,?_,?_,?_,?_⟩⟩
    · intro i x y
      simp
      exact mul_nonneg (perturbationSize_nonneg _) (abs_nonneg _)
    · exact (ContinuousLinearMap.norm_id_le).trans (le_max_left _ _)
    · change u ≤ |LinearMap.det (LinearMap.id)|;simpa using hu1
    · intro z hz hd
      exact False.elim (hGood ⟨z,hz,hd⟩)

end
end R543.Actual
