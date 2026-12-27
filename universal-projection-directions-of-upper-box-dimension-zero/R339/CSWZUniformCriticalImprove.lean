module

public import R339.CSWZSlabletGainProduct
public import R339.CSWZUniformBranchGainAllB
public import R339.CSWZFurstRegularGeometry
public import R339.CSWZSlabletMidGeometry
public import R339.CSWZBSGChainReceiver
public import R339.CSWZUniformZoomProfile
public import R339.CSWZProjectionFromFurst
public import Mathlib

/-! ## R339.CSWZSlabletSmallDrop -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

lemma directionParent_same {d:ℕ}(j:ℕ)(g:Lattice d):directionParent j j g=g:=
  R339.Frostman.gridIndex_center (dyScale_pos j) g

lemma affineCodeParent_same {k m:ℕ}(j:ℕ)(c:AffineGridCode k m):affineCodeParent j j c=c:=by
  exact Prod.ext (directionParent_same j c.1) (directionParent_same j c.2)

lemma actualSlabletDirectionsAt_end {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    (p:Param (k+m))(F:AffineGridCode k m):
    actualSlabletDirectionsAt j n (j-n) I p F=localSlabDirections j n I p F:=by
  unfold actualSlabletDirectionsAt
  ext g
  constructor
  · intro hg
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hg
    rw [directionParent_same] at he
    exact he ▸ hv
  · intro hg
    exact Finset.mem_image.mpr ⟨g,hg,directionParent_same _ _⟩

def fineAffineOnPair {k m:ℕ}(j:ℕ)(z:ActualIncidence k m):AffineGridCode k m:=affinePairCode j z.1 z.2

/-- Actual full fine-depth gain for every occupied coarse affine slab
in the small-critical-drop regime. The actual local Frostman predicate
is subsequently supplied by the verified sparse physical point profile.
The affine-cell loss is fixed dimensional, not an extra power of depth. -/
theorem actual_slablet_critical_local_count {k m:ℕ}{s η:ℝ}
    (hCrit:PositiveCriticalFurst 1 k m s η){ρ:ℝ}(hρ:0<ρ):
    ∃ε:ℝ,0<ε∧∃J:ℕ,∀j n:ℕ,n≤j→J≤j-n→
      ∀I:Finset (ActualIncidence k m),I.Nonempty→
      (∀z∈I,z.1∈unitCube (k+m))→
      ∀M:ℕ,0<M→∀C K:ℝ,0≤C→0≤K→K*C≤(dyScale (j-n))^(-ε)→
      (∀p F,(p,F)∈I.image (pointSlabLabel j n)→
        M≤(localSlabDirections j n I p F).card∧((localSlabDirections j n I p F).card:ℝ)≤K*M)→
      (∀p F,(p,F)∈I.image (pointSlabLabel j n)→
        directionGridSpread (j-n) (localSlabDirections j n I p F) s C)→
      (∀F∈I.image (coarseAffineForPair j n),
        LiteralGridFrostman (dyScale (j-n)) (k:ℝ) ((dyScale (j-n))^(-ε)) (j-n) (actualSlabletPoints j n (j-n) I F))→
      ∀F∈I.image (coarseAffineForPair j n),
        dyScale (j-n)^(η+ρ-(k:ℝ))*(M:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*
          (actualFiberImage I (coarseAffineForPair j n) (fineAffineOnPair j) F).card:=by
  obtain ⟨ε,hε,J,H⟩:=actual_bounded_critical_gain hCrit (m+2) hρ
  refine ⟨ε,hε,J,?_⟩
  intro j n hn hj I hI hP M hM C K hC hK hKC hCard hSp hPF F hF
  obtain ⟨S,hS,hSd,hSs,hCount⟩:=actual_local_slablet_shadings hn (le_refl (j-n)) I hP F M hM hC hK
    (fun p hp=>by rw [actualSlabletDirectionsAt_end];exact hCard p F hp)
    (fun p hp=>by rw [actualSlabletDirectionsAt_end];exact hSp p F hp)
  let P:=actualSlabletPoints j n (j-n) I F
  have hPN:P.Nonempty:=by
    obtain ⟨z,hz,hzF⟩:=Finset.mem_image.mp hF
    exact (show (fiberSet I (coarseAffineForPair j n) F).Nonempty from ⟨z,mem_fiberSet_actual.mpr ⟨hz,hzF⟩⟩).image _
  have hPG:GridPoints (dyScale (j-n)) P:=actualSlabletPoints_grid I F
  have hBox:=actualSlabletPoints_box (h:=j-n) hn I hP F
  have H0:=H (j-n) hj P hPN hPG hBox (hPF F hF) M hM S hS hSd
    (fun p hp=>directionGridSpread_mono_constant hKC (hSs p hp))
  have hPard:n+(j-n)=j:=by omega
  rw [hPard] at hCount
  simp_rw [affineCodeParent_same] at hCount
  exact H0.trans (by
    change ((affineGridFamily (j-n) P S).card:ℝ) ≤ _
    have HF:(fiberSet I (coarseAffineForPair j n) F).image (fineAffineOnPair j)=actualFiberImage I (coarseAffineForPair j n) (fineAffineOnPair j) F:=by
      ext c
      constructor
      · intro hc
        obtain ⟨z,hz,hval⟩:=mem_image_actual.mp hc
        exact actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,hval⟩
      · intro hc
        obtain ⟨z,hz,he,hval⟩:=actualFiberImage_mem.mp hc
        exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,he⟩,hval⟩
    change (affineGridFamily (j-n) P S).card ≤ (4*m+5)^k*((fiberSet I (coarseAffineForPair j n) F).image (fineAffineOnPair j)).card at hCount
    rw [HF] at hCount
    exact_mod_cast hCount)

lemma actual_point_direction_mass_upper {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    {Mc Mf K L:ℝ}(hK:0≤K)(hL:0≤L)(hMc:0≤Mc)(hMf:0≤Mf)
    (hSlabs:∀p∈I.image Prod.fst,((pointSlabLabels j n I p).card:ℝ)≤K*Mc)
    (hFibers:∀p F,(p,F)∈I.image (pointSlabLabel j n)→((localSlabDirections j n I p F).card:ℝ)≤L*Mf):
    ∀p∈I.image Prod.fst,((incidencePointDirections I p).card:ℝ)≤K*L*Mc*Mf:=by
  intro p hp
  rw [pointSlabLabels_card_sum,Nat.cast_sum]
  calc
    _≤∑_F∈pointSlabLabels j n I p,L*Mf:=Finset.sum_le_sum fun F hF=>hFibers p F (pointSlabLabels_mem.mp hF)
    _=((pointSlabLabels j n I p).card:ℝ)*(L*Mf):=by simp [nsmul_eq_mul]
    _≤K*Mc*(L*Mf):=mul_le_mul_of_nonneg_right (hSlabs p hp) (mul_nonneg hL hMf)
    _=_:=by ring

/-- Actual small-critical-drop output: multiply coarse and fine gain
without counting any affine cell twice. The original per-point mass
is compared with the actual retained fibers. -/
theorem actual_slablet_small_drop_product {k m j n:ℕ}(I:Finset (ActualIncidence k m))(hI:I.Nonempty)
    {G H Mc Mf M K L C Kc Kf:ℝ}
    (hG:0≤G)(hH:0≤H)(hMc:0≤Mc)(hMf:0≤Mf)(hK:0≤K)(hL:0≤L)(hC:0≤C)(hKc:0≤Kc)(hKf:0≤Kf)
    (hMass:∀p∈I.image Prod.fst,M≤C*(incidencePointDirections I p).card)
    (hSlabs:∀p∈I.image Prod.fst,((pointSlabLabels j n I p).card:ℝ)≤K*Mc)
    (hFibers:∀p F,(p,F)∈I.image (pointSlabLabel j n)→((localSlabDirections j n I p F).card:ℝ)≤L*Mf)
    (hCoarse:G*Mc≤Kc*(I.image (coarseAffineForPair j n)).card)
    (hFine:∀F∈I.image (coarseAffineForPair j n),H*Mf ≤ Kf*(actualFiberImage I (coarseAffineForPair j n) (fineAffineOnPair j) F).card):
    G*H*M≤(C*K*L)*Kc*Kf*(I.image (fineAffineOnPair j)).card:=by
  obtain ⟨p,hp⟩:=hI.image Prod.fst
  have hM:=hMass p hp
  have hMp:=actual_point_direction_mass_upper I hK hL hMc hMf hSlabs hFibers p hp
  exact actual_nested_two_gain I (fineAffineOnPair j) (affineCodeParent j n)
    hG hH hMc hMf hKc hKf (mul_nonneg (mul_nonneg hC hK) hL)
    hCoarse hFine (hM.trans ((mul_le_mul_of_nonneg_left hMp hC).trans_eq (by ring)))
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletCoarseGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual uniform reference: every occupied coarse parent has the
same fine descendant count, hence density can only improve under
taking the actual occupied parent set. -/
lemma actual_uniform_parent_density {d B j n:ℕ}(hn:n ≤ j)
    {U P:Finset (Param d)}(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hPU:P⊆U){C:ℝ}(hC:0 ≤ C)(hDen:(U.card:ℝ) ≤ C*P.card):
    ((cubeParent B n U).card:ℝ) ≤ C*(cubeParent B n P).card:=by
  obtain ⟨V,hV,hVF,hVC⟩:=descendants_uniform hUg hU hn le_rfl
  rw [cubeParent_id hUg] at hVC
  let Q:=cubeParent B n P
  have hQsub:Q⊆cubeParent B n U:=Finset.image_subset_image hPU
  have hPup:P.card ≤ Q.card*V:=by
    rw [←pointFiber_card_sum (n:=B*n) P]
    calc
      _ ≤ ∑q∈Q,V:=Finset.sum_le_sum fun q hq=>by
        have H:=hVF q (hQsub hq)
        unfold descendants at H
        rw [cubeParent_id hUg] at H
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hPU)).trans_eq H
      _=_:=by simp
  have hVpos:0 < (V:ℝ):=by exact_mod_cast hV
  apply (mul_le_mul_iff_left₀ hVpos).mp
  have hVE:(U.card:ℝ)=((cubeParent B n U).card:ℝ)*(V:ℝ):=by exact_mod_cast hVC
  rw [←hVE]
  exact hDen.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hPup : (P.card:ℝ) ≤ (Q.card:ℝ)*(V:ℝ)) hC).trans_eq (by ring))

/-- The genuine coarse affine gain from the high-size uniform point
branching theorem. Actual point/slab fiber comparison supplies one
common shading cardinal, and every selected coarse affine cell
has an original incident fine pair. -/
theorem actual_coarse_slablet_gain {B k m j n:ℕ}(hn:n ≤ j)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hBox:∀p∈U,p∈unitCube (k+m))
    (I:Finset (ActualIncidence k m))(hI:I.Nonempty)
    (hPU:∀z∈I,z.1∈U)(hDU:∀z∈I,StrictGridDirection (B*j) z.2)
    (HU:UniqueSlabPerSlope (B*j) (B*n) I)
    {γ CP L K C Cbar a:ℝ}(hCP:0 ≤ CP)(hL:0 < L)(hK:0 ≤ K)(hC:0 ≤ C)
    (hPD:(U.card:ℝ) ≤ C*(I.image Prod.fst).card)
    (hSp:∀p∈I.image Prod.fst,directionGridSpread (B*j) (incidencePointDirections I p) γ CP)
    (hPC:∀p∈I.image Prod.fst,∀q∈I.image Prod.fst,
      ((incidencePointDirections I p).card:ℝ) ≤ K*(incidencePointDirections I q).card)
    (hFC:∀p F,(p,F)∈I.image (pointSlabLabel (B*j) (B*n))→∀q G,(q,G)∈I.image (pointSlabLabel (B*j) (B*n))→
        ((localSlabDirections (B*j) (B*n) I p F).card:ℝ) ≤ L*(localSlabDirections (B*j) (B*n) I q G).card)
    (hCbar:C ≤ Cbar)(hSbar:K*L*(L*CP) ≤ Cbar)
    (hGain:DenseFurstGain B k m n (cubeParent B n U) γ Cbar a):
    let A:=I.image (coarseAffineForPair (B*j) (B*n))
    ∃M:ℕ,0 < M∧Real.exp (macroLog B*a)*(M:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*A.card∧
      (∀p∈I.image Prod.fst,M ≤ ((incidencePointDirections I p).image (directionParent (B*j) (B*n))).card)∧
      ∀p∈I.image Prod.fst,(((incidencePointDirections I p).image (directionParent (B*j) (B*n))).card:ℝ) ≤ K*L*M:=by
  let A:=I.image (coarseAffineForPair (B*j) (B*n))
  let P:=I.image Prod.fst
  let Q:=cubeParent B n P
  let S0:=fun p=>(incidencePointDirections I p).image (directionParent (B*j) (B*n))
  have hnB:B*n ≤ B*j:=Nat.mul_le_mul_left B hn
  have hPP:P⊆U:=by intro p hp;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp;exact hPU z hz
  have hQsub:Q⊆cubeParent B n U:=Finset.image_subset_image hPP
  have hQN:Q.Nonempty:=(hI.image _).image _
  have hQden:=actual_uniform_parent_density hn hUg hU hPP hC hPD
  have hS0:∀p∈P,directionGridSpread (B*n) (S0 p) γ (L*CP):=actual_slablet_coarse_spread hnB I HU hCP hL hSp hFC
  have hVcomp:∀p∈P,∀q∈P,((S0 p).card:ℝ) ≤ K*L*(S0 q).card:=by
    intro p hp q hq
    unfold S0
    rw [←pointSlabLabels_card_direction I HU p,←pointSlabLabels_card_direction I HU q]
    exact pointSlabLabels_comparable I hK hL.le hPC hFC p hp q hq
  obtain ⟨pstar,hpstar,hMin⟩:=Finset.exists_min_image P (fun p=>(S0 p).card) (hI.image _)
  let M:=(S0 pstar).card
  have hM:0 < M:=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hpstar
    exact Finset.card_pos.mpr (⟨_,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (mem_fiberSet_actual.mpr ⟨hz,rfl⟩))⟩)
  have hRep:∀q:Param (k+m),∃p,q∈Q→p∈P∧snap (dyScale (B*n)) p=q:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
      exact ⟨p,fun _=>⟨hp,he⟩⟩
    · exact ⟨0,fun H=>(hq H).elim⟩
  choose p0 hRep using hRep
  have hChoose:∀q:Param (k+m),∃V:Finset (Lattice (k*m)),q∈Q→V⊆S0 (p0 q)∧V.card=M:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨V,hV,hVc⟩:=Finset.exists_subset_card_eq (hMin _ (hRep q hq).1)
      exact ⟨V,fun _=>⟨hV,hVc⟩⟩
    · exact ⟨∅,fun H=>(hq H).elim⟩
  choose V hV using hChoose
  have hVsub:∀q∈Q,V q⊆S0 (p0 q):=fun q hq=>(hV q hq).1
  have hVc:∀q∈Q,(V q).card=M:=fun q hq=>(hV q hq).2
  have hDir:∀q∈Q,∀g∈V q,StrictGridDirection (B*n) g:=by
    intro q hq g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hVsub q hq hg)
    obtain ⟨z,hz,hzv⟩:=Finset.mem_image.mp hv
    rw [←hzv]
    exact strictGridDirection_parent z.2 (hDU z (mem_fiberSet_actual.mp hz).1)
  have hVsp:∀q∈Q,directionGridSpread (B*n) (V q) γ Cbar:=by
    intro q hq
    apply directionGridSpread_mono_constant hSbar
    apply directionGridSpread_restrict (mul_nonneg hL.le hCP) (hVsub q hq) (K*L) (mul_nonneg hK hL.le) _ (hS0 _ (hRep q hq).1)
    rw [hVc q hq]
    exact hVcomp _ (hRep q hq).1 _ hpstar
  have hLow:=hGain Q hQN hQsub (hQden.trans (mul_le_mul_of_nonneg_right hCbar (Nat.cast_nonneg _))) M hM V hVc hDir hVsp
  let N:=fun c:AffineGridCode k m=>affineCoarseNeighbors (2*m+2:ℕ) c
  have hSub:affineGridFamily (B*n) Q V⊆A.biUnion N:=by
    intro c hc
    obtain ⟨q,hq,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hVsub q hq hg)
    obtain ⟨z,hz,hzv⟩:=Finset.mem_image.mp hv
    have hzp:z.1=p0 q:=(mem_fiberSet_actual.mp hz).2
    have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
    let c:=coarseAffineForPair (B*j) (B*n) z
    have hc:c∈A:=Finset.mem_image_of_mem _ hzI
    have H:=affine_parent_near hnB z.1 (hBox _ (hPU z hzI)) z.2 (fun i=>by
      have H0:=hDU z hzI i
      exact abs_le.mpr ⟨by linarith only [H0.1],H0.2.le⟩)
    rw [hzp,(hRep q hq).2,hzv] at H
    have HC:c=affineCodeParent (B*j) (B*n) (affinePairCode (B*j) (p0 q) v):=by unfold c coarseAffineForPair;rw [hzp,hzv]
    rw [←HC] at H
    exact Finset.mem_biUnion.mpr ⟨c,hc,affineCoarseNeighbors_symm H⟩
  have hNc:∀c∈A,(N c).card=(4*m+5)^k:=by
    intro c hc
    unfold N
    rw [affineCoarseNeighbors_card (by positivity)]
    have HE:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rw [HE]
  have hUp:(affineGridFamily (B*n) Q V).card ≤ (4*m+5)^k*A.card:=by
    calc
      _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
      _=∑_c∈A,(4*m+5)^k:=Finset.sum_congr rfl hNc
      _=_:=by simp;ring
  exact ⟨M,hM,hLow.trans (by exact_mod_cast hUp),hMin,fun p hp=>hVcomp p hp pstar hpstar⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZNonstickySmallAssembly -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma fineAffineOnPair_subset {k m j:ℕ}{P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}
    {I:Finset (ActualIncidence k m)}(hI:I⊆actualIncidences P S):
    I.image (fineAffineOnPair j)⊆affineGridFamily j P S:=by
  intro c hc
  obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hc
  obtain ⟨hp,hg⟩:=actualIncidences_mem.mp (hI hz)
  exact affineGridFamily_mem.mpr ⟨z.1,hp,z.2,hg,rfl⟩

/-- Actual small-critical-drop branch, with all coarse and fine
shadings produced from the same prepared incidence subset. The only
projection inputs are the verified actual high local theorem and
the previous critical exponent on a bounded chart. -/
theorem actual_nonsticky_small_assembly {k m B j n J M:ℕ}
    (hB:0<B)(hn:n≤j)(hJ:0<J)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hBox:∀p∈U,p∈unitCube (k+m))
    {S:Param (k+m)→Finset (Lattice (k*m))}{s C L E Cbar c η ρ e D:ℝ}
    (hC:0<C)(hL:1≤L)
    (hDir:∀p∈U,∀g∈S p,StrictGridDirection (B*j) g)
    (R:PreparedNonsticky k m (B*j) (B*n) J M U S s C L E)
    (hHigh:DenseFurstGain B k m n (cubeParent B n U) s Cbar c)
    (hCbar:L≤Cbar)(hSpbar:L*L*(L*(L*C))≤Cbar)
    {Jfine:ℕ}(hFineDepth:Jfine≤B*j-B*n)
    (hCrit:∀j n:ℕ,n≤j→Jfine≤j-n→∀I:Finset (ActualIncidence k m),I.Nonempty→
      (∀z∈I,z.1∈unitCube (k+m))→∀Mf:ℕ,0<Mf→∀C K:ℝ,0≤C→0≤K→K*C≤dyScale (j-n)^(-e)→
      (∀p F,(p,F)∈I.image (pointSlabLabel j n)→Mf≤(localSlabDirections j n I p F).card∧((localSlabDirections j n I p F).card:ℝ)≤K*Mf)→
      (∀p F,(p,F)∈I.image (pointSlabLabel j n)→directionGridSpread (j-n) (localSlabDirections j n I p F) s C)→
      (∀F∈I.image (coarseAffineForPair j n),LiteralGridFrostman (dyScale (j-n)) (k:ℝ) (dyScale (j-n)^(-e)) (j-n) (actualSlabletPoints j n (j-n) I F))→
      ∀F∈I.image (coarseAffineForPair j n),
        dyScale (j-n)^(η+ρ-(k:ℝ))*(Mf:ℝ)≤((4*m+5:ℕ)^k:ℝ)*(actualFiberImage I (coarseAffineForPair j n) (fineAffineOnPair j) F).card)
    (hDrop:∀a≤J,(k:ℝ)*(sparseScale (B*j-B*n) J a:ℝ)-D≤R.gx a)
    (hFrostmanConst:(2:ℝ)^(D+2*E+(k:ℝ)*(( (B*j-B*n)/J+1:ℕ):ℝ))≤dyScale (B*j-B*n)^(-e))
    (hFineSp:L*(L*C)≤dyScale (B*j-B*n)^(-e)):
    Real.exp (macroLog B*c)*dyScale (B*j-B*n)^(η+ρ-(k:ℝ))*(M:ℝ)≤
      L^4*(((4*m+5:ℕ)^k:ℝ)^2)*(affineGridFamily (B*j) U S).card:=by
  let I:=R.I
  let j0:=B*j
  let n0:=B*n
  let h:=j0-n0
  have hn0:n0≤j0:=Nat.mul_le_mul_left B hn
  have hL0:0<L:=by linarith only [hL]
  have hIP:∀z∈I,z.1∈U:=fun z hz=>(actualIncidences_mem.mp (R.sub hz)).1
  have hID:∀z∈I,StrictGridDirection j0 z.2:=fun z hz=>hDir _ (hIP z hz) _ (actualIncidences_mem.mp (R.sub hz)).2
  have hIB:∀z∈I,z.1∈unitCube (k+m):=fun z hz=>hBox _ (hIP z hz)
  obtain ⟨Mc,hMc,hCoarse,hCoarseMin,hCoarseMax⟩:=actual_coarse_slablet_gain hn hUg hU hBox I R.nonempty hIP hID R.unique
    (mul_nonneg hL0.le hC.le) hL0 hL0.le hL0.le R.density R.pointSpread R.pointComparable R.slabComparable hCbar hSpbar hHigh
  let V:=I.image (pointSlabLabel j0 n0)
  obtain ⟨w,hw,hMin⟩:=Finset.exists_min_image V (fun w=>(localSlabDirections j0 n0 I w.1 w.2).card) (R.nonempty.image _)
  let Mf:ℕ:=(localSlabDirections j0 n0 I w.1 w.2).card
  have hMf:0<Mf:=by
    unfold Mf
    rw [localSlabDirections_card]
    exact fiberSet_pos I (pointSlabLabel j0 n0) (mem_image_actual.mpr (mem_image_actual.mp (show w∈V from hw)))
  have hCard:∀p F,(p,F)∈V→Mf≤(localSlabDirections j0 n0 I p F).card∧
      ((localSlabDirections j0 n0 I p F).card:ℝ)≤L*Mf:=fun p F hp=>⟨hMin _ hp,R.slabComparable p F hp w.1 w.2 (by simpa only [Prod.eta] using hw)⟩
  have hFr:∀F∈I.image (coarseAffineForPair j0 n0),LiteralGridFrostman (dyScale h) (k:ℝ) (dyScale h^(-e)) h (actualSlabletPoints j0 n0 h I F):=by
    intro F hF
    have HH:=sparseGridPoints_frostman I h J J hJ hJ le_rfl (coarseAffineForPair j0 n0) (slabletLocalPoint j0 n0)
      R.gx R.gx0 E (fun a b hab hb w hw=>R.gxDesc a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))) (Nat.cast_nonneg (α:=ℝ) k) hDrop (mem_image_actual.mpr (mem_image_actual.mp hF))
    rw [sparseScale_end h J hJ] at HH
    have HE:actualSlabletPoints j0 n0 h I F=sparseGridPoints I h J J (coarseAffineForPair j0 n0) (slabletLocalPoint j0 n0) F:=by
      unfold actualSlabletPoints sparseGridPoints
      rw [sparseScale_end h J hJ]
    rw [HE]
    intro i hi v
    exact (HH i hi v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFrostmanConst (Real.rpow_nonneg (dyScale_pos i).le _)) (Nat.cast_nonneg _))
  have hFine:=hCrit j0 n0 hn0 hFineDepth I R.nonempty hIB Mf hMf (L*C) L (mul_nonneg hL0.le hC.le) hL0.le hFineSp hCard R.slabSpread hFr
  have hSlabs:∀p∈I.image Prod.fst,((pointSlabLabels j0 n0 I p).card:ℝ)≤(L*L)*(Mc:ℝ):=by
    intro p hp
    rw [pointSlabLabels_card_direction I R.unique p]
    exact hCoarseMax p hp
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  have H:=actual_slablet_small_drop_product I R.nonempty (Real.exp_nonneg _) (Real.rpow_nonneg (dyScale_pos h).le _)
    (Nat.cast_nonneg (α:=ℝ) Mc) (Nat.cast_nonneg (α:=ℝ) Mf) (mul_nonneg hL0.le hL0.le) hL0.le hL0.le
    (show 0≤Kf by unfold Kf;positivity) (show 0≤Kf by unfold Kf;positivity)
    R.mass hSlabs (fun p F hp=>(hCard p F hp).2) hCoarse hFine
  have hSub:=fineAffineOnPair_subset (j:=j0) R.sub
  change Real.exp (macroLog B*c)*dyScale h^(η+ρ-(k:ℝ))*(M:ℝ)≤ L^4*Kf^2*(affineGridFamily j0 U S).card
  exact H.trans (calc
    _≤(L*(L*L)*L)*Kf*Kf*((affineGridFamily j0 U S).card:ℝ):=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hSub) (by unfold Kf;positivity)
    _=_:=by unfold Kf;ring)
end
end R339.CSWZ

end

/-! ## R339.CSWZProtectedDirectionUnion -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual protected weighted union of direction families. The original
fine weights are exact summed child cardinalities. Retained weights may
come from ANY subset of those incidences, provided mass at the slablet
is protected and the retained child multiplicities are comparable.
This absorbs the direction-weight dyadic selection in CSWZ II
Lemma 3.17(ii) without a spurious uniform union assumption. -/
theorem actual_protected_direction_union {I:Type*}{k m j n:ℕ}(hn:n≤j)
    (P:Finset I)(S:I→Finset (Lattice (k*m)))(T:Finset (Lattice (k*m)))(hT:T.Nonempty)
    (w:Lattice (k*m)→ℕ){s C L κ:ℝ}(hC:0≤C)(hL:0<L)(hκ:0<κ)
    (hS:∀p∈P,directionGridSpread j (S p) s C)
    (hW:∀g∈T,0<w g∧w g≤∑p∈P,((S p).filter fun u=>directionParent j n u=g).card)
    (hComp:∀u∈T,∀v∈T,(w u:ℝ)≤L*(w v:ℝ))
    (hRet:κ*(∑p∈P,(S p).card:ℝ)≤∑g∈T,(w g:ℝ)):
    directionGridSpread n T s (C*L/κ):=by
  obtain ⟨g,hg,hMin⟩:=Finset.exists_min_image T w hT
  let H:=w g
  have hH:0<H:=(hW g hg).1
  have hLower:∀v∈T,H≤∑p∈P,((S p).filter fun u=>directionParent j n u=v).card:=
    fun v hv=>(hMin v hv).trans (hW v hv).2
  have hTotal:κ*(∑p∈P,(S p).card:ℝ)≤L*(H:ℝ)*T.card:=hRet.trans (calc
    _≤∑_v∈T,L*(H:ℝ):=Finset.sum_le_sum fun v hv=>hComp v hv g hg
    _=_:=by simp [nsmul_eq_mul];ring)
  have hRatio:κ/L*(∑p∈P,(S p).card:ℝ)≤(H:ℝ)*T.card:=by
    apply (mul_le_mul_iff_left₀ hL).mp
    calc
      _=κ*(∑p∈P,(S p).card:ℝ):=by field_simp <;> ring
      _≤_:=hTotal.trans_eq (by ring)
  have E:=direction_almost_cover_spread hn P S T H hH s C (κ/L) (div_pos hκ hL) hC hS hLower hRatio
  convert E using 1
  field_simp
end
end R339.CSWZ

end

/-! ## R339.CSWZPairFiberRegularization -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

lemma pair_fiber_partition {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B)(a:A):
    (fiberSet T X a).card=∑b∈actualFiberImage T X Y a,(fiberSet T (fun z=>(X z,Y z)) (a,b)).card:=by
  let W:=fiberSet T X a
  have hY:∀z∈W,Y z∈actualFiberImage T X Y a:=fun z hz=>
    actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hY]
  apply Finset.sum_congr rfl
  intro b hb
  have HE:W.filter (fun z=>Y z=b)=fiberSet T (fun z=>(X z,Y z)) (a,b):=by
    ext z
    simp only [W,fiberSet,Finset.mem_filter,Prod.mk.injEq]
    tauto
  rw [HE]

/-- Count actual distinct Y labels per X fiber using comparison of
the original X and joint (X,Y) incidence multiplicities. The proof
uses exact double counting rather than an independence premise. -/
theorem actual_pair_fiber_comparable {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B){K L:ℝ}(hK:0 ≤ K)(hL:0 ≤ L)
    (hX:∀a∈T.image X,∀a'∈T.image X,(fiberSet T X a).card ≤ K*(fiberSet T X a').card)
    (hXY:∀v∈T.image (fun z=>(X z,Y z)),∀w∈T.image (fun z=>(X z,Y z)),
      (fiberSet T (fun z=>(X z,Y z)) v).card ≤ L*(fiberSet T (fun z=>(X z,Y z)) w).card):
    ∀a∈T.image X,∀a'∈T.image X,
      ((actualFiberImage T X Y a).card:ℝ) ≤ K*L*(actualFiberImage T X Y a').card:=by
  intro a ha a' ha'
  let U:=actualFiberImage T X Y a
  let V:=actualFiberImage T X Y a'
  let m:=fun a=>((fiberSet T X a).card:ℝ)
  let w:=fun a b=>((fiberSet T (fun z=>(X z,Y z)) (a,b)).card:ℝ)
  have hPart:∀b,m b=∑v∈actualFiberImage T X Y b,w b v:=fun b=>by
    unfold m w
    exact_mod_cast pair_fiber_partition T X Y b
  have hDouble:(U.card:ℝ)*m a' ≤ L*(V.card:ℝ)*m a:=by
    rw [hPart a,hPart a']
    calc
      _=∑_u∈U,∑v∈V,w a' v:=by simp [nsmul_eq_mul,V]
      _ ≤ ∑u∈U,∑_v∈V,L*w a u:=by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨x,hx,hXx,hYx⟩:=actualFiberImage_mem.mp hu
        obtain ⟨y,hy,hXy,hYy⟩:=actualFiberImage_mem.mp hv
        have hU:(a,u)∈T.image (fun z=>(X z,Y z)):=Finset.mem_image.mpr ⟨x,hx,Prod.ext hXx hYx⟩
        have hV:(a',v)∈T.image (fun z=>(X z,Y z)):=Finset.mem_image.mpr ⟨y,hy,Prod.ext hXy hYy⟩
        exact hXY _ hV _ hU
      _=_:=by simp [nsmul_eq_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm,U,V]
  have hm:0 < m a':=by
    unfold m
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp ha'
    exact_mod_cast (Finset.card_pos.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,he⟩⟩:0 < (fiberSet T X a').card)
  apply (mul_le_mul_iff_left₀ hm).mp
  exact hDouble.trans ((mul_le_mul_of_nonneg_left (hX a ha a' ha') (mul_nonneg hL (Nat.cast_nonneg _))).trans_eq (by ring))

/-- Simultaneous protected comparison for an arbitrary finite family
of heterogeneous original observation maps and ALL their pairs.
The two-variable fibers are actual images, counted exactly.
The fixed logarithmic cost depends only on the number of maps. -/
theorem actual_joint_pair_regularize {I:Type*}{R:ℕ}(hR:0 < R){A:Fin R→Type*}
    (J:Finset I)(hJ:J.Nonempty)(Z:(i:Fin R)→I→A i):
    let N:ℕ:=R+R*R
    let L:ℝ:=(Nat.log 2 J.card+1:ℕ)
    let κ:ℝ:=1/(2*(N:ℝ)*L^N)
    ∃T⊆J,T.Nonempty∧(J.card:ℝ)/(2*L^N) ≤ T.card∧
      (∀i,Protected J T (Z i) κ)∧
      (∀i j,Protected J T (fun z=>(Z i z,Z j z)) κ)∧
      (∀i,∀a∈T.image (Z i),∀b∈T.image (Z i),(fiberSet T (Z i) a).card ≤ (2/κ)*(fiberSet T (Z i) b).card)∧
      (∀i j,∀a∈T.image (fun z=>(Z i z,Z j z)),∀b∈T.image (fun z=>(Z i z,Z j z)),
        (fiberSet T (fun z=>(Z i z,Z j z)) a).card ≤ (2/κ)*(fiberSet T (fun z=>(Z i z,Z j z)) b).card)∧
      ∀i j,∀a∈T.image (Z i),∀b∈T.image (Z i),
        ((actualFiberImage T (Z i) (Z j) a).card:ℝ) ≤ (2/κ)^2*(actualFiberImage T (Z i) (Z j) b).card:=by
  let N:=R+R*R
  let L:ℝ:=(Nat.log 2 J.card+1:ℕ)
  let κ:ℝ:=1/(2*(N:ℝ)*L^N)
  let E:Fin N≃Fin R⊕(Fin R×Fin R):=finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  let U:=(Σ i:Fin R,A i)⊕(Σ ij:Fin R×Fin R,A ij.1×A ij.2)
  let e:=fun (i:Fin R) (x:A i)=>(Sum.inl (Sigma.mk i x):U)
  let f:=fun (i j:Fin R) (x:A i×A j)=>(Sum.inr (Sigma.mk (i,j) x):U)
  have he:∀i,Function.Injective (e i):=by
    intro i x y H
    injection H with H'
    exact eq_of_heq (Sigma.mk.inj_iff.mp H').2
  have hf:∀i j,Function.Injective (f i j):=by
    intro i j x y H
    injection H with H'
    exact eq_of_heq (Sigma.mk.inj_iff.mp H').2
  let W:Fin N→I→U:=fun r x=>
    match E r with
    | Sum.inl i => e i (Z i x)
    | Sum.inr (i,j) => f i j (Z i x,Z j x)
  have hN:0 < N:=by unfold N;omega
  have hκ:0 < κ:=by unfold κ L;positivity
  obtain ⟨T,hTJ,hT,hRet,hPro,hComp⟩:=joint_fiber_protect_uniform hN J hJ W
  have HSingle:∀i,W (E.symm (Sum.inl i))=e i∘Z i:=by
    intro i
    funext x
    simp [W]
  have HPair:∀i j,W (E.symm (Sum.inr (i,j)))=f i j∘(fun z=>(Z i z,Z j z)):=by
    intro i j
    funext x
    simp [W]
  have hP:∀i,Protected J T (Z i) κ:=by
    intro i
    have H:=hPro (E.symm (Sum.inl i))
    rw [HSingle i] at H
    exact protected_comp_extract J T (Z i) (e i) (he i) κ H
  have hPP:∀i j,Protected J T (fun z=>(Z i z,Z j z)) κ:=by
    intro i j
    have H:=hPro (E.symm (Sum.inr (i,j)))
    rw [HPair i j] at H
    exact protected_comp_extract J T _ (f i j) (hf i j) κ H
  have hC:∀i,∀a∈T.image (Z i),∀b∈T.image (Z i),(fiberSet T (Z i) a).card ≤ (2/κ)*(fiberSet T (Z i) b).card:=by
    intro i
    have H:=hComp (E.symm (Sum.inl i))
    rw [HSingle i] at H
    exact comparable_comp_extract T (Z i) (e i) (he i) (2/κ) H
  have hCC:∀i j,∀a∈T.image (fun z=>(Z i z,Z j z)),∀b∈T.image (fun z=>(Z i z,Z j z)),
      (fiberSet T (fun z=>(Z i z,Z j z)) a).card ≤ (2/κ)*(fiberSet T (fun z=>(Z i z,Z j z)) b).card:=by
    intro i j
    have H:=hComp (E.symm (Sum.inr (i,j)))
    rw [HPair i j] at H
    intro a ha b hb
    exact comparable_comp_extract T _ (f i j) (hf i j) (2/κ) H a (mem_image_actual.mpr (mem_image_actual.mp ha)) b (mem_image_actual.mpr (mem_image_actual.mp hb))
  refine ⟨T,hTJ,hT,hRet,hP,hPP,hC,hCC,?_⟩
  intro i j a ha b hb
  have H:=actual_pair_fiber_comparable T (Z i) (Z j) (K:=2/κ) (L:=2/κ) (by positivity) (by positivity) (hC i) (hCC i j) a ha b hb
  simpa only [pow_two] using H
end
end R339.CSWZ

end

/-! ## R339.CSWZProtectedSlabletUnion -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma slabletPointLabel_same {k m j n h:ℕ}{z w:ActualIncidence k m}
    (hp:z.1=w.1)(hF:coarseAffineForPair j n z=coarseAffineForPair j n w):
    slabletPointLabel j n h z=slabletPointLabel j n h w:=by
  unfold slabletPointLabel slabletLocalPoint
  rw [hp,hF]

/-- Exact actual correspondence between incidences in one slablet and
the local normalized fine direction families of all its original
points. The slablet map is independent of the particular direction
once the actual coarse affine cell is fixed. -/
theorem actual_slablet_incidence_union {k m j n h:ℕ}(I:Finset (ActualIncidence k m))
    (a:AffineGridCode k m×Param (k+m)):
    let X:=slabletPointLabel (k:=k) (m:=m) j n h
    let W:=fiberSet I X a
    let P:=W.image Prod.fst
    let S:=fun p=>localSlabDirections j n I p a.1
    let e:=fun z:ActualIncidence k m=>(z.1,slabletGridShift j n z.2 a.1.1)
    W.image e=actualIncidences P S:=by
  let X:=slabletPointLabel (k:=k) (m:=m) j n h
  let W:=fiberSet I X a
  let P:=W.image Prod.fst
  let S:=fun p=>localSlabDirections j n I p a.1
  let e:=fun z:ActualIncidence k m=>(z.1,slabletGridShift j n z.2 a.1.1)
  ext v
  constructor
  · intro hv
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
    have hzI: z∈I:=(mem_fiberSet_actual.mp hz).1
    have hzF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst (mem_fiberSet_actual.mp hz).2
    exact actualIncidences_mem.mpr ⟨mem_image_actual.mpr ⟨z,hz,rfl⟩,
      mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hzI,Prod.ext rfl hzF⟩,rfl⟩⟩
  · intro hv
    obtain ⟨hvP,hvS⟩:=actualIncidences_mem.mp hv
    obtain ⟨w,hw,hwp⟩:=mem_image_actual.mp hvP
    obtain ⟨z,hz,hez⟩:=mem_image_actual.mp hvS
    have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
    have hzp:z.1=v.1:=congrArg (fun v:Param (k+m)×AffineGridCode k m=>v.1) (mem_fiberSet_actual.mp hz).2
    have hzF:coarseAffineForPair j n z=a.1:=congrArg Prod.snd (mem_fiberSet_actual.mp hz).2
    have hwF:coarseAffineForPair j n w=a.1:=congrArg Prod.fst (mem_fiberSet_actual.mp hw).2
    have hzX:X z=a:=(slabletPointLabel_same (hzp.trans hwp.symm) (hzF.trans hwF.symm)).trans (mem_fiberSet_actual.mp hw).2
    exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hzI,hzX⟩,Prod.ext hzp hez⟩

lemma actual_slablet_direction_weight {k m j n h:ℕ}(I:Finset (ActualIncidence k m))
    (a:AffineGridCode k m×Param (k+m))(g:Lattice (k*m)):
    let X:=slabletPointLabel (k:=k) (m:=m) j n h
    let D:=slabletMidDirection (k:=k) (m:=m) j n h
    let W:=fiberSet I X a
    let P:=W.image Prod.fst
    let S:=fun p=>localSlabDirections j n I p a.1
    (fiberSet I (fun z=>(X z,D z)) (a,g)).card=
      ∑p∈P,((S p).filter fun u=>directionParent (j-n) h u=g).card:=by
  let X:=slabletPointLabel (k:=k) (m:=m) j n h
  let D:=slabletMidDirection (k:=k) (m:=m) j n h
  let W:=fiberSet I X a
  let P:=W.image Prod.fst
  let S:=fun p=>localSlabDirections j n I p a.1
  let S':=fun p=>(S p).filter fun u=>directionParent (j-n) h u=g
  let e:=fun z:ActualIncidence k m=>(z.1,slabletGridShift j n z.2 a.1.1)
  let V:=fiberSet I (fun z=>(X z,D z)) (a,g)
  have he:Function.Injective e:=by
    intro z w H
    change (z.1,slabletGridShift j n z.2 a.1.1)=(w.1,slabletGridShift j n w.2 a.1.1) at H
    have H0:=congrArg Prod.fst H
    have H1:=congrArg Prod.snd H
    exact Prod.ext H0 (slabletGridShift_inj j n a.1.1 H1)
  have hE:V.image e=actualIncidences P S':=by
    ext v
    constructor
    · intro hv
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
      have hzX:X z=a:=congrArg Prod.fst (mem_fiberSet_actual.mp hz).2
      have hzD:D z=g:=congrArg Prod.snd (mem_fiberSet_actual.mp hz).2
      have hzW:z∈W:=mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hz).1,hzX⟩
      have hv0:e z∈actualIncidences P S:=by rw [←actual_slablet_incidence_union I a];exact mem_image_actual.mpr ⟨z,hzW,rfl⟩
      have hDF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst hzX
      have hPar:directionParent (j-n) h (e z).2=g:=by
        change directionParent (j-n) h (slabletGridShift j n z.2 a.1.1)=g
        rw [←hDF];exact hzD
      exact actualIncidences_mem.mpr ⟨(actualIncidences_mem.mp hv0).1,Finset.mem_filter.mpr ⟨(actualIncidences_mem.mp hv0).2,hPar⟩⟩
    · intro hv
      obtain ⟨hvP,hvD⟩:=actualIncidences_mem.mp hv
      have hv0:v∈actualIncidences P S:=actualIncidences_mem.mpr ⟨hvP,(Finset.mem_filter.mp hvD).1⟩
      rw [←actual_slablet_incidence_union I a] at hv0
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv0
      have hzX:X z=a:=(mem_fiberSet_actual.mp hz).2
      have hDF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst hzX
      have hzD:D z=g:=by
        change directionParent (j-n) h (slabletGridShift j n z.2 (coarseAffineForPair j n z).1)=g
        rw [hDF]
        exact (Finset.mem_filter.mp hvD).2
      exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hz).1,Prod.ext hzX hzD⟩,rfl⟩
  change V.card=∑p∈P,(S' p).card
  rw [←Finset.card_image_of_injective V he,hE,actualIncidences_card]

/-- Exact Lemma 3.17(ii)-type inheritance for the actual union
direction family on every retained slablet. It uses protection on
the actual slablet map and comparison of retained joint multiplicities,
not hypothetical uniform child counts. -/
theorem actual_protected_slablet_union {k m j n h:ℕ}(hh:h≤j-n)
    {I T:Finset (ActualIncidence k m)}(hT:T⊆I){s C L κ:ℝ}(hC:0≤C)(hL:0<L)(hκ:0<κ)
    (hOriginal:∀p F,(p,F)∈I.image (pointSlabLabel j n)→directionGridSpread (j-n) (localSlabDirections j n I p F) s C)
    (hProtected:Protected I T (slabletPointLabel j n h) κ)
    (hComp:∀v∈T.image (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)),
      ∀w∈T.image (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)),
      ((fiberSet T (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)) v).card:ℝ)≤
        L*(fiberSet T (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)) w).card):
    ∀a∈T.image (slabletPointLabel j n h),directionGridSpread h (slabletUnionDirections j n h T a.1 a.2) s (C*L/κ):=by
  intro a ha
  let X:=slabletPointLabel (k:=k) (m:=m) j n h
  let D:=slabletMidDirection (k:=k) (m:=m) j n h
  let W:=fiberSet I X a
  let P:=W.image Prod.fst
  let S:=fun p=>localSlabDirections j n I p a.1
  let V:=slabletUnionDirections j n h T a.1 a.2
  let w:=fun g=>(fiberSet T (fun z=>(X z,D z)) (a,g)).card
  have hVN:V.Nonempty:=by
    change (actualFiberImage T X D (a.1,a.2)).Nonempty
    rw [Prod.eta]
    exact actualFiberImage_nonempty ha
  have hVeq:V=actualFiberImage T X D a:=by unfold V slabletUnionDirections;rw [Prod.eta]
  have hS:∀p∈P,directionGridSpread (j-n) (S p) s C:=by
    intro p hp
    obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
    have hzF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst (mem_fiberSet_actual.mp hz).2
    exact hOriginal _ _ (mem_image_actual.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,Prod.ext hzp hzF⟩)
  have hW:∀g∈V,0<w g∧w g≤∑p∈P,((S p).filter fun u=>directionParent (j-n) h u=g).card:=by
    intro g hg
    rw [hVeq] at hg
    obtain ⟨z,hz,hzX,hzD⟩:=actualFiberImage_mem.mp hg
    have hWG:0<w g:=Finset.card_pos.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,Prod.ext hzX hzD⟩⟩
    refine ⟨hWG,?_⟩
    exact (fiberSet_card_le hT (fun z=>(X z,D z)) (a,g)).trans (actual_slablet_direction_weight I a g).le
  have hWC:∀u∈V,∀v∈V,(w u:ℝ)≤L*(w v:ℝ):=by
    intro u hu v hv
    rw [hVeq] at hu hv
    obtain ⟨z,hz,hzX,hzD⟩:=actualFiberImage_mem.mp hu
    obtain ⟨w,hw,hwX,hwD⟩:=actualFiberImage_mem.mp hv
    exact hComp (a,u) (mem_image_actual.mpr ⟨z,hz,Prod.ext hzX hzD⟩) (a,v) (mem_image_actual.mpr ⟨w,hw,Prod.ext hwX hwD⟩)
  have hOrigCount:W.card=∑p∈P,(S p).card:=by
    let e:=fun z:ActualIncidence k m=>(z.1,slabletGridShift j n z.2 a.1.1)
    have hInj:Function.Injective e:=by
      intro z w H
      change (z.1,slabletGridShift j n z.2 a.1.1)=(w.1,slabletGridShift j n w.2 a.1.1) at H
      have H0:=congrArg Prod.fst H
      have H1:=congrArg Prod.snd H
      exact Prod.ext H0 (slabletGridShift_inj j n a.1.1 H1)
    have HE:W.image e=actualIncidences P S:=actual_slablet_incidence_union I a
    rw [←Finset.card_image_of_injective W hInj,HE,actualIncidences_card]
  have hRetCount:(fiberSet T X a).card=∑g∈V,w g:=by rw [hVeq];exact pair_fiber_partition T X D a
  have hRet:κ*(∑p∈P,(S p).card:ℝ)≤∑g∈V,(w g:ℝ):=by
    rw [←Nat.cast_sum,←hOrigCount,←Nat.cast_sum,←hRetCount]
    exact hProtected a (mem_image_actual.mpr (mem_image_actual.mp ha))
  exact actual_protected_direction_union hh P S V hVN w hC hL hκ hS hW hWC hRet
end
end R339.CSWZ

end

/-! ## R339.CSWZPhysicalZoomKT -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Actual physical zoom inside an occupied dyadic cube preserves strict
half-open coordinates. -/
lemma zoomMap_half {d n:ℕ}{p q:Param d}(hq:snap (dyScale n) p=q):
    ∀i,0≤zoomMap n q p i∧zoomMap n q p i<1:=by
  subst q
  intro i
  let Δ:=dyScale n
  have hΔ:=dyScale_pos n
  have hp:=((gridCell_iff hΔ p (gridIndex Δ p)).mpr rfl) i
  have hLo:0≤p i-snap Δ p i:=sub_nonneg.mpr hp.1
  have hHi:p i-snap Δ p i<Δ:=by change p i-(gridIndex Δ p i:ℝ)*Δ<Δ;linarith only [hp.2]
  change 0≤Δ⁻¹*(p i-snap Δ p i)∧Δ⁻¹*(p i-snap Δ p i)<1
  exact ⟨mul_nonneg (inv_nonneg.mpr hΔ.le) hLo,(mul_lt_mul_of_pos_left hHi (inv_pos.mpr hΔ)).trans_eq (inv_mul_cancel₀ hΔ.ne')⟩

/-- Exact literal KT nonconcentration under an arbitrary physical-depth
spatial zoom, not just a macro-grid depth. The same constant suffices:
a nonempty local grid cell maps into ONE aligned original dyadic cell. -/
theorem actual_zoom_literal_KT {d j n:ℕ}(hn:n≤j){P W:Finset (Param d)}(hPg:GridPoints (dyScale j) P)
    (hW:W⊆P)(q:Param d)(hq:∀p∈W,snap (dyScale n) p=q)
    {t C:ℝ}(hC:0≤C)(H:LiteralGridKatzTao (dyScale j) t C j P):
    LiteralGridKatzTao (dyScale (j-n)) t C (j-n) (zoomPoints n q W):=by
  let Z:=zoomPoints n q W
  have hZG:GridPoints (dyScale (j-n)) Z:=zoomPoints_grid hn W (gridPoint_subset hPg hW) q hq
  intro i hi v
  let A:=Z.filter fun z=>z∈gridCell (dyScale i) v
  rw [gridPoint_card (dyScale_pos _) (gridPoint_subset hZG (Finset.filter_subset _ _))]
  change (A.card:ℝ)≤_
  by_cases ha:A.Nonempty
  · obtain ⟨z,hz⟩:=ha
    obtain ⟨p,hp,hpz⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hz).1
    let u:=gridIndex (dyScale (n+i)) p
    have hni:n≤n+i:=by omega
    have hin:n+i≤j:=by omega
    have hCell: snap (dyScale i) (zoomMap n q p)=gridCenter (dyScale i) v:=by
      change gridCenter (dyScale i) (gridIndex (dyScale i) (zoomMap n q p))=_
      rw [hpz,(gridCell_iff (dyScale_pos i) z v).mp (Finset.mem_filter.mp hz).2]
    have hSub:A⊆(P.filter fun x=>x∈gridCell (dyScale (n+i)) u).image (zoomMap n q):=by
      intro x hx
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      have hyC:snap (dyScale i) (zoomMap n q y)=gridCenter (dyScale i) v:=
        congrArg (gridCenter (dyScale i)) ((gridCell_iff (dyScale_pos i) _ _).mp (Finset.mem_filter.mp hx).2)
      have HE:snap (dyScale i) (zoomMap n q y)=snap (dyScale i) (zoomMap n q p):=hyC.trans hCell.symm
      have h1:=snap_zoomMap hni y q (hq y hy)
      have h2:=snap_zoomMap hni p q (hq p hp)
      rw [show n+i-n=i by omega] at h1 h2
      rw [h1,h2] at HE
      have hFine:=zoomMap_injective n q HE
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hW hy,(gridCell_iff (dyScale_pos (n+i)) _ _).mpr
        (gridCenter_injective (dyScale_pos _) hFine)⟩,rfl⟩
    have HH:=H (n+i) hin u
    rw [gridPoint_card (dyScale_pos j) (gridPoint_subset hPg (Finset.filter_subset _ _))] at HH
    have hRatio:dyScale (n+i)/dyScale j=dyScale i/dyScale (j-n):=by
      have E:dyScale j=dyScale n*dyScale (j-n):=by
        calc
          dyScale j=dyScale (n+(j-n)):=congrArg dyScale (by omega)
          _=_:=dyScale_add_nat _ _
      rw [dyScale_add_nat,E]
      field_simp [(dyScale_pos n).ne',(dyScale_pos (j-n)).ne'] <;> ring
    rw [hRatio] at HH
    exact (show (A.card:ℝ)≤((P.filter fun x=>x∈gridCell (dyScale (n+i)) u).card:ℝ) by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le).trans HH
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg (dyScale_pos _).le (dyScale_pos _).le) _)

/-- Actual physical cell contribution to the larger-drop global count
(3.37). The previous actual KT estimate is applied to a genuine aligned
zoom set. Every selected normalized direction cell carries at least H
distinct original fine directions; the exact affine recovery is the
previously kernel-checked affine_zoom_local_lower. -/
theorem actual_physical_zoom_KT_gain {k m j n:ℕ}(hn:n≤j){P W:Finset (Param (k+m))}
    (hPg:GridPoints (dyScale j) P)(hW:W⊆P)(hWn:W.Nonempty)(q:Param (k+m))(hq:∀p∈W,snap (dyScale n) p=q)
    {s e loss C:ℝ}(hC:0≤C)(hCbar:C≤(dyScale (j-n))^(-e))
    (hP:LiteralGridKatzTao (dyScale j) (k:ℝ) C j P)
    (hK:PositiveKTAt 1 k m (j-n) s e loss)
    (S T:Param (k+m)→Finset (Lattice (k*m)))(M H:ℕ)(hM:0<M)
    (hCard:∀p∈W,(T p).card=M)(hDir:∀p∈W,∀g∈T p,StrictGridDirection (j-n) g)
    (hSp:∀p∈W,directionGridSpread (j-n) (T p) s ((dyScale (j-n))^(-e)))
    (hChild:∀p∈W,∀g∈T p,H≤((S p).filter fun v=>directionParent j (j-n) v=g).card):
    dyScale (j-n)^loss*(W.card:ℝ)*(M:ℝ)*(H:ℝ) ≤ ((2*m+5:ℕ)^k:ℝ)*(affineGridFamily j W S).card:=by
  let Z:=zoomPoints n q W
  unfold PositiveKTAt at hK
  simp only [baseScale,one_mul] at hK
  let V:=zoomShadings n q T
  have hZn:Z.Nonempty:=hWn.image _
  have hZG:=zoomPoints_grid hn W (gridPoint_subset hPg hW) q hq
  have hHalf:∀x∈Z,∀i,0≤x i∧x i<1:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact zoomMap_half (hq p hp)
  have hZ0:=actual_zoom_literal_KT hn hPg hW q hq hC hP
  have hZKT:LiteralGridKatzTao (dyScale (j-n)) (k:ℝ) ((dyScale (j-n))^(-e)) (j-n) Z:=fun i hi v=>
    (hZ0 i hi v).trans (mul_le_mul_of_nonneg_right hCbar (Real.rpow_nonneg (div_nonneg (dyScale_pos _).le (dyScale_pos _).le) _))
  have hRep:∀x∈Z,q+dyScale n • x∈W:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    rwa [zoomMap_inv]
  have HH:dyScale (j-n)^loss*(Z.card:ℝ)*(M:ℝ)≤(affineGridFamily (j-n) Z V).card:=by
    simpa only [baseScale,one_mul] using hK Z hZn hHalf hZG hZKT M hM V
      (fun x hx=>hCard _ (hRep x hx)) (fun x hx g hg=>hDir _ (hRep x hx) g hg) (fun x hx=>hSp _ (hRep x hx))
  rw [show Z.card=W.card from zoomPoints_card _ _ _] at HH
  have HA:((affineGridFamily (j-n) Z V).card:ℝ)*(H:ℝ) ≤ ((2*m+5:ℕ)^k:ℝ)*(affineGridFamily j W S).card:=by
    have E:=affine_zoom_local_lower hn q W hq S T H hChild
    exact_mod_cast (E.trans_eq (mul_comm _ _))
  exact (mul_le_mul_of_nonneg_right HH (Nat.cast_nonneg _)).trans HA
end
end R339.CSWZ

end

/-! ## R339.CSWZPhysicalBucketSum -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma incidencePointDirections_mem {k m:ℕ}{I:Finset (ActualIncidence k m)}{p:Param (k+m)}{g:Lattice (k*m)}:
    g∈incidencePointDirections I p↔(p,g)∈I:=by
  constructor
  · intro hg
    obtain ⟨z,hz,he⟩:=mem_image_actual.mp hg
    have hzp:z.1=p:=(mem_fiberSet_actual.mp hz).2
    have H:z=(p,g):=Prod.ext hzp he
    exact H ▸ (mem_fiberSet_actual.mp hz).1
  · intro hg
    exact mem_image_actual.mpr ⟨(p,g),mem_fiberSet_actual.mpr ⟨hg,rfl⟩,rfl⟩

/-- Actual physical-point-cell sum (3.37) and actual global overlap
payment. Each genuine point bucket receives the true KT zoomed estimate
and the exact fine direction multiplicity. No false disjointness of
affine images from different point buckets is assumed. -/
theorem actual_physical_bucket_sum {k m j a:ℕ}(ha:a≤j)
    (I:Finset (ActualIncidence k m))(hI:I.Nonempty)
    (hPg:GridPoints (dyScale j) (I.image Prod.fst))
    {s e loss C Hov:ℝ}(hC:0≤C)(hCbar:C≤dyScale (j-a)^(-e))(hHov:0≤Hov)
    (hPKT:LiteralGridKatzTao (dyScale j) (k:ℝ) C j (I.image Prod.fst))
    (hKT:PositiveKTAt 1 k m (j-a) s e loss)
    (T:Param (k+m)→Finset (Lattice (k*m)))(Mz Hz:ℕ)(hMz:0<Mz)
    (hCard:∀p∈I.image Prod.fst,(T p).card=Mz)
    (hDir:∀p∈I.image Prod.fst,∀g∈T p,StrictGridDirection (j-a) g)
    (hSp:∀p∈I.image Prod.fst,directionGridSpread (j-a) (T p) s (dyScale (j-a)^(-e)))
    (hChild:∀p∈I.image Prod.fst,∀g∈T p,Hz≤((incidencePointDirections I p).filter fun v=>directionParent j (j-a) v=g).card)
    (hOverlap:∀c∈I.image (fineAffineOnPair j),
      ((actualFiberImage I (fineAffineOnPair j) (fun z=>gridIndex (dyScale a) z.1) c).card:ℝ)≤Hov):
    dyScale (j-a)^loss*((I.image Prod.fst).card:ℝ)*(Mz:ℝ)*(Hz:ℝ)≤
      ((2*m+5:ℕ)^k:ℝ)*Hov*(I.image (fineAffineOnPair j)).card:=by
  let P:=I.image Prod.fst
  let X:=fun z:ActualIncidence k m=>gridIndex (dyScale a) z.1
  let Y:=fineAffineOnPair (k:=k) (m:=m) j
  let Q:=I.image X
  let W:=fun q:Lattice (k+m)=>P.filter fun p=>gridIndex (dyScale a) p=q
  let S:=incidencePointDirections I
  let K:ℝ:=((2*m+5:ℕ)^k:ℝ)
  have hW:∀q,W q⊆P:=fun _=>Finset.filter_subset _ _
  have hWn:∀q∈Q,(W q).Nonempty:=by
    intro q hq
    obtain ⟨z,hz,hzq⟩:=mem_image_actual.mp hq
    exact ⟨z.1,Finset.mem_filter.mpr ⟨mem_image_actual.mpr ⟨z,hz,rfl⟩,hzq⟩⟩
  have hA:∀q∈Q,affineGridFamily j (W q) S=actualFiberImage I X Y q:=by
    intro q hq
    ext c
    constructor
    · intro hc
      obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
      exact actualFiberImage_mem.mpr ⟨(p,g),incidencePointDirections_mem.mp hg,(Finset.mem_filter.mp hp).2,rfl⟩
    · intro hc
      obtain ⟨z,hz,hX,rfl⟩:=actualFiberImage_mem.mp hc
      exact affineGridFamily_mem.mpr ⟨z.1,Finset.mem_filter.mpr ⟨mem_image_actual.mpr ⟨z,hz,rfl⟩,hX⟩,z.2,incidencePointDirections_mem.mpr (by cases z;exact hz),rfl⟩
  have hEach:∀q∈Q,dyScale (j-a)^loss*((W q).card:ℝ)*(Mz:ℝ)*(Hz:ℝ)≤K*(actualFiberImage I X Y q).card:=by
    intro q hq
    have H:=actual_physical_zoom_KT_gain ha hPg (hW q) (hWn q hq) (gridCenter (dyScale a) q)
      (fun p hp=>congrArg (gridCenter (dyScale a)) (Finset.mem_filter.mp hp).2)
      hC hCbar hPKT hKT S T Mz Hz hMz (fun p hp=>hCard p (hW q hp)) (fun p hp=>hDir p (hW q hp))
      (fun p hp=>hSp p (hW q hp)) (fun p hp g hg=>hChild p (hW q hp) g hg)
    rwa [hA q hq] at H
  have hPart:P.card=∑q∈Q,(W q).card:=Finset.card_eq_sum_card_fiberwise (f:=gridIndex (dyScale a)) (fun p hp=>by
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hp
    exact mem_image_actual.mpr ⟨z,hz,rfl⟩)
  have hL:dyScale (j-a)^loss*(P.card:ℝ)*(Mz:ℝ)*(Hz:ℝ)≤K*(∑q∈Q,((actualFiberImage I X Y q).card:ℝ)):=by
    rw [hPart,Nat.cast_sum]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum hEach
  exact hL.trans ((mul_le_mul_of_nonneg_left (actual_sum_fiber_upper I X Y hOverlap) (by unfold K;positivity)).trans_eq (by ring))
end
end R339.CSWZ

end

/-! ## R339.CSWZLargeRefinement -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

def largeObservationNatType (k m i:ℕ):Type:=
  match i with
  | 0 => Param (k+m)
  | 1 => Lattice (k*m)
  | 2 => AffineGridCode k m×Param (k+m)
  | 3 => Lattice (k*m)
  | _ => AffineGridCode k m

def largeObservationNat (k m j n h:ℕ)(i:ℕ):
    ActualIncidence k m→largeObservationNatType k m i:=
  match i with
  | 0 => Prod.fst
  | 1 => fun z=>directionParent j (j-h) z.2
  | 2 => slabletPointLabel j n h
  | 3 => slabletMidDirection j n h
  | i+4 => slabletMidAffine j n h

abbrev largeObservationType (k m:ℕ)(i:Fin 5):Type:=largeObservationNatType k m i.val

abbrev largeObservation (k m j n h:ℕ)(i:Fin 5):ActualIncidence k m→largeObservationType k m i:=
  largeObservationNat k m j n h i.val

/-- Finite-fiber counts are independent of the implementation of
decidable equality; the underlying finite set is unchanged. -/
lemma actualFiberImage_compare_of_instances {I A B:Type*}
    {dA dA':DecidableEq A}{dB dB':DecidableEq B}
    {T:Finset I}{X:I→A}{Y:I→B}{a b:A}{L:ℝ}
    (H:((@actualFiberImage I A B dA dB T X Y a).card:ℝ)≤L*(@actualFiberImage I A B dA dB T X Y b).card):
    ((@actualFiberImage I A B dA' dB' T X Y a).card:ℝ)≤L*(@actualFiberImage I A B dA' dB' T X Y b).card:=by
  have hA:dA=dA':=Subsingleton.elim _ _
  have hB:dB=dB':=Subsingleton.elim _ _
  subst dA'
  subst dB'
  exact H

/-- Genuine extra protected refinement at the large-critical-drop
scale. Five original geometric observation maps (and their actual
pairs) are regularized jointly; all comparisons below use the same
retained incidence family. -/
structure LargeRefined (k m j n h M:ℕ)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(I:Finset (ActualIncidence k m))(s C L K:ℝ) where
  T:Finset (ActualIncidence k m)
  nonempty:T.Nonempty
  sub:T⊆I
  density:(P.card:ℝ)≤L^2*K*(T.image Prod.fst).card
  mass:∀p∈T.image Prod.fst,(M:ℝ)≤L*K*(incidencePointDirections T p).card
  pointSpread:∀p∈T.image Prod.fst,directionGridSpread j (incidencePointDirections T p) s (K*(L*C))
  pointChildComparable:∀v∈T.image (fun z=>(z.1,directionParent j (j-h) z.2)),∀w∈T.image (fun z=>(z.1,directionParent j (j-h) z.2)),
    ((fiberSet T (fun z=>(z.1,directionParent j (j-h) z.2)) v).card:ℝ)≤2*K*(fiberSet T (fun z=>(z.1,directionParent j (j-h) z.2)) w).card
  pointCoarseComparable:∀p∈T.image Prod.fst,∀q∈T.image Prod.fst,
    ((actualFiberImage T Prod.fst (fun z=>directionParent j (j-h) z.2) p).card:ℝ)≤(2*K)^2*(actualFiberImage T Prod.fst (fun z=>directionParent j (j-h) z.2) q).card
  unionSpread:∀v∈T.image (slabletPointLabel j n h),directionGridSpread h (slabletUnionDirections j n h T v.1 v.2) s ((L*C)*(2*K)*K)
  unionComparable:∀v∈T.image (slabletPointLabel j n h),∀w∈T.image (slabletPointLabel j n h),
    ((slabletUnionDirections j n h T v.1 v.2).card:ℝ)≤(2*K)^2*(slabletUnionDirections j n h T w.1 w.2).card
  affineSlabletComparable:∀F∈T.image (coarseAffineForPair j n),
    let V:=fiberSet T (coarseAffineForPair j n) F
    let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
    ∀b∈V.image (slabletMidAffine j n h),∀c∈V.image (slabletMidAffine j n h),
      ((actualFiberImage V (slabletMidAffine j n h) X b).card:ℝ)≤(2*K)^2*(actualFiberImage V (slabletMidAffine j n h) X c).card

lemma actual_point_count_upper {k m:ℕ}{T:Finset (ActualIncidence k m)}{P:Finset (Param (k+m))}
    {S:Param (k+m)→Finset (Lattice (k*m))}{M:ℕ}
    (hT:T⊆actualIncidences P S)(hS:∀p∈P,(S p).card=M):
    T.card≤(T.image Prod.fst).card*M:=by
  rw [actualIncidence_point_sum]
  calc
    _≤∑_p∈T.image Prod.fst,M:=Finset.sum_le_sum fun p hp=>by
      obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
      have hpP:p∈P:=hzp ▸ (actualIncidences_mem.mp (hT hz)).1
      rw [←hS p hpP,←incidencePointDirections_initial P S p hpP]
      exact Finset.card_le_card (incidencePointDirections_mono hT p)
    _=_:=by simp

/-- For a fixed intermediate actual affine cell, its coarse parent is
already determined. Therefore global (affine,slablet) image counts
coincide with the restricted local counts, up to the trivial injective
pairing of the fixed coarse slab label. -/
lemma actual_mid_slablet_fiber_card {k m j n h:ℕ}(I:Finset (ActualIncidence k m))
    (F:AffineGridCode k m)(b:AffineGridCode k m)(hb:affineCodeParent (n+h) n b=F):
    let V:=fiberSet I (coarseAffineForPair j n) F
    let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
    (actualFiberImage V (slabletMidAffine j n h) X b).card=
      (actualFiberImage I (slabletMidAffine j n h) (slabletPointLabel j n h) b).card:=by
  let V:=fiberSet I (coarseAffineForPair j n) F
  let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
  let A:=actualFiberImage V (slabletMidAffine j n h) X b
  let B:=actualFiberImage I (slabletMidAffine j n h) (slabletPointLabel j n h) b
  have HE:A.image (fun x=>(F,x))=B:=by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,rfl⟩:=mem_image_actual.mp hw
      obtain ⟨z,hz,hb,hx⟩:=actualFiberImage_mem.mp hx
      exact actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,hb,Prod.ext (mem_fiberSet_actual.mp hz).2 hx⟩
    · intro hw
      obtain ⟨z,hz,hzb,rfl⟩:=actualFiberImage_mem.mp hw
      have hzF:coarseAffineForPair j n z=F:=by rw [←slabletMidAffine_parent (h:=h) z,hzb,hb]
      exact mem_image_actual.mpr ⟨X z,actualFiberImage_mem.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,hzF⟩,hzb,rfl⟩,Prod.ext hzF.symm rfl⟩
  change A.card=B.card
  rw [←HE,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)]

/-- Actual protected large refinement with arbitrarily small additional
power cost. The reciprocal protection factor is bounded by the fixed
polynomial determined by five observation maps and their pairs. -/
theorem actual_large_refinement {k m J:ℕ}{b:ℝ}(hb:0<b):
    ∃J0:ℕ,∀j≥J0,∀n h:ℕ,n≤j→h≤j-n→∀P:Finset (Param (k+m)),P.Nonempty→
      GridPoints (dyScale j) P→(∀p∈P,p∈unitCube (k+m))→
      ∀{M:ℕ},∀S:Param (k+m)→Finset (Lattice (k*m)),(∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→0<M→
      ∀s C L E:ℝ,0<C→1≤L→∀R:PreparedNonsticky k m j n J M P S s C L E,
      ∃K:ℝ,0<K∧K≤dyScale j^(-b)∧Nonempty (LargeRefined k m j n h M P S R.I s C L K):=by
  have hE:=protectedTreeLoss_subpower (k+m+k*m) 30 hb
  obtain ⟨J0,hJ⟩:=eventually_atTop.mp hE
  refine ⟨J0,?_⟩
  intro j hj n h hn hh P hP hPg hBox M S hS hDir hM s C L E hC hL R
  let I:=R.I
  let K:=protectedTreeLoss 30 I.card
  let κ:=1/K
  have hK:0<K:=by unfold K protectedTreeLoss;positivity
  have hκ:0<κ:=one_div_pos.mpr hK
  have hL0:0<L:=by linarith only [hL]
  have hIc:I.card≤2^((j+2)*(k+m+k*m)):=by
    refine (Finset.card_le_card R.sub).trans ?_
    have H:=(actual_grid_configuration_bound (j:=j) (J:=j) le_rfl P hP hPg hBox S M hS
      (fun p hp g hg=>strictGridDirection_unit (hDir p hp g hg))).1
    rw [actualIncidences_card]
    exact (show (∑p∈P,(S p).card)=P.card*M by
      calc
        _=∑_p∈P,M:=Finset.sum_congr rfl fun p hp=>hS p hp
        _=_:=by simp).trans_le H
  obtain ⟨T,hTI,hTN,hRet,hPro,hPair,hC0,hCpair,hCimg⟩:=actual_joint_pair_regularize (R:=5) (by norm_num) I R.nonempty (largeObservation k m j n h)
  have hKappa:1/(2*((5+5*5:ℕ):ℝ)*((Nat.log 2 I.card+1:ℕ):ℝ)^(5+5*5))=κ:=rfl
  rw [hKappa] at hPro hPair hC0 hCpair hCimg
  have hInv:κ⁻¹=K:=by unfold κ;rw [one_div,inv_inv]
  have hDiv:2/κ=2*K:=by rw [div_eq_mul_inv,hInv]
  rw [hDiv] at hC0 hCpair hCimg
  have hPointPro:Protected I T (Prod.fst:ActualIncidence k m→Param (k+m)) κ:=hPro 0
  have hXPro:Protected I T (slabletPointLabel j n h) κ:=hPro 2
  have hMass:∀p∈T.image Prod.fst,(M:ℝ)≤L*K*(incidencePointDirections T p).card:=by
    intro p hp
    have H:=hPointPro p (mem_image_actual.mpr (mem_image_actual.mp hp))
    rw [←incidencePointDirections_card,←incidencePointDirections_card] at H
    have hP0:p∈I.image Prod.fst:=by
      obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
      exact mem_image_actual.mpr ⟨z,hTI hz,hzp⟩
    have HP:((incidencePointDirections I p).card:ℝ)≤K*(incidencePointDirections T p).card:=by
      calc
        _≤((incidencePointDirections T p).card:ℝ)/κ:=(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using H)
        _=_:=by rw [div_eq_mul_inv,hInv,mul_comm]
    exact (R.mass p hP0).trans ((mul_le_mul_of_nonneg_left HP hL0.le).trans_eq (by ring))
  have hILower:(P.card:ℝ)*(M:ℝ)≤L^2*I.card:=by
    have H:((I.image Prod.fst).card:ℝ)*(M:ℝ)≤L*I.card:=by
      rw [actualIncidence_point_sum,Nat.cast_sum,Finset.mul_sum]
      have H1:=Finset.sum_le_sum (fun p hp=>R.mass p hp)
      simpa only [Finset.sum_const,nsmul_eq_mul] using H1
    calc
      _≤(L*((I.image Prod.fst).card:ℝ))*(M:ℝ):=mul_le_mul_of_nonneg_right R.density (Nat.cast_nonneg _)
      _=L*(((I.image Prod.fst).card:ℝ)*(M:ℝ)):=by ring
      _≤L*(L*(I.card:ℝ)):=mul_le_mul_of_nonneg_left H hL0.le
      _=_:=by ring
  have hRetK:(I.card:ℝ)≤K*T.card:=by
    have H:0<2*((Nat.log 2 I.card+1:ℕ):ℝ)^(5+5*5):=by positivity
    have H0:(I.card:ℝ)/(2*((Nat.log 2 I.card+1:ℕ):ℝ)^(5+5*5))≤T.card:=hRet
    have H1: (I.card:ℝ)≤(T.card:ℝ)*(2*((Nat.log 2 I.card+1:ℕ):ℝ)^(5+5*5)):=(div_le_iff₀ H).mp H0
    refine H1.trans ?_
    unfold K protectedTreeLoss
    calc
      _=2*((Nat.log 2 I.card+1:ℕ):ℝ)^30*(T.card:ℝ):=by norm_num <;> ring
      _≤_:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num: (2:ℝ)≤2*(30:ℕ)) (pow_nonneg (by positivity) 30))
        (Nat.cast_nonneg _)
  have hTUp:=actual_point_count_upper (hTI.trans R.sub) hS
  have hDensity:(P.card:ℝ)≤L^2*K*(T.image Prod.fst).card:=by
    apply (le_of_mul_le_mul_right ?_ (show 0<(M:ℝ) by exact_mod_cast hM))
    calc
      _≤L^2*I.card:=hILower
      _≤L^2*(K*T.card):=mul_le_mul_of_nonneg_left hRetK (sq_nonneg L)
      _≤L^2*(K*((T.image Prod.fst).card*M)):=by gcongr;exact_mod_cast hTUp
      _=_:=by ring
  have hSpread:=protected_pointDirections_spread hTI hκ (mul_nonneg hL0.le hC.le) hPointPro R.pointSpread
  rw [hInv] at hSpread
  have hXDC:∀v∈T.image (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)),
      ∀w∈T.image (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)),
      ((fiberSet T (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)) v).card:ℝ)≤2*K*(fiberSet T (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)) w).card:=by
    intro v hv w hw
    exact hCpair 2 3 v (mem_image_actual.mpr (mem_image_actual.mp hv)) w (mem_image_actual.mpr (mem_image_actual.mp hw))
  have hUnSp:=actual_protected_slablet_union hh hTI (mul_nonneg hL0.le hC.le) (show 0<2*K by positivity) hκ R.slabSpread hXPro hXDC
  have hUnSp':∀a∈T.image (slabletPointLabel j n h),directionGridSpread h (slabletUnionDirections j n h T a.1 a.2) s ((L*C)*(2*K)*K):=by
    intro a ha
    have H:=hUnSp a ha
    rw [div_eq_mul_inv,hInv] at H
    exact H
  refine ⟨K,hK,hJ j hj I.card hIc,⟨⟨T,hTN,hTI,hDensity,hMass,hSpread,?_,?_,hUnSp',?_,?_⟩⟩⟩
  · intro v hv w hw
    exact hCpair 0 1 v (mem_image_actual.mpr (mem_image_actual.mp hv)) w (mem_image_actual.mpr (mem_image_actual.mp hw))
  · intro p hp q hq
    exact actualFiberImage_compare_of_instances (hCimg 0 1 p (mem_image_actual.mpr (mem_image_actual.mp hp)) q (mem_image_actual.mpr (mem_image_actual.mp hq)))
  · intro v hv w hw
    have H:=hCimg 2 3 v (mem_image_actual.mpr (mem_image_actual.mp hv)) w (mem_image_actual.mpr (mem_image_actual.mp hw))
    exact actualFiberImage_compare_of_instances H
  · intro F hF V X b hb c hc
    obtain ⟨z,hz,hzb⟩:=mem_image_actual.mp hb
    obtain ⟨w,hw,hwc⟩:=mem_image_actual.mp hc
    have hbF:affineCodeParent (n+h) n b=F:=by rw [←hzb,slabletMidAffine_parent];exact (mem_fiberSet_actual.mp hz).2
    have hcF:affineCodeParent (n+h) n c=F:=by rw [←hwc,slabletMidAffine_parent];exact (mem_fiberSet_actual.mp hw).2
    rw [actual_mid_slablet_fiber_card T F b hbF,actual_mid_slablet_fiber_card T F c hcF]
    exact actualFiberImage_compare_of_instances (hCimg 4 2 b (mem_image_actual.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,hzb⟩) c (mem_image_actual.mpr ⟨w,(mem_fiberSet_actual.mp hw).1,hwc⟩))
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletPhysicalUpper -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Transfer the actual local intermediate affine gain into a bound
for the number of true physical cells of a full fine affine fiber
(CSWZ II (3.36)). All local direction, affine and slablet counts are
images of the same retained incidence family; the genuine geometry
supplies both multiplicity constants. -/
theorem actual_mid_gain_physical_upper {k m j n h:ℕ}(hn:n≤j)(hh:h≤j-n)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))
    (hD:∀z∈I,StrictGridDirection j z.2)
    {M K L g:ℝ}(hM:0<M)(hK:0≤K)(hL:0≤L)(hg:0<g)
    (hDirection:∀F∈I.image (coarseAffineForPair j n),∀x∈actualSlabletPoints j n h I F,
      ((slabletUnionDirections j n h I F x).card:ℝ)≤K*M)
    (hGain:∀F∈I.image (coarseAffineForPair j n),
      g*((actualSlabletPoints j n h I F).card:ℝ)*M≤
        (actualFiberImage I (coarseAffineForPair j n) (slabletMidAffine j n h) F).card)
    (hComp:∀F∈I.image (coarseAffineForPair j n),
      let T:=fiberSet I (coarseAffineForPair j n) F
      let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
      ∀b∈T.image (slabletMidAffine j n h),∀c∈T.image (slabletMidAffine j n h),
        ((actualFiberImage T (slabletMidAffine j n h) X b).card:ℝ)≤
          L*(actualFiberImage T (slabletMidAffine j n h) X c).card):
    ∀c∈I.image (fineAffineOnPair j),
      ((actualFiberImage I (fineAffineOnPair j) (fun z=>gridIndex (dyScale h) z.1) c).card:ℝ)≤
        ((2*m+5:ℕ)^(k+m):ℝ)*L*((4*m+5:ℕ)^k:ℝ)*K/g:=by
  intro c hc
  obtain ⟨z,hz,hzc⟩:=Finset.mem_image.mp hc
  let F:=coarseAffineForPair j n z
  let b:=slabletMidAffine j n h z
  let T:=fiberSet I (coarseAffineForPair j n) F
  let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
  let D:=slabletMidDirection (k:=k) (m:=m) j n h
  let Y:=slabletMidAffine (k:=k) (m:=m) j n h
  have hF:F∈I.image (coarseAffineForPair j n):=Finset.mem_image_of_mem _ hz
  have hzT:z∈T:=mem_fiberSet_actual.mpr ⟨hz,rfl⟩
  have hTN:T.Nonempty:=⟨z,hzT⟩
  have hb:b∈T.image Y:=Finset.mem_image_of_mem _ hzT
  have hXT:T.image X=actualSlabletPoints j n h I F:=rfl
  have hYT:T.image Y=actualFiberImage I (coarseAffineForPair j n) Y F:=by
    ext b
    constructor
    · intro hb
      obtain ⟨z,hz,he⟩:=mem_image_actual.mp hb
      exact actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,he⟩
    · intro hb
      obtain ⟨z,hz,hF,he⟩:=actualFiberImage_mem.mp hb
      exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,hF⟩,he⟩
  have hTD:∀x∈T.image X,actualFiberImage T X D x=slabletUnionDirections j n h I F x:=by
    intro x hx
    ext u
    constructor
    · intro hu
      obtain ⟨w,hw,hx',he⟩:=actualFiberImage_mem.mp hu
      exact actualFiberImage_mem.mpr ⟨w,(mem_fiberSet_actual.mp hw).1,Prod.ext (mem_fiberSet_actual.mp hw).2 hx',he⟩
    · intro hu
      obtain ⟨w,hw,he,hu⟩:=actualFiberImage_mem.mp hu
      exact actualFiberImage_mem.mpr ⟨w,mem_fiberSet_actual.mpr ⟨hw,congrArg Prod.fst he⟩,congrArg Prod.snd he,hu⟩
  have hGeom:∀x∈T.image X,∀u∈actualFiberImage T X D x,
      ((actualFiberImage T (fun w=>(X w,D w)) Y (x,u)).card:ℝ)≤((4*m+5:ℕ)^k:ℝ):=by
    intro x hx u hu
    have HS:actualFiberImage T (fun w=>(X w,D w)) Y (x,u)⊆
        actualFiberImage I (fun w=>(slabletPointLabel j n h w,slabletMidDirection j n h w)) Y ((F,x),u):=by
      intro a ha
      obtain ⟨w,hw,he,hval⟩:=actualFiberImage_mem.mp ha
      exact actualFiberImage_mem.mpr ⟨w,(mem_fiberSet_actual.mp hw).1,
        Prod.ext (Prod.ext (mem_fiberSet_actual.mp hw).2 (congrArg Prod.fst he)) (congrArg (fun v:Param (k+m)×Lattice (k*m)=>v.2) he),hval⟩
    exact_mod_cast (Finset.card_le_card HS).trans (actual_slablet_mid_multiplicity hn hh I hP (F,x) u)
  have hPop:=actual_popular_slablet_bound T hTN X D Y hM hK (by positivity:0≤((4*m+5:ℕ)^k:ℝ)) hL hg
    (fun x hx=>by rw [hTD x hx];exact hDirection F hF x (hXT ▸ hx))
    hGeom (by rw [hXT,hYT];exact hGain F hF) (hComp F hF) b hb
  let V:=fiberSet I (fineAffineOnPair j) c
  have hV:∀w∈V,coarseAffineForPair j n w=F:=by
    intro w hw
    exact congrArg (affineCodeParent j n) ((mem_fiberSet_actual.mp hw).2.trans hzc.symm)
  have hVY:∀w∈V,Y w=b:=by
    intro w hw
    exact congrArg (affineCodeParent j (n+h)) ((mem_fiberSet_actual.mp hw).2.trans hzc.symm)
  have hFX:V.image X⊆actualFiberImage T Y X b:=by
    intro x hx
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    exact actualFiberImage_mem.mpr ⟨w,mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hw).1,hV w hw⟩,hVY w hw,rfl⟩
  have hFdir:gridCenter (dyScale n) F.1∈unitCube (k*m):=
    strictGridDirection_unit (strictGridDirection_parent z.2 (hD z hz))
  have hCell:=actual_slablet_physical_cell_count (h:=h) V F hV hFdir
  have HE:(V.image X).card=(V.image (fun w=>gridIndex (dyScale h) (slabletLocalPoint j n w))).card:=by
    let G:=fun z:ActualIncidence k m=>gridIndex (dyScale h) (slabletLocalPoint j n z)
    have H:V.image X=(V.image G).image (gridCenter (dyScale h)):=by
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hx
        exact mem_image_actual.mpr ⟨G z,mem_image_actual.mpr ⟨z,hz,rfl⟩,rfl⟩
      · intro hx
        obtain ⟨v,hv,rfl⟩:=mem_image_actual.mp hx
        obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
        exact mem_image_actual.mpr ⟨z,hz,rfl⟩
    rw [H,Finset.card_image_of_injective _ (gridCenter_injective (dyScale_pos h))]
  have hPhys:((actualFiberImage I (fineAffineOnPair j) (fun z=>gridIndex (dyScale h) z.1) c).card:ℝ)≤
      ((2*m+5:ℕ)^(k+m):ℝ)*((V.image X).card:ℝ):=by
    rw [HE]
    have H:(actualFiberImage I (fineAffineOnPair j) (fun z=>gridIndex (dyScale h) z.1) c)=V.image (fun z=>gridIndex (dyScale h) z.1):=by
      ext u
      constructor
      · intro hu
        obtain ⟨z,hz,hzc,hu⟩:=actualFiberImage_mem.mp hu
        exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,hzc⟩,hu⟩
      · intro hu
        obtain ⟨z,hz,hu⟩:=mem_image_actual.mp hu
        exact actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,hu⟩
    rw [H]
    exact_mod_cast hCell
  calc
    _≤((2*m+5:ℕ)^(k+m):ℝ)*((actualFiberImage T Y X b).card:ℝ):=
      hPhys.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hFX) (by positivity))
    _≤_:=mul_le_mul_of_nonneg_left hPop (by positivity) |>.trans_eq (by ring)
end
end R339.CSWZ

end

/-! ## R339.CSWZLargeAssembly -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

lemma actual_point_coarse_image {k m j h:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):
    actualFiberImage I Prod.fst (fun z=>directionParent j (j-h) z.2) p=
      (incidencePointDirections I p).image (directionParent j (j-h)):=by
  ext g
  constructor
  · intro hg
    obtain ⟨z,hz,hzp,hg⟩:=actualFiberImage_mem.mp hg
    have hzpair:z=(p,z.2):=Prod.ext hzp rfl
    exact mem_image_actual.mpr ⟨z.2,incidencePointDirections_mem.mpr (hzpair ▸ hz),hg⟩
  · intro hg
    obtain ⟨u,hu,he⟩:=mem_image_actual.mp hg
    exact actualFiberImage_mem.mpr ⟨(p,u),incidencePointDirections_mem.mp hu,rfl,he⟩

lemma actual_point_coarse_child_count {k m j h:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m))(g:Lattice (k*m)):
    (fiberSet I (fun z=>(z.1,directionParent j (j-h) z.2)) (p,g)).card=
      ((incidencePointDirections I p).filter fun v=>directionParent j (j-h) v=g).card:=by
  let A:=fiberSet I (fun z=>(z.1,directionParent j (j-h) z.2)) (p,g)
  let B:=(incidencePointDirections I p).filter fun v=>directionParent j (j-h) v=g
  have HE:A.image Prod.snd=B:=by
    ext v
    constructor
    · intro hv
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
      have hpz:z.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hz).2
      have hzpair:z=(p,z.2):=Prod.ext hpz rfl
      exact Finset.mem_filter.mpr ⟨incidencePointDirections_mem.mpr (hzpair ▸ (mem_fiberSet_actual.mp hz).1),congrArg Prod.snd (mem_fiberSet_actual.mp hz).2⟩
    · intro hv
      obtain ⟨hvP,hvg⟩:=Finset.mem_filter.mp hv
      exact mem_image_actual.mpr ⟨(p,v),mem_fiberSet_actual.mpr ⟨incidencePointDirections_mem.mp hvP,Prod.ext rfl hvg⟩,rfl⟩
  change A.card=B.card
  rw [←HE,Finset.card_image_of_injOn]
  intro x hx y hy he
  exact Prod.ext ((congrArg Prod.fst (mem_fiberSet_actual.mp hx).2).trans (congrArg Prod.fst (mem_fiberSet_actual.mp hy).2).symm) he

/-- Actual large-drop assembly. The prepared retained configuration
has point/slablet and direction fibers that are genuinely jointly
regularized. Given the proven sparse local gain and previous KT
exponent, this combines (3.36) and (3.37) for the SAME incidence set.
Explicit loss factors are fixed dimensional and powers of L,K. -/
theorem actual_nonsticky_large_assembly {k m j n h M:ℕ}(hn:n≤j)(hh:h≤j-n)
    {P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{I:Finset (ActualIncidence k m)}
    (hI:I⊆actualIncidences P S)(hPg:GridPoints (dyScale j) P)(hBox:∀p∈P,p∈unitCube (k+m))
    (hDir:∀p∈P,∀g∈S p,StrictGridDirection j g)
    {s C L K η ρ e loss Ckt es:ℝ}(hC:0<C)(hL:0<L)(hK:0<K)
    (R:LargeRefined k m j n h M P S I s C L K)
    (hSps:((2*K)^2)*((L*C)*(2*K)*K)≤dyScale h^(-es))
    (hSpkt:((2*K)^2)*((2*K)*(K*(L*C)))≤dyScale (j-h)^(-e))
    (hCkt:0≤Ckt)(hCktbar:Ckt≤dyScale (j-h)^(-e))
    (hPKT:LiteralGridKatzTao (dyScale j) (k:ℝ) Ckt j P)
    (hKT:PositiveKTAt 1 k m (j-h) s e loss)
    (hSparse:∀F∈R.T.image (coarseAffineForPair j n),∀Mz:ℕ,0<Mz→∀Cs Ks:ℝ,0≤Cs→0≤Ks→Ks*Cs≤dyScale h^(-es)→
      (∀x∈actualSlabletPoints j n h R.T F,Mz≤(slabletUnionDirections j n h R.T F x).card∧
        ((slabletUnionDirections j n h R.T F x).card:ℝ)≤Ks*Mz)→
      (∀x∈actualSlabletPoints j n h R.T F,directionGridSpread h (slabletUnionDirections j n h R.T F x) s Cs)→
      dyScale h^(η-ρ)*((actualSlabletPoints j n h R.T F).card:ℝ)*(Mz:ℝ)≤
        ((4*m+5:ℕ)^k:ℝ)*(actualFiberImage R.T (coarseAffineForPair j n) (slabletMidAffine j n h) F).card):
    dyScale (j-h)^loss*dyScale h^(η-ρ)*(P.card:ℝ)*(M:ℝ)≤
      L^3*K^2*(2*K)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*
        (((4*m+5:ℕ)^k:ℝ)^2)*(affineGridFamily j P S).card:=by
  let T:=R.T
  let V:=T.image (slabletPointLabel j n h)
  let U:=T.image Prod.fst
  let B:=T.image (fun z=>(z.1,directionParent j (j-h) z.2))
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let Kp:ℝ:=((2*m+5:ℕ)^(k+m):ℝ)
  let Kz:ℝ:=((2*m+5:ℕ)^k:ℝ)
  let LL:ℝ:=(2*K)^2
  let g:=dyScale h^(η-ρ)/Kf
  have hKf:0<Kf:=by unfold Kf;positivity
  have hg:0<g:=div_pos (Real.rpow_pos_of_pos (dyScale_pos h) _) hKf
  obtain ⟨v,hv,hMin⟩:=Finset.exists_min_image V (fun v=>(slabletUnionDirections j n h T v.1 v.2).card) (R.nonempty.image _)
  let Mmid:ℕ:=(slabletUnionDirections j n h T v.1 v.2).card
  have hMmid:0<Mmid:=by
    unfold Mmid slabletUnionDirections
    rw [Prod.eta]
    exact (actualFiberImage_nonempty hv).card_pos
  have hG:∀F∈T.image (coarseAffineForPair j n),g*((actualSlabletPoints j n h T F).card:ℝ)*(Mmid:ℝ)≤
      (actualFiberImage T (coarseAffineForPair j n) (slabletMidAffine j n h) F).card:=by
    intro F hF
    have H:=hSparse F hF Mmid hMmid ((L*C)*(2*K)*K) LL (by positivity) (by positivity) hSps
      (fun x hx=>⟨hMin (F,x) (slabletPointLabel_mem.mpr hx),R.unionComparable (F,x) (slabletPointLabel_mem.mpr hx) v hv⟩)
      (fun x hx=>R.unionSpread (F,x) (slabletPointLabel_mem.mpr hx))
    unfold g
    apply (mul_le_mul_iff_left₀ hKf).mp
    calc
      _=dyScale h^(η-ρ)*((actualSlabletPoints j n h T F).card:ℝ)*(Mmid:ℝ):=by field_simp <;> ring
      _≤_:=H.trans_eq (by ring)
  have hTBox:∀z∈T,z.1∈unitCube (k+m):=fun z hz=>hBox _ (actualIncidences_mem.mp (hI (R.sub hz))).1
  have hTDir:∀z∈T,StrictGridDirection j z.2:=fun z hz=>hDir _ (actualIncidences_mem.mp (hI (R.sub hz))).1 _ (actualIncidences_mem.mp (hI (R.sub hz))).2
  let Hov:=Kp*LL*Kf*LL/g
  have hHov:0≤Hov:=by unfold Hov;positivity
  have hOverlap:=actual_mid_gain_physical_upper hn hh T hTBox hTDir (show 0<(Mmid:ℝ) by exact_mod_cast hMmid)
    (show 0≤LL by unfold LL;positivity) (show 0≤LL by unfold LL;positivity) hg
    (fun F hF x hx=>R.unionComparable (F,x) (slabletPointLabel_mem.mpr hx) v hv)
    hG R.affineSlabletComparable
  obtain ⟨p0,hp0,hMinP⟩:=Finset.exists_min_image U (fun p=>(actualFiberImage T Prod.fst (fun z=>directionParent j (j-h) z.2) p).card) (R.nonempty.image _)
  let Mz:ℕ:=(actualFiberImage T Prod.fst (fun z=>directionParent j (j-h) z.2) p0).card
  have hMz:0<Mz:=(actualFiberImage_nonempty hp0).card_pos
  obtain ⟨w,hw,hMinH⟩:=Finset.exists_min_image B (fun w=>(fiberSet T (fun z=>(z.1,directionParent j (j-h) z.2)) w).card) (R.nonempty.image _)
  let Hz:ℕ:=(fiberSet T (fun z=>(z.1,directionParent j (j-h) z.2)) w).card
  have hHz:0<Hz:=fiberSet_pos T (fun z=>(z.1,directionParent j (j-h) z.2)) (mem_image_actual.mpr (mem_image_actual.mp hw))
  let S0:=incidencePointDirections T
  let D0:=fun p=>(S0 p).image (directionParent j (j-h))
  have hDMin:∀p∈U,Mz≤(D0 p).card:=by
    intro p hp
    unfold D0 S0
    rw [←actual_point_coarse_image]
    exact hMinP p hp
  have hDMax:∀p∈U,((D0 p).card:ℝ)≤LL*Mz:=by
    intro p hp
    unfold D0 S0
    rw [←actual_point_coarse_image]
    exact R.pointCoarseComparable p hp p0 hp0
  have hChild:∀p∈U,∀g∈D0 p,Hz≤((S0 p).filter fun u=>directionParent j (j-h) u=g).card∧
      (((S0 p).filter fun u=>directionParent j (j-h) u=g).card:ℝ)≤2*K*Hz:=by
    intro p hp g hg
    obtain ⟨u,hu,he⟩:=mem_image_actual.mp hg
    have hwB:(p,g)∈B:=mem_image_actual.mpr ⟨(p,u),incidencePointDirections_mem.mp hu,Prod.ext rfl he⟩
    rw [←actual_point_coarse_child_count]
    exact ⟨hMinH _ hwB,R.pointChildComparable _ hwB w hw⟩
  have hDspread:∀p∈U,directionGridSpread (j-h) (D0 p) s ((2*K)*(K*(L*C))):=by
    intro p hp
    have hN:(S0 p).Nonempty:=by
      obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
      have hzpair:z=(p,z.2):=Prod.ext hzp rfl
      exact ⟨z.2,incidencePointDirections_mem.mpr (hzpair ▸ hz)⟩
    apply actual_parent_spread_comparable (show j-h≤j by omega) (S0 p) hN (by positivity) (by positivity) (R.pointSpread p hp)
    intro u hu v hv
    obtain ⟨u0,hu0,hue⟩:=mem_image_actual.mp hu
    obtain ⟨v0,hv0,hve⟩:=mem_image_actual.mp hv
    have huB:(p,u)∈B:=mem_image_actual.mpr ⟨(p,u0),incidencePointDirections_mem.mp hu0,Prod.ext rfl hue⟩
    have hvB:(p,v)∈B:=mem_image_actual.mpr ⟨(p,v0),incidencePointDirections_mem.mp hv0,Prod.ext rfl hve⟩
    rw [←actual_point_coarse_child_count,←actual_point_coarse_child_count]
    exact R.pointChildComparable _ huB _ hvB
  have hChoose:∀p:Param (k+m),∃W:Finset (Lattice (k*m)),p∈U→W⊆D0 p∧W.card=Mz:=by
    intro p
    by_cases hp:p∈U
    · obtain ⟨W,hW,hWc⟩:=Finset.exists_subset_card_eq (hDMin p hp)
      exact ⟨W,fun _=>⟨hW,hWc⟩⟩
    · exact ⟨∅,fun H=>(hp H).elim⟩
  choose W hW using hChoose
  have hWSub:∀p∈U,W p⊆D0 p:=fun p hp=>(hW p hp).1
  have hWCard:∀p∈U,(W p).card=Mz:=fun p hp=>(hW p hp).2
  have hWDir:∀p∈U,∀g∈W p,StrictGridDirection (j-h) g:=by
    intro p hp g hg
    obtain ⟨v,hv,rfl⟩:=mem_image_actual.mp (hWSub p hp hg)
    exact strictGridDirection_parent v (hTDir _ (incidencePointDirections_mem.mp hv))
  have hWSp:∀p∈U,directionGridSpread (j-h) (W p) s (dyScale (j-h)^(-e)):=by
    intro p hp
    apply directionGridSpread_mono_constant hSpkt
    apply directionGridSpread_restrict (by positivity) (hWSub p hp) LL (by unfold LL;positivity) _ (hDspread p hp)
    rw [hWCard p hp]
    exact hDMax p hp
  have hUP:U⊆P:=by
    intro p hp
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hp
    exact (actualIncidences_mem.mp (hI (R.sub hz))).1
  have hUKT:=actual_gridKT_subset_const (dyScale_pos j) hPg hUP le_rfl hPKT
  have HB:=actual_physical_bucket_sum (show h≤j by omega) T R.nonempty (gridPoint_subset hPg hUP) hCkt hCktbar hHov hUKT hKT W Mz Hz hMz hWCard hWDir hWSp
    (fun p hp g hg=>(hChild p hp g (hWSub p hp hg)).1) hOverlap
  obtain ⟨p,hp⟩:=R.nonempty.image Prod.fst
  have hMassUpper:((S0 p).card:ℝ)≤LL*(Mz:ℝ)*(2*K)*(Hz:ℝ):=by
    have H0:(S0 p).card=∑v∈D0 p,((S0 p).filter fun u=>directionParent j (j-h) u=v).card:=
      Finset.card_eq_sum_card_fiberwise (f:=directionParent j (j-h)) (fun _ hu=>Finset.mem_image_of_mem _ hu)
    rw [H0,Nat.cast_sum]
    calc
      _≤∑_v∈D0 p,2*K*(Hz:ℝ):=Finset.sum_le_sum fun v hv=>(hChild p hp v hv).2
      _=((D0 p).card:ℝ)*(2*K*Hz):=by simp [nsmul_eq_mul]
      _≤LL*(Mz:ℝ)*(2*K*Hz):=mul_le_mul_of_nonneg_right (hDMax p hp) (by positivity)
      _=_:=by ring
  have hMM:(M:ℝ)≤(L*K)*(LL*(2*K))*(Mz:ℝ)*(Hz:ℝ):=
    (R.mass p hp).trans ((mul_le_mul_of_nonneg_left hMassUpper (mul_nonneg hL.le hK.le)).trans_eq (by ring))
  have hGainTotal:((dyScale (j-h)^loss*(P.card:ℝ)*(M:ℝ))*g)≤
      L^3*K^2*(2*K)^7*Kz*Kp*Kf*(T.image (fineAffineOnPair j)).card:=by
    calc
      _≤dyScale (j-h)^loss*(L^2*K*U.card)*((L*K)*(LL*(2*K))*(Mz:ℝ)*(Hz:ℝ))*g:=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left R.density (Real.rpow_nonneg (dyScale_pos _).le _))
          hMM (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg (dyScale_pos _).le _) (mul_nonneg (mul_nonneg (sq_nonneg L) hK.le) (Nat.cast_nonneg _)))) hg.le
      _=(L^3*K^2*LL*(2*K)*g)*(dyScale (j-h)^loss*(U.card:ℝ)*(Mz:ℝ)*(Hz:ℝ)):=by ring
      _≤(L^3*K^2*LL*(2*K)*g)*(Kz*Hov*(T.image (fineAffineOnPair j)).card):=
        mul_le_mul_of_nonneg_left HB (by positivity)
      _=_:=by unfold Hov LL;field_simp <;> ring
  have hTotal:dyScale (j-h)^loss*dyScale h^(η-ρ)*(P.card:ℝ)*(M:ℝ)≤
      L^3*K^2*(2*K)^7*Kz*Kp*Kf^2*(T.image (fineAffineOnPair j)).card:=by
    have H:=mul_le_mul_of_nonneg_right hGainTotal hKf.le
    convert H using 1
    · unfold g
      field_simp <;> ring
    · ring
  have Hsub:=fineAffineOnPair_subset (j:=j) (R.sub.trans hI)
  exact hTotal.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Hsub) (by positivity))
end
end R339.CSWZ

end

/-! ## R339.CSWZNonstickyScalar -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma dyScale_power_mixed {j n:ℕ}(hn:n≤j)(a b:ℝ):
    dyScale n^a*dyScale (j-n)^b=
      Real.exp (-Real.log 2*(a*(n:ℝ)+b*((j-n:ℕ):ℝ))):=by
  rw [dyScale_pow_exp,dyScale_pow_exp,←Real.exp_add]
  congr 1
  ring

lemma dyScale_loss_absorb {j:ℕ}{z F M b:ℝ}(hM:0≤M)
    (H:dyScale j^(z-b)*M≤dyScale j^(-b)*F):
    dyScale j^z*M≤F:=by
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (dyScale_pos j) (-b))).mp
  calc
    _=dyScale j^(z-b)*M:=by rw [←mul_assoc,←Real.rpow_add (dyScale_pos j)];congr 2;ring
    _≤_:=H

/-- Scalar endpoint of the actual small-drop branch. A uniform
positive proportion of the depth receives the high gain; the fine
loss and the explicitly paid total loss are absorbed by that gain. -/
theorem actual_small_gain_absorb {B j n:ℕ}(hB:0<B)(hn:n≤j)
    {k η r ρ α a μ M F:ℝ}(hα:α*(j:ℝ)≤(n:ℝ))(hr:0≤r)(hρ:0≤ρ)
    (hM:0≤M)(hBud:a+ρ+μ≤r*α)
    (H:Real.exp (macroLog B*((k-η+r)*(n:ℝ)))*dyScale (B*j-B*n)^(η+ρ-k)*M≤(baseScale B j)^(-a)*F):
    (baseScale B j)^(η-k-μ)*M≤F:=by
  have hnB:B*n≤B*j:=Nat.mul_le_mul_left B hn
  have Hn:((B*j-B*n:ℕ):ℝ)=(B:ℝ)*((j:ℝ)-(n:ℝ)):=by rw [Nat.cast_sub hnB];push_cast;ring
  have eC:Real.exp (macroLog B*((k-η+r)*(n:ℝ)))=dyScale (B*n)^(η-k-r):=by
    change _=(baseScale B n)^(η-k-r)
    rw [baseScale_macroExp]
    congr 1
    ring
  have hDepth:(η-k-r)*((B*n:ℕ):ℝ)+(η+ρ-k)*((B*j-B*n:ℕ):ℝ) ≤
      (η-k-μ-a)*((B*j:ℕ):ℝ):=by
    rw [Hn];push_cast
    have H0:=mul_le_mul_of_nonneg_left hα hr
    have H1:=mul_le_mul_of_nonneg_right hBud (Nat.cast_nonneg (α:=ℝ) j)
    have H2:=mul_nonneg hρ (sub_nonneg.mpr (show (n:ℝ)≤j by exact_mod_cast hn))
    have H3:(η-k-r)*(n:ℝ)+(η+ρ-k)*((j:ℝ)-(n:ℝ))≤(η-k-μ-a)*(j:ℝ):=by
      nlinarith only [H0,H1,H2,mul_nonneg hρ (Nat.cast_nonneg (α:=ℝ) n)]
    calc
      _=(B:ℝ)*((η-k-r)*(n:ℝ)+(η+ρ-k)*((j:ℝ)-(n:ℝ))):=by ring
      _≤(B:ℝ)*((η-k-μ-a)*(j:ℝ)):=mul_le_mul_of_nonneg_left H3 (Nat.cast_nonneg _)
      _=_:=by ring
  have hPow:(baseScale B j)^(η-k-μ-a) ≤ dyScale (B*n)^(η-k-r)*dyScale (B*j-B*n)^(η+ρ-k):=by
    rw [dyScale_power_mixed hnB,show baseScale B j=dyScale (B*j) from rfl,dyScale_pow_exp]
    apply Real.exp_le_exp.mpr
    have HE:=mul_le_mul_of_nonneg_left hDepth (Real.log_pos (by norm_num:1<(2:ℝ))).le
    nlinarith only [HE]
  rw [eC] at H
  exact dyScale_loss_absorb hM ((mul_le_mul_of_nonneg_right hPow hM).trans H)

/-- Scalar endpoint of the actual large-drop branch. The number of
actual retained points is at least a near-critical power, the
sparse gain is received on a fixed positive share of physical depth,
and the true summed overlap loss has already been counted. -/
theorem actual_large_gain_absorb {j h:ℕ}(hh:h≤j)
    {k η ρ u ε a μ β P M F:ℝ}(hβ:β*(j:ℝ)≤(h:ℝ))(hρ:0≤ρ)(hu:0≤u)(hM:0≤M)
    (hP:dyScale j^(ε-k)≤P)(hBud:a+u+ε+μ≤ρ*β)
    (H:dyScale (j-h)^(η+u)*dyScale h^(η-ρ)*P*M≤dyScale j^(-a)*F):
    dyScale j^(η-k-μ)*M≤F:=by
  have hDepth:(η-ρ)*(h:ℝ)+(η+u)*((j-h:ℕ):ℝ)+(ε-k)*(j:ℝ)≤
      (η-k-μ-a)*(j:ℝ):=by
    rw [Nat.cast_sub hh]
    have H0:=mul_le_mul_of_nonneg_left hβ hρ
    have H1:=mul_le_mul_of_nonneg_right hBud (Nat.cast_nonneg (α:=ℝ) j)
    have H2:=mul_nonneg hu (Nat.cast_nonneg (α:=ℝ) h)
    nlinarith only [H0,H1,H2]
  have hPow:dyScale j^(η-k-μ-a)≤dyScale (j-h)^(η+u)*dyScale h^(η-ρ)*dyScale j^(ε-k):=by
    rw [mul_comm (dyScale (j-h)^(η+u)),dyScale_power_mixed hh,dyScale_pow_exp j (ε-k),←Real.exp_add,dyScale_pow_exp j (η-k-μ-a)]
    apply Real.exp_le_exp.mpr
    have HE:=mul_le_mul_of_nonneg_left hDepth (Real.log_pos (by norm_num:1<(2:ℝ))).le
    nlinarith only [HE]
  have H0:dyScale j^(η-k-μ-a)*M≤dyScale (j-h)^(η+u)*dyScale h^(η-ρ)*P*M:=
    mul_le_mul_of_nonneg_right (hPow.trans (mul_le_mul_of_nonneg_left hP (mul_nonneg (Real.rpow_nonneg (dyScale_pos _).le _) (Real.rpow_nonneg (dyScale_pos _).le _)))) hM
  exact dyScale_loss_absorb hM (H0.trans H)

end
end R339.CSWZ

end

/-! ## R339.CSWZNonstickyLossPowers -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3500000

lemma dyScale_neg_depth_mono {j h:ℕ}{a e:ℝ}(H:a*(j:ℝ)≤e*(h:ℝ)):
    dyScale j^(-a)≤dyScale h^(-e):=by
  simpa only [baseScale,one_mul] using baseScale_rpow_depth_mono (B:=1) (by norm_num) H

lemma dyScale_neg_pow_nat (j d:ℕ)(a:ℝ):(dyScale j^(-a))^d=dyScale j^(-((d:ℝ)*a)):=by
  rw [←Real.rpow_natCast,←Real.rpow_mul (dyScale_pos j).le]
  congr 1
  ring

lemma actual_finite_positive_budget (A:Finset ℝ)(hA:∀x∈A,0<x):
    ∃b:ℝ,0<b∧∀x∈A,b≤x:=by
  by_cases h:A.Nonempty
  · exact ⟨A.min' h,hA _ (Finset.min'_mem A h),fun x hx=>Finset.min'_le A x hx⟩
  · exact ⟨1,by norm_num,fun x hx=>(h ⟨x,hx⟩).elim⟩

lemma actual_depth_threshold {a:ℝ}(ha:0<a)(R:ℝ):
    ∀ᶠ j:ℕ in atTop,R≤a*(j:ℝ):=by
  obtain ⟨N,hN⟩:=exists_nat_gt (R/a)
  filter_upwards [eventually_ge_atTop N] with j hj
  have H: R/a ≤ (j:ℝ):=hN.le.trans (by exact_mod_cast hj)
  simpa only [mul_comm] using (div_le_iff₀ ha).mp H

/-- Exact loss powers of the two actual slablet branches, with fixed
positive dimensional constants paid from an arbitrary dyadic reserve. -/
theorem actual_nonsticky_loss_powers (k m j:ℕ){a K:ℝ}(ha:0<a)(hK:0≤K)(hKb:K≤dyScale j^(-a))
    (hSmall:(((4*m+5:ℕ)^k:ℝ)^2)≤dyScale j^(-a))
    (hLarge:(2:ℝ)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*(((4*m+5:ℕ)^k:ℝ)^2)≤dyScale j^(-a))
    (hEight:8≤dyScale j^(-a)):
    let L:=dyScale j^(-a)
    L^4*(((4*m+5:ℕ)^k:ℝ)^2)≤dyScale j^(-(5*a))∧
    (2*K)^2*((L*L)*(2*K)*K)≤dyScale j^(-(7*a))∧
    (2*K)^2*((2*K)*(K*(L*L)))≤dyScale j^(-(7*a))∧
    L^3*K^2*(2*K)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*(((4*m+5:ℕ)^k:ℝ)^2)≤dyScale j^(-(13*a)):=by
  let L:=dyScale j^(-a)
  have hL:0<L:=Real.rpow_pos_of_pos (dyScale_pos j) _
  have hPow:∀d:ℕ,L^d=dyScale j^(-((d:ℝ)*a)):=fun d=>dyScale_neg_pow_nat j d a
  have hSp:(2*K)^2*((L*L)*(2*K)*K)≤dyScale j^(-(7*a)):=by
    calc
      _=8*L^2*K^4:=by ring
      _≤8*L^2*L^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hKb 4) (by positivity)
      _=8*L^6:=by ring
      _≤L*L^6:=mul_le_mul_of_nonneg_right hEight (by positivity)
      _=L^7:=by ring
      _=_:=by rw [hPow];norm_num
  refine ⟨?_,hSp,?_,?_⟩
  · calc
      _≤L^4*L:=mul_le_mul_of_nonneg_left hSmall (by positivity)
      _=L^5:=by ring
      _=_:=by rw [hPow];norm_num
  · convert hSp using 1 <;> ring
  · calc
      _=L^3*K^9*((2:ℝ)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*(((4*m+5:ℕ)^k:ℝ)^2)):=by ring
      _≤L^3*L^9*L:=mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hKb 9) (by positivity)) hLarge (by positivity) (by positivity)
      _=L^13:=by ring
      _=_:=by rw [hPow];norm_num
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletCriticalScale -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Classical BigOperators Topology NNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- The genuine nonsticky excess forces a scale uniformly away from
both ends of the depth interval (CSWZ II (3.20)). The source terminal
error is explicit. -/
theorem nonsticky_scale_interior {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)(hm:Monotone f)
    {k ξ e N x:ℝ}(hD:0<(D:ℝ))(hk:0≤k)(hkD:k≤(D:ℝ))
    (hξ:0<ξ)(he:e≤ξ/2)(hN:0≤N)(hx:x∈Icc (0:ℝ) N)
    (h0:f 0=0)(hEnd:f N≤(k+e)*N)(hEx:k*x+ξ*N≤f x):
    ξ*N/(2*(D:ℝ)) ≤ min x (N-x):=by
  have H:=hf.dist_le_mul x 0
  simp only [Real.dist_eq,h0,sub_zero,abs_of_nonneg hx.1] at H
  have H1:= (abs_le.mp H).2
  have hFx:f x≤f N:=hm hx.2
  have hE:=mul_le_mul_of_nonneg_right he hN
  have HK:=mul_le_mul_of_nonneg_right hkD (sub_nonneg.mpr hx.2)
  have Hx:=mul_nonneg hk hx.1
  apply le_min
  · apply (div_le_iff₀ (by positivity:0<2*(D:ℝ))).mpr
    nlinarith only [H1,hEx,Hx,mul_nonneg hξ.le hN]
  · apply (div_le_iff₀ (by positivity:0<2*(D:ℝ))).mpr
    nlinarith only [hEx,hFx,hEnd,hE,HK]

/-- Exact critical slablet scale (CSWZ II (3.26)–(3.31) scalar
part). On a finite actual sparse scale set, the maximum deficit either
gives all-level lower branching or a long terminal subcritical block,
with a critical tail upper bound at every sampled earlier scale. -/
theorem slablet_critical_scale (H:Finset ℕ)(n:ℕ)(g:ℕ→ℝ)
    (h0:0∈H)(hH:∀h∈H,h≤n)(hg:Monotone g)(hg0:g 0=0)
    {k σ:ℝ}(hk:0<k)(hσ:0≤σ):
    ∃a∈H,∃R:ℝ,0≤R∧R=k*(a:ℝ)-g a∧
      (∀h∈H,k*(h:ℝ)-g h≤R)∧
      (∀h∈H,h≤a → g a-g h≤k*((a:ℝ)-(h:ℝ)))∧
      (R≤σ*(n:ℝ) → ∀h∈H,k*(h:ℝ)-σ*(n:ℝ)≤g h)∧
      (σ*(n:ℝ)≤R → σ*(n:ℝ)/k≤(a:ℝ)∧g a≤(k-σ)*(a:ℝ)):=by
  obtain ⟨a,ha,hM⟩:=Finset.exists_max_image H (fun h=>k*(h:ℝ)-g h) ⟨0,h0⟩
  let R:=k*(a:ℝ)-g a
  have hR:0≤R:=by simpa [R,hg0] using hM 0 h0
  refine ⟨a,ha,R,hR,rfl,hM,?_,?_,?_⟩
  · intro h hh hha
    have HH:=hM h hh
    unfold R at HH
    nlinarith only [HH]
  · intro hR h hh
    have HH:=hM h hh
    change k*(h:ℝ)-g h≤R at HH
    linarith only [hR,HH]
  · intro hR
    have hga:0≤g a:=by rw [←hg0];exact hg (Nat.zero_le _)
    have hAn:(a:ℝ)≤n:=by exact_mod_cast hH a ha
    have Hσ:=mul_le_mul_of_nonneg_left hAn hσ
    unfold R at hR
    refine ⟨(div_le_iff₀ hk).mpr (by nlinarith only [hR,hga]),?_⟩
    nlinarith only [hR,Hσ]

/-- An integer maximizer of the nonsticky excess exists whenever a
linearly interpolated monotone profile exceeds the critical line.
Here H is the full finite depth index set. -/
lemma finite_branching_dichotomy (n:ℕ)(b:ℕ→ℝ)(k ξ:ℝ)
    (hLower:∀i≤n,k*(i:ℝ)-ξ*(n:ℝ)≤b i):
    (∀i≤n,|b i-k*(i:ℝ)|≤ξ*(n:ℝ))∨
      ∃i≤n,k*(i:ℝ)+ξ*(n:ℝ)<b i:=by
  by_cases h:∀i≤n,b i≤k*(i:ℝ)+ξ*(n:ℝ)
  · left
    intro i hi
    exact abs_le.mpr ⟨by have H:=hLower i hi;linarith only [H],by have H:=h i hi;linarith only [H]⟩
  · right
    push_neg at h
    exact h
end
end R339.CSWZ

end

/-! ## R339.CSWZUniformNonsticky -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 13000000

/-- Genuine nonsticky uniform projection gain, with all parameters
fixed independently of macro block size B. The sole induction
inputs are the previous actual positive critical and KT exponents.
The initial reference is an actual uniform grid point set. -/
theorem actual_uniform_nonsticky_gain {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η ξ:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(hξ:0 < ξ)
    (hCrit:PositiveCriticalFurst 1 k m s η)(hKT:PositiveKTFurst 1 k m s η):
    ∃μ ε ω:ℝ,0 < μ∧μ < η∧0 < ε∧0 < ω∧∀B:ℕ,0 < B→∃J0:ℕ,∀j≥J0,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
      (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
      (∀i ≤ j,(k:ℝ)*(i:ℝ)-ε*(j:ℝ) ≤ cubeBranchLog B U i)→
      cubeBranchLog B U j ≤ ((k:ℝ)+ω)*(j:ℝ)→
      (∃n ≤ j,(k:ℝ)*(n:ℝ)+ξ*(j:ℝ) ≤ cubeBranchLog B U n)→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈U,(S p).card=M)→(∀p∈U,∀g∈S p,StrictGridDirection (B*j) g)→
      (∀p∈U,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^(η-(k:ℝ)-μ)*(M:ℝ) ≤ (affineGridFamily (B*j) U S).card:=by
  let D:ℝ:=((k+m:ℕ):ℝ)
  have hk0:0 < (k:ℝ):=by exact_mod_cast hk
  have hD:0 < D:=by unfold D;positivity
  have hkD:(k:ℝ) < D:=by unfold D;exact_mod_cast Nat.lt_add_of_pos_right hm
  let α:=ξ/(2*D)
  have hα:0 < α:=div_pos hξ (by positivity)
  let tH:=min ((k:ℝ)+ξ) D
  have htH:(k:ℝ) < tH:=lt_min (by linarith only [hξ]) hkD
  have htHD:tH ≤ D:=min_le_right _ _
  have htHξ:tH ≤ (k:ℝ)+ξ:=min_le_left _ _
  obtain ⟨eH,rH,heH,hrH,Hhigh⟩:=actual_uniform_high_gain_allB hk hm hs hs1 hη htH htHD hKT
  let ρf:=min (rH*α/8) (η/8)
  have hρf:0 < ρf:=lt_min (by positivity) (by positivity)
  have hρfB:ρf ≤ rH*α/8:=min_le_left _ _
  obtain ⟨ef,hef,Jf,Hfine⟩:=actual_slablet_critical_local_count hCrit hρf
  let σ:=min (ef/8) ((k:ℝ)/4)
  have hσ:0 < σ:=lt_min (by positivity) (by positivity)
  have hσf:σ ≤ ef/8:=min_le_left _ _
  have hσk:σ ≤ (k:ℝ)/4:=min_le_right _ _
  let β:=σ*α/(k:ℝ)
  have hβ:0 < β:=div_pos (mul_pos hσ hα) hk0
  let ts:=(k:ℝ)-σ/2
  have hts:0 < ts:=by unfold ts;linarith only [hk0,hσk]
  have htsk:ts < (k:ℝ):=by unfold ts;linarith only [hσ]
  obtain ⟨es,rs,hes,hrs,hrsη,Js,Hsparse⟩:=actual_slablet_sparse_mid_gain hk hm hs hs1 hη hts htsk hKT
  let u:=min (rs*β/8) (η/8)
  have hu:0 < u:=lt_min (by positivity) (by positivity)
  have huB:u ≤ rs*β/8:=min_le_left _ _
  obtain ⟨ek,Jk,hek,Hkt⟩:=hKT u hu
  let ω:=min (ξ/4) (ek*α/8)
  have hω:0 < ω:=lt_min (by positivity) (by positivity)
  have hωξ:ω ≤ ξ/4:=min_le_left _ _
  have hωk:ω ≤ ek*α/8:=min_le_right _ _
  let μ:=min (rH*α/8) (min (rs*β/8) (η/8))
  have hμ:0 < μ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hμH:μ ≤ rH*α/8:=min_le_left _ _
  have hμS:μ ≤ rs*β/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hμη:μ ≤ η/8:=(min_le_right _ _).trans (min_le_right _ _)
  let A:Finset ℝ:={eH*α/8,ef*α/16,es*β/16,ek*α/32,σ*β/8,rH*α/64,rs*β/128,ω,η/128}
  have hA:∀a∈A,0 < a:=by
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with h|h|h|h|h|h|h|h|h <;> rw [h] <;> positivity
  obtain ⟨ε,hε,hEA⟩:=actual_finite_positive_budget A hA
  have heH':ε ≤ eH*α/8:=hEA _ (by simp [A])
  have hef':ε ≤ ef*α/16:=hEA _ (by simp [A])
  have hes':ε ≤ es*β/16:=hEA _ (by simp [A])
  have hek':ε ≤ ek*α/32:=hEA _ (by simp [A])
  have heσ:ε ≤ σ*β/8:=hEA _ (by simp [A])
  have herH:ε ≤ rH*α/64:=hEA _ (by simp [A])
  have hers:ε ≤ rs*β/128:=hEA _ (by simp [A])
  have heω:ε ≤ ω:=hEA _ (by simp [A])
  let a0:=min (ef*α/16) (es*β/16)
  have ha0:0 < a0:=lt_min (by positivity) (by positivity)
  have ha0f:a0 ≤ ef*α/16:=min_le_left _ _
  have ha0s:a0 ≤ es*β/16:=min_le_right _ _
  obtain ⟨J',hJ'⟩:=exists_nat_gt ((k:ℝ)/a0)
  let J:=J'+1
  have hJ:0 < J:=by unfold J;omega
  have hJbudget:(k:ℝ)/(J:ℝ) ≤ a0:=by
    apply (div_le_iff₀ (by exact_mod_cast hJ)).mpr
    have HJle:(J':ℝ) ≤ (J:ℝ):=by unfold J;push_cast;linarith
    have H:= (div_le_iff₀ ha0).mp (hJ'.le.trans HJle)
    simpa only [mul_comm] using H
  obtain ⟨Jp,Hprep⟩:=actual_nonsticky_prepare k m J hε
  obtain ⟨Jl,Hlarge⟩:=actual_large_refinement (k:=k) (m:=m) (J:=J) hε
  refine ⟨μ,ε,ω,hμ,by linarith only [hη,hμη],hε,hω,?_⟩
  intro B hB
  obtain ⟨Jh,Hh⟩:=Hhigh B hB
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let Kall:ℝ:=(2:ℝ)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*Kf^2
  let Kb:ℝ:=((2:ℝ)^B)^(k:ℝ)
  have hEvent:∀ᶠ j:ℕ in atTop,1 ≤ j∧Jp ≤ j∧Jl ≤ j∧
      (Jh:ℝ) ≤ α*(j:ℝ)∧(Jf:ℝ) ≤ α*(j:ℝ)∧(Js:ℝ) ≤ β*(j:ℝ)∧(Jk:ℝ) ≤ α*(j:ℝ)∧
      (k:ℝ) ≤ a0*(j:ℝ)∧Kf^2 ≤ (baseScale B j)^(-ε)∧Kall ≤ (baseScale B j)^(-ε)∧
      8 ≤ (baseScale B j)^(-ε)∧Kb ≤ (baseScale B j)^(-ε):=by
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop Jp,eventually_ge_atTop Jl,
      actual_depth_threshold hα (Jh:ℝ),actual_depth_threshold hα (Jf:ℝ),
      actual_depth_threshold hβ (Js:ℝ),actual_depth_threshold hα (Jk:ℝ),
      actual_depth_threshold ha0 (k:ℝ),
      baseScale_fixed_budget hB (show 0 ≤ Kf^2 by positivity) hε,
      baseScale_fixed_budget hB (show 0 ≤ Kall by unfold Kall Kf;positivity) hε,
      baseScale_fixed_budget hB (show 0 ≤ (8:ℝ) by norm_num) hε,
      baseScale_fixed_budget hB (show 0 ≤ Kb by unfold Kb;positivity) hε] with j hj hp hl hc hf hsp hkt hsmall hKf hKa h8 hKb
    exact ⟨hj,hp,hl,hc,hf,hsp,hkt,hsmall,hKf,hKa,h8,hKb⟩
  obtain ⟨J0,hJ0⟩:=eventually_atTop.mp hEvent
  refine ⟨J0,?_⟩
  intro j hj U hUg hU hHalf hLow hEnd hEx M hM S hS hDir hSp
  obtain ⟨n,hn,hEx⟩:=hEx
  obtain ⟨hj1,hjp,hjl,hJh,hJf,hJs,hJk,hKsmall,hKf,hKa,h8,hKb⟩:=hJ0 j hj
  let j0:=B*j
  let n0:=B*n
  let len:=j0-n0
  let δ:=baseScale B j
  let C:=δ^(-ε)
  have hδ:0 < δ:=baseScale_pos B j
  have hC:0 < C:=Real.rpow_pos_of_pos hδ _
  have hC1:1 ≤ C:=baseScale_negPower_one_le B j hε.le
  have hn0:n0 ≤ j0:=Nat.mul_le_mul_left B hn
  have hj0:j ≤ j0:=by unfold j0;simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega)
  have hJR:0 < (j:ℝ):=by exact_mod_cast (show 0 < j by omega)
  have hJR0:0 < (j0:ℝ):=by exact_mod_cast (show 0 < j0 by omega)
  let f:=branchLine (clampBranch j (cubeBranchLog B U))
  have Hf:=actual_cube_branch_profile hB hUg hU hHalf
  have hFa:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i:=Hf.2.2.2.1
  have hInterior:=nonsticky_scale_interior (D:=((k+m:ℕ):ℝ≥0)) Hf.2.1 Hf.1
    (by simpa only [NNReal.coe_natCast] using hD) hk0.le (by simpa only [NNReal.coe_natCast] using hkD.le)
    hξ (show ω ≤ ξ/2 by linarith only [hωξ,hξ]) (Nat.cast_nonneg j)
    (show (n:ℝ)∈Icc (0:ℝ) (j:ℝ) from ⟨by positivity,by exact_mod_cast hn⟩)
    Hf.2.2.1 (by change f (j:ℝ) ≤ _;rw [hFa j le_rfl];exact hEnd) (by change _ ≤ f (n:ℝ);rw [hFa n hn];exact hEx)
  have hnα:α*(j:ℝ) ≤ (n:ℝ):=by
    have H:α*(j:ℝ)=ξ*(j:ℝ)/(2*D):=by unfold α;ring
    rw [H]
    exact (show ξ*(j:ℝ)/(2*D) ≤ min (n:ℝ) ((j:ℝ)-n) from hInterior).trans (min_le_left _ _)
  have hlα:α*(j:ℝ) ≤ (j:ℝ)-(n:ℝ):=by
    have H:α*(j:ℝ)=ξ*(j:ℝ)/(2*D):=by unfold α;ring
    rw [H]
    exact (show ξ*(j:ℝ)/(2*D) ≤ min (n:ℝ) ((j:ℝ)-n) from hInterior).trans (min_le_right _ _)
  have hn0α:α*(j0:ℝ) ≤ (n0:ℝ):=by unfold j0 n0;push_cast;nlinarith only [mul_le_mul_of_nonneg_left hnα (Nat.cast_nonneg (α:=ℝ) B)]
  have hlenα:α*(j0:ℝ) ≤ (len:ℝ):=by unfold len;rw [Nat.cast_sub hn0];unfold j0 n0;push_cast;nlinarith only [mul_le_mul_of_nonneg_left hlα (Nat.cast_nonneg (α:=ℝ) B)]
  have hlen:0 < (len:ℝ):=(mul_pos hα hJR0).trans_le hlenα
  have hLenLe:len ≤ j0:=Nat.sub_le _ _
  have hJhn:Jh ≤ n:=by exact_mod_cast hJh.trans hnα
  have hJflen:Jf ≤ len:=by
    exact_mod_cast hJf.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hj0 : (j:ℝ) ≤ j0) hα.le).trans hlenα)
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have hParent:∀i ≤ n,cubeBranchLog B (cubeParent B n U) i=cubeBranchLog B U i:=by
    intro i hi
    unfold cubeBranchLog
    rw [cubeParent_nested hi]
  have hLowN:∀i ≤ n,(k:ℝ)*(i:ℝ)-eH*(n:ℝ) ≤ cubeBranchLog B (cubeParent B n U) i:=by
    intro i hi
    rw [hParent i hi]
    have H:=hLow i (hi.trans hn)
    have H0:=mul_le_mul_of_nonneg_right heH' (Nat.cast_nonneg (α:=ℝ) j)
    have H1:=mul_le_mul_of_nonneg_left hnα heH.le
    nlinarith only [H,H0,H1,mul_nonneg heH.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hSizeN:(tH-eH)*(n:ℝ) ≤ cubeBranchLog B (cubeParent B n U) n:=by
    rw [hParent n le_rfl]
    have H1:=mul_le_mul_of_nonneg_right htHξ (Nat.cast_nonneg (α:=ℝ) n)
    have H2:=mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ j by exact_mod_cast hn) hξ.le
    nlinarith only [hEx,H1,H2,mul_nonneg heH.le (Nat.cast_nonneg (α:=ℝ) n)]
  have Hcoarse:=Hh n hJhn (cubeParent B n U) (cubeParent_grid B n U)
    ((cubeUniform_levels hUg hU).1 n hn) (cubeParent_half hHalf) hLowN hSizeN
  obtain ⟨E,hE,⟨R⟩⟩:=Hprep j0 (hjp.trans hj0) n0 hn0 U (cubeUniform_nonempty hU) hUg hBox M hM S hS hDir s C hC hSp
  obtain ⟨i,hi,Rdrop,hR0,hReq,hRall,hRcrit,hRsmall,hRlarge⟩:=sparse_actual_critical_scale len J hJ R.gx R.gxMono R.gx0 hk0 hσ.le
  have hκJ:(k:ℝ)*((len/J+1:ℕ):ℝ) ≤ a0*(len:ℝ)+k:=by
    have hDivNat:(len/J)*J ≤ len:=by rw [Nat.mul_comm];exact Nat.mul_div_le len J
    have hDiv:((len/J:ℕ):ℝ) ≤ (len:ℝ)/(J:ℝ):=(le_div_iff₀ (by exact_mod_cast hJ)).mpr (by exact_mod_cast hDivNat)
    calc
      _ ≤ (k:ℝ)*((len:ℝ)/(J:ℝ)+1):=mul_le_mul_of_nonneg_left (by push_cast;linarith only [hDiv]) hk0.le
      _=(k:ℝ)/(J:ℝ)*(len:ℝ)+k:=by ring
      _ ≤ _:=add_le_add_left (mul_le_mul_of_nonneg_right hJbudget (Nat.cast_nonneg _)) _
  have hKsmall0:(k:ℝ) ≤ a0*(j0:ℝ):=hKsmall.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hj0) ha0.le)
  have hKgapF:(k:ℝ)*((len/J+1:ℕ):ℝ) ≤ ef*(len:ℝ)/8:=by
    have H1:=mul_le_mul_of_nonneg_right ha0f (Nat.cast_nonneg (α:=ℝ) j0)
    have H2:=mul_le_mul_of_nonneg_left hlenα (show 0 ≤ ef/16 by positivity)
    have H3:=mul_le_mul_of_nonneg_left (show (len:ℝ) ≤ j0 by exact_mod_cast hLenLe) ha0.le
    nlinarith only [hκJ,hKsmall0,H1,H2,H3]
  by_cases hSmall:Rdrop ≤ σ*(len:ℝ)
  · have hFrConst:(2:ℝ)^(σ*(len:ℝ)+2*E+(k:ℝ)*((len/J+1:ℕ):ℝ)) ≤ dyScale len^(-ef):=by
      rw [dyScale_rpow_eq_two]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have H0:=mul_le_mul_of_nonneg_right hσf hlen.le
      have H1:=mul_le_mul_of_nonneg_right hef' (Nat.cast_nonneg (α:=ℝ) j0)
      have H2:=mul_le_mul_of_nonneg_left hlenα (show 0 ≤ ef/16 by positivity)
      nlinarith only [hE,H0,H1,H2,hKgapF]
    have hCbar:C ≤ (baseScale B n)^(-eH):=baseScale_rpow_depth_mono hB (by
      have H0:=mul_le_mul_of_nonneg_right heH' (Nat.cast_nonneg (α:=ℝ) j)
      have H1:=mul_le_mul_of_nonneg_left hnα heH.le
      nlinarith only [H0,H1,mul_nonneg heH.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j))])
    have hCbar2:C*C*(C*(C*C)) ≤ (baseScale B n)^(-eH):=by
      have HE:C*C*(C*(C*C))=δ^(-(5*ε)):=by
        calc
          _=C^5:=by ring
          _=_:=by change (dyScale j0^(-ε))^5=dyScale j0^(-(5*ε));simpa using dyScale_neg_pow_nat j0 5 ε
      rw [HE]
      exact baseScale_rpow_depth_mono hB (by
        have H0:=mul_le_mul_of_nonneg_right heH' (Nat.cast_nonneg (α:=ℝ) j)
        have H1:=mul_le_mul_of_nonneg_left hnα heH.le
        nlinarith only [H0,H1,mul_nonneg heH.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j))])
    have hSpfine:C*(C*C) ≤ dyScale len^(-ef):=by
      calc
        _=C^3:=by ring
        _=δ^(-(3*ε)):=by change (dyScale j0^(-ε))^3=dyScale j0^(-(3*ε));simpa using dyScale_neg_pow_nat j0 3 ε
        _ ≤ _:=dyScale_neg_depth_mono (by
          have H0:=mul_le_mul_of_nonneg_right hef' (Nat.cast_nonneg (α:=ℝ) j0)
          have H1:=mul_le_mul_of_nonneg_left hlenα hef.le
          nlinarith only [H0,H1,mul_nonneg hef.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j0))])
    have HG:=actual_nonsticky_small_assembly hB hn hJ hUg hU hBox hC hC1 hDir R Hcoarse hCbar hCbar2 hJflen Hfine (hRsmall hSmall) hFrConst hSpfine
    have hLoss:C^4*Kf^2 ≤ δ^(-(5*ε)):=(actual_nonsticky_loss_powers k m j0 hε hC.le le_rfl hKf hKa h8).1
    have HG':Real.exp (macroLog B*((k-η+rH)*(n:ℝ)))*dyScale len^(η+ρf-k)*(M:ℝ) ≤ δ^(-(5*ε))*(affineGridFamily j0 U S).card:=
      HG.trans (by unfold Kf at hLoss;exact mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg _))
    exact actual_small_gain_absorb hB hn hnα hrH.le hρf.le (Nat.cast_nonneg _) (show 5*ε+ρf+μ ≤ rH*α by nlinarith only [herH,hρfB,hμH,mul_pos hrH hα]) HG'
  · let a:=sparseScale len J i
    have haInfo:=hRlarge (le_of_not_ge hSmall)
    have haLen:a ≤ len:=sparseScale_le hJ hi
    have haβ:β*(j0:ℝ) ≤ (a:ℝ):=by
      unfold β
      have H0:=mul_le_mul_of_nonneg_left hlenα hσ.le
      have H1:=div_le_div_of_nonneg_right H0 hk0.le
      exact (show σ*α/(k:ℝ)*(j0:ℝ) ≤ σ*(len:ℝ)/(k:ℝ) by
        calc
          _=(σ*(α*(j0:ℝ)))/(k:ℝ):=by ring
          _ ≤ _:=H1).trans haInfo.1
    have ha0pos:0 < a:=by exact_mod_cast (show 0 < (a:ℝ) from (mul_pos hβ hJR0).trans_le haβ)
    have hi0:0 < i:=by
      by_contra HH
      have H:i=0:=Nat.eq_zero_of_not_pos HH
      change 0 < sparseScale len J i at ha0pos
      rw [H,sparseScale_zero] at ha0pos
      exact (Nat.lt_irrefl 0) ha0pos
    have haj:a ≤ j0:=haLen.trans hLenLe
    have hRemain:n0 ≤ j0-a:=by unfold len at haLen;omega
    have hRemα:α*(j0:ℝ) ≤ ((j0-a:ℕ):ℝ):=hn0α.trans (by exact_mod_cast hRemain)
    have hJsa:Js ≤ a:=by exact_mod_cast hJs.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hj0 : (j:ℝ) ≤ j0) hβ.le).trans haβ)
    have hJkr:Jk ≤ j0-a:=by exact_mod_cast hJk.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hj0 : (j:ℝ) ≤ j0) hα.le).trans hRemα)
    obtain ⟨K,hK,hKC,⟨R'⟩⟩:=Hlarge j0 (hjl.trans hj0) n0 a hn0 haLen U (cubeUniform_nonempty hU) hUg hBox S hS hDir hM s C C E hC hC1 R
    let T:=R'.T
    have hLoss:=actual_nonsticky_loss_powers k m j0 hε hK.le hKC hKf hKa h8
    have hSparseSp:(2*K)^2*((C*C)*(2*K)*K) ≤ dyScale a^(-es):=hLoss.2.1.trans (dyScale_neg_depth_mono (by
      have H0:=mul_le_mul_of_nonneg_right hes' (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left haβ hes.le
      nlinarith only [H0,H1,mul_nonneg hes.le (mul_nonneg hβ.le (Nat.cast_nonneg (α:=ℝ) j0))]))
    have hKTSp:(2*K)^2*((2*K)*(K*(C*C))) ≤ dyScale (j0-a)^(-ek):=hLoss.2.2.1.trans (dyScale_neg_depth_mono (by
      have H0:=mul_le_mul_of_nonneg_right hek' (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left hRemα hek.le
      nlinarith only [H0,H1,mul_nonneg hek.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j0))]))
    have hKgapS:(k:ℝ)*((len/J+1:ℕ):ℝ) ≤ es*(a:ℝ)/8:=by
      have H0:=mul_le_mul_of_nonneg_right ha0s (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left haβ (show 0 ≤ es/16 by positivity)
      have H2:=mul_le_mul_of_nonneg_left (show (len:ℝ) ≤ j0 by exact_mod_cast hLenLe) ha0.le
      nlinarith only [hκJ,hKsmall0,H0,H1,H2]
    have hSparseConst:(2:ℝ)^(E+(k:ℝ)*((len/J+1:ℕ):ℝ)) ≤ dyScale a^(-es):=by
      rw [dyScale_rpow_eq_two]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have H0:=mul_le_mul_of_nonneg_right hes' (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left haβ (show 0 ≤ es/16 by positivity)
      nlinarith only [hE,hKgapS,H0,H1,mul_nonneg hes.le (Nat.cast_nonneg (α:=ℝ) a)]
    have hSparseCount:∀F∈T.image (coarseAffineForPair j0 n0),((actualSlabletPoints j0 n0 a T F).card:ℝ) ≤ dyScale a^(-ts):=by
      intro F hF
      have hF0:F∈R.I.image (coarseAffineForPair j0 n0):=Finset.image_subset_image R'.sub hF
      have hSub:actualSlabletPoints j0 n0 a T F⊆actualSlabletPoints j0 n0 a R.I F:=Finset.image_subset_image (fun z hz=>mem_fiberSet_actual.mpr ⟨R'.sub (mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2⟩)
      have HH:=sparseGridPoints_card_upper R.I len J i hi0 hi (coarseAffineForPair j0 n0) (slabletLocalPoint j0 n0) R.gx R.gx0 E (fun a b hab hb w hw=>R.gxDesc a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))) (mem_image_actual.mpr (mem_image_actual.mp hF0))
      have HG:((actualSlabletPoints j0 n0 a R.I F).card:ℝ) ≤ (2:ℝ)^(R.gx i+E):=HH
      rw [dyScale_rpow_eq_two]
      refine (show ((actualSlabletPoints j0 n0 a T F).card:ℝ) ≤ ((actualSlabletPoints j0 n0 a R.I F).card:ℝ) by exact_mod_cast Finset.card_le_card hSub).trans (HG.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
      have H0:=mul_le_mul_of_nonneg_right heσ (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left haβ (show 0 ≤ σ/8 by positivity)
      unfold ts
      nlinarith only [haInfo.2,hE,H0,H1,mul_nonneg hσ.le (Nat.cast_nonneg (α:=ℝ) a)]
    have hSparseKT:∀F∈T.image (coarseAffineForPair j0 n0),LiteralGridKatzTao (dyScale a) (k:ℝ) (dyScale a^(-es)) a (actualSlabletPoints j0 n0 a T F):=by
      intro F hF
      have hSub:actualSlabletPoints j0 n0 a T F⊆actualSlabletPoints j0 n0 a R.I F:=Finset.image_subset_image (fun z hz=>mem_fiberSet_actual.mpr ⟨R'.sub (mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2⟩)
      have HH:=sparseGridPoints_KT R.I len J i hJ hi0 hi (coarseAffineForPair j0 n0) (slabletLocalPoint j0 n0) R.gx E (fun a b hab hb w hw=>R.gxDesc a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))) hk0.le (fun b hb=>hRcrit b (hb.trans hi)) F
      exact actual_gridKT_subset_const (dyScale_pos a) (actualSlabletPoints_grid R.I F) hSub hSparseConst HH
    let Ckt:=δ^(-(ε+ω))*Kb
    have hTail:∀i ≤ j,cubeBranchLog B U j-cubeBranchLog B U i ≤ (k:ℝ)*((j:ℝ)-(i:ℝ))+(ε+ω)*(j:ℝ):=by
      intro i hi
      linarith only [hEnd,hLow i hi]
    have hPKT:=uniform_tail_literal_KT hB hUg hU Finset.Subset.rfl hk0.le hTail
    have hCkt:0 ≤ Ckt:=mul_nonneg (Real.rpow_nonneg hδ.le _) (by unfold Kb;positivity)
    have hCktbar:Ckt ≤ dyScale (j0-a)^(-ek):=by
      calc
        _ ≤ δ^(-(ε+ω))*δ^(-ε):=mul_le_mul_of_nonneg_left hKb (Real.rpow_nonneg hδ.le _)
        _=δ^(-(2*ε+ω)):=by rw [←Real.rpow_add hδ];congr 1;ring
        _ ≤ _:=dyScale_neg_depth_mono (by
          have H0:=mul_le_mul_of_nonneg_right hek' (Nat.cast_nonneg (α:=ℝ) j0)
          have H1:=mul_le_mul_of_nonneg_right hωk (Nat.cast_nonneg (α:=ℝ) j0)
          have H2:=mul_le_mul_of_nonneg_left hRemα hek.le
          nlinarith only [H0,H1,H2,mul_nonneg hek.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j0))])
    have hKTAt:PositiveKTAt 1 k m (j0-a) s ek (η+u):=Hkt (j0-a) hJkr
    have HG:=actual_nonsticky_large_assembly hn0 haLen R.sub hUg hBox hDir hC hC hK R' hSparseSp hKTSp hCkt hCktbar hPKT hKTAt
      (fun F hF Mz hMz Cs Ks hCs hKs hCsK hCard hSpread=>Hsparse j0 n0 a hn0 haLen hJsa T
        (fun z hz=>hBox _ (actualIncidences_mem.mp (R.sub (R'.sub hz))).1)
        F hF Mz hMz Cs Ks hCs hKs hCsK hCard hSpread (hSparseCount F hF) (hSparseKT F hF))
    have HG':dyScale (j0-a)^(η+u)*dyScale a^(η-rs)*(U.card:ℝ)*(M:ℝ) ≤ δ^(-(13*ε))*(affineGridFamily j0 U S).card:=
      HG.trans (mul_le_mul_of_nonneg_right hLoss.2.2.2 (Nat.cast_nonneg _))
    have hCard:δ^(ε-(k:ℝ)) ≤ (U.card:ℝ):=by
      rw [cubeBranchLog_cardExp hB hUg (cubeUniform_nonempty hU),baseScale_macroExp]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hLow j le_rfl]) (macroLog_pos hB).le
    exact actual_large_gain_absorb haj haβ hrs.le hu.le (Nat.cast_nonneg _) hCard
      (show 13*ε+u+ε+μ ≤ rs*β by nlinarith only [hers,huB,hμS,mul_pos hrs hβ]) HG'
end
end R339.CSWZ

end

/-! ## R339.CSWZUniformCriticalImprove -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual uniform critical-reference gain. A high terminal cardinality
is handled directly by the verified high branch gain; otherwise the
reference is near-linear (true sticky theorem) or has a quantitatively
nonsticky intermediate scale. No artificial terminal size cap is needed. -/
theorem actual_uniform_critical_gain_allB {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)
    (hCrit:PositiveCriticalFurst 1 k m s η)(hKT:PositiveKTFurst 1 k m s η):
    ∃e r:ℝ,0 < e∧0 < r∧r < η∧∀B:ℕ,0 < B→∃J:ℕ,∀j≥J,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
      (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
      (∀i ≤ j,(k:ℝ)*(i:ℝ)-e*(j:ℝ) ≤ cubeBranchLog B U i)→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
        (∀p∈U,(S p).card=M)→(∀p∈U,∀g∈S p,StrictGridDirection (B*j) g)→
        (∀p∈U,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-e)))→
      (baseScale B j)^(η-(k:ℝ)-r)*(M:ℝ) ≤ (affineGridFamily (B*j) U S).card:=by
  let D:ℝ:=((k+m:ℕ):ℝ)
  have hkD:(k:ℝ) < D:=by unfold D;exact_mod_cast Nat.lt_add_of_pos_right hm
  obtain ⟨eR,heR,JR,Hreg⟩:=actual_regular_furst_uniform_exponent hk hm D s (η/2) (by unfold D;positivity) hs hs1 (by positivity)
  let ξ:=eR/8
  have hξ:0 < ξ:=by unfold ξ;positivity
  obtain ⟨μ,eN,ω,hμ,hμη,heN,hω,Hns⟩:=actual_uniform_nonsticky_gain hk hm hs hs1 hη hξ hCrit hKT
  let t:=min ((k:ℝ)+ω) D
  have ht:(k:ℝ) < t:=lt_min (by linarith only [hω]) hkD
  have htD:t ≤ D:=min_le_right _ _
  obtain ⟨eH,rH,heH,hrH,Hhigh⟩:=actual_uniform_high_gain_allB hk hm hs hs1 hη ht htD hKT
  let r:=min (η/2) (min μ rH)
  have hr:0 < r:=lt_min (by positivity) (lt_min hμ hrH)
  have hrη:r ≤ η/2:=min_le_left _ _
  have hrN:r ≤ μ:=(min_le_right _ _).trans (min_le_left _ _)
  have hrH':r ≤ rH:=(min_le_right _ _).trans (min_le_right _ _)
  let e:=min ξ (min eN eH)
  have he:0 < e:=lt_min hξ (lt_min heN heH)
  have heξ:e ≤ ξ:=min_le_left _ _
  have heN':e ≤ eN:=(min_le_right _ _).trans (min_le_left _ _)
  have heH':e ≤ eH:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e,r,he,hr,by linarith only [hrη,hη],?_⟩
  intro B hB
  obtain ⟨JN,Hn⟩:=Hns B hB
  obtain ⟨JH,Hh⟩:=Hhigh B hB
  let K:ℝ:=(5:ℝ)^(2*(k+m))*((2:ℝ)^B)^(2*(k:ℝ))*(2:ℝ)^(k:ℝ)
  have hK:0 ≤ K:=by unfold K;positivity
  have hEventually:∀ᶠ j:ℕ in atTop,JR ≤ j∧JN ≤ j∧JH ≤ j∧K ≤ (baseScale B j)^(-(eR-2*ξ)):=by
    filter_upwards [eventually_ge_atTop JR,eventually_ge_atTop JN,eventually_ge_atTop JH,
      baseScale_fixed_budget (a:=eR-2*ξ) hB hK (by unfold ξ;linarith only [heR])] with j h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hEventually
  refine ⟨J,?_⟩
  intro j hj U hUg hU hHalf hLow M hM S hS hDir hSp
  let δ:=baseScale B j
  have hδ:=baseScale_pos B j
  have hδ1:δ ≤ 1:=dyScale_le_one _
  have hUn:=cubeUniform_nonempty hU
  have hJR:JR ≤ B*j:=(hJ j hj).1.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  obtain ⟨_,hJN,hJH,hBudget⟩:=hJ j hj
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have hLowN:∀i ≤ j,(k:ℝ)*(i:ℝ)-eN*(j:ℝ) ≤ cubeBranchLog B U i:=fun i hi=>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right heN' (Nat.cast_nonneg _)) _).trans (hLow i hi)
  have hLowH:∀i ≤ j,(k:ℝ)*(i:ℝ)-eH*(j:ℝ) ≤ cubeBranchLog B U i:=fun i hi=>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right heH' (Nat.cast_nonneg _)) _).trans (hLow i hi)
  by_cases hHigh:((k:ℝ)+ω)*(j:ℝ) ≤ cubeBranchLog B U j
  · have hSize:(t-eH)*(j:ℝ) ≤ cubeBranchLog B U j:=by
      have H:=mul_le_mul_of_nonneg_right (min_le_left ((k:ℝ)+ω) D) (Nat.cast_nonneg (α:=ℝ) j)
      linarith only [H,hHigh,mul_nonneg heH.le (Nat.cast_nonneg (α:=ℝ) j)]
    have HH:=Hh j hJH U hUg hU hHalf hLowH hSize
    have hDens:(U.card:ℝ) ≤ δ^(-eH)*U.card:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (baseScale_negPower_one_le B j heH.le) (Nat.cast_nonneg (α:=ℝ) U.card)
    have HG:=HH U hUn Finset.Subset.rfl hDens M hM S hS hDir
      (fun p hp=>directionGridSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [heH'])) (hSp p hp))
    rw [←show δ^(η-(k:ℝ)-rH)=Real.exp (macroLog B*(((k:ℝ)-η+rH)*(j:ℝ))) by rw [baseScale_macroExp];congr 1;ring] at HG
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hrH'])) (Nat.cast_nonneg _)).trans HG
  · by_cases hNear:∀i ≤ j,cubeBranchLog B U i ≤ (k:ℝ)*(i:ℝ)+ξ*(j:ℝ)
    · have hNear':∀i ≤ j,|cubeBranchLog B U i-(k:ℝ)*(i:ℝ)| ≤ ξ*(j:ℝ):=by
        intro i hi
        have H:=hLow i hi
        have H2:=mul_le_mul_of_nonneg_right heξ (Nat.cast_nonneg (α:=ℝ) j)
        exact abs_le.mpr ⟨by linarith only [H,H2],by linarith only [hNear i hi]⟩
      have hReg:=uniform_nearlinear_dense_regular hB hUg hU hBox Finset.Subset.rfl hUn
        (Nat.cast_nonneg (α:=ℝ) k) hξ.le (by norm_num:0 ≤ (1:ℝ)) (by simp) hNear'
      have hRegConst:max (1*δ^(-ξ)) (K*δ^(-2*ξ)) ≤ δ^(-eR):=by
        apply max_le
        · rw [one_mul]
          exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ξ;linarith only [heR])
        · calc
            _ ≤ δ^(-(eR-2*ξ))*δ^(-2*ξ):=mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg hδ.le _)
            _=_:=by rw [←Real.rpow_add hδ];congr 1;ring
      have hRegR:RegularGridSupport (B*j) U (k:ℝ) (δ^(-eR)):=regularGridSupport_mono hRegConst hReg
      have hRSp:∀p∈U,directionGridSpread (B*j) (S p) s (δ^(-eR)):=fun p hp=>
        directionGridSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ξ at heξ;linarith only [heξ,heR])) (hSp p hp)
      have HG:=Hreg (k:ℝ) ⟨Nat.cast_nonneg _,hkD.le⟩ (B*j) hJR U hRegR M hM S hS
        (fun p hp g hg=>strictGridDirection_unit (hDir p hp g hg)) hRSp
      rw [min_self] at HG
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hrη])) (Nat.cast_nonneg _)).trans HG
    · push_neg at hNear
      obtain ⟨n,hn,hEx⟩:=hNear
      have HG:=Hn j hJN U hUg hU hHalf hLowN (le_of_not_ge hHigh) ⟨n,hn,hEx.le⟩ M hM S hS hDir
        (fun p hp=>directionGridSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [heN'])) (hSp p hp))
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hrN])) (Nat.cast_nonneg _)).trans HG
end
end R339.CSWZ

end
