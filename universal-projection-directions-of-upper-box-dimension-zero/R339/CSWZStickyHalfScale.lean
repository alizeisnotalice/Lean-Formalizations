module

public import R339.CSWZStickyScale

/-! ## R339.CSWZStickyWindow -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def highFiberSet {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(r R M:ℝ):Finset (Param (k+m)):=
  P.filter fun p=> M ≤ (fiberCount P θ p r R:ℝ)
lemma highFiberSet_mem {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{r R M:ℝ}{p:Param (k+m)}:
    p∈highFiberSet P θ r R M↔p∈P∧M ≤ (fiberCount P θ p r R:ℝ):=Finset.mem_filter

lemma fiberCandidate_mono {k m:ℕ}{P Q:Finset (Param (k+m))}(hPQ:P⊆Q)(θ:Param (k*m))(p:Param (k+m))
    {r r' R R':ℝ}(hr:r=r')(hR:R ≤ R'):
    fiberCandidate P θ p r R⊆fiberCandidate Q θ p r' R':=by
  intro q hq
  obtain ⟨hq,h1,h2⟩:=fiberCandidate_mem.mp hq
  exact fiberCandidate_mem.mpr ⟨hPQ hq,hr ▸ h1,h2.trans hR⟩

lemma fiberCount_mono_R {k m:ℕ}{P Q:Finset (Param (k+m))}(hPQ:P⊆Q)(θ:Param (k*m))(p:Param (k+m))
    {r R R':ℝ}(hR:R ≤ R'):
    fiberCount P θ p r R ≤ fiberCount Q θ p r R':=
  Finset.card_le_card (Finset.image_subset_image (fiberCandidate_mono hPQ θ p rfl hR))

def windowScale (L R:ℝ):ℝ:=(2*L*R)⁻¹
def windowTranslation {d:ℕ}(L R:ℝ)(c:Param d):Param d:=(fun _=> 1/2)-windowScale L R • c
def windowSupport {d:ℕ}(P:Finset (Param d))(L R:ℝ)(c:Param d):Finset (Param d):=
  (closedPart P c (L*R)).image (affineGridMap (windowScale L R) (windowTranslation L R c))

lemma window_scale_pos {L R:ℝ}(hL:0 < L)(hR:0 < R):0 < windowScale L R:=by unfold windowScale;positivity

lemma window_box {d:ℕ}(P:Finset (Param d)){L R:ℝ}(hL:0 < L)(hR:0 < R)(c:Param d):
    ∀x∈windowSupport P L R c,x∈unitCube d:=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  have hD:dist p c ≤ L*R:=(closedPart_mem.mp hp).2
  have ha:=window_scale_pos hL hR
  intro i
  have H:= (dist_le_pi_dist p c i).trans hD
  rw [Real.dist_eq] at H
  have hA:windowScale L R*(L*R)=1/2:=by unfold windowScale;field_simp [hL.ne',hR.ne'] <;> ring
  change 0 ≤ windowScale L R*p i+(1/2-windowScale L R*c i)∧windowScale L R*p i+(1/2-windowScale L R*c i) ≤ 1
  obtain ⟨h1,h2⟩:=abs_le.mp H
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1 ha.le,hA]
  · nlinarith only [mul_le_mul_of_nonneg_left h2 ha.le,hA]

/-- A local high approximate fiber belongs to the actual scaled
window's global high fiber. All witnesses map from the local support;
the only loss is the verified fixed 7^m cover comparison. -/
theorem local_high_to_window {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {r R L M:ℝ}(hr:0 < r)(hR:r ≤ R)(hL:(m:ℝ)+3 ≤ L)(u:Actual.Lattice (k+m))(p:Param (k+m))
    (hp:p∈P)(hpCell:gridIndex R p=u)(hM:M ≤ (fiberCount P θ p r R:ℝ)):
    let c:=gridCenter R u
    let a:=windowScale L R
    affineGridMap a (windowTranslation L R c) p∈highFiberSet (windowSupport P L R c) θ (a*r) 1 (M/(7:ℝ)^m):=by
  let c:=gridCenter R u
  let a:=windowScale L R
  let Q:=closedPart P c (L*R)
  have hL0:0 < L:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hR0:=hr.trans_le hR
  have ha:=window_scale_pos hL0 hR0
  have hD:dist p c ≤ R:=grid_dist_center hR0 ((gridCell_iff hR0 _ _).mpr hpCell)
  have hpQ:p∈Q:=closedPart_mem.mpr ⟨hp,hD.trans (by nlinarith only [hL,hR0,Nat.cast_nonneg (α:=ℝ) m,mul_nonneg (show 0 ≤ L-1 by linarith [Nat.cast_nonneg (α:=ℝ) m]) hR0.le])⟩
  have hSub:fiberCandidate P θ p r R⊆Q:=by
    intro q hq
    have hd:=fiberCandidate_located hθ hr.le hR hq
    have H:=dist_triangle q p c
    have hD':dist q c ≤ L*R:=by
      have HH:=mul_le_mul_of_nonneg_right hL hR0.le
      linarith only [H,hd,hD,HH]
    exact closedPart_mem.mpr ⟨(fiberCandidate_mem.mp hq).1,hD'⟩
  have hEq:fiberCandidate Q θ p r R=fiberCandidate P θ p r R:=by
    ext q
    constructor
    · intro hq
      obtain ⟨hq,h1,h2⟩:=fiberCandidate_mem.mp hq
      exact fiberCandidate_mem.mpr ⟨(closedPart_mem.mp hq).1,h1,h2⟩
    · intro hq
      exact fiberCandidate_mem.mpr ⟨hSub hq,(fiberCandidate_mem.mp hq).2⟩
  have hCount:fiberCount Q θ p r R=fiberCount P θ p r R:=by unfold fiberCount fiberCode;rw [hEq]
  have hAf:=affine_fiberCount_lower ha hr Q θ (windowTranslation L R c) p R
  rw [hCount] at hAf
  have haR:a*R ≤ 1:=by
    have he:a*R=(2*L)⁻¹:=by unfold a windowScale;field_simp [hL0.ne',hR0.ne'] <;> ring
    rw [he]
    apply inv_le_one_of_one_le₀
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hMon:=fiberCount_mono_R (fun _ h=> h) θ (affineGridMap a (windowTranslation L R c) p)
    (r:=a*r) (P:=windowSupport P L R c) (Q:=windowSupport P L R c) haR
  refine highFiberSet_mem.mpr ⟨Finset.mem_image_of_mem _ hpQ,?_⟩
  apply (div_le_iff₀ (by positivity:0 < (7:ℝ)^m)).mpr
  have H:(fiberCount P θ p r R:ℝ) ≤ (fiberCount (windowSupport P L R c) θ (affineGridMap a (windowTranslation L R c) p) (a*r) (a*R):ℝ)*(7:ℝ)^m:=by
    exact_mod_cast hAf
  exact hM.trans (H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMon) (by positivity)))

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyAverage -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Exact finite weighted approximate-fiber projection assertion.
Not assumed as an axiom; used only as a proposition for the
induction and local-to-global proof. -/
def StickyAverageAt (k m j:ℕ)(s t σ e:ℝ):Prop:=
  ∀ (P:Finset (Param (k+m))) (μ:Param (k+m) → ℝ),
  (∀p∈P,p∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-e)) → 
  ∀{I:Type} (center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ),
  F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → 
  (∀i∈F,∀a,|center i a| ≤ 1) → (∀i∈F,(cells i).Nonempty) → 
  (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) → 
  WeightedIndexedLiteralSpread j cells F ν s ((dyScale j)^(-e)) → 
    (∑i∈F,ν i*finiteMass (highFiberSet P (center i) (dyScale j) 1 ((dyScale j)^(-σ))) μ) ≤ (dyScale j)^e

def StickyAverage (k m:ℕ)(s t σ:ℝ):Prop:=
  ∃e:ℝ,0 < e∧∃J:ℕ,∀j ≥ J,StickyAverageAt k m j s t σ e

lemma finite_regular_mono_constant {d:ℕ}{P:Finset (Param d)}{μ:Param d → ℝ}{δ t C C':ℝ}
    (hδ:0 < δ)(h:C ≤ C')(H:FiniteStickyRegular P μ δ t C):FiniteStickyRegular P μ δ t C':=by
  refine ⟨H.1,?_,?_⟩
  · intro x r hr
    exact (H.2.1 x r hr).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hδ.trans_le hr).le _))
  · intro x r R hr hR
    exact (H.2.2 x r R hr hR).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (div_nonneg ((hδ.trans_le hr).trans_le hR).le (hδ.trans_le hr).le) _))

lemma local_window_mass_le {k m:ℕ}(P:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hμ:∀p∈P,0 ≤ μ p)(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {r R L M δ' σ t:ℝ}(hr:0 < r)(hR:r ≤ R)(hL:(m:ℝ)+3 ≤ L)
    (haE:windowScale L R*r=δ')(hM:δ'^(-σ) ≤ M/(7:ℝ)^m)(u:Actual.Lattice (k+m)):
    let c:=gridCenter R u
    let a:=windowScale L R
    let W:=windowSupport P L R c
    let μ':=fun x=> a^t*affineWeight a (windowTranslation L R c) μ x
    a^t*finiteMass ((highFiberSet P θ r R M).filter fun p=> gridIndex R p=u) μ ≤ 
      finiteMass (highFiberSet W θ δ' 1 (δ'^(-σ))) μ':=by
  let c:=gridCenter R u
  let a:=windowScale L R
  let W:=windowSupport P L R c
  let μ':=fun x=> a^t*affineWeight a (windowTranslation L R c) μ x
  let Q:=(highFiberSet P θ r R M).filter fun p=> gridIndex R p=u
  have ha:=window_scale_pos (show 0 < L by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hr.trans_le hR)
  have hSub:Q.image (affineGridMap a (windowTranslation L R c))⊆highFiberSet W θ δ' 1 (δ'^(-σ)):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hp,hpC⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp,hpM⟩:=highFiberSet_mem.mp hp
    have H:=local_high_to_window P θ hθ hr hR hL u p hp hpC hpM
    have H':affineGridMap a (windowTranslation L R c) p∈highFiberSet W θ (a*r) 1 (M/(7:ℝ)^m):=H
    change a*r=δ' at haE
    rw [haE] at H'
    exact highFiberSet_mem.mpr ⟨(highFiberSet_mem.mp H').1,hM.trans (highFiberSet_mem.mp H').2⟩
  have hμ':∀p∈highFiberSet W θ δ' 1 (δ'^(-σ)),0 ≤ μ' p:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (highFiberSet_mem.mp hp).1
    unfold μ'
    rw [affineWeight_map ha]
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (hμ q (closedPart_mem.mp hq).1)
  change a^t*finiteMass Q μ ≤ _
  rw [←finiteMass_affine_scale ha (windowTranslation L R c) Q μ t]
  exact finiteMass_mono hSub hμ'

/-- Local-to-global expectation at actual fixed window radii.
The caller must supply only the inductive global projection estimate
at the NEW scale j', plus explicit scale and exponent inequalities.
No local high multiplicity theorem is assumed. -/
theorem local_high_average_from_global {k m j j':ℕ}{s t σ e C D r R L M:ℝ}(hj':j' ≤ j)
    (hδr:dyScale j ≤ r)(hrR:r ≤ R)(hL:(m:ℝ)+3 ≤ L)(haE:windowScale L R*r=dyScale j')
    (hC:0 ≤ C)(hD:0 ≤ D)(hRegC:(7:ℝ)^(k+m)*C ≤ (dyScale j')^(-e))(hDirC:D ≤ (dyScale j')^(-e))
    (hM:(dyScale j')^(-σ) ≤ M/(7:ℝ)^m)
    (hGlobal:StickyAverageAt k m j' s t σ e)
    (P:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)(hReg:FiniteStickyRegular P μ (dyScale j) t C)
    {I:Type}(center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ)
    (hF:F.Nonempty)(hν:∀i∈F,0 ≤ ν i)(hMass:∑i∈F,ν i=1)(hCenter:∀i∈F,∀a,|center i a| ≤ 1)
    (hCells:∀i∈F,(cells i).Nonempty)(hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)
    (hSpread:WeightedIndexedLiteralSpread j cells F ν s D):
    ∑i∈F,ν i*finiteMass (highFiberSet P (center i) r R M) μ ≤ 
      (projectionCoverCount R P:ℝ)*(windowScale L R)^(-t)*(dyScale j')^e:=by
  let δ:=dyScale j
  let δ':=dyScale j'
  let a:=windowScale L R
  let U:=P.image (gridIndex R)
  have hr:0 < r:=(dyScale_pos j).trans_le hδr
  have ha:0 < a:=window_scale_pos (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hr.trans_le hrR)
  have h0:a*δ ≤ δ':=(mul_le_mul_of_nonneg_left hδr ha.le).trans_eq haE
  have hDir:WeightedIndexedLiteralSpread j' cells F ν s (δ'^(-e)):=
    weightedIndexedSpread_mono_constant hDirC (weighted_indexed_coarsen cells F ν s D hj' hSpread)
  have hBound:∀u∈U,∑i∈F,ν i*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ ≤ a^(-t)*δ'^e:=by
    intro u hu
    let c:=gridCenter R u
    let W:=windowSupport P L R c
    let μ':=fun x=> a^t*affineWeight a (windowTranslation L R c) μ x
    have hRegW:FiniteStickyRegular W μ' δ' t (δ'^(-e)):=
      finite_regular_mono_constant (dyScale_pos j') hRegC
        (finite_regular_coarsen h0 (finite_regular_affine (dyScale_pos j) ha hC (finite_regular_restrict (Finset.filter_subset _ _) hReg) (windowTranslation L R c)))
    have hBox:=window_box P (show 0 < L by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hr.trans_le hrR) c
    have H:=hGlobal W μ' hBox hRegW center cells F ν hF hν hMass hCenter hCells
      (fun i hi θ hθ=> (hCell i hi θ hθ).trans (dyScale_le _ _ hj')) hDir
    have hM':∀i∈F,a^t*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ ≤ 
        finiteMass (highFiberSet W (center i) δ' 1 (δ'^(-σ))) μ':=
      fun i hi=> local_window_mass_le P μ hReg.1 (center i) (hCenter i hi) hr hrR hL haE hM u
    have H1:a^t*(∑i∈F,ν i*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ) ≤ δ'^e:=by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum ?_).trans H
      intro i hi
      rw [←mul_assoc,mul_comm (a^t) (ν i),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hM' i hi) (hν i hi)
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ha t)).mp
    refine H1.trans_eq ?_
    rw [←mul_assoc,←Real.rpow_add ha,show t+(-t)=0 by ring,Real.rpow_zero,one_mul]
  have hEq:∀i∈F,finiteMass (highFiberSet P (center i) r R M) μ=
      ∑u∈U,finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ:=by
    intro i hi
    unfold finiteMass
    exact (Finset.sum_fiberwise_of_maps_to (fun p hp=> Finset.mem_image_of_mem _ (highFiberSet_mem.mp hp).1) μ).symm
  calc
    _=∑i∈F,∑u∈U,ν i*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hEq i hi,Finset.mul_sum]
    _=∑u∈U,∑i∈F,ν i*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ:=Finset.sum_comm
    _ ≤ ∑_u∈U,a^(-t)*δ'^e:=Finset.sum_le_sum hBound
    _=_:=by simp [U,projectionCoverCount];ring

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyLocalAverage -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def stickyWindowL (m:ℕ):ℝ:=(2:ℝ)^(m+3)
def stickyWindowK (m:ℕ):ℝ:=2*stickyWindowL m
def stickyLocalC (m:ℕ):ℝ:=(7*stickyWindowK m)^m

lemma sticky_windowL_bound (m:ℕ):(m:ℝ)+3 ≤ stickyWindowL m:=by
  unfold stickyWindowL
  have H:(m+3:ℕ) ≤ 2^(m+3):=Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
  exact_mod_cast H

lemma sticky_windowK_pow (m:ℕ):stickyWindowK m=(dyScale (m+4))⁻¹:=by
  unfold stickyWindowK stickyWindowL
  rw [dyScale_inv_nat,show m+4=(m+3)+1 by omega,pow_succ]
  ring

lemma sticky_window_scale_eq (m p q:ℕ)(hqp:q ≤ p)(hK:m+4 ≤ q):
    windowScale (stickyWindowL m) (dyScale q)*dyScale p=dyScale (p-q+(m+4)):=by
  have hR:dyScale q=dyScale (m+4)*dyScale (q-(m+4)):=by rw [←dyScale_mul,Nat.add_sub_of_le hK]
  have hK':stickyWindowK m*dyScale q=dyScale (q-(m+4)):=by
    rw [sticky_windowK_pow m,hR,←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]
  have hQ:q-(m+4) ≤ p:=by omega
  have hP:p=(q-(m+4))+(p-q+(m+4)):=by omega
  unfold windowScale
  change (stickyWindowK m*dyScale q)⁻¹*dyScale p=_
  rw [hK']
  conv_lhs=> rw [hP,dyScale_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]

lemma sticky_window_threshold {m:ℕ}{r R σ:ℝ}(hr:0 < r)(hR:0 < R)(hσ:0 ≤ σ)(hσm:σ ≤ m):
    (windowScale (stickyWindowL m) R*r)^(-σ) ≤ stickyLocalC m*(R/r)^σ/(7:ℝ)^m:=by
  let K:=stickyWindowK m
  have hL:=sticky_windowL_bound m
  have hK:1 ≤ K:=by unfold K stickyWindowK;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hA:windowScale (stickyWindowL m) R*r=(K*(R/r))⁻¹:=by
    unfold windowScale K stickyWindowK
    field_simp [hr.ne',hR.ne',show stickyWindowL m≠0 by linarith [sticky_windowL_bound m,Nat.cast_nonneg (α:=ℝ) m]]  <;>  ring
  have hKR:0≤K*(R/r):=mul_nonneg (by linarith) (div_nonneg hR.le hr.le)
  rw [hA,Real.inv_rpow hKR,←Real.rpow_neg hKR,neg_neg,Real.mul_rpow (show 0 ≤ K by linarith) (div_nonneg hR.le hr.le)]
  have H:K^σ ≤ K^m:=by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hK hσm
  refine (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (div_nonneg hR.le hr.le) _)).trans_eq ?_
  unfold stickyLocalC K
  rw [mul_pow]
  field_simp [show (7:ℝ)^m≠0 by positivity]  <;>  ring

lemma sticky_window_threshold_large {m q:ℕ}{r σ:ℝ}(hr:0 < r)(hq:q < m+4)(hσ:0 ≤ σ)(hσm:σ ≤ m):
    r^(-σ) ≤ stickyLocalC m*(dyScale q/r)^σ:=by
  let K:=stickyWindowK m
  let R:=dyScale q
  have hK:1 ≤ K:=by unfold K stickyWindowK;linarith [sticky_windowL_bound m,Nat.cast_nonneg (α:=ℝ) m]
  have hKR:1 ≤ K*R:=by
    unfold K
    rw [sticky_windowK_pow]
    have H:dyScale (m+4) ≤ R:=dyScale_le _ _ hq.le
    exact (by rw [←inv_mul_cancel₀ (dyScale_pos (m+4)).ne'];exact mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (dyScale_pos (m+4)).le))
  have hP:K^σ ≤ K^m:=by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hK hσm
  have hKR':1 ≤ (K*R)^σ:=Real.one_le_rpow hKR hσ
  have HH:r^(-σ) ≤ (K*R)^σ*r^(-σ):=by simpa using mul_le_mul_of_nonneg_right hKR' (Real.rpow_nonneg hr.le _)
  calc
    _ ≤ (K*R)^σ*r^(-σ):=HH
    _=K^σ*(R/r)^σ:=by rw [Real.mul_rpow (show 0 ≤ K by linarith) (dyScale_pos q).le,Real.div_rpow (dyScale_pos q).le hr.le,Real.rpow_neg hr.le];ring
    _ ≤ K^m*(R/r)^σ:=mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (div_nonneg (dyScale_pos q).le hr.le) _)
    _ ≤ stickyLocalC m*(R/r)^σ:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (div_nonneg (dyScale_pos q).le hr.le) _)
      unfold stickyLocalC
      exact pow_le_pow_left₀ (by linarith) (by nlinarith only [hK,show K=stickyWindowK m by rfl]) _

/-- Quantitative local bad expectation at every pair of actual dyadic
scales, from a previous true global theorem. This covers both short
physical windows and the large radius end, without hidden regularity. -/
theorem sticky_local_pair_eventually {k m:ℕ}{s t σ e η b:ℝ}(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)
    (he:0 < e)(hη:0 < η)(hb:0 ≤ b)(hbη:b < η*e)
    (J0:ℕ)(H:∀j ≥ J0,StickyAverageAt k m j s t σ e):
    ∃J:ℕ,∀j ≥ J,∀p q:ℕ,q ≤ p → p ≤ j → dyScale p/dyScale q ≤ (dyScale j)^η → 
    ∀(P:Finset (Param (k+m)))(μ:Param (k+m) → ℝ),
      (∀x∈P,x∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)) → 
    ∀{I:Type}(center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ),
      F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → 
      (∀i∈F,∀a,|center i a| ≤ 1) → (∀i∈F,(cells i).Nonempty) → 
      (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) → 
      WeightedIndexedLiteralSpread j cells F ν s ((dyScale j)^(-b)) → 
      (∑i∈F,ν i*finiteMass (highFiberSet P (center i) (dyScale p) (dyScale q)
        (stickyLocalC m*(dyScale q/dyScale p)^σ)) μ) ≤ 
        (stickyWindowK m)^t*(dyScale j)^(η*e-b):=by
  have hTail:∀ᶠ j:ℕ in atTop,(7:ℝ)^(k+m)*(dyScale j)^(η*e-b) ≤ 1:=
    (((dyScale_pos_power_zero (sub_pos.mpr hbη)).const_mul ((7:ℝ)^(k+m))).eventually
      (gt_mem_nhds (by simp:(7:ℝ)^(k+m)*0 < 1))).mono (fun _ h=>h.le)
  have hSmall:∀ᶠ j:ℕ in atTop,(dyScale j)^η < dyScale J0:=(dyScale_pos_power_zero hη).eventually (gt_mem_nhds (dyScale_pos J0))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hTail.and hSmall)
  refine ⟨J,?_⟩
  intro j hj p q hqp hpj hRatio P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  let r:=dyScale p
  let R:=dyScale q
  let K:=stickyWindowK m
  let M:=stickyLocalC m*(R/r)^σ
  have hδ:=dyScale_pos j
  have hδ1:=dyScale_le_one j
  have hr:=dyScale_pos p
  have hR:=dyScale_pos q
  have hrδ:=dyScale_le _ _ hpj
  have hrR:=dyScale_le _ _ hqp
  have hR1:=dyScale_le_one q
  have hL:=sticky_windowL_bound m
  have hK:1 ≤ K:=by unfold K stickyWindowK;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hRratio:r ≤ δ^η:=by
    calc
      _=(r/R)*R:=(div_mul_cancel₀ r (show R≠0 from hR.ne')).symm
      _ ≤ δ^η*1:=mul_le_mul hRatio hR1 hR.le (Real.rpow_nonneg hδ.le _)
      _=_:=mul_one _
  have hConst:(7:ℝ)^(k+m)*δ^(-b) ≤ (δ^η)^(-e):=by
    have H0:(7:ℝ)^(k+m)*δ^(η*e-b) ≤ 1:=(hJ j hj).1
    have H1:=mul_le_mul_of_nonneg_right H0 (Real.rpow_nonneg hδ.le (-η*e))
    rw [mul_assoc,←Real.rpow_add hδ,show η*e-b + -η*e = -b by ring,one_mul] at H1
    rw [←Real.rpow_mul hδ.le,show η*(-e)= -η*e by ring]
    exact H1
  have hC0a:δ^(-b) ≤ (7:ℝ)^(k+m)*δ^(-b):=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=k+m) (show 1 ≤ (7:ℝ) by norm_num)) (Real.rpow_nonneg hδ.le (-b))
  have hC0:=hC0a.trans hConst
  have hC1:1 ≤ δ^(-b):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith: -b ≤ 0)
  by_cases hq:m+4 ≤ q
  · let a:=windowScale (stickyWindowL m) R
    let j':=p-q+(m+4)
    let δ':=dyScale j'
    have haE:a*r=δ':=sticky_window_scale_eq m p q hqp hq
    have hj'j:j' ≤ j:=by unfold j';omega
    have ha:0 < a:=window_scale_pos (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hR
    have hδ'η:δ' ≤ δ^η:=by
      have hE:a*r=(r/R)/K:=by unfold a windowScale K stickyWindowK;field_simp [show R≠0 from hR.ne',show r≠0 from hr.ne',show stickyWindowL m≠0 by linarith [sticky_windowL_bound m,Nat.cast_nonneg (α:=ℝ) m]] <;> ring
      rw [←haE,hE]
      exact (div_le_self (by positivity) hK).trans hRatio
    have hJ':J0 ≤ j':=by
      by_cases hn:J0≤j'
      · exact hn
      · exact False.elim (not_lt_of_ge ((dyScale_le _ _ (le_of_lt (lt_of_not_ge hn))).trans hδ'η) (hJ j hj).2)
    have hConst':(7:ℝ)^(k+m)*δ^(-b) ≤ δ'^(-e):=hConst.trans (Real.rpow_le_rpow_of_nonpos (dyScale_pos j') hδ'η (by linarith))
    have hM':δ'^(-σ) ≤ M/(7:ℝ)^m:=by rw [←haE];exact sticky_window_threshold hr hR hσ hσm
    have hAvg:=local_high_average_from_global hj'j hrδ hrR hL haE (Real.rpow_nonneg hδ.le (-b)) (Real.rpow_nonneg hδ.le (-b)) hConst'
      (hC0.trans (Real.rpow_le_rpow_of_nonpos (dyScale_pos j') hδ'η (by linarith))) hM' (H j' hJ')
      P μ hReg center cells F ν hF hν hMass hCenter hCells hCell hSpread
    have hP:=hReg.2.2 0 R 1 (hrδ.trans hrR) hR1
    rw [unit_closedPart_eq hBox] at hP
    have hPow:δ'^e ≤ δ^(η*e):=by rw [Real.rpow_mul hδ.le];exact Real.rpow_le_rpow (dyScale_pos j').le hδ'η he.le
    have hE:(1/R)^t*a^(-t)=K^t:=by
      have hInv:a⁻¹=K*R:=by unfold a windowScale K stickyWindowK;rw [inv_inv]
      rw [Real.rpow_neg ha.le,←Real.inv_rpow ha.le,hInv,Real.mul_rpow (show 0 ≤ K by linarith) hR.le]
      rw [one_div,Real.inv_rpow hR.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hR t)]
    calc
      _ ≤ (projectionCoverCount R P:ℝ)*a^(-t)*δ'^e:=hAvg
      _ ≤ δ^(-b)*(1/R)^t*a^(-t)*δ^(η*e):=
        mul_le_mul (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg ha.le _)) hPow (Real.rpow_nonneg (dyScale_pos j').le _) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (one_div_nonneg.mpr hR.le) _)) (Real.rpow_nonneg ha.le _))
      _=K^t*δ^(η*e-b):=by
        rw [show δ^(-b)*(1/R)^t*a^(-t)*δ^(η*e)=((1/R)^t*a^(-t))*(δ^(-b)*δ^(η*e)) by ring,hE,←Real.rpow_add hδ,show -b+η*e=η*e-b by ring]
  · have hJp:J0 ≤ p:=by
      by_cases hn:J0≤p
      · exact hn
      · exact False.elim (not_lt_of_ge ((dyScale_le _ _ (le_of_lt (lt_of_not_ge hn))).trans hRratio) (hJ j hj).2)
    have hReg':FiniteStickyRegular P μ r t (r^(-e)):=finite_regular_mono_constant hr (hC0.trans (Real.rpow_le_rpow_of_nonpos hr hRratio (by linarith)))
      (finite_regular_coarsen hrδ hReg)
    have hSp:WeightedIndexedLiteralSpread p cells F ν s (r^(-e)):=
      weightedIndexedSpread_mono_constant (hC0.trans (Real.rpow_le_rpow_of_nonpos hr hRratio (by linarith)))
        (weighted_indexed_coarsen cells F ν s _ hpj hSpread)
    have hAvg:=H p hJp P μ hBox hReg' center cells F ν hF hν hMass hCenter hCells
      (fun i hi θ hθ=> (hCell i hi θ hθ).trans hrδ) hSp
    have hM':r^(-σ) ≤ M:=sticky_window_threshold_large hr (lt_of_not_ge hq) hσ hσm
    have hSub:∀i∈F,highFiberSet P (center i) r R M⊆highFiberSet P (center i) r 1 (r^(-σ)):=by
      intro i hi x hx
      obtain ⟨hx,hxM⟩:=highFiberSet_mem.mp hx
      exact highFiberSet_mem.mpr ⟨hx,hM'.trans (hxM.trans (by exact_mod_cast fiberCount_mono_R (fun _ h=> h) (center i) x (P:=P) (Q:=P) (r:=r) hR1))⟩
    have hA:(∑i∈F,ν i*finiteMass (highFiberSet P (center i) r R M) μ) ≤ r^e:=
      (Finset.sum_le_sum fun i hi=> mul_le_mul_of_nonneg_left
        (finiteMass_mono (hSub i hi) (fun x hx=> hReg.1 x (highFiberSet_mem.mp hx).1)) (hν i hi)).trans hAvg
    calc
      _ ≤ r^e:=hA
      _ ≤ δ^(η*e):=by rw [Real.rpow_mul hδ.le];exact Real.rpow_le_rpow hr.le hRratio he.le
      _ ≤ δ^(η*e-b):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ K^t*δ^(η*e-b):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_rpow hK ht) (Real.rpow_nonneg hδ.le _)

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyLocalBad -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def localScalePairs (j:ℕ)(η:ℝ):Finset (ℕ×ℕ):=
  (Finset.range (j+1)×ˢFinset.range (j+1)).filter fun pq=> pq.2 ≤ pq.1∧dyScale pq.1/dyScale pq.2 ≤ (dyScale j)^η

def stickyLocalBad {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(j:ℕ)(σ η:ℝ):Finset (Param (k+m)):=
  (localScalePairs j η).biUnion fun pq=> highFiberSet P θ (dyScale pq.1) (dyScale pq.2)
    (stickyLocalC m*(dyScale pq.2/dyScale pq.1)^σ)

lemma localScalePairs_mem {j:ℕ}{η:ℝ}{pq:ℕ×ℕ}:
    pq∈localScalePairs j η↔pq.1 ≤ j∧pq.2 ≤ j∧pq.2 ≤ pq.1∧dyScale pq.1/dyScale pq.2 ≤ (dyScale j)^η:=by
  unfold localScalePairs
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff]
  tauto
lemma localScalePairs_card (j:ℕ)(η:ℝ):(localScalePairs j η).card ≤ (j+1)^2:=by
  unfold localScalePairs
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_product,pow_two])

lemma finiteMass_biUnion_le {I X:Type*}(F:Finset I)(P:Finset X)(μ:X → ℝ)(hμ:∀p∈P,0 ≤ μ p)(Q:I → Finset X)(hQ:∀i∈F,Q i⊆P):
    finiteMass (F.biUnion Q) μ ≤ ∑i∈F,finiteMass (Q i) μ:=by
  have hSub:F.biUnion Q⊆P:=by intro p hp;obtain ⟨i,hi,hp⟩:=Finset.mem_biUnion.mp hp;exact hQ i hi hp
  rw [finiteMass_indicator P _ μ hSub]
  have hEq:(∑i∈F,finiteMass (Q i) μ)=∑p∈P,∑i∈F,(if p∈Q i then (1:ℝ) else 0)*μ p:=by
    calc
      _=∑i∈F,∑p∈P,(if p∈Q i then (1:ℝ) else 0)*μ p:=Finset.sum_congr rfl fun i hi=> finiteMass_indicator P _ μ (hQ i hi)
      _=_:=Finset.sum_comm
  rw [hEq]
  apply Finset.sum_le_sum
  intro p hp
  by_cases h:p∈F.biUnion Q
  · rw [if_pos h,one_mul]
    obtain ⟨i,hi,hpi⟩:=Finset.mem_biUnion.mp h
    have H:((if p∈Q i then (1:ℝ) else 0)*μ p) ≤ ∑j∈F,(if p∈Q j then (1:ℝ) else 0)*μ p:=
      Finset.single_le_sum (f:=fun j=> (if p∈Q j then (1:ℝ) else 0)*μ p) (fun j hj=> mul_nonneg (by split <;> norm_num) (hμ p hp)) hi
    simpa [hpi] using H
  · rw [if_neg h,zero_mul]
    exact Finset.sum_nonneg fun i hi=> mul_nonneg (by split  <;>  norm_num) (hμ p hp)

lemma dyScale_quadratic_decay {ε:ℝ}(hε:0 < ε):
    Tendsto (fun j:ℕ=> ((j:ℝ)+1)^2*(dyScale j)^ε) atTop (𝓝 0):=by
  have hLog:=Real.log_pos (by norm_num:1 < (2:ℝ))
  have h0:0 < ε*Real.log 2:=mul_pos hε hLog
  have h2:Tendsto (fun j:ℕ=> (j:ℝ)^2*Real.exp (-(ε*Real.log 2)*(j:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_two] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (ε*Real.log 2) h0).comp tendsto_natCast_atTop_atTop
  have h1:Tendsto (fun j:ℕ=> (j:ℝ)*Real.exp (-(ε*Real.log 2)*(j:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_one] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (ε*Real.log 2) h0).comp tendsto_natCast_atTop_atTop
  have h3:=dyScale_pos_power_zero hε
  have H:=(h2.add (h1.const_mul 2)).add h3
  convert H using 1
  · funext j
    simp_rw [dyScale_pow_exp]
    ring
  · norm_num

/-- Actual local high multiplicity sets globally small on average
from an inductive global estimate; all scale unions and dimension
constants are summed, then absorbed by true asymptotic decay. -/
theorem sticky_local_bad_eventually {k m:ℕ}{s t σ e η b a:ℝ}(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)
    (he:0 < e)(hη:0 < η)(hb:0 ≤ b)(ha:0 < a)(h:a < η*e-b)
    (J0:ℕ)(H:∀j ≥ J0,StickyAverageAt k m j s t σ e):
    ∃J:ℕ,∀j ≥ J,∀(P:Finset (Param (k+m)))(μ:Param (k+m) → ℝ),
      (∀x∈P,x∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)) → 
    ∀{I:Type}(center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ),
      F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → 
      (∀i∈F,∀i',|center i i'| ≤ 1) → (∀i∈F,(cells i).Nonempty) → 
      (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) → 
      WeightedIndexedLiteralSpread j cells F ν s ((dyScale j)^(-b)) → 
      (∑i∈F,ν i*finiteMass (stickyLocalBad P (center i) j σ η) μ) ≤ (dyScale j)^a:=by
  obtain ⟨J1,H1⟩:=sticky_local_pair_eventually ht hσ hσm he hη hb (by linarith) J0 H
  let K:=stickyWindowK m
  have hTail:∀ᶠ j:ℕ in atTop,K^t*(((j:ℝ)+1)^2*(dyScale j)^(η*e-b-a)) < 1:=
    ((dyScale_quadratic_decay (by linarith:0 < η*e-b-a)).const_mul (K^t)).eventually (gt_mem_nhds (by simp:K^t*0 < 1))
  obtain ⟨J2,H2⟩:=eventually_atTop.mp hTail
  refine ⟨max J1 J2,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  let U:=localScalePairs j η
  let Q:=fun (i:I)(pq:ℕ×ℕ)=> highFiberSet P (center i) (dyScale pq.1) (dyScale pq.2) (stickyLocalC m*(dyScale pq.2/dyScale pq.1)^σ)
  have hBound:∀pq∈U,∑i∈F,ν i*finiteMass (Q i pq) μ ≤ K^t*δ^(η*e-b):=by
    intro pq hpq
    obtain ⟨hp,hq,hqp,hRatio⟩:=localScalePairs_mem.mp hpq
    exact H1 j (by omega:J1 ≤ j) pq.1 pq.2 hqp hp hRatio P μ hBox hReg center cells F ν hF hν hMass hCenter hCells hCell hSpread
  have hSum:(∑i∈F,ν i*finiteMass (stickyLocalBad P (center i) j σ η) μ) ≤ (U.card:ℝ)*(K^t*δ^(η*e-b)):=by
    calc
      _ ≤ ∑i∈F,ν i*(∑pq∈U,finiteMass (Q i pq) μ):=by
        apply Finset.sum_le_sum
        intro i hi
        have HB:=finiteMass_biUnion_le U P μ hReg.1 (Q i) (fun pq hpq p hp=>(highFiberSet_mem.mp hp).1)
        have hDE:(fun x y:Param (k+m)=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param (k+m))) := Subsingleton.elim _ _
        rw [hDE] at HB
        change ν i*finiteMass (U.biUnion (Q i)) μ≤_
        exact mul_le_mul_of_nonneg_left HB (hν i hi)
      _=∑pq∈U,∑i∈F,ν i*finiteMass (Q i pq) μ:=by simp_rw [Finset.mul_sum];exact Finset.sum_comm
      _ ≤ ∑_pq∈U,K^t*δ^(η*e-b):=Finset.sum_le_sum hBound
      _=_:=by simp
  have hCard:(U.card:ℝ) ≤ ((j:ℝ)+1)^2:=by exact_mod_cast localScalePairs_card j η
  calc
    _ ≤ ((j:ℝ)+1)^2*(K^t*δ^(η*e-b)):=hSum.trans (mul_le_mul_of_nonneg_right hCard (mul_nonneg (Real.rpow_nonneg (by unfold K stickyWindowK stickyWindowL;positivity) _) (Real.rpow_nonneg (dyScale_pos j).le _)))
    _=(K^t*(((j:ℝ)+1)^2*δ^(η*e-b-a)))*δ^a:=by
      have hE:δ^(η*e-b-a)*δ^a=δ^(η*e-b):=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring
      rw [←hE]
      ring
    _ ≤ _:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (H2 j (by omega:J2 ≤ j)).le (Real.rpow_nonneg (dyScale_pos j).le _)

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyEndpoint -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma dyadic_fiberCount_bound {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))
    (a b:ℕ)(hba:b ≤ a):
    (fiberCount P θ p (dyScale a) (dyScale b):ℝ) ≤ (5:ℝ)^m*(dyScale b/dyScale a)^(m:ℝ):=by
  let N:ℕ:=2^(a-b)
  have hN:1 ≤ N:=by unfold N;exact one_le_pow₀ (by norm_num)
  have hE:dyScale b=(N:ℝ)*dyScale a:=by dsimp [N];push_cast;exact dyScale_ratio hba
  have H:=fiberCount_geometric P θ p (dyScale_pos a) N
  rw [←hE] at H
  have H1:(fiberCount P θ p (dyScale a) (dyScale b):ℝ) ≤ ((2*N+3:ℕ):ℝ)^m:=by exact_mod_cast H
  have hP:2*N+3 ≤ 5*N:=by omega
  calc
    _ ≤ ((2*N+3:ℕ):ℝ)^m:=H1
    _ ≤ ((5*N:ℕ):ℝ)^m:=by exact_mod_cast Nat.pow_le_pow_left hP m
    _=(5:ℝ)^m*(dyScale b/dyScale a)^(m:ℝ):=by
      rw [Nat.cast_mul,mul_pow,Real.rpow_natCast,hE,mul_div_cancel_right₀ _ (dyScale_pos a).ne']
      norm_num

lemma stickyLocalC_gt {m:ℕ}(hm:0 < m):(5:ℝ)^m < stickyLocalC m:=by
  unfold stickyLocalC
  have hK:1 ≤ stickyWindowK m:=by unfold stickyWindowK;linarith [sticky_windowL_bound m,Nat.cast_nonneg (α:=ℝ) m]
  exact pow_lt_pow_left₀ (by linarith) (by norm_num) hm.ne'

theorem sticky_local_bad_endpoint_empty {k m:ℕ}(hm:0 < m)(P:Finset (Param (k+m)))(θ:Param (k*m))(j:ℕ)(η:ℝ):
    stickyLocalBad P θ j (m:ℝ) η=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨pq,hpq,hp⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨ha,hb,hba,hRatio⟩:=localScalePairs_mem.mp hpq
  have H:stickyLocalC m*(dyScale pq.2/dyScale pq.1)^(m:ℝ) ≤ 
    (fiberCount P θ p (dyScale pq.1) (dyScale pq.2):ℝ):=(highFiberSet_mem.mp hp).2
  have hB:=dyadic_fiberCount_bound P θ p pq.1 pq.2 hba
  exact not_le_of_gt (mul_lt_mul_of_pos_right (stickyLocalC_gt hm) (Real.rpow_pos_of_pos (div_pos (dyScale_pos _) (dyScale_pos _)) _)) (H.trans hB)

/-- For every strict exponent above the fiber dimension the entire
global high set is empty at fine scales. Actual geometric base. -/
theorem stickyAverage_above_dimension {k m:ℕ}(s t σ:ℝ)(hσ:(m:ℝ) < σ):StickyAverage k m s t σ:=by
  have hTail:∀ᶠ j:ℕ in atTop,(5:ℝ)^m*(dyScale j)^(σ-(m:ℝ)) < 1:=
    ((dyScale_pos_power_zero (sub_pos.mpr hσ)).const_mul ((5:ℝ)^m)).eventually (gt_mem_nhds (by simp:(5:ℝ)^m*0 < 1))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hTail
  refine ⟨1,by norm_num,J,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  have hδ:=dyScale_pos j
  have hGap:(5:ℝ)^m*(δ⁻¹)^(m:ℝ) < δ^(-σ):=by
    have H:=(mul_lt_mul_of_pos_right (hJ j hj) (Real.rpow_pos_of_pos hδ (-σ)))
    change (5:ℝ)^m*δ^(σ-(m:ℝ))*δ^(-σ) < 1*δ^(-σ) at H
    rw [mul_assoc,←Real.rpow_add hδ,show σ-(m:ℝ)+ -σ= -(m:ℝ) by ring,one_mul] at H
    rw [Real.inv_rpow hδ.le,←Real.rpow_neg hδ.le]
    exact H
  have hEmpty:∀i∈F,highFiberSet P (center i) δ 1 (δ^(-σ))=∅:=by
    intro i hi
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hA:δ^(-σ) ≤ (fiberCount P (center i) p δ 1:ℝ):=(highFiberSet_mem.mp hp).2
    have H:=dyadic_fiberCount_bound P (center i) p j 0 (Nat.zero_le j)
    change (fiberCount P (center i) p δ 1:ℝ) ≤ (5:ℝ)^m*(1/δ)^(m:ℝ) at H
    rw [one_div] at H
    exact not_le_of_gt hGap (hA.trans H)
  change (∑i∈F,ν i*finiteMass (highFiberSet P (center i) δ 1 (δ^(-σ))) μ) ≤ δ^1
  have H0:(∑i∈F,ν i*finiteMass (highFiberSet P (center i) δ 1 (δ^(-σ))) μ)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hEmpty i hi]
    simp [finiteMass]
  rw [H0,Real.rpow_one]
  exact hδ.le

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyGoodFamily -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma finiteMass_sdiff_lower {I:Type*}{F G:Finset I}{w:I → ℝ}(hW:∀i∈F∪G,0 ≤ w i):
    finiteMass F w-finiteMass G w ≤ finiteMass (F\G) w:=by
  have hSub:F∩G⊆G:=Finset.inter_subset_right
  have H1:finiteMass (F∩G) w ≤ finiteMass G w:=finiteMass_mono hSub (fun i hi=> hW i (Finset.mem_union_right _ hi))
  have H2:finiteMass (F\G) w+finiteMass (F∩G) w=finiteMass F w:=by
    unfold finiteMass
    have hE:(F\G)∪(F∩G)=F:=by ext i;by_cases h:i∈G  <;>  simp [h]
    have hDisj:Disjoint (F\G) (F∩G):=by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hx').2
    rw [←Finset.sum_union hDisj,hE]
  linarith only [H1,H2]

lemma weighted_tail_mass {I:Type*}(F:Finset I)(w f:I → ℝ)(hW:∀i∈F,0 ≤ w i)(hF:∀i∈F,0 ≤ f i)
    (a:ℝ)(ha:0 < a):
    a*finiteMass (F.filter fun i=> a < f i) w ≤ ∑i∈F,w i*f i:=by
  unfold finiteMass
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑i∈F.filter (fun i=> a < f i),w i*f i:=Finset.sum_le_sum fun i hi=> by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2.le (hW i (Finset.mem_filter.mp hi).1)
    _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=> mul_nonneg (hW i hi) (hF i hi))

/-- Bad local high sets are removed without independent selection
or cardinal approximations. The returned family retains positive
original direction mass and each true high/low point set has mass. -/
theorem sticky_good_direction_family {I X:Type*}(F:Finset I)(ν:I → ℝ)(hν:∀i∈F,0 ≤ ν i)(hMass:∑i∈F,ν i=1)
    (P:Finset X)(μ:X → ℝ)(hμ:∀x∈P,0 ≤ μ x)(A Bad:I → Finset X)(hA:∀i∈F,A i⊆P)(hBad:∀i∈F,Bad i⊆P)
    (a B:ℝ)(ha:0 < a)(hB:0 < B)(hP:finiteMass P μ ≤ B)
    (hGlobal:a ≤ ∑i∈F,ν i*finiteMass (A i) μ)(hLocal:(∑i∈F,ν i*finiteMass (Bad i) μ) ≤ a^2/(16*B)):
    ∃T⊆F,a/(4*B) ≤ finiteMass T ν∧∀i∈T,a/4 ≤ finiteMass (A i\Bad i) μ:=by
  let f:=fun i=> finiteMass (A i) μ
  let ℓ:=fun i=> finiteMass (Bad i) μ
  let U:=F.filter fun i=> a/2 ≤ f i
  let V:=F.filter fun i=> a/4 < ℓ i
  let T:=U\V
  have hU:U⊆F:=Finset.filter_subset _ _
  have hV:V⊆F:=Finset.filter_subset _ _
  have hPop:a/(2*B) ≤ finiteMass U ν:=weighted_popular_threshold F ν f hν hMass a B ha hB hGlobal
    (fun i hi=> (finiteMass_mono (hA i hi) hμ).trans hP)
  have hTail:=weighted_tail_mass F ν ℓ hν (fun i hi=> finiteMass_nonneg _ _ (fun x hx=> hμ x (hBad i hi hx))) (a/4) (by linarith)
  have hVmass:finiteMass V ν ≤ a/(4*B):=by
    have H: (a/4)*finiteMass V ν ≤ a^2/(16*B):=hTail.trans hLocal
    apply (mul_le_mul_iff_right₀ (show 0 < a/4 by linarith)).mp
    refine H.trans_eq ?_
    field_simp [hB.ne']  <;>  ring
  refine ⟨T,(Finset.sdiff_subset).trans hU,?_,?_⟩
  · have H:=finiteMass_sdiff_lower (F:=U) (G:=V) (w:=ν)
      (fun i hi=> hν i (by rcases Finset.mem_union.mp hi with hi|hi;exact hU hi;exact hV hi))
    linarith only [H,hPop,hVmass, show a/(2*B)=2*(a/(4*B)) by ring]
  · intro i hi
    obtain ⟨hiU,hiV⟩:=Finset.mem_sdiff.mp hi
    have hiF:=hU hiU
    have hHi:a/2 ≤ f i:=(Finset.mem_filter.mp hiU).2
    have hLo:ℓ i ≤ a/4:=by
      by_contra! H
      exact hiV (Finset.mem_filter.mpr ⟨hiF,H⟩)
    have HL:=finiteMass_sdiff_lower (F:=A i) (G:=Bad i) (w:=μ)
      (fun x hx=> hμ x (by rcases Finset.mem_union.mp hx with hx|hx;exact hA i hiF hx;exact hBad i hiF hx))
    change f i-ℓ i ≤ _ at HL
    linarith only [hHi,hLo,HL]

lemma finiteMass_cluster_partition {I J:Type*}(F:Finset I)(label:I → J)(ν:I → ℝ):
    ∑v∈F.image label,clusterMass F label ν v=finiteMass F ν:=by
  unfold clusterMass clusterFiber finiteMass
  exact Finset.sum_fiberwise_of_maps_to (fun i hi=> Finset.mem_image_of_mem _ hi) ν

/-- A positive-mass good actual coarse direction cluster exists
from the explicit bad-cluster mass bound. No lower bound on any
individual coarse cell probability is imposed. -/
theorem sticky_select_good_cluster {I:Type*}{k m j n:ℕ}(hn:n ≤ j)
    (center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ)(hν:∀i∈F,0 ≤ ν i)
    (hCells:∀i∈F,(cells i).Nonempty)(hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)
    (s C C':ℝ)(hC:0 ≤ C)(hC':0 < C')(hSpread:WeightedIndexedLiteralSpread j cells F ν s C)
    (hMass:(8:ℝ)^(k*m)*(j+2)*(C/C') < finiteMass F ν):
    let label:=fun i=> gridIndex (dyScale n) (center i)
    ∃v∈F.image label,0 < clusterMass F label ν v∧RestrictedSpreadAt j n cells F label ν v s C':=by
  classical
  let label:=fun i=> gridIndex (dyScale n) (center i)
  let U:=F.image label
  let V:=U.filter fun v=> ¬RestrictedSpreadAt j n cells F label ν v s C'
  let T:=U.filter fun v=> RestrictedSpreadAt j n cells F label ν v s C'
  have hB:=weighted_bad_coarse_mass hn center cells F ν hν hCells hCell s C C' hC hC' hSpread
  have hTot0:=finiteMass_cluster_partition F label ν
  have hDE:(fun x y:Actual.Lattice (k*m)=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Actual.Lattice (k*m))) := Subsingleton.elim _ _
  rw [hDE] at hTot0
  have hTot:∑v∈U,clusterMass F label ν v=finiteMass F ν:=hTot0
  have hSplit:∑v∈U,clusterMass F label ν v=(∑v∈T,clusterMass F label ν v)+(∑v∈V,clusterMass F label ν v):=by
    rw [←Finset.sum_filter_add_sum_filter_not (s:=U) (p:=fun v=> RestrictedSpreadAt j n cells F label ν v s C')]
  have hPos:0 < ∑v∈T,clusterMass F label ν v:=by
    change ∑v∈V,clusterMass F label ν v ≤ _ at hB
    linarith only [hB,hMass,hTot,hSplit]
  have hEx:∃v∈T,0 < clusterMass F label ν v:=by
    by_cases H:∃v∈T,0<clusterMass F label ν v
    · exact H
    · exfalso
      push_neg at H
      exact not_le_of_gt hPos (Finset.sum_nonpos H)
  obtain ⟨v,hv,hvM⟩:=hEx
  exact ⟨v,(Finset.mem_filter.mp hv).1,hvM,(Finset.mem_filter.mp hv).2⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyReference -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma same_gridIndex_dist_sharp {d:ℕ}{r:ℝ}(hr:0 < r){x y:Param d}(h:gridIndex r x=gridIndex r y):
    dist x y ≤ r:=by
  have hx:= (gridCell_iff hr x (gridIndex r x)).mpr rfl
  have hy: y∈gridCell r (gridIndex r x):=(gridCell_iff hr y (gridIndex r x)).mpr h.symm
  apply (dist_pi_le_iff hr.le).mpr
  intro i
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [(hx i).1,(hy i).2],by linarith [(hy i).1,(hx i).2]⟩

/-- Actual selection of one common reference center and a normalized
small-angle direction probability whose every point-set intersection
is large. Both direction cell and weight transformation are explicit. -/
theorem sticky_actual_reference {I X:Type*}{k m j n:ℕ}(hn:n ≤ j)
    (center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ)(hν:∀i∈F,0 ≤ ν i)
    (hCells:∀i∈F,(cells i).Nonempty)(hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)
    (s C C':ℝ)(hC:0 ≤ C)(hC':0 < C')(hSpread:WeightedIndexedLiteralSpread j cells F ν s C)
    (hMass:(8:ℝ)^(k*m)*(j+2)*(C/C') < finiteMass F ν)
    (P:Finset X)(μ:X → ℝ)(hμ:∀p∈P,0 ≤ μ p)(Q:I → Finset X)(hQ:∀i∈F,Q i⊆P)
    (a B:ℝ)(ha:0 < a)(hB:0 < B)(hP:finiteMass P μ ≤ B)(hA:∀i∈F,a ≤ finiteMass (Q i) μ):
    ∃i0∈F,∃T⊆F,∃w:I → ℝ,T.Nonempty∧(∀i∈T,0 ≤ w i)∧(∑i∈T,w i=1)∧
      (∀i∈T,a^2/(2*B) ≤ finiteMass (Q i0∩Q i) μ)∧
      (∀i∈T,dist (center i) (center i0) ≤ dyScale n)∧
      let f:=affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • center i0)
      (∀i∈T,∀v,|f (center i) v| ≤ 1)∧
      (∀i∈T,(f '' cells i).Nonempty)∧
      (∀i∈T,∀θ∈f '' cells i,dist θ (f (center i)) ≤ dyScale (j-n))∧
      WeightedIndexedLiteralSpread (j-n) (fun i=> f '' cells i) T w s (C'*(2*B^2/a^2)):=by
  let label:=fun i=> gridIndex (dyScale n) (center i)
  obtain ⟨v,hv,hVm,hVsp⟩:=sticky_select_good_cluster hn center cells F ν hν hCells hCell s C C' hC hC' hSpread hMass
  let V:=clusterFiber F label v
  let M:=clusterMass F label ν v
  have hVm':0 < M:=hVm
  have hVsub:V⊆F:=fun i hi=> (mem_clusterFiber.mp hi).1
  have hVN:V.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have H:M=∑i∈V,ν i:=rfl
    rw [he,Finset.sum_empty] at H
    linarith
  let w0:=fun i=> ν i/M
  have hw0:∀i∈V,0 ≤ w0 i:=fun i hi=> div_nonneg (hν i (hVsub hi)) hVm'.le
  have hw0M:∑i∈V,w0 i=1:=by unfold w0;rw [←Finset.sum_div];change M/M=1;exact div_self hVm'.ne'
  obtain ⟨i0,hi0,T,hTV,hTM,hTI⟩:=sticky_reference_intersections V hVN w0 hw0 hw0M P μ hμ Q
    (fun i hi=> hQ i (hVsub hi)) a B ha hB hP (fun i hi=> hA i (hVsub hi))
  let N:=finiteMass T w0
  have hN:0 < N:=(by positivity:0 < a^2/(2*B^2)).trans_le hTM
  have hTN:T.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have H:N=∑i∈T,w0 i:=rfl
    rw [he,Finset.sum_empty] at H
    linarith
  let w:=fun i=> w0 i/N
  let f:=affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • center i0)
  let b:=dyScale n
  have hb:0 < b:=dyScale_pos n
  have hTsub:=hTV.trans hVsub
  have hDist:∀i∈T,dist (center i) (center i0) ≤ b:=by
    intro i hi
    have hiC:label i=v:=(mem_clusterFiber.mp (hTV hi)).2
    have hi0C:label i0=v:=(mem_clusterFiber.mp hi0).2
    exact same_gridIndex_dist_sharp hb (hiC.trans hi0C.symm)
  refine ⟨i0,hVsub hi0,T,hTsub,w,hTN,fun i hi=> div_nonneg (hw0 i (hTV hi)) hN.le,?_,hTI,hDist,?_⟩
  · unfold w
    rw [←Finset.sum_div]
    exact div_self hN.ne'
  change (∀i∈T,∀v,|f (center i) v| ≤ 1)∧(∀i∈T,(f '' cells i).Nonempty)∧
    (∀i∈T,∀θ∈f '' cells i,dist θ (f (center i)) ≤ dyScale (j-n))∧
    WeightedIndexedLiteralSpread (j-n) (fun i=> f '' cells i) T w s (C'*(2*B^2/a^2))
  refine ⟨?_,fun i hi=> (hCells i (hTsub hi)).image f,?_,?_⟩
  · intro i hi v
    have H:|center i v-center i0 v| ≤ b:=by simpa [Real.dist_eq] using (dist_le_pi_dist (center i) (center i0) v).trans (hDist i hi)
    have hD:b⁻¹*|center i v-center i0 v| ≤ 1:=by
      simpa only [inv_mul_cancel₀ hb.ne'] using mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hb.le)
    change |b⁻¹*center i v+(-b⁻¹)*center i0 v| ≤ 1
    rw [show b⁻¹*center i v+(-b⁻¹)*center i0 v=b⁻¹*(center i v-center i0 v) by ring,abs_mul,abs_of_nonneg (inv_nonneg.mpr hb.le)]
    exact hD
  · intro i hi θ hθ
    obtain ⟨p,hp,rfl⟩:=hθ
    unfold f
    rw [affineGridMap_dist (inv_pos.mpr hb)]
    have hE:b⁻¹*dyScale j=dyScale (j-n):=by
      change (dyScale n)⁻¹*dyScale j=_
      conv_lhs=> rw [show j=n+(j-n) by omega,dyScale_mul]
      rw [←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]
    exact (mul_le_mul_of_nonneg_left (hCell i (hTsub hi) p hp) (inv_nonneg.mpr hb.le)).trans_eq hE
  · have hW0:WeightedIndexedLiteralSpread (j-n) (fun i=> f '' cells i) V w0 s C':=
      restrictedSpread_zoom cells F label ν v s C' (-(dyScale n)⁻¹ • center i0) hn hVm hVsp
    have hW:=weighted_indexed_restrict (fun i=> f '' cells i) V T w0 s C' hTV hN hW0
    have hCN:C'/N ≤ C'*(2*B^2/a^2):=by
      apply (div_le_iff₀ hN).mpr
      have H:=mul_le_mul_of_nonneg_left hTM (show 0 ≤ C'*(2*B^2/a^2) by positivity)
      refine (le_of_eq ?_).trans H
      field_simp [ha.ne',hB.ne']  <;>  ring
    exact weightedIndexedSpread_mono_constant hCN hW

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyRectangles -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def rectCode {k m:ℕ}(θ:Param (k*m))(r s:ℝ)(p:Param (k+m)):Actual.Lattice k×Actual.Lattice m:=
  (gridIndex r (coordinateProjection θ p),gridIndex s (rightCoord p:Param m))

def rectCell {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(r s:ℝ)(u:Actual.Lattice k×Actual.Lattice m):Finset (Param (k+m)):=
  P.filter fun p=> rectCode θ r s p=u

lemma rectCell_mem {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{r s:ℝ}{u:Actual.Lattice k×Actual.Lattice m}{p:Param (k+m)}:
    p∈rectCell P θ r s u↔p∈P∧rectCode θ r s p=u:=Finset.mem_filter
lemma rectCell_subset {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{r s:ℝ}{u:Actual.Lattice k×Actual.Lattice m}:
    rectCell P θ r s u⊆P:=Finset.filter_subset _ _

/-- The number of shear rectangles at dyadic-compatible coarse
widths is bounded by actual ambient cover count. -/
theorem rect_code_count {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {r s:ℝ}(hs:0 < s)(hsr:s ≤ r):
    (P.image (rectCode θ r s)).card ≤ (projectionCoverCount s P)*(2*m+5)^k:=by
  let T:=P.image (gridIndex s)
  let G:=fun t:Actual.Lattice (k+m)=> 
    (gridNeighbors ((m:ℤ)+2) (gridIndex r (coordinateProjection θ (gridCenter s t)))).image
      (fun u=> (u,fun i:Fin m=> t (Fin.natAdd k i)))
  have hSub:P.image (rectCode θ r s)⊆T.biUnion G:=by
    intro u hu
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    let v:=gridIndex s p
    have hv:v∈T:=Finset.mem_image_of_mem _ hp
    have hd:dist p (gridCenter s v) ≤ s:=grid_dist_center hs ((gridCell_iff hs _ _).mpr rfl)
    have HD:dist (coordinateProjection θ p) (coordinateProjection θ (gridCenter s v)) ≤ ((m+1:ℕ):ℝ)*r:=by
      push_cast
      exact (signed_projection_dist θ hθ p (gridCenter s v)).trans (mul_le_mul_of_nonneg_left (hd.trans hsr) (by positivity))
    have hc:=gridIndex_near (hs.trans_le hsr) _ _ (m+1) HD
    refine Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨gridIndex r (coordinateProjection θ p),gridNeighbors_mem ?_,rfl⟩⟩
    exact fun i=> by have H:=hc i; omega
  calc
    _ ≤ (T.biUnion G).card:=Finset.card_le_card hSub
    _ ≤ ∑t∈T,(G t).card:=Finset.card_biUnion_le
    _ ≤ ∑_t∈T,(2*m+5)^k:=by
      apply Finset.sum_le_sum
      intro t ht
      refine Finset.card_image_le.trans_eq ?_
      rw [gridNeighbors_card (by positivity)]
      congr 1
    _=_:=by simp [T,projectionCoverCount]

/-- Coarse rectangle's actual mass, from a physical ball covering
the full shear rectangle. No artificial density substitute. -/
theorem rect_cell_mass_bound {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1){δ t C r s:ℝ}(hδ:0 < δ)(hs:δ ≤ s)(hsr:s ≤ r)(hC:0 ≤ C)
    (hReg:FiniteStickyRegular P μ δ t C)(hQ:Q⊆P)(u:Actual.Lattice k×Actual.Lattice m):
    finiteMass (rectCell Q θ r s u) μ ≤ C*(((m:ℝ)+2)*r)^t:=by
  let W:=rectCell Q θ r s u
  have hs0:=hδ.trans_le hs
  have hr0:=hs0.trans_le hsr
  by_cases hW:W.Nonempty
  · obtain ⟨p,hp⟩:=hW
    have hSub:W⊆closedPart P p (((m:ℝ)+2)*r):=by
      intro q hq
      have he:rectCode θ r s q=rectCode θ r s p:=(rectCell_mem.mp hq).2.trans (rectCell_mem.mp hp).2.symm
      have H1:=same_gridIndex_dist_sharp hr0 (congrArg Prod.fst he)
      have H2:=same_gridIndex_dist_sharp hs0 (congrArg Prod.snd he)
      have H:=sticky_shear_inverse_dist θ hθ q p hr0.le hs0.le H1 H2
      refine closedPart_mem.mpr ⟨hQ (rectCell_mem.mp hq).1,H.trans ?_⟩
      have HH:=mul_le_mul_of_nonneg_left hsr (by positivity:0 ≤ (m:ℝ)+1)
      linarith only [HH]
    have hRδ:δ ≤ ((m:ℝ)+2)*r:=(hs.trans hsr).trans (by nlinarith only [Nat.cast_nonneg (α:=ℝ) m,hr0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hr0.le])
    exact (finiteMass_mono hSub (fun q hq=> hReg.1 q (closedPart_mem.mp hq).1)).trans (hReg.2.1 _ _ hRδ)
  · change finiteMass W μ ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hW]
    simp [finiteMass]
    exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)

/-- Micro rectangle mass from actual low vertical count at r=δ,
R=s. Fine projection cell and actual right coarse cell are sufficient
for the exact high/low fiber receiver. -/
theorem micro_cell_mass_bound {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1){δ t C s L:ℝ}(hδ:0 < δ)(hs:δ ≤ s)(hC:0 ≤ C)(hL:0 ≤ L)
    (hReg:FiniteStickyRegular P μ δ t C)(hQ:Q⊆P)(hLow:∀p∈Q,(fiberCount P θ p δ s:ℝ) ≤ L)
    (u:Actual.Lattice k×Actual.Lattice m):
    finiteMass (rectCell Q θ δ s u) μ ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*L*C^2*δ^t:=by
  let W:=rectCell Q θ δ s u
  by_cases hW:W.Nonempty
  · obtain ⟨p,hp⟩:=hW
    have hSub:W⊆fiberCandidate P θ p δ s:=by
      intro q hq
      have he:rectCode θ δ s q=rectCode θ δ s p:=(rectCell_mem.mp hq).2.trans (rectCell_mem.mp hp).2.symm
      exact fiberCandidate_mem.mpr ⟨hQ (rectCell_mem.mp hq).1,same_gridIndex_dist_sharp hδ (congrArg Prod.fst he),same_gridIndex_dist_sharp (hδ.trans_le hs) (congrArg Prod.snd he)⟩
    have H:=low_fiber_local_mass P W μ θ hθ p hδ le_rfl hC hL hReg hSub (hLow p (rectCell_mem.mp hp).1)
    rw [div_self hδ.ne',Real.one_rpow,mul_one] at H
    exact H
  · change finiteMass W μ ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hW]
    simp [finiteMass]
    positivity

/-- Comparison between actual rectangle mass and the number of
occupied micro x-cells, by summing actual disjoint fibers. -/
lemma rect_mass_le_micro_code {k m:ℕ}(Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (θ:Param (k*m))(δ Δ s:ℝ)(u:Actual.Lattice k×Actual.Lattice m)(B:ℝ)
    (hμ:∀p∈Q,0 ≤ μ p)(hB:∀v:Actual.Lattice k×Actual.Lattice m,finiteMass (rectCell Q θ δ s v) μ ≤ B):
    finiteMass (rectCell Q θ Δ s u) μ ≤ 
      (projectionCoverCount δ ((rectCell Q θ Δ s u).image (coordinateProjection θ)):ℝ)*B:=by
  let W:=rectCell Q θ Δ s u
  let U:=W.image (fun p=> gridIndex δ (coordinateProjection θ p))
  have hSub:∀v∈U,W.filter (fun p=> gridIndex δ (coordinateProjection θ p)=v)⊆rectCell Q θ δ s (v,u.2):=by
    intro v hv p hp
    obtain ⟨hp,hc⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp,hR⟩:=rectCell_mem.mp hp
    have HY:gridIndex s (rightCoord p:Param m)=u.2:=congrArg Prod.snd hR
    exact rectCell_mem.mpr ⟨hp,Prod.ext hc HY⟩
  have hEq:finiteMass W μ=∑v∈U,finiteMass (W.filter fun p=> gridIndex δ (coordinateProjection θ p)=v) μ:=
    (Finset.sum_fiberwise_of_maps_to (fun p hp=> Finset.mem_image_of_mem _ hp) μ).symm
  rw [projection_cover_code]
  calc
    _=∑v∈U,finiteMass (W.filter fun p=> gridIndex δ (coordinateProjection θ p)=v) μ:=hEq
    _ ≤ ∑_v∈U,B:=Finset.sum_le_sum fun v hv=> (finiteMass_mono (hSub v hv) (fun p hp=> hμ p (rectCell_mem.mp hp).1)).trans (hB (v,u.2))
    _=_:=by simp [U,W]

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyHeavyRectangles -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def stickyRectAvg {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)(Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))
    (θ:Param (k*m))(r s:ℝ)(u:Actual.Lattice k×Actual.Lattice m):ℝ:=
  ∑i∈F,w i*finiteMass (rectCell (Q0∩Q i) θ r s u) μ

def stickyHeavyRects {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)(Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))
    (θ:Param (k*m))(r s h:ℝ):Finset (Actual.Lattice k×Actual.Lattice m):=
  (Q0.image (rectCode θ r s)).filter fun u=> h < stickyRectAvg F w μ Q0 Q θ r s u

lemma sticky_rect_partition {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)(Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))
    (θ:Param (k*m))(r s:ℝ):
    ∑u∈Q0.image (rectCode θ r s),stickyRectAvg F w μ Q0 Q θ r s u=
    ∑i∈F,w i*finiteMass (Q0∩Q i) μ:=by
  unfold stickyRectAvg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.mul_sum]
  congr 1
  unfold finiteMass rectCell
  exact Finset.sum_fiberwise_of_maps_to (fun p hp=> Finset.mem_image_of_mem _ (Finset.mem_inter.mp hp).1) μ

theorem sticky_heavy_rect_mass {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)
    (Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))(θ:Param (k*m))(r s h c:ℝ)
    (hGlobal:c ≤ ∑i∈F,w i*finiteMass (Q0∩Q i) μ)
    (hLight:((Q0.image (rectCode θ r s)).card:ℝ)*h ≤ c/2)(hh:0 ≤ h):
    c/2 ≤ ∑u∈stickyHeavyRects F w μ Q0 Q θ r s h,stickyRectAvg F w μ Q0 Q θ r s u:=by
  let U:=Q0.image (rectCode θ r s)
  let a:=stickyRectAvg F w μ Q0 Q θ r s
  let H:=stickyHeavyRects F w μ Q0 Q θ r s h
  let L:=U.filter fun u=> ¬h < a u
  have Hsplit:(∑u∈H,a u)+(∑u∈L,a u)=∑u∈U,a u:=Finset.sum_filter_add_sum_filter_not _ _ _
  have hL:∑u∈L,a u ≤ (U.card:ℝ)*h:=by
    calc
      _ ≤ ∑_u∈L,h:=Finset.sum_le_sum fun u hu=> le_of_not_gt (Finset.mem_filter.mp hu).2
      _=(L.card:ℝ)*h:=by simp
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hh
  have hTot:=sticky_rect_partition F w μ Q0 Q θ r s
  change ∑u∈U,a u=∑i∈F,w i*finiteMass (Q0∩Q i) μ at hTot
  change (U.card:ℝ)*h ≤ c/2 at hLight
  change c/2 ≤ ∑u∈H,a u
  linarith only [Hsplit,hL,hTot,hLight,hGlobal]

lemma heavy_rect_mass_reference {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(hW:∀i∈F,0 ≤ w i)(hMass:∑i∈F,w i=1)
    (μ:Param (k+m) → ℝ)(Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))(hμ:∀p∈Q0,0 ≤ μ p)
    (θ:Param (k*m))(r s h:ℝ)(u:Actual.Lattice k×Actual.Lattice m)(hu:u∈stickyHeavyRects F w μ Q0 Q θ r s h):
    h < finiteMass (rectCell Q0 θ r s u) μ:=by
  have hH:= (Finset.mem_filter.mp hu).2
  refine hH.trans_le ?_
  unfold stickyRectAvg
  calc
    _ ≤ ∑i∈F,w i*finiteMass (rectCell Q0 θ r s u) μ:=by
      apply Finset.sum_le_sum
      intro i hi
      have hSub:rectCell (Q0∩Q i) θ r s u⊆rectCell Q0 θ r s u:=
        fun p hp=> rectCell_mem.mpr ⟨(Finset.mem_inter.mp (rectCell_mem.mp hp).1).1,(rectCell_mem.mp hp).2⟩
      exact mul_le_mul_of_nonneg_left (finiteMass_mono hSub (fun p hp=> hμ p (rectCell_mem.mp hp).1)) (hW i hi)
    _=_:=by rw [←Finset.sum_mul,hMass,one_mul]

/-- Each heavy reference rectangle pays for its own many fine
projection cells. Exact dyadic projection code nesting makes these
accounts disjoint across DIFFERENT coarse slabs. -/
theorem sticky_heavy_slab_count {k m:ℕ}(Q0:Finset (Param (k+m)))(θ:Param (k*m))(j n:ℕ)(hn:n ≤ j)(s:ℝ)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(L:ℝ)
    (hH:∀u∈H,L ≤ (projectionCoverCount (dyScale j) ((rectCell Q0 θ (dyScale n) s u).image (coordinateProjection θ)):ℝ)):
    L*((H.image Prod.fst).card:ℝ) ≤ projectionCoverCount (dyScale j) (Q0.image (coordinateProjection θ)):=by
  let A:=H.image Prod.fst
  let U:=Q0.image (fun p=> gridIndex (dyScale j) (coordinateProjection θ p))
  let S:=fun u:Actual.Lattice k=> (Q0.filter fun p=> gridIndex (dyScale n) (coordinateProjection θ p)=u).image (fun p=> gridIndex (dyScale j) (coordinateProjection θ p))
  have hSub:A.biUnion S⊆U:=by
    intro v hv
    obtain ⟨u,hu,hv⟩:=Finset.mem_biUnion.mp hv
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  have hDisj:∀u∈A,∀u'∈A,u≠u' → Disjoint (S u) (S u'):=by
    intro u hu u' hu' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨p,hp,hvp⟩:=Finset.mem_image.mp hv
    obtain ⟨q,hq,hvq⟩:=Finset.mem_image.mp hv'
    have hf:gridIndex (dyScale j) (coordinateProjection θ p)=gridIndex (dyScale j) (coordinateProjection θ q):=hvp.trans hvq.symm
    have hSnap:snap (dyScale j) (coordinateProjection θ p)=snap (dyScale j) (coordinateProjection θ q):=congrArg (gridCenter (dyScale j)) hf
    have hCoarse:=congrArg (snap (dyScale n)) hSnap
    rw [snap_nested hn,snap_nested hn] at hCoarse
    have hCode:=gridCenter_injective (dyScale_pos n) hCoarse
    exact hne (((Finset.mem_filter.mp hp).2).symm.trans (hCode.trans (Finset.mem_filter.mp hq).2))
  have hLower:∀u∈A,L ≤ ((S u).card:ℝ):=by
    intro u hu
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
    have H1:=hH v hv
    rw [projection_cover_code] at H1
    have hS:(rectCell Q0 θ (dyScale n) s v).image (fun p=>gridIndex (dyScale j) (coordinateProjection θ p))⊆S v.1:=by
      apply Finset.image_subset_image
      intro p hp
      obtain ⟨hp,hCode⟩:=rectCell_mem.mp hp
      exact Finset.mem_filter.mpr ⟨hp,congrArg Prod.fst hCode⟩
    exact H1.trans (by exact_mod_cast Finset.card_le_card hS)
  have hCard:(A.biUnion S).card=∑u∈A,(S u).card:=by
    rw [Finset.card_biUnion]
    intro u hu v hv h
    exact hDisj u hu v hv h
  rw [projection_cover_code]
  calc
    _=∑_u∈A,L:=by simp;ring
    _ ≤ ∑u∈A,((S u).card:ℝ):=Finset.sum_le_sum hLower
    _=((A.biUnion S).card:ℝ):=by rw [hCard,Nat.cast_sum]
    _ ≤ _:=by exact_mod_cast Finset.card_le_card hSub

def selectedHeavySlab {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(θ:Param (k*m))(r s:ℝ)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):Finset (Param (k+m)):=
  (Q0∩Q).filter fun p=> rectCode θ r s p∈H∧gridIndex r (coordinateProjection θ p)=u

lemma selectedHeavySlab_mem {k m:ℕ}{Q0 Q:Finset (Param (k+m))}{θ:Param (k*m)}{r s:ℝ}
    {H:Finset (Actual.Lattice k×Actual.Lattice m)}{u:Actual.Lattice k}{p:Param (k+m)}:
    p∈selectedHeavySlab Q0 Q θ r s H u↔p∈Q0∩Q∧rectCode θ r s p∈H∧gridIndex r (coordinateProjection θ p)=u:=Finset.mem_filter

lemma selectedHeavySlab_mass_partition {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)(θ:Param (k*m))(r s:ℝ)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):
    finiteMass (selectedHeavySlab Q0 Q θ r s H u) μ=
    ∑v∈H.filter (fun v=> v.1=u),finiteMass (rectCell (Q0∩Q) θ r s v) μ:=by
  let W:=selectedHeavySlab Q0 Q θ r s H u
  let B:=H.filter fun v=> v.1=u
  have hMap:∀p∈W,rectCode θ r s p∈B:=by
    intro p hp
    exact Finset.mem_filter.mpr ⟨(selectedHeavySlab_mem.mp hp).2.1,(selectedHeavySlab_mem.mp hp).2.2⟩
  unfold finiteMass
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hcode⟩:=Finset.mem_filter.mp hp
    exact rectCell_mem.mpr ⟨(selectedHeavySlab_mem.mp hp).1,hcode⟩
  · intro hp
    obtain ⟨hp,hcode⟩:=rectCell_mem.mp hp
    refine Finset.mem_filter.mpr ⟨selectedHeavySlab_mem.mpr ⟨hp,?_,?_⟩,hcode⟩
    · rw [hcode]
      exact (Finset.mem_filter.mp hv).1
    · have H:=congrArg Prod.fst hcode
      exact H.trans (Finset.mem_filter.mp hv).2

theorem sticky_select_heavy_slab {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)
    (Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))(θ:Param (k*m))(r s:ℝ)(H:Finset (Actual.Lattice k×Actual.Lattice m))
    (c B:ℝ)(hc:0 < c)(hB:0 < B)(hH:c ≤ ∑v∈H,stickyRectAvg F w μ Q0 Q θ r s v)
    (hA:((H.image Prod.fst).card:ℝ) ≤ B):
    ∃u∈H.image Prod.fst,c/B ≤ ∑i∈F,w i*finiteMass (selectedHeavySlab Q0 (Q i) θ r s H u) μ:=by
  let A:=H.image Prod.fst
  let f:=fun u=> ∑i∈F,w i*finiteMass (selectedHeavySlab Q0 (Q i) θ r s H u) μ
  have hEq:∑u∈A,f u=∑v∈H,stickyRectAvg F w μ Q0 Q θ r s v:=by
    unfold f
    simp_rw [selectedHeavySlab_mass_partition,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _=∑i∈F,∑v∈H,w i*finiteMass (rectCell (Q0∩Q i) θ r s v) μ:=by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_fiberwise_of_maps_to (s:=H) (t:=A) (fun v hv=>Finset.mem_image_of_mem Prod.fst hv) _
      _=_:=by unfold stickyRectAvg;exact Finset.sum_comm
  have hAN:A.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he,Finset.sum_empty] at hEq
    linarith only [hEq,hH,hc]
  obtain ⟨u,hu,hmax⟩:=Finset.exists_max_image A f hAN
  have hL:c ≤ (A.card:ℝ)*f u:=by
    calc
      _ ≤ ∑v∈A,f v:=hEq.symm ▸ hH
      _ ≤ ∑_v∈A,f u:=Finset.sum_le_sum hmax
      _=_:=by simp
  have hFpos:0 < f u:=by
    by_cases h:f u ≤ 0
    · exact False.elim (not_le_of_gt hc (hL.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)))
    · exact lt_of_not_ge h
  refine ⟨u,hu,(div_le_iff₀ hB).mpr ?_⟩
  exact hL.trans ((mul_le_mul_of_nonneg_right hA hFpos.le).trans_eq (mul_comm _ _))

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyVertical -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma snap_coarse_index {d l n:ℕ}(hn:n ≤ l)(p:Param d):
    gridIndex (dyScale n) (snap (dyScale l) p)=gridIndex (dyScale n) p:=
  gridCenter_injective (dyScale_pos n) (snap_nested hn p)

lemma fine_grid_count_from_coarse {d:ℕ}{s Δ:ℝ}(hs:0 < s)(hD:s ≤ Δ)(hDs:Δ ≤ 2*s)(Y:Finset (Param d))(hY:GridPoints s Y):
    Y.card ≤ (projectionCoverCount Δ Y)*7^d:=by
  have H:=finite_cover_from_code s hs Y (gridIndex Δ) 2 (fun p hp q hq he=> (same_gridIndex_dist_sharp (hs.trans_le hD) he).trans (by simpa using hDs))
  rw [gridPoint_card hs hY] at H
  have hDE:(fun a b:Actual.Lattice d=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Actual.Lattice d)):=Subsingleton.elim _ _
  rw [hDE] at H
  simpa [projectionCoverCount] using H

/-- Every selected vertical fine code comes from a true point in
one reference coarse projection slab. Local low multiplicity bounds
all such codes in a physical ball, after explicit bounded grid
comparisons. Works with actual Y subset, even if nonuniform. -/
theorem vertical_codes_from_low {k m:ℕ}(P Q0:Finset (Param (k+m)))(θ:Param (k*m))
    (hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q0⊆P)
    (n l:ℕ)(hn:n ≤ l)(hDs:dyScale n ≤ 2*dyScale l)
    (u:Actual.Lattice k)(Y:Finset (Param m))(hY:GridPoints (dyScale l) Y)
    (hW:∀y∈Y,∃p∈Q0,snap (dyScale l) (rightCoord p:Param m)=y∧gridIndex (dyScale n) (coordinateProjection θ p)=u)
    (Z:Finset (Param m))(hZ:Z⊆Y)(ρ R L:ℝ)(hρ:0 ≤ ρ)(hL:0 ≤ L)
    (hRad:1 ≤ R∨2*ρ+2*dyScale l ≤ R)(hDiam:∀y∈Z,∀z∈Z,dist y z ≤ 2*ρ)
    (hLow:∀p∈Q0,(fiberCount P θ p (dyScale n) R:ℝ) ≤ L):
    (Z.card:ℝ) ≤ (7:ℝ)^m*L:=by
  let δ:=dyScale l
  let Δ:=dyScale n
  have hδ:=dyScale_pos l
  have hΔ:=dyScale_pos n
  by_cases hZN:Z.Nonempty
  · obtain ⟨y0,hy0⟩:=hZN
    obtain ⟨p0,hp0,hY0,hU0⟩:=hW y0 (hZ hy0)
    have hSub:Z.image (gridIndex Δ)⊆fiberCode P θ p0 Δ R:=by
      intro v hv
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
      obtain ⟨p,hp,hYp,hUp⟩:=hW y (hZ hy)
      have hProj:=same_gridIndex_dist_sharp hΔ (hUp.trans hU0.symm)
      have hRdist:dist (rightCoord p:Param m) (rightCoord p0) ≤ R:=by
        rcases hRad with h1|h2
        · exact (unit_right_dist hBox (hQ hp) (hQ hp0)).trans h1
        · have H1:=dist_triangle (rightCoord p:Param m) y (rightCoord p0)
          have H2:=dist_triangle y y0 (rightCoord p0)
          have Hd1:dist (rightCoord p:Param m) y ≤ δ:=by rw [←hYp];exact snap_dist hδ _
          have Hd2:dist y0 (rightCoord p0:Param m) ≤ δ:=by rw [←hY0,dist_comm];exact snap_dist hδ _
          exact H1.trans (by linarith only [H2,Hd1,Hd2,hDiam y hy y0 hy0,h2])
      have H:({p}:Finset (Param (k+m)))⊆fiberCandidate P θ p0 Δ R:=by
        intro q hq
        have he:q=p:=Finset.mem_singleton.mp hq
        subst q
        exact fiberCandidate_mem.mpr ⟨hQ hp,hProj,hRdist⟩
      refine Finset.mem_image.mpr ⟨p,H (Finset.mem_singleton_self _),?_⟩
      change gridIndex Δ (rightCoord p:Param m)=gridIndex Δ y
      rw [←hYp,snap_coarse_index hn]
    have hCount:(projectionCoverCount Δ Z:ℝ) ≤ L:=
      (by exact_mod_cast Finset.card_le_card hSub : (projectionCoverCount Δ Z:ℝ) ≤ fiberCount P θ p0 Δ R).trans (hLow p0 hp0)
    have H:=fine_grid_count_from_coarse hδ (dyScale_le _ _ hn) hDs Z (gridPoint_subset hY hZ)
    exact (by exact_mod_cast H : (Z.card:ℝ) ≤ (projectionCoverCount Δ Z:ℝ)*7^m).trans
      ((mul_le_mul_of_nonneg_right hCount (by positivity)).trans_eq (mul_comm _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZN]
    simp
    positivity

lemma grid_ball_count {d:ℕ}{Y:Finset (Param d)}{s ρ:ℝ}(hs:0 < s)(hρ:s ≤ ρ)(hY:GridPoints s Y)(x:Param d):
    ((Y.filter fun y=> y∈ball x ρ).card:ℝ) ≤ (7:ℝ)^d*(ρ/s)^(d:ℝ):=by
  let N:=Nat.ceil (ρ/s)
  have hR:0 < ρ/s:=div_pos (hs.trans_le hρ) hs
  have hR1:1 ≤ ρ/s:=(le_div_iff₀ hs).mpr (by simpa using hρ)
  let U:=gridNeighbors ((N:ℤ)+1) (gridIndex s x)
  let Z:=Y.filter fun y=> y∈ball x ρ
  have hSub:Z.image (gridIndex s)⊆U:=by
    intro v hv
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
    have hD:dist y x ≤ (N:ℝ)*s:=(Metric.mem_ball.mp (Finset.mem_filter.mp hy).2).le.trans
      ((div_le_iff₀ hs).mp (Nat.le_ceil _))
    exact gridNeighbors_mem (gridIndex_near hs _ _ N hD)
  have hCard:Z.card ≤ (2*N+3)^d:=by
    rw [←gridPoint_card hs (gridPoint_subset hY (Finset.filter_subset _ _))]
    refine (Finset.card_le_card hSub).trans_eq ?_
    unfold U
    rw [gridNeighbors_card (by positivity)]
    congr 1
  have hN:(N:ℝ) ≤ ρ/s+1:=(Nat.ceil_lt_add_one hR.le).le
  have H:(2*N+3:ℝ) ≤ 7*(ρ/s):=by linarith only [hN,hR1]
  change (Z.card:ℝ) ≤ _
  calc
    _ ≤ (2*N+3:ℝ)^d:=by exact_mod_cast hCard
    _ ≤ (7*(ρ/s))^d:=pow_le_pow_left₀ (by positivity) H _
    _=_:=by rw [mul_pow,Real.rpow_natCast]

lemma low_local_of_good {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))(hp:p∈P)
    (j a b:ℕ)(η σ:ℝ)(hGood:p∉stickyLocalBad P θ j σ η)(ha:a ≤ j)(hb:b ≤ a)
    (hRatio:dyScale a/dyScale b ≤ (dyScale j)^η):
    (fiberCount P θ p (dyScale a) (dyScale b):ℝ) ≤ stickyLocalC m*(dyScale b/dyScale a)^σ:=by
  apply le_of_lt
  by_contra! h
  exact hGood (Finset.mem_biUnion.mpr ⟨(a,b),localScalePairs_mem.mpr ⟨ha,hb.trans ha,hb,hRatio⟩,highFiberSet_mem.mpr ⟨hp,h⟩⟩)

def verticalFrostConstant (m:ℕ):ℝ:=max ((7:ℝ)^m*stickyLocalC m*(8:ℝ)^m) ((14:ℝ)^m)

/-- Actual local all-radii vertical Frostman numerator, for selected
slab codes. Small radii are charged by the full lattice exponent,
larger radii by the actual local low-fiber exponent σ. -/
theorem vertical_codes_frostman_numerator {k m:ℕ}(P Q0:Finset (Param (k+m)))(θ:Param (k*m))
    (hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q0⊆P)
    (j n l:ℕ)(hn:n ≤ l)(hl:l ≤ j)(hDs:dyScale n ≤ 2*dyScale l)
    (η σ:ℝ)(hη:0 ≤ η)(hσ:0 ≤ σ)(hσm:σ ≤ m)(hRatio:dyScale n ≤ (dyScale j)^η)
    (hGood:∀p∈Q0,p∉stickyLocalBad P θ j σ η)
    (u:Actual.Lattice k)(Y:Finset (Param m))(hY:GridPoints (dyScale l) Y)
    (hW:∀y∈Y,∃p∈Q0,snap (dyScale l) (rightCoord p:Param m)=y∧gridIndex (dyScale n) (coordinateProjection θ p)=u)
    (x:Param m)(ρ:ℝ)(hρ:dyScale l ≤ ρ):
    ((Y.filter fun y=> y∈ball x ρ).card:ℝ) ≤ verticalFrostConstant m*(ρ/dyScale l)^σ*(dyScale j)^(-η*(m:ℝ)):=by
  let δ:=dyScale j
  let s:=dyScale l
  let Δ:=dyScale n
  let Z:=Y.filter fun y=> y∈ball x ρ
  have hδ:=dyScale_pos j
  have hs:=dyScale_pos l
  have hΔ:=dyScale_pos n
  have hρ0:=hs.trans_le hρ
  have hR1:1 ≤ ρ/s:=(le_div_iff₀ hs).mpr (by simpa using hρ)
  have hScale:s ≤ Δ:=dyScale_le _ _ hn
  have hE:=Real.rpow_pos_of_pos hδ η
  have hInv:1 ≤ δ^(-η*(m:ℝ)):=by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (show -η*(m:ℝ)≤0 by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (Nat.cast_nonneg _))
  have hRs:0≤ρ/s:=div_nonneg hρ0.le hs.le
  have hCL:0≤ stickyLocalC m:=by unfold stickyLocalC stickyWindowK stickyWindowL;positivity
  by_cases hLarge:Δ ≤ ρ*δ^η
  · obtain ⟨q,hq,hR,hRq,hRq2⟩:∃q:ℕ,q ≤ n∧Δ/dyScale q ≤ δ^η∧dyScale q ≤ 8*ρ∧(1 ≤ dyScale q∨2*ρ+2*s ≤ dyScale q):=by
      by_cases hρ8:1/8 ≤ ρ
      · refine ⟨0,Nat.zero_le _,?_,?_,Or.inl (by simp [dyScale])⟩
        · change Δ/dyScale 0≤δ^η;rw [show dyScale 0=1 by simp [dyScale],div_one];exact hRatio
        · simp [dyScale];linarith
      · have h4:4*ρ ≤ 1:=by linarith
        obtain ⟨q,hq,h4q,hq8⟩:=choose_coarse_dyadic (j:=n) (by linarith only [hρ,hDs,hρ0]) h4
        have hρq:ρ ≤ dyScale q:=by linarith
        have hL:Δ/dyScale q ≤ δ^η:=(div_le_iff₀ (dyScale_pos q)).mpr (hLarge.trans ((mul_le_mul_of_nonneg_right hρq hE.le).trans_eq (mul_comm _ _)))
        exact ⟨q,hq,hL,by linarith,Or.inr (by linarith)⟩
    have H:=vertical_codes_from_low P Q0 θ hBox hQ n l hn hDs u Y hY hW Z (Finset.filter_subset _ _) ρ (dyScale q)
      (stickyLocalC m*(dyScale q/Δ)^σ) hρ0.le (mul_nonneg hCL (Real.rpow_nonneg (div_nonneg (dyScale_pos q).le hΔ.le) _)) hRq2
      (fun y hy z hz=> by have H:=dist_triangle y x z;rw [dist_comm x z] at H;linarith only [H,Metric.mem_ball.mp (Finset.mem_filter.mp hy).2,Metric.mem_ball.mp (Finset.mem_filter.mp hz).2])
      (fun p hp=> low_local_of_good P θ p (hQ hp) j n q η σ (hGood p hp) (hn.trans hl) hq hR)
    have hRR:dyScale q/Δ ≤ 8*(ρ/s):=by
      apply (div_le_iff₀ hΔ).mpr
      calc
        _ ≤ 8*ρ:=hRq
        _=(8*(ρ/s))*s:=by rw [mul_assoc,div_mul_cancel₀ ρ (show s≠0 from hs.ne')]
        _ ≤ _:=mul_le_mul_of_nonneg_left hScale (mul_nonneg (by norm_num) hRs)
    have hPow: (dyScale q/Δ)^σ ≤ (8:ℝ)^m*(ρ/s)^σ:=by
      calc
        _ ≤ (8*(ρ/s))^σ:=Real.rpow_le_rpow (div_nonneg (dyScale_pos q).le hΔ.le) hRR hσ
        _=8^σ*(ρ/s)^σ:=Real.mul_rpow (by norm_num) hRs
        _ ≤ _:=mul_le_mul_of_nonneg_right (by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hσm) (Real.rpow_nonneg hRs _)
    change (Z.card:ℝ) ≤ _
    calc
      _ ≤ (7:ℝ)^m*(stickyLocalC m*(dyScale q/Δ)^σ):=H
      _ ≤ ((7:ℝ)^m*stickyLocalC m*(8:ℝ)^m)*(ρ/s)^σ:=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hCL) (by positivity)).trans_eq (by ring)
      _ ≤ verticalFrostConstant m*(ρ/s)^σ:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hRs _)
      _ ≤ _:=by
        change verticalFrostConstant m*(ρ/s)^σ ≤ verticalFrostConstant m*(ρ/s)^σ*δ^(-η*(m:ℝ))
        conv_lhs=>rw [←mul_one (verticalFrostConstant m*(ρ/s)^σ)]
        exact mul_le_mul_of_nonneg_left hInv (mul_nonneg (le_max_of_le_right (by positivity)) (Real.rpow_nonneg hRs _))
  · have hSmall:ρ/s ≤ 2*δ^(-η):=by
      have H:ρ*δ^η ≤ 2*s:=(le_of_not_ge hLarge).trans hDs
      apply (div_le_iff₀ hs).mpr
      rw [Real.rpow_neg hδ.le]
      have HH:ρ ≤ (2*s)/(δ^η):=(le_div_iff₀ hE).mpr H
      rw [div_eq_mul_inv] at HH
      exact HH.trans_eq (by ring)
    have hK:1 ≤ 2*δ^(-η):=by
      have H:1 ≤ δ^(-η):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (show -η≤0 by linarith)
      linarith
    have hPow:(ρ/s)^(m:ℝ) ≤ (ρ/s)^σ*(2*δ^(-η))^(m:ℝ):=by
      rw [show (ρ/s)^(m:ℝ)=(ρ/s)^σ*(ρ/s)^((m:ℝ)-σ) by rw [←Real.rpow_add (div_pos hρ0 hs)];congr 1;ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hRs _)
      exact (Real.rpow_le_rpow hRs hSmall (sub_nonneg.mpr hσm)).trans (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
    have H:=grid_ball_count hs hρ hY x
    change (Z.card:ℝ) ≤ _
    calc
      _ ≤ (7:ℝ)^m*(ρ/s)^(m:ℝ):=H
      _ ≤ (7:ℝ)^m*((ρ/s)^σ*(2*δ^(-η))^(m:ℝ)):=mul_le_mul_of_nonneg_left hPow (by positivity)
      _=(14:ℝ)^m*(ρ/s)^σ*δ^(-η*(m:ℝ)):=by rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le,Real.rpow_natCast,show (14:ℝ)=7*2 by norm_num,mul_pow];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hRs _)) (Real.rpow_nonneg hδ.le _)

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyGraph -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def referenceSlab {k m:ℕ}(Q:Finset (Param (k+m)))(θ0:Param (k*m))(Δ:ℝ)(u:Actual.Lattice k):Finset (Param (k+m)):=
  Q.filter fun p=> gridIndex Δ (coordinateProjection θ0 p)=u
lemma referenceSlab_mem {k m:ℕ}{Q:Finset (Param (k+m))}{θ0:Param (k*m)}{Δ:ℝ}{u:Actual.Lattice k}{p:Param (k+m)}:
    p∈referenceSlab Q θ0 Δ u↔p∈Q∧gridIndex Δ (coordinateProjection θ0 p)=u:=Finset.mem_filter

def normalizedX {k:ℕ}(δ Δ:ℝ)(u v:Actual.Lattice k):Param k:=Δ⁻¹ • (gridCenter δ v-gridCenter Δ u)
def stickyXSet {k m:ℕ}(Q0:Finset (Param (k+m)))(θ0:Param (k*m))(δ Δ:ℝ)(u:Actual.Lattice k):Finset (Param k):=
  (referenceSlab Q0 θ0 Δ u).image (fun p=> normalizedX δ Δ u (gridIndex δ (coordinateProjection θ0 p)))
def stickyYSet {k m:ℕ}(H:Finset (Actual.Lattice k×Actual.Lattice m))(s:ℝ)(u:Actual.Lattice k):Finset (Param m):=
  ((H.filter fun v=> v.1=u).image Prod.snd).image (gridCenter s)
def stickyGraphPoint {k m:ℕ}(θ0:Param (k*m))(δ Δ s:ℝ)(u:Actual.Lattice k)(p:Param (k+m)):Param k×Param m:=
  (normalizedX δ Δ u (gridIndex δ (coordinateProjection θ0 p)),snap s (rightCoord p:Param m))
def stickyGraph {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(θ0:Param (k*m))(δ Δ s:ℝ)(H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):Finset (Param k×Param m):=
  (selectedHeavySlab Q0 Q θ0 Δ s H u).image (stickyGraphPoint θ0 δ Δ s u)

lemma normalizedX_injective {k:ℕ}{δ Δ:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(u:Actual.Lattice k):
    Function.Injective (normalizedX δ Δ u):=by
  intro x y h
  unfold normalizedX at h
  have H:=congrArg (fun z:Param k=> Δ • z) h
  simp only [smul_smul,mul_inv_cancel₀ hΔ.ne',one_smul,sub_left_inj] at H
  exact gridCenter_injective hδ H

lemma stickyX_card {k m:ℕ}(Q0:Finset (Param (k+m)))(θ0:Param (k*m)){δ Δ:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(u:Actual.Lattice k):
    (stickyXSet Q0 θ0 δ Δ u).card=projectionCoverCount δ ((referenceSlab Q0 θ0 Δ u).image (coordinateProjection θ0)):=by
  rw [projection_cover_code]
  unfold stickyXSet
  change ((referenceSlab Q0 θ0 Δ u).image (normalizedX δ Δ u ∘ (fun p=>gridIndex δ (coordinateProjection θ0 p)))).card=_
  rw [←Finset.image_image]
  exact Finset.card_image_of_injective _ (normalizedX_injective hδ hΔ u)

lemma stickyY_grid {k m:ℕ}(H:Finset (Actual.Lattice k×Actual.Lattice m))(s:ℝ)(u:Actual.Lattice k):
    GridPoints s (stickyYSet H s u):=by
  intro y hy
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
  exact ⟨v,rfl⟩

lemma normalizedX_grid {k j n:ℕ}(hn:n ≤ j)(u v:Actual.Lattice k):
    ∃q:Actual.Lattice k,normalizedX (dyScale j) (dyScale n) u v=gridCenter (dyScale (j-n)) q:=by
  let s:=dyScale (j-n)
  let Δ:=dyScale n
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos (j-n)
  have hδ:dyScale j=Δ*s:=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
  refine ⟨fun i=> v i-(2:ℤ)^(j-n)*u i,?_⟩
  ext i
  unfold normalizedX
  change Δ⁻¹*((v i:ℝ)*dyScale j-(u i:ℝ)*Δ)=((v i-(2:ℤ)^(j-n)*u i:ℤ):ℝ)*s
  rw [hδ]
  push_cast
  have H:(2:ℝ)^(j-n)*s=1:=dyScale_pow_two_cancel _
  calc
    _=(v i:ℝ)*s-u i:=by field_simp [show Δ≠0 from hΔ.ne'] <;> ring
    _=_:=by rw [sub_mul,mul_comm ((2:ℝ)^(j-n)) (u i:ℝ),mul_assoc,H,mul_one]

lemma stickyX_grid {k m j n:ℕ}(hn:n ≤ j)(Q0:Finset (Param (k+m)))(θ0:Param (k*m))(u:Actual.Lattice k):
    GridPoints (dyScale (j-n)) (stickyXSet Q0 θ0 (dyScale j) (dyScale n) u):=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  exact normalizedX_grid hn _ _

lemma stickyX_box {k m j n:ℕ}(hn:n ≤ j)(Q0:Finset (Param (k+m)))(θ0:Param (k*m))(u:Actual.Lattice k):
    ∀x∈stickyXSet Q0 θ0 (dyScale j) (dyScale n) u,x∈unitCube k:=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  have hpU:= (referenceSlab_mem.mp hp).2
  have hSnap:gridIndex (dyScale n) (snap (dyScale j) (coordinateProjection θ0 p))=u:=
    (snap_coarse_index hn _).trans hpU
  have hC: snap (dyScale j) (coordinateProjection θ0 p)∈gridCell (dyScale n) u:=(gridCell_iff (dyScale_pos n) _ _).mpr hSnap
  intro i
  let Δ:=dyScale n
  let q:=snap (dyScale j) (coordinateProjection θ0 p)
  have hD:=dyScale_pos n
  have hlo: (u i:ℝ)*Δ ≤ q i:=(hC i).1
  have hhi:q i < ((u i:ℝ)+1)*Δ:=(hC i).2
  change 0 ≤ Δ⁻¹*(q i-(u i:ℝ)*Δ)∧Δ⁻¹*(q i-(u i:ℝ)*Δ) ≤ 1
  rw [←div_eq_inv_mul]
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) hD.le,(div_le_iff₀ hD).mpr ?_⟩
  linarith [hhi]

lemma stickyY_witness {k m:ℕ}(Q0:Finset (Param (k+m)))(θ0:Param (k*m))(Δ s:ℝ)(u:Actual.Lattice k)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(hH:H⊆Q0.image (rectCode θ0 Δ s)):
    ∀y∈stickyYSet H s u,∃p∈Q0,snap s (rightCoord p:Param m)=y∧gridIndex Δ (coordinateProjection θ0 p)=u:=by
  intro y hy
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨hw,hwU⟩:=Finset.mem_filter.mp hw
  obtain ⟨p,hp,hCode⟩:=Finset.mem_image.mp (hH hw)
  refine ⟨p,hp,?_,?_⟩
  · change gridCenter s (gridIndex s (rightCoord p:Param m))=gridCenter s w.2
    exact congrArg (gridCenter s) (congrArg Prod.snd hCode)
  · exact (congrArg Prod.fst hCode).trans hwU

lemma stickyY_box {k m:ℕ}(Q0:Finset (Param (k+m)))(hQ:∀p∈Q0,p∈unitCube (k+m))(θ0:Param (k*m))(Δ s:ℝ)(hs:0 < s)
    (u:Actual.Lattice k)(H:Finset (Actual.Lattice k×Actual.Lattice m))(hH:H⊆Q0.image (rectCode θ0 Δ s)):
    ∀y∈stickyYSet H s u,y∈unitCube m:=by
  intro y hy
  obtain ⟨p,hp,hE,_⟩:=stickyY_witness Q0 θ0 Δ s u H hH y hy
  rw [←hE]
  exact snap_unit hs (fun i=> hQ p hp (Fin.natAdd k i))

lemma graph_subset_product {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(θ0:Param (k*m))(δ Δ s:ℝ)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):
    stickyGraph Q0 Q θ0 δ Δ s H u⊆stickyXSet Q0 θ0 δ Δ u×ˢstickyYSet H s u:=by
  intro v hv
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨hp,hH,hU⟩:=selectedHeavySlab_mem.mp hp
  refine Finset.mem_product.mpr ⟨?_,?_⟩
  · exact Finset.mem_image.mpr ⟨p,referenceSlab_mem.mpr ⟨(Finset.mem_inter.mp hp).1,hU⟩,rfl⟩
  · refine Finset.mem_image.mpr ⟨gridIndex s (rightCoord p:Param m),?_,rfl⟩
    exact Finset.mem_image.mpr ⟨rectCode θ0 Δ s p,Finset.mem_filter.mpr ⟨hH,hU⟩,rfl⟩

lemma graph_mass_lower {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)(θ0:Param (k*m)){δ Δ s:ℝ}
    (hδ:0 < δ)(hΔ:0 < Δ)(hs:0 < s)(H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k)(B:ℝ)
    (hμ:∀p∈Q0,0 ≤ μ p)(hB:∀v:Actual.Lattice k×Actual.Lattice m,finiteMass (rectCell Q0 θ0 δ s v) μ ≤ B):
    finiteMass (selectedHeavySlab Q0 Q θ0 Δ s H u) μ ≤ B*((stickyGraph Q0 Q θ0 δ Δ s H u).card:ℝ):=by
  let W:=selectedHeavySlab Q0 Q θ0 Δ s H u
  let f:=rectCode θ0 δ s
  let F:=W.image f
  have hEq:finiteMass W μ=∑v∈F,finiteMass (W.filter fun p=> f p=v) μ:=
    (Finset.sum_fiberwise_of_maps_to (fun p hp=> Finset.mem_image_of_mem _ hp) μ).symm
  have hBound:∀v∈F,finiteMass (W.filter fun p=> f p=v) μ ≤ B:=by
    intro v hv
    have hSub:W.filter (fun p=> f p=v)⊆rectCell Q0 θ0 δ s v:=by
      intro p hp
      obtain ⟨hp,hcode⟩:=Finset.mem_filter.mp hp
      exact rectCell_mem.mpr ⟨(Finset.mem_inter.mp (selectedHeavySlab_mem.mp hp).1).1,hcode⟩
    exact (finiteMass_mono hSub (fun p hp=> hμ p (rectCell_mem.mp hp).1)).trans (hB v)
  let g:=fun v:Actual.Lattice k×Actual.Lattice m=> (normalizedX δ Δ u v.1,gridCenter s v.2)
  have hInj:Function.Injective g:=by
    intro v v' he
    exact Prod.ext (normalizedX_injective hδ hΔ u (congrArg Prod.fst he)) (gridCenter_injective hs (congrArg Prod.snd he))
  have hG:F.image g=stickyGraph Q0 Q θ0 δ Δ s H u:=by
    unfold F stickyGraph
    rw [Finset.image_image]
    rfl
  have hCard:(stickyGraph Q0 Q θ0 δ Δ s H u).card=F.card:=by rw [←hG,Finset.card_image_of_injective _ hInj]
  rw [hCard]
  calc
    _=∑v∈F,finiteMass (W.filter fun p=> f p=v) μ:=hEq
    _ ≤ ∑_v∈F,B:=Finset.sum_le_sum hBound
    _=_:=by simp;ring

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyGraphProjection -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def relativeDirection {k m:ℕ}(Δ:ℝ)(θ0 θ:Param (k*m)):Param (k*m):=
  affineGridMap Δ⁻¹ (-Δ⁻¹ • θ0) θ
def normalizedProjection {k:ℕ}(Δ:ℝ)(u:Actual.Lattice k)(x:Param k):Param k:=
  affineGridMap Δ⁻¹ (-Δ⁻¹ • gridCenter Δ u) x

lemma normalizedProjection_sub {k:ℕ}(Δ:ℝ)(u:Actual.Lattice k)(x:Param k):
    normalizedProjection Δ u x=Δ⁻¹ • (x-gridCenter Δ u):=by
  unfold normalizedProjection affineGridMap
  rw [smul_sub,sub_eq_add_neg,neg_smul]

lemma relative_projection_identity {k m:ℕ}(Δ:ℝ)(u:Actual.Lattice k)(θ0 θ:Param (k*m))(p:Param (k+m)):
    normalizedProjection Δ u (coordinateProjection θ p)=normalizedProjection Δ u (coordinateProjection θ0 p)+
      slopeApply (relativeDirection Δ θ0 θ) (rightCoord p:Param m):=by
  ext i
  unfold normalizedProjection relativeDirection affineGridMap coordinateProjection slopeApply rightCoord paramEntry
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have H:(∑j:Fin m,(Δ⁻¹*θ (finProdFinEquiv (i,j))+-Δ⁻¹*θ0 (finProdFinEquiv (i,j)))*p (Fin.natAdd k j))=
      Δ⁻¹*((∑j:Fin m,θ (finProdFinEquiv (i,j))*p (Fin.natAdd k j))-(∑j:Fin m,θ0 (finProdFinEquiv (i,j))*p (Fin.natAdd k j))):=by
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H]
  ring

lemma graph_point_projection_near {k m:ℕ}{δ Δ s:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(hE:Δ⁻¹*δ=s)(hs:0 < s)
    (u:Actual.Lattice k)(θ0 θ:Param (k*m))(hθ:∀i,|relativeDirection Δ θ0 θ i| ≤ 1)(p:Param (k+m)):
    dist ((stickyGraphPoint θ0 δ Δ s u p).1+slopeApply (relativeDirection Δ θ0 θ) (stickyGraphPoint θ0 δ Δ s u p).2)
      (normalizedProjection Δ u (coordinateProjection θ p)) ≤ ((m:ℝ)+1)*s:=by
  let φ:=relativeDirection Δ θ0 θ
  let x:=coordinateProjection θ0 p
  let y:Param m:=rightCoord p
  let x':=normalizedX δ Δ u (gridIndex δ x)
  let y':=snap s y
  have hx':x'=normalizedProjection Δ u (snap δ x):=by unfold x' normalizedX snap;rw [normalizedProjection_sub]
  have hX:dist x' (normalizedProjection Δ u x) ≤ s:=by
    rw [hx']
    unfold normalizedProjection
    rw [affineGridMap_dist (inv_pos.mpr hΔ)]
    rw [←hE]
    exact mul_le_mul_of_nonneg_left (by rw [dist_comm];exact snap_dist hδ _) (inv_nonneg.mpr hΔ.le)
  have hY:dist (slopeApply φ y':Param k) (slopeApply φ y) ≤ (m:ℝ)*s:=
    (signed_slope_dist φ hθ y' y).trans (mul_le_mul_of_nonneg_left (by unfold y';rw [dist_comm];exact snap_dist hs _) (by positivity))
  change dist (x'+slopeApply φ y') (normalizedProjection Δ u (coordinateProjection θ p)) ≤ _
  rw [relative_projection_identity]
  exact (dist_add_add_le _ _ _ _).trans ((add_le_add hX hY).trans_eq (by ring))

/-- Actual graph projections after shear, coarse slab normalization,
and dyadic rounding. Every graph point is paid to its PREIMAGE
direction projection cell; explicit finite neighbor expansion. -/
theorem sticky_graph_projection_count {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(θ0 θ:Param (k*m))
    {δ Δ s:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(hs:0 < s)(hE:Δ⁻¹*δ=s)(hθ:∀i,|relativeDirection Δ θ0 θ i| ≤ 1)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):
    projectionCoverCount s ((stickyGraph Q0 Q θ0 δ Δ s H u).image (fun z=> z.1+slopeApply (relativeDirection Δ θ0 θ) z.2)) ≤ 
      (2*m+7)^k*(projectionCoverCount δ ((referenceSlab Q θ0 Δ u).image (coordinateProjection θ))):=by
  let φ:=relativeDirection Δ θ0 θ
  let W:=referenceSlab Q θ0 Δ u
  let U:=W.image (fun p=> gridIndex δ (coordinateProjection θ p))
  let V:=U.image (fun v=> gridIndex s (normalizedProjection Δ u (gridCenter δ v)))
  let K:ℤ:=(m:ℤ)+3
  let G:=stickyGraph Q0 Q θ0 δ Δ s H u
  let f:=fun z:Param k×Param m=> z.1+slopeApply φ z.2
  have hSub:(G.image f).image (gridIndex s)⊆gridExpand K V:=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    have hW:p∈W:=referenceSlab_mem.mpr ⟨(Finset.mem_inter.mp (selectedHeavySlab_mem.mp hp).1).2,(selectedHeavySlab_mem.mp hp).2.2⟩
    let v:=gridIndex δ (coordinateProjection θ p)
    let c:=normalizedProjection Δ u (gridCenter δ v)
    have hNear:=graph_point_projection_near hδ hΔ hE hs u θ0 θ hθ p
    have hR:dist (normalizedProjection Δ u (coordinateProjection θ p)) c ≤ s:=by
      unfold c normalizedProjection
      rw [affineGridMap_dist (inv_pos.mpr hΔ)]
      rw [←hE]
      exact mul_le_mul_of_nonneg_left (grid_dist_center hδ ((gridCell_iff hδ _ _).mpr rfl)) (inv_nonneg.mpr hΔ.le)
    have H2:=dist_triangle (f (stickyGraphPoint θ0 δ Δ s u p)) (normalizedProjection Δ u (coordinateProjection θ p)) c
    have hD:dist (f (stickyGraphPoint θ0 δ Δ s u p)) c ≤ ((m+2:ℕ):ℝ)*s:=by
      change dist (f (stickyGraphPoint θ0 δ Δ s u p)) (normalizedProjection Δ u (coordinateProjection θ p)) ≤ ((m:ℝ)+1)*s at hNear
      push_cast
      linarith only [H2,hNear,hR]
    refine Finset.mem_biUnion.mpr ⟨gridIndex s c,Finset.mem_image.mpr ⟨v,Finset.mem_image_of_mem _ hW,rfl⟩,?_⟩
    exact gridNeighbors_mem (fun i=> by unfold K;have H:=gridIndex_near hs _ _ (m+2) hD i;omega)
  have hCard:=Finset.card_le_card hSub
  have hExp:=gridExpand_card (show 0 ≤ K by unfold K;positivity) V
  have hEq:(2*K+1).toNat=2*m+7:=by unfold K;omega
  rw [hEq] at hExp
  rw [projection_cover_code]
  change ((G.image f).image (gridIndex s)).card≤_
  exact hCard.trans (hExp.trans ((Nat.mul_le_mul_right _ (Finset.card_image_le : V.card ≤ U.card)).trans_eq (mul_comm _ _)))

end
end R339.CSWZ

end

/-! ## R339.CSWZStickySlabBudget -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 1200000

lemma ref_slab_proj_diameter {k m:ℕ}(P Q:Finset (Param (k+m)))(hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q⊆P)
    (θ0 θ:Param (k*m)){Δ:ℝ}(hΔ:0 < Δ)(hθ:∀i,|relativeDirection Δ θ0 θ i| ≤ 1)(u:Actual.Lattice k)
    {p q:Param (k+m)}(hp:p∈referenceSlab Q θ0 Δ u)(hq:q∈referenceSlab Q θ0 Δ u):
    dist (coordinateProjection θ p) (coordinateProjection θ q) ≤ ((m:ℝ)+1)*Δ:=by
  have h1:=same_gridIndex_dist_sharp hΔ ((referenceSlab_mem.mp hp).2.trans (referenceSlab_mem.mp hq).2.symm)
  have h2:=unit_right_dist hBox (hQ (referenceSlab_mem.mp hp).1) (hQ (referenceSlab_mem.mp hq).1)
  have h3:dist (normalizedProjection Δ u (coordinateProjection θ0 p)) (normalizedProjection Δ u (coordinateProjection θ0 q)) ≤ 1:=by
    unfold normalizedProjection
    rw [affineGridMap_dist (inv_pos.mpr hΔ)]
    simpa only [inv_mul_cancel₀ hΔ.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hΔ.le)
  have h4:dist (slopeApply (relativeDirection Δ θ0 θ) (rightCoord p:Param m):Param k) (slopeApply (relativeDirection Δ θ0 θ) (rightCoord q:Param m)) ≤ (m:ℝ):=
    (signed_slope_dist _ hθ _ _).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have H:dist (normalizedProjection Δ u (coordinateProjection θ p)) (normalizedProjection Δ u (coordinateProjection θ q)) ≤ (m:ℝ)+1:=by
    rw [relative_projection_identity Δ u θ0 θ p,relative_projection_identity Δ u θ0 θ q]
    exact (dist_add_add_le _ _ _ _).trans ((add_le_add h3 h4).trans_eq (add_comm _ _))
  unfold normalizedProjection at H
  rw [affineGridMap_dist (inv_pos.mpr hΔ)] at H
  apply (div_le_iff₀ hΔ).mp
  simpa [div_eq_inv_mul,mul_comm] using H

theorem reference_slab_projection_budget {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (θ0 θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {δ Δ r C t M L:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(hr:2*δ ≤ r)(hrW:4*((m:ℝ)+1)*Δ ≤ r)(hC:0 ≤ C)(hL:0 ≤ L)
    (hReg:FiniteStickyRegular P μ δ t C)(hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q⊆P)
    (hHigh:∀p∈Q,M ≤ fiberCount P θ p δ 1)(hLow:∀p∈Q,(fiberCount P θ p r 1:ℝ) ≤ L)
    (hRel':∀i,|relativeDirection Δ θ0 θ i| ≤ 1)(u:Actual.Lattice k):
    M*(projectionCoverCount δ ((referenceSlab Q θ0 Δ u).image (coordinateProjection θ)):ℝ) ≤ 
      ((2*m+7:ℕ):ℝ)^k*((4*m+11:ℕ):ℝ)^(k+m)*5^k*L*C*(r/δ)^t:=by
  let S:=referenceSlab Q θ0 Δ u
  have hS:S⊆Q:=Finset.filter_subset _ _
  by_cases hSN:S.Nonempty
  · obtain ⟨p0,hp0⟩:=hSN
    refine high_low_sparse_slab P S μ θ hθ hδ hr hC hL hReg hBox (hS.trans hQ) (coordinateProjection θ p0) ?_ ?_ ?_
    · intro p hp
      exact (ref_slab_proj_diameter P Q hBox hQ θ0 θ hΔ hRel' u hp hp0).trans (by linarith only [hrW])
    · exact fun p hp=> hHigh p (hS hp)
    · exact fun p hp=> hLow p (hS hp)
  · change M*(projectionCoverCount δ (S.image _):ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hSN]
    simp [projectionCoverCount]
    have hr0:0 < r:=by linarith
    positivity

lemma heavy_Y_card_partition {k m:ℕ}(H:Finset (Actual.Lattice k×Actual.Lattice m))(s:ℝ)(hs:0 < s)(u:Actual.Lattice k):
    (H.filter (fun v=> v.1=u)).card=(stickyYSet H s u).card:=by
  unfold stickyYSet
  rw [Finset.card_image_of_injective _ (gridCenter_injective hs)]
  rw [Finset.card_image_of_injOn]
  intro v hv v' hv' he
  exact Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hv').2.symm) he

lemma heavy_slab_mass_bound {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hμ:∀p∈Q0,0 ≤ μ p)(θ0:Param (k*m))(Δ s:ℝ)(hs:0 < s)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k)(B:ℝ)
    (hB:∀v:Actual.Lattice k×Actual.Lattice m,finiteMass (rectCell Q0 θ0 Δ s v) μ ≤ B):
    finiteMass (selectedHeavySlab Q0 Q θ0 Δ s H u) μ ≤ B*((stickyYSet H s u).card:ℝ):=by
  rw [←heavy_Y_card_partition H s hs u,selectedHeavySlab_mass_partition]
  calc
    _ ≤ ∑_v∈H.filter (fun v=> v.1=u),B:=Finset.sum_le_sum fun v hv=> 
      (finiteMass_mono (fun p hp=> rectCell_mem.mpr ⟨(Finset.mem_inter.mp (rectCell_mem.mp hp).1).1,(rectCell_mem.mp hp).2⟩)
        (fun p hp=> hμ p (rectCell_mem.mp hp).1)).trans (hB v)
    _=_:=by simp;ring

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyABCReceiver -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def WeightedABCAt (k m l:ℕ)(α β γ χ:ℝ):Prop:=
  ∀ (A:Finset (Param k)),A.Nonempty → GridPoints (dyScale l) A →
  (∀x∈A,∀i,|x i| ≤ 1) → (A.card:ℝ) ≤ (dyScale l)^(-α) →
  ∀ (Y:Finset (Param m)),Y.Nonempty → GridPoints (dyScale l) Y →
  (∀x∈Y,∀i,|x i| ≤ 1) → DiscreteFrostman Y (dyScale l) β ((dyScale l)^(-χ)) →
  ∀ {I:Type} [DecidableEq I] (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I),
  F.Nonempty → ∀w:I→ℝ,(∀i∈F,0 ≤ w i) → (∑i∈F,w i=1) → (∀i∈F,∀a,|center i a| ≤ 1) →
  (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale l) →
  WeightedIndexedLiteralSpread l cells F w γ ((dyScale l)^(-χ)) →
  ∃i∈F,∀G⊆A×ˢY,(dyScale l)^χ*(A.card:ℝ)*Y.card ≤ G.card →
    (dyScale l)^(-χ)*(A.card:ℝ) ≤ (projectionCoverCount (dyScale l) (G.image (fun p=> p.1+slopeApply (center i) p.2)):ℝ)

theorem weighted_ABC_at_exists {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E]
    [BorelSpace E][SecondCountableTopology E][CompleteSpace E][FiniteDimensional ℝ E]
    {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α β γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hβ:0 < β)(hβm:β ≤ m)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀j ≥ J,WeightedABCAt k m j α β γ χ:=
  actual_weighted_indexed_ABC hd hk hm frame α β γ hα hαk hβ hβm hγ hγ1

/-- Actual heavy-rectangle to arbitrary-G contradiction.
The hypotheses here are the explicit scalar packing budgets:
all are supplied in the actual sticky self-improvement proof.
Every set, weight, graph, grid, normalization, and selection is
constructed from the original finite supports. -/
theorem sticky_ABC_from_budgets {I:Type}{k m j n:ℕ}(hn:n ≤ j)
    (P0:Finset (Param (k+m)))(μ:Param (k+m)→ℝ)(hμ:∀p∈P0,0 ≤ μ p)(hBox:∀p∈P0,p∈unitCube (k+m))
    (F:Finset I)(w:I→ℝ)(hW:∀i∈F,0 ≤ w i)(hMass:∑i∈F,w i=1)(Q:I→Finset (Param (k+m)))
    (θ0:Param (k*m))(center:I→Param (k*m))(cells:I→Set (Param (k*m)))
    (hCenter:∀i∈F,∀a,|relativeDirection (dyScale n) θ0 (center i) a| ≤ 1)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (relativeDirection (dyScale n) θ0 (center i)) ≤ dyScale (j-n))
    (α β γ χ D c N U Bmicro Bcoarse Amax Ymax Ynum:ℝ)
    (hc:0 < c)(hN:0 < N)(hU:0 < U)(hBm:0 < Bmicro)(hBc:0 < Bcoarse)(hYm:0 < Ymax)(hD:0 ≤ D)
    (hSpread:WeightedIndexedLiteralSpread (j-n) cells F w γ D)
    (hABC:WeightedABCAt k m (j-n) α β γ χ)
    (hInter:∀i∈F,c ≤ finiteMass (P0∩Q i) μ)
    (hRectN:((P0.image (rectCode θ0 (dyScale n) (dyScale (j-n)))).card:ℝ) ≤ N)
    (hGlobal:(projectionCoverCount (dyScale j) (P0.image (coordinateProjection θ0)):ℝ) ≤ U)
    (hMicro:∀v,finiteMass (rectCell P0 θ0 (dyScale j) (dyScale (j-n)) v) μ ≤ Bmicro)
    (hCoarse:∀v,finiteMass (rectCell P0 θ0 (dyScale n) (dyScale (j-n)) v) μ ≤ Bcoarse)
    (hAmax:∀u,(projectionCoverCount (dyScale j) ((referenceSlab P0 θ0 (dyScale n) u).image (coordinateProjection θ0)):ℝ) ≤ Amax)
    (hDirAmax:∀i∈F,∀u,(projectionCoverCount (dyScale j) ((referenceSlab (Q i) θ0 (dyScale n) u).image (coordinateProjection (center i))):ℝ) ≤ Amax)
    (hYmax:∀u,∀H⊆P0.image (rectCode θ0 (dyScale n) (dyScale (j-n))),(stickyYSet H (dyScale (j-n)) u).card ≤ Ymax)
    (hYnum:∀u,∀H⊆P0.image (rectCode θ0 (dyScale n) (dyScale (j-n))),∀x r,dyScale (j-n) ≤ r →
      (((stickyYSet H (dyScale (j-n)) u).filter fun y=> y∈ball x r).card:ℝ) ≤ Ynum*r^β)
    (hAsize:Amax ≤ (dyScale (j-n))^(-α))
    (hYfrost:Ynum ≤ (dyScale (j-n))^(-χ)*(c^2/(4*N*U*Bmicro)/(2*Bcoarse)))
    (hDir:D*(2*Ymax*Bcoarse)/(c^2/(4*N*U*Bmicro)) ≤ (dyScale (j-n))^(-χ))
    (hGsize:(dyScale (j-n))^χ*Amax*Ymax ≤ c^2/(4*N*U*Bmicro)/(2*Bmicro))
    (hGproj:((2*m+7:ℕ):ℝ)^k*Amax < (dyScale (j-n))^(-χ)*(c^2/(4*N*U*Bmicro)/(2*Bmicro)/Ymax)):
    False:=by
  classical
  let δ:=dyScale j
  let Δ:=dyScale n
  let s:=dyScale (j-n)
  let h:=c/(2*N)
  let g:=c^2/(4*N*U*Bmicro)
  let H:=stickyHeavyRects F w μ P0 Q θ0 Δ s h
  have hδ:=dyScale_pos j
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos (j-n)
  have hg:0 < g:=by unfold g;positivity
  have hh:0 < h:=by unfold h;positivity
  have hδE:Δ⁻¹*δ=s:=by
    change (dyScale n)⁻¹*dyScale j=_
    conv_lhs=> rw [show j=n+(j-n) by omega,dyScale_mul]
    rw [←mul_assoc,inv_mul_cancel₀ (dyScale_pos n).ne',one_mul]
  have hHsub:H⊆P0.image (rectCode θ0 Δ s):=Finset.filter_subset _ _
  have hInterAvg:c ≤ ∑i∈F,w i*finiteMass (P0∩Q i) μ:=by
    calc
      _=(∑i∈F,w i)*c:=by rw [hMass,one_mul]
      _=∑i∈F,w i*c:=Finset.sum_mul _ _ _
      _ ≤ _:=Finset.sum_le_sum fun i hi=> mul_le_mul_of_nonneg_left (hInter i hi) (hW i hi)
  have hLight:((P0.image (rectCode θ0 Δ s)).card:ℝ)*h ≤ c/2:=by
    refine (mul_le_mul_of_nonneg_right hRectN hh.le).trans_eq ?_
    unfold h
    field_simp [hN.ne']  <;>  ring
  have hHeavy:c/2 ≤ ∑v∈H,stickyRectAvg F w μ P0 Q θ0 Δ s v:=
    sticky_heavy_rect_mass F w μ P0 Q θ0 Δ s h c hInterAvg hLight hh.le
  have hLower:∀v∈H,h/Bmicro ≤ (projectionCoverCount δ ((rectCell P0 θ0 Δ s v).image (coordinateProjection θ0)):ℝ):=by
    intro v hv
    have H1:=heavy_rect_mass_reference F w hW hMass μ P0 Q hμ θ0 Δ s h v hv
    have H2:=rect_mass_le_micro_code P0 μ θ0 δ Δ s v Bmicro hμ hMicro
    apply (div_le_iff₀ hBm).mpr
    exact (H1.le.trans H2)
  have hSlabs:=sticky_heavy_slab_count P0 θ0 j n hn s H (h/Bmicro) hLower
  have hSlabBound:((H.image Prod.fst).card:ℝ) ≤ U*Bmicro/h:=by
    apply (le_div_iff₀ hh).mpr
    calc
      _=(h/Bmicro*((H.image Prod.fst).card:ℝ))*Bmicro:=by field_simp [hBm.ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_right (hSlabs.trans hGlobal) hBm.le
  obtain ⟨u,hu,hSlab0⟩:=sticky_select_heavy_slab F w μ P0 Q θ0 Δ s H (c/2) (U*Bmicro/h) (by linarith) (by positivity) hHeavy hSlabBound
  have hSlab:g ≤ ∑i∈F,w i*finiteMass (selectedHeavySlab P0 (Q i) θ0 Δ s H u) μ:=by
    convert hSlab0 using 1
    unfold g h
    field_simp [hN.ne',hU.ne',hBm.ne',hc.ne']  <;>  ring
  let A:=stickyXSet P0 θ0 δ Δ u
  let Y:=stickyYSet H s u
  let f:=fun i=> finiteMass (selectedHeavySlab P0 (Q i) θ0 Δ s H u) μ
  have hYcard:(Y.card:ℝ) ≤ Ymax:=hYmax u H hHsub
  have hAcard:(A.card:ℝ) ≤ Amax:=by unfold A;rw [stickyX_card P0 θ0 hδ hΔ u];exact hAmax u
  have hf:∀i∈F,f i ≤ Ymax*Bcoarse:=by
    intro i hi
    have H1:=heavy_slab_mass_bound P0 (Q i) μ hμ θ0 Δ s hs H u Bcoarse hCoarse
    exact H1.trans ((mul_le_mul_of_nonneg_left hYcard hBc.le).trans_eq (mul_comm _ _))
  let T:=F.filter fun i=> g/2 ≤ f i
  have hTM:g/(2*(Ymax*Bcoarse)) ≤ finiteMass T w:=
    weighted_popular_threshold F w f hW hMass g (Ymax*Bcoarse) hg (mul_pos hYm hBc) hSlab hf
  have hMassT:0 < finiteMass T w:=(by positivity:0 < g/(2*(Ymax*Bcoarse))).trans_le hTM
  have hTN:T.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    unfold finiteMass at hMassT
    rw [he,Finset.sum_empty] at hMassT
    exact hMassT.false
  have hTF:T⊆F:=Finset.filter_subset _ _
  let w1:=fun i=> w i/finiteMass T w
  have hw1:∀i∈T,0 ≤ w1 i:=fun i hi=> div_nonneg (hW i (hTF hi)) hMassT.le
  have hw1M:∑i∈T,w1 i=1:=by unfold w1;rw [←Finset.sum_div];exact div_self hMassT.ne'
  have hS1:D/finiteMass T w ≤ s^(-χ):=by
    calc
      _ ≤ D/(g/(2*(Ymax*Bcoarse))):=div_le_div_of_nonneg_left hD (by positivity) hTM
      _=D*(2*Ymax*Bcoarse)/g:=by rw [div_div_eq_mul_div];ring
      _ ≤ _:=hDir
  have hSp1:WeightedIndexedLiteralSpread (j-n) cells T w1 γ (s^(-χ)):=
    weightedIndexedSpread_mono_constant hS1 (weighted_indexed_restrict cells F T w γ D hTF hMassT hSpread)
  have hGsub:∀i∈T,stickyGraph P0 (Q i) θ0 δ Δ s H u⊆A×ˢY:=fun i hi=> graph_subset_product _ _ _ _ _ _ _ _
  have hGL:∀i∈T,g/(2*Bmicro) ≤ ((stickyGraph P0 (Q i) θ0 δ Δ s H u).card:ℝ):=by
    intro i hi
    have H1:=graph_mass_lower P0 (Q i) μ θ0 hδ hΔ hs H u Bmicro hμ hMicro
    apply (div_le_iff₀ (by positivity:0 < 2*Bmicro)).mpr
    have H2:g/2 ≤ f i:=(Finset.mem_filter.mp hi).2
    change f i ≤ _ at H1
    linarith only [H1,H2]
  have hYlower:g/(2*Bcoarse) ≤ (Y.card:ℝ):=by
    obtain ⟨i,hi⟩:=hTN
    have H1:=heavy_slab_mass_bound P0 (Q i) μ hμ θ0 Δ s hs H u Bcoarse hCoarse
    have H2:g/2 ≤ f i:=(Finset.mem_filter.mp hi).2
    change f i ≤ Bcoarse*Y.card at H1
    apply (div_le_iff₀ (by positivity:0 < 2*Bcoarse)).mpr
    linarith only [H1,H2]
  have hAlower:g/(2*Bmicro)/Ymax ≤ (A.card:ℝ):=by
    obtain ⟨i,hi⟩:=hTN
    have H1:((stickyGraph P0 (Q i) θ0 δ Δ s H u).card:ℝ) ≤ (A.card:ℝ)*(Y.card:ℝ):=by
      exact_mod_cast (Finset.card_le_card (hGsub i hi)).trans_eq (Finset.card_product _ _)
    apply (div_le_iff₀ hYm).mpr
    exact (hGL i hi).trans (H1.trans (mul_le_mul_of_nonneg_left hYcard (Nat.cast_nonneg _)))
  have hAN:A.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0 < g/(2*Bmicro)/Ymax by positivity).trans_le hAlower)
  have hYN:Y.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0 < g/(2*Bcoarse) by positivity).trans_le hYlower)
  have hYF:DiscreteFrostman Y s β (s^(-χ)):=by
    intro x r hr
    exact (hYnum u H hHsub x r hr).trans ((mul_le_mul_of_nonneg_right hYfrost (Real.rpow_nonneg (hs.trans_le hr).le _)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYlower (Real.rpow_nonneg hs.le _)) (Real.rpow_nonneg (hs.trans_le hr).le _)).trans_eq (by ring)))
  have hAb:∀x∈A,∀i,|x i| ≤ 1:=fun x hx i=> abs_le.mpr ⟨by linarith [(stickyX_box hn P0 θ0 u x hx i).1],(stickyX_box hn P0 θ0 u x hx i).2⟩
  have hYb:∀x∈Y,∀i,|x i| ≤ 1:=fun x hx i=> abs_le.mpr ⟨by linarith [(stickyY_box P0 hBox θ0 Δ s hs u H hHsub x hx i).1],(stickyY_box P0 hBox θ0 Δ s hs u H hHsub x hx i).2⟩
  obtain ⟨i,hi,hABCi⟩:=hABC A hAN (stickyX_grid hn P0 θ0 u) hAb (hAcard.trans hAsize) Y hYN (stickyY_grid H s u) hYb hYF (I:=I)
    (fun i=> relativeDirection Δ θ0 (center i)) cells T hTN w1 hw1 hw1M
    (fun i hi=> hCenter i (hTF hi)) (fun i hi=> hCell i (hTF hi)) hSp1
  let G:=stickyGraph P0 (Q i) θ0 δ Δ s H u
  have hGlarge:s^χ*(A.card:ℝ)*Y.card ≤ G.card:=
    (mul_le_mul (mul_le_mul_of_nonneg_left hAcard (Real.rpow_nonneg hs.le _)) hYcard (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hs.le _) ((Nat.cast_nonneg (α:=ℝ) A.card).trans hAcard))).trans
      (hGsize.trans (hGL i hi))
  have hLo:=hABCi G (hGsub i hi) hGlarge
  have hUp:=sticky_graph_projection_count P0 (Q i) θ0 (center i) hδ hΔ hs hδE (hCenter i (hTF hi)) H u
  have hUp0:(projectionCoverCount s (G.image (fun z=> z.1+slopeApply (relativeDirection Δ θ0 (center i)) z.2)):ℝ) ≤
    ((2*m+7:ℕ):ℝ)^k*(projectionCoverCount δ ((referenceSlab (Q i) θ0 Δ u).image (coordinateProjection (center i))):ℝ):=by exact_mod_cast hUp
  have hUp':=(hUp0.trans (mul_le_mul_of_nonneg_left (hDirAmax i (hTF hi) u) (by positivity)))
  exact not_le_of_gt (hGproj.trans_le ((mul_le_mul_of_nonneg_left hAlower (Real.rpow_nonneg hs.le _)).trans hLo)) hUp'

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyHalfScale -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

theorem weightedABC_mono_parameters {k m l:ℕ}{α αmax β βmin γ γmin χ:ℝ}(hα:α ≤ αmax)(hβ0:0 ≤ βmin)(hβ:βmin ≤ β)
    (hγ:γmin ≤ γ)(hχ:0 < χ)(H:WeightedABCAt k m l αmax βmin γmin χ):WeightedABCAt k m l α β γ χ:=by
  intro A hA hAg hAb hAc Y hY hYg hYb hYF I _ center cells F hF w hw hM hCenter hCell hS
  let δ:=dyScale l
  have hδ:=dyScale_pos l
  have hδ1:=dyScale_le_one l
  have hC:1 ≤ δ^(-χ):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -χ ≤ 0 by linarith)
  exact H A hA hAg hAb (hAc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hα]))) Y hY hYg hYb
    (discreteFrostman_mono_exp hδ hβ0 hβ hC hYF) center cells F hF w hw hM hCenter hCell
    (weighted_indexed_gamma_mono hγ (Real.rpow_nonneg hδ.le _) hS)

lemma sticky_half_scale (j:ℕ):
    let n:=j/2
    let l:=j-n
    n ≤ l∧l ≤ j∧l ≤ n+1∧dyScale j=dyScale n*dyScale l∧dyScale n ≤ 2*dyScale l∧
      dyScale l ≤ (dyScale j)^(1/2:ℝ)∧(dyScale j)^(1/2:ℝ) ≤ dyScale n∧
      dyScale n ≤ 2*(dyScale j)^(1/2:ℝ)∧(dyScale j)^(1/2:ℝ) ≤ 2*dyScale l:=by
  let n:=j/2
  let l:=j-n
  let δ:=dyScale j
  let Δ:=dyScale n
  let s:=dyScale l
  have hn:n ≤ l:=by unfold n l;omega
  have hl:l ≤ j:=by unfold l;omega
  have hnl:l ≤ n+1:=by unfold n l;omega
  have hδ:δ=Δ*s:=by unfold δ Δ s;rw [←dyScale_mul];congr 1;unfold n l;omega
  have hSD:s ≤ Δ:=dyScale_le _ _ hn
  have hDS:Δ ≤ 2*s:=by
    have H:=dyScale_le l (n+1) hnl
    rw [dyScale_succ] at H
    linarith only [H]
  have hS:=dyScale_pos l
  have hD:=dyScale_pos n
  have hδ0:=dyScale_pos j
  have hSqrt:δ^(1/2:ℝ)=Real.sqrt δ:=by rw [Real.sqrt_eq_rpow]
  have hS1:s ≤ Real.sqrt δ:=by
    apply (Real.le_sqrt hS.le hδ0.le).mpr
    change s^2≤δ
    rw [hδ]
    nlinarith only [mul_le_mul_of_nonneg_right hSD hS.le]
  have hD1:Real.sqrt δ ≤ Δ:=by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hD.le,?_⟩
    change δ≤Δ^2
    rw [hδ]
    nlinarith only [mul_le_mul_of_nonneg_left hSD hD.le]
  have hD2:Δ ≤ 2*Real.sqrt δ:=by linarith only [hDS,hS1]
  have hS2:Real.sqrt δ ≤ 2*s:=by linarith only [hD1,hDS]
  exact ⟨hn,hl,hnl,hδ,hDS,hSqrt.symm ▸ hS1,hSqrt.symm ▸ hD1,hSqrt.symm ▸ hD2,hSqrt.symm ▸ hS2⟩

lemma sticky_half_powers (j:ℕ){t:ℝ}(ht:0 ≤ t):
    let δ:=dyScale j
    let Δ:=dyScale (j/2)
    let s:=dyScale (j-j/2)
    s^(-t) ≤ (2:ℝ)^t*δ^(-t/2)∧Δ^t ≤ (2:ℝ)^t*δ^(t/2)∧Δ^(-t) ≤ δ^(-t/2):=by
  let δ:=dyScale j
  let Δ:=dyScale (j/2)
  let s:=dyScale (j-j/2)
  have hδ:=dyScale_pos j
  have hS:=dyScale_pos (j-j/2)
  have hD:=dyScale_pos (j/2)
  obtain ⟨hn,hl,hnl,hδE,hDS,hS1,hD1,hD2,hS2⟩:=sticky_half_scale j
  have hQ:(δ^(1/2:ℝ))/2 ≤ s:=by linarith only [hS2]
  have hQ0:0 < (δ^(1/2:ℝ))/2:=by positivity
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ ((δ^(1/2:ℝ))/2)^(-t):=Real.rpow_le_rpow_of_nonpos hQ0 hQ (neg_nonpos.mpr ht)
      _=(2:ℝ)^t*δ^(-t/2):=by
        rw [Real.div_rpow (Real.rpow_nonneg hδ.le _) (by norm_num),←Real.rpow_mul hδ.le,Real.rpow_neg (by norm_num:0 ≤ (2:ℝ))]
        rw [show (1/2:ℝ)*(-t)= -t/2 by ring,div_inv_eq_mul,mul_comm]
  · calc
      _ ≤ (2*(δ^(1/2:ℝ)))^t:=Real.rpow_le_rpow hD.le hD2 ht
      _=_:=by rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le,show (1/2:ℝ)*t=t/2 by ring]
  · calc
      _ ≤ (δ^(1/2:ℝ))^(-t):=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ _) hD1 (neg_nonpos.mpr ht)
      _=_:=by rw [←Real.rpow_mul hδ.le,show (1/2:ℝ)*(-t)= -t/2 by ring]

end
end R339.CSWZ

end
