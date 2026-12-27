module

public import R339.CSWZStickyHalfScale

/-! ## R339.CSWZStickyBudgetGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def stickyGlobalCoeff (k m:ℕ):ℝ:=((2*m+7:ℕ):ℝ)^k
def stickyMicroCoeff (k m:ℕ):ℝ:=((4*m+11:ℕ):ℝ)^(k+m)*5^k*stickyLocalC m
def stickyRectCoeff (k m:ℕ)(t:ℝ):ℝ:=((2*m+5:ℕ):ℝ)^k*2^t
def stickyCoarseCoeff (m:ℕ)(t:ℝ):ℝ:=((m:ℝ)+2)^t*2^t
def stickySlabCoeff (k m:ℕ)(t:ℝ):ℝ:=stickyGlobalCoeff k m*stickyMicroCoeff k m*(stickyWindowK m)^t*2^t
def stickyYmaxCoeff (m:ℕ):ℝ:=7^m*stickyLocalC m
def stickyYnumCoeff (m:ℕ):ℝ:=verticalFrostConstant m*2^m
def stickyGeoK (k m:ℕ)(t:ℝ):ℝ:=
  1+stickyGlobalCoeff k m+stickyMicroCoeff k m+stickyRectCoeff k m t+stickyCoarseCoeff m t+
    stickySlabCoeff k m t+stickyYmaxCoeff m+stickyYnumCoeff m

lemma sticky_coeff_nonneg (k m:ℕ)(t:ℝ):
    0 ≤ stickyGlobalCoeff k m∧0 ≤ stickyMicroCoeff k m∧0 ≤ stickyRectCoeff k m t∧0 ≤ stickyCoarseCoeff m t∧
    0 ≤ stickySlabCoeff k m t∧0 ≤ stickyYmaxCoeff m∧0 ≤ stickyYnumCoeff m:=by
  unfold stickyGlobalCoeff stickyMicroCoeff stickyRectCoeff stickyCoarseCoeff stickySlabCoeff stickyYmaxCoeff stickyYnumCoeff verticalFrostConstant stickyLocalC stickyWindowK stickyWindowL
  exact ⟨by positivity,by positivity,by positivity,by positivity,by unfold stickyGlobalCoeff stickyMicroCoeff stickyLocalC stickyWindowK stickyWindowL;positivity,by positivity,by positivity⟩

lemma stickyGeoK_bounds (k m:ℕ)(t:ℝ):
    let K:=stickyGeoK k m t
    1 ≤ K∧stickyGlobalCoeff k m ≤ K∧stickyMicroCoeff k m ≤ K∧stickyRectCoeff k m t ≤ K∧stickyCoarseCoeff m t ≤ K∧
      stickySlabCoeff k m t ≤ K∧stickyYmaxCoeff m ≤ K∧stickyYnumCoeff m ≤ K:=by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=sticky_coeff_nonneg k m t
  dsimp [stickyGeoK]
  exact ⟨by linarith only [h1,h2,h3,h4,h5,h6,h7],by linarith only [h1,h2,h3,h4,h5,h6,h7],
    by linarith only [h1,h2,h3,h4,h5,h6,h7],by linarith only [h1,h2,h3,h4,h5,h6,h7],
    by linarith only [h1,h2,h3,h4,h5,h6,h7],by linarith only [h1,h2,h3,h4,h5,h6,h7],
    by linarith only [h1,h2,h3,h4,h5,h6,h7],by linarith only [h1,h2,h3,h4,h5,h6,h7]⟩

lemma stickyWindowK_width (m:ℕ):4*((m:ℝ)+1) ≤ stickyWindowK m:=by
  have H:(m+1:ℕ) ≤ 2^(m+1):=Nat.le_of_lt (Nat.lt_pow_self (by norm_num:1 < (2:ℕ)))
  have H':(m:ℝ)+1 ≤ (2:ℝ)^(m+1):=by exact_mod_cast H
  unfold stickyWindowK stickyWindowL
  rw [show m+3=(m+1)+2 by omega,pow_add]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) m]

def GoodStickyFamily {k m:ℕ}(P Q:Finset (Param (k+m)))(θ:Param (k*m))(j:ℕ)(σ η ζ:ℝ):Prop:=
  ∀p∈Q,p∈P∧(dyScale j)^(ζ-σ) ≤ (fiberCount P θ p (dyScale j) 1:ℝ)∧p∉stickyLocalBad P θ j σ η

/-- Actual geometric packing bounds for the sticky self-improvement.
These discharge every geometric scalar condition in
sticky_ABC_from_budgets with one fixed-dimensional K. -/
theorem actual_sticky_geometry_budgets {I:Type*}{k m:ℕ}(j:ℕ)
    (b t σ η ζ:ℝ)(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)(hη:0 ≤ η)
    (hn:m+4 ≤ j/2)(hSmall:dyScale (j/2-(m+4)) ≤ (dyScale j)^η)
    (P P0:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hBox:∀p∈P,p∈unitCube (k+m))(hReg:FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)))
    (θ0:Param (k*m))(hθ0:∀a,|θ0 a| ≤ 1)(hGood0:GoodStickyFamily P P0 θ0 j σ η ζ)
    (F:Finset I)(Q:I → Finset (Param (k+m)))(center:I → Param (k*m))
    (hθ:∀i∈F,∀a,|center i a| ≤ 1)(hRel:∀i∈F,∀a,|relativeDirection (dyScale (j/2)) θ0 (center i) a| ≤ 1)
    (hGood:∀i∈F,GoodStickyFamily P (Q i) (center i) j σ η ζ):
    let δ:=dyScale j
    let Δ:=dyScale (j/2)
    let s:=dyScale (j-j/2)
    let K:=stickyGeoK k m t
    ((P0.image (rectCode θ0 Δ s)).card:ℝ) ≤ K*δ^(-t/2-b)∧
    (projectionCoverCount δ (P0.image (coordinateProjection θ0)):ℝ) ≤ K*δ^(σ-ζ-t-b)∧
    (∀v,finiteMass (rectCell P0 θ0 δ s v) μ ≤ K*δ^(t-σ/2-2*b))∧
    (∀v,finiteMass (rectCell P0 θ0 Δ s v) μ ≤ K*δ^(t/2-b))∧
    (∀u,(projectionCoverCount δ ((referenceSlab P0 θ0 Δ u).image (coordinateProjection θ0)):ℝ) ≤ K*δ^((σ-t)/2-ζ-b))∧
    (∀i∈F,∀u,(projectionCoverCount δ ((referenceSlab (Q i) θ0 Δ u).image (coordinateProjection (center i))):ℝ) ≤ K*δ^((σ-t)/2-ζ-b))∧
    (∀u,∀H⊆P0.image (rectCode θ0 Δ s),((stickyYSet H s u).card:ℝ) ≤ K*δ^(-σ/2))∧
    (∀u,∀H⊆P0.image (rectCode θ0 Δ s),∀x r,s ≤ r → (((stickyYSet H s u).filter fun y=> y∈ball x r).card:ℝ) ≤ 
      K*δ^(-σ/2-η*(m:ℝ))*r^σ):=by
  let δ:=dyScale j
  let n:=j/2
  let l:=j-n
  let Δ:=dyScale n
  let s:=dyScale l
  let K:=stickyGeoK k m t
  let C:=δ^(-b)
  let M:=δ^(ζ-σ)
  let K0:=stickyWindowK m
  let r0:=dyScale (n-(m+4))
  have hδ:=dyScale_pos j
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos l
  have hC:=Real.rpow_nonneg hδ.le (-b)
  have hM:=Real.rpow_pos_of_pos hδ (ζ-σ)
  have hL:=sticky_windowL_bound m
  have hK0:1 ≤ K0:=by unfold K0 stickyWindowK;linarith [Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨hnl,hlj,hln,hδE,hDs,hSqrtS,hSqrtD,hD2,hS2⟩:=sticky_half_scale j
  have hδs:=dyScale_le _ _ hlj
  have hδΔ:=dyScale_le _ _ (hnl.trans hlj)
  have hsΔ:=dyScale_le _ _ hnl
  have hΔη:Δ ≤ δ^η:= (dyScale_le _ _ (Nat.sub_le n (m+4))).trans hSmall
  have hr0:r0=K0*Δ:=by
    unfold r0 K0
    rw [sticky_windowK_pow]
    have H:dyScale n=dyScale (m+4)*dyScale (n-(m+4)):=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
    unfold Δ
    rw [H,←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]
  have hr0pos:=dyScale_pos (n-(m+4))
  have hrW:4*((m:ℝ)+1)*Δ ≤ r0:=by rw [hr0];exact mul_le_mul_of_nonneg_right (stickyWindowK_width m) hΔ.le
  have hr2:2*δ ≤ r0:=by
    have H:2*δ ≤ 2*Δ:=mul_le_mul_of_nonneg_left hδΔ (by norm_num)
    exact H.trans (by rw [hr0];exact mul_le_mul_of_nonneg_right (by linarith [stickyWindowK_width m,Nat.cast_nonneg (α:=ℝ) m]) hΔ.le)
  obtain ⟨hK,hKG,hKM,hKN,hKB,hKA,hKY,hKYF⟩:=stickyGeoK_bounds k m t
  obtain ⟨hsT,hDT,hDmT⟩:=sticky_half_powers j ht
  obtain ⟨hsσ,hDσ,hDmσ⟩:=sticky_half_powers j hσ
  have hRatio:δ/s=Δ:=by change dyScale j/dyScale (j-j/2)=dyScale (j/2);rw [hδE,mul_div_cancel_right₀ _ hs.ne']
  have hInvRat:s/δ=Δ⁻¹:=by change dyScale (j-j/2)/dyScale j=(dyScale (j/2))⁻¹;rw [hδE];field_simp [hs.ne',hΔ.ne'] <;> ring
    <;> rw [mul_inv_cancel₀ hs.ne',one_mul]
  have hP0:P0⊆P:=fun p hp=> (hGood0 p hp).1
  have hUnit0:∀p∈P0,p∈unitCube (k+m):=fun p hp=> hBox p (hP0 hp)
  have hCoverUnit:∀r:ℝ,δ ≤ r → r ≤ 1 → (projectionCoverCount r P:ℝ) ≤ C*(1/r)^t:=by
    intro r hr hr1
    have H:=hReg.2.2 0 r 1 hr hr1
    rwa [unit_closedPart_eq hBox] at H
  have hNcoarse:(projectionCoverCount s P0:ℝ) ≤ C*(1/s)^t:=
    (by exact_mod_cast coverCount_mono s hP0 : (projectionCoverCount s P0:ℝ) ≤ projectionCoverCount s P).trans (hCoverUnit s hδs (dyScale_le_one l))
  have h0:∀p∈P0,(fiberCount P θ0 p δ s:ℝ) ≤ stickyLocalC m*(s/δ)^σ:=by
    intro p hp
    exact low_local_of_good P θ0 p (hP0 hp) j j l η σ (hGood0 p hp).2.2 le_rfl hlj
      (by rw [hRatio];exact hΔη)
  have hSlab:∀Q':Finset (Param (k+m)),∀θ:Param (k*m),(∀a,|θ a| ≤ 1) → 
      (∀a,|relativeDirection Δ θ0 θ a| ≤ 1) → GoodStickyFamily P Q' θ j σ η ζ → 
      ∀u,(projectionCoverCount δ ((referenceSlab Q' θ0 Δ u).image (coordinateProjection θ)):ℝ) ≤ K*δ^((σ-t)/2-ζ-b):=by
    intro Q' θ hθ' hRel' hGood' u
    have hQ':Q'⊆P:=fun p hp=> (hGood' p hp).1
    have hLo:∀p∈Q',(fiberCount P θ p r0 1:ℝ) ≤ stickyLocalC m*(1/r0)^σ:=by
      intro p hp
      have H:=low_local_of_good P θ p (hQ' hp) j (n-(m+4)) 0 η σ (hGood' p hp).2.2 (by omega) (Nat.zero_le _)
        (by simpa [dyScale] using hSmall)
      simpa only [show dyScale 0=1 by norm_num [dyScale]] using H
    have H:=reference_slab_projection_budget P Q' μ θ0 θ hθ' hδ hΔ hr2 hrW hC (mul_nonneg (by unfold stickyLocalC stickyWindowK stickyWindowL;positivity) (Real.rpow_nonneg (one_div_nonneg.mpr hr0pos.le) _))
      hReg hBox hQ' (fun p hp=> (hGood' p hp).2.1) hLo hRel' u
    have hB:((1/r0)^σ)*(r0/δ)^t ≤ K0^t*2^t*δ^((t-σ)/2-t):=by
      have hRneg:r0^(-σ) ≤ Δ^(-σ):=Real.rpow_le_rpow_of_nonpos hΔ (by rw [hr0];simpa only [one_mul] using mul_le_mul_of_nonneg_right hK0 hΔ.le) (neg_nonpos.mpr hσ)
      have hRpow:r0^t=K0^t*Δ^t:=by rw [hr0,Real.mul_rpow (by linarith) hΔ.le]
      rw [one_div,Real.inv_rpow hr0pos.le,←Real.rpow_neg hr0pos.le,Real.div_rpow hr0pos.le hδ.le,hRpow]
      have H1:r0^(-σ)*Δ^t ≤ δ^(-σ/2)*(2^t*δ^(t/2)):=mul_le_mul (hRneg.trans hDmσ) hDT (Real.rpow_nonneg hΔ.le _) (Real.rpow_nonneg hδ.le _)
      calc
        _=K0^t*(r0^(-σ)*Δ^t)*(δ^t)⁻¹:=by ring
        _ ≤ K0^t*(δ^(-σ/2)*(2^t*δ^(t/2)))*(δ^t)⁻¹:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H1 (Real.rpow_nonneg (by linarith) _)) (inv_nonneg.mpr (Real.rpow_nonneg hδ.le _))
        _=_:=by rw [←Real.rpow_neg hδ.le,show K0^t*(δ^(-σ/2)*(2^t*δ^(t/2)))*δ^(-t)=K0^t*2^t*(δ^(-σ/2)*δ^(t/2)*δ^(-t)) by ring,←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;unfold δ;ring
    have H1:M*(projectionCoverCount δ ((referenceSlab Q' θ0 Δ u).image (coordinateProjection θ)):ℝ) ≤ stickySlabCoeff k m t*δ^((σ+t)/(-2)-b):=by
      refine H.trans ?_
      calc
        _=stickyGlobalCoeff k m*stickyMicroCoeff k m*C*((1/r0)^σ*(r0/δ)^t):=by unfold stickyGlobalCoeff stickyMicroCoeff;ring
        _ ≤ stickyGlobalCoeff k m*stickyMicroCoeff k m*C*(K0^t*2^t*δ^((t-σ)/2-t)):=mul_le_mul_of_nonneg_left hB (by unfold stickyGlobalCoeff stickyMicroCoeff stickyLocalC stickyWindowK stickyWindowL;positivity)
        _=_:=by
          unfold stickySlabCoeff C K0
          rw [show stickyGlobalCoeff k m*stickyMicroCoeff k m*δ^(-b)*(stickyWindowK m^t*2^t*δ^((t-σ)/2-t))=
            stickyGlobalCoeff k m*stickyMicroCoeff k m*stickyWindowK m^t*2^t*(δ^(-b)*δ^((t-σ)/2-t)) by ring]
          unfold δ
          rw [←Real.rpow_add hδ]
          congr 2 <;> ring
    apply (mul_le_mul_iff_right₀ hM).mp
    refine H1.trans ?_
    calc
      _ ≤ K*δ^((σ+t)/(-2)-b):=mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg hδ.le _)
      _=M*(K*δ^((σ-t)/2-ζ-b)):=by unfold M;rw [show δ^(ζ-σ)*(K*δ^((σ-t)/2-ζ-b))=K*(δ^(ζ-σ)*δ^((σ-t)/2-ζ-b)) by ring,←Real.rpow_add hδ];congr 2 <;> (try unfold δ) <;> ring
  refine ⟨?_,?_,?_,?_,?_,fun i hi=> hSlab (Q i) (center i) (hθ i hi) (hRel i hi) (hGood i hi),?_,?_⟩
  · have H:=rect_code_count P0 θ0 hθ0 hs hsΔ
    calc
      _ ≤ (projectionCoverCount s P0:ℝ)*((2*m+5:ℕ):ℝ)^k:=by exact_mod_cast H
      _ ≤ C*(1/s)^t*((2*m+5:ℕ):ℝ)^k:=mul_le_mul_of_nonneg_right hNcoarse (by positivity)
      _ ≤ C*((2:ℝ)^t*δ^(-t/2))*((2*m+5:ℕ):ℝ)^k:=by rw [one_div,Real.inv_rpow hs.le,←Real.rpow_neg hs.le];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsT hC) (by positivity)
      _=stickyRectCoeff k m t*δ^(-t/2-b):=by unfold stickyRectCoeff C;rw [show δ^(-b)*(2^t*δ^(-t/2))*((2*m+5:ℕ):ℝ)^k=(((2*m+5:ℕ):ℝ)^k*2^t)*(δ^(-b)*δ^(-t/2)) by ring,←Real.rpow_add hδ];congr 1;unfold δ;ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hδ.le _)
  · have H:=global_high_sparse_projection P P0 μ θ0 hθ0 hδ (dyScale_le_one j) hReg hBox (fun p hp=> (hGood0 p hp).2.1)
    apply (mul_le_mul_iff_right₀ hM).mp
    calc
      _ ≤ stickyGlobalCoeff k m*C*δ^(-t):=by rw [Real.rpow_neg hδ.le,←Real.inv_rpow hδ.le];exact H
      _ ≤ K*(δ^(-b)*δ^(-t)):=by unfold C;rw [mul_assoc];exact mul_le_mul_of_nonneg_right hKG (by positivity)
      _=M*(K*δ^(σ-ζ-t-b)):=by unfold M;rw [←Real.rpow_add hδ,show δ^(ζ-σ)*(K*δ^(σ-ζ-t-b))=K*(δ^(ζ-σ)*δ^(σ-ζ-t-b)) by ring,←Real.rpow_add hδ];congr 2 <;> (try unfold δ) <;> ring
  · intro v
    have H:=micro_cell_mass_bound P P0 μ θ0 hθ0 hδ hδs hC (mul_nonneg (by unfold stickyLocalC stickyWindowK stickyWindowL;positivity) (Real.rpow_nonneg (div_nonneg hs.le hδ.le) _)) hReg hP0 h0 v
    calc
      _ ≤ stickyMicroCoeff k m*(s/δ)^σ*C^2*δ^t:=by unfold stickyMicroCoeff;convert H using 1  <;>  ring
      _ ≤ stickyMicroCoeff k m*δ^(-σ/2)*C^2*δ^t:=by rw [hInvRat,Real.inv_rpow hΔ.le,←Real.rpow_neg hΔ.le];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDmσ (by unfold stickyMicroCoeff stickyLocalC stickyWindowK stickyWindowL;positivity)) (sq_nonneg _)) (Real.rpow_nonneg hδ.le _)
      _=stickyMicroCoeff k m*δ^(t-σ/2-2*b):=by unfold C;rw [←Real.rpow_mul_natCast hδ.le];push_cast;rw [show stickyMicroCoeff k m*δ^(-σ/2)*δ^(-b*2)*δ^t=stickyMicroCoeff k m*(δ^(-σ/2)*(δ^(-b*2)*δ^t)) by ring];unfold δ;rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 2 <;> ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg hδ.le _)
  · intro v
    have H:=rect_cell_mass_bound P P0 μ θ0 hθ0 hδ hδs hsΔ hC hReg hP0 v
    calc
      _ ≤ C*((m:ℝ)+2)^t*Δ^t:=by rw [Real.mul_rpow (by positivity) hΔ.le,←mul_assoc] at H;exact H
      _ ≤ C*((m:ℝ)+2)^t*(2^t*δ^(t/2)):=mul_le_mul_of_nonneg_left hDT (by positivity)
      _=stickyCoarseCoeff m t*δ^(t/2-b):=by unfold stickyCoarseCoeff C;rw [show δ^(-b)*((m:ℝ)+2)^t*(2^t*δ^(t/2))=(((m:ℝ)+2)^t*2^t)*(δ^(-b)*δ^(t/2)) by ring,←Real.rpow_add hδ];congr 1;unfold δ;ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hKB (Real.rpow_nonneg hδ.le _)
  · exact hSlab P0 θ0 hθ0 (fun a=> by unfold relativeDirection affineGridMap;simp [neg_smul]) hGood0
  · intro u H hH
    let Y:=stickyYSet H s u
    have hYg:=stickyY_grid H s u
    have hYw:=stickyY_witness P0 θ0 Δ s u H hH
    have hYbox:=stickyY_box P0 hUnit0 θ0 Δ s hs u H hH
    have H1:=vertical_codes_from_low P P0 θ0 hBox hP0 n l hnl hDs u Y hYg hYw Y (fun _ hx=> hx) 1 1 (stickyLocalC m*(1/Δ)^σ) (by norm_num)
      (mul_nonneg (by unfold stickyLocalC stickyWindowK stickyWindowL;positivity) (Real.rpow_nonneg (one_div_nonneg.mpr hΔ.le) _)) (Or.inl le_rfl)
      (fun y hy z hz=> by
        apply (dist_pi_le_iff (by norm_num:0 ≤ (2:ℝ)*1)).mpr
        intro a
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [(hYbox y hy a).1,(hYbox z hz a).2],by linarith [(hYbox y hy a).2,(hYbox z hz a).1]⟩)
      (fun p hp=> by
        have H:=low_local_of_good P θ0 p (hP0 hp) j n 0 η σ (hGood0 p hp).2.2 (hnl.trans hlj) (Nat.zero_le n)
          (by simpa only [show dyScale 0=1 by norm_num [dyScale],div_one] using hΔη)
        simpa only [show dyScale 0=1 by norm_num [dyScale]] using H)
    calc
      _ ≤ (7:ℝ)^m*(stickyLocalC m*(1/Δ)^σ):=H1
      _ ≤ stickyYmaxCoeff m*δ^(-σ/2):=by unfold stickyYmaxCoeff;rw [one_div,Real.inv_rpow hΔ.le,←Real.rpow_neg hΔ.le,←mul_assoc];exact mul_le_mul_of_nonneg_left hDmσ (by unfold stickyLocalC stickyWindowK stickyWindowL;positivity)
      _ ≤ _:=mul_le_mul_of_nonneg_right hKY (Real.rpow_nonneg hδ.le _)
  · intro u H hH x r hr
    let Y:=stickyYSet H s u
    have H1:=vertical_codes_frostman_numerator P P0 θ0 hBox hP0 j n l hnl hlj hDs η σ hη hσ hσm hΔη
      (fun p hp=> (hGood0 p hp).2.2) u Y (stickyY_grid H s u) (stickyY_witness P0 θ0 Δ s u H hH) x r hr
    have hP:(r/s)^σ ≤ r^σ*((2:ℝ)^m*δ^(-σ/2)):=by
      rw [Real.div_rpow (hs.trans_le hr).le hs.le,div_eq_mul_inv,←Real.rpow_neg hs.le]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hs.trans_le hr).le _)
      exact hsσ.trans (mul_le_mul_of_nonneg_right (by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hσm) (Real.rpow_nonneg hδ.le _))
    calc
      _ ≤ verticalFrostConstant m*(r/s)^σ*δ^(-η*(m:ℝ)):=H1
      _ ≤ verticalFrostConstant m*(r^σ*(2^m*δ^(-σ/2)))*δ^(-η*(m:ℝ)):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by unfold verticalFrostConstant stickyLocalC stickyWindowK stickyWindowL;positivity)) (Real.rpow_nonneg hδ.le _)
      _=stickyYnumCoeff m*δ^(-σ/2-η*(m:ℝ))*r^σ:=by unfold stickyYnumCoeff;rw [show verticalFrostConstant m*(r^σ*(2^m*δ^(-σ/2)))*δ^(-η*(m:ℝ))=(verticalFrostConstant m*2^m)*(δ^(-σ/2)*δ^(-η*(m:ℝ)))*r^σ by ring,←Real.rpow_add hδ];unfold δ;congr 2 <;> ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKYF (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (hs.trans_le hr).le _)

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyNumericBudgets -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def scaleMono (δ C a:ℝ):ℝ:=C*δ^a
lemma scaleMono_mul {δ:ℝ}(hδ:0 < δ)(C D a b:ℝ):
    scaleMono δ C a*scaleMono δ D b=scaleMono δ (C*D) (a+b):=by
  unfold scaleMono
  rw [Real.rpow_add hδ]
  ring
lemma scaleMono_div {δ:ℝ}(hδ:0 < δ)(C D a b:ℝ):
    scaleMono δ C a/scaleMono δ D b=scaleMono δ (C/D) (a-b):=by
  unfold scaleMono
  rw [Real.rpow_sub hδ]
  ring
lemma scaleMono_const_mul (δ C D a:ℝ):
    C*scaleMono δ D a=scaleMono δ (C*D) a:=by unfold scaleMono;ring
lemma scaleMono_const_div (δ C D a:ℝ):
    scaleMono δ C a/D=scaleMono δ (C/D) a:=by unfold scaleMono;ring

lemma scaleMono_eventually_lt {C D a b:ℝ}(hD:0 < D)(hGap:b < a):
    ∀ᶠ j:ℕ in atTop,scaleMono (dyScale j) C a < scaleMono (dyScale j) D b:=by
  have H:=((dyScale_pos_power_zero (sub_pos.mpr hGap)).const_mul C).eventually (gt_mem_nhds (by simpa using hD))
  filter_upwards [H] with j hj
  have hδ:=dyScale_pos j
  have HH:=mul_lt_mul_of_pos_right hj (Real.rpow_pos_of_pos hδ b)
  unfold scaleMono at *
  rwa [mul_assoc,←Real.rpow_add hδ,sub_add_cancel] at HH

/-- Exact, quantitative scalar budget absorption for the sticky ABC
contradiction. All constants stay fixed; all powers are literally
those supplied by the actual geometric receiver. -/
theorem sticky_numeric_eventually (k m:ℕ)(t σ ζ b η α χ K:ℝ)
    (hK:0 < K)(hα:0 ≤ α)(hχ:0 ≤ χ)(hA:t-σ+2*ζ+2*b < α)
    (hY:ζ+11*b+η*(m:ℝ) < χ/2)(hD:ζ+20*b < χ/2)(hG:2*ζ+13*b < χ/2):
    ∃J:ℕ,∀j ≥ J,
      let δ:=dyScale j
      let s:=dyScale (j-j/2)
      let c:=δ^(3*b)/32
      let D:=32*δ^(-9*b)
      let N:=K*δ^(-t/2-b)
      let U:=K*δ^(σ-ζ-t-b)
      let Bmicro:=K*δ^(t-σ/2-2*b)
      let Bcoarse:=K*δ^(t/2-b)
      let Amax:=K*δ^((σ-t)/2-ζ-b)
      let Ymax:=K*δ^(-σ/2)
      let Ynum:=K*δ^(-σ/2-η*(m:ℝ))
      let g:=c^2/(4*N*U*Bmicro)
      Amax ≤ s^(-α)∧Ynum ≤ s^(-χ)*(g/(2*Bcoarse))∧
      D*(2*Ymax*Bcoarse)/g ≤ s^(-χ)∧s^χ*Amax*Ymax ≤ g/(2*Bmicro)∧
      ((2*m+7:ℕ):ℝ)^k*Amax < s^(-χ)*(g/(2*Bmicro)/Ymax):=by
  have hAev:=scaleMono_eventually_lt (C:=K) (D:=1) (a:=(σ-t)/2-ζ-b) (b:=-α/2) (by norm_num) (by linarith)
  have hYev:=scaleMono_eventually_lt (C:=K) (D:=(1/(8192*K^4))) (a:=-σ/2-η*(m:ℝ)) (b:=-σ/2+ζ+11*b-χ/2) (by positivity) (by linarith)
  have hDev:=scaleMono_eventually_lt (C:=262144*K^5) (D:=1) (a:=-ζ-20*b) (b:=-χ/2) (by norm_num) (by linarith)
  have hGev:=scaleMono_eventually_lt (C:=K^2) (D:=1/(8192*K^4)) (a:=χ/2-t/2-ζ-b) (b:=-t/2+ζ+12*b) (by positivity) (by linarith)
  have hPev:=scaleMono_eventually_lt (C:=((2*m+7:ℕ):ℝ)^k*K) (D:=1/(8192*K^5))
    (a:=(σ-t)/2-ζ-b) (b:=(σ-t)/2+ζ+12*b-χ/2) (by positivity) (by linarith)
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hAev.and (hYev.and (hDev.and (hGev.and hPev))))
  refine ⟨J,?_⟩
  intro j hj
  let δ:=dyScale j
  let s:=dyScale (j-j/2)
  let c:=δ^(3*b)/32
  let D:=32*δ^(-9*b)
  let N:=K*δ^(-t/2-b)
  let U:=K*δ^(σ-ζ-t-b)
  let Bmicro:=K*δ^(t-σ/2-2*b)
  let Bcoarse:=K*δ^(t/2-b)
  let Amax:=K*δ^((σ-t)/2-ζ-b)
  let Ymax:=K*δ^(-σ/2)
  let Ynum:=K*δ^(-σ/2-η*(m:ℝ))
  let g:=c^2/(4*N*U*Bmicro)
  have hδ:=dyScale_pos j
  have hs:=dyScale_pos (j-j/2)
  have hSqrt:s ≤ δ^(1/2:ℝ):=(sticky_half_scale j).2.2.2.2.2.1
  have hSa:δ^(-α/2) ≤ s^(-α):=by
    rw [show δ^(-α/2)=(δ^(1/2:ℝ))^(-α) by rw [←Real.rpow_mul hδ.le];congr 1;ring]
    exact Real.rpow_le_rpow_of_nonpos hs hSqrt (neg_nonpos.mpr hα)
  have hSχ:δ^(-χ/2) ≤ s^(-χ):=by
    rw [show δ^(-χ/2)=(δ^(1/2:ℝ))^(-χ) by rw [←Real.rpow_mul hδ.le];congr 1;ring]
    exact Real.rpow_le_rpow_of_nonpos hs hSqrt (neg_nonpos.mpr hχ)
  have hχS:s^χ ≤ δ^(χ/2):=by
    rw [show δ^(χ/2)=(δ^(1/2:ℝ))^χ by rw [←Real.rpow_mul hδ.le];congr 1;ring]
    exact Real.rpow_le_rpow hs.le hSqrt hχ
  have hc:c=scaleMono δ (1/32) (3*b):=by unfold c scaleMono;ring
  have hD':D=scaleMono δ 32 (-9*b):=rfl
  have hN':N=scaleMono δ K (-t/2-b):=rfl
  have hU':U=scaleMono δ K (σ-ζ-t-b):=rfl
  have hBm':Bmicro=scaleMono δ K (t-σ/2-2*b):=rfl
  have hBc':Bcoarse=scaleMono δ K (t/2-b):=rfl
  have hA':Amax=scaleMono δ K ((σ-t)/2-ζ-b):=rfl
  have hYm':Ymax=scaleMono δ K (-σ/2):=rfl
  have hYn':Ynum=scaleMono δ K (-σ/2-η*(m:ℝ)):=rfl
  have hg':g=scaleMono δ (1/(4096*K^3)) ((t-σ)/2+ζ+10*b):=by
    unfold g
    rw [show 4*N*U*Bmicro=4*(N*U*Bmicro) by ring,pow_two,hc,hN',hU',hBm',scaleMono_mul hδ,scaleMono_mul hδ,scaleMono_mul hδ,scaleMono_const_mul,scaleMono_div hδ]
    congr 1
    · field_simp [hK.ne']  <;>  ring
    · ring
  have hgY:g/(2*Bcoarse)=scaleMono δ (1/(8192*K^4)) (-σ/2+ζ+11*b):=by
    rw [hg',hBc',scaleMono_const_mul,scaleMono_div hδ]
    congr 1
    · field_simp [hK.ne']  <;>  ring
    · ring
  have hgG:g/(2*Bmicro)=scaleMono δ (1/(8192*K^4)) (-t/2+ζ+12*b):=by
    rw [hg',hBm',scaleMono_const_mul,scaleMono_div hδ]
    congr 1
    · field_simp [hK.ne']  <;>  ring
    · ring
  have hgA:g/(2*Bmicro)/Ymax=scaleMono δ (1/(8192*K^5)) ((σ-t)/2+ζ+12*b):=by
    rw [hgG,hYm',scaleMono_div hδ]
    congr 1
    · field_simp [hK.ne']  <;>  ring
    · ring
  have hAev':Amax < δ^(-α/2):=by rw [hA'];simpa [scaleMono,δ] using (hJ j hj).1
  have hYev':Ynum < δ^(-χ/2)*(g/(2*Bcoarse)):=by
    rw [hYn',hgY,show δ^(-χ/2)=scaleMono δ 1 (-χ/2) by simp [scaleMono],scaleMono_mul hδ,one_mul]
    convert (hJ j hj).2.1 using 1  <;>  try { unfold scaleMono; congr 2;ring }
  have hDev':D*(2*Ymax*Bcoarse)/g < δ^(-χ/2):=by
    rw [show 2*Ymax*Bcoarse=2*(Ymax*Bcoarse) by ring,hD',hYm',hBc',hg',scaleMono_mul hδ,scaleMono_const_mul,scaleMono_mul hδ,scaleMono_div hδ]
    have H1:32*(2*(K*K))/(1/(4096*K^3))=262144*K^5:=by field_simp [hK.ne']  <;>  ring
    rw [H1]
    convert (hJ j hj).2.2.1 using 1  <;>  try { unfold scaleMono;congr 2;ring }
  have hGev':δ^(χ/2)*Amax*Ymax < g/(2*Bmicro):=by
    rw [hA',hYm',hgG,show δ^(χ/2)=scaleMono δ 1 (χ/2) by simp [scaleMono],scaleMono_mul hδ,scaleMono_mul hδ,one_mul]
    rw [show K*K=K^2 by ring,show χ/2+((σ-t)/2-ζ-b)+ -σ/2=χ/2-t/2-ζ-b by ring]
    exact (hJ j hj).2.2.2.1
  have hPev':((2*m+7:ℕ):ℝ)^k*Amax < δ^(-χ/2)*(g/(2*Bmicro)/Ymax):=by
    rw [hA',hgA,scaleMono_const_mul,show δ^(-χ/2)=scaleMono δ 1 (-χ/2) by simp [scaleMono],scaleMono_mul hδ,one_mul]
    convert (hJ j hj).2.2.2.2 using 1  <;>  try { unfold scaleMono;congr 2;ring }
  refine ⟨hAev'.le.trans hSa,?_,hDev'.le.trans hSχ,?_,?_⟩
  · exact hYev'.le.trans (mul_le_mul_of_nonneg_right hSχ (by unfold g c N U Bmicro Bcoarse;positivity))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχS (by positivity)) (by positivity)).trans hGev'.le
  · exact hPev'.trans_le (mul_le_mul_of_nonneg_right hSχ (by unfold g c N U Bmicro Ymax;positivity))

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyImprove -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Exact local-smallness assertion in the same actual finite
geometry. It is discharged either by local-to-global or the
geometric endpoint theorem, not assumed in the final result. -/
def StickyLocalSmallAt (k m j:ℕ)(γ t σ η b:ℝ):Prop:=
  ∀ (P:Finset (Param (k+m))) (μ:Param (k+m) → ℝ),
  (∀p∈P,p∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)) → 
  ∀{I:Type}(center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ),
  F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → 
  (∀i∈F,∀a,|center i a| ≤ 1) → (∀i∈F,(cells i).Nonempty) → 
  (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) → 
  WeightedIndexedLiteralSpread j cells F ν γ ((dyScale j)^(-b)) → 
    (∑i∈F,ν i*finiteMass (stickyLocalBad P (center i) j σ η) μ) ≤ (dyScale j)^(3*b)/16

lemma sticky_local_endpoint_small (k m:ℕ)(hm:0 < m)(γ t η b:ℝ)(j:ℕ):
    StickyLocalSmallAt k m j γ t (m:ℝ) η b:=by
  intro P μ hP hReg I center cells F ν hF hν hM hCenter hCells hCell hSp
  simp only [sticky_local_bad_endpoint_empty hm,finiteMass,Finset.sum_empty,mul_zero,Finset.sum_const_zero]
  exact div_nonneg (Real.rpow_nonneg (dyScale_pos j).le _) (by norm_num)

theorem sticky_local_from_previous {k m:ℕ}{γ t σ η b e:ℝ}(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)
    (hη:0 < η)(hb:0 < b)(he:0 < e)(hBudget:5*b < η*e)
    (J0:ℕ)(H:∀j ≥ J0,StickyAverageAt k m j γ t σ e):
    ∃J:ℕ,∀j ≥ J,StickyLocalSmallAt k m j γ t σ η b:=by
  obtain ⟨J1,H1⟩:=sticky_local_bad_eventually ht hσ hσm he hη hb.le (show 0 < 4*b by positivity) (by linarith : 4*b < η*e-b) J0 H
  have hSmall:∀ᶠ j:ℕ in atTop,(dyScale j)^b < 1/16:=(dyScale_pos_power_zero hb).eventually (gt_mem_nhds (by norm_num:0 < (1/16:ℝ)))
  obtain ⟨J2,H2⟩:=eventually_atTop.mp hSmall
  refine ⟨max J1 J2,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hM hCenter hCells hCell hSp
  have H2':(dyScale j)^b ≤ 1/16:=(H2 j (by omega:J2 ≤ j)).le
  have hE:(dyScale j)^(4*b) ≤ (dyScale j)^(3*b)/16:=by
    rw [show 4*b=3*b+b by ring,Real.rpow_add (dyScale_pos j),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using H2') (Real.rpow_nonneg (dyScale_pos j).le _)
  exact (H1 j (by omega:J1 ≤ j) P μ hBox hReg center cells F ν hF hν hM hCenter hCells hCell hSp).trans hE

/-- Actual sticky self-improvement (finite weighted approximate-fiber
receiver). The small-local input is supplied by the preceding
theorems. The proof constructs heavy shear rectangles, actual
projection graphs and a weighted common-reference direction;
all numerical and geometric budgets are fully discharged. -/
theorem actual_sticky_improve {k m:ℕ}{γ t σ η b ζ α χ:ℝ}(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)
    (hη:0 < η)(hη1:η < 1/2)(hb:0 < b)(hζ:0 < ζ)(hα:0 ≤ α)(hχ:0 < χ)
    (hAb:t-σ+2*ζ+2*b < α)(hYb:ζ+11*b+η*(m:ℝ) < χ/2)(hDb:ζ+20*b < χ/2)(hGb:2*ζ+13*b < χ/2)
    (J0:ℕ)(hABC:∀l ≥ J0,WeightedABCAt k m l α σ γ χ)
    (J1:ℕ)(hLocal:∀j ≥ J1,StickyLocalSmallAt k m j γ t σ η b):
    StickyAverage k m γ t (σ-ζ):=by
  let K:=stickyGeoK k m t
  have hK1:1 ≤ K:=(stickyGeoK_bounds k m t).1
  have hK:0 < K:=by linarith
  obtain ⟨J2,Hnum⟩:=sticky_numeric_eventually k m t σ ζ b η α χ K hK hα hχ.le hAb hYb hDb hGb
  let K0:=stickyWindowK m
  have hSmall:∀ᶠ j:ℕ in atTop,2*K0*(dyScale j)^(1/2-η) < 1:=
    ((dyScale_pos_power_zero (sub_pos.mpr hη1)).const_mul (2*K0)).eventually (gt_mem_nhds (by simp:2*K0*0 < 1))
  have hClusterSmall:∀ᶠ j:ℕ in atTop,8*(8:ℝ)^(k*m)*(((j:ℝ)+1)^2*(dyScale j)^(2*b)) < 1:=
    ((dyScale_quadratic_decay (show 0 < 2*b by positivity)).const_mul (8*(8:ℝ)^(k*m))).eventually (gt_mem_nhds (by simp:8*(8:ℝ)^(k*m)*0 < 1))
  obtain ⟨J3,H3⟩:=eventually_atTop.mp (hSmall.and hClusterSmall)
  let J:=max (max J1 J2) (max J3 (2*(max J0 (m+4))))
  refine ⟨b,hb,J,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  let n:=j/2
  let l:=j-n
  let Δ:=dyScale n
  let s:=dyScale l
  let a:=δ^b
  let B:=δ^(-b)
  let M:=δ^(ζ-σ)
  have hδ:=dyScale_pos j
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos l
  have ha:0 < a:=Real.rpow_pos_of_pos hδ _
  have hB:0 < B:=Real.rpow_pos_of_pos hδ _
  have hn:m+4 ≤ n:=by
    have H:2*(max J0 (m+4)) ≤ j:= (le_max_right _ _).trans ((le_max_right _ _).trans hj)
    have HH:=le_max_right J0 (m+4)
    unfold n
    omega
  have hJl:J0 ≤ l:=by
    have H:2*(max J0 (m+4)) ≤ j:= (le_max_right _ _).trans ((le_max_right _ _).trans hj)
    have HH:=le_max_left J0 (m+4)
    unfold l n
    omega
  have hj1:J1 ≤ j:=by unfold J at hj;omega
  have hj2:J2 ≤ j:=by unfold J at hj;omega
  have hj3:J3 ≤ j:=by unfold J at hj;omega
  obtain ⟨hnl,hlj,hln,hδE,hDs,hS1,hD1,hD2,hS2⟩:=sticky_half_scale j
  have hr0:dyScale (n-(m+4)) ≤ δ^η:=by
    have hrE:dyScale (n-(m+4))=K0*Δ:=by
      unfold K0
      rw [sticky_windowK_pow]
      have H:dyScale n=dyScale (m+4)*dyScale (n-(m+4)):=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
      unfold Δ
      rw [H,←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]
    have hK0:0 ≤ K0:=by unfold K0 stickyWindowK stickyWindowL;positivity
    rw [hrE]
    calc
      _ ≤ K0*(2*δ^(1/2:ℝ)):=mul_le_mul_of_nonneg_left hD2 hK0
      _=(2*K0*δ^(1/2-η))*δ^η:=by rw [mul_assoc (2*K0),←Real.rpow_add hδ,sub_add_cancel];ring
      _ ≤ δ^η:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (H3 j hj3).1.le (Real.rpow_nonneg hδ.le _)
  let A:=fun i=> highFiberSet P (center i) δ 1 M
  let Bad:=fun i=> stickyLocalBad P (center i) j σ η
  let Q:=fun i=> A i\Bad i
  have hPmass:finiteMass P μ ≤ B:=by
    have H:=hReg.2.1 0 1 (dyScale_le_one j)
    rw [unit_closedPart_eq hBox,Real.one_rpow,mul_one] at H
    exact H
  by_cases hGoal:(∑i∈F,ν i*finiteMass (highFiberSet P (center i) δ 1 (δ^(-(σ-ζ)))) μ) ≤ a
  · exact hGoal
  · exfalso
    have hFail:a ≤ ∑i∈F,ν i*finiteMass (A i) μ:=by
      unfold A M
      rw [show ζ-σ= -(σ-ζ) by ring]
      exact le_of_lt (lt_of_not_ge hGoal)
    have hLo0:=hLocal j hj1 P μ hBox hReg center cells F ν hF hν hMass hCenter hCells hCell hSpread
    have hLo:(∑i∈F,ν i*finiteMass (Bad i) μ) ≤ a^2/(16*B):=by
      refine hLo0.trans_eq ?_
      change δ^(3*b)/16=(δ^b)^2/(16*δ^(-b))
      have H:(δ^b)^2=δ^(2*b):=by rw [←Real.rpow_mul_natCast hδ.le];congr 1;ring
      rw [H,Real.rpow_neg hδ.le]
      field_simp [(Real.rpow_pos_of_pos hδ b).ne']
      rw [show δ^(3*b)=δ^(2*b)*δ^b by unfold δ;rw [←Real.rpow_add hδ];congr 1;ring]
      rw [show 2*b=b*2 by ring]
    have hA:∀i∈F,A i⊆P:=fun i hi p hp=> (highFiberSet_mem.mp hp).1
    have hBad:∀i∈F,Bad i⊆P:=by
      intro i hi p hp
      obtain ⟨pq,hpq,hp⟩:=Finset.mem_biUnion.mp hp
      exact (highFiberSet_mem.mp hp).1
    obtain ⟨T,hTF,hTm,hTQ⟩:=sticky_good_direction_family F ν hν hMass P μ hReg.1 A Bad hA hBad a B ha hB hPmass hFail hLo
    let C':=δ^(-5*b)
    have hC':0 < C':=Real.rpow_pos_of_pos hδ _
    have hSp:WeightedIndexedLiteralSpread j cells T ν γ B:=fun U hU l hL=> hSpread U (hU.trans hTF) l hL
    have hClust:(8:ℝ)^(k*m)*(j+2)*(B/C') < finiteMass T ν:=by
      have H:= (H3 j hj3).2
      have hC:B/C'=δ^(4*b):=by unfold B C' δ;rw [←Real.rpow_sub hδ,show -b-(-5*b)=4*b by ring]
      have hPoly:(j:ℝ)+2 ≤ 2*((j:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
      have h0:4*((8:ℝ)^(k*m)*(j+2)*δ^(2*b)) < 1:=by
        calc
          _ ≤ 8*(8:ℝ)^(k*m)*(((j:ℝ)+1)^2*δ^(2*b)):=by
            rw [show 4*((8:ℝ)^(k*m)*(j+2)*δ^(2*b))=(4*(8:ℝ)^(k*m)*δ^(2*b))*((j:ℝ)+2) by ring,
              show 8*(8:ℝ)^(k*m)*(((j:ℝ)+1)^2*δ^(2*b))=(4*(8:ℝ)^(k*m)*δ^(2*b))*(2*((j:ℝ)+1)^2) by ring]
            exact mul_le_mul_of_nonneg_left hPoly (by positivity)
          _ < _:=H
      have HH:((8:ℝ)^(k*m)*(j+2)*(B/C')) < a/(4*B):=by
        rw [hC]
        have hE:δ^(4*b)=δ^(2*b)*δ^(2*b):=by rw [←Real.rpow_add hδ];congr 1;ring
        rw [hE,←mul_assoc]
        have H1:((8:ℝ)^(k*m)*(j+2)*δ^(2*b)) < 1/4:=by linarith only [h0]
        have H2:=mul_lt_mul_of_pos_right H1 (Real.rpow_pos_of_pos hδ (2*b))
        refine H2.trans_eq ?_
        unfold a B δ
        rw [Real.rpow_neg hδ.le]
        field_simp [(Real.rpow_pos_of_pos hδ b).ne']
        rw [show (dyScale j)^(2*b)=(dyScale j)^b*(dyScale j)^b by rw [←Real.rpow_add hδ];congr 1;ring]
        ring
      exact HH.trans_le hTm
    have hGoodQ:∀i∈T,GoodStickyFamily P (Q i) (center i) j σ η ζ:=by
      intro i hi p hp
      obtain ⟨hHp,hB⟩:=Finset.mem_sdiff.mp hp
      obtain ⟨hp,hHigh⟩:=highFiberSet_mem.mp hHp
      exact ⟨hp,hHigh,hB⟩
    have hDE:(fun a b:Param (k+m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Param (k+m))):=Subsingleton.elim _ _
    rw [hDE] at hTQ
    obtain ⟨i0,hi0,S,hST,w,hSN,hw,hwM,hInter,hDist,hRel,hCells',hCell',hSpread'⟩:=
      sticky_actual_reference (hnl.trans hlj) center cells T ν (fun i hi=> hν i (hTF hi))
      (fun i hi=> hCells i (hTF hi)) (fun i hi=> hCell i (hTF hi)) γ B C' hB.le hC' hSp hClust
      P μ hReg.1 Q (fun i hi p hp=> (hGoodQ i hi p hp).1) (a/4) B (by positivity) hB hPmass (fun i hi=> by simpa only [Q] using hTQ i hi)
    let f:=affineGridMap Δ⁻¹ (-Δ⁻¹ • center i0)
    let P0:=Q i0
    let c:=δ^(3*b)/32
    let D:=32*δ^(-9*b)
    have hInt:∀i∈S,c ≤ finiteMass (P0∩Q i) μ:=by
      intro i hi
      have H:=hInter i hi
      have hE:(a/4)^2/(2*B)=c:=by
        unfold a B c δ
        rw [div_pow,←Real.rpow_mul_natCast hδ.le,Real.rpow_neg hδ.le]
        norm_num
        field_simp [(Real.rpow_pos_of_pos hδ b).ne']
        rw [show b*3=3*b by ring,show (dyScale j)^(3*b)=(dyScale j)^(b*2)*(dyScale j)^b by rw [←Real.rpow_add hδ];congr 1;ring]
        ring
      rw [hDE] at H
      exact hE ▸ H
    have hDsp:WeightedIndexedLiteralSpread l (fun i=> f '' cells i) S w γ D:=by
      change WeightedIndexedLiteralSpread l (fun i=> f '' cells i) S w γ (C'*(2*B^2/(a/4)^2)) at hSpread'
      have HE:C'*(2*B^2/(a/4)^2)=D:=by
        unfold C' B a D δ
        rw [div_pow,←Real.rpow_mul_natCast hδ.le,←Real.rpow_mul_natCast hδ.le]
        norm_num
        rw [div_div_eq_mul_div]
        rw [show (dyScale j)^(-(5*b))*(2*(dyScale j)^(-(b*2))*16/(dyScale j)^(b*2))=
          32*((dyScale j)^(-5*b)*(dyScale j)^(-b*2)/(dyScale j)^(b*2)) by ring,←Real.rpow_add hδ,←Real.rpow_sub hδ]
        congr 1
        ring
      rwa [HE] at hSpread'
    have hRel':∀i∈S,∀v,|relativeDirection Δ (center i0) (center i) v| ≤ 1:=hRel
    have hCell'':∀i∈S,∀θ∈f '' cells i,dist θ (relativeDirection Δ (center i0) (center i)) ≤ s:=hCell'
    obtain ⟨hRect,hGlob,hMicro,hCoarse,hAmax,hDirAmax,hYmax,hYnum⟩:=
      actual_sticky_geometry_budgets j b t σ η ζ ht hσ hσm hη.le hn hr0 P P0 μ hBox hReg (center i0) (hCenter i0 (hTF hi0))
      (hGoodQ i0 hi0) S Q center (fun i hi=> hCenter i (hTF (hST hi))) hRel' (fun i hi=> hGoodQ i (hST hi))
    obtain ⟨hAsize,hYfrost,hDnum,hGsize,hGproj⟩:=Hnum j hj2
    exact sticky_ABC_from_budgets (j:=j) (n:=n) (hnl.trans hlj) P0 μ
      (fun p hp=> hReg.1 p (hGoodQ i0 hi0 p hp).1) (fun p hp=> hBox p (hGoodQ i0 hi0 p hp).1)
      S w hw hwM Q (center i0) center (fun i=> f '' cells i) hRel' hCell''
      α σ γ χ D c (K*δ^(-t/2-b)) (K*δ^(σ-ζ-t-b)) (K*δ^(t-σ/2-2*b)) (K*δ^(t/2-b))
      (K*δ^((σ-t)/2-ζ-b)) (K*δ^(-σ/2)) (K*δ^(-σ/2-η*(m:ℝ)))
      (by unfold c;positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by unfold D;positivity)
      hDsp (hABC l hJl) hInt hRect hGlob hMicro hCoarse hAmax hDirAmax hYmax hYnum hAsize hYfrost hDnum hGsize hGproj

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyInduction -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma stickyAverage_mono {k m:ℕ}{γ t σ τ:ℝ}(h:σ ≤ τ)(H:StickyAverage k m γ t σ):StickyAverage k m γ t τ:=by
  obtain ⟨e,he,J,hJ⟩:=H
  refine ⟨e,he,J,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  have H:=hJ j hj P μ hBox hReg center cells F ν hF hν hMass hCenter hCells hCell hSpread
  refine (Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (finiteMass_mono ?_ ?_) (hν i hi)).trans H
  · intro p hp
    obtain ⟨hp,hp'⟩:=highFiberSet_mem.mp hp
    exact highFiberSet_mem.mpr ⟨hp,(Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [h])).trans hp'⟩
  · intro p hp
    exact hReg.1 p (highFiberSet_mem.mp hp).1

/-- Actual finite weighted sticky projection theorem. All regularity
is the finite two-parameter cover/mass condition, with a genuine
rank-one direction law. No regularity or projection conclusion is
used as an additional hypothesis. -/
theorem actual_sticky_projection {k m:ℕ}(hk:0 < k)(hm:0 < m)(t γ τ:ℝ)
    (ht:0 ≤ t)(hγ:0 < γ)(hγ1:γ ≤ 1)(hτ:0 < τ)(hGap:t-(k:ℝ) < τ):
    StickyAverage k m γ t τ:=by
  by_cases hτm:τ ≤ m
  swap
  · exact stickyAverage_above_dimension γ t τ (lt_of_not_ge hτm)
  let u:=min ((k:ℝ)/4) ((τ-(t-k))/8)
  have hu:0 < u:=lt_min (by positivity) (by linarith)
  have huK:u ≤ (k:ℝ)/4:=min_le_left _ _
  have huGap:u ≤ (τ-(t-k))/8:=min_le_right _ _
  let α:=(k:ℝ)-u
  have hα:0 ≤ α:=by unfold α;linarith only [huK,Nat.cast_nonneg (α:=ℝ) k]
  have hαk:α < k:=by unfold α;linarith
  obtain ⟨χ,hχ,J0,hABC⟩:=weighted_ABC_at_exists (E:=EuclideanSpace ℝ (Fin k)) (by simp) hk hm
    (EuclideanSpace.basisFun (Fin k) ℝ) α τ γ hα hαk hτ hτm hγ hγ1
  let ζ:=min u χ/100
  let η:=min (χ/(100*((m:ℝ)+1))) (1/4)
  have hζ:0 < ζ:=div_pos (lt_min hu hχ) (by norm_num)
  have hζu:ζ ≤ u/100:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hζχ:ζ ≤ χ/100:=div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hη:0 < η:=lt_min (div_pos hχ (by positivity)) (by norm_num)
  have hη1:η < 1/2:=(min_le_right _ _).trans_lt (by norm_num)
  have hηM:η*(m:ℝ) ≤ χ/100:=by
    have H:(η:ℝ) ≤ χ/(100*((m:ℝ)+1)):=min_le_left _ _
    have H1:η*(100*((m:ℝ)+1))≤χ:=(le_div_iff₀ (by positivity)).mp H
    nlinarith only [H1,hη]
  have hBud:∀σ:ℝ,τ ≤ σ → ∀b:ℝ,0 < b → b ≤ ζ/100 →
      t-σ+2*ζ+2*b < α∧ζ+11*b+η*(m:ℝ) < χ/2∧ζ+20*b < χ/2∧2*ζ+13*b < χ/2:=by
    intro σ hσ b hb hB
    exact ⟨by unfold α;linarith only [hB,hσ,huGap,hζu,hu],by linarith only [hζχ,hB,hηM,hχ],
      by linarith only [hζχ,hB,hχ],by linarith only [hζχ,hB,hχ]⟩
  have hStep:∀σ:ℝ,τ ≤ σ → σ ≤ m → (σ=(m:ℝ) ∨ StickyAverage k m γ t σ) → StickyAverage k m γ t (σ-ζ):=by
    intro σ hσ hσm H
    have hσ0:=hτ.le.trans hσ
    have hABC':∀l≥J0,WeightedABCAt k m l α σ γ χ:=fun l hl=>weightedABC_mono_parameters le_rfl hτ.le hσ le_rfl hχ (hABC l hl)
    obtain hEq|⟨e,he,J,hJ⟩:=H
    · subst σ
      let b:=ζ/100
      have hb:0 < b:=by positivity
      obtain ⟨hA,hY,hD,hG⟩:=hBud m hσ b hb le_rfl
      exact actual_sticky_improve ht hσ0 hσm hη hη1 hb hζ hα hχ hA hY hD hG J0 hABC' 0
        (fun j _=>sticky_local_endpoint_small k m hm γ t η b j)
    · let b:=min (ζ/100) (η*e/100)
      have hb:0 < b:=lt_min (by positivity) (by positivity)
      have hb1:b ≤ ζ/100:=min_le_left _ _
      have hb2:b ≤ η*e/100:=min_le_right _ _
      obtain ⟨hA,hY,hD,hG⟩:=hBud σ hσ b hb hb1
      obtain ⟨J1,hLocal⟩:=sticky_local_from_previous ht hσ0 hσm hη hb he (by linarith only [hb2,hb]) J hJ
      exact actual_sticky_improve ht hσ0 hσm hη hη1 hb hζ hα hχ hA hY hD hG J0 hABC' J1 hLocal
  have hInd:∀n:ℕ,StickyAverage k m γ t τ ∨ StickyAverage k m γ t ((m:ℝ)-((n:ℝ)+1)*ζ):=by
    intro n
    induction n with
    | zero =>
      right
      simpa using hStep (m:ℝ) hτm le_rfl (Or.inl rfl)
    | succ n ih =>
      obtain hDone|hOld:=ih
      · exact Or.inl hDone
      · by_cases hStop:(m:ℝ)-((n:ℝ)+1)*ζ ≤ τ
        · exact Or.inl (stickyAverage_mono hStop hOld)
        · right
          have hOldm:(m:ℝ)-((n:ℝ)+1)*ζ ≤ m:=by nlinarith only [hζ,Nat.cast_nonneg (α:=ℝ) n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hζ.le]
          have H:=hStep ((m:ℝ)-((n:ℝ)+1)*ζ) (le_of_lt (lt_of_not_ge hStop)) hOldm (Or.inr hOld)
          convert H using 1
          push_cast
          ring
  obtain ⟨n,hn⟩:=exists_nat_gt (((m:ℝ)-τ)/ζ)
  obtain H|H:=hInd n
  · exact H
  · apply stickyAverage_mono ?_ H
    have HH:= (div_lt_iff₀ hζ).mp hn
    linarith only [HH,hζ]

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyProjectionConsequence -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def stickyLowCoeff (k m:ℕ):ℝ:=((4*m+11:ℕ):ℝ)^(k+m)*5^k

/-- Actual lower-multiplicity part of every large subset. The sum
over projected cells uses one common low point per occupied cell,
not a uniform projection grid assumption. -/
theorem low_projection_mass {k m:ℕ}(P W:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hBox:∀p∈P,p∈unitCube (k+m))(hW:W⊆P)(θ:Param (k*m))(hθ:∀a,|θ a| ≤ 1)
    {δ t C L:ℝ}(hδ:0 < δ)(hC:0 ≤ C)(hL:0 ≤ L)(hReg:FiniteStickyRegular P μ δ t C)
    (hLow:∀p∈W,(fiberCount P θ p δ 1:ℝ) ≤ L):
    finiteMass W μ ≤ (projectionCoverCount δ (W.image (coordinateProjection θ)):ℝ)*stickyLowCoeff k m*L*C^2*δ^t:=by
  let f:=fun p:Param (k+m)=>gridIndex δ (coordinateProjection θ p)
  let U:=W.image f
  have hBound:∀u∈U,finiteMass (W.filter fun p=>f p=u) μ ≤ stickyLowCoeff k m*L*C^2*δ^t:=by
    intro u hu
    obtain ⟨p,hp,hpu⟩:=Finset.mem_image.mp hu
    have H:=low_fiber_local_mass P (W.filter fun q=>f q=u) μ θ hθ p hδ le_rfl hC hL hReg (R:=1)
      (fun q hq=> by
        obtain ⟨hq,hqu⟩:=Finset.mem_filter.mp hq
        exact fiberCandidate_mem.mpr ⟨hW hq,same_gridIndex_dist_sharp hδ (hqu.trans hpu.symm),unit_right_dist hBox (hW hq) (hW hp)⟩) (hLow p hp)
    simpa only [div_self hδ.ne',Real.one_rpow,mul_one,stickyLowCoeff] using H
  rw [projection_cover_code]
  have hEq:finiteMass W μ=∑u∈U,finiteMass (W.filter fun p=>f p=u) μ:=
    (Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem f hp) μ).symm
  calc
    _=∑u∈U,finiteMass (W.filter fun p=>f p=u) μ:=hEq
    _ ≤ ∑_u∈U,stickyLowCoeff k m*L*C^2*δ^t:=Finset.sum_le_sum hBound
    _=_:=by simp [U,f];ring

theorem subset_mass_projection_bound {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q⊆P)(θ:Param (k*m))(hθ:∀a,|θ a| ≤ 1)
    {δ t C L:ℝ}(hδ:0 < δ)(hC:0 ≤ C)(hL:0 ≤ L)(hReg:FiniteStickyRegular P μ δ t C):
    finiteMass Q μ ≤ finiteMass (highFiberSet P θ δ 1 L) μ+
      (projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ)*stickyLowCoeff k m*L*C^2*δ^t:=by
  let G:=highFiberSet P θ δ 1 L
  let W:=Q\G
  have hG:G⊆P:=fun p hp=>(highFiberSet_mem.mp hp).1
  have hW:W⊆Q:=Finset.sdiff_subset
  have hL':∀p∈W,(fiberCount P θ p δ 1:ℝ) ≤ L:=by
    intro p hp
    have hW':=Finset.mem_sdiff.mp hp
    exact le_of_lt (lt_of_not_ge fun h=>hW'.2 (highFiberSet_mem.mpr ⟨hQ hW'.1,h⟩))
  have hMass:finiteMass Q μ-finiteMass G μ ≤ finiteMass W μ:=
    by
      have hDE:(fun a b:Param (k+m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Param (k+m))):=Subsingleton.elim _ _
      have H:=finiteMass_sdiff_lower (F:=Q) (G:=G) (w:=μ) (by
        intro p hp
        rw [hDE] at hp
        exact hReg.1 p ((Finset.mem_union.mp hp).elim (hQ ·) (hG ·)))
      rw [hDE] at H
      exact H
  have H:=low_projection_mass P W μ hBox (hW.trans hQ) θ hθ hδ hC hL hReg hL'
  have H1:(projectionCoverCount δ (W.image (coordinateProjection θ)):ℝ) ≤ projectionCoverCount δ (Q.image (coordinateProjection θ)):=by
    exact_mod_cast coverCount_mono δ (Finset.image_subset_image hW)
  have H2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H1 (by unfold stickyLowCoeff;positivity : 0 ≤ stickyLowCoeff k m)) hL) (sq_nonneg C)) (Real.rpow_nonneg hδ.le t)
  linarith only [hMass,H.trans H2]

/-- Finite regular-support projection theorem with every sufficiently
large subset; exceptional original weighted direction mass ≤δ^b.
All constants and radii are actual geometric quantities. -/
theorem actual_regular_projection_uniform {k m:ℕ}(hk:0 < k)(hm:0 < m)(t γ u:ℝ)
    (ht:0 ≤ t)(hγ:0 < γ)(hγ1:γ ≤ 1)(hu:0 ≤ u)(hut:u < t)(huk:u < k):
    ∃b:ℝ,0 < b∧∃J:ℕ,∀j≥J,∀(P:Finset (Param (k+m)))(μ:Param (k+m)→ℝ),
    (∀p∈P,p∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)) →
    ∀{I:Type}(center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)(ν:I→ℝ),
    F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → (∀i∈F,∀a,|center i a| ≤ 1) →
    (∀i∈F,(cells i).Nonempty) → (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) →
    WeightedIndexedLiteralSpread j cells F ν γ ((dyScale j)^(-b)) →
    ∃G⊆F,finiteMass (F\G) ν ≤ (dyScale j)^b∧
      ∀i∈G,∀Q⊆P,(dyScale j)^b ≤ finiteMass Q μ →
        (dyScale j)^(-u) ≤ (projectionCoverCount (dyScale j) (Q.image (coordinateProjection (center i))):ℝ):=by
  let τ:=(max (t-k) 0+t-u)/2
  have hτ:0 < τ:=by unfold τ;linarith only [hut,le_max_right (t-(k:ℝ)) 0]
  have hτgap:t-(k:ℝ) < τ:=by unfold τ;linarith only [huk,le_max_left (t-(k:ℝ)) 0]
  have hGap:u < t-τ:=by
    unfold τ
    rcases max_cases (t-(k:ℝ)) 0 with ⟨H,_⟩|⟨H,_⟩ <;> rw [H] <;> linarith
  obtain ⟨e,he,J0,hJ0⟩:=actual_sticky_projection hk hm t γ τ ht hγ hγ1 hτ hτgap
  let b:=min (e/4) ((t-τ-u)/8)
  have hb:0 < b:=lt_min (by linarith) (by linarith)
  have hb1:b ≤ e/4:=min_le_left _ _
  have hb2:b ≤ (t-τ-u)/8:=min_le_right _ _
  have hTail1:=scaleMono_eventually_lt (C:=2) (D:=1) (a:=e-b) (b:=b) (by norm_num) (by linarith)
  have hTail2:=scaleMono_eventually_lt (C:=stickyLowCoeff k m) (D:=1/2) (a:=t-τ-2*b-u) (b:=b) (by norm_num) (by linarith)
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp (hTail1.and hTail2)
  refine ⟨b,hb,max J0 J1,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  let a:=δ^b
  let C:=δ^(-b)
  let L:=δ^(-τ)
  have hδ:=dyScale_pos j
  have ha:=Real.rpow_pos_of_pos hδ b
  have hC:0 ≤ C:=(Real.rpow_nonneg hδ.le _)
  have hBudget:C ≤ δ^(-e):=Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (by linarith)
  have hSpread':WeightedIndexedLiteralSpread j cells F ν γ (δ^(-e)):=fun T hT l hl=>
    (hSpread T hT l hl).trans (mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg (by norm_num) _))
  have H:=hJ0 j (by omega:J0≤j) P μ hBox (finite_regular_mono_constant hδ hBudget hReg) center cells F ν hF hν hMass hCenter hCells hCell hSpread'
  let f:=fun i=>finiteMass (highFiberSet P (center i) δ 1 L) μ
  let G:=F.filter fun i=>f i ≤ a/2
  have hGF:G⊆F:=Finset.filter_subset _ _
  have hBad:F\G=F.filter (fun i=> a/2 < f i):=by ext i;simp [G];tauto
  have hTail:=weighted_tail_mass F ν f hν (fun i hi=>finiteMass_nonneg _ _ (fun p hp=>hReg.1 p (highFiberSet_mem.mp hp).1)) (a/2) (by positivity)
  have hMassBad:(a/2)*finiteMass (F\G) ν ≤ δ^e:=by rw [hBad];exact hTail.trans H
  refine ⟨G,hGF,?_,?_⟩
  · have hMassBad' : finiteMass (F\G) ν ≤ δ^e/(a/2):=(le_div_iff₀ (by positivity:0 < a/2)).mpr (by rw [mul_comm];exact hMassBad)
    have H':δ^e/(a/2) < a:=by
      unfold a δ
      rw [div_div_eq_mul_div]
      rw [show (dyScale j)^e*2/(dyScale j)^b=2*((dyScale j)^e/(dyScale j)^b) by ring,←Real.rpow_sub hδ]
      simpa [scaleMono] using (hJ1 j (by omega:J1≤j)).1
    exact hMassBad'.trans H'.le
  · intro i hi Q hQ hQmass
    have hGood:= (Finset.mem_filter.mp hi).2
    have hM:=subset_mass_projection_bound P Q μ hBox hQ (center i) (hCenter i (hGF hi)) hδ hC (Real.rpow_nonneg hδ.le (-τ)) hReg (L:=L)
    change finiteMass Q μ ≤ f i+ (projectionCoverCount δ (Q.image (coordinateProjection (center i))):ℝ)*stickyLowCoeff k m*L*C^2*δ^t at hM
    by_contra! hBad
    have h1:(projectionCoverCount δ (Q.image (coordinateProjection (center i))):ℝ)*stickyLowCoeff k m*L*C^2*δ^t ≤
        δ^(-u)*stickyLowCoeff k m*L*C^2*δ^t:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBad.le (by unfold stickyLowCoeff;positivity)) (Real.rpow_nonneg hδ.le _)) (sq_nonneg C)) (Real.rpow_nonneg hδ.le _)
    have h2:δ^(-u)*stickyLowCoeff k m*L*C^2*δ^t < a/2:=by
      unfold L C a δ
      rw [←Real.rpow_mul_natCast hδ.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (dyScale j)^(-u)*stickyLowCoeff k m*(dyScale j)^(-τ)*(dyScale j)^(-b*2)*(dyScale j)^t=
        stickyLowCoeff k m*((dyScale j)^(-u)*((dyScale j)^(-τ)*((dyScale j)^(-b*2)*(dyScale j)^t))) by ring]
      rw [←Real.rpow_add hδ,←Real.rpow_add hδ,←Real.rpow_add hδ,show -u+(-τ+(-b*2+t))=t-τ-2*b-u by ring]
      simpa [scaleMono,div_eq_mul_inv,mul_comm] using (hJ1 j (by omega:J1≤j)).2
    linarith only [hQmass,hM,hGood,h1,h2]

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstAlmostCover -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Generic finite dyadic pigeonhole, with arbitrary nonnegative
weights. The logarithmic cost is an explicit integer, not an
asymptotic shorthand. -/
theorem dyadic_weighted_bin {I:Type*}(F:Finset I)(f:I→ℕ)(w:I→ℝ)
    (L:ℕ)(hF:∀i∈F,0 < f i∧f i ≤ 2^L):
    ∃q≤L, ∑i∈F,w i ≤ ((L:ℝ)+1)*∑i∈F.filter (fun i=>Nat.log 2 (f i)=q),w i:=by
  let Z:=Finset.range (L+1)
  let A:=fun q=>∑i∈F.filter (fun i=>Nat.log 2 (f i)=q),w i
  obtain ⟨q,hq,hM⟩:=Finset.exists_max_image Z A ⟨0,by simp [Z]⟩
  have hMaps:∀i∈F,Nat.log 2 (f i)∈Z:=by
    intro i hi
    apply Finset.mem_range.mpr
    have H:=Nat.log_monotone (b:=2) (hF i hi).2
    rw [Nat.log_pow (by norm_num)] at H
    omega
  refine ⟨q,by have H:=Finset.mem_range.mp hq;omega,?_⟩
  calc
    _=∑r∈Z,A r:=(Finset.sum_fiberwise_of_maps_to hMaps w).symm
    _ ≤ ∑r∈Z,A q:=Finset.sum_le_sum hM
    _=_:=by simp [Z,A]

/-- Every finite family of finite shadings has a genuine almost
cover under an arbitrary coarse label map, retaining a fixed
dyadic multiplicity profile. -/
theorem actual_almost_cover {I J H:Type*}(P:Finset I)(S:I→Finset J)(f:J→H)
    (N:ℕ)(hCount:∑p∈P,(S p).card ≤ 2^N):
    let F:=(P.biUnion S).image f
    let w:=fun h=>∑p∈P,((S p).filter fun j=>f j=h).card
    ∃T⊆F,∃q≤N,
      (∀h∈T,2^q ≤ w h∧w h < 2^(q+1))∧
      (∑p∈P,(S p).card:ℝ) ≤ (2*((N:ℝ)+1))*((2^q:ℕ):ℝ)*T.card:=by
  let F:=(P.biUnion S).image f
  let w:=fun h=>∑p∈P,((S p).filter fun j=>f j=h).card
  have hTotal:∑h∈F,w h=∑p∈P,(S p).card:=by
    unfold w
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    exact (Finset.card_eq_sum_card_fiberwise (fun j hj=>Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hj⟩))).symm
  have hW:∀h∈F,0 < w h∧w h ≤ 2^N:=by
    intro h hh
    obtain ⟨j,hj,hij⟩:=Finset.mem_image.mp hh
    obtain ⟨p,hp,hjp⟩:=Finset.mem_biUnion.mp hj
    have H:0<((S p).filter fun j=>f j=h).card:=Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hjp,hij⟩⟩
    exact ⟨H.trans_le (Finset.single_le_sum (f:=fun p=>((S p).filter fun j=>f j=h).card) (fun _ _=>Nat.zero_le _) hp),
      (Finset.single_le_sum (f:=w) (fun _ _=>Nat.zero_le _) hh).trans (hTotal.trans_le hCount)⟩
  obtain ⟨q,hq,hBin⟩:=dyadic_weighted_bin F w (fun h=>(w h:ℝ)) N hW
  let T:=F.filter (fun h=>Nat.log 2 (w h)=q)
  have hT:T⊆F:=Finset.filter_subset _ _
  have hProf:∀h∈T,2^q ≤ w h∧w h < 2^(q+1):=by
    intro h hh
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num,(hW h (hT hh)).1.ne'⟩)).mp (Finset.mem_filter.mp hh).2
  refine ⟨T,hT,q,hq,hProf,?_⟩
  have hBin':(∑p∈P,(S p).card:ℝ) ≤ ((N:ℝ)+1)*∑h∈T,(w h:ℝ):=by
    rw [←Nat.cast_sum,←hTotal,Nat.cast_sum]
    exact hBin
  refine hBin'.trans ?_
  have H:∑h∈T,(w h:ℝ) ≤ ∑_h∈T,((2^(q+1):ℕ):ℝ):=
    Finset.sum_le_sum fun h hh=>by exact_mod_cast (hProf h hh).2.le
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by simp [pow_succ];ring)

def directionGridSpread {k m:ℕ}(j:ℕ)(S:Finset (Lattice (k*m)))(γ C:ℝ):Prop:=
  ∀T⊆S,∀l:ℕ,(∀θ∈indexedCellUnion (gridCell (dyScale j)) T,l≤(literalSingularScales (indexedCellUnion (gridCell (dyScale j)) T) θ j γ).card)→
    (T.card:ℝ) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*S.card

def directionParent {d:ℕ}(j n:ℕ)(g:Lattice d):Lattice d:=gridIndex (dyScale n) (gridCenter (dyScale j) g)

lemma direction_cell_nested {d j n:ℕ}(hn:n≤j)(g:Lattice d):
    gridCell (dyScale j) g⊆gridCell (dyScale n) (directionParent j n g):=by
  intro x hx
  apply (gridCell_iff (dyScale_pos n) x _).mpr
  have H:=snap_nested hn x
  have hxj: gridIndex (dyScale j) x=g:=(gridCell_iff (dyScale_pos j) x g).mp hx
  unfold snap at H
  rw [hxj] at H
  exact (gridCenter_injective (dyScale_pos n) H).symm

lemma literalSingular_subset_set {k m:ℕ}{A B:Set (Param (k*m))}{θ:Param (k*m)}{r γ:ℝ}
    (h:A⊆B)(H:LiteralSingular B θ r γ):LiteralSingular A θ r γ:=by
  obtain ⟨a,b,u,ha,hb,hPlane⟩:=H
  exact ⟨a,b,u,ha,hb,fun x hx hx'=>hPlane x (h hx) hx'⟩

lemma literalSingularScales_subset_set {k m:ℕ}{A B:Set (Param (k*m))}(h:A⊆B)(θ:Param (k*m))(j n:ℕ)(hn:n≤j)(γ:ℝ):
    literalSingularScales B θ n γ⊆literalSingularScales A θ j γ:=by
  intro i hi
  obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),literalSingular_subset_set h hS⟩

/-- CSWZ I §5.3 almost-cover inheritance, for the actual finite
dyadic direction cells and the complete literal rank-one tests. -/
theorem direction_almost_cover_spread {I:Type*}{k m j n:ℕ}(hn:n≤j)(P:Finset I)(S:I→Finset (Lattice (k*m)))
    (T:Finset (Lattice (k*m)))(H:ℕ)(hH:0 < H)(γ C a:ℝ)(ha:0 < a)(hC:0 ≤ C)
    (hS:∀p∈P,directionGridSpread j (S p) γ C)
    (hW:∀g∈T,H≤∑p∈P,((S p).filter fun u=>directionParent j n u=g).card)
    (hMass:a*(∑p∈P,(S p).card:ℝ) ≤ (H:ℝ)*T.card):
    directionGridSpread n T γ (C/a):=by
  intro U hU l hSing
  let R:=fun p=>(S p).filter fun u=>directionParent j n u∈U
  have hUnion:∀p∈P,indexedCellUnion (gridCell (dyScale j)) (R p)⊆indexedCellUnion (gridCell (dyScale n)) U:=by
    intro p hp θ hθ
    obtain ⟨g,hθg⟩:=Set.mem_iUnion.mp hθ
    obtain ⟨hg',hθg'⟩:=Set.mem_iUnion.mp hθg
    exact Set.mem_iUnion.mpr ⟨directionParent j n g,Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp hg').2,direction_cell_nested hn g hθg'⟩⟩
  have hB:∀p∈P,(R p).card≤C*(2:ℝ)^(-γ*(l:ℝ))*(S p).card:=by
    intro p hp
    exact hS p hp (R p) (Finset.filter_subset _ _) l (fun θ hθ=> (hSing θ (hUnion p hp hθ)).trans
      (Finset.card_le_card (literalSingularScales_subset_set (hUnion p hp) θ j n hn γ)))
  have hEq:∑p∈P,(R p).card=∑g∈U,∑p∈P,((S p).filter fun u=>directionParent j n u=g).card:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.card_eq_sum_card_fiberwise (fun g hg=>(Finset.mem_filter.mp hg).2 : ∀g∈R p,directionParent j n g∈U)]
    apply Finset.sum_congr rfl
    intro g hg
    congr 1
    ext v
    simp [R,hg]
    aesop
  have hLow:(H:ℝ)*U.card ≤ ∑p∈P,((R p).card:ℝ):=by
    rw [←Nat.cast_sum,hEq,Nat.cast_sum]
    calc
      _=∑_g∈U,(H:ℝ):=by simp;ring
      _ ≤ _:=Finset.sum_le_sum (fun g hg=>by exact_mod_cast hW g (hU hg))
  have hUpper:∑p∈P,((R p).card:ℝ) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*∑p∈P,((S p).card:ℝ):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hB
  apply (mul_le_mul_iff_right₀ (show 0<(H:ℝ) by exact_mod_cast hH)).mp
  refine hLow.trans (hUpper.trans ?_)
  have hMass':(∑p∈P,(S p).card:ℝ) ≤ (H:ℝ)*T.card/a:=(le_div_iff₀ ha).mpr (by rw [mul_comm];exact hMass)
  exact (mul_le_mul_of_nonneg_left hMass' (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))).trans_eq (by ring)

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstGridGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

abbrev AffineGridCode (k m:ℕ):=Lattice (k*m)×Lattice k

def affinePairCode {k m:ℕ}(j:ℕ)(p:Param (k+m))(g:Lattice (k*m)):AffineGridCode k m:=
  (g,gridIndex (dyScale j) (coordinateProjection (gridCenter (dyScale j) g) p))

def affineGridFamily {k m:ℕ}(j:ℕ)(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m))):Finset (AffineGridCode k m):=
  P.biUnion fun p=>(S p).image (affinePairCode j p)

lemma affineGridFamily_mem {k m j:ℕ}{P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{c:AffineGridCode k m}:
    c∈affineGridFamily j P S↔∃p∈P,∃g∈S p,affinePairCode j p g=c:=by simp [affineGridFamily]

lemma affineGridFamily_mono {k m j:ℕ}{P Q:Finset (Param (k+m))}{S T:Param (k+m)→Finset (Lattice (k*m))}
    (hP:Q⊆P)(hS:∀p∈Q,T p⊆S p):affineGridFamily j Q T⊆affineGridFamily j P S:=by
  intro c hc
  obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
  exact affineGridFamily_mem.mpr ⟨p,hP hp,g,hS p hp hg,rfl⟩

lemma affineGridFamily_shading_lower {k m j:ℕ}{P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{p:Param (k+m)}(hp:p∈P):
    (S p).card≤(affineGridFamily j P S).card:=by
  rw [←Finset.card_image_of_injective (S p) (show Function.Injective (affinePairCode j p) from fun _ _ h=>congrArg Prod.fst h)]
  unfold affineGridFamily
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨p,hp,hz⟩

lemma projection_parameter_dist_unit {k m:ℕ}(θ φ:Param (k*m))(p:Param (k+m))(hp:p∈unitCube (k+m)):
    dist (coordinateProjection θ p) (coordinateProjection φ p) ≤ (m:ℝ)*dist θ φ:=by
  rw [projection_parts,projection_parts,dist_add_left]
  have H:normalL1 (rightCoord p : Param m)≤(m:ℝ):=by
    unfold normalL1 rightCoord
    calc
      _ ≤ ∑_i:Fin m,(1:ℝ):=Finset.sum_le_sum fun i _=>abs_le.mpr ⟨by linarith [(hp (Fin.natAdd k i)).1],(hp (Fin.natAdd k i)).2⟩
      _=_:=by simp
  exact (slopeApply_dist θ φ (rightCoord p)).trans (mul_le_mul_of_nonneg_right H dist_nonneg)

def affineCodeParent {k m:ℕ}(j n:ℕ)(z:AffineGridCode k m):AffineGridCode k m:=
  (directionParent j n z.1,directionParent j n z.2)

def affineCoarseNeighbors {k m:ℕ}(R:ℤ)(z:AffineGridCode k m):Finset (AffineGridCode k m):=
  (gridNeighbors R z.2).image (fun v=>(z.1,v))

lemma affineCoarseNeighbors_card {k m:ℕ}{R:ℤ}(hR:0≤R)(z:AffineGridCode k m):
    (affineCoarseNeighbors R z).card=(2*R+1).toNat^k:=by
  unfold affineCoarseNeighbors
  rw [Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),gridNeighbors_card hR]

lemma gridNeighbors_mem_reverse {d:ℕ}{R:ℤ}{u v:Lattice d}(h:v∈gridNeighbors R u):
    u∈gridNeighbors R v:=by
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
  refine gridNeighbors_mem fun i=>?_
  have H:=latticeBox_mem.mp hw i
  change |u i-(u i+w i)|≤R
  rw [show u i-(u i+w i)= -w i by ring,abs_neg]
  exact abs_le.mpr H

lemma affineCoarseNeighbors_symm {k m:ℕ}{R:ℤ}{z z':AffineGridCode k m}(h:z'∈affineCoarseNeighbors R z):
    z∈affineCoarseNeighbors R z':=by
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨z.2,gridNeighbors_mem_reverse hv,by simp⟩

/-- Actual coarse affine code of an incident fine pair stays in a
fixed slope-preserving neighborhood of its coarse point/direction
code. No scale-dependent multiplicity. -/
theorem affine_parent_near {k m j n:ℕ}(hn:n≤j)(p:Param (k+m))(hp:p∈unitCube (k+m))
    (g:Lattice (k*m))(hg:∀a,|gridCenter (dyScale j) g a|≤1):
    affineCodeParent j n (affinePairCode j p g)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n (snap (dyScale n) p) (directionParent j n g)):=by
  let θ:=gridCenter (dyScale j) g
  let φ:=gridCenter (dyScale n) (directionParent j n g)
  let q:=snap (dyScale n) p
  have hΔ:=dyScale_pos n
  have hθ:dist θ φ≤dyScale n:=snap_dist hΔ θ
  have hpq:dist p q≤dyScale n:=snap_dist hΔ p
  have H1:=projection_parameter_dist_unit θ φ p hp
  have hφ:∀a,|φ a|≤1:=by
    intro a
    have Hlo:=Int.floor_le (θ a/dyScale n)
    have Hhi:=Int.lt_floor_add_one (θ a/dyScale n)
    have hM:(2:ℝ)^n*dyScale n=1:=by unfold dyScale;rw [inv_pow];exact mul_inv_cancel₀ (show (2:ℝ)^n≠0 by positivity)
    change |(⌊θ a/dyScale n⌋:ℤ)*dyScale n|≤1
    apply abs_le.mpr
    constructor
    · have H:((-(2:ℤ)^n:ℤ):ℝ)≤θ a/dyScale n:=by
        apply (le_div_iff₀ hΔ).mpr
        push_cast
        rw [neg_mul,hM]
        exact (abs_le.mp (hg a)).1
      have H':-(2:ℤ)^n≤⌊θ a/dyScale n⌋:=Int.le_floor.mpr H
      have H'' : -(2:ℝ)^n ≤ (⌊θ a/dyScale n⌋:ℝ):=by exact_mod_cast H'
      have HH:=mul_le_mul_of_nonneg_right H'' hΔ.le
      rwa [neg_mul,hM] at HH
    · have H:=mul_le_mul_of_nonneg_right Hlo hΔ.le
      rw [div_mul_cancel₀ _ hΔ.ne'] at H
      exact H.trans (abs_le.mp (hg a)).2
  have H2:=signed_projection_dist φ hφ p q
  have hD:dist (coordinateProjection θ p) (coordinateProjection φ q) ≤ ((2*m+1:ℕ):ℝ)*dyScale n:=by
    have H:=dist_triangle (coordinateProjection θ p) (coordinateProjection φ p) (coordinateProjection φ q)
    have H1':=H1.trans (mul_le_mul_of_nonneg_left hθ (by positivity))
    have H2':=H2.trans (mul_le_mul_of_nonneg_left hpq (by positivity))
    push_cast
    linarith only [H,H1',H2']
  have hCode:=gridIndex_near hΔ _ _ (2*m+1) hD
  have hNest:directionParent j n (gridIndex (dyScale j) (coordinateProjection θ p))=gridIndex (dyScale n) (coordinateProjection θ p):=by
    exact gridCenter_injective hΔ (snap_nested hn _)
  unfold affineCoarseNeighbors
  refine Finset.mem_image.mpr ⟨gridIndex (dyScale n) (coordinateProjection θ p),gridNeighbors_mem ?_,?_⟩
  · intro a
    exact_mod_cast hCode a
  · exact Prod.ext rfl hNest.symm

lemma zoom_point_unit {d j n:ℕ}(p:Param d):
    (dyScale n)⁻¹ • (p-snap (dyScale n) p)∈unitCube d:=by
  have hδ:=dyScale_pos n
  have hp: p∈gridCell (dyScale n) (gridIndex (dyScale n) p):=(gridCell_iff hδ _ _).mpr rfl
  intro i
  change 0 ≤ (dyScale n)⁻¹*(p i-(gridIndex (dyScale n) p i:ℝ)*dyScale n) ∧
    (dyScale n)⁻¹*(p i-(gridIndex (dyScale n) p i:ℝ)*dyScale n)≤1
  refine ⟨mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr (hp i).1),?_⟩
  have H:p i-(gridIndex (dyScale n) p i:ℝ)*dyScale n≤dyScale n:=by linarith [(hp i).2]
  exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hδ.le)).trans_eq (inv_mul_cancel₀ hδ.ne')

def affineFineZoom {k m:ℕ}(j n:ℕ)(q:Param (k+m))(c:AffineGridCode k m):Param k:=
  (dyScale n)⁻¹ • (gridCenter (dyScale j) c.2-coordinateProjection (gridCenter (dyScale j) c.1) q)

/-- Spatial rescaling only, direction coarsened at δ/Δ as in source
I §5.5. Every zoom incidence has an explicit bounded-neighbor
recovery from each of its incident fine direction labels. -/
theorem affine_zoom_near {k m j n:ℕ}(hn:n≤j)(p:Param (k+m))(q:Param (k+m))(hq:snap (dyScale n) p=q)
    (g:Lattice (k*m)):
    let s:=dyScale (j-n)
    let c:=affinePairCode j p g
    let z:=affinePairCode (j-n) ((dyScale n)⁻¹ • (p-q)) (directionParent j (j-n) g)
    z∈affineCoarseNeighbors (m+2:ℕ) (directionParent j (j-n) g,gridIndex s (affineFineZoom j n q c)):=by
  let Δ:=dyScale n
  let s:=dyScale (j-n)
  let δ:=dyScale j
  let p':=Δ⁻¹ • (p-q)
  let θ:=gridCenter δ g
  let φ:=gridCenter s (directionParent j (j-n) g)
  let c:=affinePairCode j p g
  let z:=affinePairCode (j-n) p' (directionParent j (j-n) g)
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos (j-n)
  have hδ:=dyScale_pos j
  have hE:Δ⁻¹*δ=s:=by unfold Δ δ s;rw [show dyScale j=dyScale n*dyScale (j-n) by rw [←dyScale_mul,Nat.add_sub_of_le hn],←mul_assoc,inv_mul_cancel₀ hΔ.ne',one_mul]
  have hpU:p'∈unitCube (k+m):=by unfold p';rw [←hq];exact zoom_point_unit (j:=j) (n:=n) p
  have hDist:dist θ φ ≤ s:=snap_dist hs θ
  have H0:coordinateProjection θ p'=Δ⁻¹ • (coordinateProjection θ p-coordinateProjection θ q):=by
    change (coordinateProjectionLinear θ) (Δ⁻¹ • (p-q)) =_
    rw [map_smul,map_sub]
    rfl
  have H1:dist (coordinateProjection θ p') (affineFineZoom j n q c)≤ s:=by
    rw [H0]
    change dist (Δ⁻¹ • (coordinateProjection θ p-coordinateProjection θ q)) (Δ⁻¹ • (snap δ (coordinateProjection θ p)-coordinateProjection θ q))≤ s
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hΔ.le),←dist_eq_norm,dist_sub_right]
    exact (mul_le_mul_of_nonneg_left (snap_dist hδ (coordinateProjection θ p)) (inv_nonneg.mpr hΔ.le)).trans_eq hE
  have H2:dist (coordinateProjection φ p') (coordinateProjection θ p') ≤ (m:ℝ)*s:= (projection_parameter_dist_unit φ θ p' hpU).trans (mul_le_mul_of_nonneg_left (by rw [dist_comm];exact hDist) (by positivity))
  have H3:dist (coordinateProjection φ p') (affineFineZoom j n q c)≤((m+1:ℕ):ℝ)*s:=by
    have H:=dist_triangle (coordinateProjection φ p') (coordinateProjection θ p') (affineFineZoom j n q c)
    push_cast
    linarith only [H,H1,H2]
  change z∈affineCoarseNeighbors (m+2:ℕ) (directionParent j (j-n) g,gridIndex s (affineFineZoom j n q c))
  unfold z affinePairCode affineCoarseNeighbors
  refine Finset.mem_image.mpr ⟨_,gridNeighbors_mem (fun i=>?_ ),rfl⟩
  exact_mod_cast gridIndex_near hs _ _ (m+1) H3 i

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstIncidenceCount -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Exact double count with one genuine output cell per fine
incidence. Finite cardinality, not a probability surrogate. -/
theorem finite_fiber_double_count {I J:Type*}(A:Finset I)(B:Finset J)(E:I→Finset J)(K H:ℕ)
    (hE:∀i∈A,E i⊆B)(hH:∀i∈A,H≤(E i).card)(hK:∀j∈B,(A.filter fun i=>j∈E i).card≤K):
    A.card*H≤B.card*K:=by
  have hEq:∑i∈A,(E i).card=∑j∈B,(A.filter fun i=>j∈E i).card:=by
    calc
      _=∑i∈A,∑j∈B,if j∈E i then 1 else 0:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←Finset.sum_filter]
        have H:B.filter (fun j=>j∈E i)=E i:=by ext j;simp only [Finset.mem_filter];exact ⟨And.right,fun hj=>⟨hE i hi hj,hj⟩⟩
        rw [H]
        simp
      _=∑j∈B,∑i∈A,if j∈E i then 1 else 0:=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro j hj
        rw [←Finset.sum_filter]
        simp
  calc
    _=∑_i∈A,H:=by simp
    _ ≤ ∑i∈A,(E i).card:=Finset.sum_le_sum hH
    _=_:=hEq
    _ ≤ ∑_j∈B,K:=Finset.sum_le_sum hK
    _=_:=by simp

def affineNeighborhoodCount {k m:ℕ}(j n:ℕ)(R:ℤ)(F:Finset (AffineGridCode k m))(z:AffineGridCode k m):ℕ:=
  (F.filter fun c=>affineCodeParent j n c∈affineCoarseNeighbors R z).card

/-- Coarse cells with many fine cells pay for their total number,
because actual coarse neighborhoods have fixed bounded overlap. -/
theorem coarse_affine_total_count {k m j n:ℕ}(R:ℤ)(hR:0≤R)(G F:Finset (AffineGridCode k m))(N:ℕ)
    (hN:∀z∈G,N≤affineNeighborhoodCount j n R F z):
    G.card*N≤F.card*(2*R+1).toNat^k:=by
  refine finite_fiber_double_count G F (fun z=>F.filter fun c=>affineCodeParent j n c∈affineCoarseNeighbors R z) _ N
    (fun _ _=>Finset.filter_subset _ _) hN ?_
  intro c hc
  refine (Finset.card_le_card (t:=affineCoarseNeighbors R (affineCodeParent j n c)) ?_).trans_eq (affineCoarseNeighbors_card hR _)
  intro z hz
  simp only [Finset.mem_filter] at hz
  exact affineCoarseNeighbors_symm hz.2.2

/-- A set of fine cells inside a fixed coarse point cube is paid
for by all of that cube's coarse shading labels. -/
theorem coarse_affine_local_upper {k m j n:ℕ}(hn:n≤j)(q:Param (k+m))(P:Finset (Param (k+m)))
    (hBox:∀p∈P,p∈unitCube (k+m))(hq:∀p∈P,snap (dyScale n) p=q)
    (S:Param (k+m)→Finset (Lattice (k*m)))(T:Finset (Lattice (k*m)))
    (hDir:∀p∈P,∀g∈S p,∀a,|gridCenter (dyScale j) g a|≤1)
    (hT:∀p∈P,∀g∈S p,directionParent j n g∈T)
    (F:Finset (AffineGridCode k m))(hF:affineGridFamily j P S⊆F)(N:ℕ)
    (hN:∀g∈T,affineNeighborhoodCount j n (2*m+2:ℕ) F (affinePairCode n q g)≤N):
    (affineGridFamily j P S).card≤T.card*N:=by
  let Z:=T.biUnion fun g=>F.filter fun c=>affineCodeParent j n c∈affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n q g)
  have hSub:affineGridFamily j P S⊆Z:=by
    intro c hc
    obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    refine Finset.mem_biUnion.mpr ⟨directionParent j n g,hT p hp g hg,Finset.mem_filter.mpr ⟨hF hc,?_⟩⟩
    simpa only [hq p hp] using affine_parent_near hn p (hBox p hp) g (hDir p hp g hg)
  calc
    _ ≤ Z.card:=Finset.card_le_card hSub
    _ ≤ ∑g∈T,(F.filter fun c=>affineCodeParent j n c∈affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n q g)).card:=Finset.card_biUnion_le
    _ ≤ ∑_g∈T,N:=Finset.sum_le_sum hN
    _=_:=by simp

/-- Actual local zoomed-shading lower count. Each child direction
of every chosen zoomed incident affine cell is an actual original
fine incidence; bounded multiplicity is precisely the previous
geometric zoom recovery lemma. -/
theorem affine_zoom_local_lower {k m j n:ℕ}(hn:n≤j)(q:Param (k+m))(P:Finset (Param (k+m)))
    (hq:∀p∈P,snap (dyScale n) p=q)(S T:Param (k+m)→Finset (Lattice (k*m)))
    (H:ℕ)(hT:∀p∈P,∀g∈T p,H≤((S p).filter fun v=>directionParent j (j-n) v=g).card):
    let f:=fun p:Param (k+m)=>(dyScale n)⁻¹ • (p-q)
    let P':=P.image f
    let T':=fun p:Param (k+m)=>T (q+dyScale n • p)
    (affineGridFamily (j-n) P' T').card*H ≤ (affineGridFamily j P S).card*(2*m+5)^k:=by
  let f:=fun p:Param (k+m)=>(dyScale n)⁻¹ • (p-q)
  let P':=P.image f
  let T':=fun p:Param (k+m)=>T (q+dyScale n • p)
  let B:=affineGridFamily j P S
  let A:=affineGridFamily (j-n) P' T'
  let r:ℤ:=(m:ℤ)+2
  have hinv:∀p,q+dyScale n • f p=p:=by
    intro p
    unfold f
    rw [smul_smul,mul_inv_cancel₀ (dyScale_pos n).ne',one_smul]
    abel
  have hChoice:∀z:AffineGridCode k m,∃p:Param (k+m),z∈A→p∈P∧z.1∈T p∧affinePairCode (j-n) (f p) z.1=z:=by
    intro z
    by_cases hz:z∈A
    · obtain ⟨p',hp',g,hg,he⟩:=affineGridFamily_mem.mp hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hp'
      dsimp [T'] at hg
      rw [hinv p] at hg
      have hg':g=z.1:=congrArg Prod.fst he
      exact ⟨p,fun _=>⟨hp,hg' ▸ hg,hg' ▸ he⟩⟩
    · exact ⟨0,fun hc=>(hz hc).elim⟩
  choose p hp using hChoice
  let E:=fun z=>((S (p z)).filter fun g=>directionParent j (j-n) g=z.1).image (affinePairCode j (p z))
  have hE:∀z∈A,E z⊆B:=by
    intro z hz c hc
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hc
    exact affineGridFamily_mem.mpr ⟨p z,(hp z hz).1,g,(Finset.mem_filter.mp hg).1,rfl⟩
  have hH:∀z∈A,H≤(E z).card:=by
    intro z hz
    unfold E
    rw [Finset.card_image_of_injective _ (fun _ _ he=>congrArg Prod.fst he)]
    exact hT _ (hp z hz).1 _ (hp z hz).2.1
  refine finite_fiber_double_count A B E (((2:ℕ)*m+5)^k) H hE hH ?_
  intro c hc
  let C:=affineCoarseNeighbors r (directionParent j (j-n) c.1,gridIndex (dyScale (j-n)) (affineFineZoom j n q c))
  refine (Finset.card_le_card (t:=C) ?_).trans_eq (by unfold C;rw [affineCoarseNeighbors_card (by unfold r;positivity)];unfold r;congr 1)
  intro z hzz
  simp only [Finset.mem_filter] at hzz
  have hzA:z∈A:=hzz.1
  obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hzz.2
  have H1:=affine_zoom_near hn (p z) q (hq _ (hp z hzA).1) g
  have hg':directionParent j (j-n) g=z.1:=(Finset.mem_filter.mp hg).2
  dsimp at H1
  rw [hg',(hp z hzA).2.2] at H1
  simpa [C,affinePairCode,r,hg'] using H1

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstSelection -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Finite category pigeonhole retaining at least one reciprocal
category-count fraction of a finite set. -/
theorem finite_category_select {I J:Type*}(P:Finset I)(B:Finset J)(f:I→J)(hB:B.Nonempty)(hf:∀p∈P,f p∈B):
    ∃q∈B,P.card≤B.card*(P.filter fun p=>f p=q).card:=by
  obtain ⟨q,hq,hMax⟩:=Finset.exists_max_image B (fun q=>(P.filter fun p=>f p=q).card) hB
  refine ⟨q,hq,?_⟩
  calc
    _=∑r∈B,(P.filter fun p=>f p=r).card:=Finset.card_eq_sum_card_fiberwise hf
    _ ≤ ∑_r∈B,(P.filter fun p=>f p=q).card:=Finset.sum_le_sum hMax
    _=_:=by simp

/-- Actual balanced subset under a finite label map, with equal
nonzero child cardinalities and an exact logarithmic loss. -/
theorem select_balanced_fibers {I J:Type*}(S:Finset I)(f:I→J)(N:ℕ)(hS:S.Nonempty)(hN:S.card≤2^N):
    ∃U⊆S,∃q≤N, U.Nonempty∧
      (∀g∈U.image f,(U.filter fun x=>f x=g).card=2^q)∧
      S.card≤2*(N+1)*U.card:=by
  let P:Finset Unit:={()}
  obtain ⟨V,hV,q,hq,hM,hMass⟩:=actual_almost_cover P (fun _=>S) f N (by simpa [P] using hN)
  have hM':∀g∈V,2^q≤(S.filter fun x=>f x=g).card:=fun g hg=>by simpa [P] using (hM g hg).1
  have hChoose:∀g:J,∃W:Finset I,g∈V→W⊆S.filter (fun x=>f x=g)∧W.card=2^q:=by
    intro g
    by_cases hg:g∈V
    · obtain ⟨W,hW,hC⟩:=Finset.exists_subset_card_eq (hM' g hg)
      exact ⟨W,fun _=>⟨hW,hC⟩⟩
    · exact ⟨∅,fun h=>(hg h).elim⟩
  choose W hW using hChoose
  let U:=V.biUnion W
  have hSub:U⊆S:=fun x hx=>by
    obtain ⟨g,hg,hx⟩:=Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ((hW g hg).1 hx)).1
  have hUV:U.image f=V:=by
    ext g
    constructor
    · intro hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hg
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      rwa [←(Finset.mem_filter.mp ((hW v hv).1 hx)).2] at hv
    · intro hg
      have hC:0<(W g).card:=by rw [(hW g hg).2];positivity
      obtain ⟨x,hx⟩:=Finset.card_pos.mp hC
      exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨g,hg,hx⟩,(Finset.mem_filter.mp ((hW g hg).1 hx)).2⟩
  have hFib:∀g∈V,U.filter (fun x=>f x=g)=W g:=by
    intro g hg
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hfx⟩:=Finset.mem_filter.mp hx
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      have he:v=g:=(Finset.mem_filter.mp ((hW v hv).1 hx)).2.symm.trans hfx
      rwa [←he]
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨g,hg,hx⟩,(Finset.mem_filter.mp ((hW g hg).1 hx)).2⟩
  have hCount:U.card=V.card*2^q:=by
    rw [Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_image_of_mem f hx),hUV]
    calc
      _=∑_g∈V,2^q:=Finset.sum_congr rfl fun g hg=>by rw [hFib g hg,(hW g hg).2]
      _=_:=by simp
  have hRet:S.card≤2*(N+1)*U.card:=by
    have H:(S.card:ℝ) ≤ (2*((N:ℝ)+1))*((2^q:ℕ):ℝ)*V.card:=by simpa [P] using hMass
    have H':(S.card:ℝ)≤(2*((N:ℝ)+1))*(U.card:ℝ):=H.trans_eq (by rw [hCount];push_cast;ring)
    exact_mod_cast H'
  refine ⟨U,hSub,q,hq,?_,?_,hRet⟩
  · exact Finset.card_pos.mp (by
      by_contra! h
      have he:U.card=0:=by omega
      rw [he,mul_zero] at hRet
      exact (Nat.not_le_of_lt hS.card_pos) hRet)
  · rw [hUV]
    exact fun g hg=> (congrArg Finset.card (hFib g hg)).trans (hW g hg).2

/-- Two-level balancing, preserving every chosen parent fiber, with
dyadic common parent count and common child count. This is the
uniformity step in source I 5.5.1, proved as an actual finite trim. -/
theorem balance_shading_family {I J H:Type*}(P:Finset I)(S:I→Finset J)(f:J→H)(N:ℕ)
    (hP:∀p∈P,(S p).Nonempty∧(S p).card≤2^N):
    ∃Q⊆P,∃U:I→Finset J,∃a≤N,∃b≤N,
      P.card≤(N+1)^2*Q.card∧
      (∀p∈Q,U p⊆S p∧(U p).card=2^a*2^b∧
        (∀g∈(U p).image f,((U p).filter fun x=>f x=g).card=2^a)∧
        (S p).card≤4*(N+1)*(U p).card):=by
  have hChoose:∀p:I,∃V:Finset J,∃a:ℕ,p∈P→V⊆S p∧a≤N∧V.Nonempty∧
      (∀g∈V.image f,(V.filter fun x=>f x=g).card=2^a)∧(S p).card≤2*(N+1)*V.card:=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨V,hV,a,ha,hVN,hFib,hRet⟩:=select_balanced_fibers (S p) f N (hP p hp).1 (hP p hp).2
      exact ⟨V,a,fun _=>⟨hV,ha,hVN,hFib,hRet⟩⟩
    · exact ⟨∅,0,fun h=>(hp h).elim⟩
  choose V a hVa using hChoose
  let lab:=fun p=> (a p,Nat.log 2 ((V p).image f).card)
  let B:=Finset.range (N+1)×ˢFinset.range (N+1)
  have hMaps:∀p∈P,lab p∈B:=by
    intro p hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hVa p hp).2.1),?_⟩
    have H:((V p).image f).card≤2^N:=Finset.card_image_le.trans ((Finset.card_le_card (hVa p hp).1).trans (hP p hp).2)
    apply Finset.mem_range.mpr
    have H1:=Nat.log_monotone (b:=2) H
    rw [Nat.log_pow (by norm_num)] at H1
    exact Nat.lt_succ_of_le H1
  obtain ⟨z,hz,hQ⟩:=finite_category_select P B lab ⟨(0,0),by simp [B]⟩ hMaps
  let Q:=P.filter fun p=>lab p=z
  have hQP:Q⊆P:=Finset.filter_subset _ _
  have hzA:z.1≤N:=by have H:=Finset.mem_range.mp (Finset.mem_product.mp hz).1;omega
  have hzB:z.2≤N:=by have H:=Finset.mem_range.mp (Finset.mem_product.mp hz).2;omega
  have hProfile:∀p∈Q,a p=z.1∧2^z.2≤((V p).image f).card∧((V p).image f).card<2^(z.2+1):=by
    intro p hp
    have he:=Finset.mem_filter.mp hp |>.2
    have hPos:0<((V p).image f).card:=Finset.card_pos.mpr ((hVa p (hQP hp)).2.2.1.image _)
    have hLog:=congrArg (fun u:ℕ×ℕ=>u.2) he
    change Nat.log 2 ((V p).image f).card=z.2 at hLog
    exact ⟨congrArg Prod.fst he,(Nat.log_eq_iff (Or.inr ⟨by norm_num,hPos.ne'⟩)).mp hLog⟩
  have hTrim:∀p:I,∃W:Finset H,p∈Q→W⊆(V p).image f∧W.card=2^z.2:=by
    intro p
    by_cases hp:p∈Q
    · obtain ⟨W,hW,hC⟩:=Finset.exists_subset_card_eq (hProfile p hp).2.1
      exact ⟨W,fun _=>⟨hW,hC⟩⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose W hW using hTrim
  let U:=fun p=>(V p).filter fun x=> f x∈W p
  have hU:∀p∈Q,(U p).image f=W p:=by
    intro p hp
    ext g
    constructor
    · intro hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hg
      exact (Finset.mem_filter.mp hx).2
    · intro hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ((hW p hp).1 hg)
      -- replace the witness membership, not the selected label.
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hg⟩,rfl⟩
  have hFib:∀p∈Q,∀g∈W p,(U p).filter (fun x=>f x=g)=(V p).filter (fun x=>f x=g):=by
    intro p hp g hg
    ext x
    simp [U,hg]
    aesop
  refine ⟨Q,hQP,U,z.1,hzA,z.2,hzB,?_,?_⟩
  · have hDE:(fun p:I=>Classical.propDecidable (lab p=z))=(inferInstance:DecidablePred (fun p:I=>lab p=z)):=Subsingleton.elim _ _
    rw [hDE] at hQ
    simpa [B,Q,pow_two] using hQ
  · intro p hp
    have hP':=hQP hp
    have hA:∀g∈W p,((U p).filter fun x=>f x=g).card=2^z.1:=by
      intro g hg
      rw [hFib p hp g hg,(hVa p hP').2.2.2.1 g ((hW p hp).1 hg),(hProfile p hp).1]
    have hCount:(U p).card=2^z.1*2^z.2:=by
      rw [Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_image_of_mem f hx),hU p hp]
      calc
        _=∑_g∈W p,2^z.1:=Finset.sum_congr rfl (hA)
        _=_:=by simp [(hW p hp).2];ring
    have hCountV:(V p).card=((V p).image f).card*2^z.1:=by
      rw [Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_image_of_mem f hx)]
      calc
        _=∑_g∈(V p).image f,2^z.1:=Finset.sum_congr rfl fun g hg=>by rw [(hVa p hP').2.2.2.1 g hg,(hProfile p hp).1]
        _=_:=by simp
    have hBound:(V p).card≤2*(U p).card:=by
      rw [hCountV,hCount,pow_succ] at *
      have H:((V p).image f).card≤2^z.2*2:= (hProfile p hp).2.2.le
      nlinarith only [Nat.mul_le_mul_right (2^z.1) H]
    refine ⟨(Finset.filter_subset _ _).trans (hVa p hP').1,hCount,?_,?_⟩
    · rw [hU p hp]
      exact hA
    · exact ((hVa p hP').2.2.2.2.trans (Nat.mul_le_mul_left _ hBound)).trans_eq (by ring)

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstPopular -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual finite popular-fiber extraction with integer retention
ratios. A positive original mass lower bound prevents empty retained
fibers without hidden rounding conventions. -/
theorem finite_popular_count {I:Type*}(P:Finset I)(f:I→ℕ)(M A:ℕ)(hM:0 < M)(hA:0 < A)
    (hTop:∀p∈P,f p≤M)(hTotal:P.card*M≤A*(∑p∈P,f p)):
    let Q:=P.filter fun p=>M≤2*A*f p
    P.card≤2*A*Q.card∧∀p∈Q,0 < f p∧M≤2*A*f p:=by
  let Q:=P.filter fun p=>M≤2*A*f p
  have hQ:Q⊆P:=Finset.filter_subset _ _
  have H:2*A*(∑p∈P,f p)≤(2*A*M)*Q.card+M*P.card:=by
    rw [Finset.mul_sum]
    calc
      _≤∑p∈P,((if p∈Q then 2*A*M else 0)+M):=by
        apply Finset.sum_le_sum
        intro p hp
        by_cases h:p∈Q
        · simp only [if_pos h]
          exact (Nat.mul_le_mul_left _ (hTop p hp)).trans (Nat.le_add_right _ _)
        · have H:¬M≤2*A*f p:=fun hh=>h (Finset.mem_filter.mpr ⟨hp,hh⟩)
          simp only [if_neg h,zero_add]
          omega
      _=_:=by
        rw [Finset.sum_add_distrib,←Finset.sum_filter]
        have he:P.filter (fun p=>p∈Q)=Q:=by ext p;simp;exact fun hp=>hQ hp
        rw [he]
        simp
        ring
  refine ⟨?_,?_⟩
  · have HM: M*P.card≤M*(2*A*Q.card):=by nlinarith only [H,hTotal]
    exact (Nat.le_of_mul_le_mul_left HM hM)
  · intro p hp
    have H':M≤2*A*f p:= (Finset.mem_filter.mp hp).2
    refine ⟨?_,H'⟩
    by_contra! h
    change f p ≤ 0 at h
    have he:f p=0:=by omega
    simp [he] at H'
    omega

/-- Select a common positive dyadic occupancy profile on an actual
point-label incidence relation, retaining a reciprocal polynomial
fraction of BOTH its points and each selected point's labels. -/
theorem common_incidence_profile {I J:Type*}(P:Finset I)(S:I→Finset J)(f:I→J→ℕ)
    (M N:ℕ)(hM:0<M)(hCard:∀p∈P,M≤(S p).card∧(S p).card≤2*M)
    (hf:∀p∈P,∀g∈S p,0<f p g∧f p g≤2^N):
    ∃Q⊆P,∃q≤N,∃T:I→Finset J,
      P.card≤4*(N+1)*Q.card∧
      (∀p∈Q,T p⊆S p∧(S p).card≤4*(N+1)*(T p).card∧(T p).Nonempty∧
        ∀g∈T p,2^q≤f p g∧f p g<2^(q+1)):=by
  let A:=P.biUnion fun p=>(S p).image (fun g=>(p,g))
  have hA:∀z∈A,z.1∈P∧z.2∈S z.1:=by
    intro z hz
    obtain ⟨p,hp,he⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp he
    exact ⟨hp,hg⟩
  have hEq:A.card=∑p∈P,(S p).card:=by
    unfold A
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p hp
      exact Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)
    · intro p hp q hq hne
      rw [Function.onFun,Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨g',hg',he⟩:=Finset.mem_image.mp hz'
      exact hne (congrArg Prod.fst he).symm
  obtain ⟨q,hq,hBin⟩:=dyadic_weighted_bin A (fun z=>f z.1 z.2) (fun _=>1) N
    (fun z hz=>hf _ (hA z hz).1 _ (hA z hz).2)
  let T:=fun p=>(S p).filter fun g=>Nat.log 2 (f p g)=q
  let A':=A.filter fun z=>Nat.log 2 (f z.1 z.2)=q
  have hEq':A'.card=∑p∈P,(T p).card:=by
    have H:A'=P.biUnion fun p=>(T p).image (fun g=>(p,g)):=by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,hz'⟩:=Finset.mem_filter.mp hz
        obtain ⟨p,hp⟩:=hA z hz
        exact Finset.mem_biUnion.mpr ⟨z.1,p,Finset.mem_image.mpr ⟨z.2,Finset.mem_filter.mpr ⟨hp,hz'⟩,Prod.eta z⟩⟩
      · intro hz
        obtain ⟨p,hp,hz⟩:=Finset.mem_biUnion.mp hz
        obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨g,(Finset.mem_filter.mp hg).1,rfl⟩⟩,(Finset.mem_filter.mp hg).2⟩
    rw [H,Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p hp
      exact Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)
    · intro p hp q hq hne
      rw [Function.onFun,Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨g',hg',he⟩:=Finset.mem_image.mp hz'
      exact hne (congrArg Prod.fst he).symm
  have hSum:P.card*M≤∑p∈P,(S p).card:=by
    calc
      _=∑_p∈P,M:=by simp
      _ ≤ _:=Finset.sum_le_sum (fun p hp=>(hCard p hp).1)
  have hBin':A.card≤(N+1)*A'.card:=by
    have H:(A.card:ℝ) ≤ ((N:ℝ)+1)*A'.card:=by simpa [A'] using hBin
    exact_mod_cast H
  have hTotal:P.card*(2*M)≤(2*(N+1))*(∑p∈P,(T p).card):=by
    rw [←hEq'] 
    have HH:=hSum.trans_eq hEq.symm
    nlinarith only [HH,hBin']
  let Q:=P.filter fun p=>2*M ≤ 2*(2*(N+1))*(T p).card
  have hQ:Q⊆P:=Finset.filter_subset _ _
  have ⟨hRet,hPop⟩:=finite_popular_count P (fun p=>(T p).card) (2*M) (2*(N+1)) (by positivity) (by positivity)
    (fun p hp=>(Finset.card_le_card (Finset.filter_subset _ _)).trans (hCard p hp).2) hTotal
  refine ⟨Q,hQ,q,hq,T,?_,?_⟩
  · simpa only [show 4*(N+1)=2*(2*(N+1)) by ring] using hRet
  · intro p hp
    have H:=hPop p hp
    refine ⟨Finset.filter_subset _ _,(hCard p (hQ hp)).2.trans (by simpa only [show 4*(N+1)=2*(2*(N+1)) by ring] using H.2),Finset.card_pos.mp H.1,?_⟩
    intro g hg
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, (hf p (hQ hp) g (Finset.mem_filter.mp hg).1).1.ne'⟩)).mp (Finset.mem_filter.mp hg).2

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstCoarseSelect -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def pointFiber {d:ℕ}(n:ℕ)(P:Finset (Param d))(q:Param d):Finset (Param d):=P.filter fun p=>snap (dyScale n) p=q

def coarsePoints {d:ℕ}(n:ℕ)(P:Finset (Param d)):Finset (Param d):=P.image (snap (dyScale n))

lemma pointFiber_nonempty {d n:ℕ}{P:Finset (Param d)}{q:Param d}(hq:q∈coarsePoints n P):
    (pointFiber n P q).Nonempty:=by
  obtain ⟨p,hp,h⟩:=Finset.mem_image.mp hq
  exact ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩
lemma pointFiber_card_sum {d n:ℕ}(P:Finset (Param d)):
    ∑q∈coarsePoints n P,(pointFiber n P q).card=P.card:=
  (Finset.card_eq_sum_card_fiberwise (fun p hp=>Finset.mem_image_of_mem _ hp)).symm

lemma count_shadings_upper {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))(n:ℕ):
    (affineGridFamily n P S).card≤∑p∈P,(S p).card:=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun p hp=>Finset.card_image_le))

/-- Coarse direction selection from the original affine incidences,
all with common dyadic occupancy and common two-level shading
profile. Constants are explicit polynomials in N. This is the
coarse half of source I Proposition 5.1. -/
theorem actual_furst_coarse_select {k m j n a:ℕ}(hn:n≤j)(ha:a≤n)
    (P:Finset (Param (k+m)))(hBox:∀p∈P,p∈unitCube (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))(M N:ℕ)(hM:0<M)
    (hS:∀p∈P,(S p).card=M)(hDir:∀p∈P,∀g∈S p,∀v,|gridCenter (dyScale j) g v|≤1)
    (hN:P.card*M≤2^N):
    ∃Q⊆coarsePoints n P,∃T:Param (k+m)→Finset (Lattice (k*m)),∃H:Param (k+m)→ℕ,
    ∃Mc L Oc:ℕ,0<Mc∧0<L∧0<Oc∧
      (coarsePoints n P).card≤4*(N+1)^4*Q.card∧
      (∀q∈Q,0<H q∧(T q).card=Mc∧
        (∀g∈T q,H q≤∑p∈pointFiber n P q,((S p).filter fun v=>directionParent j n v=g).card)∧
        (pointFiber n P q).card*M≤32*(N+1)^3*H q*Mc∧
        (∀g∈(T q).image (directionParent n a),((T q).filter fun v=>directionParent n a v=g).card=L)∧
        (∀g∈T q,Oc≤affineNeighborhoodCount j n (2*m+2:ℕ) (affineGridFamily j P S) (affinePairCode n q g)∧
                 affineNeighborhoodCount j n (2*m+2:ℕ) (affineGridFamily j P S) (affinePairCode n q g)<2*Oc)∧
        (∀g∈T q,∃p∈pointFiber n P q,∃v∈S p,directionParent j n v=g)):=by
  have hDE:(fun a b:Lattice (k*m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Lattice (k*m))):=Subsingleton.elim _ _
  let B:=coarsePoints n P
  let R:=fun q=>pointFiber n P q
  let f:=directionParent (d:=k*m) j n
  have hRS:∀q∈B,R q⊆P:=fun _ _=>Finset.filter_subset _ _
  have hCount:∀q∈B,∑p∈R q,(S p).card=(R q).card*M:=by
    intro q hq
    rw [Finset.sum_congr rfl (fun p hp=>hS p (hRS q hq hp))]
    simp
  have hBound:∀q∈B,∑p∈R q,(S p).card≤2^N:=fun q hq=>(hCount q hq).trans_le ((Nat.mul_le_mul_right M (Finset.card_le_card (hRS q hq))).trans hN)
  have hChoice:∀q:Param (k+m),∃T0:Finset (Lattice (k*m)),∃H:ℕ,q∈B→
      T0⊆((R q).biUnion S).image f∧0<H∧(∀g∈T0,H≤∑p∈R q,((S p).filter fun v=>f v=g).card)∧
      (R q).card*M≤2*(N+1)*H*T0.card:=by
    intro q
    by_cases hq:q∈B
    · obtain ⟨T0,hT0,r,hr,hProf,hMass⟩:=actual_almost_cover (R q) S f N (hBound q hq)
      rw [hDE] at hT0
      refine ⟨T0,2^r,fun _=>⟨hT0,by positivity,?_,?_⟩⟩
      · intro g hg
        have H:=(hProf g hg).1
        dsimp only at H
        have hPred:(fun v:Lattice (k*m)=>Classical.propDecidable (f v=g))=(inferInstance:DecidablePred (fun v:Lattice (k*m)=>f v=g)):=Subsingleton.elim _ _
        rw [hPred] at H
        exact H
      · have H:(∑p∈R q,(S p).card:ℝ)=(R q).card*M:=by
          rw [←Nat.cast_sum,hCount q hq,Nat.cast_mul]
        rw [H] at hMass
        exact_mod_cast hMass
    · exact ⟨∅,1,fun h=>(hq h).elim⟩
  choose T0 H hT0 using hChoice
  have hT0card:∀q∈B,0<(T0 q).card∧(T0 q).card≤2^N:=by
    intro q hq
    have H1:0<(R q).card:=(pointFiber_nonempty hq).card_pos
    have H2:= (hT0 q hq).2.2.2
    refine ⟨?_,?_⟩
    · by_cases he:(T0 q).card=0
      · rw [he,mul_zero] at H2
        exact False.elim ((Nat.not_le_of_lt (Nat.mul_pos H1 hM)) H2)
      · exact Nat.pos_of_ne_zero he
    · exact (Finset.card_le_card (hT0 q hq).1).trans (Finset.card_image_le.trans (Finset.card_biUnion_le.trans (hBound q hq)))
  obtain ⟨r,hr,hB0⟩:=dyadic_weighted_bin B (fun q=>(T0 q).card) (fun _=>1) N hT0card
  let B0:=B.filter fun q=>Nat.log 2 (T0 q).card=r
  have hB0B:B0⊆B:=Finset.filter_subset _ _
  have hRet0:B.card≤(N+1)*B0.card:=by
    have H:(B.card:ℝ)≤((N:ℝ)+1)*B0.card:=by simpa [B0] using hB0
    exact_mod_cast H
  have hProf0:∀q∈B0,2^r≤(T0 q).card∧(T0 q).card≤2*2^r:=by
    intro q hq
    obtain ⟨h1,h2⟩:=(Nat.log_eq_iff (Or.inr ⟨by norm_num,(hT0card q (hB0B hq)).1.ne'⟩)).mp (Finset.mem_filter.mp hq).2
    exact ⟨h1,by rw [pow_succ] at h2;exact h2.le.trans_eq (Nat.mul_comm _ _)⟩
  let F:=affineGridFamily j P S
  let occ:=fun (q:Param (k+m)) (g:Lattice (k*m))=>affineNeighborhoodCount j n (2*m+2:ℕ) F (affinePairCode n q g)
  have hOcc:∀q∈B0,∀g∈T0 q,0<occ q g∧occ q g≤2^N:=by
    intro q hq g hg
    obtain ⟨v,hv,hvg⟩:=Finset.mem_image.mp ((hT0 q (hB0B hq)).1 hg)
    obtain ⟨p,hp,hvp⟩:=Finset.mem_biUnion.mp hv
    have hpP:=hRS q (hB0B hq) hp
    have H:=affine_parent_near hn p (hBox p hpP) v (hDir p hpP v hvp)
    have H':snap (dyScale n) p=q:=(Finset.mem_filter.mp hp).2
    change directionParent j n v=g at hvg
    rw [H',hvg] at H
    have hMem:affinePairCode j p v∈F:=affineGridFamily_mem.mpr ⟨p,hpP,v,hvp,rfl⟩
    refine ⟨Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨hMem,H⟩⟩,?_⟩
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ((count_shadings_upper P S j).trans ?_)
    rw [Finset.sum_congr rfl hS]
    simpa using hN
  obtain ⟨B1,hB1,q,hq,T1,hRet1,hT1⟩:=common_incidence_profile B0 T0 occ (2^r) N (by positivity) hProf0 hOcc
  have hT1N:∀p∈B1,(T1 p).Nonempty∧(T1 p).card≤2^N:=fun p hp=>⟨(hT1 p hp).2.2.1,
    (Finset.card_le_card (hT1 p hp).1).trans (hT0card p (hB0B (hB1 hp))).2⟩
  obtain ⟨Q,hQ,T,x,hx,y,hy,hRet2,hT⟩:=balance_shading_family B1 T1 (directionParent n a) N hT1N
  rw [hDE] at hT
  let Mc:=2^x*2^y
  let L:=2^x
  let Oc:=2^q
  have hQB:Q⊆B:=hQ.trans (hB1.trans hB0B)
  refine ⟨Q,hQB,T,H,Mc,L,Oc,by positivity,by positivity,by positivity,?_,?_⟩
  · have H:=hRet0.trans (Nat.mul_le_mul_left _ (hRet1.trans (Nat.mul_le_mul_left _ hRet2)))
    exact H.trans_eq (by ring)
  · intro p hp
    have hpB1:=hQ hp
    have hTsub: T p⊆T0 p:=(hT p hp).1.trans (hT1 p hpB1).1
    have hRetT:(T0 p).card≤16*(N+1)^2*Mc:=by
      have H:=(hT1 p hpB1).2.1.trans (Nat.mul_le_mul_left _ (hT p hp).2.2.2)
      rw [(hT p hp).2.1] at H
      exact H.trans_eq (by unfold Mc;ring)
    refine ⟨(hT0 p (hQB hp)).2.1,(hT p hp).2.1,fun g hg=>(hT0 p (hQB hp)).2.2.1 g (hTsub hg),?_,?_,?_,?_⟩
    · have H:=(hT0 p (hQB hp)).2.2.2.trans (Nat.mul_le_mul_left _ hRetT)
      exact H.trans_eq (by ring)
    · intro g hg
      have H:=(hT p hp).2.2.1 g hg
      have hPred:(fun v:Lattice (k*m)=>Classical.propDecidable (directionParent n a v=g))=(inferInstance:DecidablePred (fun v:Lattice (k*m)=>directionParent n a v=g)):=Subsingleton.elim _ _
      rw [hPred] at H
      exact H
    · intro g hg
      obtain ⟨h1,h2⟩:=(hT1 p hpB1).2.2.2 g ((hT p hp).1 hg)
      exact ⟨h1,by unfold Oc;rw [pow_succ] at h2; exact h2.trans_le (Nat.mul_comm _ _).le⟩
    · intro g hg
      obtain ⟨v,hv,hvg⟩:=Finset.mem_image.mp ((hT0 p (hQB hp)).1 (hTsub hg))
      obtain ⟨z,hz,hvz⟩:=Finset.mem_biUnion.mp hv
      exact ⟨z,hz,v,hvz,hvg⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstFineRefine -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma directionGridSpread_restrict {k m j:ℕ}{S T:Finset (Lattice (k*m))}{γ C:ℝ}(hC:0≤C)
    (hT:T⊆S)(A:ℝ)(hA:0≤A)(hCard:(S.card:ℝ)≤A*T.card)(hS:directionGridSpread j S γ C):
    directionGridSpread j T γ (A*C):=by
  intro U hU l hSing
  refine (hS U (hU.trans hT) l hSing).trans ?_
  exact (mul_le_mul_of_nonneg_left hCard (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))).trans_eq (by ring)

def fineCommonSize (M A:ℕ):ℕ:=max 1 (M/(2*A))

lemma fineCommonSize_pos (M A:ℕ):0<fineCommonSize M A:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
lemma fineCommonSize_lower (M A:ℕ)(hA:0<A):M≤4*A*fineCommonSize M A:=by
  have H:=Nat.div_add_mod M (2*A)
  have Hrem:=Nat.mod_lt M (show 0<2*A by positivity)
  have H1:M/(2*A)≤fineCommonSize M A:=le_max_right _ _
  have H2:1≤fineCommonSize M A:=le_max_left _ _
  have H3:=Nat.mul_le_mul_left (2*A) H1
  have H4:=Nat.mul_le_mul_left (2*A) H2
  nlinarith only [H,Hrem,H3,H4]
lemma fineCommonSize_le {M A Z:ℕ}(hZ:0<Z)(H:M≤2*A*Z):fineCommonSize M A≤Z:=
  max_le (Nat.succ_le_of_lt hZ) (Nat.div_le_of_le_mul H)

/-- Original fine shadings restricted to an almost-cover coarse
family. Every selected point has the SAME positive shading size,
and the point and shading losses are separately explicit. -/
theorem actual_furst_fine_refine {k m j n:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (T:Finset (Lattice (k*m)))(M H A:ℕ)(hM:0<M)(hA:0<A)
    (hS:∀p∈P,(S p).card=M)
    (hH:∀g∈T,H≤∑p∈P,((S p).filter fun v=>directionParent j n v=g).card)
    (hRet:P.card*M≤A*H*T.card):
    ∃Q⊆P,∃S':Param (k+m)→Finset (Lattice (k*m)),
    P.card≤2*A*Q.card∧(∀p∈Q,S' p⊆S p∧(S' p).card=fineCommonSize M A∧∀g∈S' p,directionParent j n g∈T):=by
  let U:=fun p=>(S p).filter fun g=>directionParent j n g∈T
  have hSum:∑p∈P,(U p).card=∑g∈T,∑p∈P,((S p).filter fun v=>directionParent j n v=g).card:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.card_eq_sum_card_fiberwise (fun g hg=>(Finset.mem_filter.mp hg).2 : ∀g∈U p,directionParent j n g∈T)]
    apply Finset.sum_congr rfl
    intro g hg
    congr 1
    ext v
    simp [U,hg]
    aesop
  have hLow:H*T.card≤∑p∈P,(U p).card:=by
    rw [hSum,mul_comm]
    calc
      _=∑_g∈T,H:=by simp
      _ ≤ _:=Finset.sum_le_sum hH
  have hTot:P.card*M≤A*∑p∈P,(U p).card:=hRet.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hLow)
  let Q:=P.filter fun p=>M≤2*A*(U p).card
  have hQP:Q⊆P:=Finset.filter_subset _ _
  obtain ⟨hQ,hQC⟩:=finite_popular_count P (fun p=>(U p).card) M A hM hA
    (fun p hp=>(Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (hS p hp)) hTot
  have hChoose:∀p:Param (k+m),∃W:Finset (Lattice (k*m)),p∈Q→W⊆U p∧W.card=fineCommonSize M A:=by
    intro p
    by_cases hp:p∈Q
    · have H:=hQC p hp
      obtain ⟨W,hW,hC⟩:=Finset.exists_subset_card_eq (fineCommonSize_le H.1 H.2)
      exact ⟨W,fun _=>⟨hW,hC⟩⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose W hW using hChoose
  refine ⟨Q,hQP,W,hQ,?_⟩
  intro p hp
  exact ⟨(hW p hp).1.trans (Finset.filter_subset _ _),(hW p hp).2,fun g hg=>(Finset.mem_filter.mp ((hW p hp).1 hg)).2⟩

/-- On every local point fiber select balanced zoomed shadings
with exact cardinal Mzoom and multiplicity Hzoom. No assumption
of a product shading or common direction family. -/
theorem actual_furst_zoom_shadings {k m j n:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (M N:ℕ)(hM:0<M)(hN:M≤2^N)(hS:∀p∈P,(S p).card=M):
    ∃Q⊆P,∃T:Param (k+m)→Finset (Lattice (k*m)),∃Mzoom Hzoom:ℕ,0<Mzoom∧0<Hzoom∧
      P.card≤(N+1)^2*Q.card∧M≤4*(N+1)*Hzoom*Mzoom∧
      (∀p∈Q,T p⊆(S p).image (directionParent j n)∧(T p).card=Mzoom∧
        ∀g∈T p,Hzoom≤((S p).filter fun v=>directionParent j n v=g).card):=by
  obtain ⟨Q,hQ,U,a,ha,b,hb,hRet,hU⟩:=balance_shading_family P S (directionParent j n) N
    (fun p hp=>⟨Finset.card_pos.mp (by rw [hS p hp];exact hM),(hS p hp).trans_le hN⟩)
  have hDE:(fun a b:Lattice (k*m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Lattice (k*m))):=Subsingleton.elim _ _
  rw [hDE] at hU
  let T:=fun p=>(U p).image (directionParent j n)
  let Mzoom:=2^b
  let Hzoom:=2^a
  have hProf:∀p∈Q,∀g∈T p,((U p).filter fun v=>directionParent j n v=g).card=Hzoom:=by
    intro p hp g hg
    have H:=(hU p hp).2.2.1 g hg
    have hPred:(fun v:Lattice (k*m)=>Classical.propDecidable (directionParent j n v=g))=(inferInstance:DecidablePred (fun v:Lattice (k*m)=>directionParent j n v=g)):=Subsingleton.elim _ _
    rw [hPred] at H
    exact H
  by_cases hQN:Q.Nonempty
  · obtain ⟨p0,hp0⟩:=hQN
    have hCount:∀p∈Q,(U p).card=(T p).card*Hzoom:=by
      intro p hp
      rw [Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_image_of_mem (directionParent j n) hx)]
      calc
        _=∑_g∈T p,Hzoom:=Finset.sum_congr rfl (hProf p hp)
        _=_:=by simp
    have hCard:∀p∈Q,(T p).card=Mzoom:=by
      intro p hp
      have H':=(hCount p hp).symm.trans (hU p hp).2.1
      unfold Hzoom Mzoom at *
      exact Nat.eq_of_mul_eq_mul_right (by positivity) (H'.trans (Nat.mul_comm _ _))
    have hR:= (hU p0 hp0).2.2.2
    rw [hS p0 (hQ hp0),(hU p0 hp0).2.1] at hR
    refine ⟨Q,hQ,T,Mzoom,Hzoom,by positivity,by positivity,hRet,?_,?_⟩
    · exact hR.trans_eq (by unfold Hzoom Mzoom;ring)
    · intro p hp
      refine ⟨Finset.image_subset_image (hU p hp).1,hCard p hp,?_⟩
      intro g hg
      exact (hProf p hp g hg).ge.trans (Finset.card_le_card (Finset.filter_subset_filter (fun v=>directionParent j n v=g) (hU p hp).1))
  · have hPQ:P=∅:=by
      have he:=Finset.not_nonempty_iff_eq_empty.mp hQN
      rw [he,Finset.card_empty,mul_zero] at hRet
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hRet)
    refine ⟨∅,Finset.empty_subset _,fun _=>∅,M,1,hM,by norm_num,by simp [hPQ],?_,by simp⟩
    nlinarith [Nat.zero_le N]

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstMultiscaleSplit -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def furstLoss (N:ℕ):ℕ:=32*(N+1)^3
def furstQloss (N:ℕ):ℕ:=4*(N+1)^4
def furstLocalLoss (N:ℕ):ℕ:=2*furstLoss N*(N+1)^2
def furstProductLoss (k m N:ℕ):ℕ:=32*furstLoss N*(N+1)*(4*m+5)^k*(2*m+5)^k

def zoomMap {d:ℕ}(n:ℕ)(q p:Param d):Param d:=(dyScale n)⁻¹ • (p-q)
def zoomPoints {d:ℕ}(n:ℕ)(q:Param d)(P:Finset (Param d)):Finset (Param d):=P.image (zoomMap n q)
def zoomShadings {k m:ℕ}(n:ℕ)(q:Param (k+m))(S:Param (k+m)→Finset (Lattice (k*m)))(p:Param (k+m)):
    Finset (Lattice (k*m)):=S (q+dyScale n • p)

lemma zoomMap_inv {d:ℕ}(n:ℕ)(q p:Param d):q+dyScale n • zoomMap n q p=p:=by
  unfold zoomMap
  rw [smul_smul,mul_inv_cancel₀ (dyScale_pos n).ne',one_smul]
  abel
lemma zoomMap_injective {d:ℕ}(n:ℕ)(q:Param d):Function.Injective (zoomMap n q):=fun p p' h=>by
  simpa only [zoomMap_inv] using congrArg (fun v=>q+dyScale n • v) h
lemma zoomPoints_card {d:ℕ}(n:ℕ)(q:Param d)(P:Finset (Param d)):(zoomPoints n q P).card=P.card:=Finset.card_image_of_injective _ (zoomMap_injective n q)

/-- Actual multiscale finite refinement data. Points, shadings and
all affine cells are genuine objects; the relative estimates use
the original full incidence family, not a proxy or an externally
assumed Furst bound. -/
structure FurstSplitData (k m j n a M N:ℕ)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(γ C:ℝ) where
  Q:Finset (Param (k+m))
  T:Param (k+m)→Finset (Lattice (k*m))
  W:Param (k+m)→Finset (Param (k+m))
  Sfine:Param (k+m)→Param (k+m)→Finset (Lattice (k*m))
  Z:Param (k+m)→Param (k+m)→Finset (Lattice (k*m))
  Mc:ℕ
  L:ℕ
  Mz:Param (k+m)→ℕ
  Hz:Param (k+m)→ℕ
  Mc_pos:0<Mc
  L_pos:0<L
  Q_sub:Q⊆coarsePoints n P
  Q_ret:(coarsePoints n P).card≤furstQloss N*Q.card
  T_card:∀q∈Q,(T q).card=Mc
  T_spread:∀q∈Q,directionGridSpread n (T q) γ ((furstLoss N:ℝ)*C)
  T_uniform:∀q∈Q,∀g∈(T q).image (directionParent n a),
    ((T q).filter fun v=>directionParent n a v=g).card=L
  T_parent:∀q∈Q,∀g∈T q,∃p∈pointFiber n P q,∃v∈S p,directionParent j n v=g
  W_sub:∀q∈Q,W q⊆pointFiber n P q
  W_ret:∀q∈Q,(pointFiber n P q).card≤furstLocalLoss N*(W q).card
  fine_sub:∀q∈Q,∀p∈W q,Sfine q p⊆S p
  fine_parent:∀q∈Q,∀p∈W q,∀g∈Sfine q p,directionParent j n g∈T q
  fine_card:∀q∈Q,∀p∈W q,(Sfine q p).card=fineCommonSize M (furstLoss N)
  Mz_pos:∀q∈Q,0<Mz q
  Hz_pos:∀q∈Q,0<Hz q
  zoom_size:∀q∈Q,M≤16*furstLoss N*(N+1)*Hz q*Mz q
  zoom_multiplicity:∀q∈Q,∀p∈W q,∀g∈Z q p,Hz q≤((Sfine q p).filter fun v=>directionParent j (j-n) v=g).card
  Z_parent:∀q∈Q,∀p∈W q,Z q p⊆(Sfine q p).image (directionParent j (j-n))
  Z_card:∀q∈Q,∀p∈W q,(Z q p).card=Mz q
  Z_spread:∀q∈Q,∀p∈W q,directionGridSpread (j-n) (Z q p) γ (((16*furstLoss N*(N+1):ℕ):ℝ)*C)
  product:∀q∈Q,
    (affineGridFamily n Q T).card*(affineGridFamily (j-n) (zoomPoints n q (W q)) (zoomShadings n q (Z q))).card*M
      ≤furstProductLoss k m N*(affineGridFamily j P S).card*Mc*Mz q

/-- Actual multiscale Furstenberg split with a uniform direction
profile on the intermediate scale and explicit polynomial losses.
Source I Proposition 5.1 in the finite lattice chart. -/
theorem actual_furst_multiscale_split {k m j n a:ℕ}(hn:n≤j)(ha:a≤n)
    (P:Finset (Param (k+m)))(hBox:∀p∈P,p∈unitCube (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))(M N:ℕ)(hM:0<M)(hMN:M≤2^N)
    (hS:∀p∈P,(S p).card=M)(hDir:∀p∈P,∀g∈S p,∀v,|gridCenter (dyScale j) g v|≤1)
    (hN:P.card*M≤2^N)(γ C:ℝ)(hC:0≤C)(hSp:∀p∈P,directionGridSpread j (S p) γ C):
    Nonempty (FurstSplitData k m j n a M N P S γ C):=by
  let A:=furstLoss N
  let Mc0:=fineCommonSize M A
  have hA:0<A:=by unfold A furstLoss;positivity
  have hMc0:0<Mc0:=fineCommonSize_pos _ _
  have hMcM:Mc0≤M:=max_le (Nat.succ_le_of_lt hM) (Nat.div_le_self _ _)
  obtain ⟨Q,hQB,T,H,Mc,L,Oc,hMc,hL,hOc,hQR,hT⟩:=actual_furst_coarse_select hn ha P hBox S M N hM hS hDir hN
  let R:=fun q=>pointFiber n P q
  have hChoice:∀q:Param (k+m),∃Pq:Finset (Param (k+m)),∃Sf:Param (k+m)→Finset (Lattice (k*m)),q∈Q→
      Pq⊆R q∧(R q).card≤2*A*Pq.card∧
      ∀p∈Pq,Sf p⊆S p∧(Sf p).card=Mc0∧∀g∈Sf p,directionParent j n g∈T q:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨Pq,hPq,Sf,hRet,hSf⟩:=actual_furst_fine_refine (R q) S (T q) M (H q) A hM hA
        (fun p hp=>hS p (Finset.mem_filter.mp hp).1) (hT q hq).2.2.1
        (by rw [(hT q hq).2.1];exact (hT q hq).2.2.2.1)
      exact ⟨Pq,Sf,fun _=>⟨hPq,hRet,hSf⟩⟩
    · exact ⟨∅,fun _=>∅,fun h=>(hq h).elim⟩
  choose Pq Sf hSf using hChoice
  have hZoom:∀q:Param (k+m),∃W:Finset (Param (k+m)),∃Z:Param (k+m)→Finset (Lattice (k*m)),∃Mz Hz:ℕ,q∈Q→
      W⊆Pq q∧0<Mz∧0<Hz∧(Pq q).card≤(N+1)^2*W.card∧Mc0≤4*(N+1)*Hz*Mz∧
      ∀p∈W,Z p⊆(Sf q p).image (directionParent j (j-n))∧(Z p).card=Mz∧∀g∈Z p,Hz≤((Sf q p).filter fun v=>directionParent j (j-n) v=g).card:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨W,hW,Z,Mz,Hz,hMz,hHz,hR,hMR,hZ⟩:=actual_furst_zoom_shadings (j:=j) (n:=j-n) (Pq q) (Sf q) Mc0 N hMc0 (hMcM.trans hMN)
        (fun p hp=>(hSf q hq).2.2 p hp |>.2.1)
      exact ⟨W,Z,Mz,Hz,fun _=>⟨hW,hMz,hHz,hR,hMR,hZ⟩⟩
    · exact ⟨∅,fun _=>∅,1,1,fun h=>(hq h).elim⟩
  choose W Z Mz Hz hW using hZoom
  have hWsub:∀q∈Q,W q⊆R q:=fun q hq=>(hW q hq).1.trans (hSf q hq).1
  have hFine:∀q∈Q,∀p∈W q,Sf q p⊆S p∧(Sf q p).card=Mc0∧∀g∈Sf q p,directionParent j n g∈T q:=
    fun q hq p hp=>(hSf q hq).2.2 p ((hW q hq).1 hp)
  have hCoarseSp:∀q∈Q,directionGridSpread n (T q) γ ((A:ℝ)*C):=by
    intro q hq
    have hMass:((A:ℝ)⁻¹)*(∑p∈R q,(S p).card:ℝ)≤(H q:ℝ)*(T q).card:=by
      have hEq:∑p∈R q,(S p).card=M*(R q).card:=by
        calc
          _=∑_p∈R q,M:=Finset.sum_congr rfl (fun p hp=>hS p (Finset.mem_filter.mp hp).1)
          _=_:=by simp;ring
      rw [←Nat.cast_sum,hEq,(hT q hq).2.1,inv_mul_le_iff₀ (by exact_mod_cast hA)]
      have H' := (hT q hq).2.2.2.1
      exact_mod_cast (by unfold A furstLoss;convert H' using 1 <;> ring : M*(R q).card≤A*(H q*Mc))
    simpa only [div_inv_eq_mul,one_div,mul_comm] using direction_almost_cover_spread hn (R q) S (T q) (H q) (hT q hq).1 γ C ((A:ℝ)⁻¹)
      (inv_pos.mpr (by exact_mod_cast hA)) hC (fun p hp=>hSp p (Finset.mem_filter.mp hp).1) (hT q hq).2.2.1 hMass
  have hFineSp:∀q∈Q,∀p∈W q,directionGridSpread j (Sf q p) γ (((4*A:ℕ):ℝ)*C):=by
    intro q hq p hp
    apply directionGridSpread_restrict hC (hFine q hq p hp).1 _ (by positivity) _ (hSp p (Finset.mem_filter.mp (hWsub q hq hp)).1)
    rw [hS p (Finset.mem_filter.mp (hWsub q hq hp)).1,(hFine q hq p hp).2.1]
    exact_mod_cast fineCommonSize_lower M A hA
  have hZSp:∀q∈Q,∀p∈W q,directionGridSpread (j-n) (Z q p) γ (((16*A*(N+1):ℕ):ℝ)*C):=by
    intro q hq p hp
    let B:Finset Unit:={()}
    have hZ:=(hW q hq).2.2.2.2.2 p hp
    have hMass:((4*(N+1):ℕ):ℝ)⁻¹*(∑_u∈B,(Sf q p).card:ℝ) ≤ (Hz q:ℝ)*(Z q p).card:=by
      simp only [B,Finset.sum_singleton,(hFine q hq p hp).2.1,hZ.2.1]
      rw [inv_mul_le_iff₀ (by positivity)]
      exact_mod_cast (by convert (hW q hq).2.2.2.2.1 using 1 <;> ring : Mc0≤(4*(N+1))*(Hz q*Mz q))
    have hCC:0≤ ((4*A:ℕ):ℝ)*C:=mul_nonneg (by positivity) hC
    have H':=direction_almost_cover_spread (by omega:j-n≤j) B (fun _=>Sf q p) (Z q p) (Hz q) (hW q hq).2.2.1 γ (((4*A:ℕ):ℝ)*C) ((4*(N+1):ℕ):ℝ)⁻¹
      (by positivity) hCC (fun _ _=>hFineSp q hq p hp) (fun g hg=>by simpa [B] using hZ.2.2 g hg) hMass
    convert H' using 1
    push_cast
    rw [div_inv_eq_mul]
    ring
  have hFc:=coarse_affine_total_count (j:=j) (n:=n) (2*m+2:ℕ) (by positivity) (affineGridFamily n Q T) (affineGridFamily j P S) Oc
    (fun z hz=>by obtain ⟨q,hq,g,hg,rfl⟩:=affineGridFamily_mem.mp hz;exact ((hT q hq).2.2.2.2.2.1 g hg).1)
  have hFc':(affineGridFamily n Q T).card*Oc≤(affineGridFamily j P S).card*(4*m+5)^k:=by
    have H:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rw [H] at hFc
    exact hFc
  have hZoomSize:∀q∈Q,M≤16*A*(N+1)*Hz q*Mz q:=by
    intro q hq
    have H:=(fineCommonSize_lower M A hA).trans (Nat.mul_le_mul_left _ (hW q hq).2.2.2.2.1)
    exact H.trans_eq (by ring)
  refine ⟨⟨Q,T,W,Sf,Z,Mc,L,Mz,Hz,hMc,hL,hQB,hQR,
    (fun q hq=>(hT q hq).2.1),hCoarseSp,(fun q hq=>(hT q hq).2.2.2.2.1),(fun q hq=>(hT q hq).2.2.2.2.2.2),
    hWsub,?_,(fun q hq p hp=>(hFine q hq p hp).1),(fun q hq p hp=>(hFine q hq p hp).2.2),
    (fun q hq p hp=>(hFine q hq p hp).2.1),(fun q hq=>(hW q hq).2.1),(fun q hq=>(hW q hq).2.2.1),hZoomSize,
    (fun q hq p hp=>((hW q hq).2.2.2.2.2 p hp).2.2),
    (fun q hq p hp=>((hW q hq).2.2.2.2.2 p hp).1),(fun q hq p hp=>((hW q hq).2.2.2.2.2 p hp).2.1),
    hZSp,?_⟩⟩
  · intro q hq
    exact ((hSf q hq).2.1.trans (Nat.mul_le_mul_left _ (hW q hq).2.2.2.1)).trans_eq (by unfold furstLocalLoss A;ring)
  · intro q hq
    let F0:=(affineGridFamily j P S).card
    let Fc:=(affineGridFamily n Q T).card
    let Fq:=(affineGridFamily j (W q) (Sf q)).card
    let Fz:=(affineGridFamily (j-n) (zoomPoints n q (W q)) (zoomShadings n q (Z q))).card
    have hFq:Fq≤Mc*(2*Oc):=by
      unfold Fq
      have H:=coarse_affine_local_upper hn q (W q)
        (fun p hp=>hBox p (Finset.mem_filter.mp (hWsub q hq hp)).1) (fun p hp=>(Finset.mem_filter.mp (hWsub q hq hp)).2)
        (Sf q) (T q) (fun p hp g hg=>hDir p (Finset.mem_filter.mp (hWsub q hq hp)).1 g ((hFine q hq p hp).1 hg))
        (fun p hp=> (hFine q hq p hp).2.2) (affineGridFamily j P S)
        (affineGridFamily_mono (fun p hp=>(Finset.mem_filter.mp (hWsub q hq hp)).1) (fun p hp=>(hFine q hq p hp).1))
        (2*Oc) (fun g hg=>((hT q hq).2.2.2.2.2.1 g hg).2.le)
      rwa [(hT q hq).2.1] at H
    have hFz:Fz*Hz q≤Fq*(2*m+5)^k:=affine_zoom_local_lower hn q (W q) (fun p hp=>(Finset.mem_filter.mp (hWsub q hq hp)).2) (Sf q) (Z q) (Hz q)
      (fun p hp=>((hW q hq).2.2.2.2.2 p hp).2.2)
    have hMz:M≤16*A*(N+1)*Hz q*Mz q:=by
      have H:=(fineCommonSize_lower M A hA).trans (Nat.mul_le_mul_left _ (hW q hq).2.2.2.2.1)
      exact H.trans_eq (by ring)
    calc
      _=Fc*Fz*M:=rfl
      _ ≤ Fc*Fz*(16*A*(N+1)*Hz q*Mz q):=Nat.mul_le_mul_left _ hMz
      _=Fc*(16*A*(N+1)*Mz q)*(Fz*Hz q):=by ring
      _ ≤ Fc*(16*A*(N+1)*Mz q)*(Fq*(2*m+5)^k):=Nat.mul_le_mul_left _ hFz
      _ ≤ Fc*(16*A*(N+1)*Mz q)*(Mc*(2*Oc)*(2*m+5)^k):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hFq)
      _=Fc*Oc*(32*A*(N+1)*Mz q*Mc*(2*m+5)^k):=by ring
      _ ≤ F0*(4*m+5)^k*(32*A*(N+1)*Mz q*Mc*(2*m+5)^k):=Nat.mul_le_mul_right _ hFc'
      _=_:=by unfold furstProductLoss A;ring

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstRegularGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma signed_grid_card {d j:ℕ}(S:Finset (Lattice d))(hS:∀g∈S,∀i,|gridCenter (dyScale j) g i|≤1):
    S.card≤2^((j+2)*d):=by
  let R:ℤ:=(2:ℤ)^j
  have hδ:=dyScale_pos j
  have hM:(2:ℝ)^j*dyScale j=1:=by unfold dyScale;rw [inv_pow];exact mul_inv_cancel₀ (by positivity)
  have hSub:S⊆latticeBox d R:=by
    intro g hg
    apply latticeBox_mem.mpr
    intro i
    have H:=hS g hg i
    change |(g i:ℝ)*dyScale j|≤1 at H
    rw [abs_mul,abs_of_nonneg hδ.le,←hM] at H
    have H':|(g i:ℝ)|≤(2:ℝ)^j:= (mul_le_mul_iff_left₀ hδ).mp H
    have H'':|g i|≤R:=by unfold R;exact_mod_cast H'
    exact abs_le.mp H''
  refine (Finset.card_le_card hSub).trans ?_
  rw [latticeBox_card (by unfold R;positivity)]
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have H:(2*R+1).toNat≤2^(j+2):=by
    have H':(2*R+1:ℤ)≤((2:ℕ)^(j+2):ℤ):=by
      unfold R
      push_cast
      rw [pow_add]
      norm_num
      have Hpos:0<(2:ℤ)^j:=by positivity
      omega
    exact_mod_cast (Int.toNat_le_toNat H')
  exact H

lemma unit_grid_card_closed {d j:ℕ}(P:Finset (Param d))(hG:GridPoints (dyScale j) P)(hBox:∀p∈P,p∈unitCube d):
    P.card≤2^((j+2)*d):=by
  let S:=P.image (gridIndex (dyScale j))
  have H:=signed_grid_card S (j:=j) (fun g hg i=>by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hg
    change |snap (dyScale j) p i|≤1
    rw [snap_id_grid (dyScale_pos j) p (hG p hp)]
    exact abs_le.mpr ⟨by linarith [(hBox p hp i).1],(hBox p hp i).2⟩)
  rw [show S.card=P.card from gridPoint_card (dyScale_pos j) hG] at H
  exact H

lemma direction_parent_unit {d j n:ℕ}(g:Lattice d)(h:g∈({v|gridCenter (dyScale j) v∈unitCube d}:Set (Lattice d))):
    gridCenter (dyScale n) (directionParent j n g)∈unitCube d:=snap_unit (dyScale_pos n) h

lemma zoomPoints_grid {d j n:ℕ}(hn:n≤j)(P:Finset (Param d))(hG:GridPoints (dyScale j) P)(q:Param d)
    (hq:∀p∈P,snap (dyScale n) p=q):
    GridPoints (dyScale (j-n)) (zoomPoints n q P):=by
  intro p' hp'
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hp'
  obtain ⟨v,hv⟩:=hG p hp
  let u:=gridIndex (dyScale n) p
  have hqu:q=gridCenter (dyScale n) u:=(hq p hp).symm
  refine ⟨fun i=>v i-(2:ℤ)^(j-n)*u i,?_⟩
  funext i
  unfold zoomMap
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hv,hqu,gridCenter]
  push_cast
  have H:=dyScale_ratio hn
  have H1: (dyScale n)⁻¹*dyScale j=dyScale (j-n):=by
    rw [show dyScale j=dyScale n*dyScale (j-n) by rw [←dyScale_mul,Nat.add_sub_of_le hn],←mul_assoc,inv_mul_cancel₀ (dyScale_pos n).ne',one_mul]
  have H2:(2:ℝ)^(j-n)*dyScale (j-n)=1:=by unfold dyScale;rw [inv_pow];exact mul_inv_cancel₀ (by positivity)
  calc
    _=(v i:ℝ)*((dyScale n)⁻¹*dyScale j)-(u i:ℝ)*((dyScale n)⁻¹*dyScale n):=by ring
    _=_:=by rw [H1,inv_mul_cancel₀ (dyScale_pos n).ne',show ((v i:ℝ)-(2:ℝ)^(j-n)*(u i:ℝ))*dyScale (j-n)=(v i:ℝ)*dyScale (j-n)-(u i:ℝ)*((2:ℝ)^(j-n)*dyScale (j-n)) by ring,H2]

lemma closedPart_image_snap_cover {d:ℕ}(P:Finset (Param d))(q:ℝ)(hq:0<q)(x:Param d){r R:ℝ}(hr:q≤r)(hR:r≤R):
    projectionCoverCount r (closedPart (P.image (snap q)) x R)≤5^d*projectionCoverCount r (closedPart P x (R+q)):=by
  have hr0:=hq.trans_le hr
  let W:=closedPart P x (R+q)
  let T:=W.image (gridIndex r)
  let Q:=closedPart (P.image (snap q)) x R
  have hSub:Q.image (gridIndex r)⊆gridExpand 2 T:=by
    intro v hv
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hp0,hpR⟩:=closedPart_mem.mp hp
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hp0
    have hDist:=snap_dist hq y
    have hyW:y∈W:=closedPart_mem.mpr ⟨hy,by
      have H:=dist_triangle y (snap q y) x
      linarith only [H,hDist,hpR]⟩
    have H:=gridIndex_near hr0 _ _ 1 (show dist (snap q y) y≤(1:ℕ)*r by
      rw [dist_comm];norm_num;exact hDist.trans hr)
    exact Finset.mem_biUnion.mpr ⟨gridIndex r y,Finset.mem_image_of_mem _ hyW,gridNeighbors_mem (fun i=>by exact_mod_cast H i)⟩
  exact (Finset.card_le_card hSub).trans ((gridExpand_card (by norm_num:0≤(2:ℤ)) T).trans_eq (by unfold T W projectionCoverCount; rw [show (2*(2:ℤ)+1).toNat=5 by rfl];ring))

def RegularGridSupport {d:ℕ}(j:ℕ)(P:Finset (Param d))(t C:ℝ):Prop:=
    P.Nonempty∧GridPoints (dyScale j) P∧(∀p∈P,p∈unitCube d)∧
    (dyScale j)^(-t) ≤ C*(P.card:ℝ) ∧
    ∀ (x:Param d) (r R:ℝ), dyScale j ≤ r → r ≤ R → (projectionCoverCount r (closedPart P x R):ℝ) ≤ C*(R/r)^t

lemma regularGridSupport_uniform_mass {d j:ℕ}{P:Finset (Param d)}{t C:ℝ}(hC:0≤C)(H:RegularGridSupport j P t C):
    FiniteStickyRegular P (uniformFiniteWeight P) (dyScale j) t (max C  (C^2)):=by
  have hPpos:0<(P.card:ℝ):=by exact_mod_cast H.1.card_pos
  refine ⟨fun p hp=>inv_nonneg.mpr hPpos.le,?_,?_⟩
  · intro x r hr
    have hδ:=dyScale_pos j
    let W:=closedPart P x r
    have hCount:W.card=projectionCoverCount (dyScale j) W:=(gridPoint_card hδ (gridPoint_subset H.2.1 (Finset.filter_subset _ _))).symm
    have hMass:finiteMass W (uniformFiniteWeight P)=(W.card:ℝ)/(P.card:ℝ):=by simp [finiteMass,uniformFiniteWeight,div_eq_mul_inv]
    change finiteMass W (uniformFiniteWeight P) ≤ _
    rw [hMass,hCount]
    have hL:=H.2.2.2.2 x (dyScale j) r le_rfl hr
    have hD:(dyScale j)^(-t)/(P.card:ℝ)≤C:=(div_le_iff₀ hPpos).mpr H.2.2.2.1
    have hR0:=hδ.trans_le hr
    calc
      _≤ C*(r/dyScale j)^t/(P.card:ℝ):=div_le_div_of_nonneg_right hL hPpos.le
      _=C*r^t*((dyScale j)^(-t)/(P.card:ℝ)):=by rw [Real.div_rpow hR0.le hδ.le,Real.rpow_neg hδ.le];ring
      _≤ C*r^t*C:=mul_le_mul_of_nonneg_left hD (mul_nonneg hC (Real.rpow_nonneg hR0.le _))
      _≤ max C (C^2)*r^t:=by rw [show C*r^t*C=C^2*r^t by ring];exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR0.le _)
  · intro x r R hr hR
    exact (H.2.2.2.2 x r R hr hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by exact div_nonneg (((dyScale_pos j).le.trans hr).trans hR) ((dyScale_pos j).le.trans hr):0≤R/r) _))

end
end R339.CSWZ

end
