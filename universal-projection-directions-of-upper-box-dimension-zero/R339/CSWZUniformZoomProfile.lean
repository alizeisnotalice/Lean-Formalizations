module

public import R339.CSWZAffineNormalization
public import R339.CSWZProjectionFromFurst
public import R339.CSWZGaussianQuadratic
public import R339.CSWZCubeHierarchy
public import R339.CSWZFurstRegularGeometry
public import Mathlib

/-! ## R339.CSWZCriticalExponent -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- A genuine critical-exponent estimate at a fixed pair of chart
dimensions and block scale; this is source II §3.1 Furst(s;η),
retaining the full underlying finite point-shading configurations. -/
def CriticalFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0<ρ→∃ε:ℝ,∃J:ℕ,0<ε∧
    ∀N≥J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,p∈unitCube (k+m))→GridPoints (baseScale B N) P→
    LiteralGridFrostman (baseScale B N) (k:ℝ) ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η+ρ-k)*(M:ℝ)≤(affineCellCount (B:=B) (N:=N) F P S).card

lemma affineCellCount_lower_by_shading {B N k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)){p:Param (k+m)}(hp:p∈P)(hS:S p⊆F):
    (S p).card≤(affineCellCount (B:=B) (N:=N) F P S).card:=by
  let f:=fun g:Fin (k*m)→ℕ=>(g,gridIndex (baseScale B N) (graphOffset (directionCenter B N g) p))
  have hf:Function.Injective f:=fun _ _ h=>congrArg Prod.fst h
  have hSub:(S p).image f⊆affineCellCount (B:=B) (N:=N) F P S:=by
    intro q hq
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hq
    apply Finset.mem_biUnion.mpr
    refine ⟨g,hS hg,?_⟩
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hg⟩,rfl⟩,rfl⟩,rfl⟩
  rw [←Finset.card_image_of_injective _ hf]
  exact Finset.card_le_card hSub

theorem criticalFurst_trivial (B k m:ℕ)(s:ℝ):CriticalFurst B k m s k:=by
  intro ρ hρ
  refine ⟨1,0,by norm_num,?_⟩
  intro N hN F hF hCube P hP hPU hPg hPF M hM S hS
  obtain ⟨p,hp⟩:=hP
  have H:=affineCellCount_lower_by_shading (B:=B) (N:=N) F P S hp (hS p hp).1
  rw [(hS p hp).2.1] at H
  have hδ:baseScale B N≤1:=by unfold baseScale dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
  have hPwr:(baseScale B N)^((k:ℝ)+ρ-k)≤1:=by
    rw [show (k:ℝ)+ρ-k=ρ by ring]
    exact Real.rpow_le_one (baseScale_pos B N).le hδ hρ.le
  exact (mul_le_of_le_one_left (Nat.cast_nonneg M) hPwr).trans (by exact_mod_cast H)

lemma criticalFurst_approx {B k m:ℕ}{s η:ℝ}
    (h:∀ρ:ℝ,0<ρ→∃η':ℝ,η'<η+ρ∧CriticalFurst B k m s η'):
    CriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨η',hη',hP⟩:=h ρ hρ
  obtain ⟨ε,J,he,hEst⟩:=hP (η+ρ-η') (by linarith)
  refine ⟨ε,J,he,?_⟩
  intro N hN F hF hCube P hPn hPU hPg hPF M hM S hS
  have H:=hEst N hN F hF hCube P hPn hPU hPg hPF M hM S hS
  rwa [show η'+(η+ρ-η')-(k:ℝ)=η+ρ-k by ring] at H

lemma criticalFurst_mono {B k m:ℕ}{s η η':ℝ}(h:η≤η')(hP:CriticalFurst B k m s η):CriticalFurst B k m s η':=
  criticalFurst_approx fun ρ hρ=>⟨η,by linarith,hP⟩

/-- Exact exponent-closedness part of CSWZ II Lemma 3.3. The
self-improvement premise is separated because it demands the
substantive sticky/nonsticky geometry; this does not assume the
final bound in any unconditional theorem. -/
theorem criticalFurst_zero_of_selfImprovement {B k m:ℕ}(s:ℝ)
    (hImprove:∀η:ℝ,0<η→η≤k→CriticalFurst B k m s η→
      ∃η':ℝ,0≤η'∧η'<η∧CriticalFurst B k m s η'):
    CriticalFurst B k m s 0:=by
  let A:Set ℝ:={η|0≤η∧CriticalFurst B k m s η}
  have hA:A.Nonempty:=⟨k,Nat.cast_nonneg k,criticalFurst_trivial B k m s⟩
  have hBound:BddBelow A:=⟨0,fun x hx=>hx.1⟩
  let η0:=sInf A
  have hη0:0≤η0:=le_csInf hA fun η hη=>hη.1
  have hηk:η0≤k:=csInf_le hBound ⟨Nat.cast_nonneg k,criticalFurst_trivial B k m s⟩
  have hη:CriticalFurst B k m s η0:=by
    apply criticalFurst_approx
    intro ρ hρ
    obtain ⟨η,hη,hLT⟩:=exists_lt_of_csInf_lt hA (show sInf A<η0+ρ by dsimp [η0];linarith)
    exact ⟨η,hLT,hη.2⟩
  have he:η0=0:=by
    by_contra! h
    obtain ⟨η',hη',hLt,hP⟩:=hImprove η0 (lt_of_le_of_ne hη0 h.symm) hηk hη
    exact not_le_of_gt hLt (csInf_le hBound ⟨hη',hP⟩)
  simpa [he] using hη
end
end R339.CSWZ

end

/-! ## R339.CSWZTranslateFurstCount -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma graphOffset_add {k m:ℕ}(θ:Param (k*m))(x y:Param (k+m)):
    graphOffset θ (x+y)=graphOffset θ x+graphOffset θ y:=by
  funext i
  simp only [graphOffset,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring
lemma graphOffset_sub {k m:ℕ}(θ:Param (k*m))(x y:Param (k+m)):
    graphOffset θ (x-y)=graphOffset θ x-graphOffset θ y:=by
  funext i
  simp only [graphOffset,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring
lemma projectionCoverCount_union {d:ℕ}{I:Type*}(δ:ℝ)(T:Finset I)(P:I→Finset (Param d)):
    projectionCoverCount δ (T.biUnion P)≤∑i∈T,projectionCoverCount δ (P i):=by
  unfold projectionCoverCount
  have he:(T.biUnion P).image (gridIndex δ)=T.biUnion (fun i=>(P i).image (gridIndex δ)):=by
    ext v;simp only [Finset.mem_image,Finset.mem_biUnion];aesop
  rw [he]
  exact Finset.card_biUnion_le
lemma projectionCoverCount_translation {d:ℕ}{δ:ℝ}(hδ:0<δ)(a:Param d)(P:Finset (Param d)):
    projectionCoverCount δ (P.image (fun p=>p+a))≤projectionCoverCount δ P*5^d:=
  coverCount_isometry hδ _ (fun _ _=>dist_add_right _ _ _) P

/-- Actual affine incidence-cover budget for choosing a representative
of each retained translated point. No uniqueness of original
representations needed; the translation number and source point are
explicit functions on the normalized finite point family. -/
theorem translated_affine_count_bound {B N k m R:ℕ}
    (F:Finset (Fin (k*m)→ℕ))(P Q:Finset (Param (k+m)))
    (ω:Fin R→ShiftGrid (k+m) (B*N))(u:Lattice (k+m))
    (p0:Param (k+m)→Param (k+m))(ℓ:Param (k+m)→Fin R)
    (hRep:∀q∈Q,p0 q∈P∧q=p0 q+shiftPoint (ω (ℓ q))-unitOrigin u)
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):
    (affineCellCount (B:=B) (N:=N) F Q (fun q=>S (p0 q))).card≤
      R*5^k*(affineCellCount (B:=B) (N:=N) F P S).card:=by
  let δ:=baseScale B N
  have hδ:=baseScale_pos B N
  rw [affineCellCount_exact,affineCellCount_exact,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g hg
  let θ:=directionCenter B N g
  let A:=(P.filter fun p=>g∈S p).image (graphOffset θ)
  let A' := (Q.filter fun q=>g∈S (p0 q)).image (graphOffset θ)
  let T:=fun j:Fin R=>A.image (fun a=>a+graphOffset θ (shiftPoint (ω j))-graphOffset θ (unitOrigin u))
  have hSub:A'⊆Finset.univ.biUnion T:=by
    intro y hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hqQ,hqS⟩:=Finset.mem_filter.mp hq
    have h:=hRep q hqQ
    refine Finset.mem_biUnion.mpr ⟨ℓ q,Finset.mem_univ _,Finset.mem_image.mpr ⟨graphOffset θ (p0 q),?_,?_⟩⟩
    · exact Finset.mem_image.mpr ⟨p0 q,Finset.mem_filter.mpr ⟨h.1,hqS⟩,rfl⟩
    · calc
        _=graphOffset θ (p0 q+shiftPoint (ω (ℓ q))-unitOrigin u):=by rw [graphOffset_sub,graphOffset_add]
        _=graphOffset θ q:=congrArg (graphOffset θ) h.2.symm
  have hT:∀j:Fin R,projectionCoverCount δ (T j)≤projectionCoverCount δ A*5^k:=by
    intro j
    have he:T j=A.image (fun a=>a+(graphOffset θ (shiftPoint (ω j))-graphOffset θ (unitOrigin u))):=by
      unfold T
      exact Finset.image_congr (fun a _=>by abel)
    rw [he]
    exact projectionCoverCount_translation hδ _ A
  calc
    _≤projectionCoverCount δ (Finset.univ.biUnion T):=Finset.card_le_card (Finset.image_subset_image hSub)
    _≤∑j:Fin R,projectionCoverCount δ (T j):=projectionCoverCount_union δ _ T
    _≤∑j:Fin R,projectionCoverCount δ A*5^k:=Finset.sum_le_sum fun j _=>hT j
    _=_:=by simp [A,θ,δ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
end
end R339.CSWZ

end

/-! ## R339.CSWZCriticalToKT -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Katz–Tao version of the affine Furstenberg estimate, including the
actual all-dyadic-scale small-cube hypothesis and point-count factor.
The half-open source cube convention is imposed here to avoid a
spurious duplication at integer cube boundaries. -/
def KTFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0<ρ→∃ε:ℝ,∃J:ℕ,0<ε∧
    ∀N≥J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0≤p i∧p i<1)→GridPoints (baseScale B N) P→
    LiteralGridKatzTao (baseScale B N) (k:ℝ) ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η+ρ)*(P.card:ℝ)*(M:ℝ)≤(affineCellCount (B:=B) (N:=N) F P S).card

/-- Actual CSWZ II Lemma 3.2: critical Frostman Furstenberg implies
Katz–Tao Furstenberg with the point-count gain. Both random-shift
selection and the affine graph-cover transfer have genuine proofs. -/
theorem critical_to_KT {B k m:ℕ}(hB:0<B)(hk:0<k)(hm:0 < m){s η:ℝ}
    (hCrit:CriticalFurst B k m s η):KTFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε0,J0,he0,hCrit⟩:=hCrit (ρ/2) (by linarith)
  let ε:=min (ε0/4) (min (ρ/4) ((m:ℝ)/2))
  have he:0<ε:=lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hE:3*ε≤ε0:=by linarith [min_le_left (ε0/4) (min (ρ/4) ((m:ℝ)/2))]
  have hρE:2*ε≤ρ/2:=by have H:ε≤ρ/4:=(min_le_right _ _).trans (min_le_left _ _);linarith
  have hεM:ε≤(m:ℝ)/2:=(min_le_right _ _).trans (min_le_right _ _)
  have hgap:0<((k+m:ℕ):ℝ)-(k:ℝ)-ε:=by push_cast;have H:0<(m:ℝ):=Nat.cast_pos.mpr hm;linarith
  obtain ⟨J1,hEnrich⟩:=katzTao_translate_enrich (k+m) (t:=(k:ℝ)) (by exact_mod_cast hk) he hgap
  let K:ℝ:=max (2*(5:ℝ)^(2*(k+m))) (2*(5:ℝ)^k)
  have hK:0<K:=lt_of_lt_of_le (by positivity:0<2*(5:ℝ)^(2*(k+m))) (le_max_left _ _)
  have hK_D:2*(5:ℝ)^(2*(k+m))≤K:=le_max_left _ _
  have hK_k:2*(5:ℝ)^k≤K:=le_max_right _ _
  have hTail:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<K⁻¹:=(baseScale_positive_power_tendsto hB he).eventually (gt_mem_nhds (inv_pos.mpr hK))
  obtain ⟨J2,hJ2⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max (max J0 J1) (max J2 1),he,?_⟩
  intro N hN F hF hCube P hP hHalf hPg hKT M hM S hS
  let δ:=baseScale B N
  have hδ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB (by omega))
  have hδE:0<δ^ε:=Real.rpow_pos_of_pos hδ _
  have hSmall:K*δ^ε<1:=by
    have H:=hJ2 N (by omega:J2≤N)
    change δ^ε<K⁻¹ at H
    rwa [←one_div,lt_div_iff₀ hK,mul_comm] at H
  have hSmallD:2*(5:ℝ)^(2*(k+m))*δ^ε≤1:=(mul_le_mul_of_nonneg_right hK_D hδE.le).trans hSmall.le
  have hSmallk:2*(5:ℝ)^k*δ^ε≤1:=(mul_le_mul_of_nonneg_right hK_k hδE.le).trans hSmall.le
  have hFrostBudget:2*(5:ℝ)^(2*(k+m))*δ^(-2*ε)≤δ^(-ε0):=by
    have H:δ^(-(3*ε))≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    have hD:2*(5:ℝ)^(2*(k+m))≤δ^(-ε):=by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ hδE]
      exact hSmallD
    refine (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hδ.le _)).trans ?_
    rw [←Real.rpow_add hδ,show -ε+ -2*ε = -(3*ε) by ring]
    exact H
  have hSpreadBudget:δ^(-ε)≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  have hJ1:J1≤B*N:= (show J1≤N by omega).trans (Nat.le_mul_of_pos_left N hB)
  obtain ⟨R,hR,ω,hVlow,hVup,hXlow,hXg,hXup⟩:=hEnrich (B*N) hJ1 P hP hPg hHalf hKT
  let X:=translateUnion P R shiftPoint ω
  have hXpos:0<(X.card:ℝ):=(div_pos (Real.rpow_pos_of_pos hδ _) (by norm_num)).trans_le hXlow
  have hXN:X.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hXpos)
  obtain ⟨u,hYu⟩:=normalize_enriched_union hXN hXg (translateUnion_box hHalf ω) hXlow hXup
  let Y:=(X.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  obtain ⟨hYN,hYhalf,hYg,hYlow,hYF⟩:=hYu
  have hYunit:∀p∈Y,p∈unitCube (k+m):=fun p hp i=>⟨(hYhalf p hp i).1,(hYhalf p hp i).2.le⟩
  have hYF':LiteralGridFrostman δ (k:ℝ) (δ^(-ε0)) (B*N) Y:=literalFrostman_mono hFrostBudget hYF
  have hRep:∀y:Param (k+m),∃p:Param (k+m),∃l:Fin R,y∈Y→p∈P∧y=p+shiftPoint (ω l)-unitOrigin u:=by
    intro y
    by_cases hy:y∈Y
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      exact ⟨v.2.val,v.1,fun _=>⟨v.2.property,rfl⟩⟩
    · exact ⟨0,⟨0,hR⟩,fun h=>(hy h).elim⟩
  choose p0 ℓ hRep using hRep
  let S':=fun y=>S (p0 y)
  have hS':∀y∈Y,S' y⊆F∧(S' y).card=M∧LiteralSpread B N (S' y) s (δ^(-ε0)):=by
    intro y hy
    obtain ⟨h1,h2,h3⟩:=hS (p0 y) (hRep y hy).1
    refine ⟨h1,h2,?_⟩
    intro T hT l hSing
    exact (h3 T hT l hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSpreadBudget (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
  have hLower:=hCrit N (by omega) F hF hCube Y hYN hYunit hYg hYF' M hM S' hS'
  have hUpper:((affineCellCount (B:=B) (N:=N) F Y S').card:ℝ)≤(R:ℝ)*(5:ℝ)^k*((affineCellCount (B:=B) (N:=N) F P S).card:ℝ):=by
    exact_mod_cast translated_affine_count_bound F P Y ω u p0 ℓ hRep S
  let Acount:ℝ:=(affineCellCount (B:=B) (N:=N) F P S).card
  have hRpos:0<(R:ℝ):=by exact_mod_cast hR
  have hAbsorb:2*(5:ℝ)^k*δ^(ρ/2-ε)≤1:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity)).trans hSmallk
  have hVupR:(R:ℝ)*(P.card:ℝ)≤2*δ^(-ε)*δ^(-(k:ℝ)):=by exact_mod_cast hVup
  have hFinal:(R:ℝ)*(5:ℝ)^k*(δ^(η+ρ)*(P.card:ℝ)*(M:ℝ))≤δ^(η+ρ/2-(k:ℝ))*(M:ℝ):=by
    calc
      _=((R:ℝ)*(P.card:ℝ))*((5:ℝ)^k*δ^(η+ρ)*(M:ℝ)):=by ring
      _≤(2*δ^(-ε)*δ^(-(k:ℝ)))*((5:ℝ)^k*δ^(η+ρ)*(M:ℝ)):=mul_le_mul_of_nonneg_right hVupR (by positivity)
      _=(2*(5:ℝ)^k*δ^(ρ/2-ε))*(δ^(η+ρ/2-(k:ℝ))*(M:ℝ)):=by
        have he:δ^(-ε)*δ^(-(k:ℝ))*δ^(η+ρ)=δ^(ρ/2-ε)*δ^(η+ρ/2-(k:ℝ)):=by
          rw [←Real.rpow_add hδ,←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
        calc
          _=2*(5:ℝ)^k*(δ^(-ε)*δ^(-(k:ℝ))*δ^(η+ρ))*(M:ℝ):=by ring
          _=_:=by rw [he];ring
      _≤_:=mul_le_of_le_one_left (by positivity) hAbsorb
  exact le_of_mul_le_mul_left (hFinal.trans (hLower.trans hUpper)) (by positivity:0<(R:ℝ)*(5:ℝ)^k)
end
end R339.CSWZ

end

/-! ## R339.CSWZHalfReflectGrid -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Reflection of the output coordinate block around (1-δ)/2.
Unlike reflection around 1/2, this preserves half-open dyadic points
and exactly permutes all their coarser dyadic cell labels. -/
def halfReflectOutput {k m:ℕ}(δ:ℝ)(p:Param (k+m)):Param (k+m):=
  Fin.addCases (fun i=>1-δ-p (Fin.castAdd m i)) (fun j=>p (Fin.natAdd k j))

lemma halfReflect_left {k m:ℕ}(δ:ℝ)(p:Param (k+m))(i:Fin k):
    halfReflectOutput δ p (Fin.castAdd m i)=1-δ-p (Fin.castAdd m i):=by simp [halfReflectOutput]
lemma halfReflect_right {k m:ℕ}(δ:ℝ)(p:Param (k+m))(i:Fin m):
    halfReflectOutput δ p (Fin.natAdd k i)=p (Fin.natAdd k i):=by simp [halfReflectOutput]
lemma halfReflect_invol {k m:ℕ}(δ:ℝ):Function.Involutive (halfReflectOutput (k:=k) (m:=m) δ):=by
  intro p
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [halfReflect_left,halfReflect_right]

/-- Reflection of the integer label at any coarser dyadic scale. -/
def halfReflectLabel {k m:ℕ}(j:ℕ)(u:Lattice (k+m)):Lattice (k+m):=
  Fin.addCases (fun i=>(2:ℤ)^j-1-u (Fin.castAdd m i)) (fun j=>u (Fin.natAdd k j))

lemma halfReflectLabel_left {k m:ℕ}(j:ℕ)(u:Lattice (k+m))(i:Fin k):
    halfReflectLabel j u (Fin.castAdd m i)=(2:ℤ)^j-1-u (Fin.castAdd m i):=by simp [halfReflectLabel]
lemma halfReflectLabel_right {k m:ℕ}(j:ℕ)(u:Lattice (k+m))(i:Fin m):
    halfReflectLabel j u (Fin.natAdd k i)=u (Fin.natAdd k i):=by simp [halfReflectLabel]
lemma halfReflectLabel_invol {k m:ℕ}(j:ℕ):Function.Involutive (halfReflectLabel (k:=k) (m:=m) j):=by
  intro u
  funext i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i <;> simp [halfReflectLabel_left,halfReflectLabel_right]

lemma halfReflect_gridCenter {k m J:ℕ}(u:Lattice (k+m)):
    halfReflectOutput (dyScale J) (gridCenter (dyScale J) u)=
      gridCenter (dyScale J) (halfReflectLabel J u):=by
  have H:(2:ℝ)^J*dyScale J=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  funext i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · rw [halfReflect_left]
    change 1-dyScale J-(u (Fin.castAdd m a):ℝ)*dyScale J =
      ((halfReflectLabel J u (Fin.castAdd m a):ℤ):ℝ)*dyScale J
    rw [halfReflectLabel_left]
    push_cast
    nlinarith only [H]
  · rw [halfReflect_right]
    unfold gridCenter
    rw [halfReflectLabel_right]

lemma halfReflect_grid {k m J:ℕ}{P:Finset (Param (k+m))}(hP:GridPoints (dyScale J) P):
    GridPoints (dyScale J) (P.image (halfReflectOutput (k:=k) (m:=m) (dyScale J))):=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨u,rfl⟩:=hP p hp
  exact ⟨halfReflectLabel J u,halfReflect_gridCenter u⟩

lemma halfReflect_half {k m J:ℕ}{p:Param (k+m)}(hG:∃u:Lattice (k+m),p=gridCenter (dyScale J) u)
    (hp:∀i,0≤p i∧p i<1):
    ∀i,0≤halfReflectOutput (dyScale J) p i∧halfReflectOutput (dyScale J) p i<1:=by
  have hδ:=dyScale_pos J
  have H:(2:ℝ)^J*dyScale J=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  obtain ⟨u,rfl⟩:=hG
  intro i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · rw [halfReflect_left]
    have hP:=hp (Fin.castAdd m a)
    change 0≤(u (Fin.castAdd m a):ℝ)*dyScale J∧(u (Fin.castAdd m a):ℝ)*dyScale J<1 at hP
    have H1:(u (Fin.castAdd m a):ℝ)<(2:ℝ)^J:=(mul_lt_mul_iff_left₀ hδ).mp (hP.2.trans_eq H.symm)
    have H2:u (Fin.castAdd m a)+1≤(2:ℤ)^J:=by
      have hZ:u (Fin.castAdd m a)<(2:ℤ)^J:=by exact_mod_cast H1
      omega
    have H3:(u (Fin.castAdd m a):ℝ)+1≤(2:ℝ)^J:=by exact_mod_cast H2
    have H4:=mul_le_mul_of_nonneg_right H3 hδ.le
    change 0≤1-dyScale J-(u (Fin.castAdd m a):ℝ)*dyScale J∧
      1-dyScale J-(u (Fin.castAdd m a):ℝ)*dyScale J<1
    exact ⟨by nlinarith only [H,H4],by linarith only [hP.1,hδ]⟩
  · rw [halfReflect_right]
    exact hp _

/-- Grid reflection maps each occupied coarse cell onto its exact
reflected label, for actual fine lattice points. -/
theorem halfReflect_cell {k m J i:ℕ}(hi:i≤J){p:Param (k+m)}{v:Lattice (k+m)}
    (hG:∃u:Lattice (k+m),p=gridCenter (dyScale J) u)
    (hp:p∈gridCell (dyScale i) v):
    halfReflectOutput (dyScale J) p∈gridCell (dyScale i) (halfReflectLabel i v):=by
  have hδ:=dyScale_pos J
  have hr:=dyScale_pos i
  have hRatio:dyScale i=(2:ℝ)^(J-i)*dyScale J:=dyScale_ratio hi
  have hI:(2:ℝ)^i*dyScale i=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  obtain ⟨u,rfl⟩:=hG
  intro j
  refine Fin.addCases (fun a=>?_) (fun a=>?_) j
  · let u0:=u (Fin.castAdd m a)
    let v0:=v (Fin.castAdd m a)
    have H:=hp (Fin.castAdd m a)
    change (v0:ℝ)*dyScale i≤(u0:ℝ)*dyScale J∧
      (u0:ℝ)*dyScale J<((v0:ℝ)+1)*dyScale i at H
    have hTop:(u0:ℝ)<((v0:ℝ)+1)*(2:ℝ)^(J-i):=by
      apply (mul_lt_mul_iff_left₀ hδ).mp
      rw [mul_assoc,←hRatio]
      exact H.2
    have hZ:u0+1≤(v0+1)*(2:ℤ)^(J-i):=by
      have HZ:u0<(v0+1)*(2:ℤ)^(J-i):=by exact_mod_cast hTop
      omega
    have hZr:(u0:ℝ)+1≤((v0:ℝ)+1)*(2:ℝ)^(J-i):=by exact_mod_cast hZ
    have hTop':(u0:ℝ)*dyScale J+dyScale J≤((v0:ℝ)+1)*dyScale i:=by
      rw [hRatio]
      nlinarith only [mul_le_mul_of_nonneg_right hZr hδ.le]
    change ((halfReflectLabel i v (Fin.castAdd m a):ℤ):ℝ)*dyScale i≤
       halfReflectOutput (dyScale J) (gridCenter (dyScale J) u) (Fin.castAdd m a)∧
      halfReflectOutput (dyScale J) (gridCenter (dyScale J) u) (Fin.castAdd m a)<
        (((halfReflectLabel i v (Fin.castAdd m a):ℤ):ℝ)+1)*dyScale i
    rw [halfReflectLabel_left,halfReflect_left]
    change (((2:ℤ)^i-1-v0:ℤ):ℝ)*dyScale i≤1-dyScale J-(u0:ℝ)*dyScale J∧
      1-dyScale J-(u0:ℝ)*dyScale J<((((2:ℤ)^i-1-v0:ℤ):ℝ)+1)*dyScale i
    push_cast
    exact ⟨by nlinarith only [hTop',hI],by nlinarith only [H.1,hI,hδ]⟩
  · change ((halfReflectLabel i v (Fin.natAdd k a):ℤ):ℝ)*dyScale i≤
       halfReflectOutput (dyScale J) (gridCenter (dyScale J) u) (Fin.natAdd k a)∧
      halfReflectOutput (dyScale J) (gridCenter (dyScale J) u) (Fin.natAdd k a)<
        (((halfReflectLabel i v (Fin.natAdd k a):ℤ):ℝ)+1)*dyScale i
    rw [halfReflectLabel_right,halfReflect_right]
    exact hp _

lemma halfReflect_cell_iff {k m J i:ℕ}(hi:i≤J){p:Param (k+m)}{v:Lattice (k+m)}
    (hG:∃u:Lattice (k+m),p=gridCenter (dyScale J) u):
    halfReflectOutput (dyScale J) p∈gridCell (dyScale i) v↔
      p∈gridCell (dyScale i) (halfReflectLabel i v):=by
  constructor
  · intro hp
    have hG':∃u:Lattice (k+m),halfReflectOutput (dyScale J) p=gridCenter (dyScale J) u:=by
      obtain ⟨u,rfl⟩:=hG
      exact ⟨halfReflectLabel J u,halfReflect_gridCenter u⟩
    have H:=halfReflect_cell hi hG' hp
    rwa [halfReflect_invol (dyScale J) p] at H
  · intro hp
    have H:=halfReflect_cell hi hG hp
    rwa [halfReflectLabel_invol i v] at H

theorem halfReflect_KT_exact {k m J:ℕ}{P:Finset (Param (k+m))}(hP:GridPoints (dyScale J) P)
    {t C:ℝ}(hKT:LiteralGridKatzTao (dyScale J) t C J P):
    LiteralGridKatzTao (dyScale J) t C J (P.image (halfReflectOutput (dyScale J))):=by
  intro i hi v
  let R:=halfReflectOutput (k:=k) (m:=m) (dyScale J)
  have HE:(P.image R).filter (fun x=>x∈gridCell (dyScale i) v)=
      (P.filter fun p=>p∈gridCell (dyScale i) (halfReflectLabel i v)).image R:=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hx⟩:=Finset.mem_filter.mp hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hxP
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(halfReflect_cell_iff hi (hP p hp)).mp hx⟩,rfl⟩
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨hpP,hpV⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,(halfReflect_cell_iff hi (hP p hpP)).mpr hpV⟩
  have H:=hKT i hi (halfReflectLabel i v)
  rw [gridPoint_card (dyScale_pos J) (gridPoint_subset hP (Finset.filter_subset _ _))] at H
  rw [gridPoint_card (dyScale_pos J) (gridPoint_subset (halfReflect_grid hP) (Finset.filter_subset _ _)),HE,
    Finset.card_image_of_injective _ (halfReflect_invol (dyScale J)).injective]
  exact H

end
end R339.CSWZ

end

/-! ## R339.CSWZNatDirectionTransfer -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

def natDirection {d:ℕ}(g:Lattice d):Fin d→ℕ:=fun i=>Int.toNat (g i)
def intDirection {d:ℕ}(g:Fin d→ℕ):Lattice d:=fun i=>(g i:ℤ)

lemma natDirection_intDirection {d:ℕ}(g:Fin d→ℕ):natDirection (intDirection g)=g:=by
  funext i;simp [natDirection,intDirection]
lemma intDirection_injective {d:ℕ}:Function.Injective (intDirection (d:=d)):=fun x y h=>by
  simpa only [natDirection_intDirection] using congrArg natDirection h

lemma intDirection_natDirection {d j:ℕ}{g:Lattice d}(h:StrictGridDirection j g):
    intDirection (natDirection g)=g:=by
  funext i
  have H:0≤(g i:ℝ):=nonneg_of_mul_nonneg_left (h i).1 (dyScale_pos j)
  exact Int.toNat_of_nonneg (by exact_mod_cast H)

lemma natDirection_injOn {d j:ℕ}{S:Finset (Lattice d)}(h:∀g∈S,StrictGridDirection j g):
    Set.InjOn natDirection (S:Set (Lattice d)):=by
  intro x hx y hy he
  rw [←intDirection_natDirection (h x hx),←intDirection_natDirection (h y hy),he]

lemma gridCenter_intDirection {d B j:ℕ}(g:Fin d→ℕ):
    gridCenter (dyScale (B*j)) (intDirection g)=directionCenter B j g:=by
  funext i
  unfold gridCenter intDirection directionCenter baseScale
  push_cast;rfl

lemma baseCell_intDirection {d B j:ℕ}(g:Fin d→ℕ):
    baseCell (2^B) j g=gridCell (dyScale (B*j)) (intDirection g):=by
  ext x
  unfold baseCell gridCell
  rw [←dyScale_eq_base B j]
  unfold intDirection
  simp only [Int.cast_natCast]

lemma natDirection_cellUnion {d B j:ℕ}(S:Finset (Lattice d))
    (hS:∀g∈S,StrictGridDirection (B*j) g):
    cellUnion (2^B) j (S.image natDirection)=indexedCellUnion (gridCell (dyScale (B*j))) S:=by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,hxU⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hu
    rw [baseCell_intDirection,intDirection_natDirection (hS g hg)] at hxU
    exact Set.mem_iUnion₂.mpr ⟨g,hg,hxU⟩
  · intro hx
    obtain ⟨g,hg,hxG⟩:=Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨natDirection g,Finset.mem_image_of_mem _ hg,?_⟩
    rwa [baseCell_intDirection,intDirection_natDirection (hS g hg)]

lemma strictGrid_cell_upper {d j:ℕ}{g:Lattice d}(h:StrictGridDirection j g):
    gridCell (dyScale j) g⊆unitCube d:=by
  intro x hx i
  have hδ:=dyScale_pos j
  have hE:(2:ℝ)^j*dyScale j=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  have hG:(g i:ℝ)<(2:ℝ)^j:=(mul_lt_mul_iff_left₀ hδ).mp ((h i).2.trans_eq hE.symm)
  have hGi:g i<(2:ℤ)^j:=by exact_mod_cast hG
  have hG1:((g i:ℝ)+1)≤(2:ℝ)^j:=by exact_mod_cast (show g i+1≤(2:ℤ)^j by omega)
  have H:=mul_le_mul_of_nonneg_right hG1 hδ.le
  rw [hE] at H
  exact ⟨(h i).1.trans (hx i).1,((hx i).2.trans_le H).le⟩

theorem natDirection_unitCells {d B j:ℕ}(S:Finset (Lattice d))
    (hS:∀g∈S,StrictGridDirection (B*j) g):
    cellUnion (2^B) j (S.image natDirection)⊆unitCube d:=by
  rw [natDirection_cellUnion S hS]
  intro x hx
  obtain ⟨g,hg,hxG⟩:=Set.mem_iUnion₂.mp hx
  exact strictGrid_cell_upper (hS g hg) hxG

lemma literalDirection_strict {d B j:ℕ}{F:Finset (Fin d→ℕ)}(hF:cellUnion (2^B) j F⊆unitCube d)
    {g:Fin d→ℕ}(hg:g∈F):StrictGridDirection (B*j) (intDirection g):=by
  have hδ:=baseScale_pos B j
  let x:Param d:=fun i=>directionCenter B j g i+baseScale B j/2
  have hx:x∈baseCell (2^B) j g:=by
    intro i
    change (g i:ℝ)*(baseInv (2^B))^j≤x i∧x i<((g i:ℝ)+1)*(baseInv (2^B))^j
    rw [←dyScale_eq_base B j]
    unfold x directionCenter baseScale at *
    constructor <;> nlinarith only [hδ]
  have hX:=hF (Set.mem_iUnion₂.mpr ⟨g,hg,hx⟩)
  intro i
  rw [gridCenter_intDirection]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le,by have H:=(hX i).2;unfold x at H;linarith only [H,hδ]⟩

/-- Literal rank-one spread tests on actual natural chart labels
are identical to their integer grid counterparts on positive cells. -/
theorem natDirection_literalSpread {B j k m:ℕ}{S:Finset (Lattice (k*m))}{γ C:ℝ}
    (hS:∀g∈S,StrictGridDirection (B*j) g)(h:directionGridSpread (B*j) S γ C):
    LiteralSpread B j (S.image natDirection) γ C:=by
  intro T hT l hSing
  let V:=T.image intDirection
  have hV:V⊆S:=by
    intro g hg
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hg
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp (hT ha)
    rw [←he,intDirection_natDirection (hS b hb)]
    exact hb
  have hVnat:V.image natDirection=T:=by unfold V;rw [Finset.image_image];simpa only [Function.comp_def,natDirection_intDirection,Finset.image_id']
  have hCell:indexedCellUnion (gridCell (dyScale (B*j))) V=cellUnion (2^B) j T:=by
    rw [←natDirection_cellUnion V (fun g hg=>hS g (hV hg)),hVnat]
  have H:=h V hV l (fun x hx=>by rw [hCell] at hx ⊢;exact hSing x hx)
  rw [show V.card=T.card from Finset.card_image_of_injective _ intDirection_injective,
    ←Finset.card_image_of_injOn (natDirection_injOn hS)] at H
  exact H

end
end R339.CSWZ

end

/-! ## R339.CSWZPositiveKTTransfer -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

def reflectOffset {k:ℕ}(δ:ℝ)(y:Param k):Param k:=fun i=>1-δ-y i

lemma reflectOffset_dist {k:ℕ}(δ:ℝ)(x y:Param k):
    dist (reflectOffset δ x) (reflectOffset δ y)=dist x y:=by
  have hLe:∀x y:Param k,dist (reflectOffset δ x) (reflectOffset δ y) ≤ dist x y:=by
    intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [reflectOffset,reflectOffset,Real.dist_eq,show 1-δ-x i-(1-δ-y i)=y i-x i by ring,abs_sub_comm]
    exact dist_le_pi_dist x y i
  have hI:Function.Involutive (reflectOffset (k:=k) δ):=by
    intro z;funext i;simp [reflectOffset]
  exact le_antisymm (hLe x y) (by have H:=hLe (reflectOffset δ x) (reflectOffset δ y);rwa [hI x,hI y] at H)

lemma halfReflect_graphOffset {k m:ℕ}(δ:ℝ)(θ:Param (k*m))(p:Param (k+m)):
    graphOffset θ (halfReflectOutput δ p)=reflectOffset δ (coordinateProjection θ p):=by
  funext i
  simp only [graphOffset,halfReflect_left,halfReflect_right,reflectOffset,coordinateProjection]
  ring

/-- Actual integer-to-natural graph-cell reflection receiver. Each
original affine cell pays at most 5^k output-neighbor cells, with
the original direction label preserved. -/
theorem positive_affine_count_reflected {B j k m:ℕ}
    (P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (hDir:∀p∈P,∀g∈S p,StrictGridDirection (B*j) g):
    let δ:=baseScale B j
    let R:=halfReflectOutput (k:=k) (m:=m) δ
    let F:=(P.biUnion S).image natDirection
    let S':=fun p=>(S (R p)).image natDirection
    (affineCellCount (B:=B) (N:=j) F (P.image R) S').card≤
      (5:ℕ)^k*(affineGridFamily (B*j) P S).card:=by
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let F:=(P.biUnion S).image natDirection
  let S':=fun p=>(S (R p)).image natDirection
  let A:=affineGridFamily (B*j) P S
  let N:=fun c:AffineGridCode k m=>(gridNeighbors 2 (gridIndex δ (reflectOffset δ (gridCenter δ c.2)))).image
    (fun v=>(natDirection c.1,v))
  have hδ:=baseScale_pos B j
  have hSub:affineCellCount (B:=B) (N:=j) F (P.image R) S'⊆A.biUnion N:=by
    intro z hz
    obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hpP,hpS⟩:=Finset.mem_filter.mp hp'
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hpP
    unfold S' at hpS
    rw [show R (R p)=p from halfReflect_invol δ p] at hpS
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hpS
    let c:=affinePairCode (B*j) p g
    have hc:c∈A:=affineGridFamily_mem.mpr ⟨p,hp,g,hg,rfl⟩
    refine Finset.mem_biUnion.mpr ⟨c,hc,?_⟩
    unfold N
    refine Finset.mem_image.mpr ⟨_,?_ ,rfl⟩
    have hθ:directionCenter B j (natDirection g)=gridCenter δ g:=by
      rw [←gridCenter_intDirection,intDirection_natDirection (hDir p hp g hg)]
      rfl
    rw [hθ]
    change gridIndex δ (graphOffset (gridCenter δ g) (halfReflectOutput δ p))∈
      gridNeighbors 2 (gridIndex δ (reflectOffset δ (gridCenter δ (gridIndex δ (coordinateProjection (gridCenter δ g) p)))))
    rw [halfReflect_graphOffset]
    refine gridNeighbors_mem (fun i=>?_ )
    have hD:dist (reflectOffset δ (coordinateProjection (gridCenter δ g) p))
        (reflectOffset δ (gridCenter δ (gridIndex δ (coordinateProjection (gridCenter δ g) p)))) ≤ (1:ℕ)*δ:=by
      rw [reflectOffset_dist]
      change dist (coordinateProjection (gridCenter δ g) p) (snap δ (coordinateProjection (gridCenter δ g) p)) ≤ (1:ℕ)*δ
      simpa only [Nat.cast_one,one_mul] using (show dist (coordinateProjection (gridCenter δ g) p) (snap δ (coordinateProjection (gridCenter δ g) p))≤δ from snap_dist hδ _)
    exact_mod_cast gridIndex_near hδ _ _ 1 hD i
  have hN:∀c∈A,(N c).card=5^k:=by
    intro c hc
    unfold N
    rw [Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),gridNeighbors_card (by norm_num:0 ≤ (2:ℤ))]
    rfl
  calc
    _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _=∑_c∈A,5^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring

/-- Katz–Tao gain in the actual positive projection chart, with
strictly half-open direction cells and arbitrary point-dependent
shadings. -/
def PositiveKTFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0 < ρ→∃ε:ℝ,∃J:ℕ,0 < ε∧
    ∀j ≥ J,∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i < 1)→
    GridPoints (baseScale B j) P→
    LiteralGridKatzTao (baseScale B j) (k:ℝ) ((baseScale B j)^(-ε)) (B*j) P→
    ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection (B*j) g)→
      (∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^(η+ρ)*(P.card:ℝ)*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card

theorem KTFurst_positive {B k m:ℕ}(hB:0 < B){s η:ℝ}(hKT:KTFurst B k m s η):
    PositiveKTFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J0,he,hEst⟩:=hKT (ρ/2) (by linarith)
  have hTail:∀ᶠ j:ℕ in atTop,(baseScale B j)^(ρ/2) < ((5:ℝ)^k)⁻¹:=
    (baseScale_positive_power_tendsto hB (by linarith:0 < ρ/2)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max J0 J1,he,?_⟩
  intro j hj P hP hHalf hPg hPKT M hM S hS hDir hSp
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let Q:=P.image R
  let F:=(P.biUnion S).image natDirection
  let S':=fun p=>(S (R p)).image natDirection
  have hδ:=baseScale_pos B j
  have hQ:Q.Nonempty:=hP.image _
  have hQG:GridPoints δ Q:=halfReflect_grid hPg
  have hQHalf:∀p∈Q,∀i,0 ≤ p i∧p i < 1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact halfReflect_half (hPg x hx) (hHalf x hx)
  have hQKT:LiteralGridKatzTao δ (k:ℝ) (δ^(-ε)) (B*j) Q:=halfReflect_KT_exact hPg hPKT
  have hF:F.Nonempty:=by
    obtain ⟨p,hp⟩:=hP
    have hSpos:0 < (S p).card:=by rw [hS p hp];exact hM
    obtain ⟨g,hg⟩:=Finset.card_pos.mp hSpos
    exact ⟨natDirection g,Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hg⟩)⟩
  have hFC:cellUnion (2^B) j F⊆unitCube (k*m):=natDirection_unitCells _ (fun g hg=>by
    obtain ⟨p,hp,hg⟩:=Finset.mem_biUnion.mp hg;exact hDir p hp g hg)
  have hS':∀p∈Q,S' p⊆F∧(S' p).card=M∧LiteralSpread B j (S' p) s (δ^(-ε)):=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S'
    rw [show R (R x)=x from halfReflect_invol δ x]
    refine ⟨Finset.image_subset_image (fun g hg=>Finset.mem_biUnion.mpr ⟨x,hx,hg⟩),?_,?_⟩
    · rw [Finset.card_image_of_injOn (natDirection_injOn (hDir x hx)),hS x hx]
    · exact natDirection_literalSpread (hDir x hx) (hSp x hx)
  have hLow:=hEst j ((le_max_left _ _).trans hj) F hF hFC Q hQ hQHalf hQG hQKT M hM S' hS'
  have hCount:Q.card=P.card:=Finset.card_image_of_injective _ (halfReflect_invol δ).injective
  rw [hCount] at hLow
  have hUp:((affineCellCount (B:=B) (N:=j) F Q S').card:ℝ) ≤ (5:ℝ)^k*(affineGridFamily (B*j) P S).card:=by
    exact_mod_cast positive_affine_count_reflected P S hDir
  have hSmall:(5:ℝ)^k*δ^(ρ/2) ≤ 1:=by
    have H:=hJ1 j ((le_max_right _ _).trans hj)
    change δ^(ρ/2) < ((5:ℝ)^k)⁻¹ at H
    exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left H (by positivity)) (by rw [mul_inv_cancel₀ (by positivity)])).le
  have hFinal:(5:ℝ)^k*(δ^(η+ρ)*(P.card:ℝ)*(M:ℝ)) ≤ δ^(η+ρ/2)*(P.card:ℝ)*(M:ℝ):=by
    rw [show δ^(η+ρ)=δ^(ρ/2)*δ^(η+ρ/2) by rw [←Real.rpow_add hδ];congr 1;ring]
    calc
      _=((5:ℝ)^k*δ^(ρ/2))*(δ^(η+ρ/2)*(P.card:ℝ)*(M:ℝ)):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity) hSmall
  exact le_of_mul_le_mul_left (hFinal.trans (hLow.trans hUp)) (by positivity:0 < (5:ℝ)^k)

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchProfileTailGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma cubeBranchLog_log_eq {d B:ℕ}(hB:0<B)(P:Finset (Param d))(i:ℕ):
    Real.log ((cubeParent B i P).card:ℝ)=macroLog B*cubeBranchLog B P i:=by
  unfold cubeBranchLog
  field_simp [(macroLog_pos hB).ne']

lemma cubeBranchLog_nearlinear_power {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hP:P.Nonempty){t ξ:ℝ}
    (hNear:∀i≤n,|cubeBranchLog B P i-t*(i:ℝ)|≤ξ*(n:ℝ)):
    ∀i≤n,(baseScale B n)^ξ*(baseScale B i)^(-t)≤(cubeParent B i P).card∧
      ((cubeParent B i P).card:ℝ)≤(baseScale B n)^(-ξ)*(baseScale B i)^(-t):=by
  intro i hi
  have hδ:=baseScale_pos B n
  have hr:=baseScale_pos B i
  have hA:0<(baseScale B n)^ξ*(baseScale B i)^(-t):=by positivity
  have hB':0<(baseScale B n)^(-ξ)*(baseScale B i)^(-t):=by positivity
  have hPi:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  have H:=abs_le.mp (hNear i hi)
  have HL:=mul_le_mul_of_nonneg_left H.1 (macroLog_pos hB).le
  have HU:=mul_le_mul_of_nonneg_left H.2 (macroLog_pos hB).le
  refine ⟨(Real.log_le_log_iff hA hPi).mp ?_,(Real.log_le_log_iff hPi hB').mp ?_⟩
  · rw [Real.log_mul (Real.rpow_pos_of_pos hδ ξ).ne' (Real.rpow_pos_of_pos hr (-t)).ne',
      Real.log_rpow hδ,Real.log_rpow hr,baseScale_log,baseScale_log,cubeBranchLog_log_eq hB]
    nlinarith only [HL]
  · rw [Real.log_mul (Real.rpow_pos_of_pos hδ (-ξ)).ne' (Real.rpow_pos_of_pos hr (-t)).ne',
      Real.log_rpow hδ,Real.log_rpow hr,baseScale_log,baseScale_log,cubeBranchLog_log_eq hB]
    nlinarith only [HU]

lemma cubeBranchLog_tail_power {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hP:P.Nonempty){t ξ:ℝ}{i:ℕ}
    (hTail:cubeBranchLog B P n-cubeBranchLog B P i≤t*((n:ℝ)-(i:ℝ))+ξ*(n:ℝ)):
    ((cubeParent B n P).card:ℝ)/(cubeParent B i P).card≤
      (baseScale B n)^(-ξ)*(baseScale B i/baseScale B n)^t:=by
  have hN:0<((cubeParent B n P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=n)
  have hI:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  have hδ:=baseScale_pos B n
  have hr:=baseScale_pos B i
  apply (Real.log_le_log_iff (div_pos hN hI) (by positivity)).mp
  rw [Real.log_div hN.ne' hI.ne',cubeBranchLog_log_eq hB,cubeBranchLog_log_eq hB,
    Real.log_mul (Real.rpow_pos_of_pos hδ (-ξ)).ne' (Real.rpow_pos_of_pos (div_pos hr hδ) t).ne',
    Real.log_rpow hδ,Real.log_rpow (div_pos hr hδ),Real.log_div hr.ne' hδ.ne',baseScale_log,baseScale_log]
  have H:=mul_le_mul_of_nonneg_left hTail (macroLog_pos hB).le
  nlinarith only [H]

/-- Literal all-dyadic-scale Katz–Tao bound for any subset of an
actual uniform grid reference whose terminal branching increments
obey the critical tail condition. -/
theorem uniform_tail_literal_KT {d B n:ℕ}{U P:Finset (Param d)}(hB:0<B)
    (hUg:GridPoints (baseScale B n) U)(hU:CubeUniform B n U)(hP:P⊆U)
    {t ξ:ℝ}(ht:0≤t)
    (hTail:∀i≤n,cubeBranchLog B U n-cubeBranchLog B U i≤t*((n:ℝ)-(i:ℝ))+ξ*(n:ℝ)):
    LiteralGridKatzTao (baseScale B n) t ((baseScale B n)^(-ξ)*((2:ℝ)^B)^t) (B*n) P:=by
  let δ:=baseScale B n
  have hUn:=cubeUniform_nonempty hU
  have hBlock:∀i≤n,∀u:Param d,((P.filter fun x=>snap (baseScale B i) x=u).card:ℝ)≤
      δ^(-ξ)*(baseScale B i/δ)^t:=by
    intro i hi u
    have hSub:P.filter (fun x=>snap (baseScale B i) x=u)⊆descendants B i n U u:=by
      unfold descendants
      rw [cubeParent_id hUg]
      exact Finset.filter_subset_filter _ hP
    calc
      _≤((descendants B i n U u).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
      _≤((cubeParent B n U).card:ℝ)/(cubeParent B i U).card:=by
        by_cases hu:u∈cubeParent B i U
        · exact (descendant_ratio hUg hU hi le_rfl hu).le
        · rw [descendants_eq_empty_of_notparent hi U hu,Finset.card_empty,Nat.cast_zero];positivity
      _≤_:=cubeBranchLog_tail_power hB hUn (hTail i hi)
  exact block_KT_to_literal hB (gridPoint_subset hUg hP) ht (Real.rpow_nonneg (baseScale_pos B n).le _) hBlock

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchProfileLocalGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000
/-- Dense subset of a genuinely near-linear reference satisfies the
actual all-radii regularity hypothesis with explicit relative losses. -/
theorem uniform_nearlinear_dense_regular {d B n:ℕ}{U P:Finset (Param d)}(hB:0 < B)
    (hUg:GridPoints (baseScale B n) U)(hU:CubeUniform B n U)
    (hBox:∀p∈U,p∈unitCube d)(hP:P⊆U)(hPn:P.Nonempty)
    {t ξ C:ℝ}(ht:0 ≤ t)(hξ:0 ≤ ξ)(hC:0 ≤ C)(hDensity:(U.card:ℝ) ≤ C*P.card)
    (hNear:∀i ≤ n,|cubeBranchLog B U i-t*(i:ℝ)| ≤ ξ*(n:ℝ)):
    RegularGridSupport (B*n) P t
      (max (C*(baseScale B n)^(-ξ))
        ((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*(baseScale B n)^(-2*ξ))):=by
  let δ:=baseScale B n
  let K:=max (C*δ^(-ξ)) ((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*δ^(-2*ξ))
  have hδ:=baseScale_pos B n
  have hPow:=cubeBranchLog_nearlinear_power hB (cubeUniform_nonempty hU) hNear
  refine ⟨hPn,gridPoint_subset hUg hP,fun p hp=>hBox p (hP hp),?_,?_⟩
  · have H:δ^ξ*δ^(-t) ≤ U.card:=by simpa only [cubeParent_id hUg] using (hPow n le_rfl).1
    have H':δ^(-t) ≤ δ^(-ξ)*(U.card:ℝ):=by
      rw [show δ^(-ξ)=(δ^ξ)⁻¹ from Real.rpow_neg hδ.le ξ]
      apply (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hδ ξ)).mpr
      linarith only [H]
    refine H'.trans ?_
    calc
      _ ≤ δ^(-ξ)*(C*P.card):=mul_le_mul_of_nonneg_left hDensity (by positivity)
      _=C*δ^(-ξ)*P.card:=by ring
      _ ≤ K*P.card:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · intro x r R hr hR
    have hR0:0 < R:=(hδ.trans_le hr).trans_le hR
    have hSub:closedPart P x R⊆U.filter fun p=>p∈ball x (2*R):=by
      intro p hp
      obtain ⟨hpP,hpR⟩:=closedPart_mem.mp hp
      exact Finset.mem_filter.mpr ⟨hP hpP,Metric.mem_ball.mpr (by linarith only [hpR,hR0])⟩
    have H:=uniform_nearlinear_all_radii hB hUg hU hBox ht hξ hPow x r (2*R) hr (by linarith only [hR,hR0])
    calc
      _ ≤ (projectionCoverCount r (U.filter fun p=>p∈ball x (2*R)):ℝ):=by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hSub)
      _ ≤ _:=H
      _=(5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*δ^(-2*ξ)*(R/r)^t:=by
        rw [mul_div_assoc,Real.mul_rpow (by norm_num) (div_nonneg hR0.le ((hδ.trans_le hr).le))]
        ring
      _ ≤ K*(R/r)^t:=mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (div_nonneg hR0.le (hδ.trans_le hr).le) _)
end
end R339.CSWZ

end

/-! ## R339.CSWZFurstLocalGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual local gain paid by consecutive direction cardinalities,
with common direction hypothesis discharged by the preceding
uniform coarse shadings. -/
theorem regular_step_local_gain {k m j n l M N:ℕ}(hln:l≤n)(he:j-n=l)
    {P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{t γ C:ℝ}(hC:1≤C)
    (R:FurstRegularStep k m j n l M N P S t γ C)(q:Param (k+m))(hq:q∈R.split.Q)
    (b u κ:ℝ)(hb:0<b)(hu:0≤u)(hκ:0≤κ)(hκu:u≤b*κ)
    (hReady:regularStepLoss (k+m) N t*C^2≤(dyScale l)^(-b))
    (hCommon:RegularCommonAt k m l t γ u b)
    (gNext:Lattice (k*m))(Hnext Mnext:ℕ)(hHnext:0<Hnext)(hMnext:0<Mnext)
    (hNext:Hnext≤((R.split.T q).filter fun v=>directionParent n l v=gNext).card)
    (hNextSize:R.split.Mc≤ stickyDirectionLoss N*Hnext*Mnext):
    let Fz:ℝ:=(affineGridFamily (j-n) (zoomPoints n q (R.split.W q)) (zoomShadings n q (R.split.Z q))).card
    (dyScale l)^(-u)*((R.split.Mz q:ℝ)/(Mnext:ℝ))^κ ≤
      2*(stickyDirectionLoss N:ℝ)^κ*(Fz/(R.split.Mz q:ℝ)):=by
  let D:=R.split
  let U:=(D.T q).image (directionParent n l)
  let Pz:=zoomPoints n q (D.W q)
  let Sz:=zoomShadings n q (D.Z q)
  let Fz:ℝ:=(affineGridFamily l Pz Sz).card
  have hMz:=D.Mz_pos q hq
  have hDa:∀p∈D.W q,D.Z q p⊆U:=by
    intro p hp v hv
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hv)
    change directionParent j (j-n) w∈U
    rw [he,←directionParent_nested hln]
    exact Finset.mem_image_of_mem _ (D.fine_parent q hq p hp w hw)
  have hDcnt:U.card*D.L=D.Mc:=by
    have H:=(direction_uniform_parent_count (D.T q) D.L (D.T_uniform q hq)).symm.trans (D.T_card q hq)
    exact (Nat.mul_comm _ _).trans H
  have hDN:U.card≤ stickyDirectionLoss N*Mnext:=by
    have hHL:Hnext≤D.L:=by
      have hg:gNext∈U:=by
        have Hpos:0<((D.T q).filter fun v=>directionParent n l v=gNext).card:=hHnext.trans_le hNext
        obtain ⟨v,hv⟩:=Finset.card_pos.mp Hpos
        exact Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩
      exact hNext.trans_eq (D.T_uniform q hq gNext hg)
    apply Nat.le_of_mul_le_mul_right _ D.L_pos
    rw [hDcnt]
    exact hNextSize.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHL)).trans_eq (by ring))
  have hSz:∀v∈Pz,Sz v⊆U∧(Sz v).card=D.Mz q:=by
    intro v hv
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
    change D.Z q (q+dyScale n•zoomMap n q p)⊆U∧(D.Z q (q+dyScale n•zoomMap n q p)).card=D.Mz q
    rw [zoomMap_inv]
    exact ⟨hDa p hp,D.Z_card q hq p hp⟩
  have hPzReg:RegularGridSupport l Pz t ((dyScale l)^(-b)):=by
    have H:=R.zoom_regular q hq
    rw [he] at H
    exact regularGridSupport_mono hReady H
  obtain ⟨v,hv⟩:=hPzReg.1
  have hMzU:D.Mz q≤U.card:=by
    rw [←(hSz v hv).2]
    exact Finset.card_le_card (hSz v hv).1
  have hU:U.Nonempty:=Finset.card_pos.mp (hMz.trans_le hMzU)
  have hUdir:∀v∈U,∀i,|gridCenter (dyScale l) v i|≤1:=by
    intro v hv i
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    have H:=snap_unit (dyScale_pos l) (R.coarse_dir q hq w hw) i
    change |snap (dyScale l) (gridCenter (dyScale n) w) i|≤1
    exact abs_le.mpr ⟨by linarith [H.1],H.2⟩
  have hUSp:=direction_uniform_parent_spread hln (D.T q) D.L D.L_pos γ ((furstLoss N:ℝ)*C)
    (mul_nonneg (by positivity) (by linarith)) (D.T_uniform q hq) (D.T_spread q hq)
  have hUSp':directionGridSpread l U γ ((dyScale l)^(-b)):=by
    have hKA: (furstLoss N:ℝ)≤regularStepLoss (k+m) N t:=(regularStepLoss_bounds (k+m) N t).2.2.2.2.2.1
    have hCsq:C≤C^2:=by nlinarith only [hC,mul_nonneg (show 0≤C by linarith) (sub_nonneg.mpr hC)]
    exact directionGridSpread_mono_constant ((mul_le_mul hKA hCsq (by linarith) (by linarith)).trans hReady) hUSp
  have hGood: (dyScale l)^b*(U.card:ℝ)≤D.Mz q→(D.Mz q:ℝ)*(dyScale l)^(-u)/2≤Fz:=
    fun hFrac=>hCommon Pz hPzReg U hU hUdir hUSp' (D.Mz q) hMz hFrac Sz hSz
  have hTrivN:D.Mz q≤(affineGridFamily l Pz Sz).card:=by
    rw [←(hSz v hv).2]
    exact affineGridFamily_shading_lower hv
  have hTriv:(D.Mz q:ℝ)≤Fz:=by unfold Fz;exact_mod_cast hTrivN
  have hGain:=telescoping_projection_gain (δ:=dyScale l) (b:=b) (u:=u) (κ:=κ) (M:=(D.Mz q:ℝ)) (Mnext:=(Mnext:ℝ))
    (K:=(stickyDirectionLoss N:ℝ)) (D:=(U.card:ℝ)) (F:=Fz)
    (dyScale_pos l) (dyScale_le_one l) hb hu hκ hκu (by exact_mod_cast hMz) (by exact_mod_cast hMnext)
    (by unfold stickyDirectionLoss furstLoss;positivity) (by exact_mod_cast hMzU) (by exact_mod_cast hDN) hTriv hGood
  dsimp only
  rw [he]
  exact hGain

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstStickyPath -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual regular multiscale path inequality with finite reserve
budget and genuine telescoping of zoomed direction cardinalities. -/
theorem actual_sticky_path {k m Jbase l:ℕ}(hl:0 < l)(t γ u b κ:ℝ)(ht:0 ≤ t)(hu:0 ≤ u)(hb:0 < b)(hκ:0 ≤ κ)(hκu:u≤b*κ)
    (hCommon:RegularCommonAt k m l t γ u b):
    let N:=(Jbase+2)*(k+m+k*m)
    let K:=regularStepLoss (k+m) N t
    ∀h j:ℕ,(h+2)*l≤j→j≤Jbase→∀C:ℝ,1≤C→(K*C)^(2^(h+1))≤(dyScale l)^(-b)→
    ∀P:Finset (Param (k+m)),RegularGridSupport j P t C→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→
      (∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m))→
      (∀p∈P,directionGridSpread j (S p) γ C)→
      StickyPathWitness k m j l h M N P S u κ:=by
  let N:=(Jbase+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N t
  dsimp only
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro j hj hjB C hC hReserve P hReg M hM S hS hDir hSp
    let n:=j-l
    have hl2:2*l≤j:=(Nat.mul_le_mul_right l (by omega:2≤h+2)).trans hj
    have hnl:l≤n:=by unfold n;omega
    have hnj:n≤j:=Nat.sub_le _ _
    have he:j-n=l:=Nat.sub_sub_self (by omega)
    have hK:1≤K:=(regularStepLoss_bounds (k+m) N t).1
    obtain ⟨hN,hMN⟩:=actual_grid_configuration_bound hjB P hReg.1 hReg.2.1 hReg.2.2.1 S M hS hDir
    obtain ⟨R⟩:=actual_furst_regular_step hnj hnl P S M N hM hMN hN t γ C ht hC hReg hS hDir hSp
    let D:=R.split
    by_cases h0:h=0
    · obtain ⟨q,hq⟩:=R.coarse_regular.1
      obtain ⟨p,hp,g,hHz,hMz,hCap,hCount,hSize⟩:=regular_step_first_witness he R q hq
      refine ⟨p,hp,g,D.Hz q,D.Mz q,hHz,hMz,hCap,hCount,hSize,?_⟩
      have hF:M≤(affineGridFamily j P S).card:=by rw [←hS p hp];exact affineGridFamily_shading_lower hp
      have hR:((D.Mz q:ℝ)/(stickyDirectionCap k m l:ℝ))^κ≤1:=Real.rpow_le_one (by positivity)
        ((div_le_one (by unfold stickyDirectionCap;positivity)).mpr (by exact_mod_cast hCap)) hκ
      rw [h0]
      simpa using hR.trans ((le_div_iff₀ (by exact_mod_cast hM)).mpr (by simpa using (show (M:ℝ)≤(affineGridFamily j P S).card by exact_mod_cast hF)))
    · let h':=h-1
      have hE:h=h'+1:=by unfold h';omega
      have hnLower:(h'+2)*l≤n:=by
        have H: (h'+2)*l+l≤j:=by rw [show (h'+2)*l+l=(h+2)*l by rw [hE];ring];exact hj
        unfold n
        omega
      let C1:=K*C^2
      have hC1:1≤C1:=one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hC)
      rw [hE] at hReserve
      have hR1:=sticky_reserve_next hK hC (h'+1) hReserve
      have hReady:C1≤(dyScale l)^(-b):=hR1.1
      have hRchild:(K*C1)^(2^(h'+1))≤(dyScale l)^(-b):=hR1.2
      have hCoarseSp:∀q∈D.Q,directionGridSpread n (D.T q) γ C1:=by
        intro q hq
        have hKA: (furstLoss N:ℝ)≤K:=(regularStepLoss_bounds (k+m) N t).2.2.2.2.2.1
        have hCsq:C≤C^2:=by nlinarith only [hC,mul_nonneg (show 0≤C by linarith) (sub_nonneg.mpr hC)]
        exact directionGridSpread_mono_constant (mul_le_mul hKA hCsq (by linarith) (by linarith)) (D.T_spread q hq)
      obtain ⟨q,hq,gNext,Hnext,Mnext,hHnext,hMnext,hCapNext,hNext,hNextSize,hRec⟩:=
        ih h' (by omega) n hnLower (hnj.trans hjB) C1 hC1 hRchild D.Q R.coarse_regular D.Mc D.Mc_pos D.T D.T_card R.coarse_dir hCoarseSp
      obtain ⟨p,hp,g,hHz,hMz,hCap,hCount,hSize⟩:=regular_step_first_witness he R q hq
      have hGain:=regular_step_local_gain hnl he hC R q hq b u κ hb hu hκ hκu hReady hCommon gNext Hnext Mnext hHnext hMnext hNext hNextSize
      let Fz:ℝ:=(affineGridFamily (j-n) (zoomPoints n q (D.W q)) (zoomShadings n q (D.Z q))).card
      let Fc:ℝ:=(affineGridFamily n D.Q D.T).card
      let F0:ℝ:=(affineGridFamily j P S).card
      let L:ℝ:=2*(stickyDirectionLoss N:ℝ)^κ
      have hPmon:(affineGridFamily j R.P0 S).card≤(affineGridFamily j P S).card:=Finset.card_le_card (affineGridFamily_mono R.P0_sub (fun _ _=>Finset.Subset.refl _))
      have hPro:=D.product q hq
      have hProdN: (affineGridFamily n D.Q D.T).card*(affineGridFamily (j-n) (zoomPoints n q (D.W q)) (zoomShadings n q (D.Z q))).card*M
          ≤furstProductLoss k m N*(affineGridFamily j P S).card*D.Mc*D.Mz q:=
        hPro.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPmon)))
      have hProd':Fc*Fz*(M:ℝ)≤(furstProductLoss k m N:ℝ)*F0*(D.Mc:ℝ)*(D.Mz q:ℝ):=by unfold Fc Fz F0;exact_mod_cast hProdN
      have hPL:0<(furstProductLoss k m N:ℝ):=by unfold furstProductLoss furstLoss;positivity
      have hL:0<L:=by unfold L stickyDirectionLoss furstLoss;positivity
      have hRec':(dyScale l)^(-u*(h':ℝ))*((Mnext:ℝ)/(stickyDirectionCap k m l:ℝ))^κ≤((furstProductLoss k m N:ℝ)*L)^h'*(Fc/(D.Mc:ℝ)):=by
        convert hRec using 1 <;> unfold stickyPathLoss L Fc <;> ring
      have H:=sticky_path_scalar_step (δ:=dyScale l) (u:=u) (κ:=κ) (m:=(D.Mz q:ℝ)) (mn:=(Mnext:ℝ))
        (Dmax:=(stickyDirectionCap k m l:ℝ)) (Fc:=Fc) (Fz:=Fz) (F0:=F0) (Mc:=(D.Mc:ℝ)) (M:=(M:ℝ))
        (P:=(furstProductLoss k m N:ℝ)) (L:=L) (h:=h') (dyScale_pos l) (by exact_mod_cast hMz) (by exact_mod_cast hMnext)
        (by unfold stickyDirectionCap;positivity) (by exact_mod_cast hM) (by exact_mod_cast D.Mc_pos) hPL hL
        (by unfold F0;positivity) (by unfold Fz;positivity) (by unfold Fc;positivity) hκ hProd' hRec' hGain
      refine ⟨p,hp,g,D.Hz q,D.Mz q,hHz,hMz,hCap,hCount,hSize,?_⟩
      rw [hE]
      convert H using 1 <;> unfold stickyPathLoss L F0 <;> ring

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstSubexponential -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Explicit dyadic subexponential budget. Closure under the
finite polynomial operations in the multiscale proof is proved
from actual real exponential asymptotics. -/
def SubexpBudget (f:ℕ→ℝ):Prop:=(∀j,0≤f j)∧∀a:ℝ,0<a→∀ᶠ j:ℕ in atTop,f j≤(dyScale j)^(-a)

lemma subexpBudget_const {c:ℝ}(hc:0≤c):SubexpBudget (fun _=>c):=by
  refine ⟨fun _=>hc,?_⟩
  intro a ha
  have H:=((dyScale_pos_power_zero ha).const_mul c).eventually (gt_mem_nhds (by simp:c*0<(1:ℝ)))
  filter_upwards [H] with j hj
  rw [Real.rpow_neg (dyScale_pos j).le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos (dyScale_pos j) a)]
  exact hj.le

lemma subexpBudget_natCast:SubexpBudget (fun j=>(j:ℝ)):=by
  refine ⟨fun j=>Nat.cast_nonneg _,?_⟩
  intro a ha
  have H:=dyScale_quadratic_decay ha
  have hE:=H.eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  filter_upwards [hE] with j hj
  rw [Real.rpow_neg (dyScale_pos j).le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos (dyScale_pos j) a)]
  refine le_of_lt ((mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) j]) (Real.rpow_nonneg (dyScale_pos j).le a)).trans_lt hj)

lemma subexpBudget_add {f g:ℕ→ℝ}(hf:SubexpBudget f)(hg:SubexpBudget g):SubexpBudget (fun j=>f j+g j):=by
  refine ⟨fun j=>add_nonneg (hf.1 j) (hg.1 j),?_⟩
  intro a ha
  filter_upwards [hf.2 (a/2) (by linarith),hg.2 (a/2) (by linarith),(subexpBudget_const (show 0≤(2:ℝ) by norm_num)).2 (a/2) (by linarith)] with j h1 h2 h3
  calc
    _≤2*(dyScale j)^(-(a/2)):=by linarith only [h1,h2]
    _≤(dyScale j)^(-(a/2))*(dyScale j)^(-(a/2)):=mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (dyScale_pos j).le _)
    _=_:=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring

lemma subexpBudget_mul {f g:ℕ→ℝ}(hf:SubexpBudget f)(hg:SubexpBudget g):SubexpBudget (fun j=>f j*g j):=by
  refine ⟨fun j=>mul_nonneg (hf.1 j) (hg.1 j),?_⟩
  intro a ha
  filter_upwards [hf.2 (a/2) (by linarith),hg.2 (a/2) (by linarith)] with j h1 h2
  exact (mul_le_mul h1 h2 (hg.1 j) (Real.rpow_nonneg (dyScale_pos j).le _)).trans_eq (by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring)

lemma subexpBudget_rpow {f:ℕ→ℝ}(hf:SubexpBudget f){s:ℝ}(hs:0≤ s):SubexpBudget (fun j=>(f j)^s):=by
  refine ⟨fun j=>Real.rpow_nonneg (hf.1 j) _,?_⟩
  intro a ha
  let c:=a/(s+1)
  have hc:0<c:=div_pos ha (by linarith)
  have H:c*s≤a:=by
    have H1:c*(s+1)=a:=(div_mul_cancel₀ _ (by linarith))
    linarith only [H1,hc]
  filter_upwards [hf.2 c hc] with j hj
  exact (Real.rpow_le_rpow (hf.1 j) hj hs).trans (by rw [←Real.rpow_mul (dyScale_pos j).le];exact Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith))

lemma subexpBudget_pow {f:ℕ→ℝ}(hf:SubexpBudget f)(s:ℕ):SubexpBudget (fun j=>(f j)^s):=by
  simpa only [Real.rpow_natCast] using subexpBudget_rpow hf (Nat.cast_nonneg (α:=ℝ) s)

lemma regularStepLoss_subexp (k m:ℕ)(t:ℝ):
    SubexpBudget (fun j=>regularStepLoss (k+m) ((j+2)*(k+m+k*m)) t):=by
  unfold regularStepLoss furstQloss furstLocalLoss furstLoss
  push_cast
  repeat' first | apply subexpBudget_add | apply subexpBudget_mul | apply subexpBudget_pow
  all_goals first | exact subexpBudget_natCast | apply subexpBudget_const; positivity

lemma stickyPathLoss_subexp (k m:ℕ)(κ:ℝ)(hκ:0≤κ):
    SubexpBudget (fun j=>stickyPathLoss k m ((j+2)*(k+m+k*m)) κ):=by
  unfold stickyPathLoss stickyDirectionLoss furstProductLoss furstLoss
  push_cast
  repeat' first | apply subexpBudget_add | apply subexpBudget_mul | apply subexpBudget_pow | apply subexpBudget_rpow _ hκ
  all_goals first | exact subexpBudget_natCast | apply subexpBudget_const; positivity

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstStickyComplete -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma floor_block_lower (j H:ℕ)(hH:0<H):
    (j:ℝ)/(H:ℝ)-1 ≤ (j/H:ℕ):=by
  have H0:=Nat.div_add_mod j H
  have H1:=Nat.mod_lt j hH
  have H0':(H:ℝ)*(j/H:ℕ)+(j%H:ℕ)=j:=by exact_mod_cast H0
  have H1':(j%H:ℕ)<(H:ℝ):=by exact_mod_cast H1
  apply (sub_le_iff_le_add).2
  exact (div_le_iff₀ (by exact_mod_cast hH : 0<(H:ℝ))).mpr (by linarith only [H0',H1'])

/-- Complete finite regular sticky Furstenberg theorem in the
positive matrix chart, for point-dependent rank-one spread-out
shadings. Covers every sufficiently fine dyadic scale and the
full subcritical/supercritical target min(t,k); the proof is an
actual multiscale refinement and telescoping cardinality argument. -/
theorem actual_sticky_regular_furst {k m:ℕ}(hk:0 < k)(hm:0 < m)(t γ η:ℝ)(ht:0 ≤ t)(hγ:0 < γ)(hγ1:γ ≤ 1)(hη:0 < η):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀j≥J,∀P:Finset (Param (k+m)),
    RegularGridSupport j P t ((dyScale j)^(-ε))→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m))→
      (∀p∈P,directionGridSpread j (S p) γ ((dyScale j)^(-ε)))→
    (dyScale j)^(η-min t k)*(M:ℝ)≤(affineGridFamily j P S).card:=by
  let v:=min t (k:ℝ)
  have hv:0≤v:=le_min ht (Nat.cast_nonneg _)
  by_cases hηv:v≤η
  · refine ⟨1,by norm_num,0,?_⟩
    intro j hj P hReg M hM S hS hDir hSp
    obtain ⟨p,hp⟩:=hReg.1
    have H:M≤(affineGridFamily j P S).card:=by rw [←hS p hp];exact affineGridFamily_shading_lower hp
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (Real.rpow_le_one (dyScale_pos j).le (dyScale_le_one j) (by linarith))).trans (by exact_mod_cast H)
  let u:=v-η/4
  have hu:0<u:=by unfold u;linarith only [hη,lt_of_not_ge hηv]
  have hut:u<t:=by unfold u;linarith only [min_le_left t (k:ℝ),hη]
  have huk:u<k:=by unfold u;linarith only [min_le_right t (k:ℝ),hη]
  obtain ⟨b,hb,J0,hCommon⟩:=actual_regular_furst_common hk hm t γ u ht hγ hγ1 hu.le hut huk
  let κ:=u/b
  have hκ:0≤κ:=div_nonneg hu.le hb.le
  have hκu:u≤b*κ:=by unfold κ;rw [←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
  let D:ℝ:=(k*m:ℕ)
  have hD:0≤D:=by positivity
  obtain ⟨H,hH⟩:=exists_nat_gt (max 3 (4*(2*u+κ*D+1)/η))
  have hH3:3≤H:=by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hH): (3:ℝ)≤H)
  have hH0:0<H:=by omega
  let h:=H-2
  have hHe:h+2=H:=Nat.sub_add_cancel (by omega)
  let E:=u*(h:ℝ)-κ*D
  have hE:E/(H:ℝ)>v-η/2:=by
    have HH:4*(2*u+κ*D+1)/η < (H:ℝ):=(le_max_right _ _).trans_lt hH
    have H1:4*(2*u+κ*D+1)<(H:ℝ)*η:=(div_lt_iff₀ hη).mp HH
    have Hh:(h:ℝ)+2=H:=by exact_mod_cast hHe
    apply (lt_div_iff₀ (by exact_mod_cast hH0)).mpr
    have HE:E=u*(H:ℝ)-(2*u+κ*D):=by unfold E;rw [←Hh];ring
    have H2:2*u+κ*D<(H:ℝ)*(η/4):=by
      rw [show (H:ℝ)*(η/4)=((H:ℝ)*η)/4 by ring]
      exact (lt_div_iff₀ (by norm_num:0<(4:ℝ))).mpr (by linarith only [H1])
    rw [HE,show u=v-η/4 from rfl]
    rw [show (v-η/4)*(H:ℝ)-(2*(v-η/4)+κ*D)=(v-η/2)*(H:ℝ)+((H:ℝ)*(η/4)-(2*u+κ*D)) by unfold u;ring]
    linarith only [H2]
  have hE0:0<E:=by
    have H1:0<E/(H:ℝ):=by linarith only [hE,lt_of_not_ge hηv,hη]
    exact (div_pos_iff_of_pos_right (show 0<(H:ℝ) by exact_mod_cast hH0)).mp H1
  let ε:=b/(8*(H:ℝ)*(2^(h+1):ℕ))
  have hε:0<ε:=div_pos hb (by positivity)
  have hEp:2*ε*((2^(h+1):ℕ):ℝ)=b/(4*(H:ℝ)):=by unfold ε;field_simp;ring
  have hK:=regularStepLoss_subexp k m t
  have hL:=subexpBudget_pow (stickyPathLoss_subexp k m κ hκ) h
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp ((hK.2 ε hε).and (hL.2 (η/4) (by linarith)))
  obtain ⟨J2,hJ2⟩:=exists_nat_gt ((E+2*κ*D)/(η/4))
  let J:=max J1 (max J2 (H*(J0+2)))
  refine ⟨ε,hε,J,?_⟩
  intro j hj P hReg M hM S hS hDir hSp
  let l:=j/H
  have hjH:H*(J0+2)≤j:= (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  have hl0:J0+2≤l:=by unfold l;exact (Nat.le_div_iff_mul_le hH0).mpr (by simpa [mul_comm] using hjH)
  have hl:0<l:=by omega
  have hlJ:J0≤l:=by omega
  have hlH:(h+2)*l≤j:=by rw [hHe];unfold l;exact Nat.mul_div_le _ _
  have hj1:J1≤j:=by unfold J at hj;omega
  have hj2:J2≤j:=by unfold J at hj;omega
  let N:=(j+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N t
  let C:=(dyScale j)^(-ε)
  have hC:1≤C:=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (neg_nonpos.mpr hε.le)
  have hFloor:=floor_block_lower j H hH0
  have hj2H:(2*(H:ℝ))≤j:=by
    exact_mod_cast (show 2*H≤j from (Nat.mul_le_mul_left H (show 2≤J0+2 by omega)).trans hjH |> fun h=>by simpa [Nat.mul_comm] using h)
  have hFloor2:(j:ℝ)/(2*(H:ℝ))≤l:=by
    have H0:(2*(H:ℝ))≠0:=by positivity
    have H1:1≤(j:ℝ)/(2*(H:ℝ)):=(le_div_iff₀ (by positivity)).mpr (by simpa using hj2H)
    have H2:(j:ℝ)/(H:ℝ)=2*((j:ℝ)/(2*(H:ℝ))):=by ring
    rw [H2] at hFloor
    exact le_trans (by linarith only [H1]) hFloor
  have hReserve:(K*C)^(2^(h+1))≤(dyScale l)^(-b):=by
    have hKC:K≤C:=(hJ1 j hj1).1
    have H1:K*C≤(dyScale j)^(-(2*ε)):=by
      exact (mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg (dyScale_pos j).le _)).trans_eq (by unfold C;rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring)
    calc
      _≤((dyScale j)^(-(2*ε)))^(2^(h+1)):=pow_le_pow_left₀ (mul_nonneg (hK.1 j) (Real.rpow_nonneg (dyScale_pos j).le _)) H1 _
      _=(dyScale j)^(-(b/(4*(H:ℝ)))):=by rw [←Real.rpow_mul_natCast (dyScale_pos j).le,neg_mul,hEp]
      _≤_:=by
        rw [dyScale_pow_exp,dyScale_pow_exp]
        apply Real.exp_le_exp.mpr
        have H1:b*((j:ℝ)/(2*(H:ℝ)))≤b*(l:ℝ):=mul_le_mul_of_nonneg_left hFloor2 hb.le
        have H2:b/(4*(H:ℝ))*(j:ℝ)≤b*((j:ℝ)/(2*(H:ℝ))):=by
          rw [show b/(4*(H:ℝ))*(j:ℝ)= b*((j:ℝ)/(2*(H:ℝ)))/2 by ring]
          have H3:0≤b*((j:ℝ)/(2*(H:ℝ))):=by positivity
          linarith only [H3]
        have HH:=mul_le_mul_of_nonneg_right (H2.trans H1) (Real.log_nonneg (by norm_num:1≤(2:ℝ)))
        convert HH using 1 <;> ring
  obtain ⟨p,hp,g,Hz,Mz,hHz,hMz,hCap,hMult,hSize,hPath⟩:=
    actual_sticky_path (k:=k) (m:=m) (Jbase:=j) hl t γ u b κ ht hu.le hb hκ hκu (hCommon l hlJ)
      h j hlH le_rfl C hC hReserve P hReg M hM S hS hDir hSp
  have hPathL:stickyPathLoss k m N κ^h≤(dyScale j)^(-(η/4)):=(hJ1 j hj1).2
  have hCapPos:0<(stickyDirectionCap k m l:ℝ):=by unfold stickyDirectionCap;positivity
  have hCapPow:((1:ℝ)/(stickyDirectionCap k m l:ℝ))^κ≤((Mz:ℝ)/(stickyDirectionCap k m l:ℝ))^κ:=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hMz)) hCapPos.le) hκ
  have hLower:(dyScale j)^(-(v-3*η/4))≤(dyScale l)^(-u*(h:ℝ))*((1:ℝ)/(stickyDirectionCap k m l:ℝ))^κ:=by
    have HJ:(E+2*κ*D)/(η/4)<(j:ℝ):=hJ2.trans_le (by exact_mod_cast hj2)
    have HJ':E+2*κ*D<(j:ℝ)*(η/4):=(div_lt_iff₀ (by positivity)).mp HJ
    have hF:=mul_le_mul_of_nonneg_left hFloor hE0.le
    have hV: (v-η/2)*(j:ℝ)≤E*((j:ℝ)/(H:ℝ)):=by
      have H:=mul_le_mul_of_nonneg_right hE.le (Nat.cast_nonneg (α:=ℝ) j)
      convert H using 1 <;> ring
    have hExponent:(v-3*η/4)*(j:ℝ)≤E*l-2*κ*D:=by nlinarith only [HJ',hF,hV]
    have hCapExp:(stickyDirectionCap k m l:ℝ)=Real.exp (((l:ℝ)+2)*D*Real.log 2):=by
      unfold stickyDirectionCap D
      push_cast
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num:0<(2:ℝ))]
      push_cast
      congr 1 <;> ring
    rw [dyScale_pow_exp,dyScale_pow_exp,hCapExp,one_div,←Real.exp_neg,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have HH:=mul_le_mul_of_nonneg_right hExponent (Real.log_nonneg (by norm_num:1≤(2:ℝ)))
    unfold E at HH
    convert HH using 1 <;> ring
  have hTot:=hLower.trans ((mul_le_mul_of_nonneg_left hCapPow (Real.rpow_nonneg (dyScale_pos l).le _)).trans hPath)
  have hM0:0<(M:ℝ):=by exact_mod_cast hM
  have hF0:0≤((affineGridFamily j P S).card:ℝ):=Nat.cast_nonneg _
  have H:=hTot.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPathL hF0) hM0.le)
  have HH:=(le_div_iff₀ hM0).mp H
  -- Divide the positive exponential loss and combine the two powers.
  have hExp:(dyScale j)^(η-v)*(M:ℝ)*(dyScale j)^(-(η/4))=(dyScale j)^(-(v-3*η/4))*(M:ℝ):=by
    rw [show (dyScale j)^(η-v)*(M:ℝ)*(dyScale j)^(-(η/4))=((dyScale j)^(η-v)*(dyScale j)^(-(η/4)))*(M:ℝ) by ring,←Real.rpow_add (dyScale_pos j),show η-v+ -(η/4)= -(v-3*η/4) by ring]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (dyScale_pos j) _)).mp
  rw [hExp,mul_comm ((affineGridFamily j P S).card:ℝ)]
  exact HH 

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstUniformExponent -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma regularGridSupport_perturb_exponent {d j:ℕ}{P:Finset (Param d)}{t t' C a:ℝ}
    (ht:0 ≤ t)(ht':0 ≤ t')(ha:0 ≤ a)(hClose:|t-t'| ≤ a)(hC:0 ≤ C)
    (H:RegularGridSupport j P t C):
    RegularGridSupport j P t' (C*(dyScale j)^(-a)):=by
  let δ:=dyScale j
  have hδ:=dyScale_pos j
  have hδ1:=dyScale_le_one j
  have hDa:1 ≤ δ^(-a):=by simpa [δ] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr ha)
  have hTa:t' ≤ t+a:=by linarith only [(abs_le.mp hClose).1]
  have hT'a:t ≤ t'+a:=by linarith only [(abs_le.mp hClose).2]
  refine ⟨H.1,H.2.1,H.2.2.1,?_,?_⟩
  · change δ^(-t') ≤ C*δ^(-a)*(P.card:ℝ)
    have hPow:δ^(-t') ≤ δ^(-t)*δ^(-a):=by
      rw [←Real.rpow_add hδ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hTa])
    exact hPow.trans ((mul_le_mul_of_nonneg_right H.2.2.2.1 (Real.rpow_nonneg hδ.le _)).trans_eq (by ring))
  · intro x r R hr hR
    have hr0:0 < r:=hδ.trans_le hr
    have hR0:0 < R:=hr0.trans_le hR
    have hRatio:1 ≤ R/r:=(one_le_div hr0).mpr hR
    by_cases hr1:r ≤ 1
    · let T:=min R 1
      have hTr:r ≤ T:=le_min hR hr1
      have hT1:T ≤ 1:=min_le_right _ _
      have hT0:0 < T:=hr0.trans_le hTr
      have hRatio1:1 ≤ T/r:=(one_le_div hr0).mpr hTr
      have hRatio2:T/r ≤ δ⁻¹:=by
        have H1:T/r ≤ 1/r:=div_le_div_of_nonneg_right hT1 hr0.le
        exact H1.trans (by rw [one_div];exact inv_anti₀ hδ hr)
      have hU:(projectionCoverCount r (closedPart P x R):ℝ) ≤ C*(T/r)^t:=by
        by_cases H':R ≤ 1
        · simpa [T,min_eq_left H'] using H.2.2.2.2 x r R hr hR
        · have hS:closedPart P x R⊆P:=fun p hp=>(closedPart_mem.mp hp).1
          rw [show T=1 from min_eq_right (le_of_lt (lt_of_not_ge H'))]
          have HH:=H.2.2.2.2 0 r 1 hr hr1
          rw [unit_closedPart_eq H.2.2.1] at HH
          exact (by exact_mod_cast coverCount_mono r hS : (projectionCoverCount r (closedPart P x R):ℝ) ≤ projectionCoverCount r P).trans HH
      have hPwr:(T/r)^t ≤ (R/r)^t'*δ^(-a):=by
        calc
          _ ≤ (T/r)^(t'+a):=Real.rpow_le_rpow_of_exponent_le hRatio1 hT'a
          _=(T/r)^t'*(T/r)^a:=Real.rpow_add (div_pos hT0 hr0) _ _
          _ ≤ (R/r)^t'*(δ⁻¹)^a:=mul_le_mul (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (min_le_left _ _) hr0.le) ht')
            (Real.rpow_le_rpow (by positivity) hRatio2 ha) (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
          _=_:=by rw [Real.inv_rpow hδ.le,Real.rpow_neg hδ.le]
      exact hU.trans ((mul_le_mul_of_nonneg_left hPwr hC).trans_eq (by ring))
    · have hrL:1 ≤ r:=le_of_lt (lt_of_not_ge hr1)
      have hAll:P=closedPart P 0 r:=by
        apply Finset.Subset.antisymm
        · intro p hp
          have H':p∈closedPart P 0 1:=by rw [unit_closedPart_eq H.2.2.1];exact hp
          exact closedPart_mem.mpr ⟨hp,(closedPart_mem.mp H').2.trans hrL⟩
        · exact fun p hp=>(closedPart_mem.mp hp).1
      have hU:=H.2.2.2.2 0 r r hr le_rfl
      rw [←hAll,div_self hr0.ne',Real.one_rpow,mul_one] at hU
      have hS:closedPart P x R⊆P:=fun p hp=>(closedPart_mem.mp hp).1
      have hBound:(projectionCoverCount r (closedPart P x R):ℝ) ≤ C:=
        (by exact_mod_cast coverCount_mono r hS : (projectionCoverCount r (closedPart P x R):ℝ) ≤ projectionCoverCount r P).trans hU
      exact hBound.trans ((le_mul_of_one_le_right hC hDa).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hRatio ht')))

/-- Uniform version of the sticky theorem over a compact interval
of dimensions, obtained by actual exponent perturbation and a
finite compact subcover, as needed in CSWZ II Lemma 3.7. -/
theorem actual_regular_furst_uniform_exponent {k m:ℕ}(hk:0 < k)(hm:0 < m)(D γ η:ℝ)
    (hD:0 ≤ D)(hγ:0 < γ)(hγ1:γ ≤ 1)(hη:0 < η):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀t∈Icc (0:ℝ) D,∀j ≥ J,∀P:Finset (Param (k+m)),
      RegularGridSupport j P t ((dyScale j)^(-ε))→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
        (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m))→
        (∀p∈P,directionGridSpread j (S p) γ ((dyScale j)^(-ε)))→
      (dyScale j)^(η-min t k)*(M:ℝ) ≤ (affineGridFamily j P S).card:=by
  let I:=Icc (0:ℝ) D
  have hLocal:=fun t:I=>actual_sticky_regular_furst hk hm t.1 γ (η/2) t.2.1 hγ hγ1 (by positivity)
  choose ε hε J hLocal using hLocal
  let r:=fun t:I=>min (ε t/4) (η/4)
  have hr:∀t,0 < r t:=fun t=>lt_min (div_pos (hε t) (by norm_num)) (div_pos hη (by norm_num))
  have hCover:I⊆⋃t:I,Metric.ball t.1 (r t):=by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,by rw [Metric.mem_ball,dist_self];exact hr _⟩
  obtain ⟨T,hT⟩:=isCompact_Icc.elim_finite_subcover (fun t:I=>Metric.ball t.1 (r t)) (fun _=>isOpen_ball) hCover
  have hTn:T.Nonempty:=by
    obtain ⟨t,ht,_⟩:=Set.mem_iUnion₂.mp (hT (show (0:ℝ)∈I from ⟨le_rfl,hD⟩))
    exact ⟨t,ht⟩
  let e:=T.inf' hTn (fun t=>ε t/4)
  let j0:=T.sup J
  have he:0 < e:=by
    obtain ⟨t,ht,he⟩:=Finset.exists_min_image T (fun t=>ε t/4) hTn
    have H:e=ε t/4:=le_antisymm (Finset.inf'_le _ ht) (Finset.le_inf' _ _ he)
    rw [H];exact div_pos (hε t) (by norm_num)
  refine ⟨e,he,j0,?_⟩
  intro t ht j hj P hReg M hM S hS hDir hSp
  obtain ⟨t',ht',hNear⟩:=Set.mem_iUnion₂.mp (hT ht)
  have hClose:|t-(t':ℝ)| ≤ r t':=by exact le_of_lt (by simpa [Real.dist_eq] using hNear)
  have he' :e+r t' ≤ ε t':=by
    have H:e ≤ ε t'/4:=Finset.inf'_le _ ht'
    have HH:r t' ≤ ε t'/4:=min_le_left _ _
    linarith only [H,HH,hε t']
  have hReg':RegularGridSupport j P (t':ℝ) ((dyScale j)^(-ε t')):=by
    apply regularGridSupport_mono _ (regularGridSupport_perturb_exponent ht.1 t'.2.1 (hr t').le hClose (Real.rpow_nonneg (dyScale_pos j).le _) hReg)
    rw [←Real.rpow_add (dyScale_pos j)]
    exact Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [he'])
  have hSp':∀p∈P,directionGridSpread j (S p) γ ((dyScale j)^(-ε t')):=by
    intro p hp
    apply directionGridSpread_mono_constant _ (hSp p hp)
    exact Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [he',hr t'])
  have hJe:J t' ≤ j:=(Finset.le_sup (f:=J) ht').trans hj
  have HG:=hLocal t' j hJe P hReg' M hM S hS hDir hSp'
  have hMin : min t (k:ℝ) ≤ min (t':ℝ) (k:ℝ)+η/4:=by
    by_cases hk':(t':ℝ) ≤ (k:ℝ)
    · rw [min_eq_left hk']
      linarith only [(abs_le.mp hClose).2,min_le_left t (k:ℝ),show r t' ≤ η/4 from min_le_right _ _]
    · rw [min_eq_right (le_of_not_ge hk')]
      linarith only [min_le_right t (k:ℝ),hη]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [hMin,hη])) (Nat.cast_nonneg _)).trans HG

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstLocalBranchGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma baseScale_macroExp (B n:ℕ)(a:ℝ):
    (baseScale B n)^a=Real.exp (macroLog B*(-a*(n:ℝ))):=by
  rw [Real.rpow_def_of_pos (baseScale_pos B n),baseScale_log]
  congr 1
  ring

lemma cubeBranchLog_cardExp {d B n:ℕ}{U:Finset (Param d)}(hB:0 < B)
    (hUg:GridPoints (baseScale B n) U)(hU:U.Nonempty):
    (U.card:ℝ)=Real.exp (macroLog B*cubeBranchLog B U n):=by
  rw [←cubeBranchLog_log_eq hB,cubeParent_id hUg,Real.exp_log (by exact_mod_cast hU.card_pos)]

/-- Fixed-scale actual positive-chart Katz–Tao gain, universally
quantified over the point and shading configurations. This interface
is supplied by KTFurst_positive, not an axiom. -/
def PositiveKTAt (B k m j:ℕ)(s ε loss:ℝ):Prop:=
  ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i < 1)→
    GridPoints (baseScale B j) P→
    LiteralGridKatzTao (baseScale B j) (k:ℝ) ((baseScale B j)^(-ε)) (B*j) P→
    ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection (B*j) g)→
      (∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^loss*(P.card:ℝ)*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card

/-- Local actual branch tail => KT lower gain, retaining the
terminal cardinal exponent of the uniform reference and the full
loss for choosing a dense subconfiguration. -/
theorem actual_dense_branch_KT_gain {B k m j:ℕ}(hB:0 < B)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)
    (hU:CubeUniform B j U)(hHalf:∀p∈U,∀i,0 ≤ p i∧p i < 1)
    (s C ε ξ loss e:ℝ)
    (hC:0 < C)(hCSp:C ≤ (baseScale B j)^(-ε))
    (hDen:C ≤ Real.exp (macroLog B*e))
    (hKTconst:(baseScale B j)^(-ξ)*((2:ℝ)^B)^(k:ℝ) ≤ (baseScale B j)^(-ε))
    (hTail:∀i ≤ j,cubeBranchLog B U j-cubeBranchLog B U i ≤ (k:ℝ)*((j:ℝ)-(i:ℝ))+ξ*(j:ℝ))
    (H:PositiveKTAt B k m j s ε loss):
    DenseFurstGain B k m j U s C (cubeBranchLog B U j-e-loss*(j:ℝ)):=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  let δ:=baseScale B j
  have hδ:=baseScale_pos B j
  have hKT:=uniform_tail_literal_KT hB hUg hU hPU (Nat.cast_nonneg (α:=ℝ) k) hTail
  have hKT':LiteralGridKatzTao δ (k:ℝ) (δ^(-ε)) (B*j) P:=by
    intro i hi v
    exact (hKT i hi v).trans (mul_le_mul_of_nonneg_right hKTconst (Real.rpow_nonneg (div_nonneg (dyScale_pos i).le hδ.le) _))
  have hSp':∀p∈P,directionGridSpread (B*j) (S p) s (δ^(-ε)):=fun p hp=>
    directionGridSpread_mono_constant hCSp (hSp p hp)
  have hLoc:=H P hP (fun p hp=>hHalf p (hPU hp)) (gridPoint_subset hUg hPU) hKT' M hM S hS hDir hSp'
  have hpLow:Real.exp (macroLog B*(cubeBranchLog B U j-e)) ≤ (P.card:ℝ):=by
    rw [show macroLog B*(cubeBranchLog B U j-e)=macroLog B*cubeBranchLog B U j-macroLog B*e by ring,
      Real.exp_sub,←cubeBranchLog_cardExp hB hUg (cubeUniform_nonempty hU)]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (hDensity.trans ((mul_le_mul_of_nonneg_right hDen (Nat.cast_nonneg _)).trans_eq (by ring)))
  have hExp:Real.exp (macroLog B*(cubeBranchLog B U j-e-loss*(j:ℝ)))=
      δ^loss*Real.exp (macroLog B*(cubeBranchLog B U j-e)):=by
    rw [baseScale_macroExp,←Real.exp_add]
    congr 1;ring
  rw [hExp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpLow (Real.rpow_nonneg hδ.le _)) (Nat.cast_nonneg _)).trans hLoc

/-- Actual dense near-linear block => the regular sticky estimate.
The loss and every comparison of point/concentration constants are
explicit; all point and direction quantifiers are the original ones. -/
theorem actual_dense_branch_regular_gain {B k m j:ℕ}(hB:0 < B)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)
    (hU:CubeUniform B j U)(hBox:∀p∈U,p∈unitCube (k+m))
    (s C ε ξ t η:ℝ)(ht:0 ≤ t)(hξ:0 ≤ ξ)(hC:0 ≤ C)
    (hCSp:C ≤ (baseScale B j)^(-ε))
    (hRegconst : max (C*(baseScale B j)^(-ξ))
      ((5:ℝ)^(2*(k+m))*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*(baseScale B j)^(-2*ξ)) ≤ (baseScale B j)^(-ε))
    (hNear:∀i ≤ j,|cubeBranchLog B U i-t*(i:ℝ)| ≤ ξ*(j:ℝ))
    (H:∀P:Finset (Param (k+m)),RegularGridSupport (B*j) P t ((baseScale B j)^(-ε))→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,gridCenter (dyScale (B*j)) g∈unitCube (k*m))→
      (∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^(η-min t k)*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card):
    DenseFurstGain B k m j U s C ((min t k-η)*(j:ℝ)):=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  have hReg:=regularGridSupport_mono hRegconst
    (uniform_nearlinear_dense_regular hB hUg hU hBox hPU hP ht hξ hC hDensity hNear)
  have hSp':∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)):=fun p hp=>
    directionGridSpread_mono_constant hCSp (hSp p hp)
  have hDir':∀p∈P,∀g∈S p,gridCenter (dyScale (B*j)) g∈unitCube (k*m):=fun p hp g hg=>
    strictGridDirection_unit (hDir p hp g hg)
  have hLoc:=H P hReg M hM S hS hDir' hSp'
  rw [baseScale_macroExp] at hLoc
  convert hLoc using 2 <;> ring

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchContact -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchContact (F:ℝ→ℝ):Set ℝ:=
  {x|x∈Icc (0:ℝ) 1∧∀y∈Icc x 1,F x ≤ F y}

lemma branchContact_closed {F:ℝ→ℝ}(hF:Continuous F):IsClosed (branchContact F):=by
  have he:branchContact F=Icc (0:ℝ) 1∩⋂ y:ℝ,⋂ (_:y∈Icc (0:ℝ) 1),(Ici y∪{x|F x ≤ F y}):=by
    ext x
    simp only [branchContact,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_union,Set.mem_Ici]
    constructor
    · rintro ⟨hx,H⟩
      refine ⟨hx,fun y hy=>?_⟩
      by_cases hyx:y ≤ x
      · exact Or.inl hyx
      · exact Or.inr (H y ⟨le_of_lt (lt_of_not_ge hyx),hy.2⟩)
    · rintro ⟨hx,H⟩
      refine ⟨hx,fun y hy=>?_⟩
      rcases H y ⟨hx.1.trans hy.1,hy.2⟩ with H'|H'
      · rw [le_antisymm hy.1 H']
      · exact H'
  rw [he]
  exact isClosed_Icc.inter (isClosed_iInter fun y=>isClosed_iInter fun _=>isClosed_Ici.union (isClosed_le hF continuous_const))

lemma branchContact_compact {F:ℝ→ℝ}(hF:Continuous F):IsCompact (branchContact F):=
  isCompact_Icc.of_isClosed_subset (branchContact_closed hF) fun _ hx=>hx.1

lemma branchContact_nonempty (F:ℝ→ℝ):(branchContact F).Nonempty:=by
  refine ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
  intro y hy
  rw [le_antisymm hy.2 hy.1]

lemma branchContact_future_min {F:ℝ→ℝ}(hF:Continuous F){x:ℝ}(hx:x∈Icc (0:ℝ) 1):
    ∃ b∈branchContact F,x ≤ b∧F b ≤ F x:=by
  have hK:IsCompact (Icc x (1:ℝ)):=isCompact_Icc
  obtain ⟨b,hb,hMin⟩:=hK.exists_isMinOn ⟨x,le_rfl,hx.2⟩ hF.continuousOn
  refine ⟨b,⟨⟨hx.1.trans hb.1,hb.2⟩,?_⟩,hb.1,hMin ⟨le_rfl,hx.2⟩⟩
  exact fun y hy=>hMin ⟨hb.1.trans hy.1,hy.2⟩

lemma branchContact_first {f:ℝ→ℝ}{s t eps:ℝ}(hf:Continuous f)(hf0:f 0=0)(hst:s < t)
    (hLow:∀x∈Icc (0:ℝ) 1,t*x-eps ≤ f x):
    ∃ a∈branchContact (fun x=>f x-s*x),
      (∀x∈branchContact (fun x=>f x-s*x),a ≤ x)∧a ≤ eps/(t-s):=by
  let F:=fun x=>f x-s*x
  have hF:Continuous F:=hf.sub (continuous_const.mul continuous_id)
  let a:=sInf (branchContact F)
  have hC:=branchContact_compact hF
  have ha:a∈branchContact F:=hC.sInf_mem (branchContact_nonempty _)
  have hMin:∀x∈branchContact F,a ≤ x:=fun x hx=>csInf_le hC.bddBelow hx
  obtain ⟨b,hb,hb0,hbF⟩:=branchContact_future_min hF (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  have hFa:F a ≤ F b:=ha.2 b ⟨hMin b hb,hb.1.2⟩
  have H:F a ≤ 0:=by
    have H:=hFa.trans hbF
    simpa [F,hf0] using H
  refine ⟨a,ha,hMin,(le_div_iff₀ (sub_pos.mpr hst)).mpr ?_⟩
  change f a-s*a ≤ 0 at H
  linarith only [H,hLow a ha.1]

lemma branchContact_gap {F:ℝ→ℝ}(hF:Continuous F){x c:ℝ}
    (hc:c∈branchContact F)(hcx:c < x)(hx:x∈Icc (0:ℝ) 1)(hxC:x∉branchContact F):
    ∃ a b:ℝ,a∈branchContact F∧b∈branchContact F∧a < x∧x < b∧
      (∀y∈Ioo a b,y∉branchContact F)∧F a=F b:=by
  classical
  let C:=branchContact F
  have hC:=branchContact_compact hF
  let L:=C∩Iic x
  let R:=C∩Ici x
  have hL:IsCompact L:=hC.inter_right isClosed_Iic
  have hR:IsCompact R:=hC.inter_right isClosed_Ici
  let a:=sSup L
  let b:=sInf R
  have ha:a∈L:=hL.sSup_mem ⟨c,hc,hcx.le⟩
  have hOne:(1:ℝ)∈branchContact F:=by
    refine ⟨⟨by norm_num,le_rfl⟩,?_⟩
    intro y hy
    rw [le_antisymm hy.2 hy.1]
  have hb:b∈R:=hR.sInf_mem ⟨1,hOne,hx.2⟩
  have hax:a < x:=lt_of_le_of_ne ha.2 (fun H=>hxC (H▸ha.1))
  have hxb:x < b:=lt_of_le_of_ne hb.2 (fun H=>hxC (H.symm▸hb.1))
  have hGap:∀y∈Ioo a b,y∉C:=by
    intro y hy hyC
    by_cases H:y ≤ x
    · exact (not_le_of_gt hy.1) (le_csSup hL.bddAbove ⟨hyC,H⟩)
    · exact (not_le_of_gt hy.2) (csInf_le hR.bddBelow ⟨hyC,le_of_lt (lt_of_not_ge H)⟩)
  refine ⟨a,b,ha.1,hb.1,hax,hxb,hGap,le_antisymm (ha.1.2 b ⟨hax.le.trans hxb.le,hb.1.1.2⟩) ?_⟩
  by_contra! H
  have hOpen:IsOpen {z:ℝ|F z < F b}:=isOpen_lt hF continuous_const
  obtain ⟨r,hr,hrS⟩:=Metric.isOpen_iff.mp hOpen a H
  let y:=a+min r (b-a)/2
  have hay:a < y:=by
    unfold y
    have H:=lt_min hr (sub_pos.mpr (hax.trans hxb))
    linarith
  have hyb:y < b:=by unfold y;linarith only [min_le_right r (b-a),sub_pos.mpr (hax.trans hxb)]
  have hyr:y∈Metric.ball a r:=by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hay)]
    unfold y
    linarith only [min_le_left r (b-a),hr]
  obtain ⟨v,hv,hyv,hFv⟩:=branchContact_future_min hF ⟨ha.1.1.1.trans hay.le,hyb.le.trans hb.1.1.2⟩
  have hvb:b ≤ v:=by
    by_contra! H
    exact hGap v ⟨hay.trans_le hyv,H⟩ hv
  exact (not_lt_of_ge (hb.1.2 v ⟨hvb,hv.1.2⟩)) (hFv.trans_lt (hrS hyr))

def branchGap (F:ℝ→ℝ)(a b:ℝ):Prop:=
  a∈branchContact F∧b∈branchContact F∧a < b∧(∀y∈Ioo a b,y∉branchContact F)∧F a=F b

lemma branchGap_equal_of_overlap {F:ℝ→ℝ}{a b c d:ℝ}(h:branchGap F a b)(h':branchGap F c d)
    {x:ℝ}(hx:x∈Ioo a b)(hx':x∈Ioo c d):a=c∧b=d:=by
  have hAC:a=c:=by
    rcases lt_trichotomy a c with H|H|H
    · exact False.elim (h.2.2.2.1 c ⟨H,hx'.1.trans hx.2⟩ h'.1)
    · exact H
    · exact False.elim (h'.2.2.2.1 a ⟨H,hx.1.trans hx'.2⟩ h.1)
  have hBD:b=d:=by
    rcases lt_trichotomy b d with H|H|H
    · exact False.elim (h'.2.2.2.1 b ⟨hx'.1.trans hx.2,H⟩ h.2.1)
    · exact H
    · exact False.elim (h.2.2.2.1 d ⟨hx.1.trans hx'.2,H⟩ h'.2.1)
  exact ⟨hAC,hBD⟩

/-- Exact superlinear intervals from future-minimum contact gaps. -/
lemma branchGap_superlinear {f:ℝ→ℝ}{s a b:ℝ}(h:branchGap (fun x=>f x-s*x) a b):
    f b-f a=s*(b-a)∧∀y∈Icc a b,f a+s*(y-a) ≤ f y:=by
  have hEq:f a-s*a=f b-s*b:=h.2.2.2.2
  refine ⟨by nlinarith only [hEq],?_⟩
  intro y hy
  have H:=h.1.2 y ⟨hy.1,hy.2.trans h.2.1.1.2⟩
  change f a-s*a ≤ f y-s*y at H
  nlinarith only [H]

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchGapCover -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def gapOpenUnion (L:Finset (ℝ×ℝ)):Set ℝ:=⋃p∈L,Ioo p.1 p.2
def gapClosedUnion (L:Finset (ℝ×ℝ)):Set ℝ:=⋃p∈L,Icc p.1 p.2

lemma gapOpenUnion_meas (L:Finset (ℝ×ℝ)):MeasurableSet (gapOpenUnion L):=by
  unfold gapOpenUnion
  exact Finset.measurableSet_biUnion L fun p _=>measurableSet_Ioo

lemma gapClosedUnion_closed (L:Finset (ℝ×ℝ)):IsClosed (gapClosedUnion L):=by
  unfold gapClosedUnion
  exact L.finite_toSet.isClosed_biUnion fun p _=>isClosed_Icc

lemma gapUnion_subset (L:Finset (ℝ×ℝ)):gapOpenUnion L⊆gapClosedUnion L:=by
  intro x hx
  obtain ⟨p,hp,hx⟩:=Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨p,hp,Ioo_subset_Icc_self hx⟩

lemma branchGap_finite_cover {F:ℝ→ℝ}(hF:Continuous F){a:ℝ}(ha:a∈branchContact F)
    (eps:ℝ≥0∞)(he:eps≠0):
    ∃L:Finset (ℝ×ℝ),(∀p∈L,branchGap F p.1 p.2)∧
      (L: Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
      volume ((Icc a 1\branchContact F)\gapOpenUnion L) < eps:=by
  let E:=Icc a 1\branchContact F
  have hE:MeasurableSet E:=measurableSet_Icc.diff (branchContact_closed hF).measurableSet
  have hEf:volume E≠∞:=ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top (μ:=volume)).ne (measure_mono diff_subset)
  obtain ⟨K,hKE,hK,hLoss⟩:=hE.exists_isCompact_diff_lt hEf he
  let J:Type:={p:ℝ×ℝ//branchGap F p.1 p.2}
  have hCov:K⊆⋃p:J,Ioo p.1.1 p.1.2:=by
    intro x hx
    have h:=hKE hx
    have hx0:x∈Icc (0:ℝ) 1:=⟨ha.1.1.trans h.1.1,h.1.2⟩
    have hax:a < x:=lt_of_le_of_ne h.1.1 (fun H=>h.2 (H▸ha))
    obtain ⟨b,c,hb,hc,hbx,hxc,hGap,hEq⟩:=branchContact_gap hF ha hax hx0 h.2
    exact Set.mem_iUnion.mpr ⟨⟨(b,c),hb,hc,hbx.trans hxc,hGap,hEq⟩,hbx,hxc⟩
  obtain ⟨L0,hL0⟩:=hK.elim_finite_subcover (fun p:J=>Ioo p.1.1 p.1.2) (fun _=>isOpen_Ioo) hCov
  let L:=L0.image Subtype.val
  have hL:∀p∈L,branchGap F p.1 p.2:=by
    intro p hp
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
    exact z.property
  refine ⟨L,hL,?_,?_⟩
  · intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨H1,H2⟩:=branchGap_equal_of_overlap (hL p hp) (hL q hq) hx hx'
    exact hne (Prod.ext H1 H2)
  · have hKL:K⊆gapOpenUnion L:=by
      intro x hx
      obtain ⟨z,hz,hzx⟩:=Set.mem_iUnion₂.mp (hL0 hx)
      exact Set.mem_iUnion₂.mpr ⟨z.1,Finset.mem_image_of_mem _ hz,hzx⟩
    exact (measure_mono (diff_subset_diff_right hKL)).trans_lt hLoss

lemma branchGap_contact_inter_closed_null {F:ℝ→ℝ}(L:Finset (ℝ×ℝ))
    (hL:∀p∈L,branchGap F p.1 p.2):
    volume (branchContact F∩gapClosedUnion L)=0:=by
  let E:=L.biUnion fun p=>{p.1,p.2}
  have hsub:branchContact F∩gapClosedUnion L⊆(E:Set ℝ):=by
    intro x hx
    obtain ⟨p,hp,hpx⟩:=Set.mem_iUnion₂.mp hx.2
    have H:=hL p hp
    have hxE:x=p.1∨x=p.2:=by
      by_contra! H'
      exact H.2.2.2.1 x ⟨lt_of_le_of_ne hpx.1 H'.1.symm,lt_of_le_of_ne hpx.2 H'.2⟩ hx.1
    exact Finset.mem_biUnion.mpr ⟨p,hp,by simpa using hxE⟩
  exact measure_mono_null hsub (E.finite_toSet.measure_zero volume)

/-- The future-minimum contact forces the lower derivative bound
from the actual one-sided difference quotient. -/
lemma branchContact_deriv_ge {f:ℝ→ℝ}{s x v:ℝ}(hx: x∈branchContact (fun y=>f y-s*y))
    (hx1:x < 1)(hd:HasDerivAt f v x):s ≤ v:=by
  have H:Tendsto (slope f x) (𝓝[>]x) (𝓝 v):=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE x)
  apply ge_of_tendsto H
  have h1:∀ᶠ y in 𝓝[>]x,y∈Ioo x 1:=Ioo_mem_nhdsGT hx1
  filter_upwards [h1] with y hy
  have hF:=hx.2 y ⟨hy.1.le,hy.2.le⟩
  rw [slope_def_field]
  apply (le_div_iff₀ (sub_pos.mpr hy.1)).mpr
  change f x-s*x ≤ f y-s*y at hF
  nlinarith only [hF]

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchLinear -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchSlope (f:ℝ→ℝ)(a b:ℝ):ℝ:=(f b-f a)/(b-a)

def branchAlmostLinear (f:ℝ→ℝ)(s eps a b:ℝ):Prop:=
  s-eps ≤ branchSlope f a b ∧
  ∀y∈Icc a b,|f y-f a-branchSlope f a b*(y-a)| ≤ eps*(b-a)

def branchAlmostSuperlinear (f:ℝ→ℝ)(s eps a b:ℝ):Prop:=
  |branchSlope f a b-s| ≤ eps∧∀y∈Icc a b,f a+s*(y-a)-eps*(b-a) ≤ f y

lemma branchGap_almostSuperlinear {f:ℝ→ℝ}{s eps a b:ℝ}(he:0 ≤ eps)
    (h:branchGap (fun x=>f x-s*x) a b):branchAlmostSuperlinear f s eps a b:=by
  obtain ⟨hE,hF⟩:=branchGap_superlinear h
  have hba:b-a≠0:=ne_of_gt (sub_pos.mpr h.2.2.1)
  unfold branchAlmostSuperlinear branchSlope
  rw [hE,mul_div_cancel_right₀ _ hba,sub_self,abs_zero]
  exact ⟨he,fun y hy=>(sub_le_self _ (mul_nonneg he (sub_nonneg.mpr h.2.2.1.le))).trans (hF y hy)⟩

lemma branchLinear_of_local_tangent {f:ℝ→ℝ}{s eps a b x v:ℝ}(hba:a < b)(hx:x∈Icc a b)
    (he:0 ≤ eps)(hv:s ≤ v)
    (hT:∀y∈Icc a b,|f y-f x-v*(y-x)| ≤ eps/4*(b-a)):
    branchAlmostLinear f s eps a b:=by
  have hW:0 < b-a:=sub_pos.mpr hba
  have ha:=hT a ⟨le_rfl,hba.le⟩
  have hb:=hT b ⟨hba.le,le_rfl⟩
  have hErr:|f b-f a-v*(b-a)| ≤ eps/2*(b-a):=by
    rw [show f b-f a-v*(b-a)=(f b-f x-v*(b-x))-(f a-f x-v*(a-x)) by ring]
    exact (abs_sub _ _).trans (by linarith only [ha,hb])
  have hS:|branchSlope f a b-v| ≤ eps/2:=by
    unfold branchSlope
    rw [div_sub' hW.ne',mul_comm (b-a) v,abs_div,abs_of_pos hW]
    exact (div_le_iff₀ hW).mpr hErr
  refine ⟨by linarith only [(abs_le.mp hS).1,hv,he],?_⟩
  intro y hy
  have hY:=hT y hy
  have hT2:|f y-f a-v*(y-a)| ≤ eps/2*(b-a):=by
    rw [show f y-f a-v*(y-a)=(f y-f x-v*(y-x))-(f a-f x-v*(a-x)) by ring]
    exact (abs_sub _ _).trans (by linarith only [hY,ha])
  have hSlope:|(branchSlope f a b-v)*(y-a)| ≤ eps/2*(b-a):=by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact mul_le_mul hS (sub_le_sub_right hy.2 a) (sub_nonneg.mpr hy.1) (by positivity)
  rw [show f y-f a-branchSlope f a b*(y-a)=(f y-f a-v*(y-a))-(branchSlope f a b-v)*(y-a) by ring]
  exact (abs_sub _ _).trans (by linarith only [hT2,hSlope])

/-- Derivative linearization gives every sufficiently short interval
containing the contact point, not merely a selected interval. -/
lemma branchContact_uniform_local_linear {f:ℝ→ℝ}{s eps x v:ℝ}
    (hx:x∈branchContact (fun y=>f y-s*y))(hx1:x < 1)(hd:HasDerivAt f v x)(he:0 < eps):
    ∃r:ℝ,0 < r∧∀a b:ℝ,a < b→x∈Icc a b→b-a < r→branchAlmostLinear f s eps a b:=by
  have hv:=branchContact_deriv_ge hx hx1 hd
  have hT:∀ᶠ y in 𝓝 x,|f y-f x-v*(y-x)| ≤ eps/4*|y-x|:=by
    have H:∀ᶠ y in 𝓝 x,‖f y-f x-(y-x)•v‖ ≤ eps/4*‖y-x‖:=
      ((hasDerivAt_iff_isLittleO.mp hd).bound (show 0 < eps/4 by positivity))
    simpa [Real.norm_eq_abs,smul_eq_mul,mul_comm v] using H
  obtain ⟨r,hr,hrS⟩:=Metric.mem_nhds_iff.mp hT
  refine ⟨r,hr,fun a b hab hxa hw=>branchLinear_of_local_tangent hab hxa he.le hv ?_⟩
  intro y hy
  have hyx:|y-x| ≤ b-a:=abs_le.mpr ⟨by linarith only [hy.1,hxa.2],by linarith only [hy.2,hxa.1]⟩
  have hyB:y∈Metric.ball x r:=by rw [Metric.mem_ball,Real.dist_eq];exact hyx.trans_lt hw
  exact (hrS hyB).trans (mul_le_mul_of_nonneg_left hyx (by positivity))

def branchGridCell (n i:ℕ):ℝ×ℝ:=((i:ℝ)/(n+1),((i+1:ℕ):ℝ)/(n+1))
def branchGrid (n:ℕ):Finset (ℝ×ℝ):=(Finset.range (n+1)).image (branchGridCell n)

lemma branchGrid_width (n i:ℕ):
    (branchGridCell n i).2-(branchGridCell n i).1=1/((n:ℝ)+1):=by
  unfold branchGridCell
  push_cast
  ring

lemma branchGrid_bounds {n:ℕ}{p:ℝ×ℝ}(hp:p∈branchGrid n):0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
  have hI:i < n+1:=Finset.mem_range.mp hi
  have hW:0 < 1/((n:ℝ)+1):=by positivity
  refine ⟨by unfold branchGridCell;positivity,by linarith only [branchGrid_width n i,hW],?_⟩
  change ((i+1:ℕ):ℝ)/((n:ℝ)+1) ≤ 1
  apply (div_le_iff₀ (by positivity)).mpr
  norm_cast
  omega

lemma branchGrid_pairwise (n:ℕ):(branchGrid n:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro p hp q hq hne
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
  have hIJ:i≠j:=fun H=>hne (congrArg (branchGridCell n) H)
  rcases lt_or_gt_of_ne hIJ with H|H
  · have h:(branchGridCell n i).2 ≤ (branchGridCell n j).1:=div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
    exact Set.disjoint_left.mpr fun x hx hx'=>(not_le_of_gt hx.2) (h.trans hx'.1.le)
  · have h:(branchGridCell n j).2 ≤ (branchGridCell n i).1:=div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
    exact Set.disjoint_left.mpr fun x hx hx'=>(not_le_of_gt hx'.2) (h.trans hx.1.le)

lemma branchGrid_covers (n:ℕ){x:ℝ}(hx:x∈Ico (0:ℝ) 1):
    ∃p∈branchGrid n,x∈Icc p.1 p.2:=by
  let i:=⌊((n:ℝ)+1)*x⌋₊
  have hA:0 ≤ ((n:ℝ)+1)*x:=mul_nonneg (by positivity) hx.1
  have hi:i < n+1:=Nat.floor_lt (by positivity) |>.mpr (by push_cast; nlinarith only [hx.2,show 0<((n:ℝ)+1) by positivity,mul_lt_mul_of_pos_left hx.2 (show 0<((n:ℝ)+1) by positivity)])
  have hL:(i:ℝ) ≤ ((n:ℝ)+1)*x:=Nat.floor_le hA
  have hU:((n:ℝ)+1)*x<(i:ℝ)+1:=Nat.lt_floor_add_one _
  refine ⟨branchGridCell n i,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi),?_⟩
  change (i:ℝ)/((n:ℝ)+1) ≤ x∧x ≤ ((i+1:ℕ):ℝ)/((n:ℝ)+1)
  refine ⟨(div_le_iff₀ (by positivity)).mpr (by linarith only [hL,show x*((n:ℝ)+1)=((n:ℝ)+1)*x from mul_comm _ _]),?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  linarith only [hU,show x*((n:ℝ)+1)=((n:ℝ)+1)*x from mul_comm _ _]

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchScheduleBudget -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma furstProductLoss_subexp (k m:ℕ):
    SubexpBudget (fun j=>(furstProductLoss k m ((j+2)*(k+m+k*m)):ℝ)):=by
  have H:=stickyPathLoss_subexp k m 0 (by norm_num)
  refine ⟨fun _=>by positivity,?_⟩
  intro a ha
  filter_upwards [H.2 a ha] with j hj
  unfold stickyPathLoss at hj
  rw [Real.rpow_zero,mul_one] at hj
  linarith only [hj,Nat.cast_nonneg (α:=ℝ) (furstProductLoss k m ((j+2)*(k+m+k*m)))]

lemma baseScale_rpow_depth_mono {B j h:ℕ}(hB:0 < B) {a b:ℝ}
    (H:a*(j:ℝ) ≤ b*(h:ℝ)):
    (baseScale B j)^(-a) ≤ (baseScale B h)^(-b):=by
  rw [Real.rpow_def_of_pos (baseScale_pos B j),Real.rpow_def_of_pos (baseScale_pos B h),
    baseScale_log,baseScale_log]
  apply Real.exp_le_exp.mpr
  have HH:=mul_le_mul_of_nonneg_left H (macroLog_pos hB).le
  nlinarith only [HH]

lemma baseScale_negPower_one_le (B j:ℕ){a:ℝ}(ha:0 ≤ a):1 ≤ (baseScale B j)^(-a):=by
  unfold baseScale
  simpa only [Real.rpow_zero] using
    Real.rpow_le_rpow_of_exponent_ge (dyScale_pos (B*j)) (dyScale_le_one _) (neg_nonpos.mpr ha)

lemma baseScale_subexpBudget {B:ℕ}(hB:0 < B){f:ℕ→ℝ}(hf:SubexpBudget f)
    {a:ℝ}(ha:0 < a):∀ᶠ j:ℕ in atTop,f (B*j) ≤ (baseScale B j)^(-a):=by
  have ht:Tendsto (fun j:ℕ=>B*j) atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro i
    filter_upwards [eventually_ge_atTop i] with j hj
    exact hj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  exact ht.eventually (hf.2 a ha)

/-- Polynomial actual splitting costs are paid once per scheduled
block. The reserve is uniform across every macroscopic block
length, not simply at a chosen scale. -/
theorem actual_branch_schedule_budget {B:ℕ}(hB:0 < B)(k m Jmax Jlocal:ℕ)
    {a τ ρ:ℝ}(ha:0 < a)(hτ:0 < τ)(hρ:0 < ρ):
    ∃J:ℕ,∀j ≥ J,
      let N:=(B*j+2)*(k+m+k*m)
      let K:=regularStepLoss (k+m) N 0
      let Loss:=Real.log (furstProductLoss k m N)/macroLog B
      let C:=(baseScale B j)^(-(a*τ/2))
      let Cmax:=(baseScale B j)^(-(a*τ))
      1 ≤ C ∧ K^Jmax*C ≤ Cmax ∧ (Jmax:ℝ)*Loss ≤ ρ*(j:ℝ) ∧
      ∀h:ℕ,τ*(j:ℝ) ≤ (h:ℝ)→Jlocal ≤ h ∧ Cmax ≤ (baseScale B h)^(-a):=by
  have hE1:=baseScale_subexpBudget hB (subexpBudget_pow (regularStepLoss_subexp k m 0) Jmax) (show 0 < a*τ/2 by positivity)
  have hE2:=baseScale_subexpBudget hB (subexpBudget_pow (furstProductLoss_subexp k m) Jmax) hρ
  obtain ⟨J0,hJ0⟩:=eventually_atTop.mp (hE1.and hE2)
  obtain ⟨J1,hJ1⟩:=exists_nat_gt ((Jlocal:ℝ)/τ)
  refine ⟨max J0 J1,?_⟩
  intro j hj
  let N:=(B*j+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N 0
  let Loss:=Real.log (furstProductLoss k m N)/macroLog B
  let C:=(baseScale B j)^(-(a*τ/2))
  let Cmax:=(baseScale B j)^(-(a*τ))
  dsimp only
  have hE:=hJ0 j ((le_max_left _ _).trans hj)
  refine ⟨baseScale_negPower_one_le B j (by positivity),?_,?_,?_⟩
  · calc
      _ ≤ (baseScale B j)^(-(a*τ/2))*C:=mul_le_mul_of_nonneg_right hE.1 (Real.rpow_nonneg (baseScale_pos B j).le _)
      _=Cmax:=by unfold C Cmax;rw [←Real.rpow_add (baseScale_pos B j)];congr 1;ring
  · have hP:0 < (furstProductLoss k m N:ℝ):=by unfold furstProductLoss furstLoss;positivity
    have H:=Real.log_le_log (pow_pos hP Jmax) hE.2
    rw [Real.log_pow,Real.log_rpow (baseScale_pos B j),baseScale_log] at H
    change (Jmax:ℝ)*(Real.log ↑(furstProductLoss k m N)/macroLog B) ≤ _
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (macroLog_pos hB)).mpr
    nlinarith only [H]
  · intro h hh
    have hj1:(J1:ℝ) ≤ j:=by exact_mod_cast (le_max_right J0 J1).trans hj
    have H: (Jlocal:ℝ) < τ*(j:ℝ):=by
      have H1: (Jlocal:ℝ) < (J1:ℝ)*τ:=(div_lt_iff₀ hτ).mp hJ1
      have H2:=mul_le_mul_of_nonneg_right hj1 hτ.le
      nlinarith only [H1,H2]
    refine ⟨by exact_mod_cast ((H.trans_le hh).le),?_⟩
    exact baseScale_rpow_depth_mono hB (by nlinarith only [mul_le_mul_of_nonneg_left hh ha.le])

/-- Uniform absorption for literal KT and regular sticky constants on
true zoomed blocks. The exponent t varies over the whole compact
interval [0,D]. -/
theorem actual_branch_local_constants {B d k:ℕ}(hB:0 < B)
    {D a ξ ε:ℝ}(hD:0 ≤ D)(ha:0 ≤ a)(hξ:0 ≤ ξ)
    (hE:a+ξ ≤ ε)(hξE:2*ξ < ε):
    ∃J:ℕ,∀h ≥ J,∀t∈Icc (0:ℝ) D,∀C:ℝ,C ≤ (baseScale B h)^(-a)→
      C ≤ (baseScale B h)^(-ε) ∧
      (baseScale B h)^(-ξ)*((2:ℝ)^B)^(k:ℝ) ≤ (baseScale B h)^(-ε) ∧
      max (C*(baseScale B h)^(-ξ))
        ((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*(baseScale B h)^(-2*ξ))
          ≤ (baseScale B h)^(-ε):=by
  let K:=max (((2:ℝ)^B)^(k:ℝ)) ((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*D)*(2:ℝ)^D)
  have hK:0 < K:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let e:=ε-2*ξ
  have he:0 < e:=by unfold e;linarith
  have hEv:∀ᶠ h:ℕ in atTop,(baseScale B h)^e < K⁻¹:=
    (baseScale_positive_power_tendsto hB he).eventually (gt_mem_nhds (inv_pos.mpr hK))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hEv
  refine ⟨J,?_⟩
  intro h hh t ht C hC
  let δ:=baseScale B h
  have hδ:=baseScale_pos B h
  have hδ1:=dyScale_le_one (B*h)
  have hKpow:K ≤ δ^(-e):=by
    rw [Real.rpow_neg hδ.le,←one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ e)).mpr (by
      have HH:=mul_lt_mul_of_pos_left (hJ h hh) hK
      change K*δ^e < K*K⁻¹ at HH
      rw [mul_inv_cancel₀ hK.ne'] at HH
      simpa only [mul_one,mul_comm] using HH.le)
  have hA:C ≤ δ^(-ε):=hC.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hE,hξ]))
  have hRegC:C*δ^(-ξ) ≤ δ^(-ε):=by
    calc
      _ ≤ δ^(-a)*δ^(-ξ):=mul_le_mul_of_nonneg_right hC (by positivity)
      _=δ^(-(a+ξ)):=by rw [←Real.rpow_add hδ];congr 1;ring
      _ ≤ _:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hE])
  have hAbs:K*δ^(-2*ξ) ≤ δ^(-ε):=by
    calc
      _ ≤ δ^(-e)*δ^(-2*ξ):=mul_le_mul_of_nonneg_right hKpow (by positivity)
      _=_:=by rw [←Real.rpow_add hδ];congr 1;unfold e;ring
  refine ⟨hA,?_,max_le hRegC ?_⟩
  · calc
      _ ≤ K*δ^(-2*ξ):=by rw [mul_comm];exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hξ])) (by positivity) hK.le
      _ ≤ _:=hAbs
  · have hPow:((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t) ≤ K:=by
      apply le_trans _ (le_max_right _ _)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith only [ht.2])) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hPow (by positivity)).trans hAbs
end
end R339.CSWZ

end

/-! ## R339.CSWZUniformZoomProfile -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma uniformZoom_grid_half {d B n i l:ℕ}{U:Finset (Param d)}(h:i+l ≤ n)(q:Param d):
    GridPoints (baseScale B l) (uniformZoomLevel B i l U q)∧
    (∀p∈uniformZoomLevel B i l U q,∀a,0 ≤ p a∧p a < 1):=by
  have hle:B*i ≤ B*(i+l):=Nat.mul_le_mul_left _ (by omega)
  have he:B*(i+l)-B*i=B*l:=by rw [Nat.mul_add,Nat.add_sub_cancel_left]
  have hG:GridPoints (dyScale (B*(i+l))) (descendants B i (i+l) U q):=
    gridPoint_subset (cubeParent_grid B (i+l) U) (Finset.filter_subset _ _)
  have H:=zoomPoints_grid hle (descendants B i (i+l) U q) hG q
    (fun p hp=>(Finset.mem_filter.mp hp).2)
  rw [he] at H
  refine ⟨H,?_⟩
  intro p hp a
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  have hq:snap (dyScale (B*i)) x=q:=(Finset.mem_filter.mp hx).2
  have hδ:=dyScale_pos (B*i)
  have hCell:x∈gridCell (dyScale (B*i)) (gridIndex (dyScale (B*i)) x):=
    (gridCell_iff hδ _ _).mpr rfl
  have hQ:q a=(gridIndex (dyScale (B*i)) x a:ℝ)*dyScale (B*i):=congrFun hq.symm a
  change 0 ≤ (dyScale (B*i))⁻¹*(x a-q a)∧(dyScale (B*i))⁻¹*(x a-q a) < 1
  have hLo:0 ≤ x a-q a:=by rw [hQ];exact sub_nonneg.mpr (hCell a).1
  have hHi:x a-q a < dyScale (B*i):=by rw [hQ];nlinarith only [(hCell a).2]
  exact ⟨mul_nonneg (inv_nonneg.mpr hδ.le) hLo,by
    have HH:=mul_lt_mul_of_pos_left hHi (inv_pos.mpr hδ)
    rwa [inv_mul_cancel₀ hδ.ne'] at HH⟩

/-- Every normalized actual uniform descendant configuration has
exactly the translated original logarithmic profile. -/
theorem uniformZoom_branchLog {d B n i l:ℕ}{U:Finset (Param d)}
    (hB:0 < B)(hUg:GridPoints (baseScale B n) U)(hU:CubeUniform B n U)
    (hil:i+l ≤ n){q:Param d}(hq:q∈cubeParent B i U):
    ∀h ≤ l,cubeBranchLog B (uniformZoomLevel B i l U q) h=
      cubeBranchLog B U (i+h)-cubeBranchLog B U i:=by
  intro h hh
  have hi:i ≤ n:=by omega
  have hhi:h ≤ n-i:=by omega
  have H:=(uniformZoom_actual hUg hU hi hq h hhi).2
  have hUn:=cubeUniform_nonempty hU
  have hn:0 < ((cubeParent B (i+h) U).card:ℝ):=by exact_mod_cast parentCard_pos U hUn (n:=i+h)
  have hm:0 < ((cubeParent B i U).card:ℝ):=by exact_mod_cast parentCard_pos U hUn (n:=i)
  unfold cubeBranchLog
  rw [uniformZoom_coarse hh,H,Real.log_div hn.ne' hm.ne']
  ring

end
end R339.CSWZ

end
