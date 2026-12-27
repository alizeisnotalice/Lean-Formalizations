module

public import R339.CSWZAffineSpread

/-! ## R339.CSWZAllDyadicFlattening -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma pointSpread_mono_constant {d j:ℕ}{P:Finset (Param d)}{u:Param d→ℝ}{β C C':ℝ}
    (h:C ≤ C')(H:pointSpread P u j β C):pointSpread P u j β C' := by
  intro Q hQ ℓ hL
  exact (H Q hQ ℓ hL).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _))

lemma centered_affine_box {d R:ℕ}{a:ℝ}(ha:0 < a)(hR:a*R ≤ 1/6)
    (P:Finset (Param d))(hP:∀x∈P,∀i,|x i| ≤ (R:ℝ)):
    ∀y∈P.image (affineGridMap a (fun _=>(1:ℝ)/2)),∀i,(1:ℝ)/3 ≤ y i∧y i ≤ 2/3 := by
  intro y hy i
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have H := mul_le_mul_of_nonneg_left (hP x hx i) ha.le
  have H':a*|x i| ≤ 1/6 := H.trans hR
  rw [←abs_of_pos ha,←abs_mul] at H'
  change (1:ℝ)/3 ≤ a*x i+1/2∧a*x i+1/2 ≤ 2/3
  obtain ⟨hlo,hhi⟩ := abs_le.mp H'
  constructor <;> linarith only [hlo,hhi]

lemma dyadic_round_up_blocks (L M j:ℕ)(hL:0 < L):
    let n := j/L+M+1
    let k := L*n-j
    j+k=L*n∧M ≤ k∧k ≤ L*(M+1) := by
  dsimp only
  let q := j/L
  let r := j%L
  have hr:r < L := Nat.mod_lt _ hL
  have hJ:r+L*q=j := Nat.mod_add_div _ _
  have hL1:1 ≤ L := by omega
  have hLM:M ≤ L*M := by simpa using Nat.mul_le_mul_right M hL1
  have hEq:L*(q+M+1)=L*q+L*M+L := by ring
  have H1:j ≤ L*(q+M+1) := by omega
  have hK:L*(q+M+1)-j=L*M+L-r := by omega
  change j+(L*(q+M+1)-j)=L*(q+M+1)∧M ≤ L*(q+M+1)-j∧L*(q+M+1)-j ≤ L*(M+1)
  refine ⟨Nat.add_sub_of_le H1,?_,?_⟩
  · rw [hK]
    omega
  · rw [hK,Nat.mul_succ]
    omega

/-- Genuine scalar weighted-point L² flattening for ALL
dyadic scales and any fixed bounded coordinate box.
Rather than assuming a coarse-grid comparison, map to a
slightly finer inverse-theorem block grid by an EXACT
affine lattice change. Both L² norms stay identical. -/
theorem actual_all_dyadic_flattening {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)(b:OrthonormalBasis (Fin d) ℝ E)
    (R:ℕ)(α β:ℝ)(hα:0 ≤ α)(hαd:α < d)(hβ:0 < β):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀j ≥ J,
      ∀A B:Finset (Param d),A.Nonempty→B.Nonempty→
      GridPoints (dyScale j) A→GridPoints (dyScale j) B→
      (∀x∈A,∀i,|x i| ≤ (R:ℝ))→(∀x∈B,∀i,|x i| ≤ (R:ℝ))→
      (A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀u v:Param d→ℝ,(∀x∈A,0 ≤ u x)→(∀x∈B,0 ≤ v x)→
      (∑x∈A,u x=1)→(∑x∈B,v x=1)→
      pointSpread B v j β ((dyScale j)^(-2*ε))→
      finiteL2 (A+B) (finiteConv A B u v) < (dyScale j)^ε*finiteL2 A u := by
  obtain ⟨L,hLmin,hL12,ε0,hε0,n0,H⟩ := actual_central_flattening hd hd0 b α β hα hαd hβ 12
  have hL:0 < L := by omega
  have hDecay:Tendsto (fun k:ℕ=>dyScale k*(R:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,zero_mul] using (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).mul_const (R:ℝ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hDecay.eventually (gt_mem_nhds (by norm_num:0 < (1/6:ℝ))))
  let K := L*(M+1)
  let C:ℝ := (2:ℝ)^(β*(K:ℝ))
  have hTail:∀ᶠ j:ℕ in atTop,C*(dyScale j)^ε0 < 1 := 
    ((dyScale_pos_power_zero hε0).const_mul C).eventually (gt_mem_nhds (by simp:C*0 < 1))
  obtain ⟨J0,hJ0⟩ := eventually_atTop.mp hTail
  let ε := ε0/4
  have hε:0 < ε := by unfold ε;positivity
  refine ⟨ε,hε,max J0 (L*n0)+1,?_⟩
  intro j hj A B hA hB hAg hBg hAB hBB hAc u v hu hv hmu hmv hSpread
  let n := j/L+M+1
  let k := L*n-j
  have hRound := dyadic_round_up_blocks L M j hL
  change j+k=L*n∧M ≤ k∧k ≤ K at hRound
  obtain ⟨hEq,hMk,hkK⟩ := hRound
  have hj0:0 < j := by omega
  have hn:n0 ≤ n := by
    have hN:n0 ≤ j/L := (Nat.le_div_iff_mul_le hL).mpr (by rw [Nat.mul_comm];omega)
    unfold n
    omega
  let δ := dyScale j
  let δ' := baseScale L n
  let a := dyScale k
  let t:Param d := fun _=>1/2
  let f := affineGridMap a t
  let A' := A.image f
  let B' := B.image f
  let u' := affineWeight a t u
  let v' := affineWeight a t v
  have ha:0 < a := dyScale_pos _
  have hδ:0 < δ := dyScale_pos _
  have hδ':0 < δ' := baseScale_pos _ _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hScale:δ' ≤ δ := (dyScale_le j (L*n) (by omega))
  have hGridEq:dyScale (j+k)=δ' := by unfold δ' baseScale;rw [hEq]
  have hBox:a*R ≤ 1/6 := (hM k hMk).le
  have hA'n:A'.Nonempty := hA.image _
  have hB'n:B'.Nonempty := hB.image _
  have hA'g:GridPoints δ' A' := by
    rw [←hGridEq]
    exact affine_dyadic_grid_centered A hAg (by omega)
  have hB'g:GridPoints δ' B' := by
    rw [←hGridEq]
    exact affine_dyadic_grid_centered B hBg (by omega)
  have hA'Box:∀x∈A',∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := centered_affine_box ha hBox A hAB
  have hB'Box:∀x∈B',∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := centered_affine_box ha hBox B hBB
  have hA'c:(A'.card:ℝ) ≤ δ'^(-α) := by
    have hEq':A'.card=A.card := Finset.card_image_of_injective _ (affineGridMap_inj ha t)
    rw [hEq']
    exact hAc.trans (Real.rpow_le_rpow_of_nonpos hδ' hScale (by linarith only [hα]))
  have hMu:∑x∈A',u' x=1 := (affine_weight_sum ha t A u).trans hmu
  have hMv:∑x∈B',v' x=1 := (affine_weight_sum ha t B v).trans hmv
  have hSpread':pointSpread B' v' (L*n) β (δ'^(-2*ε0)) := by
    have hS := affine_pointSpread (k := k) B v t β (δ^(-2*ε)) hβ.le (Real.rpow_nonneg hδ.le _) hSpread
    rw [hEq] at hS
    apply pointSpread_mono_constant _ hS
    have hkR:(k:ℝ) ≤ (K:ℝ) := by exact_mod_cast hkK
    have hC:(2:ℝ)^(β*(k:ℝ)) ≤ C := Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hkR hβ.le)
    have hC':C ≤ δ^(-ε0) := by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact (hJ0 j (by omega)).le
    calc
      _ ≤ δ^(-2*ε)*C := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hδ.le _)
      _ ≤ δ^(-2*ε)*δ^(-ε0) := mul_le_mul_of_nonneg_left hC' (Real.rpow_nonneg hδ.le _)
      _=δ^(-2*ε-ε0) := by rw [←Real.rpow_add hδ] <;> congr 1 <;> ring
      _ ≤ δ^(-2*ε0) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0])
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hδ' hScale (by linarith only [hε0])
  have hResult := H n hn A' B' hA'n hB'n hA'g hB'g hA'Box hB'Box hA'c u' v'
    (affine_weight_nonneg ha t A u hu) (affine_weight_nonneg ha t B v hv) hMu hMv hSpread'
  change finiteL2 (A.image f+B.image f) (finiteConv (A.image f) (B.image f) u' v') < δ'^ε0*finiteL2 (A.image f) u' at hResult
  change finiteL2 ((A.image (affineGridMap a t))+(B.image (affineGridMap a t)))
    (finiteConv (A.image (affineGridMap a t)) (B.image (affineGridMap a t)) (affineWeight a t u) (affineWeight a t v))  <  δ'^ε0*finiteL2 (A.image (affineGridMap a t)) (affineWeight a t u) at hResult
  rw [affine_conv_l2_invariant ha,affine_l2_invariant ha] at hResult
  exact hResult.trans_le (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow hδ'.le hScale hε0.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0]))) (finiteL2_nonneg _ _))
end
end R339.CSWZ

end

/-! ## R339.CSWZMatrixSpreadGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def slopeApply {k m:ℕ}(θ:Param (k*m))(b:Param m):Param k := 
  fun i=>∑j:Fin m,paramEntry θ i j*b j

lemma slopeApply_dist {k m:ℕ}(θ φ:Param (k*m))(b:Param m):
    dist (slopeApply θ b) (slopeApply φ b)  ≤  normalL1 b*dist θ φ := by
  have hN:0 ≤ normalL1 b := Finset.sum_nonneg fun _ _=>abs_nonneg _
  apply (dist_pi_le_iff (mul_nonneg hN dist_nonneg)).mpr
  intro i
  rw [Real.dist_eq]
  unfold slopeApply
  change |(∑j:Fin m,paramEntry θ i j*b j)-(∑j:Fin m,paramEntry φ i j*b j)| ≤ _
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑j:Fin m,|paramEntry θ i j*b j-paramEntry φ i j*b j| := Finset.abs_sum_le_sum_abs _ _
    _=∑j:Fin m,|paramEntry θ i j-paramEntry φ i j| * |b j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←sub_mul,abs_mul]
    _ ≤ ∑j:Fin m,dist θ φ*|b j| := Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (by
      simpa [paramEntry,Real.dist_eq] using dist_le_pi_dist θ φ (finProdFinEquiv (i,j))) (abs_nonneg _)
    _=_ := by unfold normalL1;rw [←Finset.mul_sum,mul_comm]

lemma modelNormal_L1 {k m:ℕ}(v:Param k)(b:Param m):
    normalL1 (modelNormal v b)=normalL1 v*normalL1 b := by
  unfold normalL1
  rw [←Equiv.sum_comp (finProdFinEquiv (m := k) (n := m)) (fun h=>|modelNormal v b h|)]
  rw [Fintype.sum_prod_type]
  simp only [modelNormal,Equiv.symm_apply_apply,abs_mul]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]

lemma scalarDot_slope_model {k m:ℕ}(v:Param k)(b:Param m)(θ:Param (k*m)):
    scalarDot (modelNormal v b) θ=scalarDot v (slopeApply θ b) := by
  unfold scalarDot
  rw [←Equiv.sum_comp (finProdFinEquiv (m := k) (n := m)) (fun h=>modelNormal v b h*θ h)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [slopeApply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [modelNormal,Equiv.symm_apply_apply,paramEntry]
  ring

lemma L1_normal_large_coord {D:ℕ}(v:Param D)(hv:unitL1 v):
    ∃i:Fin D,1/((D:ℝ)+1) ≤ |v i| := by
  by_contra! h
  have H:(1:ℝ) ≤ (D:ℝ)*(1/((D:ℝ)+1)) := by
    calc
      _=∑i:Fin D,|v i|:=hv.symm
      _ ≤ ∑i:Fin D,(1/((D:ℝ)+1)) := Finset.sum_le_sum fun i _=>(h i).le
      _=_ := by simp
  have hD:0 < (D:ℝ)+1 := by positivity
  rw [mul_one_div] at H
  have  := (le_div_iff₀ hD).mp H
  linarith

lemma scalarDot_single {D:ℕ}(v:Param D)(i:Fin D):
    scalarDot v (Pi.single i 1)=v i := by
  unfold scalarDot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hn
    simp [Pi.single_eq_of_ne hn]
  · simp

/-- A normalized-L1 linear functional small in absolute
value yields a genuine Euclidean point on the same plane:
adjust just one coordinate of magnitude at least 1/(D+1). -/
theorem normalized_dot_euclidean_witness {D:ℕ}(v x:Param D)(c w:ℝ)(hv:unitL1 v)(hw:0 < w)
    (H:|scalarDot v x-c| < w/((D:ℝ)+1)):
    ∃y:Param D,scalarDot v y=c∧euclideanDist x y < w := by
  obtain ⟨i,hi⟩ := L1_normal_large_coord v hv
  have hI:0 < |v i| := (by positivity:0 < (1:ℝ)/((D:ℝ)+1)).trans_le hi
  have hvi:v i≠0 := abs_pos.mp hI
  let a:ℝ := (scalarDot v x-c)/v i
  let y:Param D := x-a•(Pi.single i (1:ℝ):Param D)
  have he:scalarDot v y=c := by
    unfold y
    rw [scalarDot_sub,scalarDot_smul,scalarDot_single]
    unfold a
    field_simp [hvi] <;> ring
  have hDist:euclideanDist x y=|a| := by
    unfold euclideanDist y
    have H':∀j:Fin D,x j-(x-a•(Pi.single i (1:ℝ):Param D)) j=if j=i then a else 0 := by
      intro j
      by_cases h:j=i
      · subst j;simp [Pi.single_eq_same,Pi.sub_apply,Pi.smul_apply]
      · simp [Pi.single_eq_of_ne h,h,Pi.sub_apply,Pi.smul_apply]
    simp_rw [H']
    rw [show (∑j:Fin D,(if j=i then a else 0)^2)=a^2 by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hn;simp [hn]
      · simp]
    exact Real.sqrt_sq_eq_abs a
  have H':|a| < w := by
    unfold a
    rw [abs_div]
    apply (div_lt_iff₀ hI).mpr
    exact H.trans_le (by
      simpa only [div_eq_mul_inv,mul_assoc,one_mul] using mul_le_mul_of_nonneg_left hi hw.le)
  exact ⟨y,he,hDist.trans_lt H'⟩

lemma literal_tube_of_model_dot {k m:ℕ}(v:Param k)(b:Param m)(θ:Param (k*m))(c w:ℝ)
    (hv:unitL1 v)(hb:b≠0)(hw:0 < w)
    (H:|scalarDot v (slopeApply θ b)-c| < normalL1 b*(w/(((k*m:ℕ):ℝ)+1))):
    EuclideanModelTube v b c w θ := by
  have hv':v≠0 := by
    intro he
    rw [he] at hv
    simp [unitL1] at hv
  have hModel := modelNormal_ne_zero hv' hb
  have hN:normalL1 (modelNormal v b)=normalL1 b := by rw [modelNormal_L1];change normalL1 v=1 at hv;rw [hv,one_mul]
  let n := normalizedNormal (modelNormal v b)
  have hn:unitL1 n := normalizedNormal_unit hModel
  have hB:0 < normalL1 b := normalL1_pos hb
  have H':|scalarDot n θ-c/normalL1 b| < w/(((k*m:ℕ):ℝ)+1) := by
    change |scalarDot (normalizedNormal (modelNormal v b)) θ-c/normalL1 b| < _
    rw [normalizedNormal_dot,hN,scalarDot_slope_model,←sub_div,abs_div,abs_of_pos hB]
    exact (div_lt_iff₀ hB).mpr (by simpa [mul_comm] using H)
  obtain ⟨y,hy,hDist⟩ := normalized_dot_euclidean_witness n θ (c/normalL1 b) w hn hw H'
  refine ⟨y,?_,hDist⟩
  change scalarDot (normalizedNormal (modelNormal v b)) y=c/normalL1 b at hy
  rw [normalizedNormal_dot,hN] at hy
  exact (div_left_inj' hB.ne').mp hy

def directionOutput {k m:ℕ}(B N:ℕ)(b:Param m)(g:Fin (k*m)→ℕ):Param k := 
  snap (baseScale B N) (slopeApply (directionCenter B N g) b)

lemma directionOutput_grid {k m B N:ℕ}(b:Param m)(F:Finset (Fin (k*m)→ℕ)):
    GridPoints (baseScale B N) (F.image (directionOutput B N b)) := by
  intro x hx
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,rfl⟩

lemma directionOutput_near {k m B N:ℕ}(b:Param m)(g:Fin (k*m)→ℕ){θ:Param (k*m)}
    (hθ:θ∈baseCell (2^B) N g):
    dist (directionOutput B N b g) (slopeApply θ b) ≤ (normalL1 b+1)*baseScale B N := by
  let δ := baseScale B N
  have hN:0 ≤ normalL1 b := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have H1:dist (directionOutput B N b g) (slopeApply (directionCenter B N g) b) ≤ δ := by
    rw [dist_comm]
    exact snap_dist (baseScale_pos B N) _
  have H2 :=  (slopeApply_dist (directionCenter B N g) θ b).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_comm] using directionCenter_dist hθ) hN)
  exact (dist_triangle _ _ _).trans (by linarith [H1,H2])

/-- Actual rank-one model hyperplane pullback through the
true matrix map and through each actual direction cell.
Errors are explicit in the fine lattice width delta. -/
theorem direction_singular_pullback {k m B N:ℕ}(b:Param m)(hb:b≠0)
    (F:Finset (Fin (k*m)→ℕ))(Q:Finset (Param k))
    (θ:Param (k*m))(g:Fin (k*m)→ℕ)(hg:g∈F)(hgQ:directionOutput B N b g∈Q)
    (hθ:θ∈baseCell (2^B) N g)
    (r s β γ:ℝ)(hr:0 < r)(hs:0 < s)(hγ:0 < γ)
    (hNear:2*(normalL1 b+1)*baseScale B N+normalL1 b*s ≤ r/((k:ℝ)+1))
    (hTube:β*r+(normalL1 b+1)*baseScale B N < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1)))
    (H:actualSingular (Q:Set (Param k)) (directionOutput B N b g) r β):
    LiteralSingular (cellUnion (2^B) N (F.filter fun i=>directionOutput B N b i∈Q)) θ s γ := by
  obtain ⟨v,c,hv,hH⟩ := H
  have hv':v≠0 := by intro h;rw [h] at hv;simp [unitL1] at hv
  refine ⟨v,b,c,hv',hb,?_⟩
  intro ψ hψ hD
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hψ
  obtain ⟨hiF,hiCell⟩ := Set.mem_iUnion.mp hi
  have hIQ:directionOutput B N b i∈Q := (Finset.mem_filter.mp hiF).2
  have hB:0 < normalL1 b := normalL1_pos hb
  have h1 := directionOutput_near b i hiCell
  have h2 := directionOutput_near b g hθ
  have h3:dist (slopeApply ψ b) (slopeApply θ b) < normalL1 b*s := 
    (slopeApply_dist ψ θ b).trans_lt (mul_lt_mul_of_pos_left ((dist_le_euclideanDist ψ θ).trans_lt hD) hB)
  have h4:dist (directionOutput B N b i) (directionOutput B N b g) < r/((k:ℝ)+1) := by
    have hT1 := dist_triangle (directionOutput B N b i) (slopeApply ψ b) (directionOutput B N b g)
    have hT2 := dist_triangle (slopeApply ψ b) (slopeApply θ b) (directionOutput B N b g)
    rw [dist_comm (slopeApply θ b)] at hT2
    linarith only [hT1,hT2,h1,h2,h3,hNear]
  have hDot := hH (directionOutput B N b i) hIQ h4
  have hD2 := dot_le_dist v (slopeApply ψ b) (directionOutput B N b i) hv
  rw [dist_comm] at hD2
  have hD3:|scalarDot v (slopeApply ψ b)-c| ≤ β*r+(normalL1 b+1)*baseScale B N := by
    have hT := abs_add_le (scalarDot v (slopeApply ψ b)-scalarDot v (directionOutput B N b i))
      (scalarDot v (directionOutput B N b i)-c)
    rw [show scalarDot v (slopeApply ψ b)-scalarDot v (directionOutput B N b i)+(scalarDot v (directionOutput B N b i)-c)=scalarDot v (slopeApply ψ b)-c by ring] at hT
    linarith only [hT,hDot,hD2,h1]
  exact literal_tube_of_model_dot v b ψ c (γ*s) hv hb (mul_pos hγ hs) (hD3.trans_lt hTube)
end
end R339.CSWZ

end

/-! ## R339.CSWZMatrixSpreadScales -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma dyScale_succ (q:ℕ):dyScale (q+1)=dyScale q/2 := by
  rw [dyScale_add_nat]
  norm_num [dyScale,div_eq_mul_inv]

lemma dyScale_pow_two_cancel (M:ℕ):((2:ℝ)^M)*dyScale M=1 := by
  unfold dyScale
  rw [←mul_pow,mul_inv_cancel₀ (by norm_num:(2:ℝ)≠0),one_pow]

/-- Exact dyadic size bin for a positive multiplier lambda,
uniform with respect to all the source scale indices. -/
theorem dyadic_multiplier_bin (M:ℕ)(lam:ℝ)(hlam:0 < lam)(hM:lam ≤ (2:ℝ)^M):
    ∃q:ℕ,(2:ℝ)^M*dyScale (q+1) < lam∧lam ≤ (2:ℝ)^M*dyScale q := by
  have hT:∀ᶠ j:ℕ in atTop,(2:ℝ)^M*dyScale j < lam := by
    simpa only [Real.rpow_one,mul_zero] using ((dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).const_mul ((2:ℝ)^M)).eventually (gt_mem_nhds (by simpa using hlam : ((2:ℝ)^M)*0<lam))
  obtain ⟨j,hj⟩ := eventually_atTop.mp hT
  have hE:∃n:ℕ,(2:ℝ)^M*dyScale n < lam := ⟨j,hj j le_rfl⟩
  let n := Nat.find hE
  have hN:(2:ℝ)^M*dyScale n < lam := Nat.find_spec hE
  have hn:0 < n := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he] at hN
    simp [dyScale] at hN
    exact (not_lt_of_ge hM) hN
  let q := n-1
  refine ⟨q,?_,?_⟩
  · have he:q+1=n := by unfold q;omega
    rwa [he]
  · have hq:q<n:=Nat.sub_lt hn (by norm_num)
    exact le_of_not_gt (Nat.find_min hE hq)

lemma multiplier_bin_log_bound {M j q:ℕ}{lam κ:ℝ}
    (h:dyScale j^κ ≤ lam)(hlam:lam ≤ (2:ℝ)^M*dyScale q):
    (q:ℝ) ≤ (M:ℝ)+κ*(j:ℝ) := by
  have H := Real.log_le_log (Real.rpow_pos_of_pos (dyScale_pos j) κ) (h.trans hlam)
  rw [dyScale_pow_exp,Real.log_exp,Real.log_mul (by positivity) (dyScale_pos _).ne',Real.log_pow] at H
  have he:Real.log (dyScale q)=-(q:ℝ)*Real.log 2 := by unfold dyScale;rw [Real.log_pow,Real.log_inv];ring
  rw [he] at H
  have hLog:0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_iff_left₀ hLog).mp
  nlinarith only [H]

lemma multiplier_scaled_radius {M C q i:ℕ}{lam:ℝ}(hqi:q ≤ i)
    (hL:(2:ℝ)^M*dyScale (q+1) < lam)(hU:lam ≤ (2:ℝ)^M*dyScale q):
    dyScale (C+1)*dyScale i < lam*dyScale (i-q+M+C)∧
      lam*dyScale (i-q+M+C) ≤ dyScale C*dyScale i := by
  let s := dyScale (i-q+M+C)
  have hs:0 < s := dyScale_pos _
  have hUpper:((2:ℝ)^M)*dyScale q*s=dyScale C*dyScale i := by
    unfold s
    rw [mul_assoc,←dyScale_add_nat,show q+(i-q+M+C)=M+(C+i) by omega,dyScale_add_nat,←mul_assoc,dyScale_pow_two_cancel]
    rw [one_mul,dyScale_add_nat]
  have hLower:((2:ℝ)^M)*dyScale (q+1)*s=dyScale (C+1)*dyScale i := by
    rw [dyScale_succ]
    calc
      _=((2:ℝ)^M*dyScale q*s)/2 := by ring
      _=(dyScale C*dyScale i)/2 := by rw [hUpper]
      _=_ := by rw [dyScale_succ];ring
  have hT1 := mul_lt_mul_of_pos_right hL hs
  have hT2 := mul_le_mul_of_nonneg_right hU hs.le
  rw [hLower] at hT1
  rw [hUpper] at hT2
  exact ⟨hT1,hT2⟩

lemma dyadic_bottom_loss {i J K:ℕ}(hi:i+K ≤ J):
    dyScale J ≤ dyScale K*dyScale i := by
  rw [←dyScale_add_nat]
  exact dyScale_le _ _ (by omega)

theorem singular_index_trim (S:Finset ℕ)(J q K:ℕ)(hS:S⊆Finset.range (J+1)):
    let G := S.filter fun i=>q ≤ i∧i+K ≤ J
    S.card ≤ G.card+q+K := by
  dsimp only
  let G := S.filter fun i=>q ≤ i∧i+K ≤ J
  let U := S.filter fun i=>i < q
  let V := S.filter fun i=>J < i+K
  have hSU:S⊆G∪U∪V := by
    intro i hi
    by_cases h1:q ≤ i
    · by_cases h2:i+K ≤ J
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,h1,h2⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,lt_of_not_ge h2⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,lt_of_not_ge h1⟩))))
  have hUc:U.card ≤ q := by
    rw [←Finset.card_range q]
    exact Finset.card_le_card fun i hi=>Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hVj:∀i∈V,i ≤ J := fun i hi=>Nat.le_of_lt_succ (Finset.mem_range.mp (hS (Finset.mem_filter.mp hi).1))
  have hInj:Set.InjOn (fun i:ℕ=>J-i) (V:Set ℕ) := by
    intro i hi l hl he
    have hI := hVj i hi
    have hL := hVj l hl
    change J-i=J-l at he
    omega
  have hVsub:V.image (fun i=>J-i)⊆Finset.range K := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    have H: J < l+K := (Finset.mem_filter.mp hl).2
    have H':l ≤ J := hVj l hl
    exact Finset.mem_range.mpr (by omega)
  have hVc := Finset.card_le_card hVsub
  rw [Finset.card_image_of_injOn hInj,Finset.card_range] at hVc
  have H1 := Finset.card_le_card hSU
  have H2 := Finset.card_union_le (G∪U) V
  have H3 := Finset.card_union_le G U
  change S.card ≤ G.card+q+K
  omega

/-- Actual geometric size requirements for all fine-scale
matrix normal pullbacks. K is fixed; only multiplier bin
q can depend on b and the finest resolution. -/
theorem matrix_scale_parameters (k m M:ℕ)(γ:ℝ)(hγ:0 < γ):
    ∃C K:ℕ,∃β:ℝ,0 < β∧β ≤ γ∧M+C ≤ K∧
      ∀lam:ℝ,0 < lam→lam ≤ (2:ℝ)^M→∀J q i:ℕ,q ≤ i→i+K ≤ J→
      (2:ℝ)^M*dyScale (q+1) < lam→lam ≤ (2:ℝ)^M*dyScale q→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(lam+1)*dyScale J+lam*s ≤ r/((k:ℝ)+1)∧
      β*r+(lam+1)*dyScale J < lam*(γ*s/(((k*m:ℕ):ℝ)+1)) := by
  have hT:∀ᶠ C:ℕ in atTop,dyScale C < 1/(4*((k:ℝ)+1)) := by
    simpa only [Real.rpow_one] using (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).eventually (gt_mem_nhds (by positivity:0 < (1:ℝ)/(4*((k:ℝ)+1))))
  obtain ⟨C,hC'⟩ := eventually_atTop.mp hT
  have hC:dyScale C ≤ 1/(4*((k:ℝ)+1)) := (hC' C le_rfl).le
  let β := γ*dyScale (C+1)/(4*(((k*m:ℕ):ℝ)+1))
  have hβ:0 < β := div_pos (mul_pos hγ (dyScale_pos _)) (by positivity)
  have hβγ:β ≤ γ := by
    unfold β
    apply (div_le_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left (dyScale_le_one (C+1)) hγ.le
    nlinarith [Nat.cast_nonneg (α := ℝ) (k*m)]
  let c:ℝ := 2*((2:ℝ)^M+1)
  have hc:0 < c := by unfold c;positivity
  have hMin:0 < min (1/(4*((k:ℝ)+1))) β := lt_min (by positivity) hβ
  have hLimit:c*0 < min (1/(4*((k:ℝ)+1))) β := by simpa using hMin
  have hT':∀ᶠ K:ℕ in atTop,c*dyScale K < min (1/(4*((k:ℝ)+1))) β := by
    simpa only [Real.rpow_one,mul_zero] using ((dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).const_mul c).eventually (gt_mem_nhds hLimit)
  obtain ⟨K0,hK0⟩ := eventually_atTop.mp hT'
  let K := max K0 (M+C)
  have hK := hK0 K (le_max_left _ _)
  have hK1:c*dyScale K ≤ 1/(4*((k:ℝ)+1)) := hK.le.trans (min_le_left _ _)
  have hK2:c*dyScale K ≤ β := hK.le.trans (min_le_right _ _)
  refine ⟨C,K,β,hβ,hβγ,le_max_right _ _,?_⟩
  intro lam hlam hlamM J q i hqi hiJ hBinL hBinU
  dsimp only
  let r := dyScale i
  let s := dyScale (i-q+M+C)
  have hr:0 < r := dyScale_pos _
  have hs:0 < s := dyScale_pos _
  obtain ⟨hRadL,hRadU⟩ := multiplier_scaled_radius (M := M) (C := C) hqi hBinL hBinU
  have hδ:dyScale J ≤ dyScale K*r := dyadic_bottom_loss hiJ
  have hF:(2*(lam+1))*dyScale J ≤ c*dyScale K*r := by
    calc
      _ ≤ (2*(lam+1))*(dyScale K*r) := mul_le_mul_of_nonneg_left hδ (by positivity)
      _=(2*(lam+1)) * dyScale K *r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold c;linarith only [hlamM]) (dyScale_pos _).le) hr.le
  have hNear:2*(lam+1)*dyScale J+lam*s ≤ r/((k:ℝ)+1) := by
    have H1 := mul_le_mul_of_nonneg_right hK1 hr.le
    have H2:lam*s ≤ (1/(4*((k:ℝ)+1)))*r := hRadU.trans (mul_le_mul_of_nonneg_right hC hr.le)
    have H3:((1:ℝ)/(4*((k:ℝ)+1)))*r=r/(4*((k:ℝ)+1)) := by ring
    rw [H3] at H1 H2
    have hBase:r/(4*((k:ℝ)+1))=r/((k:ℝ)+1)/4 := by field_simp [show ((k:ℝ)+1)≠0 by positivity] <;> ring <;> simp
    rw [hBase] at H1 H2
    have hP:0 ≤ r/((k:ℝ)+1) := by positivity
    linarith only [hF,H1,H2,hP]
  have hErr:(lam+1)*dyScale J ≤ β*r := by
    have H1 := mul_le_mul_of_nonneg_right hK2 hr.le
    have H2:0 ≤ (lam+1)*dyScale J := mul_nonneg (by linarith only [hlam]) (dyScale_pos J).le
    linarith only [hF,H1,H2]
  have hTgt:2*β*r < lam*(γ*s/(((k*m:ℕ):ℝ)+1)) := by
    have hD:0 < (((k*m:ℕ):ℝ)+1) := by positivity
    have H := mul_lt_mul_of_pos_right hRadL (div_pos hγ hD)
    have H1:dyScale (C+1)*r*(γ/(((k*m:ℕ):ℝ)+1))=4*β*r := by unfold β;field_simp [hD.ne'] <;> ring
    have H2:lam*s*(γ/(((k*m:ℕ):ℝ)+1))=lam*(γ*s/(((k*m:ℕ):ℝ)+1)) := by ring
    rw [H1,H2] at H
    linarith only [H,mul_pos hβ hr]
  exact ⟨hNear,by linarith only [hErr,hTgt]⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZIndexedMatrixGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def indexedCellUnion {I:Type*}{D:ℕ}(cells:I→Set (Param D))(F:Finset I):Set (Param D) := ⋃i∈F,cells i
def IndexedLiteralSpread {I:Type*}{k m:ℕ}(j:ℕ)(cells:I→Set (Param (k*m)))(F:Finset I)(γ C:ℝ):Prop := 
  ∀T⊆F,∀ℓ:ℕ,(∀θ∈indexedCellUnion cells T,ℓ ≤ (literalSingularScales (indexedCellUnion cells T) θ j γ).card)→
    (T.card:ℝ) ≤ C*(2:ℝ)^(-γ*(ℓ:ℝ))*(F.card:ℝ)

def indexedOutput {I:Type*}{k m:ℕ}(δ:ℝ)(center:I→Param (k*m))(b:Param m)(i:I):Param k := snap δ (slopeApply (center i) b)

lemma indexedOutput_grid {I:Type*}{k m:ℕ}(δ:ℝ)(center:I→Param (k*m))(b:Param m)(F:Finset I):
    GridPoints δ (F.image (indexedOutput δ center b)) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,rfl⟩

lemma indexedOutput_near {I:Type*}{k m:ℕ}{δ:ℝ}(hδ:0 < δ)(center:I→Param (k*m))(b:Param m)(g:I)
    {θ:Param (k*m)}(h:dist θ (center g) ≤ δ):
    dist (indexedOutput δ center b g) (slopeApply θ b) ≤ (normalL1 b+1)*δ := by
  have hN:0 ≤ normalL1 b := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have h1:dist (indexedOutput δ center b g) (slopeApply (center g) b) ≤ δ := by
    rw [dist_comm]
    exact snap_dist hδ _
  have h2:dist (slopeApply (center g) b) (slopeApply θ b) ≤ normalL1 b*δ := 
    (slopeApply_dist _ _ b).trans (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using h) hN)
  have H := dist_triangle (indexedOutput δ center b g) (slopeApply (center g) b) (slopeApply θ b)
  linarith only [H,h1,h2]

/-- The literal model-plane pullback for arbitrary actual
indexed fine cells. In the application, these are the
actual signed dyadic grid cells, so the theorem makes no
assumption that any desired projection inequality holds. -/
theorem indexed_singular_pullback {I:Type*}{k m:ℕ}{δ:ℝ}(hδ:0 < δ)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ δ)
    (b:Param m)(hb:b≠0)(Q:Finset (Param k))
    (θ:Param (k*m))(g:I)(hg:g∈F)(hθ:θ∈cells g)
    (r s β γ:ℝ)(hr:0 < r)(hs:0 < s)(hγ:0 < γ)
    (hNear:2*(normalL1 b+1)*δ+normalL1 b*s ≤ r/((k:ℝ)+1))
    (hTube:β*r+(normalL1 b+1)*δ < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1)))
    (H:actualSingular (Q:Set (Param k)) (indexedOutput δ center b g) r β):
    LiteralSingular (indexedCellUnion cells (F.filter fun i=>indexedOutput δ center b i∈Q)) θ s γ := by
  obtain ⟨v,c,hv,hH⟩ := H
  have hv':v≠0 := by intro h;rw [h] at hv;simp [unitL1] at hv
  refine ⟨v,b,c,hv',hb,?_⟩
  intro ψ hψ hD
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hψ
  obtain ⟨hiF,hiCell⟩ := Set.mem_iUnion.mp hi
  obtain ⟨hiF',hIQ⟩ := Finset.mem_filter.mp hiF
  have hB:0 < normalL1 b := normalL1_pos hb
  have h1 := indexedOutput_near hδ center b i (hCell i hiF' ψ hiCell)
  have h2 := indexedOutput_near hδ center b g (hCell g hg θ hθ)
  have h3:dist (slopeApply ψ b) (slopeApply θ b) < normalL1 b*s := 
    (slopeApply_dist ψ θ b).trans_lt (mul_lt_mul_of_pos_left ((dist_le_euclideanDist ψ θ).trans_lt hD) hB)
  have h4:dist (indexedOutput δ center b i) (indexedOutput δ center b g) < r/((k:ℝ)+1) := by
    have hT1 := dist_triangle (indexedOutput δ center b i) (slopeApply ψ b) (indexedOutput δ center b g)
    have hT2 := dist_triangle (slopeApply ψ b) (slopeApply θ b) (indexedOutput δ center b g)
    rw [dist_comm (slopeApply θ b)] at hT2
    linarith only [hT1,hT2,h1,h2,h3,hNear]
  have hDot := hH (indexedOutput δ center b i) hIQ h4
  have hD2 := dot_le_dist v (slopeApply ψ b) (indexedOutput δ center b i) hv
  rw [dist_comm] at hD2
  have hD3:|scalarDot v (slopeApply ψ b)-c| ≤ β*r+(normalL1 b+1)*δ := by
    have hT := abs_add_le (scalarDot v (slopeApply ψ b)-scalarDot v (indexedOutput δ center b i))
      (scalarDot v (indexedOutput δ center b i)-c)
    rw [show scalarDot v (slopeApply ψ b)-scalarDot v (indexedOutput δ center b i)+(scalarDot v (indexedOutput δ center b i)-c)=scalarDot v (slopeApply ψ b)-c by ring] at hT
    linarith only [hT,hDot,hD2,h1]
  exact literal_tube_of_model_dot v b ψ c (γ*s) hv hb (mul_pos hγ hs) (hD3.trans_lt hTube)
end
end R339.CSWZ

end

/-! ## R339.CSWZMatrixProjectionSpread -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def uniformFiniteWeight {I:Type*}(S:Finset I):I→ℝ := fun _=>(S.card:ℝ)⁻¹
lemma uniformFiniteWeight_nonneg {I:Type*}(S:Finset I)(i:I):0 ≤ uniformFiniteWeight S i := by unfold uniformFiniteWeight;positivity
lemma uniformFiniteWeight_sum {I:Type*}(S:Finset I)(hS:S.Nonempty):∑i∈S,uniformFiniteWeight S i=1 := by
  simp [uniformFiniteWeight, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hS.card_pos.ne':(S.card:ℝ)≠0)]

lemma pushWeight_subset_sum {I J:Type*}(F:Finset I)(w:I→ℝ)(f:I→J)(Q:Finset J):
    ∑y∈Q,pushWeight F w f y=∑x∈F.filter (fun i=>f i∈Q),w x := by
  let S := F.filter fun x=>f x∈Q
  have H : (∑y∈Q,∑x∈S.filter (fun i=>f i=y),w x)=∑x∈S,w x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx=>(Finset.mem_filter.mp hx).2) w
  refine Eq.trans ?_ H
  apply Finset.sum_congr rfl
  intro y hy
  unfold pushWeight
  have he:F.filter (fun x=>f x=y)=S.filter (fun x=>f x=y) := by
    ext x
    simp only [Finset.mem_filter,S]
    constructor
    · intro hx;exact ⟨⟨hx.1,hx.2.symm ▸ hy⟩,hx.2⟩
    · intro hx;exact ⟨hx.1.1,hx.2⟩
  rw [he]

lemma direction_mass_formula {k m B N:ℕ}(F:Finset (Fin (k*m)→ℕ))(b:Param m)(Q:Finset (Param k)):
    ∑y∈Q,pushWeight F (uniformFiniteWeight F) (directionOutput B N b) y=
      ((F.filter (fun g=>directionOutput B N b g∈Q)).card:ℝ)/F.card := by
  rw [pushWeight_subset_sum]
  simp [uniformFiniteWeight,div_eq_mul_inv,nsmul_eq_mul]
  left
  congr 1
  ext x
  simp

/-- Every true output singular scale, except explicit
dyadic top and bottom losses, pulls back to a genuine
rank-one model singular scale at every point of the entire
retained direction cells, not merely their corners. -/
theorem output_singular_scales_pullback {k m B N M C K q:ℕ}
    (β γ:ℝ)(hβ:0 < β)(hγ:0 < γ)(hKC:M+C ≤ K)
    (b:Param m)(hb:b≠0)(F:Finset (Fin (k*m)→ℕ))(Q:Finset (Param k))
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ B*N→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*baseScale B N+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*baseScale B N < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1)))
    (ℓ:ℕ)(hQ:∀z∈Q,ℓ ≤ (singularScales (Q:Set (Param k)) z (B*N) β).card):
    ∀θ∈cellUnion (2^B) N (F.filter fun g=>directionOutput B N b g∈Q),
      ℓ-(q+K) ≤ (literalSingularScales
       (cellUnion (2^B) N (F.filter fun g=>directionOutput B N b g∈Q)) θ (B*N) γ).card := by
  let T := F.filter fun g=>directionOutput B N b g∈Q
  intro θ hθ
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hθ
  obtain ⟨hgT,hgCell⟩ := Set.mem_iUnion.mp hg
  have hgF:g∈F := (Finset.mem_filter.mp hgT).1
  have hgQ:directionOutput B N b g∈Q := (Finset.mem_filter.mp hgT).2
  let S := singularScales (Q:Set (Param k)) (directionOutput B N b g) (B*N) β
  let G := S.filter fun i=>q ≤ i∧i+K ≤ B*N
  have hSrange:S⊆Finset.range (B*N+1) := Finset.filter_subset _ _
  have hSm := singular_index_trim S (B*N) q K hSrange
  change S.card ≤ G.card+q+K at hSm
  have hN:ℓ ≤ S.card := hQ _ hgQ
  let f := fun i:ℕ=>i-q+M+C
  have hInj:Set.InjOn f (G:Set ℕ) := by
    intro i hi j hj he
    have hI:q ≤ i := (Finset.mem_filter.mp hi).2.1
    have hJ:q ≤ j := (Finset.mem_filter.mp hj).2.1
    change i-q+M+C=j-q+M+C at he
    omega
  have hAll:G.image f⊆literalSingularScales (cellUnion (2^B) N T) θ (B*N) γ := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hlS,hql,hlK⟩ := Finset.mem_filter.mp hl
    have hIdx:f l < B*N+1 := by unfold f;omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hIdx,?_⟩
    have hH:actualSingular (Q:Set (Param k)) (directionOutput B N b g) (dyScale l) β := (Finset.mem_filter.mp hlS).2
    have hS' := hScale l hql hlK
    exact direction_singular_pullback b hb F Q θ g hgF hgQ hgCell (dyScale l) (dyScale (f l)) β γ
      (dyScale_pos _) (dyScale_pos _) hγ hS'.1 hS'.2 hH
  have H := Finset.card_le_card hAll
  rw [Finset.card_image_of_injOn hInj] at H
  change ℓ-(q+K) ≤ (literalSingularScales (cellUnion (2^B) N T) θ (B*N) γ).card
  omega

/-- True weighted pointSpread of the snapped directional
projection of uniform cell mass, from source literal
rank-one model spread. The loss is exactly a controlled
q+K shift in the number of singular dyadic scales. -/
theorem actual_matrix_projection_spread {k m B N M C K q:ℕ}
    (β γ C0:ℝ)(hβ:0 < β)(hγ:0 < γ)(hβγ:β ≤ γ)(hC0:0 ≤ C0)(hKC:M+C ≤ K)
    (b:Param m)(hb:b≠0)(F:Finset (Fin (k*m)→ℕ))(hF:F.Nonempty)
    (hSpread:LiteralSpread B N F γ C0)
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ B*N→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*baseScale B N+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*baseScale B N < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1))):
    pointSpread (F.image (directionOutput B N b)) (pushWeight F (uniformFiniteWeight F) (directionOutput B N b))
      (B*N) β (C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))) := by
  intro Q hQ ℓ hSing
  let T := F.filter fun g=>directionOutput B N b g∈Q
  have hL := output_singular_scales_pullback β γ hβ hγ hKC b hb F Q hScale ℓ hSing
  have hM := hSpread T (Finset.filter_subset _ _) (ℓ-(q+K)) hL
  rw [direction_mass_formula]
  change (T.card:ℝ)/F.card ≤ _
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  refine (div_le_iff₀ hF').mpr ?_
  refine hM.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc,←Real.rpow_add (by norm_num:0 < (2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hNat:((ℓ:ℝ)-((q+K:ℕ):ℝ)) ≤ ((ℓ-(q+K):ℕ):ℝ) := by
    by_cases h:q+K ≤ ℓ
    · rw [Nat.cast_sub h]
    · have H:(ℓ:ℝ) ≤ ((q+K:ℕ):ℝ) := by exact_mod_cast le_of_not_ge h
      linarith [Nat.cast_nonneg (α := ℝ) (ℓ-(q+K))]
  have hBeta := mul_le_mul_of_nonneg_right hβγ (Nat.cast_nonneg (α := ℝ) ℓ)
  nlinarith only [mul_le_mul_of_nonneg_left hNat hγ.le,hBeta]
end
end R339.CSWZ

end

/-! ## R339.CSWZIndexedMatrixSpread -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma indexed_mass_formula {I:Type*}{k m:ℕ}(δ:ℝ)(center:I→Param (k*m))(F:Finset I)(b:Param m)(Q:Finset (Param k)):
    ∑y∈Q,pushWeight F (uniformFiniteWeight F) (indexedOutput δ center b) y=
      ((F.filter (fun g=>indexedOutput δ center b g∈Q)).card:ℝ)/F.card := by
  rw [pushWeight_subset_sum]
  simp [uniformFiniteWeight,div_eq_mul_inv,nsmul_eq_mul]
  left
  congr 1
  ext x
  simp

theorem indexed_output_singular_pullback {I:Type*}{k m J M C K q:ℕ}
    (β γ:ℝ)(hβ:0 < β)(hγ:0 < γ)(hKC:M+C ≤ K)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale J)
    (b:Param m)(hb:b≠0)(Q:Finset (Param k))
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ J→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*dyScale J+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*dyScale J < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1)))
    (ℓ:ℕ)(hQ:∀z∈Q,ℓ ≤ (singularScales (Q:Set (Param k)) z J β).card):
    ∀θ∈indexedCellUnion cells (F.filter fun g=>indexedOutput (dyScale J) center b g∈Q),
      ℓ-(q+K) ≤ (literalSingularScales
       (indexedCellUnion cells (F.filter fun g=>indexedOutput (dyScale J) center b g∈Q)) θ J γ).card := by
  let T := F.filter fun g=>indexedOutput (dyScale J) center b g∈Q
  intro θ hθ
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hθ
  obtain ⟨hgT,hgCell⟩ := Set.mem_iUnion.mp hg
  have hgF:g∈F := (Finset.mem_filter.mp hgT).1
  have hgQ:indexedOutput (dyScale J) center b g∈Q := (Finset.mem_filter.mp hgT).2
  let S := singularScales (Q:Set (Param k)) (indexedOutput (dyScale J) center b g) J β
  let G := S.filter fun i=>q ≤ i∧i+K ≤ J
  have hSrange:S⊆Finset.range (J+1) := Finset.filter_subset _ _
  have hSm := singular_index_trim S J q K hSrange
  change S.card ≤ G.card+q+K at hSm
  have hN:ℓ ≤ S.card := hQ _ hgQ
  let f := fun i:ℕ=>i-q+M+C
  have hInj:Set.InjOn f (G:Set ℕ) := by
    intro i hi j hj he
    have hI:q ≤ i := (Finset.mem_filter.mp hi).2.1
    have hJ:q ≤ j := (Finset.mem_filter.mp hj).2.1
    change i-q+M+C=j-q+M+C at he
    omega
  have hAll:G.image f⊆literalSingularScales (indexedCellUnion cells T) θ J γ := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hlS,hql,hlK⟩ := Finset.mem_filter.mp hl
    have hIdx:f l < J+1 := by unfold f;omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hIdx,?_⟩
    have hH:actualSingular (Q:Set (Param k)) (indexedOutput (dyScale J) center b g) (dyScale l) β := (Finset.mem_filter.mp hlS).2
    have hS' := hScale l hql hlK
    exact indexed_singular_pullback (dyScale_pos _) center cells F hCell b hb Q θ g hgF hgCell
      (dyScale l) (dyScale (f l)) β γ (dyScale_pos _) (dyScale_pos _) hγ hS'.1 hS'.2 hH
  have H := Finset.card_le_card hAll
  rw [Finset.card_image_of_injOn hInj] at H
  change ℓ-(q+K) ≤ (literalSingularScales (indexedCellUnion cells T) θ J γ).card
  omega

theorem actual_indexed_matrix_spread {I:Type*}{k m J M C K q:ℕ}
    (β γ C0:ℝ)(hβ:0 < β)(hγ:0 < γ)(hβγ:β ≤ γ)(hC0:0 ≤ C0)(hKC:M+C ≤ K)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)(hF:F.Nonempty)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale J)
    (b:Param m)(hb:b≠0)
    (hSpread:IndexedLiteralSpread J cells F γ C0)
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ J→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*dyScale J+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*dyScale J < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1))):
    pointSpread (F.image (indexedOutput (dyScale J) center b))
      (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale J) center b))
      J β (C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))) := by
  intro Q hQ ℓ hSing
  let T := F.filter fun g=>indexedOutput (dyScale J) center b g∈Q
  have hL := indexed_output_singular_pullback β γ hβ hγ hKC center cells F hCell b hb Q hScale ℓ hSing
  have hM := hSpread T (Finset.filter_subset _ _) (ℓ-(q+K)) hL
  rw [indexed_mass_formula]
  change (T.card:ℝ)/F.card ≤ _
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  refine (div_le_iff₀ hF').mpr ?_
  refine hM.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc,←Real.rpow_add (by norm_num:0 < (2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hNat:((ℓ:ℝ)-((q+K:ℕ):ℝ)) ≤ ((ℓ-(q+K):ℕ):ℝ) := by
    by_cases h:q+K ≤ ℓ
    · rw [Nat.cast_sub h]
    · have H:(ℓ:ℝ) ≤ ((q+K:ℕ):ℝ) := by exact_mod_cast le_of_not_ge h
      linarith [Nat.cast_nonneg (α := ℝ) (ℓ-(q+K))]
  have hBeta := mul_le_mul_of_nonneg_right hβγ (Nat.cast_nonneg (α := ℝ) ℓ)
  nlinarith only [mul_le_mul_of_nonneg_left hNat hγ.le,hBeta]
end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedIndexedSpread -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def WeightedIndexedLiteralSpread {I:Type*}{k m:ℕ}(j:ℕ)(cells:I→Set (Param (k*m)))(F:Finset I)(w:I→ℝ)(γ C:ℝ):Prop:=
  ∀T⊆F,∀ℓ:ℕ,(∀θ∈indexedCellUnion cells T,ℓ ≤ (literalSingularScales (indexedCellUnion cells T) θ j γ).card)→
    (∑i∈T,w i) ≤ C*(2:ℝ)^(-γ*(ℓ:ℝ))

theorem actual_weighted_indexed_matrix_spread {I:Type*}{k m J M C K q:ℕ}
    (β γ C0:ℝ)(hβ:0 < β)(hγ:0 < γ)(hβγ:β ≤ γ)(hC0:0 ≤ C0)(hKC:M+C ≤ K)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)(w:I→ℝ)(hW:∀i∈F,0 ≤ w i)(hMass:∑i∈F,w i=1)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale J)
    (b:Param m)(hb:b≠0)
    (hSpread:WeightedIndexedLiteralSpread J cells F w γ C0)
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ J→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*dyScale J+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*dyScale J < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1))):
    pointSpread (F.image (indexedOutput (dyScale J) center b))
      (pushWeight F w (indexedOutput (dyScale J) center b))
      J β (C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))) := by
  intro Q hQ ℓ hSing
  let T := F.filter fun g=>indexedOutput (dyScale J) center b g∈Q
  have hL := indexed_output_singular_pullback β γ hβ hγ hKC center cells F hCell b hb Q hScale ℓ hSing
  have hM := hSpread T (Finset.filter_subset _ _) (ℓ-(q+K)) hL
  rw [pushWeight_subset_sum]
  have hB:C0*(2:ℝ)^(-γ*((ℓ-(q+K):ℕ):ℝ)) ≤ C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))*(2:ℝ)^(-β*(ℓ:ℝ)):=by
    rw [mul_assoc,←Real.rpow_add (by norm_num:0 < (2:ℝ))]
    apply mul_le_mul_of_nonneg_left _ hC0
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hNat:((ℓ:ℝ)-((q+K:ℕ):ℝ)) ≤ ((ℓ-(q+K):ℕ):ℝ) := by
      by_cases h:q+K ≤ ℓ
      · rw [Nat.cast_sub h]
      · have H:(ℓ:ℝ) ≤ ((q+K:ℕ):ℝ) := by exact_mod_cast le_of_not_ge h
        linarith [Nat.cast_nonneg (α := ℝ) (ℓ-(q+K))]
    have hBeta := mul_le_mul_of_nonneg_right hβγ (Nat.cast_nonneg (α := ℝ) ℓ)
    nlinarith only [mul_le_mul_of_nonneg_left hNat hγ.le,hBeta]
  have hT':(∑i∈T,w i) ≤ C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))*(2:ℝ)^(-β*(ℓ:ℝ)):=hM.trans hB
  convert hT' using 1
  unfold T
  congr 1
  ext x
  simp
end
end R339.CSWZ

end

/-! ## R339.CSWZActualMatrixFlattening -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma normalL1_ge_euclidean {m:ℕ}(b:Param m):euclideanDist b 0 ≤ normalL1 b := by
  unfold euclideanDist normalL1
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Finset.sum_nonneg fun _ _=>abs_nonneg _,?_⟩
  simpa [sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i:Fin m=>|b i|) (fun _ _=>abs_nonneg _))

lemma normalL1_bound {m:ℕ}(b:Param m)(hb:∀i,|b i| ≤ 2):
    normalL1 b ≤ 2*(m:ℝ) := by
  unfold normalL1
  calc
    _ ≤ ∑i:Fin m,(2:ℝ) := Finset.sum_le_sum fun i _=>hb i
    _=_ := by simp;ring

lemma directionOutput_box {k m B N:ℕ}(F:Finset (Fin (k*m)→ℕ))(hFC:cellUnion (2^B) N F⊆unitCube (k*m))
    (b:Param m)(hb:∀i,|b i| ≤ 2):
    ∀z∈F.image (directionOutput B N b),∀i,|z i| ≤ ((2*m+1:ℕ):ℝ) := by
  intro z hz i
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
  let θ := directionCenter B N g
  have hθ:θ∈unitCube (k*m) := directionCenter_unit hFC hg
  have hS:|slopeApply θ b i| ≤ 2*(m:ℝ) := by
    unfold slopeApply
    calc
      _ ≤ ∑j:Fin m,|paramEntry θ i j*b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑j:Fin m,(2:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hT:0 ≤ paramEntry θ i j∧paramEntry θ i j ≤ 1 := hθ (finProdFinEquiv (i,j))
        rw [abs_mul,abs_of_nonneg hT.1]
        exact (mul_le_mul hT.2 (hb j) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _=_ := by simp;ring
  have hS':dist (directionOutput B N b g) (slopeApply θ b) ≤ baseScale B N := by
    unfold directionOutput θ
    rw [dist_comm]
    exact snap_dist (baseScale_pos _ _) _
  have hI := dist_le_pi_dist (directionOutput B N b g) (slopeApply θ b) i
  rw [Real.dist_eq] at hI
  have HH := abs_add_le (directionOutput B N b g i-slopeApply θ b i) (slopeApply θ b i)
  rw [sub_add_cancel] at HH
  have hδ:baseScale B N ≤ 1 := dyScale_le_one _
  push_cast
  linarith only [hS',hI,HH,hS,hδ]

lemma exists_multiplier_M (m:ℕ):∃M:ℕ,2*(m:ℝ) ≤ (2:ℝ)^M := by
  have H:∀ᶠ M:ℕ in atTop,(2*(m:ℝ))*dyScale M < 1 := by
    simpa only [Real.rpow_one,mul_zero] using ((dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).const_mul (2*(m:ℝ))).eventually (gt_mem_nhds (by norm_num:(2*(m:ℝ))*0 < 1))
  obtain ⟨M,hM⟩ := eventually_atTop.mp H
  refine ⟨M,?_⟩
  apply (mul_le_mul_iff_left₀ (dyScale_pos M)).mp
  rw [dyScale_pow_two_cancel]
  exact (hM M le_rfl).le

/-- Actual CSWZ I Theorem 3.2 in the nonnegative unit
direction chart needed by R339: the literal model-hyperplane
spread condition of direction cells, actual rounded matrix
projection of their uniform mass, and true finite
convolution L². All dyadic scales, actual b with Euclidean
norm at least delta^epsilon, no assumed flattening. -/
theorem actual_matrix_flattening {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀B N:ℕ,J ≤ B*N→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (baseScale B N) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (baseScale B N)^(-α)→
      ∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
      LiteralSpread B N F γ ((baseScale B N)^(-ε))→
      ∀b:Param m,(∀i,|b i| ≤ 2)→(baseScale B N)^ε ≤ euclideanDist b 0→
      let P := F.image (directionOutput B N b)
      let v := pushWeight F (uniformFiniteWeight F) (directionOutput B N b)
      finiteL2 (A+P) (finiteConv A P (uniformFiniteWeight A) v)  < 
        (baseScale B N)^ε*finiteL2 A (uniformFiniteWeight A) := by
  obtain ⟨M,hM⟩ := exists_multiplier_M m
  obtain ⟨C,K,β,hβ,hβγ,hKC,hScale⟩ := matrix_scale_parameters k m M γ hγ
  obtain ⟨ε0,hε0,J0,H⟩ := actual_all_dyadic_flattening hd hk frame (2*m+1) α β hα hαk hβ
  let ε := ε0/4
  have hε:0 < ε := by unfold ε;positivity
  let D:ℝ := (2:ℝ)^(γ*((M+K:ℕ):ℝ))
  have hTail:∀ᶠ j:ℕ in atTop,D*(dyScale j)^ε0 < 1 := 
    ((dyScale_pos_power_zero hε0).const_mul D).eventually (gt_mem_nhds (by simp:D*0 < 1))
  obtain ⟨J1,hJ1⟩ := eventually_atTop.mp hTail
  refine ⟨ε,hε,max J0 J1+1,?_⟩
  intro B N hj A hA hAg hAb hAc F hF hFC hSpread b hb hbn
  let j := B*N
  let δ := baseScale B N
  let lam := normalL1 b
  have hδ:0 < δ := baseScale_pos _ _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hlamL:δ^ε ≤ lam := hbn.trans (normalL1_ge_euclidean b)
  have hlam:0 < lam := (Real.rpow_pos_of_pos hδ _).trans_le hlamL
  have hb0:b≠0 := by
    intro he
    change 0<normalL1 b at hlam
    rw [he] at hlam
    simp [normalL1] at hlam
  have hlamM:lam ≤ (2:ℝ)^M := (normalL1_bound b hb).trans hM
  obtain ⟨q,hBinL,hBinU⟩ := dyadic_multiplier_bin M lam hlam hlamM
  have hq: (q:ℝ) ≤ (M:ℝ)+ε*(j:ℝ) := multiplier_bin_log_bound hlamL hBinU
  let P := F.image (directionOutput B N b)
  let v := pushWeight F (uniformFiniteWeight F) (directionOutput B N b)
  have hPn:P.Nonempty := hF.image _
  have hPg := directionOutput_grid (B := B) (N := N) b F
  have hPbox := directionOutput_box F hFC b hb
  have hAbox:∀x∈A,∀i,|x i| ≤ ((2*m+1:ℕ):ℝ) := fun x hx i=>(hAb x hx i).trans (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hV:∀p∈P,0 ≤ v p := fun p hp=>pushWeight_nonneg F (uniformFiniteWeight F) (directionOutput B N b) (fun i _=>uniformFiniteWeight_nonneg F i) p
  have hVm:∑p∈P,v p=1 := by
    have hDE : (fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
    have h:=(pushWeight_sum F (uniformFiniteWeight F) (directionOutput B N b)).trans (uniformFiniteWeight_sum F hF)
    rw [hDE] at h
    exact h
  have hVspread:pointSpread P v j β (δ^(-2*ε0)) := by
    have hS := actual_matrix_projection_spread (M := M) (C := C) (K := K) (q := q) β γ (δ^(-ε))
      hβ hγ hβγ (Real.rpow_nonneg hδ.le _) hKC b hb0 F hF hSpread
      (fun i hqi hiK=>hScale lam hlam hlamM j q i hqi hiK hBinL hBinU)
    apply pointSpread_mono_constant _ hS
    have hBound:(2:ℝ)^(γ*((q+K:ℕ):ℝ)) ≤ D*δ^(-γ*ε) := by
      rw [Nat.cast_add]
      have hExp:γ*((q:ℝ)+K) ≤ γ*((M:ℝ)+K)+γ*ε*(j:ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_left hq hγ.le]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp).trans_eq ?_
      rw [Real.rpow_add (by norm_num:0 < (2:ℝ))]
      have he:δ^(-γ*ε)=(2:ℝ)^(γ*ε*(j:ℝ)) := by
        change (dyScale j)^(-γ*ε)=(2:ℝ)^(γ*ε*(j:ℝ))
        rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
        congr 1
        ring
      unfold D
      rw [Nat.cast_add,he]
    have hD:D ≤ δ^(-ε0) := by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact (hJ1 j (by unfold j;omega)).le
    have hEx:ε0+ε+γ*ε ≤ 2*ε0 := by
      have H := mul_le_mul_of_nonneg_right hγ1 hε.le
      unfold ε at H ⊢
      linarith only [H,hε0]
    calc
      _ ≤ δ^(-ε)*(D*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg hδ.le _)
      _ ≤ δ^(-ε)*(δ^(-ε0)*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hδ.le _)
      _=δ^(-(ε0+ε+γ*ε)) := by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hEx])
  have hR := H j (by unfold j;omega) A P hA hPn hAg hPg hAbox hPbox hAc (uniformFiniteWeight A) v
    (fun i _=>uniformFiniteWeight_nonneg A i) hV (uniformFiniteWeight_sum A hA) hVm hVspread
  exact hR.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0])) (finiteL2_nonneg _ _))
end
end R339.CSWZ

end

/-! ## R339.CSWZIndexedMatrixFlattening -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma indexedOutput_box {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(F:Finset I)
    (hFC:∀i∈F,∀a,|center i a| ≤ 1)(b:Param m)(hb:∀i,|b i| ≤ 2):
    ∀z∈F.image (indexedOutput (dyScale j) center b),∀i,|z i| ≤ ((2*m+1:ℕ):ℝ) := by
  intro z hz i
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
  let θ := center g
  have hS:|slopeApply θ b i| ≤ 2*(m:ℝ) := by
    unfold slopeApply
    calc
      _ ≤ ∑l:Fin m,|paramEntry θ i l*b l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑l:Fin m,(2:ℝ) := by
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul]
        exact (mul_le_mul (hFC g hg _) (hb l) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _=_ := by simp;ring
  have hS':dist (indexedOutput (dyScale j) center b g) (slopeApply θ b) ≤ dyScale j := by
    unfold indexedOutput θ
    rw [dist_comm]
    exact snap_dist (dyScale_pos j) _
  have hI := dist_le_pi_dist (indexedOutput (dyScale j) center b g) (slopeApply θ b) i
  rw [Real.dist_eq] at hI
  have HH := abs_add_le (indexedOutput (dyScale j) center b g i-slopeApply θ b i) (slopeApply θ b i)
  rw [sub_add_cancel] at HH
  have hδ:dyScale j ≤ 1 := dyScale_le_one _
  push_cast
  linarith only [hS',hI,HH,hS,hδ]

/-- Full signed box version through actual indexed cells.
The cells may be any witnessed fine neighborhoods; in
particular they are the actual signed half-open dyadic
cells of every lattice support Θ in [-1,1]. -/
theorem actual_indexed_matrix_flattening {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀j ≥ J,
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀{I:Type}[DecidableEq I](center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I),
      F.Nonempty→(∀i∈F,∀a,|center i a| ≤ 1)→(∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)→
      IndexedLiteralSpread j cells F γ ((dyScale j)^(-ε))→
      ∀b:Param m,(∀i,|b i| ≤ 2)→(dyScale j)^ε ≤ euclideanDist b 0→
      let P := F.image (indexedOutput (dyScale j) center b)
      let v := pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b)
      finiteL2 (A+P) (finiteConv A P (uniformFiniteWeight A) v)  < 
        (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A) := by
  obtain ⟨M,hM⟩ := exists_multiplier_M m
  obtain ⟨C,K,β,hβ,hβγ,hKC,hScale⟩ := matrix_scale_parameters k m M γ hγ
  obtain ⟨ε0,hε0,J0,H⟩ := actual_all_dyadic_flattening hd hk frame (2*m+1) α β hα hαk hβ
  let ε := ε0/4
  have hε:0 < ε := by unfold ε;positivity
  let D:ℝ := (2:ℝ)^(γ*((M+K:ℕ):ℝ))
  have hTail:∀ᶠ j:ℕ in atTop,D*(dyScale j)^ε0 < 1 := 
    ((dyScale_pos_power_zero hε0).const_mul D).eventually (gt_mem_nhds (by simp:D*0 < 1))
  obtain ⟨J1,hJ1⟩ := eventually_atTop.mp hTail
  refine ⟨ε,hε,max J0 J1+1,?_⟩
  intro j hj A hA hAg hAb hAc I _ center cells F hF hFC hCell hSpread b hb hbn
  let δ := dyScale j
  let lam := normalL1 b
  have hδ:0 < δ := dyScale_pos _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hlamL:δ^ε ≤ lam := hbn.trans (normalL1_ge_euclidean b)
  have hlam:0 < lam := (Real.rpow_pos_of_pos hδ _).trans_le hlamL
  have hb0:b≠0 := by
    intro he
    change 0 < normalL1 b at hlam
    rw [he] at hlam
    simp [normalL1] at hlam
  have hlamM:lam ≤ (2:ℝ)^M := (normalL1_bound b hb).trans hM
  obtain ⟨q,hBinL,hBinU⟩ := dyadic_multiplier_bin M lam hlam hlamM
  have hq:(q:ℝ) ≤ (M:ℝ)+ε*(j:ℝ) := multiplier_bin_log_bound hlamL hBinU
  let P := F.image (indexedOutput δ center b)
  let v := pushWeight F (uniformFiniteWeight F) (indexedOutput δ center b)
  have hPn:P.Nonempty := hF.image _
  have hPg := indexedOutput_grid δ center b F
  have hPbox := indexedOutput_box (j := j) center F hFC b hb
  have hAbox:∀x∈A,∀i,|x i| ≤ ((2*m+1:ℕ):ℝ) := fun x hx i=>(hAb x hx i).trans (by push_cast;linarith [Nat.cast_nonneg (α := ℝ) m])
  have hV:∀p∈P,0 ≤ v p := fun p hp=>pushWeight_nonneg F (uniformFiniteWeight F) (indexedOutput δ center b) (fun i _=>uniformFiniteWeight_nonneg F i) p
  have hVm:∑p∈P,v p=1 := by
    have hDE:(fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)) := Subsingleton.elim _ _
    have h := (pushWeight_sum F (uniformFiniteWeight F) (indexedOutput δ center b)).trans (uniformFiniteWeight_sum F hF)
    rw [hDE] at h
    exact h
  have hVspread:pointSpread P v j β (δ^(-2*ε0)) := by
    have hS := actual_indexed_matrix_spread (M := M) (C := C) (K := K) (q := q) β γ (δ^(-ε))
      hβ hγ hβγ (Real.rpow_nonneg hδ.le _) hKC center cells F hF hCell b hb0 hSpread
      (fun i hqi hiK=>hScale lam hlam hlamM j q i hqi hiK hBinL hBinU)
    apply pointSpread_mono_constant _ hS
    have hBound:(2:ℝ)^(γ*((q+K:ℕ):ℝ)) ≤ D*δ^(-γ*ε) := by
      rw [Nat.cast_add]
      have hExp:γ*((q:ℝ)+K) ≤ γ*((M:ℝ)+K)+γ*ε*(j:ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_left hq hγ.le]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp).trans_eq ?_
      rw [Real.rpow_add (by norm_num:0 < (2:ℝ))]
      have he:δ^(-γ*ε)=(2:ℝ)^(γ*ε*(j:ℝ)) := by
        change (dyScale j)^(-γ*ε)=(2:ℝ)^(γ*ε*(j:ℝ))
        rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
        congr 1
        ring
      unfold D
      rw [Nat.cast_add,he]
    have hD:D ≤ δ^(-ε0) := by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact (hJ1 j (by omega)).le
    have hEx:ε0+ε+γ*ε ≤ 2*ε0 := by
      have HH := mul_le_mul_of_nonneg_right hγ1 hε.le
      unfold ε at HH ⊢
      linarith only [HH,hε0]
    calc
      _ ≤ δ^(-ε)*(D*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg hδ.le _)
      _ ≤ δ^(-ε)*(δ^(-ε0)*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hδ.le _)
      _=δ^(-(ε0+ε+γ*ε)) := by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hEx])
  have hR := H j (by omega) A P hA hPn hAg hPg hAbox hPbox hAc (uniformFiniteWeight A) v
    (fun i _=>uniformFiniteWeight_nonneg A i) hV (uniformFiniteWeight_sum A hA) hVm hVspread
  exact hR.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0])) (finiteL2_nonneg _ _))
end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedIndexedFlattening -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

theorem actual_weighted_indexed_matrix_flattening {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀j ≥ J,
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀{I:Type}[DecidableEq I](center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I),
      F.Nonempty→∀w:I→ℝ,(∀i∈F,0 ≤ w i)→(∑i∈F,w i=1)→(∀i∈F,∀a,|center i a| ≤ 1)→(∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)→
      WeightedIndexedLiteralSpread j cells F w γ ((dyScale j)^(-ε))→
      ∀b:Param m,(∀i,|b i| ≤ 2)→(dyScale j)^ε ≤ euclideanDist b 0→
      let P := F.image (indexedOutput (dyScale j) center b)
      let v := pushWeight F w (indexedOutput (dyScale j) center b)
      finiteL2 (A+P) (finiteConv A P (uniformFiniteWeight A) v)  < 
        (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A) := by
  obtain ⟨M,hM⟩ := exists_multiplier_M m
  obtain ⟨C,K,β,hβ,hβγ,hKC,hScale⟩ := matrix_scale_parameters k m M γ hγ
  obtain ⟨ε0,hε0,J0,H⟩ := actual_all_dyadic_flattening hd hk frame (2*m+1) α β hα hαk hβ
  let ε := ε0/4
  have hε:0 < ε := by unfold ε;positivity
  let D:ℝ := (2:ℝ)^(γ*((M+K:ℕ):ℝ))
  have hTail:∀ᶠ j:ℕ in atTop,D*(dyScale j)^ε0 < 1 := 
    ((dyScale_pos_power_zero hε0).const_mul D).eventually (gt_mem_nhds (by simp:D*0 < 1))
  obtain ⟨J1,hJ1⟩ := eventually_atTop.mp hTail
  refine ⟨ε,hε,max J0 J1+1,?_⟩
  intro j hj A hA hAg hAb hAc I _ center cells F hF w hW hMass hFC hCell hSpread b hb hbn
  let δ := dyScale j
  let lam := normalL1 b
  have hδ:0 < δ := dyScale_pos _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hlamL:δ^ε ≤ lam := hbn.trans (normalL1_ge_euclidean b)
  have hlam:0 < lam := (Real.rpow_pos_of_pos hδ _).trans_le hlamL
  have hb0:b≠0 := by
    intro he
    change 0 < normalL1 b at hlam
    rw [he] at hlam
    simp [normalL1] at hlam
  have hlamM:lam ≤ (2:ℝ)^M := (normalL1_bound b hb).trans hM
  obtain ⟨q,hBinL,hBinU⟩ := dyadic_multiplier_bin M lam hlam hlamM
  have hq:(q:ℝ) ≤ (M:ℝ)+ε*(j:ℝ) := multiplier_bin_log_bound hlamL hBinU
  let P := F.image (indexedOutput δ center b)
  let v := pushWeight F w (indexedOutput δ center b)
  have hPn:P.Nonempty := hF.image _
  have hPg := indexedOutput_grid δ center b F
  have hPbox := indexedOutput_box (j := j) center F hFC b hb
  have hAbox:∀x∈A,∀i,|x i| ≤ ((2*m+1:ℕ):ℝ) := fun x hx i=>(hAb x hx i).trans (by push_cast;linarith [Nat.cast_nonneg (α := ℝ) m])
  have hV:∀p∈P,0 ≤ v p := fun p hp=>pushWeight_nonneg F w (indexedOutput δ center b) hW p
  have hVm:∑p∈P,v p=1 := by
    have hDE:(fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)) := Subsingleton.elim _ _
    have h := (pushWeight_sum F w (indexedOutput δ center b)).trans hMass
    rw [hDE] at h
    exact h
  have hVspread:pointSpread P v j β (δ^(-2*ε0)) := by
    have hS := actual_weighted_indexed_matrix_spread (M := M) (C := C) (K := K) (q := q) β γ (δ^(-ε))
      hβ hγ hβγ (Real.rpow_nonneg hδ.le _) hKC center cells F w hW hMass hCell b hb0 hSpread
      (fun i hqi hiK=>hScale lam hlam hlamM j q i hqi hiK hBinL hBinU)
    apply pointSpread_mono_constant _ hS
    have hBound:(2:ℝ)^(γ*((q+K:ℕ):ℝ)) ≤ D*δ^(-γ*ε) := by
      rw [Nat.cast_add]
      have hExp:γ*((q:ℝ)+K) ≤ γ*((M:ℝ)+K)+γ*ε*(j:ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_left hq hγ.le]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp).trans_eq ?_
      rw [Real.rpow_add (by norm_num:0 < (2:ℝ))]
      have he:δ^(-γ*ε)=(2:ℝ)^(γ*ε*(j:ℝ)) := by
        change (dyScale j)^(-γ*ε)=(2:ℝ)^(γ*ε*(j:ℝ))
        rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
        congr 1
        ring
      unfold D
      rw [Nat.cast_add,he]
    have hD:D ≤ δ^(-ε0) := by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact (hJ1 j (by omega)).le
    have hEx:ε0+ε+γ*ε ≤ 2*ε0 := by
      have HH := mul_le_mul_of_nonneg_right hγ1 hε.le
      unfold ε at HH ⊢
      linarith only [HH,hε0]
    calc
      _ ≤ δ^(-ε)*(D*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg hδ.le _)
      _ ≤ δ^(-ε)*(δ^(-ε0)*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hδ.le _)
      _=δ^(-(ε0+ε+γ*ε)) := by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hEx])
  have hR := H j (by omega) A P hA hPn hAg hPg hAbox hPbox hAc (uniformFiniteWeight A) v
    (fun i _=>uniformFiniteWeight_nonneg A i) hV (uniformFiniteWeight_sum A hA) hVm hVspread
  exact hR.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0])) (finiteL2_nonneg _ _))
end
end R339.CSWZ

end

/-! ## R339.CSWZFiniteRelationEnergy -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 5000000

lemma weighted_fiber_factor {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→ℝ):
    ∑i∈S,w i*g (f i)=∑x∈S.image f,pushWeight S w f x*g x := by
  rw [←Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image f) (fun i hi=>Finset.mem_image_of_mem _ hi) (fun i=>w i*g (f i))]
  apply Finset.sum_congr rfl
  intro x hx
  unfold pushWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- Exact transport of a weighted relation through an
arbitrary finite many-to-one map. All weights are actually
summed over fibers rather than counted by abstract labels. -/
theorem finite_relation_transport {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(R:J→J→Prop):
    (∑i∈S,∑j∈S,if R (f i) (f j) then w i*w j else 0) =
      (∑x∈S.image f,∑y∈S.image f,if R x y then pushWeight S w f x*pushWeight S w f y else 0) := by
  calc
    _=∑i∈S,w i*(∑j∈S,w j*(if R (f i) (f j) then (1:ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all
    _=∑i∈S,w i*(∑y∈S.image f,pushWeight S w f y*(if R (f i) y then (1:ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weighted_fiber_factor S w f (fun y=>if R (f i) y then (1:ℝ) else 0)]
    _=∑x∈S.image f,pushWeight S w f x*(∑y∈S.image f,pushWeight S w f y*(if R x y then (1:ℝ) else 0)) := weighted_fiber_factor S w f (fun x=>∑y∈S.image f,pushWeight S w f y*(if R x y then (1:ℝ) else 0))
    _=_ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      split <;> simp_all

lemma unit_relation_card {I:Type*}(S:Finset I)(R:I→I→Prop):
    (((S×ˢS).filter fun p=>R p.1 p.2).card:ℝ)=
      ∑i∈S,∑j∈S,if R i j then (1:ℝ) else 0 := by
  rw [show (((S×ˢS).filter fun p=>R p.1 p.2).card:ℝ)=∑_∈(S×ˢS).filter (fun p=>R p.1 p.2),(1:ℝ) by simp]
  rw [Finset.sum_filter,Finset.sum_product]

lemma weighted_relation_degree_bound {I:Type*}(S:Finset I)(w:I→ℝ)(R:I→I→Prop)(D:ℝ)
    (hSym:∀x y,R x y ↔ R y x)
    (hDegree:∀x∈S,((S.filter fun y=>R x y).card:ℝ) ≤ D):
    (∑x∈S,∑y∈S,if R x y then w x*w y else 0) ≤ D*∑x∈S,(w x)^2 := by
  have hPair:∀x y,2*(if R x y then w x*w y else 0) ≤ 
      (if R x y then (w x)^2 else 0)+(if R x y then (w y)^2 else 0) := by
    intro x y
    by_cases h:R x y
    · simp only [if_pos h]
      nlinarith [sq_nonneg (w x-w y)]
    · simp [h]
  have hFirst:(∑x∈S,∑y∈S,if R x y then (w x)^2 else 0) ≤ D*∑x∈S,(w x)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hDegree x hx) (sq_nonneg _)
  have hSec:(∑x∈S,∑y∈S,if R x y then (w y)^2 else 0)=
      ∑x∈S,∑y∈S,if R x y then (w x)^2 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hSym y x]
  have HB := Finset.sum_le_sum (s := S) (fun x _=>Finset.sum_le_sum (s := S) fun y _=>hPair x y)
  simp_rw [←Finset.mul_sum,Finset.sum_add_distrib] at HB
  rw [hSec] at HB
  linarith
end
end R339.CSWZ

end

/-! ## R339.CSWZDirectionEnergy -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma finite_grid_neighbor_degree {d:ℕ}{δ:ℝ}(hδ:0 < δ)(Z:Finset (Param d))(hZ:GridPoints δ Z)
    (J:ℕ)(z:Param d):
    (Z.filter fun y=>dist y z ≤ (J:ℝ)*δ).card ≤ (2*J+3)^d := by
  let Q := Z.filter fun y=>dist y z ≤ (J:ℝ)*δ
  have hQg := gridPoint_subset hZ (Finset.filter_subset _ _ : Q⊆Z)
  have hSub:Q.image (gridIndex δ)⊆gridNeighbors ((J:ℤ)+1) (gridIndex δ z) := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact gridNeighbors_mem (gridIndex_near hδ y z J (Finset.mem_filter.mp hy).2)
  have hC := Finset.card_le_card hSub
  change projectionCoverCount δ Q ≤ _ at hC
  rw [gridPoint_card hδ hQg,gridNeighbors_card (by positivity:0 ≤ (J:ℤ)+1)] at hC
  have he:(2*((J:ℤ)+1)+1).toNat=2*J+3 := by omega
  rwa [he] at hC

lemma grid_sum_closed {d:ℕ}{δ:ℝ}{P Q:Finset (Param d)}
    (hP:GridPoints δ P)(hQ:GridPoints δ Q):GridPoints δ (P+Q) := by
  intro x hx
  obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨u,rfl⟩ := hP p hp
  obtain ⟨v,rfl⟩ := hQ q hq
  exact ⟨u+v,gridCenter_add _ _ _⟩

lemma sumMap_image_eq {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)(f:I→G):
    (A×ˢF).image (fun p=>p.1+f p.2)=A+F.image f := by
  ext z
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨p.1,(Finset.mem_product.mp hp).1,f p.2,Finset.mem_image.mpr ⟨p.2,(Finset.mem_product.mp hp).2,rfl⟩,rfl⟩
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨(a,i),Finset.mem_product.mpr ⟨ha,hi⟩,rfl⟩

lemma sumMap_count {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)(f:I→G)(z:G):
    pushWeight (A×ˢF) (fun _=>1) (fun p=>p.1+f p.2) z=
      ∑i∈F,if z-f i∈A then (1:ℝ) else 0 := by
  unfold pushWeight
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [←eq_sub_iff_add_eq]
  rw [Finset.sum_ite_eq']

lemma normalized_sumMap_conv {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)
    (f:I→G)(z:G):
    finiteConv A (F.image f) (uniformFiniteWeight A) (pushWeight F (uniformFiniteWeight F) f) z =
      pushWeight (A×ˢF) (fun _=>1) (fun p=>p.1+f p.2) z*((A.card:ℝ)⁻¹*(F.card:ℝ)⁻¹) := by
  rw [sumMap_count]
  have hW := weighted_fiber_factor F (fun _=>1) f (fun b=>if z-b∈A then (1:ℝ) else 0)
  simp only [one_mul] at hW
  have hDE:(fun x y:G=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq G):=Subsingleton.elim _ _
  rw [hDE] at hW
  rw [hW,Finset.sum_mul]
  unfold finiteConv
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h:z-b∈A
  · rw [if_pos h,if_pos h]
    unfold uniformFiniteWeight pushWeight
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  · simp [h]

lemma uniform_l2_square {I:Type*}(A:Finset I)(hA:A.Nonempty):
    (finiteL2 A (uniformFiniteWeight A))^2=(A.card:ℝ)⁻¹ := by
  rw [finiteL2_sq]
  unfold finiteL2Square uniformFiniteWeight
  rw [Finset.sum_const,nsmul_eq_mul]
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  field_simp [hA'.ne'] <;> ring

/-- Exact weighted multiplicity identity specialized to
actual finite point sums. The hybrid coincidence count
is not replaced by an unweighted support size. -/
lemma sumMap_count_energy {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)
    (hA:A.Nonempty)(hF:F.Nonempty)(f:I→G):
    ∑z∈A+F.image f,(pushWeight (A×ˢF) (fun _=>1) (fun p=>p.1+f p.2) z)^2 =
      ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image f)
        (finiteConv A (F.image f) (uniformFiniteWeight A) (pushWeight F (uniformFiniteWeight F) f)))^2 := by
  rw [finiteL2_sq]
  unfold finiteL2Square
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [normalized_sumMap_conv]
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  field_simp [hA'.ne',hF'.ne']

def indexedDirectionEnergy {k m:ℕ}(B N C:ℕ)(A:Finset (Param k))(F:Finset (Fin (k*m)→ℕ))(b:Param m):ℕ := 
  (((A×ˢF)×ˢ(A×ˢF)).filter fun p=>
    dist (p.1.1+slopeApply (directionCenter B N p.1.2) b)
      (p.2.1+slopeApply (directionCenter B N p.2.2) b) ≤ (C:ℝ)*baseScale B N).card

/-- Genuine indexed approximate energy from actual
flattening. Each original pair coincidence maps to a
bounded-degree relation among actual snapped sums. Exact
multiplicities and symmetric finite energy give the bound. -/
theorem indexed_energy_by_convolution {k m B N:ℕ}(C:ℕ)(A:Finset (Param k))(F:Finset (Fin (k*m)→ℕ))
    (b:Param m)(hA:A.Nonempty)(hF:F.Nonempty)(hAg:GridPoints (baseScale B N) A):
    (indexedDirectionEnergy B N C A F b:ℝ) ≤ 
      ((2*C+7:ℕ):ℝ)^k * ((A.card:ℝ)*(F.card:ℝ))^2 *
        (finiteL2 (A+F.image (directionOutput B N b))
          (finiteConv A (F.image (directionOutput B N b)) (uniformFiniteWeight A)
            (pushWeight F (uniformFiniteWeight F) (directionOutput B N b))))^2 := by
  let δ := baseScale B N
  let S := A×ˢF
  let f := fun p:Param k×(Fin (k*m)→ℕ)=>p.1+directionOutput B N b p.2
  let Z := A+F.image (directionOutput B N b)
  let R := fun x y:Param k=>dist x y ≤ ((C+2:ℕ):ℝ)*δ
  let Raw := fun p:Param k×(Fin (k*m)→ℕ)=>p.1+slopeApply (directionCenter B N p.2) b
  have hRaw:∀p,dist (f p) (Raw p) ≤ δ := by
    intro p
    unfold f Raw directionOutput
    rw [dist_add_left,dist_comm]
    exact snap_dist (baseScale_pos _ _) _
  have hSub:(S×ˢS).filter (fun p=>dist (Raw p.1) (Raw p.2) ≤ (C:ℝ)*δ)⊆
      (S×ˢS).filter (fun p=>R (f p.1) (f p.2)) := by
    intro p hp
    obtain ⟨hp,hD⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    unfold R
    have H1 := dist_triangle (f p.1) (Raw p.1) (f p.2)
    have H2 := dist_triangle (Raw p.1) (Raw p.2) (f p.2)
    rw [dist_comm (Raw p.2)] at H2
    push_cast
    linarith only [H1,H2,hRaw p.1,hRaw p.2,hD]
  have hSym:∀x y,R x y↔R y x := fun x y=>by unfold R;rw [dist_comm]
  have hZ:GridPoints δ Z := grid_sum_closed hAg (directionOutput_grid b F)
  have hDeg:∀z∈Z,((Z.filter fun y=>R z y).card:ℝ) ≤ ((2*C+7:ℕ):ℝ)^k := by
    intro z hz
    have H := finite_grid_neighbor_degree (baseScale_pos B N) Z hZ (C+2) z
    rw [show 2*(C+2)+3=2*C+7 by ring] at H
    unfold R
    simp_rw [dist_comm z]
    exact_mod_cast H
  have hCard := Finset.card_le_card hSub
  change indexedDirectionEnergy B N C A F b ≤ _ at hCard
  have HC: (indexedDirectionEnergy B N C A F b:ℝ) ≤ (((S×ˢS).filter fun p=>R (f p.1) (f p.2)).card:ℝ) := by exact_mod_cast hCard
  rw [show (((S×ˢS).filter fun p=>R (f p.1) (f p.2)).card:ℝ)=
    ∑_∈(S×ˢS).filter (fun p=>R (f p.1) (f p.2)),(1:ℝ) by simp,Finset.sum_filter,Finset.sum_product] at HC
  have H := finite_relation_transport S (fun _=>1) f R
  simp only [mul_one] at H
  have hDE:(fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
  rw [hDE] at H
  rw [H] at HC
  have hfEq:S.image f=Z := sumMap_image_eq A F (directionOutput B N b)
  rw [hfEq] at HC
  have HBound := weighted_relation_degree_bound Z (pushWeight S (fun _=>1) f) R _ hSym hDeg
  have hEq:(∑z∈Z,(pushWeight S (fun _=>1) f z)^2)=
    ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image (directionOutput B N b))
      (finiteConv A (F.image (directionOutput B N b)) (uniformFiniteWeight A)
        (pushWeight F (uniformFiniteWeight F) (directionOutput B N b))))^2 := 
      sumMap_count_energy A F hA hF (directionOutput B N b)
  rw [hEq] at HBound
  exact HC.trans (HBound.trans_eq (by ring))

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Actual indexed hybrid energy consequence (source
Theorem 3.2, (3.3)) in the R339 slope chart, with explicit
dimension-only constant depending on integer fudge C. -/
theorem actual_matrix_flattening_energy {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀B N:ℕ,J ≤ B*N→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (baseScale B N) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (baseScale B N)^(-α)→
      ∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
      LiteralSpread B N F γ ((baseScale B N)^(-ε))→
      ∀b:Param m,(∀i,|b i| ≤ 2)→(baseScale B N)^ε ≤ euclideanDist b 0→∀C:ℕ,
      (indexedDirectionEnergy B N C A F b:ℝ) ≤ 
        ((2*C+7:ℕ):ℝ)^k*(baseScale B N)^(2*ε)*(A.card:ℝ)*(F.card:ℝ)^2 := by
  obtain ⟨ε,hε,J,H⟩ := actual_matrix_flattening hd hk hm frame α γ hα hαk hγ hγ1
  refine ⟨ε,hε,J,?_⟩
  intro B N hj A hA hAg hAb hAc F hF hFC hSpread b hb hbn C
  let δ := baseScale B N
  let P := F.image (directionOutput B N b)
  let u := uniformFiniteWeight A
  let v := pushWeight F (uniformFiniteWeight F) (directionOutput B N b)
  have hFlat := H B N hj A hA hAg hAb hAc F hF hFC hSpread b hb hbn
  change finiteL2 (A+P) (finiteConv A P u v) < δ^ε*finiteL2 A u at hFlat
  have hSq: (finiteL2 (A+P) (finiteConv A P u v))^2 ≤ δ^(2*ε)*(A.card:ℝ)⁻¹ := by
    have H' := (pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat.le 2)
    rw [mul_pow,←Real.rpow_mul_natCast (baseScale_pos B N).le] at H'
    norm_num only [Nat.cast_ofNat] at H'
    rwa [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at H' 
  have Hbound := indexed_energy_by_convolution C A F b hA hF hAg
  change (indexedDirectionEnergy B N C A F b:ℝ) ≤ ((2*C+7:ℕ):ℝ)^k*((A.card:ℝ)*(F.card:ℝ))^2*
    (finiteL2 (A+P) (finiteConv A P u v))^2 at Hbound
  refine Hbound.trans ((mul_le_mul_of_nonneg_left hSq (by positivity)).trans_eq ?_)
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  field_simp [hA'.ne'] <;> ring
end
end R339.CSWZ

end

/-! ## R339.CSWZABCFirstMoment -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def firstMomentCollision {k m:ℕ}(B N C:ℕ)(A:Finset (Param k))(F:Finset (Fin (k*m)→ℕ))(b:Param m):ℝ := 
  ∑p∈A×ˢ F,∑a∈A,if dist (p.1+directionOutput B N b p.2) a ≤ (C:ℝ)*baseScale B N then 1 else 0

lemma near_degree_sum {k:ℕ}{δ:ℝ}(hδ:0 < δ)(A Z:Finset (Param k))(hZ:GridPoints δ Z)(C:ℕ):
    (∑z∈Z,((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ))  ≤  ((2*C+3:ℕ):ℝ)^k*A.card := by
  calc
    _=∑z∈Z,∑a∈A,if dist z a ≤ (C:ℝ)*δ then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [show ((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ)=∑_∈A.filter (fun a=>dist z a ≤ (C:ℝ)*δ),(1:ℝ) by simp]
      rw [Finset.sum_filter]
    _=∑a∈A,∑z∈Z,if dist z a ≤ (C:ℝ)*δ then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑a∈A,((2*C+3:ℕ):ℝ)^k := by
      apply Finset.sum_le_sum
      intro a ha
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast finite_grid_neighbor_degree hδ Z hZ C a
    _=_ := by simp;ring

lemma near_degree_sq_sum {k:ℕ}{δ:ℝ}(hδ:0 < δ)(A Z:Finset (Param k))(hA:GridPoints δ A)(hZ:GridPoints δ Z)(C:ℕ):
    (∑z∈Z,((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ)^2) ≤ 
       (((2*C+3:ℕ):ℝ)^k)^2*A.card := by
  let D:ℝ := ((2*C+3:ℕ):ℝ)^k
  let g := fun z:Param k=>((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ)
  have hD:0 ≤ D := by unfold D;positivity
  have hg:∀z,0 ≤ g z := fun _=>Nat.cast_nonneg _
  have hCap:∀z,g z ≤ D := by
    intro z
    unfold g D
    simp_rw [dist_comm z]
    exact_mod_cast finite_grid_neighbor_degree hδ A hA C z
  have H := near_degree_sum hδ A Z hZ C
  change ∑z∈Z,(g z)^2 ≤ D^2*A.card
  calc
    _ ≤ ∑z∈Z,D*g z := Finset.sum_le_sum fun z hz=>by nlinarith [mul_le_mul_of_nonneg_right (hCap z) (hg z)]
    _=D*(∑z∈Z,g z) := by rw [Finset.mul_sum]
    _ ≤ D*(D*A.card) := mul_le_mul_of_nonneg_left H hD
    _=_ := by ring

/-- The direction-averaged first moment is bounded by a
true convolution L² norm and the actual lattice neighbor
degree. This avoids any presumed small-doubling
conclusion or dependence on the chosen restricted sums. -/
theorem firstMoment_l2_bound {k m B N:ℕ}(C:ℕ)(A:Finset (Param k))(F:Finset (Fin (k*m)→ℕ))(b:Param m)
    (hA:A.Nonempty)(hF:F.Nonempty)(hAg:GridPoints (baseScale B N) A)(ε:ℝ)
    (hFlat:finiteL2 (A+F.image (directionOutput B N b))
      (finiteConv A (F.image (directionOutput B N b)) (uniformFiniteWeight A)
        (pushWeight F (uniformFiniteWeight F) (directionOutput B N b))) ≤ 
      (baseScale B N)^ε*finiteL2 A (uniformFiniteWeight A)):
    firstMomentCollision B N C A F b ≤ ((2*C+3:ℕ):ℝ)^k*(baseScale B N)^ε*(A.card:ℝ)*F.card := by
  let δ := baseScale B N
  let S := A×ˢF
  let f := fun p:Param k×(Fin (k*m)→ℕ)=>p.1+directionOutput B N b p.2
  let Z := A+F.image (directionOutput B N b)
  let w := pushWeight S (fun _=>1) f
  let g := fun z:Param k=>((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ)
  let D:ℝ := ((2*C+3:ℕ):ℝ)^k
  have hZ:GridPoints δ Z := grid_sum_closed hAg (directionOutput_grid b F)
  have hδ:0 < δ := baseScale_pos _ _
  have hD:0 ≤ D := by unfold D;positivity
  have hF' :0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  have hA' :0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hEq:S.image f=Z := sumMap_image_eq A F (directionOutput B N b)
  have hID:firstMomentCollision B N C A F b=∑z∈Z,w z*g z := by
    unfold firstMomentCollision
    change (∑p∈S,∑a∈A,if dist (f p) a ≤ (C:ℝ)*δ then (1:ℝ) else 0)=_
    calc
      _=∑p∈S,g (f p) := by
        apply Finset.sum_congr rfl
        intro p hp
        unfold g
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      _=∑z∈S.image f,w z*g z := by
        have hDE : (fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
        have H:=weighted_fiber_factor S (fun _=>1) f g
        rw [hDE] at H
        simpa [w] using H
      _=_ := by rw [hEq]
  have hG:∑z∈Z,(g z)^2 ≤ D^2*A.card := near_degree_sq_sum hδ A Z hAg hZ C
  have hwEq:∑z∈Z,(w z)^2=
      ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image (directionOutput B N b))
        (finiteConv A (F.image (directionOutput B N b)) (uniformFiniteWeight A)
          (pushWeight F (uniformFiniteWeight F) (directionOutput B N b))))^2 := 
          sumMap_count_energy A F hA hF (directionOutput B N b)
  have hSq := pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat 2
  rw [mul_pow,←Real.rpow_mul_natCast hδ.le] at hSq
  norm_num only [Nat.cast_ofNat] at hSq
  rw [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at hSq
  have hwB:∑z∈Z,(w z)^2 ≤ δ^(2*ε)*(A.card:ℝ)*(F.card:ℝ)^2 := by
    rw [hwEq]
    refine (mul_le_mul_of_nonneg_left hSq (sq_nonneg _)).trans_eq ?_
    field_simp [hA'.ne'] <;> ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Z w g
  have hT:(∑z∈Z,w z*g z)^2 ≤ (δ^(2*ε)*(A.card:ℝ)*(F.card:ℝ)^2)*(D^2*(A.card:ℝ)) := 
    hCS.trans (mul_le_mul hwB hG (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity))
  have he:δ^(2*ε)=(δ^ε)^2 := by rw [←Real.rpow_mul_natCast hδ.le];congr 1; push_cast;ring
  rw [he] at hT
  have hN:0 ≤ ∑z∈Z,w z*g z := Finset.sum_nonneg fun z hz=>mul_nonneg (pushWeight_nonneg S (fun _=>1) f (by simp) z) (Nat.cast_nonneg _)
  rw [hID]
  apply (sq_le_sq₀ hN (by positivity)).mp
  exact hT.trans_eq (by ring)

lemma firstMoment_trivial {k m B N:ℕ}(C:ℕ)(A:Finset (Param k))(F:Finset (Fin (k*m)→ℕ))(b:Param m)
    (hAg:GridPoints (baseScale B N) A):
    firstMomentCollision B N C A F b ≤ ((2*C+3:ℕ):ℝ)^k*(A.card:ℝ)*F.card := by
  unfold firstMomentCollision
  calc
    _ ≤ ∑p∈A×ˢF,((2*C+3:ℕ):ℝ)^k := by
      apply Finset.sum_le_sum
      intro p hp
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      simp_rw [dist_comm (p.1+directionOutput B N b p.2)]
      exact_mod_cast finite_grid_neighbor_degree (baseScale_pos B N) A hAg C (p.1+directionOutput B N b p.2)
    _=_ := by simp [Finset.card_product];ring
end
end R339.CSWZ

end

/-! ## R339.CSWZIndexedFirstMoment -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def indexedFirstMomentCollision {I:Type*}{k m:ℕ}(j C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(b:Param m):ℝ := 
  ∑p∈A×ˢ F,∑a∈A,if dist (p.1+indexedOutput (dyScale j) center b p.2) a ≤ (C:ℝ)*dyScale j then 1 else 0

theorem indexed_firstMoment_l2_bound {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(b:Param m)
    (hA:A.Nonempty)(hF:F.Nonempty)(hAg:GridPoints (dyScale j) A)(ε:ℝ)
    (hFlat:finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
      (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
        (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b))) ≤ 
      (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A)):
    indexedFirstMomentCollision j C center A F b ≤ ((2*C+3:ℕ):ℝ)^k*(dyScale j)^ε*(A.card:ℝ)*F.card := by
  let δ := dyScale j
  let S := A×ˢF
  let f := fun p:Param k×I=>p.1+indexedOutput (dyScale j) center b p.2
  let Z := A+F.image (indexedOutput (dyScale j) center b)
  let w := pushWeight S (fun _=>1) f
  let g := fun z:Param k=>((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ)
  let D:ℝ := ((2*C+3:ℕ):ℝ)^k
  have hZ:GridPoints δ Z := grid_sum_closed hAg (indexedOutput_grid (dyScale j) center b F)
  have hδ:0 < δ := dyScale_pos _
  have hD:0 ≤ D := by unfold D;positivity
  have hF' :0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  have hA' :0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hEq:S.image f=Z := sumMap_image_eq A F (indexedOutput (dyScale j) center b)
  have hID:indexedFirstMomentCollision j C center A F b=∑z∈Z,w z*g z := by
    unfold indexedFirstMomentCollision
    change (∑p∈S,∑a∈A,if dist (f p) a ≤ (C:ℝ)*δ then (1:ℝ) else 0)=_
    calc
      _=∑p∈S,g (f p) := by
        apply Finset.sum_congr rfl
        intro p hp
        unfold g
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      _=∑z∈S.image f,w z*g z := by
        have hDE : (fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
        have H:=weighted_fiber_factor S (fun _=>1) f g
        rw [hDE] at H
        simpa [w] using H
      _=_ := by rw [hEq]
  have hG:∑z∈Z,(g z)^2 ≤ D^2*A.card := near_degree_sq_sum hδ A Z hAg hZ C
  have hwEq:∑z∈Z,(w z)^2=
      ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
        (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
          (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b))))^2 := 
          sumMap_count_energy A F hA hF (indexedOutput (dyScale j) center b)
  have hSq := pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat 2
  rw [mul_pow,←Real.rpow_mul_natCast hδ.le] at hSq
  norm_num only [Nat.cast_ofNat] at hSq
  rw [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at hSq
  have hwB:∑z∈Z,(w z)^2 ≤ δ^(2*ε)*(A.card:ℝ)*(F.card:ℝ)^2 := by
    rw [hwEq]
    refine (mul_le_mul_of_nonneg_left hSq (sq_nonneg _)).trans_eq ?_
    field_simp [hA'.ne'] <;> ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Z w g
  have hT:(∑z∈Z,w z*g z)^2 ≤ (δ^(2*ε)*(A.card:ℝ)*(F.card:ℝ)^2)*(D^2*(A.card:ℝ)) := 
    hCS.trans (mul_le_mul hwB hG (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity))
  have he:δ^(2*ε)=(δ^ε)^2 := by rw [←Real.rpow_mul_natCast hδ.le];congr 1; push_cast;ring
  rw [he] at hT
  have hN:0 ≤ ∑z∈Z,w z*g z := Finset.sum_nonneg fun z hz=>mul_nonneg (pushWeight_nonneg S (fun _=>1) f (by simp) z) (Nat.cast_nonneg _)
  rw [hID]
  apply (sq_le_sq₀ hN (by positivity)).mp
  exact hT.trans_eq (by ring)

lemma indexed_firstMoment_trivial {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(b:Param m)
    (hAg:GridPoints (dyScale j) A):
    indexedFirstMomentCollision j C center A F b ≤ ((2*C+3:ℕ):ℝ)^k*(A.card:ℝ)*F.card := by
  unfold indexedFirstMomentCollision
  calc
    _ ≤ ∑p∈A×ˢF,((2*C+3:ℕ):ℝ)^k := by
      apply Finset.sum_le_sum
      intro p hp
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      simp_rw [dist_comm (p.1+indexedOutput (dyScale j) center b p.2)]
      exact_mod_cast finite_grid_neighbor_degree (dyScale_pos j) A hAg C (p.1+indexedOutput (dyScale j) center b p.2)
    _=_ := by simp [Finset.card_product];ring
end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedIndexedFirstMoment -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma weighted_sumMap_count {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)(ω:I→ℝ)(f:I→G)(z:G):
    pushWeight (A×ˢF) (fun p=>ω p.2) (fun p=>p.1+f p.2) z=
      ∑i∈F,if z-f i∈A then ω i else 0 := by
  unfold pushWeight
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [←eq_sub_iff_add_eq]
  rw [Finset.sum_ite_eq']

lemma weighted_normalized_sumMap_conv {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)(ω:I→ℝ)
    (f:I→G)(z:G):
    finiteConv A (F.image f) (uniformFiniteWeight A) (pushWeight F ω f) z =
      pushWeight (A×ˢF) (fun p=>ω p.2) (fun p=>p.1+f p.2) z*(A.card:ℝ)⁻¹ := by
  rw [weighted_sumMap_count]
  have hW:=weighted_fiber_factor F ω f (fun b=>if z-b∈A then (1:ℝ) else 0)
  simp_rw [mul_ite,mul_one,mul_zero] at hW
  have hDE:(fun x y:G=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq G):=Subsingleton.elim _ _
  rw [hDE] at hW
  -- the finite fiber grouping uses literal original equality
  have H:(∑i∈F,if z-f i∈A then ω i else 0)=
    ∑b∈F.image f,if z-b∈A then pushWeight F ω f b else 0:=by
    convert hW using 1 <;> congr 1
    all_goals try { ext i; by_cases h:z-f i∈A <;> simp [h] }
  rw [H,Finset.sum_mul]
  unfold finiteConv
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h:z-b∈A
  · simp [h,uniformFiniteWeight,mul_comm]
  · simp [h]

lemma weighted_sumMap_energy {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)
    (hA:A.Nonempty)(ω:I→ℝ)(f:I→G):
    ∑z∈A+F.image f,(pushWeight (A×ˢF) (fun p=>ω p.2) (fun p=>p.1+f p.2) z)^2 =
      (A.card:ℝ)^2*(finiteL2 (A+F.image f)
        (finiteConv A (F.image f) (uniformFiniteWeight A) (pushWeight F ω f)))^2 := by
  rw [finiteL2_sq]
  unfold finiteL2Square
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [weighted_normalized_sumMap_conv]
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  field_simp [hA'.ne']

def weightedIndexedFirstMomentCollision {I:Type*}{k m:ℕ}(j C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(ω:I→ℝ)(b:Param m):ℝ := 
  ∑p∈A×ˢ F,∑a∈A,if dist (p.1+indexedOutput (dyScale j) center b p.2) a ≤ (C:ℝ)*dyScale j then ω p.2 else 0

theorem weighted_indexed_firstMoment_l2_bound {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(ω:I→ℝ)(b:Param m)
    (hA:A.Nonempty)(hF:F.Nonempty)(hω:∀i∈F,0≤ω i)(hMass:∑i∈F,ω i=1)(hAg:GridPoints (dyScale j) A)(ε:ℝ)
    (hFlat:finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
      (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
        (pushWeight F ω (indexedOutput (dyScale j) center b))) ≤ 
      (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A)):
    weightedIndexedFirstMomentCollision j C center A F ω b ≤ ((2*C+3:ℕ):ℝ)^k*(dyScale j)^ε*(A.card:ℝ) := by
  let δ := dyScale j
  let S := A×ˢF
  let f := fun p:Param k×I=>p.1+indexedOutput (dyScale j) center b p.2
  let Z := A+F.image (indexedOutput (dyScale j) center b)
  let w := pushWeight S (fun p=>ω p.2) f
  let g := fun z:Param k=>((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ)
  let D:ℝ := ((2*C+3:ℕ):ℝ)^k
  have hZ:GridPoints δ Z := grid_sum_closed hAg (indexedOutput_grid (dyScale j) center b F)
  have hδ:0 < δ := dyScale_pos _
  have hD:0 ≤ D := by unfold D;positivity
  have hF' :0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  have hA' :0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hEq:S.image f=Z := sumMap_image_eq A F (indexedOutput (dyScale j) center b)
  have hID:weightedIndexedFirstMomentCollision j C center A F ω b=∑z∈Z,w z*g z := by
    unfold weightedIndexedFirstMomentCollision
    change (∑p∈S,∑a∈A,if dist (f p) a ≤ (C:ℝ)*δ then ω p.2 else 0)=_
    calc
      _=∑p∈S,ω p.2*g (f p) := by
        apply Finset.sum_congr rfl
        intro p hp
        unfold g
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul];ring
      _=∑z∈S.image f,w z*g z := by
        have hDE : (fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
        have H:=weighted_fiber_factor S (fun p=>ω p.2) f g
        rw [hDE] at H
        simpa [w] using H
      _=_ := by rw [hEq]
  have hG:∑z∈Z,(g z)^2 ≤ D^2*A.card := near_degree_sq_sum hδ A Z hAg hZ C
  have hwEq:∑z∈Z,(w z)^2=
      (A.card:ℝ)^2*(finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
        (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
          (pushWeight F ω (indexedOutput (dyScale j) center b))))^2 := 
          weighted_sumMap_energy A F hA ω (indexedOutput (dyScale j) center b)
  have hSq := pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat 2
  rw [mul_pow,←Real.rpow_mul_natCast hδ.le] at hSq
  norm_num only [Nat.cast_ofNat] at hSq
  rw [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at hSq
  have hwB:∑z∈Z,(w z)^2 ≤ δ^(2*ε)*(A.card:ℝ) := by
    rw [hwEq]
    refine (mul_le_mul_of_nonneg_left hSq (sq_nonneg _)).trans_eq ?_
    field_simp [hA'.ne'] <;> ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Z w g
  have hT:(∑z∈Z,w z*g z)^2 ≤ (δ^(2*ε)*(A.card:ℝ))*(D^2*(A.card:ℝ)) := 
    hCS.trans (mul_le_mul hwB hG (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity))
  have he:δ^(2*ε)=(δ^ε)^2 := by rw [←Real.rpow_mul_natCast hδ.le];congr 1; push_cast;ring
  rw [he] at hT
  have hN:0 ≤ ∑z∈Z,w z*g z := Finset.sum_nonneg fun z hz=>mul_nonneg (pushWeight_nonneg S (fun p=>ω p.2) f (fun p hp=>hω p.2 (Finset.mem_product.mp hp).2) z) (Nat.cast_nonneg _)
  rw [hID]
  apply (sq_le_sq₀ hN (by positivity)).mp
  exact hT.trans_eq (by ring)

lemma weighted_indexed_firstMoment_trivial {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(ω:I→ℝ)(b:Param m)
    (hω:∀i∈F,0 ≤ ω i)(hMass:∑i∈F,ω i=1)(hAg:GridPoints (dyScale j) A):
    weightedIndexedFirstMomentCollision j C center A F ω b ≤ ((2*C+3:ℕ):ℝ)^k*(A.card:ℝ) := by
  unfold weightedIndexedFirstMomentCollision
  calc
    _ ≤ ∑p∈A×ˢF,ω p.2*((2*C+3:ℕ):ℝ)^k := by
      apply Finset.sum_le_sum
      intro p hp
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      simp_rw [dist_comm (p.1+indexedOutput (dyScale j) center b p.2)]
      have H:((A.filter fun a=>dist a (p.1+indexedOutput (dyScale j) center b p.2) ≤ (C:ℝ)*dyScale j).card:ℝ)≤((2*C+3:ℕ):ℝ)^k:=by
        exact_mod_cast finite_grid_neighbor_degree (dyScale_pos j) A hAg C (p.1+indexedOutput (dyScale j) center b p.2)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left H (hω p.2 (Finset.mem_product.mp hp).2)
    _=_ := by
      rw [Finset.sum_product]
      simp only [Prod.snd]
      calc
        _=∑_a∈A,(∑i∈F,ω i)*((2*C+3:ℕ):ℝ)^k:=by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_mul]
        _=_:=by simp [hMass];ring
end
end R339.CSWZ

end

/-! ## R339.CSWZABCCollision -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def collisionSum {I J:Type*}(S:Finset I)(f:I→J):ℝ := ∑i∈S,∑j∈S,if f i=f j then 1 else 0

lemma collisionSum_mono {I J:Type*}{P Q:Finset I}(h:P⊆Q)(f:I→J):
    collisionSum P f ≤ collisionSum Q f := by
  unfold collisionSum
  refine (Finset.sum_le_sum (s := P) (fun i hi=>Finset.sum_le_sum_of_subset_of_nonneg h
    (fun j hj hnj=>by split <;> norm_num))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i hi hni=>Finset.sum_nonneg fun j hj=>by split <;> norm_num))

/-- Exact fiber Cauchy--Schwarz for an arbitrary finite
selected subfamily. No regularity of the chosen G is
required for the collision lower bound. -/
theorem collisionSum_card_bound {I J:Type*}(P:Finset I)(f:I→J):
    (P.card:ℝ)^2 ≤ (P.image f).card*collisionSum P f := by
  let Z := P.image f
  let w := pushWeight P (fun _=>1) f
  have hW:∑z∈Z,w z=P.card := by
    have H := pushWeight_sum P (fun _=>(1:ℝ)) f
    simpa [Z,w] using H
  have hCol:collisionSum P f=∑z∈Z,(w z)^2 := by
    unfold collisionSum
    have H := finite_relation_transport P (fun _=>1) f (fun x y=>x=y)
    simp only [one_mul] at H
    rw [H]
    apply Finset.sum_congr rfl
    intro x hx
    have hEq:∑y∈Z,(if x=y then w x*w y else 0)=w x*w x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y hy hn;simp [Ne.symm hn]
      · exact fun H=>(H hx).elim
    change (∑y∈Z,if x=y then w x*w y else 0)=(w x)^2
    rw [hEq,pow_two]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Z w (fun _=>(1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hCS
  rw [hW,←hCol] at hCS
  simpa [Z,mul_comm] using hCS

lemma slopeApply_sub_vec {k m:ℕ}(θ:Param (k*m))(b c:Param m):
    slopeApply θ (b-c)=slopeApply θ b-slopeApply θ c := by
  funext i
  unfold slopeApply
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

lemma same_gridIndex_dist {d:ℕ}{δ:ℝ}(hδ:0 < δ){x y:Param d}(he:gridIndex δ x=gridIndex δ y):
    dist x y ≤ 2*δ := by
  let z := snap δ x
  have hz:snap δ y=z := by unfold z snap;rw [he]
  have h1:dist x z ≤ δ := snap_dist hδ x
  have h2:dist y z ≤ δ := by rw [←hz];exact snap_dist hδ y
  have H := dist_triangle x z y
  rw [dist_comm z] at H
  linarith

lemma real_collision_snap_difference {k m B N:ℕ}(g:Fin (k*m)→ℕ)(a a':Param k)(b b':Param m)
    (H:gridIndex (baseScale B N) (a+slopeApply (directionCenter B N g) b)=
      gridIndex (baseScale B N) (a'+slopeApply (directionCenter B N g) b')):
    dist (a+directionOutput B N (b-b') g) a' ≤ 3*baseScale B N := by
  let θ := directionCenter B N g
  let δ := baseScale B N
  have hD := same_gridIndex_dist (baseScale_pos B N) H
  have hD':dist (a+slopeApply θ (b-b')) a' ≤ 2*δ := by
    change dist (a+slopeApply θ b) (a'+slopeApply θ b') ≤ 2*δ at hD
    rw [dist_eq_norm, slopeApply_sub_vec, show a+(slopeApply θ b-slopeApply θ b')-a'=
      (a+slopeApply θ b)-(a'+slopeApply θ b') by abel,←dist_eq_norm]
    exact hD
  have hSnap:dist (a+directionOutput B N (b-b') g) (a+slopeApply θ (b-b')) ≤ δ := by
    rw [dist_add_left]
    unfold directionOutput θ
    rw [dist_comm]
    exact snap_dist (baseScale_pos B N) _
  have H2 := dist_triangle (a+directionOutput B N (b-b') g) (a+slopeApply θ (b-b')) a'
  linarith only [H2,hSnap,hD']

def directionSumCode {k m:ℕ}(B N:ℕ)(g:Fin (k*m)→ℕ)(p:Param k×Param m):Lattice k := 
  gridIndex (baseScale B N) (p.1+slopeApply (directionCenter B N g) p.2)

def fullDirectionCollisions {k m:ℕ}(B N:ℕ)(A:Finset (Param k))(T:Finset (Param m))(g:Fin (k*m)→ℕ):ℝ := 
  collisionSum (A×ˢT) (directionSumCode B N g)

lemma ABC_sum_reorder {I J K:Type*}(A:Finset I)(T:Finset J)(F:Finset K)
    (h:K→I→J→I→J→ℝ):
    ∑g∈F,∑p∈A×ˢT,∑p'∈A×ˢT,h g p.1 p.2 p'.1 p'.2=
      ∑b∈T,∑b'∈T,∑p∈A×ˢF,∑a'∈A,h p.2 p.1 b a' b' := by
  simp_rw [Finset.sum_product]
  calc
    _=∑g∈F,∑b∈T,∑a∈A,∑a'∈A,∑b'∈T,h g a b a' b' := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_comm]
    _=∑b∈T,∑g∈F,∑a∈A,∑a'∈A,∑b'∈T,h g a b a' b' := Finset.sum_comm
    _=∑b∈T,∑g∈F,∑a∈A,∑b'∈T,∑a'∈A,h g a b a' b' := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro g hg
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _=∑b∈T,∑g∈F,∑b'∈T,∑a∈A,∑a'∈A,h g a b a' b' := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_comm]
    _=∑b∈T,∑b'∈T,∑g∈F,∑a∈A,∑a'∈A,h g a b a' b' := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]
    _=_ := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro b' hb'
      rw [Finset.sum_comm]

/-- Exact finite reordering and pointwise actual rounding
bound, linking every equal-cell original sum collision
with a one-difference first-moment collision. -/
theorem ABC_total_collision_upper {k m B N:ℕ}(A:Finset (Param k))(T:Finset (Param m))(F:Finset (Fin (k*m)→ℕ)):
    ∑g∈F,fullDirectionCollisions B N A T g ≤ 
      ∑b∈T,∑b'∈T,firstMomentCollision B N 3 A F (b-b') := by
  unfold fullDirectionCollisions
  let h := fun (g:Fin (k*m)→ℕ)(a:Param k)(b:Param m)(a':Param k)(b':Param m)=>
    if directionSumCode B N g (a,b)=directionSumCode B N g (a',b') then (1:ℝ) else 0
  have hEq:(∑g∈F,∑p∈A×ˢT,∑p'∈A×ˢT,h g p.1 p.2 p'.1 p'.2)=
    ∑g∈F,collisionSum (A×ˢT) (directionSumCode B N g):=by
    unfold collisionSum
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro p' hp'
    by_cases H:directionSumCode B N g p=directionSumCode B N g p'
    · simp [h,H]
    · simp [h,H]
  rw [←hEq]
  rw [ABC_sum_reorder A T F h]
  apply Finset.sum_le_sum
  intro b hb
  apply Finset.sum_le_sum
  intro b' hb'
  unfold firstMomentCollision
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a' ha'
  unfold h
  by_cases H:directionSumCode B N p.2 (p.1,b)=directionSumCode B N p.2 (a',b')
  · rw [if_pos H,if_pos]
    exact_mod_cast real_collision_snap_difference p.2 p.1 a' b b' H
  · rw [if_neg H]
    split <;> norm_num

lemma bad_restricted_direction_collision {k m B N:ℕ}(g:Fin (k*m)→ℕ)(A:Finset (Param k))(T:Finset (Param m))
    (hA:A.Nonempty)(hT:T.Nonempty)(χ:ℝ)
    (G:Finset (Param k×Param m))(hG:G⊆A×ˢT)
    (hLarge:(baseScale B N)^χ*(A.card:ℝ)*T.card ≤ G.card)
    (hSmall:(G.image (directionSumCode B N g)).card  <  (baseScale B N)^(-χ)*(A.card:ℝ)):
    (baseScale B N)^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ fullDirectionCollisions B N A T g := by
  let δ := baseScale B N
  have hδ:0 < δ := baseScale_pos _ _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hCol:0 ≤ collisionSum G (directionSumCode B N g) := by unfold collisionSum;positivity
  have hCS := collisionSum_card_bound G (directionSumCode B N g)
  have hDE:(fun x y:Lattice k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Lattice k)):=Subsingleton.elim _ _
  rw [hDE] at hCS
  have hC:collisionSum G (directionSumCode B N g) ≤ fullDirectionCollisions B N A T g := collisionSum_mono hG _
  have hF:0 ≤ fullDirectionCollisions B N A T g := hCol.trans hC
  have H: (δ^χ*(A.card:ℝ)*T.card)^2 ≤ δ^(-χ)*(A.card:ℝ)*fullDirectionCollisions B N A T g := by
    calc
      _ ≤ (G.card:ℝ)^2 := pow_le_pow_left₀ (by positivity) hLarge 2
      _ ≤ _ := hCS
      _ ≤ δ^(-χ)*(A.card:ℝ)*collisionSum G (directionSumCode B N g) := mul_le_mul_of_nonneg_right hSmall.le hCol
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  apply (mul_le_mul_iff_right₀ (mul_pos (Real.rpow_pos_of_pos hδ (-χ)) hA')).mp
  refine le_trans ?_ H
  rw [show δ^(-χ)*(A.card:ℝ)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2)=
    (δ^(-χ)*δ^(3*χ))*((A.card:ℝ)^2*(T.card:ℝ)^2) by ring,←Real.rpow_add hδ]
  rw [show -χ+3*χ=2*χ by ring,←show (δ^χ)^2=δ^(2*χ) by rw [←Real.rpow_mul_natCast hδ.le];congr 1;push_cast;ring]
  ring_nf <;> exact le_rfl
end
end R339.CSWZ

end
