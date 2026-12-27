module

public import R210.ActualTranslateSchwartz
public import R210.ActualEndpointLpSpace
public import R210.ActualUpperComplete
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! ## R210.ActualPolygonHull -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def polygonVertices (N:ℕ) (α:ℝ):Set Plane:=Set.range (fun i:Fin N=>vertex N α (i.val:ℤ))

lemma vertex_periodic {N:ℕ} (hN:0< N) (α:ℝ) (j:ℤ):
    vertex N α j=vertex N α (j%(N:ℤ)):=by
  unfold vertex
  rw [normalAngle_mod hN α j]
  have H:normalAngle N α (j%(N:ℤ))+(j/(N:ℤ):ℤ)*(2*Real.pi)+Real.pi/(N:ℝ)=
      normalAngle N α (j%(N:ℤ))+Real.pi/(N:ℝ)+(j/(N:ℤ):ℤ)*(2*Real.pi):=by ring
  rw [H]
  unfold normal
  simp [Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

lemma vertex_mem_vertices {N:ℕ} (hN:0< N) (α:ℝ) (j:ℤ):vertex N α j∈polygonVertices N α:=by
  let k:=j%(N:ℤ)
  have hn:0<(N:ℤ):=by exact_mod_cast hN
  have hk0:0≤ k:=Int.emod_nonneg _ hn.ne'
  have hk:k<(N:ℤ):=Int.emod_lt_of_pos _ hn
  let i:Fin N:=⟨k.toNat,by exact_mod_cast (Int.toNat_lt (by omega)).mpr hk⟩
  refine ⟨i,?_⟩
  have he:(i.val:ℤ)=k:=Int.toNat_of_nonneg hk0
  change vertex N α (i.val:ℤ)=vertex N α j
  rw [he]
  exact (vertex_periodic hN α j).symm

lemma tac_eq_coord_quarter (θ:ℝ) (ξ:Plane):tac θ ξ=coord (θ+Real.pi/2) ξ:=by
  unfold tac coord
  rw [Real.sin_add,Real.cos_add,Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring

lemma tac_normal (a b:ℝ):tac a (normal b)=Real.sin (b-a):=by
  unfold tac normal
  simp [Real.sin_sub]
  ring

lemma coord_smul_actual (θ c:ℝ) (x:Plane):coord θ (c•x)=c*coord θ x:=by
  unfold coord;simp [PiLp.smul_apply,smul_eq_mul];ring

lemma tac_smul_actual (θ c:ℝ) (x:Plane):tac θ (c•x)=c*tac θ x:=by
  unfold tac;simp [PiLp.smul_apply,smul_eq_mul];ring

lemma vertex_tac_current (N:ℕ) (α:ℝ) (j:ℤ):
    tac (normalAngle N α j) (vertex N α j)=Real.sin (Real.pi/(N:ℝ)):=by
  unfold vertex
  rw [tac_normal]
  congr 1;ring

lemma vertex_tac_previous (N:ℕ) (α:ℝ) (j:ℤ):
    tac (normalAngle N α j) (vertex N α (j-1))= -Real.sin (Real.pi/(N:ℝ)):=by
  rw [vertex_previous,tac_normal,show normalAngle N α j-Real.pi/(N:ℝ)-normalAngle N α j= -(Real.pi/(N:ℝ)) by ring,Real.sin_neg]

lemma coord_tac_ext {θ:ℝ} {x y:Plane} (hc:coord θ x=coord θ y) (ht:tac θ x=tac θ y):x=y:=by
  have HC:coord θ (x-y)=0:=by unfold coord;unfold coord at hc;simp [PiLp.sub_apply];linarith
  have HT:tac θ (x-y)=0:=by unfold tac;unfold tac at ht;simp [PiLp.sub_apply];linarith
  have H:=coord_tac_sq θ (x-y)
  rw [HC,HT] at H
  have h:‖x-y‖=0:=by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h)

/-- Every nonzero ray meets the segment between the two actual adjacent
vertices nearest its direction. In particular no convex-hull equality
is presupposed. -/
theorem ray_vertex_segment {N:ℕ} (hN:3≤ N) (α:ℝ) (x:Plane) (hx:x≠0):
    ∃ q:ℝ,0< q∧q•x∈convexHull ℝ (polygonVertices N α) ∧
      (x∈polygon N α→1≤ q):=by
  let β:=Real.pi/(N:ℝ)
  let a:=apothem N
  let t:=(frequencyComplex x).arg
  obtain ⟨j,hj⟩:=nearest_normal (by omega:0< N) α t
  let θ:=normalAngle N α j
  have hp:0<β:=by unfold β;positivity
  have hp':β< Real.pi/2:=by
    have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0< N)
    unfold β
    rw [div_lt_iff₀ hn]
    nlinarith [show (3:ℝ)≤ N by exact_mod_cast hN,Real.pi_pos]
  have hnear:|θ-t|≤β:=by rwa [abs_sub_comm]
  have hcos:a≤ Real.cos (θ-t):=by
    unfold a apothem
    have H:=Real.strictAntiOn_cos.antitoneOn (show |θ-t|∈Icc 0 Real.pi from ⟨abs_nonneg _,hnear.trans (by linarith [Real.pi_pos])⟩) (show β∈Icc 0 Real.pi from ⟨hp.le,by linarith [Real.pi_pos]⟩) hnear
    rwa [Real.cos_abs] at H
  have hsin:|Real.sin (θ-t)|≤ Real.sin β:=by
    have H:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos,abs_nonneg (θ-t)]) hp'.le hnear
    have he:Real.sin |θ-t|=|Real.sin (θ-t)|:=by
      rcases le_total (θ-t) 0 with h|h
      · rw [abs_of_nonpos h,Real.sin_neg]
        have Hs:0≤ Real.sin (-(θ-t)):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rw [←abs_of_nonpos h];linarith [hnear,hp',Real.pi_pos])
        rw [Real.sin_neg] at Hs
        rw [abs_of_nonpos (by linarith)]
      · rw [abs_of_nonneg h,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by rw [abs_of_nonneg h] at hnear;linarith [hnear,hp',Real.pi_pos]))]
    rwa [he] at H
  have hA:0< a:=apothem_pos hN
  have hC:0< coord θ x:=by
    rw [coord_cos,frequencyComplex_norm]
    exact mul_pos (norm_pos_iff.mpr hx) (hA.trans_le hcos)
  let q:=a/coord θ x
  have hq:0< q:=div_pos hA hC
  let w:=q•x
  have hWc:coord θ w=a:=by unfold w q;rw [coord_smul_actual,div_mul_cancel₀ _ hC.ne']
  have hWt:|tac θ w|≤ Real.sin β:=by
    have H:tac θ x= -(‖x‖*Real.sin (θ-t)):=by
      rw [tac_eq_coord_quarter,coord_cos,frequencyComplex_norm,show θ+Real.pi/2-t=(θ-t)+Real.pi/2 by ring,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two]
      ring
    unfold w
    rw [tac_smul_actual,H,abs_mul,abs_of_pos hq,abs_neg,abs_mul,abs_of_nonneg (norm_nonneg _)]
    have HC:coord θ x=‖x‖*Real.cos (θ-t):=by rw [coord_cos,frequencyComplex_norm]
    unfold q
    rw [HC]
    have hNorm:0<‖x‖:=norm_pos_iff.mpr hx
    have hCos:0< Real.cos (θ-t):=hA.trans_le hcos
    have hQ:a/(‖x‖*Real.cos (θ-t))* (‖x‖*|Real.sin (θ-t)|)=
        (a/Real.cos (θ-t))*|Real.sin (θ-t)|:=by field_simp [hNorm.ne',hCos.ne'] <;> ring
    rw [hQ]
    have hRatio:a/Real.cos (θ-t)≤1:=(div_le_one hCos).mpr hcos
    exact (mul_le_mul hRatio hsin (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hs:0< Real.sin β:=Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  let u:=(tac θ w+Real.sin β)/(2*Real.sin β)
  have hu:0≤ u:=div_nonneg (by linarith [(abs_le.mp hWt).1]) (by positivity)
  have hu1:u≤1:=(div_le_one (by positivity:0<2*Real.sin β)).mpr (by linarith [(abs_le.mp hWt).2])
  have HV:w=(1-u)•vertex N α (j-1)+u•vertex N α j:=by
    apply coord_tac_ext (θ:=θ)
    · rw [hWc]
      have H:=vertex_coord_previous N α j
      have H':=vertex_coord_current N α j
      unfold θ at *
      unfold coord at H H' ⊢
      simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      linear_combination -(1-u)*H-u*H'
    · have H:=vertex_tac_previous N α j
      have H':=vertex_tac_current N α j
      have huE:u*(2*Real.sin β)=tac θ w+Real.sin β:=by unfold u;field_simp [hs.ne']
      unfold θ at *
      unfold tac at H H' huE ⊢
      simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      linear_combination -huE-(1-u)*H-u*H'
  refine ⟨q,hq,?_,?_⟩
  · rw [show q•x=w from rfl,HV]
    exact (convex_convexHull ℝ (polygonVertices N α)) (subset_convexHull ℝ (polygonVertices N α) (vertex_mem_vertices (by omega) α (j-1)))
      (subset_convexHull ℝ (polygonVertices N α) (vertex_mem_vertices (by omega) α j)) (by linarith) hu (by ring)
  · intro h
    exact (le_div_iff₀ hC).mpr (by change 1*coord θ x≤ a;rw [one_mul];exact h j)

/-- The halfspace representation used by the multiplier is exactly the
convex hull of N equally spaced points on the actual unit circle. -/
theorem polygon_eq_convexHull {N:ℕ} (hN:3≤ N) (α:ℝ):
    polygon N α=convexHull ℝ (polygonVertices N α):=by
  have H0: (0:Plane)∈convexHull ℝ (polygonVertices N α):=by
    let x:Plane:=!₂[1,0]
    have hx:x≠0:=by intro H;have H':=congrArg (fun y:Plane=>y 0) H;simp [x] at H'
    obtain ⟨q,hq,hqm,_⟩:=ray_vertex_segment hN α x hx
    obtain ⟨r,hr,hrm,_⟩:=ray_vertex_segment hN α (-x) (neg_ne_zero.mpr hx)
    let u:=r/(q+r)
    let v:=q/(q+r)
    have hu:0≤ u:=div_nonneg hr.le (by positivity)
    have hv:0≤ v:=div_nonneg hq.le (by positivity)
    have huv:u+v=1:=by unfold u v;field_simp;ring
    have H:u•(q•x)+v•(r•(-x))=0:=by
      rw [smul_smul,smul_smul,smul_neg,←sub_eq_add_neg,←sub_smul]
      have he:u*q-v*r=0:=by unfold u v;ring
      rw [he,zero_smul]
    rw [←H]
    exact (convex_convexHull ℝ _) hqm hrm hu hv huv
  apply subset_antisymm
  · intro x hx
    by_cases h:x=0
    · rwa [h]
    obtain ⟨q,hq,hqm,hq1⟩:=ray_vertex_segment hN α x h
    have Hq:=hq1 hx
    have hu:0≤ q⁻¹:=inv_nonneg.mpr hq.le
    have hu1:q⁻¹≤1:=inv_le_one_of_one_le₀ Hq
    have H:x=(1-q⁻¹)•(0:Plane)+q⁻¹•(q•x):=by
      rw [smul_zero,zero_add,smul_smul,inv_mul_cancel₀ hq.ne',one_smul]
    rw [H]
    exact (convex_convexHull ℝ _) H0 hqm (by linarith) hu (by ring)
  · apply convexHull_min
    · rintro x ⟨i,rfl⟩
      exact vertex_mem_polygon hN α _
    · exact polygon_convex N α

end
end R210.Actual

end

/-! ## R210.ActualWholeSpaceTheorem -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

abbrev L4:=PLp 4
abbrev L43:=PLp (ENNReal.ofReal (4/3:ℝ))
local instance : Fact (1≤ ENNReal.ofReal (4/3:ℝ)):=⟨by norm_num⟩
local instance : Fact (1≤ ENNReal.ofReal (4:ℝ)):=⟨by norm_num⟩

/-- The literal whole-space strong norms of the actual Fourier
multipliers by the convex hull of the N equally spaced unit vectors.
The operators are the unique continuous extensions of their true
L² action, and their norms are genuine Mathlib operator norms. -/
theorem paper_R210_theorem_full_Lp :
    ∃ c C:ℝ,0< c∧0< C∧∀ (N:ℕ),3≤ N→∀ α:ℝ,
      polygon N α=convexHull ℝ (polygonVertices N α) ∧
      ∃ (A4:PLp (ENNReal.ofReal (4:ℝ))→L[ℂ]PLp (ENNReal.ofReal (4:ℝ)))
        (A43:L43→L[ℂ]L43),
        (∀ (f:L2) (hf:MemLp f (ENNReal.ofReal (4:ℝ)) volume),
          A4 (hf.toLp f)=ᵐ[volume] T (polygonSymbol N α) f) ∧
        (∀ (f:L2) (hf:MemLp f (ENNReal.ofReal (4/3:ℝ)) volume),
          A43 (hf.toLp f)=ᵐ[volume] T (polygonSymbol N α) f) ∧
        c*Real.log (2+(N:ℝ))≤‖A4‖∧‖A4‖=‖A43‖∧‖A43‖≤ C*Real.log (2+(N:ℝ)):=by
  obtain ⟨c,C,hc,hC,H⟩:=paper_R210_theorem_1_1
  obtain ⟨B,hB,HB⟩:=actual_polygon_endpoint_four
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN α
  let m:=polygonSymbol N α
  let K:=B*Real.log (2+(N:ℝ))
  have hK:0≤ K:=mul_nonneg hB.le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]))
  have H4:EndpointBound m 4 (ENNReal.ofReal K):=HB N hN α
  have H43:EndpointBound m (4/3) (ENNReal.ofReal K):=(actual_polygon_endpoint_duality hN α hK).mp H4
  let A4:=actualEndpointOperator m hK H4
  let A43:=actualEndpointOperator m hK H43
  have HNorm4:=endpointNorm_eq_actual m hK H4
  have HNorm43:=endpointNorm_eq_actual m hK H43
  have HM:=H N hN α
  rw [HNorm4,HNorm43] at HM
  exact ⟨polygon_eq_convexHull hN α,A4,A43,
    actualEndpointOperator_on_L2 m hK H4,actualEndpointOperator_on_L2 m hK H43,HM⟩

end
end R210.Actual

end

/-! ## R210.ActualMixedDensity -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology FourierTransform SchwartzMap
noncomputable section
local instance : Fact ((1:ℝ≥0∞)≤4):=⟨by norm_num⟩
set_option maxHeartbeats 2400000

theorem actualSchwartz_dense_four {n : ℕ} :
    DenseRange (fun f : 𝓢(R493.DVec n, ℂ) => f.toLp 4 volume) := by
  rw [Metric.denseRange_iff]
  intro X ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨g,hgcs,hgdist,hgcont,hgmem⟩ := (Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (4:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_ne_zero_iff.mpr hε4)
  obtain ⟨R,hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : R493.DVec n)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRsub : tsupport g ⊆ Metric.closedBall (0 : R493.DVec n) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let φ : ContDiffBump (0 : R493.DVec n) := ⟨R',R'+1,hR',by linarith⟩
  let K := Metric.closedBall (0 : R493.DVec n) (R'+1)
  let C : ℝ≥0∞ := (volume K) ^ (1/4:ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ((isCompact_closedBall (0 : R493.DVec n) (R'+1)).measure_ne_top)
  let η := ε/(4*(1+C.toReal))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h,hhsmooth,hhnear⟩ := (hgcs.uniformContinuous_of_continuous hgcont).exists_contDiff_dist_le hη
  let h' : R493.DInput n := fun x => φ x • h x
  have hh'smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) h' := φ.contDiff.smul hhsmooth
  have hh'cs : HasCompactSupport h' := φ.hasCompactSupport.smul_right
  let S := R493.actualSchwartzOfCompact h' hh'smooth hh'cs
  have hS : (⇑S : R493.DInput n) = h' := rfl
  have hbound : ∀ x, ‖h' x-g x‖ ≤ ‖K.indicator (fun _ => η) x‖ := by
    intro x
    have hfix : φ x • g x = g x := by
      by_cases hx : x ∈ Metric.closedBall (0:R493.DVec n) R'
      · rw [φ.one_of_mem_closedBall hx,one_smul]
      · have hz : g x = 0 := Function.notMem_support.mp (fun hh => hx (hRsub (subset_tsupport _ hh)))
        simp [hz]
    have hhform : h' x-g x = φ x • (h x-g x) := by
      rw [smul_sub,hfix]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos hη,hhform,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
      have hdiff : ‖h x-g x‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (hhnear x).le
      exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans (by simpa using hdiff)
    · have hx' : R'+1 ≤ dist x 0 := by
        exact le_of_lt (lt_of_not_ge (fun h => hx h))
      have hφ : φ x = 0 := φ.zero_of_le_dist hx'
      rw [Set.indicator_of_notMem hx,hhform,hφ,zero_smul,norm_zero,norm_zero]
  have hclose : eLpNorm (h' - g) 4 volume ≤ ENNReal.ofReal (ε/4) := by
    calc eLpNorm (h'-g) 4 volume ≤ eLpNorm (K.indicator (fun _ => η)) 4 volume :=
        eLpNorm_mono (hh'smooth.continuous.aestronglyMeasurable.sub hgcont.aestronglyMeasurable) hbound
      _ = ENNReal.ofReal η * C := by
        rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet (by norm_num) (by norm_num)]
        simp [C,K,← ofReal_norm,Real.norm_eq_abs,abs_of_pos hη]
      _ ≤ ENNReal.ofReal (ε/4) := by
        rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hη.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp [η]
        have hden : 0 < 4*(1+C.toReal) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith [ENNReal.toReal_nonneg (a := C)]
  have hgLp : edist X (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [← Lp.toLp_coeFn X (Lp.memLp X), Lp.edist_toLp_toLp]
    exact hgdist
  have hSLp : edist (S.toLp 4 volume) (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [SchwartzMap.toLp, dif_neg (by norm_num), Lp.edist_toLp_toLp,hS]
    exact hclose
  refine ⟨S,?_⟩
  have hlt : edist X (S.toLp 4 volume) < ENNReal.ofReal ε := calc
    edist X (S.toLp 4 volume) ≤ edist X (hgmem.toLp g) + edist (hgmem.toLp g) (S.toLp 4 volume) :=
      edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (ε/4)+ENNReal.ofReal (ε/4) := add_le_add hgLp (by simpa [edist_comm] using hSLp)
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε4.le hε4.le, ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  exact hlt



/-- Both L² and L⁴ approximation, measured on the whole physical plane,
by actual Schwartz functions. The compact cutoff is essential because
L⁴ convergence alone need not imply L² convergence on an infinite measure. -/
theorem actual_mixed_Schwartz_approx_compact {f:Plane→ℂ} (hf4:MemLp f 4 volume)
    (R:ℝ) (hR:0< R) (hs:∀ x,x∉closedBall (0:Plane) R→f x=0)
    (ε:ℝ) (hε:0<ε):
    ∃ S:𝓢(Plane,ℂ),eLpNorm (⇑S-f) 2 volume< ENNReal.ofReal ε∧eLpNorm (⇑S-f) 4 volume< ENNReal.ofReal ε:=by
  let φ:ContDiffBump (0:Plane):=⟨R,R+1,hR,by linarith⟩
  let K:=closedBall (0:Plane) (R+1)
  let V:ℝ≥0∞:=(volume K)^(1/4:ℝ)
  have hV:V≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by norm_num) (isCompact_closedBall _ _).measure_ne_top
  let η:=ε/(1+V.toReal)
  have hη:0<η:=by unfold η;positivity
  let F4:=hf4.toLp f
  obtain ⟨S,hS⟩:=(Metric.denseRange_iff.mp (actualSchwartz_dense_four (n:=2))) F4 η hη
  have hS':eLpNorm (⇑S-f) 4 volume< ENNReal.ofReal η:=by
    have H:edist F4 (S.toLp 4 volume)< ENNReal.ofReal η:=by rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff hη]
    rw [SchwartzMap.toLp,dif_neg (by norm_num),Lp.edist_toLp_toLp] at H
    rwa [←eLpNorm_neg,neg_sub] at H
  let g:Plane→ℂ:=fun x=>φ x • S x
  have hgSmooth:ContDiff ℝ (↑(⊤:ℕ∞)) g:=φ.contDiff.smul S.smooth'
  have hgCS:HasCompactSupport g:=φ.hasCompactSupport.smul_right
  let A:=R493.actualSchwartzOfCompact g hgSmooth hgCS
  have hA:∀ x,‖A x-f x‖≤‖S x-f x‖:=by
    intro x
    have H:φ x•f x=f x:=by
      by_cases hx:x∈closedBall (0:Plane) R
      · rw [φ.one_of_mem_closedBall hx,one_smul]
      · simp [hs x hx]
    change ‖φ x•S x-f x‖≤_
    rw [show φ x•S x-f x=φ x•(S x-f x) by rw [smul_sub,H],norm_smul,Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
    exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans_eq (by rw [one_mul])
  have hA4: eLpNorm (⇑A-f) 4 volume< ENNReal.ofReal η:=(eLpNorm_mono (A.continuous.aestronglyMeasurable.sub hf4.aestronglyMeasurable) hA).trans_lt hS'
  have hfK:K.indicator (⇑A-f)=(⇑A-f):=by
    funext x
    by_cases hx:x∈K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have Hφ:φ x=0:=φ.zero_of_le_dist (by exact le_of_not_gt (fun hh=>hx (mem_closedBall.mpr hh.le)))
      have Hf:=hs x (fun h=>hx (closedBall_subset_closedBall (by linarith) h))
      change 0=φ x•S x-f x
      simp [Hφ,Hf]
  have hF4:eLpNorm (⇑A-f) 4 volume=eLpNorm (⇑A-f) 4 (volume.restrict K):=by
    rw [←eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,hfK]
  have hF2:eLpNorm (⇑A-f) 2 volume=eLpNorm (⇑A-f) 2 (volume.restrict K):=by
    rw [←eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,hfK]
  have hD:eLpNorm (⇑A-f) 2 volume≤ eLpNorm (⇑A-f) 4 volume*V:=by
    rw [hF4,hF2]
    have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=volume.restrict K) (show (2:ℝ≥0∞)≤4 by norm_num)
      ((A.continuous.measurable.aestronglyMeasurable.sub hf4.aestronglyMeasurable).mono_measure Measure.restrict_le_self)
    norm_num [Measure.restrict_apply_univ] at H
    exact H
  have hηε:η≤ε:=div_le_self hε.le (by linarith [ENNReal.toReal_nonneg (a:=V)])
  have hηV:ENNReal.ofReal η*V< ENNReal.ofReal ε:=by
    rw [←ENNReal.ofReal_toReal hV,←ENNReal.ofReal_mul hη.le,ENNReal.ofReal_lt_ofReal_iff hε]
    unfold η
    have hDen:0<1+V.toReal:=by positivity
    rw [div_mul_eq_mul_div,div_lt_iff₀ hDen]
    nlinarith
  exact ⟨A,(hD.trans (mul_le_mul_left hA4.le V)).trans_lt hηV,hA4.trans_le (ENNReal.ofReal_le_ofReal hηε)⟩

theorem actual_mixed_Schwartz_approx {f:Plane→ℂ} (hf2:MemLp f 2 volume) (hf4:MemLp f 4 volume)
    (ε:ℝ) (hε:0<ε):
    ∃ S:𝓢(Plane,ℂ),eLpNorm (⇑S-f) 2 volume< ENNReal.ofReal ε∧eLpNorm (⇑S-f) 4 volume< ENNReal.ofReal ε:=by
  have hε2:0<ε/3:=by positivity
  have H2:=spatialTrunc_eLpNorm_tendsto (p:=2) (by norm_num) (show MemLp f (ENNReal.ofReal 2) volume from by simpa using hf2)
  have H4:=spatialTrunc_eLpNorm_tendsto (p:=4) (by norm_num) (show MemLp f (ENNReal.ofReal 4) volume from by simpa using hf4)
  norm_num at H2 H4
  have he2:∀ᶠ n in atTop,eLpNorm (spatialTrunc f n-f) 2 volume< ENNReal.ofReal (ε/3):=
    H2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε2))
  have he4:∀ᶠ n in atTop,eLpNorm (spatialTrunc f n-f) 4 volume< ENNReal.ofReal (ε/3):=
    H4.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε2))
  obtain ⟨n,hh⟩:=((he2.and he4).and (eventually_ge_atTop (1:ℕ))).exists
  have hn2:=hh.1.1
  have hn4:=hh.1.2
  have hn:=hh.2
  let g:=spatialTrunc f n
  have hg2:=spatialTrunc_mem hf2 n
  have hg4:=spatialTrunc_mem hf4 n
  obtain ⟨S,hS2,hS4⟩:=actual_mixed_Schwartz_approx_compact hg4 n (by exact_mod_cast (by omega:0< n))
    (fun x hx=>indicator_of_notMem hx _) (ε/3) hε2
  refine ⟨S,?_⟩
  have he:⇑S-f=(⇑S-g)+(g-f):=by ext x;simp
  constructor
  · rw [he]
    have H:=eLpNorm_add_le (μ:=volume) (p:=2) (f:=⇑S-g) (g:=g-f) (by norm_num)
    exact H.trans_lt ((add_le_add hS2.le hn2.le).trans_lt (by rw [←ENNReal.ofReal_add hε2.le hε2.le,ENNReal.ofReal_lt_ofReal_iff hε];linarith))
  · rw [he]
    have H:=eLpNorm_add_le (μ:=volume) (p:=4) (f:=⇑S-g) (g:=g-f) (by norm_num)
    exact H.trans_lt ((add_le_add hS4.le hn4.le).trans_lt (by rw [←ENNReal.ofReal_add hε2.le hε2.le,ENNReal.ofReal_lt_ofReal_iff hε];linarith))

end
end R210.Actual

end

/-! ## R210.ActualSpectrumDensity -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2400000

def approximationRadius (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma approximationRadius_pos (n:ℕ):0< approximationRadius n:=by unfold approximationRadius;positivity
lemma approximationRadius_tendsto :Tendsto approximationRadius atTop (𝓝 0):=by
  unfold approximationRadius
  rw [show (fun n:ℕ=>1/((n:ℝ)+1))=(fun n:ℕ=>((n:ℝ)+1)⁻¹) by ext n;rw [one_div]]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma approximationRadius_ennreal_tendsto:Tendsto (fun n=>ENNReal.ofReal (approximationRadius n)) atTop (𝓝 0):=by
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp approximationRadius_tendsto

def physicalSchwartzSpectrum (S:𝓢(Plane,ℂ)):Spectrum:=
  spectrumOfSchwartz (𝓕 S)

lemma physicalSchwartzSpectrum_inverse (S:𝓢(Plane,ℂ)):(physicalSchwartzSpectrum S).inverse=⇑S:=by
  change 𝓕⁻ (⇑(𝓕 S : 𝓢(Plane,ℂ)))=⇑S
  rw [SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

theorem mixedSpectrum_sequence (f:L2) (hf:MemLp f 4 volume):
    ∃ s:ℕ→Spectrum,Tendsto (fun n=>(s n).l2) atTop (𝓝 f) ∧
      Tendsto (fun n=>eLpNorm ((s n).inverse-⇑f) 4 volume) atTop (𝓝 0):=by
  have H:∀ n,∃ S:𝓢(Plane,ℂ),
      eLpNorm (⇑S-⇑f) 2 volume< ENNReal.ofReal (approximationRadius n) ∧
      eLpNorm (⇑S-⇑f) 4 volume< ENNReal.ofReal (approximationRadius n):=
    fun n=>actual_mixed_Schwartz_approx (Lp.memLp f) hf _ (approximationRadius_pos n)
  choose S HS2 HS4 using H
  let s:=fun n=>physicalSchwartzSpectrum (S n)
  have hInv:∀ n,(s n).inverse=⇑(S n):=fun n=>physicalSchwartzSpectrum_inverse _
  have h4:Tendsto (fun n=>eLpNorm ((s n).inverse-⇑f) 4 volume) atTop (𝓝 0):=by
    simp_rw [hInv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds approximationRadius_ennreal_tendsto (fun _=>zero_le) (fun n=>(HS4 n).le)
  have h2:Tendsto (fun n=>eLpNorm ((s n).inverse-⇑f) 2 volume) atTop (𝓝 0):=by
    simp_rw [hInv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds approximationRadius_ennreal_tendsto (fun _=>zero_le) (fun n=>(HS2 n).le)
  refine ⟨s,?_,h4⟩
  rw [←Lp.toLp_coeFn f (Lp.memLp f)]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n=>(s n).l2) (⇑f) (Lp.memLp f)).mpr
  have he:∀ n,eLpNorm (⇑(s n).l2-⇑f) 2 volume=eLpNorm ((s n).inverse-⇑f) 2 volume:=
    fun n=>eLpNorm_congr_ae ((s n).inverse_ae.symm.sub EventuallyEq.rfl)
  simp_rw [he]
  exact h2

end
end R210.Actual

end

/-! ## R210.ActualVectorNorm -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def vectorRoot {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):ℂ:=↑(Real.sqrt (squareProfile g x))

lemma vectorRoot_norm {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):
    ‖vectorRoot g x‖=Real.sqrt (squareProfile g x):=by
  unfold vectorRoot;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

lemma vectorRoot_le_sum {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):
    ‖vectorRoot g x‖≤∑ i,‖g i x‖:=by
  rw [vectorRoot_norm,Real.sqrt_le_iff]
  refine ⟨sum_nonneg fun _ _=>norm_nonneg _,?_⟩
  unfold squareProfile
  rw [pow_two,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _=>norm_nonneg (g j x)) hi) (norm_nonneg _)

lemma vectorRoot_mem {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):
    MemLp (vectorRoot g) 4 volume:=by
  have H:MemLp (fun x=>∑ i,‖g i x‖) 4 volume:=memLp_finsetSum _ (fun i _=>(hg i).norm)
  apply H.mono'
  · unfold vectorRoot
    exact Complex.continuous_ofReal.measurable.comp_aemeasurable
      ((squareProfile_mem2 hg).aestronglyMeasurable.aemeasurable.sqrt) |>.aestronglyMeasurable
  · exact Eventually.of_forall (vectorRoot_le_sum g)

lemma vectorRoot_triangle {ι:Type*} [Fintype ι] (g h:ι→Plane→ℂ) (x:Plane):
    ‖vectorRoot (g+h) x‖≤‖vectorRoot g x+vectorRoot h x‖:=by
  rw [vectorRoot_norm]
  let a:=fun i=>‖g i x‖
  let b:=fun i=>‖h i x‖
  have H:=Real.sum_mul_le_sqrt_mul_sqrt univ a b
  let A:=Real.sqrt (squareProfile g x)
  let B:=Real.sqrt (squareProfile h x)
  have hA:0≤ A:=Real.sqrt_nonneg _
  have hB:0≤ B:=Real.sqrt_nonneg _
  have HA:A^2=∑ i,a i^2:=Real.sq_sqrt (squareProfile_nonneg g x)
  have HB:B^2=∑ i,b i^2:=Real.sq_sqrt (squareProfile_nonneg h x)
  have HE:squareProfile (g+h) x≤(A+B)^2:=by
    unfold squareProfile
    calc
      _≤∑ i,(a i+b i)^2:=sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
      _=(∑ i,a i^2)+(∑ i,b i^2)+2*(∑ i,a i*b i):=by
        simp_rw [show ∀ i,(a i+b i)^2=a i^2+b i^2+2*(a i*b i) by intro i;ring,sum_add_distrib,mul_sum]
      _≤_:=by
        change ∑ i,a i^2+∑ i,b i^2+2*∑ i,a i*b i≤_
        rw [←HA,←HB]
        change ∑ i,a i*b i≤ A*B at H
        nlinarith
  have H':Real.sqrt (squareProfile (g+h) x)≤ A+B:=(Real.sqrt_le_iff.mpr ⟨add_nonneg hA hB,HE⟩)
  change _≤‖(A:ℂ)+(B:ℂ)‖
  rw [←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg hA hB)]
  exact H'

def vectorNorm {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):ℝ:=(eLpNorm (vectorRoot g) 4 volume).toReal

lemma vectorNorm_nonneg {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):0≤ vectorNorm g:=ENNReal.toReal_nonneg

lemma vectorNorm_triangle {ι:Type*} [Fintype ι] {g h:ι→Plane→ℂ}
    (hg:∀ i,MemLp (g i) 4 volume) (hh:∀ i,MemLp (h i) 4 volume):
    vectorNorm (g+h)≤ vectorNorm g+vectorNorm h:=by
  have hG:=vectorRoot_mem hg
  have hH:=vectorRoot_mem hh
  have H: eLpNorm (vectorRoot (g+h)) 4 volume≤ eLpNorm (vectorRoot g) 4 volume+eLpNorm (vectorRoot h) 4 volume:=
    (eLpNorm_mono (vectorRoot_mem (g := g+h) (fun i => (hg i).add (hh i))).aestronglyMeasurable
      (vectorRoot_triangle g h)).trans (eLpNorm_add_le (by norm_num))
  have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hG.eLpNorm_ne_top,hH.eLpNorm_ne_top⟩) H
  rw [ENNReal.toReal_add hG.eLpNorm_ne_top hH.eLpNorm_ne_top] at HH
  exact HH

lemma vectorNorm_neg {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):vectorNorm (-g)=vectorNorm g:=by
  have he : vectorRoot (-g) = vectorRoot g := by
    funext x
    simp [vectorRoot, squareProfile]
  unfold vectorNorm
  rw [he]

lemma vectorNorm_le_sum {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):
    vectorNorm g≤∑ i,(eLpNorm (g i) 4 volume).toReal:=by
  have H:eLpNorm (vectorRoot g) 4 volume≤ eLpNorm (fun x=>∑ i,‖g i x‖) 4 volume:=eLpNorm_mono (vectorRoot_mem hg).aestronglyMeasurable (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _=>norm_nonneg _)];exact vectorRoot_le_sum g x)
  have H1:eLpNorm (fun x=>∑ i,‖g i x‖) 4 volume≤∑ i,eLpNorm (g i) 4 volume:=by
    have H:=eLpNorm_sum_le (μ:=volume) (p:=4) (s:=Finset.univ) (f:=fun i x=>‖g i x‖) (by norm_num)
    have he:(∑ i:ι,fun x=>‖g i x‖)=(fun x=>∑ i,‖g i x‖):=by ext x;simp [Finset.sum_apply]
    rw [he] at H
    have hnorm (i:ι) := eLpNorm_norm (p:=4) (g i) (hg i).aestronglyMeasurable
    simpa only [hnorm] using H
  have Hfin:(∑ i,eLpNorm (g i) 4 volume)≠⊤:=ENNReal.sum_ne_top.mpr (fun i _=>(hg i).eLpNorm_ne_top)
  have HH:=ENNReal.toReal_mono Hfin (H.trans H1)
  rwa [ENNReal.toReal_sum (fun i _=>(hg i).eLpNorm_ne_top)] at HH

lemma vectorNorm_sq {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):
    vectorNorm g^2=squareEnergy g:=by
  have H:=eLpNorm_pow4_integral (vectorRoot_mem hg)
  have H':(∫ x,‖vectorRoot g x‖^4)=∫ x,(squareProfile g x)^2:=by
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by change ‖vectorRoot g x‖^4=(squareProfile g x)^2;rw [vectorRoot_norm,show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (squareProfile_nonneg g x)]
  rw [H'] at H
  have HH:=congrArg ENNReal.toReal H
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (integral_nonneg fun x=>sq_nonneg _)] at HH
  change vectorNorm g^4=∫ x,(squareProfile g x)^2 at HH
  have HE:=squareEnergy_sq g
  have hG:0≤ vectorNorm g^2:=sq_nonneg _
  have hE:0≤ squareEnergy g:=Real.sqrt_nonneg _
  have Hsq:(vectorNorm g^2)^2=(squareEnergy g)^2:=by rw [←pow_mul,HE];exact HH
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp Hsq with he|he
  · exact he
  · linarith


lemma vectorNorm_dist {ι:Type*} [Fintype ι] {g h:ι→Plane→ℂ}
    (hg:∀ i,MemLp (g i) 4 volume) (hh:∀ i,MemLp (h i) 4 volume):
    |vectorNorm g-vectorNorm h|≤∑ i,(eLpNorm (g i-h i) 4 volume).toReal:=by
  have hD:∀ i,MemLp ((g-h) i) 4 volume:=fun i=>(hg i).sub (hh i)
  have H:=vectorNorm_triangle hh hD
  have he:h+(g-h)=g:=by abel
  rw [he] at H
  have hD':∀ i,MemLp ((h-g) i) 4 volume:=fun i=>(hh i).sub (hg i)
  have H':=vectorNorm_triangle hg hD'
  have he':g+(h-g)=h:=by abel
  rw [he'] at H'
  have HE:h-g= -(g-h):=by ext i x;simp
  rw [HE,vectorNorm_neg] at H'
  have Hsum:vectorNorm (g-h)≤∑ i,(eLpNorm (g i-h i) 4 volume).toReal:=vectorNorm_le_sum hD
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem squareEnergy_tendsto {ι:Type*} [Fintype ι] (g:ℕ→ι→Plane→ℂ) (f:ι→Plane→ℂ)
    (hg:∀ n i,MemLp (g n i) 4 volume) (hf:∀ i,MemLp (f i) 4 volume)
    (h:∀ i,Tendsto (fun n=>eLpNorm (g n i-f i) 4 volume) atTop (𝓝 0)):
    Tendsto (fun n=>squareEnergy (g n)) atTop (𝓝 (squareEnergy f)):=by
  have H:∀ i,Tendsto (fun n=>(eLpNorm (g n i-f i) 4 volume).toReal) atTop (𝓝 0):=by
    intro i
    have HH:ContinuousAt ENNReal.toReal (0:ℝ≥0∞):=ENNReal.continuousAt_toReal (by norm_num)
    simpa [Function.comp_def] using HH.tendsto.comp (h i)
  have Hsum:Tendsto (fun n=>∑ i,(eLpNorm (g n i-f i) 4 volume).toReal) atTop (𝓝 0):=by
    simpa using tendsto_finsetSum _ (fun i (_:i∈Finset.univ)=>H i)
  have hV:Tendsto (fun n=>vectorNorm (g n)) atTop (𝓝 (vectorNorm f)):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _=>abs_nonneg _) (fun n=>vectorNorm_dist (hg n) hf) Hsum
  have HH:=hV.pow 2
  simp_rw [vectorNorm_sq (hg _)] at HH
  rw [vectorNorm_sq hf] at HH
  exact HH

end
end R210.Actual

end

/-! ## R210.ActualSpectrumL2L4 -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

lemma packetConv_L2_bound (s:Spectrum) (f:L2) (x:Plane):
    ‖packetConv s f x‖≤‖s.l2‖*‖f‖:=by
  have hP:MeasurePreserving (fun y:Plane=>x-y) volume volume:=by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left (volume:Measure Plane) x).comp (Measure.measurePreserving_neg (volume:Measure Plane))
  have hS:MemLp (fun y=>s.inverse (x-y)) 2 volume:=s.inverse_mem2.comp_measurePreserving hP
  have hf:=Lp.memLp f
  have H:‖packetConv s f x‖≤∫ y,‖s.inverse (x-y)‖*‖f y‖:=by
    unfold packetConv
    simpa [norm_mul] using norm_integral_le_integral_norm (μ:=(volume:Measure Plane)) (fun y=>s.inverse (x-y)*f y)
  have H2:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun y=>s.inverse (x-y)) (ENNReal.ofReal (2:ℝ)) volume from by simpa using hS)
    (show MemLp (⇑f) (ENNReal.ofReal (2:ℝ)) volume from by simpa using hf)
  norm_num [Real.rpow_natCast,←Real.sqrt_eq_rpow] at H2
  have HE:(∫ y,‖s.inverse (x-y)‖^2)=(∫ y,‖s.inverse y‖^2):=
    integral_sub_left_eq_self (fun y=>‖s.inverse y‖^2) volume x
  have HE':(∫ y,‖s.inverse y‖^2)=‖s.l2‖^2:=by
    rw [l2_energy]
    exact integral_congr_ae (by filter_upwards [s.inverse_ae] with y hy;rw [hy])
  rw [HE,HE',←l2_energy,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)] at H2
  exact H.trans H2

lemma spectrum_T_mem4 (s:Spectrum) (f:L2):MemLp (T s.symbol f) 4 volume:=by
  have H:=packetConv_ae s (Lp.memLp f)
  rw [Lp.toLp_coeFn f (Lp.memLp f)] at H
  have Hp:=bandlimited_Lp4 ((Lp.memLp (T s.symbol f)).ae_eq H.symm) (packetConv_L2_bound s f)
  exact Hp.ae_eq H

theorem spectrum_T_L2L4_bound (s:Spectrum):
    ∃ C:ℝ,0≤ C∧∀ f:L2,eLpNorm (T s.symbol f) 4 volume≤ ENNReal.ofReal (C*‖f‖):=by
  obtain ⟨B,hB⟩:=s.bound
  have hB0:0≤ B:=(norm_nonneg (s (0:Plane))).trans (hB _)
  let C:=Real.sqrt (‖s.l2‖*B)
  refine ⟨C,Real.sqrt_nonneg _,?_⟩
  intro f
  have hT:=spectrum_T_mem4 s f
  have Hae:=packetConv_ae s (Lp.memLp f)
  rw [Lp.toLp_coeFn f (Lp.memLp f)] at Hae
  have HTop:∀ᵐ x ∂(volume:Measure Plane),‖T s.symbol f x‖≤‖s.l2‖*‖f‖:=Hae.mono fun x hx=>by rw [←hx];exact packetConv_L2_bound s f x
  have H2:=T_norm_le s.symbol (fun x=>hB x) f
  have hI:(∫ x,‖T s.symbol f x‖^4)≤(‖s.l2‖*‖f‖)^2*‖T s.symbol f‖^2:=by
    rw [l2_energy,←integral_const_mul]
    apply integral_mono_ae (square_norm_integrable hT) ((l2_energy_integrable (T s.symbol f)).const_mul _)
    filter_upwards [HTop] with x hx
    change ‖T s.symbol f x‖^4≤(‖s.l2‖*‖f‖)^2*‖T s.symbol f x‖^2
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg ‖T s.symbol f x‖)]
  have H4:(∫ x,‖T s.symbol f x‖^4)≤(C*‖f‖)^4:=by
    refine hI.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) H2 2) (sq_nonneg _)).trans_eq ?_)
    have HC:C^4=(‖s.l2‖*B)^2:=by
      rw [show (4:ℕ)=2*2 by norm_num,pow_mul]
      unfold C
      rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) hB0)]
    rw [mul_pow C ‖f‖ 4,HC]
    ring
  apply le_of_not_gt
  intro hn
  have HH:=ENNReal.rpow_lt_rpow hn (by norm_num:0<(4:ℝ))
  norm_num [ENNReal.rpow_natCast] at HH
  rw [←ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),eLpNorm_pow4_integral hT] at HH
  exact (not_le.mpr HH) (ENNReal.ofReal_le_ofReal H4)

theorem spectrum_T_L2L4_tendsto (s:Spectrum) (f:ℕ→L2) (g:L2)
    (hfg:Tendsto f atTop (𝓝 g)):
    Tendsto (fun n=>eLpNorm (⇑(T s.symbol (f n))-⇑(T s.symbol g)) 4 volume) atTop (𝓝 0):=by
  obtain ⟨C,hC,H⟩:=spectrum_T_L2L4_bound s
  have Hlim:Tendsto (fun n=>ENNReal.ofReal (C*‖f n-g‖)) atTop (𝓝 0):=by
    have H0:= (tendsto_iff_norm_sub_tendsto_zero.mp hfg)
    have H1:Tendsto (fun n=>C*‖f n-g‖) atTop (𝓝 (C*0)):=tendsto_const_nhds.mul H0
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp H1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Hlim (fun _=>zero_le) ?_
  intro n
  have Hae:⇑(T s.symbol (f n))-⇑(T s.symbol g)=ᵐ[volume] T s.symbol (f n-g):=by
    have H':T s.symbol (f n-g)=T s.symbol (f n)-T s.symbol g:=(TLinear s.symbol).map_sub _ _
    rw [H']
    exact (Lp.coeFn_sub _ _).symm
  change eLpNorm (⇑(T s.symbol (f n))-⇑(T s.symbol g)) 4 volume≤_
  rw [eLpNorm_congr_ae Hae]
  exact H _

end
end R210.Actual

end

/-! ## R210.ActualPropL2 -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

def cutSymbolSpectrum (a:Spectrum) (θ:ℝ) (c:Plane):Spectrum:=a.apply (centeredHalfspace θ c)

lemma cutSymbol_apply_eq (a x:Spectrum) (θ:ℝ) (c:Plane):
    (x.apply (cutSymbolSpectrum a θ c).symbol).inverse=((x.apply a.symbol).apply (centeredHalfspace θ c)).inverse:=by
  apply Spectrum.inverse_eq_ae _ _
  apply Eventually.of_forall
  intro ξ
  change (centeredHalfspace θ c ξ*a ξ)*x ξ=centeredHalfspace θ c ξ*(a ξ*x ξ)
  ring

/-- The true centered square estimate of Proposition 3.1 on all common
physical L²∩L⁴ input functions. The simultaneous Schwartz approximation
is genuine in both norms; no frequency support restriction is made on X. -/
theorem actual_halfspace_square_common_domain (r C1:ℝ) (hC1:0≤ C1):
    ∃ C : ℝ, 0 < C ∧ ∀ (lam mu : ℝ), 0 < lam → 0 < mu → ∀ (θ : ℕ → ℝ), Monotone θ →
      (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (c:Fin (M+1)→Plane) (A:Fin (M+1)→Spectrum),
      (∀ (j:Fin (M+1)) ξ,ξ-c j∉rectangle lam mu (θ j) r→A j ξ=0)→
      (∀ j z,‖(A j).inverse z‖≤ C1*kernelP lam mu (θ j) z)→
      ∀ X:Fin (M+1)→L2,(∀ j,MemLp (X j) 4 volume)→
      squareEnergy (fun j=>⇑(T (cutSymbolSpectrum (A j) (θ j) (c j)).symbol (X j)))≤
      C*(Real.log (2+(M:ℝ)))^2*squareEnergy (fun j=>⇑(X j)):=by
  obtain ⟨C,hC,HC⟩:=actual_centered_halfspace_square r C1 hC1
  refine ⟨C,hC,?_⟩
  intro lam mu hlam hmu θ hm hθ M c A hA hK X hX
  let S:=fun j:Fin (M+1)=>cutSymbolSpectrum (A j) (θ j) (c j)
  have Hseq:∀ j,∃ s:ℕ→Spectrum,Tendsto (fun n=>(s n).l2) atTop (𝓝 (X j))∧
    Tendsto (fun n=>eLpNorm ((s n).inverse-⇑(X j)) 4 volume) atTop (𝓝 0):=fun j=>mixedSpectrum_sequence (X j) (hX j)
  choose x hx2 hx4 using Hseq
  let xN:=fun n j=>(x j n).inverse
  let yN:=fun n j=>((x j n).apply (S j).symbol).inverse
  let Y:=fun j=>T (S j).symbol (X j)
  have HXN:=squareEnergy_tendsto xN (fun j=>⇑(X j)) (fun n j=>(x j n).inverse_mem4) hX hx4
  have hy:∀ j,Tendsto (fun n=>eLpNorm (yN n j-⇑(Y j)) 4 volume) atTop (𝓝 0):=by
    intro j
    have HH:=spectrum_T_L2L4_tendsto (S j) (fun n=>(x j n).l2) (X j) (hx2 j)
    have hE:∀ n,yN n j=ᵐ[volume] T (S j).symbol (x j n).l2:=by
      intro n;rw [Spectrum.T_eq]
      exact ((x j n).apply (S j).symbol).inverse_ae
    have hEq:∀ n,eLpNorm (yN n j-⇑(Y j)) 4 volume=
      eLpNorm (⇑(T (S j).symbol (x j n).l2)-⇑(Y j)) 4 volume:=fun n=>eLpNorm_congr_ae ((hE n).sub EventuallyEq.rfl)
    simp_rw [hEq]
    exact HH
  have HYN:=squareEnergy_tendsto yN (fun j=>⇑(Y j)) (fun n j=>((x j n).apply (S j).symbol).inverse_mem4)
    (fun j=>spectrum_T_mem4 (S j) (X j)) hy
  have Hn:∀ n,squareEnergy (yN n)≤ C*(Real.log (2+(M:ℝ)))^2*squareEnergy (xN n):=by
    intro n
    have HH:=HC lam mu hlam hmu θ hm hθ M c (fun j=>x j n) A hA hK
    have he:yN n=(fun j=>(((x j n).apply (A j).symbol).apply (centeredHalfspace (θ j) (c j))).inverse):=by
      funext j
      exact cutSymbol_apply_eq (A j) (x j n) (θ j) (c j)
    rw [he]
    exact HH
  exact le_of_tendsto_of_tendsto' HYN (tendsto_const_nhds.mul HXN) Hn

end
end R210.Actual

end

/-! ## R210.ActualPropFullLp -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2900000
local instance : Fact (1≤ ENNReal.ofReal (4:ℝ)):=⟨by norm_num⟩

lemma squareEnergy_congr_ae {ι:Type*} [Fintype ι] {g h:ι→Plane→ℂ}
    (H:∀ i,g i=ᵐ[volume] h i):squareEnergy g=squareEnergy h:=by
  have H':∀ᵐ x ∂(volume:Measure Plane),∀ i,g i x=h i x:=by rw [ae_all_iff];exact H
  unfold squareEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [H'] with x hx
  unfold squareProfile
  simp_rw [hx]

lemma squareEnergy_single {ι:Type*} [Fintype ι] (i:ι) (f:Plane→ℂ) (hf:MemLp f 4 volume):
    squareEnergy (fun j:ι=>if j=i then f else 0)=(eLpNorm f 4 volume).toReal^2:=by
  let g:=fun j:ι=>if j=i then f else 0
  have hg:∀ j,MemLp (g j) 4 volume:=by intro j;unfold g;split_ifs;exact hf;exact MemLp.zero
  have H:∀ x,‖vectorRoot g x‖=‖f x‖:=by
    intro x
    rw [vectorRoot_norm]
    have HS:squareProfile g x=‖f x‖^2:=by
      unfold squareProfile g
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj;simp [hj]
      · simp
    rw [HS,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hE:vectorNorm g=(eLpNorm f 4 volume).toReal:=congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (vectorRoot_mem hg).aestronglyMeasurable hf.aestronglyMeasurable (Eventually.of_forall H))
  change squareEnergy g=_
  rw [←vectorNorm_sq hg,hE]

lemma T_zero_actual (m:Symbol):T m 0=0:=(TLinear m).map_zero

lemma common_vector_to_scalar {ι:Type} [Fintype ι] (m:ι→Spectrum) {R:ℝ} (hR:0≤ R)
    (H:∀ X:ι→L2,(∀ j,MemLp (X j) 4 volume)→
      squareEnergy (fun j=>⇑(T (m j).symbol (X j)))≤ R*squareEnergy (fun j=>⇑(X j))):
    ∀ i,EndpointBound (m i).symbol 4 (ENNReal.ofReal (Real.sqrt R)):=by
  intro i f hf
  norm_num at hf ⊢
  let X:=fun j:ι=>if j=i then f else 0
  have hX:∀ j,MemLp (X j) 4 volume:=by
    intro j;unfold X;split_ifs
    · exact hf
    · exact MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  have HH:=H X hX
  have HE:squareEnergy (fun j=>⇑(X j))=squareEnergy (fun j:ι=>if j=i then (⇑f:Plane→ℂ) else 0):=by
    apply squareEnergy_congr_ae
    intro j
    unfold X
    split_ifs
    · exact EventuallyEq.rfl
    · exact Lp.coeFn_zero _ _ _
  have HE':squareEnergy (fun j=>⇑(T (m j).symbol (X j)))=
      squareEnergy (fun j:ι=>if j=i then (⇑(T (m i).symbol f):Plane→ℂ) else 0):=by
    apply squareEnergy_congr_ae
    intro j
    unfold X
    split_ifs with hj
    · subst j;exact EventuallyEq.rfl
    · rw [T_zero_actual];exact Lp.coeFn_zero _ _ _
  rw [HE,HE',squareEnergy_single i f hf,squareEnergy_single i _ (spectrum_T_mem4 (m i) f)] at HH
  have hN:0≤(eLpNorm (T (m i).symbol f) 4 volume).toReal:=ENNReal.toReal_nonneg
  have Hscalar:(eLpNorm (T (m i).symbol f) 4 volume).toReal≤ Real.sqrt R*(eLpNorm f 4 volume).toReal:=by
    by_contra! Hn
    have HP:=pow_lt_pow_left₀ Hn (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) (by norm_num:2≠0)
    rw [mul_pow,Real.sq_sqrt hR] at HP
    exact (not_le.mpr HP) HH
  have H':=ENNReal.ofReal_le_ofReal Hscalar
  rw [ENNReal.ofReal_toReal (spectrum_T_mem4 (m i) f).eLpNorm_ne_top,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at H'
  exact H'

lemma dense_core_sequence (f:PLp (ENNReal.ofReal (4:ℝ))):
    ∃ g:ℕ→endpointCore (ENNReal.ofReal (4:ℝ)), Tendsto (fun n=>(g n).val) atTop (𝓝 f):=by
  have H:∀ n,∃ g:endpointCore (ENNReal.ofReal (4:ℝ)), dist f g.val< approximationRadius n:=fun n=>
    Metric.denseRange_iff.mp (endpointCore_dense _ ENNReal.ofReal_ne_top) f _ (approximationRadius_pos n)
  choose g hg using H
  refine ⟨g,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_) approximationRadius_tendsto
  rw [←dist_eq_norm,dist_comm]
  exact (hg n).le

/-- Proposition 3.1 in full: the genuine L4 operators associated to every
actual smooth localized spectrum and every oblique centered half-space
extend to arbitrary L4 inputs and satisfy their uniform vector estimate. -/
theorem paper_R210_proposition_3_1_full (r C1:ℝ) (hC1:0≤ C1):
    ∃ C : ℝ, 0 < C ∧ ∀ (lam mu : ℝ), 0 < lam → 0 < mu → ∀ (θ : ℕ → ℝ), Monotone θ →
      (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (c:Fin (M+1)→Plane) (A:Fin (M+1)→Spectrum),
      (∀ (j:Fin (M+1)) ξ,ξ-c j∉rectangle lam mu (θ j) r→A j ξ=0)→
      (∀ j z,‖(A j).inverse z‖≤ C1*kernelP lam mu (θ j) z)→
      ∃ Op:Fin (M+1)→(PLp (ENNReal.ofReal (4:ℝ))→L[ℂ]PLp (ENNReal.ofReal (4:ℝ))),
        (∀ (j:Fin (M+1)) (f:L2) (hf:MemLp f (ENNReal.ofReal (4:ℝ)) volume),
          Op j (hf.toLp f)=ᵐ[volume] T (cutSymbolSpectrum (A j) (θ j) (c j)).symbol f) ∧
        ∀ X:Fin (M+1)→PLp (ENNReal.ofReal (4:ℝ)),
          squareEnergy (fun j=>⇑(Op j (X j)))≤ C*(Real.log (2+(M:ℝ)))^2*squareEnergy (fun j=>⇑(X j)):=by
  obtain ⟨C,hC,HC⟩:=actual_halfspace_square_common_domain r C1 hC1
  refine ⟨C,hC,?_⟩
  intro lam mu hlam hmu θ hm hθ M c A hA hK
  let S:=fun j:Fin (M+1)=>cutSymbolSpectrum (A j) (θ j) (c j)
  let R:=C*(Real.log (2+(M:ℝ)))^2
  have hR:0≤ R:=mul_nonneg hC.le (sq_nonneg _)
  have HH:=HC lam mu hlam hmu θ hm hθ M c A hA hK
  have HS:=common_vector_to_scalar S hR HH
  let Op:=fun j=>actualEndpointOperator (S j).symbol (Real.sqrt_nonneg R) (HS j)
  refine ⟨Op,fun j=>actualEndpointOperator_on_L2 (S j).symbol (Real.sqrt_nonneg R) (HS j),?_⟩
  intro X
  have HA:∀ i,∃ g:ℕ→endpointCore (ENNReal.ofReal (4:ℝ)), Tendsto (fun n=>(g n).val) atTop (𝓝 (X i)):=fun i=>dense_core_sequence (X i)
  choose G HG using HA
  let gN:=fun n i=>(G i n).val
  let yN:=fun n i=>Op i (gN n i)
  have HXe:∀ i,Tendsto (fun n=>eLpNorm (⇑(gN n i)-⇑(X i)) 4 volume) atTop (𝓝 0):=by
    intro i
    have HH:= (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n=>gN n i) (⇑(X i)) (Lp.memLp (X i))).mp
      (by simpa only [Lp.toLp_coeFn] using HG i)
    simpa using HH
  have HYe:∀ i,Tendsto (fun n=>eLpNorm (⇑(yN n i)-⇑(Op i (X i))) 4 volume) atTop (𝓝 0):=by
    intro i
    have HY:Tendsto (fun n=>yN n i) atTop (𝓝 (Op i (X i))):=(Op i).continuous.tendsto _ |>.comp (HG i)
    have HH:=(Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n=>yN n i) (⇑(Op i (X i))) (Lp.memLp _)).mp
      (by simpa only [Lp.toLp_coeFn] using HY)
    simpa using HH
  have H1:=squareEnergy_tendsto (fun n j=>⇑(gN n j)) (fun j=>⇑(X j)) (fun n j=>by simpa using Lp.memLp (gN n j))
    (fun j=>by simpa using Lp.memLp (X j)) HXe
  have H2:=squareEnergy_tendsto (fun n j=>⇑(yN n j)) (fun j=>⇑(Op j (X j))) (fun n j=>by simpa using Lp.memLp (yN n j))
    (fun j=>by simpa using Lp.memLp (Op j (X j))) HYe
  have Hn:∀ n,squareEnergy (fun j=>⇑(yN n j))≤ R*squareEnergy (fun j=>⇑(gN n j)):=by
    intro n
    let Z:=fun j=>coreL2 _ (G j n)
    have HZ:∀ j,MemLp (Z j) 4 volume:=fun j=>by simpa using coreL2_mem_p _ (G j n)
    have H0:=HH Z HZ
    have Hinput:∀ i,⇑(gN n i)=ᵐ[volume] ⇑(Z i):=fun i=>(coreL2_ae _ (G i n)).symm
    have Houtput:∀ i,⇑(yN n i)=ᵐ[volume] ⇑(T (S i).symbol (Z i)):=by
      intro i
      change ⇑(Op i (G i n).val)=ᵐ[volume] _
      unfold Op
      rw [actualEndpointOperator_on_core]
      exact endpointCoreMap_ae _ _ _
    rw [squareEnergy_congr_ae Hinput,squareEnergy_congr_ae Houtput]
    exact H0
  exact le_of_tendsto_of_tendsto' H2 (tendsto_const_nhds.mul H1) Hn

end
end R210.Actual

end

/-! ## R210.ActualManuscriptAuxiliary -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 2300000

/-- Both actual estimates in Lemma 2.1, for the original translated
rotating cutoff and its Hilbert-cut version, with the index convention
0,...,M. The C¹ compactly supported cutoff hypothesis is stronger than
the required smooth real even cutoff assumption. -/
theorem paper_R210_lemma_2_1 (β γ:Cutoff):
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      (∀ (lam mu u v:ℝ), 0 < lam → 0 < mu →∀ H (θ:ℕ→ℝ),Monotone θ→
        (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ M (f:L2),
        Integrable (fun x=>translatedMax β γ lam mu u v H θ f M x^2)∧
          (∫ x,translatedMax β γ lam mu u v H θ f M x^2)≤
          (C*(1+|u|+|v|)*Real.log (2+(M:ℝ))*‖f‖)^2) ∧
      (∀ (lam mu:ℝ), 0 < lam → 0 < mu →∀ H (θ:ℕ→ℝ),Monotone θ→
        (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ M (f:L2),
        Integrable (fun x=>convMax β γ lam mu H θ f M x^2)∧
          (∫ x,convMax β γ lam mu H θ f M x^2)≤
          (D*Real.log (2+(M:ℝ))*‖f‖)^2):=by
  obtain ⟨C,hC,HC⟩:=actual_rotating_max β γ
  obtain ⟨D,hD,HD⟩:=actual_rotating_convolution_max β γ
  exact ⟨C,D,hC,hD,HC,HD⟩

/-- A smooth symbol supported in any actual centered rectangle has compact
support in the Euclidean plane, hence gives a genuine Schwartz spectrum.
Thus the spectrum formulation of Proposition 3.1 includes every smooth
localized multiplier from the manuscript. -/
lemma rectangle_support_compact {a:Plane→ℂ} {lam mu:ℝ} (hl : 0 < lam) (hm : 0 < mu) (θ r:ℝ) (c:Plane)
    (h:∀ ξ,ξ-c∉rectangle lam mu θ r→a ξ=0):HasCompactSupport a:=by
  let R:=‖c‖+|r| *(lam+mu)
  apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) R)
  intro ξ hx
  apply h
  intro hrect
  change |tac θ (ξ-c)|≤ r*lam∧|coord θ (ξ-c)|≤ r*mu at hrect
  have H:=coord_tac_sq θ (ξ-c)
  have hsum:‖ξ-c‖≤|coord θ (ξ-c)|+|tac θ (ξ-c)|:=by
    nlinarith [norm_nonneg (ξ-c),abs_nonneg (coord θ (ξ-c)),abs_nonneg (tac θ (ξ-c)),
      sq_abs (coord θ (ξ-c)),sq_abs (tac θ (ξ-c)),mul_nonneg (abs_nonneg (coord θ (ξ-c))) (abs_nonneg (tac θ (ξ-c)))]
  have H1:|tac θ (ξ-c)|≤|r| *lam:=hrect.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hl.le)
  have H2:|coord θ (ξ-c)|≤|r| *mu:=hrect.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hm.le)
  have H3:‖ξ-c‖≤|r| *(lam+mu):=by linarith [hsum,H1,H2,mul_add |r| lam mu]
  have H4:‖ξ‖≤‖ξ-c‖+‖c‖:=by
    have H' := norm_add_le (ξ-c) c
    rwa [sub_add_cancel] at H'
  exact hx (by rw [mem_closedBall,dist_zero_right];unfold R;linarith)

def smoothRectangleSpectrum {a:Plane→ℂ} {lam mu:ℝ} (hl : 0 < lam) (hm : 0 < mu)
    (θ r:ℝ) (c:Plane) (haf:ContDiff ℝ (↑(⊤:ℕ∞)) a)
    (h:∀ ξ,ξ-c∉rectangle lam mu θ r→a ξ=0):Spectrum:=
  spectrumOfSchwartz (R493.actualSchwartzOfCompact a haf (rectangle_support_compact hl hm θ r c h))

lemma smoothRectangleSpectrum_apply {a:Plane→ℂ} {lam mu:ℝ} (hl : 0 < lam) (hm : 0 < mu)
    (θ r:ℝ) (c:Plane) (haf:ContDiff ℝ (↑(⊤:ℕ∞)) a)
    (h:∀ ξ,ξ-c∉rectangle lam mu θ r→a ξ=0) (ξ:Plane):
    smoothRectangleSpectrum hl hm θ r c haf h ξ=a ξ:=rfl

end
end R210.Actual

end
