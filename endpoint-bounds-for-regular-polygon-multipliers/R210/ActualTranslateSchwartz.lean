module

public import R210.ActualRotatingMax
public import R210.BoundaryLayer
public import R210.ActualRotatingVariation
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import R210.Basic
public import Mathlib

/-! ## R210.ActualPolygonGeometry -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

lemma frequencyComplex_norm (ξ:Plane):‖frequencyComplex ξ‖=‖ξ‖:=by
  have h1:‖frequencyComplex ξ‖^2=(ξ 0)^2+(ξ 1)^2:=by
    rw [Complex.sq_norm];simp [frequencyComplex,Complex.normSq_apply,pow_two]
  have h2:‖ξ‖^2=(ξ 0)^2+(ξ 1)^2:=by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (frequencyComplex ξ),norm_nonneg ξ]

def apothem (N:ℕ):ℝ:=Real.cos (Real.pi/(N:ℝ))
def angleStep (N:ℕ):ℝ:=2*Real.pi/(N:ℝ)
def normalAngle (N:ℕ) (α:ℝ) (j:ℤ):ℝ:=α+angleStep N*(j:ℝ)
def polygon (N:ℕ) (α:ℝ):Set Plane:={ξ|∀ j:ℤ,coord (normalAngle N α j) ξ≤apothem N}

lemma apothem_pos {N:ℕ} (hN:3≤N):0 < apothem N:=by
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0 < N)
  have hnt:2<(N:ℝ):=by exact_mod_cast (by omega:2<N)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have H:0≤Real.pi/(N:ℝ):=by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ hn]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hnt)]

lemma apothem_le_one (N:ℕ):apothem N≤1:=Real.cos_le_one _
lemma angleStep_pos {N:ℕ} (hN:0 < N):0 < angleStep N:=by unfold angleStep;positivity

lemma nearest_normal {N:ℕ} (hN:0 < N) (α t:ℝ):
    ∃ j:ℤ,|t-normalAngle N α j|≤Real.pi/(N:ℝ):=by
  let a:ℝ:=angleStep N
  have ha:0 < a:=angleStep_pos hN
  let u:ℝ:=(t-α)/a
  let j:ℤ:=⌊u+1/2⌋
  have h1:=Int.floor_le (u+1/2)
  have h2:=Int.lt_floor_add_one (u+1/2)
  change (j:ℝ)≤u+1/2 at h1
  change u+1/2<(j:ℝ)+1 at h2
  have H:|u-(j:ℝ)|≤1/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨j,?_⟩
  have E:t-normalAngle N α j=a*(u-(j:ℝ)):=by
    unfold normalAngle
    change t-(α+a*(j:ℝ))=a*(u-(j:ℝ))
    unfold u
    field_simp [ha.ne'];ring
  rw [E,abs_mul,abs_of_pos ha]
  have E':a*(1/2)=Real.pi/(N:ℝ):=by unfold a angleStep;ring
  exact (mul_le_mul_of_nonneg_left H ha.le).trans_eq E'

lemma coord_abs_le_norm (θ:ℝ) (ξ:Plane):|coord θ ξ|≤‖ξ‖:=by
  have H:=coord_tac_sq θ ξ
  nlinarith [sq_nonneg (tac θ ξ),sq_abs (coord θ ξ),norm_nonneg ξ,abs_nonneg (coord θ ξ)]

lemma polygon_closed (N:ℕ) (α:ℝ):IsClosed (polygon N α):=by
  have H:polygon N α=⋂ j:ℤ,{ξ:Plane|coord (normalAngle N α j) ξ≤apothem N}:=by ext ξ;simp [polygon]
  rw [H]
  exact isClosed_iInter (fun j=>isClosed_le (coord_continuous _) continuous_const)

lemma polygon_convex (N:ℕ) (α:ℝ):Convex ℝ (polygon N α):=by
  intro x hx y hy a b ha hb hab j
  have hx':coord (normalAngle N α j) x≤apothem N:=hx j
  have hy':coord (normalAngle N α j) y≤apothem N:=hy j
  have E:coord (normalAngle N α j) (a•x+b•y)=a*coord (normalAngle N α j) x+b*coord (normalAngle N α j) y:=by
    unfold coord;simp [PiLp.add_apply,PiLp.smul_apply];ring
  rw [E]
  calc
    _ ≤ a*apothem N+b*apothem N:=add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = _:=by rw [←add_mul,hab,one_mul]

theorem inner_disk_subset (N:ℕ) (α:ℝ):closedBall (0:Plane) (apothem N)⊆polygon N α:=by
  intro ξ hξ j
  simp only [mem_closedBall,dist_zero_right] at hξ
  exact (le_abs_self _).trans ((coord_abs_le_norm _ _).trans hξ)

theorem polygon_subset_disk {N:ℕ} (hN:3≤N) (α:ℝ):polygon N α⊆closedBall (0:Plane) 1:=by
  intro ξ hx
  have hn:0 < N:=by omega
  obtain ⟨j,hj⟩:=nearest_normal hn α (frequencyComplex ξ).arg
  have hA:=apothem_pos hN
  have hp:=Real.pi_pos
  have hn':0<(N:ℝ):=by exact_mod_cast hn
  have hP:Real.pi/(N:ℝ)≤Real.pi:=by rw [div_le_iff₀ hn'];nlinarith [show (1:ℝ)≤N by exact_mod_cast (by omega:1≤N)]
  have hcos:apothem N≤Real.cos (normalAngle N α j-(frequencyComplex ξ).arg):=by
    unfold apothem
    have H:|normalAngle N α j-(frequencyComplex ξ).arg|≤Real.pi/(N:ℝ):=by rwa [abs_sub_comm]
    have G:=Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _,H.trans hP⟩ ⟨by positivity,hP⟩ H
    rwa [Real.cos_abs] at G
  have H:=hx j
  rw [coord_cos,frequencyComplex_norm] at H
  have H1:‖ξ‖*apothem N≤apothem N:=(mul_le_mul_of_nonneg_left hcos (norm_nonneg _)).trans H
  rw [mem_closedBall,dist_zero_right]
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) hA]

lemma polygon_compact {N:ℕ} (hN:3≤N) (α:ℝ):IsCompact (polygon N α):=
  (isCompact_closedBall _ _).of_isClosed_subset (polygon_closed N α) (polygon_subset_disk hN α)

lemma coord_periodic (θ:ℝ) (j:ℤ) (ξ:Plane):coord (θ+j*(2*Real.pi)) ξ=coord θ ξ:=by
  unfold coord
  rw [Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

lemma normalAngle_mod {N:ℕ} (hN:0 < N) (α:ℝ) (j:ℤ):
    normalAngle N α j=normalAngle N α (j%(N:ℤ))+(j/(N:ℤ):ℤ)*(2*Real.pi):=by
  have h:=Int.emod_add_mul_ediv j (N:ℤ)
  have hreal:((j%(N:ℤ):ℤ):ℝ)+(N:ℝ)*((j/(N:ℤ):ℤ):ℝ)=(j:ℝ):=by exact_mod_cast h
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  unfold normalAngle angleStep
  field_simp [hn.ne']
  linear_combination -(2*Real.pi)*hreal

lemma polygon_finite {N:ℕ} (hN:0 < N) (α:ℝ):
    polygon N α={ξ|∀ j:Fin N,coord (normalAngle N α j.val) ξ≤apothem N}:=by
  ext ξ
  constructor
  · exact fun h j=>h _
  · intro h j
    let k:=j%(N:ℤ)
    have hn:0<(N:ℤ):=by exact_mod_cast hN
    have hk0:0≤k:=Int.emod_nonneg _ hn.ne'
    have hk:k<(N:ℤ):=Int.emod_lt_of_pos _ hn
    let i:Fin N:=⟨k.toNat,by exact_mod_cast (Int.toNat_lt (by omega)).mpr hk⟩
    have he:(i.val:ℤ)=k:=Int.toNat_of_nonneg hk0
    have H:=h i
    rw [he] at H
    rw [normalAngle_mod hN α j,coord_periodic]
    exact H

def polygonSymbol (N:ℕ) (α:ℝ):Symbol:=⟨(polygon N α).indicator (fun _=>1),
    measurable_const.indicator (polygon_closed N α).measurableSet,
    ⟨1,fun ξ=>by by_cases h:ξ∈polygon N α;simp [h];simp [h]⟩⟩

lemma polygonSymbol_compact {N:ℕ} (hN:3≤N) (α:ℝ):CompactFrequency (polygonSymbol N α):=
  ⟨1,fun ξ hξ=>by change (polygon N α).indicator (fun _=> (1:ℂ)) ξ=0; exact Set.indicator_of_notMem (fun h=>hξ (polygon_subset_disk hN α h)) _⟩

end
end R210.Actual

end

/-! ## R210.ActualPolygonEdges -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def vertex (N:ℕ) (α:ℝ) (j:ℤ):Plane:=normal (normalAngle N α j+Real.pi/(N:ℝ))

lemma coord_normal (a b:ℝ):coord a (normal b)=Real.cos (b-a):=by
  unfold coord normal
  simp [Real.cos_sub]

lemma vertex_mem_polygon {N:ℕ} (hN:3≤N) (α:ℝ) (j:ℤ):vertex N α j∈polygon N α:=by
  intro k
  unfold vertex
  rw [coord_normal]
  let d:=j-k
  let r:=d%(N:ℤ)
  let q:=d/(N:ℤ)
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have hnI:0<(N:ℤ):=by exact_mod_cast (by omega:0<N)
  have hr0:0≤r:=Int.emod_nonneg _ hnI.ne'
  have hrN:r<(N:ℤ):=Int.emod_lt_of_pos _ hnI
  have hdR:(d:ℝ)=(r:ℝ)+(N:ℝ)*(q:ℝ):=by
    exact_mod_cast (Int.emod_add_mul_ediv d (N:ℤ)).symm
  have E:normalAngle N α j+Real.pi/(N:ℝ)-normalAngle N α k=
      (2*(r:ℝ)+1)*Real.pi/(N:ℝ)+(q:ℝ)*(2*Real.pi):=by
    unfold normalAngle angleStep
    have HD:(d:ℝ)=(j:ℝ)-(k:ℝ):=by exact_mod_cast rfl
    field_simp [hn.ne']
    linear_combination 2*Real.pi*(hdR-HD)
  rw [E,Real.cos_add_int_mul_two_pi]
  let v:ℝ:=(2*(r:ℝ)+1)*Real.pi/(N:ℝ)
  let a:=Real.pi/(N:ℝ)
  have hR0:0≤(r:ℝ):=by exact_mod_cast hr0
  have hRN:(r:ℝ)+1≤N:=by exact_mod_cast (by omega:r+1≤(N:ℤ))
  have ha:0<a:=div_pos Real.pi_pos hn
  have hv:a≤v:=by
    unfold a v
    apply div_le_div_of_nonneg_right _ hn.le
    nlinarith [mul_nonneg hR0 Real.pi_pos.le]
  have hv':v≤2*Real.pi-a:=by
    unfold a v
    apply (div_le_iff₀ hn).mpr
    have H:(2*Real.pi-Real.pi/(N:ℝ))*(N:ℝ)=(2*(N:ℝ)-1)*Real.pi:=by field_simp <;> ring
    rw [H];nlinarith [mul_nonneg (show 0≤(N:ℝ)-(r:ℝ)-1 by linarith) Real.pi_pos.le]
  have haπ:a≤Real.pi:=by unfold a;apply (div_le_iff₀ hn).mpr;nlinarith [show (1:ℝ)≤N by exact_mod_cast (by omega:1≤N)]
  change Real.cos v≤Real.cos a
  rcases le_total v Real.pi with h|h
  · exact Real.strictAntiOn_cos.antitoneOn ⟨ha.le,haπ⟩ ⟨ha.le.trans hv,h⟩ hv
  · have H:a≤2*Real.pi-v:=by linarith
    have H':2*Real.pi-v≤Real.pi:=by linarith
    have HC:=Real.strictAntiOn_cos.antitoneOn ⟨ha.le,haπ⟩ ⟨ha.le.trans H,H'⟩ H
    rwa [show 2*Real.pi-v=-v+2*Real.pi by ring,Real.cos_add_two_pi,Real.cos_neg] at HC

lemma vertex_previous (N:ℕ) (α:ℝ) (j:ℤ):
    vertex N α (j-1)=normal (normalAngle N α j-Real.pi/(N:ℝ)):=by
  unfold vertex normalAngle angleStep
  congr 1
  push_cast
  ring

lemma vertex_coord_current (N:ℕ) (α:ℝ) (j:ℤ):
    coord (normalAngle N α j) (vertex N α j)=apothem N:=by
  unfold vertex apothem
  rw [coord_normal]
  congr 1;ring

lemma vertex_coord_previous (N:ℕ) (α:ℝ) (j:ℤ):
    coord (normalAngle N α j) (vertex N α (j-1))=apothem N:=by
  rw [vertex_previous,coord_normal]
  unfold apothem
  rw [show normalAngle N α j-Real.pi/(N:ℝ)-normalAngle N α j= -(Real.pi/(N:ℝ)) by ring,Real.cos_neg]

def edgeLeft (N:ℕ) (α:ℝ) (j:ℤ):ℝ:=vertex N α j 0
def edgeRight (N:ℕ) (α:ℝ) (j:ℤ):ℝ:=vertex N α (j-1) 0

lemma edge_length (N:ℕ) (α:ℝ) (j:ℤ):
    edgeRight N α j-edgeLeft N α j=2*Real.sin (normalAngle N α j)*Real.sin (Real.pi/(N:ℝ)):=by
  unfold edgeRight edgeLeft
  rw [vertex_previous]
  unfold vertex normal
  simp [Real.cos_add,Real.cos_sub]
  ring

lemma edge_length_pos {N:ℕ} (hN:3≤N) (α:ℝ) (j:ℤ) (h:0<Real.sin (normalAngle N α j)):
    edgeLeft N α j<edgeRight N α j:=by
  have ha:0<Real.pi/(N:ℝ):=by positivity
  have ha':Real.pi/(N:ℝ)<Real.pi:=by
    have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
    rw [div_lt_iff₀ hn]
    nlinarith [show (1:ℝ)<N by exact_mod_cast (by omega:1<N),Real.pi_pos]
  have H:=Real.sin_pos_of_pos_of_lt_pi ha ha'
  have E:=edge_length N α j
  nlinarith [mul_pos h H]

/-- Actual vertical section of the regular polygon between two neighboring
vertices on its upper boundary. The proof uses the actual convex hull
segment between the two vertices and a point in the inscribed disk. -/
theorem actual_edge_membership {N:ℕ} (hN:3≤N) (α:ℝ) (j:ℤ)
    (hθ:0<Real.sin (normalAngle N α j)) (ξ:Plane)
    (hx:ξ 0∈Icc (edgeLeft N α j) (edgeRight N α j))
    (hxA:|ξ 0|≤apothem N) (hy:0≤ξ 1):
    ξ∈polygon N α↔coord (normalAngle N α j) ξ≤apothem N:=by
  constructor
  · exact fun h=>h j
  · intro h
    let L:=edgeLeft N α j
    let R:=edgeRight N α j
    let lam:ℝ:=(ξ 0-L)/(R-L)
    have hLR:L<R:=edge_length_pos hN α j hθ
    have hlam0:0≤lam:=div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hLR).le
    have hlam1:lam≤1:=(div_le_one (sub_pos.mpr hLR)).mpr (by change ξ 0-L≤R-L;linarith [hx.2])
    let U:=((1-lam)•vertex N α j+lam•vertex N α (j-1):Plane)
    have hU:U∈polygon N α:=(polygon_convex N α) (vertex_mem_polygon hN α j) (vertex_mem_polygon hN α (j-1))
      (by linarith) hlam0 (by ring)
    have hUx:U 0=ξ 0:=by
      unfold U
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      change (1-lam)*L+lam*R=ξ 0
      unfold lam
      field_simp [(sub_pos.mpr hLR).ne']
      ring
    have hUc:coord (normalAngle N α j) U=apothem N:=by
      unfold U coord
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      have H:=vertex_coord_current N α j
      have H':=vertex_coord_previous N α j
      unfold coord at H H'
      linear_combination (1-lam)*H+lam*H'
    have hUy:ξ 1≤U 1:=by
      unfold coord at h hUc
      rw [hUx] at hUc
      exact le_of_mul_le_mul_right (by linarith : ξ 1*Real.sin (normalAngle N α j)≤U 1*Real.sin (normalAngle N α j)) hθ
    let B:Plane:=!₂[ξ 0,0]
    have hb:B∈polygon N α:=inner_disk_subset N α (by
      rw [mem_closedBall,dist_zero_right]
      have HB:‖B‖^2=(ξ 0)^2:=by rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [B,Real.norm_eq_abs,sq_abs]
      nlinarith [sq_abs (ξ 0),norm_nonneg B,abs_nonneg (ξ 0),apothem_pos hN])
    by_cases HU:U 1=0
    · have HE:ξ=B:=by apply PiLp.ext;intro k;fin_cases k <;> simp [B] <;> linarith
      rwa [HE]
    have hUpos:0<U 1:=lt_of_le_of_ne (hy.trans hUy) (Ne.symm HU)
    let t:ℝ:=ξ 1/U 1
    have ht0:0≤t:=div_nonneg hy hUpos.le
    have ht1:t≤1:=(div_le_one hUpos).mpr hUy
    have HE:ξ=(1-t)•B+t•U:=by
      apply PiLp.ext;intro k
      fin_cases k
      · simp [PiLp.add_apply,PiLp.smul_apply,B,hUx];ring
      · simp [PiLp.add_apply,PiLp.smul_apply,B,t];field_simp [HU]
    rw [HE]
    exact (polygon_convex N α) hb hU (by linarith) ht0 (by ring)

end
end R210.Actual

end

/-! ## R210.ActualBand -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 2000000

/-- A genuine integrable bounded frequency function, not an abstract Hilbert
transform model. These functions include all Fourier-Schwartz data and
bounded compact-frequency cutoffs of it. -/
structure Spectrum where
  fn:Plane→ℂ
  meas:Measurable fn
  int:Integrable fn
  bound:∃ C:ℝ,∀ x,‖fn x‖≤C
instance : CoeFun Spectrum (fun _=>Plane→ℂ):=⟨Spectrum.fn⟩

lemma Spectrum.mem2 (s:Spectrum):MemLp s.fn 2 volume:=by
  obtain ⟨C,hC⟩:=s.bound
  rw [memLp_two_iff_integrable_sq_norm s.meas.aestronglyMeasurable]
  apply (s.int.norm.const_mul C).mono' (s.meas.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def Spectrum.inverse (s:Spectrum):Plane→ℂ:=𝓕⁻ s.fn
def Spectrum.l2 (s:Spectrum):L2:=F.symm (s.mem2.toLp s.fn)
def Spectrum.product (s t:Spectrum):Spectrum:=⟨R248.Actual.convolution s.fn t.fn,by
    exact ((s.meas.comp measurable_snd).mul (t.meas.comp (by fun_prop:Measurable (fun z:Plane×Plane=>z.1-z.2)))).stronglyMeasurable.integral_prod_right'.measurable,
  R248.Actual.convolution_integrable s.int s.meas t.int t.meas,by
    obtain ⟨C,hC⟩:=s.bound
    exact ⟨C*∫ y,‖t y‖,R248.Actual.convolution_bound_of_kernel hC t.int⟩⟩

def Spectrum.apply (m:Symbol) (s:Spectrum):Spectrum:=⟨fun x=>m x*s x,m.meas.mul s.meas,by
    obtain ⟨C,hC⟩ := m.bounded
    exact s.int.bdd_mul m.meas.aestronglyMeasurable (Filter.Eventually.of_forall hC),by
    obtain ⟨C,hC⟩:=m.bounded;obtain ⟨D,hD⟩:=s.bound
    exact ⟨C*D,fun x=>by rw [norm_mul];exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩⟩

def Spectrum.reflectConj (s:Spectrum):Spectrum:=⟨fun x=>star (s (-x)),
    continuous_star.measurable.comp (s.meas.comp measurable_neg),by
      have H:=s.int.comp_neg
      exact H.norm.mono' (by exact (continuous_star.measurable.comp (s.meas.comp measurable_neg)).aestronglyMeasurable) (by filter_upwards; simp),by
      obtain ⟨C,hC⟩:=s.bound;exact ⟨C,fun x=>by simpa using hC (-x)⟩⟩

lemma Spectrum.inverse_continuous (s:Spectrum):Continuous s.inverse:=R493.fupInverse_continuous s.int
lemma Spectrum.inverse_ae (s:Spectrum):s.inverse=ᵐ[volume] s.l2:=R493.fupInverse_ae s.int s.mem2
lemma Spectrum.inverse_mem2 (s:Spectrum):MemLp s.inverse 2 volume:=(Lp.memLp s.l2).ae_eq s.inverse_ae.symm
lemma Spectrum.inverse_bound (s:Spectrum) (x:Plane):‖s.inverse x‖≤∫ ξ,‖s ξ‖:=by
  unfold Spectrum.inverse
  rw [Real.fourierInv_eq']
  apply norm_integral_le_of_norm_le s.int.norm
  filter_upwards with ξ
  simp [norm_smul,Complex.norm_exp]
lemma Spectrum.inverse_mem4 (s:Spectrum):MemLp s.inverse 4 volume:=bandlimited_Lp4 s.inverse_mem2 s.inverse_bound

lemma Spectrum.T_eq (m:Symbol) (s:Spectrum):T m s.l2=(s.apply m).l2:=by
  apply F.injective
  rw [T_fourier]
  rw [show F s.l2=s.mem2.toLp s.fn from F.apply_symm_apply _]
  change frequency m (s.mem2.toLp s.fn)=F (F.symm _)
  rw [F.apply_symm_apply]
  apply Lp.ext
  filter_upwards [frequency_ae m (s.mem2.toLp s.fn),s.mem2.coeFn_toLp,(s.apply m).mem2.coeFn_toLp] with x h1 h2 h3
  rw [h1,h2,h3];rfl

lemma Spectrum.inverse_product (s t:Spectrum) (x:Plane):(s.product t).inverse x=s.inverse x*t.inverse x:=
  inverse_convolution s.int s.meas t.int t.meas x

lemma Spectrum.inverse_reflectConj (s:Spectrum) (x:Plane):s.reflectConj.inverse x=star (s.inverse x):=
  (actual_inv_conj s.fn x).symm

lemma Spectrum.inverse_eq_ae (s t:Spectrum) (h:s.fn=ᵐ[volume] t.fn):s.inverse=t.inverse:=by
  funext x
  rw [Spectrum.inverse,Spectrum.inverse,Real.fourierInv_eq',Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [h] with ξ hh;rw [hh]

lemma Spectrum.product_support {s t:Spectrum} {A B:Set Plane}
    (ha:∀ x,x∉A→s x=0) (hb:∀ x,x∉B→t x=0):
    ∀ x,x∉A+B→s.product t x=0:=by
  intro x hx
  change (∫ y,s y*t (x-y))=0
  have H:∀ y,s y*t (x-y)=0:=by
    intro y
    by_cases hy:y∈A
    · have hz:x-y∉B:=by
        intro hz
        apply hx
        exact ⟨y,hy,x-y,hz,by change y+(x-y)=x;rw [sub_eq_add_neg,add_comm x (-y),←add_assoc,add_neg_cancel,zero_add]⟩
      rw [hb _ hz,mul_zero]
    · rw [ha _ hy,zero_mul]
  simp [H]

lemma Spectrum.apply_support (m:Symbol) (s:Spectrum) {A:Set Plane}
    (h:∀ x,x∉A→m x=0):∀ x,x∉A→s.apply m x=0:=by
  intro x hx
  change m x*s x=0
  rw [h x hx,zero_mul]

lemma Spectrum.reflect_support (s:Spectrum) {A:Set Plane}
    (h:∀ x,x∉A→s x=0):∀ x,x ∉ -A→s.reflectConj x=0:=by
  intro x hx
  change star (s (-x))=0
  rw [h _ (by simpa using hx),star_zero]

end
end R210.Actual

end

/-! ## R210.ActualFourierDerivative -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex VectorFourier
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def spectrumOfSchwartz (s:𝓢(Plane,ℂ)):Spectrum:=⟨s,s.continuous.measurable,s.integrable,⟨_,SchwartzMap.norm_le_seminorm ℝ s⟩⟩

def axis (i:Fin 2):Plane:=EuclideanSpace.single i 1
lemma axis_inner (x:Plane) (i:Fin 2):inner ℝ x (axis i)=x i:=by
  rw [real_inner_comm]
  simp [axis,PiLp.inner_apply]

def specPartial (i:Fin 2) (s:𝓢(Plane,ℂ)):𝓢(Plane,ℂ):=LineDeriv.lineDerivOp (axis i) s

lemma inverse_fourier_eq_neg (s:Plane→ℂ) (x:Plane):𝓕⁻ s x=𝓕 s (-x):=by
  rw [Real.fourierInv_eq',Real.fourier_eq']
  congr 1;funext ξ
  rw [inner_neg_right]
  congr 2;push_cast;ring

/-- A genuine inverse-Fourier differentiation identity for actual smooth
rapidly decaying symbols, derived from Mathlib's derivative theorem. -/
lemma actual_inverse_partial (s:𝓢(Plane,ℂ)) (i:Fin 2) (x:Plane):
    (spectrumOfSchwartz (specPartial i s)).inverse x =
      ((↑(-2*Real.pi*x i):ℂ)*Complex.I)*(spectrumOfSchwartz s).inverse x:=by
  have hF:=Real.fourier_fderiv s.integrable s.differentiable
    (SchwartzMap.fderivCLM ℂ Plane ℂ s).integrable
  have H:=congrFun hF (-x)
  have HH:=congrArg (fun F:Plane→L[ℝ]ℂ=>F (axis i)) H
  unfold Spectrum.inverse
  change 𝓕⁻ (⇑(specPartial i s)) x= _ * 𝓕⁻ (⇑s) x
  rw [inverse_fourier_eq_neg,inverse_fourier_eq_neg]
  rw [Real.fourier_eq'] at HH ⊢
  have hInt:Integrable (fun v:Plane=>Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I) • (fderiv ℝ s v)):=by
    apply (SchwartzMap.fderivCLM ℂ Plane ℂ s).integrable.norm.mono' (by
      exact ((show Continuous (fun v:Plane=>Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I)) from by fun_prop).measurable.smul (SchwartzMap.fderivCLM ℂ Plane ℂ s).continuous.measurable).aestronglyMeasurable)
    filter_upwards with v
    simp [norm_smul,Complex.norm_exp,SchwartzMap.fderivCLM_apply]
  change (∫ v:Plane,Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I) • fderiv ℝ s v) (axis i)=fourierSMulRight (-innerSL ℝ) (𝓕 (⇑s)) (-x) (axis i) at HH
  rw [ContinuousLinearMap.integral_apply hInt] at HH
  have E:∀ v:Plane,(Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I) • fderiv ℝ s v) (axis i)=
      Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I) • specPartial i s v:=by
    intro v
    simp [specPartial,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp_rw [E] at HH
  rw [fourierSMulRight_apply] at HH
  have hinner:((-innerSL ℝ) (-x)) (axis i)=x i:=by
    change -(inner ℝ (-x) (axis i))=x i
    rw [inner_neg_left,neg_neg,axis_inner]
  rw [hinner] at HH
  rw [HH]
  push_cast
  simp [smul_eq_mul]
  ring

def partialIter (i:Fin 2) : ℕ→𝓢(Plane,ℂ)→𝓢(Plane,ℂ)
  | 0,s=>s
  | k+1,s=>specPartial i (partialIter i k s)

lemma actual_inverse_partial_iter (s:𝓢(Plane,ℂ)) (i:Fin 2) (k:ℕ) (x:Plane):
    (spectrumOfSchwartz (partialIter i k s)).inverse x =
      ((↑(-2*Real.pi*x i):ℂ)*Complex.I)^k*(spectrumOfSchwartz s).inverse x:=by
  induction k with
  | zero=>simp [partialIter]
  | succ k ih=>rw [partialIter,actual_inverse_partial,ih,pow_succ];ring

lemma actual_partial_moment (s:𝓢(Plane,ℂ)) (i:Fin 2) (k:ℕ) (x:Plane):
    (2*Real.pi*|x i|)^k*‖(spectrumOfSchwartz s).inverse x‖≤∫ ξ,‖partialIter i k s ξ‖:=by
  have H:=(spectrumOfSchwartz (partialIter i k s)).inverse_bound x
  rw [actual_inverse_partial_iter,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity:0≤(2:ℝ)),abs_of_nonneg Real.pi_pos.le] at H
  exact H
end
end R210.Actual

end

/-! ## R210.ActualKernelWeight -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Matrix
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

def weightScale (x:Plane):ℝ:=1 + |x 0| + |x 1|
def weight (x:Plane):ℝ:=(weightScale x)^(-6:ℤ)
def weightMoment (x:Plane):ℝ:=weight x*(weightScale x)^2

lemma scale_ge_one (x:Plane):1≤weightScale x:=by unfold weightScale;linarith [abs_nonneg (x 0),abs_nonneg (x 1)]
lemma scale_ge_norm (x:Plane):1+‖x‖≤weightScale x:=by
  have hS:‖x‖≤|x 0| + |x 1|:=by
    have h:=PiLp.norm_sq_eq_of_L2 (fun _:Fin 2=>ℝ) x
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs,sq_abs] at h
    nlinarith [norm_nonneg x,abs_nonneg (x 0),abs_nonneg (x 1),sq_abs (x 0),sq_abs (x 1),mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
  unfold weightScale;linarith

lemma weight_positive (x:Plane):0<weight x:=zpow_pos (by linarith [scale_ge_one x]) _
lemma weight_continuous :Continuous weight:=by
  unfold weight
  apply Continuous.zpow₀ (by unfold weightScale;fun_prop)
  intro x
  exact Or.inl (by linarith [scale_ge_one x])
lemma weightMoment_continuous :Continuous weightMoment:=by unfold weightMoment;exact weight_continuous.mul (by unfold weightScale;fun_prop)

lemma weightMoment_eq (x:Plane):weightMoment x=(weightScale x)^(-4:ℤ):=by
  unfold weightMoment weight
  have hn:weightScale x≠0:=by linarith [scale_ge_one x]
  rw [←zpow_natCast (weightScale x) 2,←zpow_add₀ hn];norm_num

lemma weightMoment_integrable :Integrable weightMoment:=by
  have H:Integrable (fun x:Plane=>(1+‖x‖)^(-4:ℝ)) volume:=integrable_one_add_norm (by simp [Plane,R493.DVec];norm_num)
  apply H.mono' weightMoment_continuous.aestronglyMeasurable
  filter_upwards with x
  rw [weightMoment_eq,Real.norm_eq_abs,abs_of_pos (zpow_pos (by linarith [scale_ge_one x]) _),←Real.rpow_intCast]
  norm_num
  exact inv_anti₀ (by positivity : 0 < (1 + ‖x‖)^4)
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖x‖) (scale_ge_norm x) 4)

lemma weight_integrable :Integrable weight:=by
  apply weightMoment_integrable.mono' weight_continuous.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (weight_positive x),weightMoment]
  exact le_mul_of_one_le_right (weight_positive x).le (by nlinarith [scale_ge_one x])

def shiftMatrix (lam mu θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![-Real.sin θ/lam,Real.cos θ/mu;Real.cos θ/lam,Real.sin θ/mu]
def shiftLinear (lam mu θ:ℝ):Plane→ₗ[ℝ]Plane:=Matrix.toEuclideanLin (shiftMatrix lam mu θ)
lemma shiftLinear_apply (lam mu θ:ℝ) (x:Plane):shiftLinear lam mu θ x=shift lam mu θ (x 0) (x 1):=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [shiftLinear,Matrix.toLpLin_apply,shiftMatrix,shift,normal,tangent,Matrix.mulVec,dotProduct,Fin.sum_univ_two,div_eq_mul_inv] <;> ring

lemma shiftLinear_det {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ):
    LinearMap.det (shiftLinear lam mu θ)=-(lam*mu)⁻¹:=by
  rw [shiftLinear,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,Matrix.det_fin_two]
  simp [shiftMatrix]
  calc
    _ = -(Real.cos θ^2+Real.sin θ^2)*(lam*mu)⁻¹:=by simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring
    _ = _:=by rw [Real.cos_sq_add_sin_sq];ring

lemma shiftLinear_map {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ):
    Measure.map (shiftLinear lam mu θ) (volume:Measure Plane)=ENNReal.ofReal (lam*mu) • volume:=by
  have hd:=shiftLinear_det hlam hmu θ
  have hne:LinearMap.det (shiftLinear lam mu θ)≠0:=by rw [hd];exact neg_ne_zero.mpr (inv_ne_zero (mul_pos hlam hmu).ne')
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne,hd,inv_neg,inv_inv,abs_neg,abs_of_pos (mul_pos hlam hmu)]

lemma coord_shift (lam mu θ:ℝ) (x:Plane):
    coord θ (shiftLinear lam mu θ x)=x 1/mu:=by
  rw [shiftLinear_apply]
  unfold coord shift tangent normal
  simp [PiLp.add_apply,PiLp.smul_apply]
  have h:=Real.cos_sq_add_sin_sq θ
  calc
    _ = (x 1/mu)*(Real.cos θ^2+Real.sin θ^2):=by ring
    _ = _:=by rw [h,mul_one]

lemma tac_shift (lam mu θ:ℝ) (x:Plane):
    tac θ (shiftLinear lam mu θ x)=x 0/lam:=by
  rw [shiftLinear_apply]
  unfold tac shift tangent normal
  simp [PiLp.add_apply,PiLp.smul_apply]
  have h:=Real.cos_sq_add_sin_sq θ
  calc
    _ = (x 0/lam)*(Real.cos θ^2+Real.sin θ^2):=by ring
    _ = _:=by rw [h,mul_one]

def kernelP (lam mu θ:ℝ) (z:Plane):ℝ:=lam*mu*(1+lam * |tac θ z| + mu * |coord θ z|)^(-6:ℤ)
lemma kernelP_change {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ) (x:Plane):
    kernelP lam mu θ (shiftLinear lam mu θ x)=lam*mu*weight x:=by
  unfold kernelP weight weightScale
  rw [coord_shift,tac_shift,abs_div,abs_div,abs_of_pos hlam,abs_of_pos hmu]
  rw [mul_div_cancel₀ _ hlam.ne',mul_div_cancel₀ _ hmu.ne']

lemma kernelP_continuous {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ):Continuous (kernelP lam mu θ):=by
  unfold kernelP
  apply continuous_const.mul
  apply Continuous.zpow₀
  · exact (continuous_const.add (continuous_const.mul (tac_continuous θ).abs)).add
      (continuous_const.mul (coord_continuous θ).abs)
  · intro x
    exact Or.inl (by positivity)

lemma kernelP_integral_change {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (θ:ℝ) (g:Plane→ℝ) (hg:Measurable g):
    (∫ z,kernelP lam mu θ z*g z)=∫ x,weight x*g (shiftLinear lam mu θ x):=by
  have hc:0 < lam*mu:=mul_pos hlam hmu
  have H:=integral_map (shiftLinear lam mu θ).continuous_of_finiteDimensional.measurable.aemeasurable
    (((kernelP_continuous hlam hmu θ).measurable.mul hg).aestronglyMeasurable :
      AEStronglyMeasurable (fun z=>kernelP lam mu θ z*g z) (Measure.map (shiftLinear lam mu θ) volume))
  rw [shiftLinear_map hlam hmu θ,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul] at H
  have H1 : (lam*mu)*(∫ z,kernelP lam mu θ z*g z) =
      ∫ x,kernelP lam mu θ (shiftLinear lam mu θ x)*g (shiftLinear lam mu θ x) := H
  have hE : (fun x => kernelP lam mu θ (shiftLinear lam mu θ x)*g (shiftLinear lam mu θ x)) =
      (fun x => (lam*mu)*(weight x*g (shiftLinear lam mu θ x))) := by
    funext x
    rw [kernelP_change hlam hmu θ, mul_assoc]
  rw [hE,integral_const_mul] at H1
  exact mul_left_cancel₀ hc.ne' H1

end
end R210.Actual

end

/-! ## R210.ActualKernelDecay -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Uniform sixth-order kernel decay for a genuine Fourier multiplier.
The input bounds are ordinary L¹ bounds of derivatives of the real symbol. -/
theorem actual_kernel_decay (s:𝓢(Plane,ℂ)) {B:ℝ} (hB:0≤B)
    (h0:(∫ ξ,‖s ξ‖)≤B) (h6:∀ i:Fin 2,(∫ ξ,‖partialIter i 6 s ξ‖)≤B) :
    ∀ x,‖(spectrumOfSchwartz s).inverse x‖≤729*B*weight x:=by
  intro x
  let a:=max 1 (max |x 0| |x 1|)
  have ha:0<a:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha1:1≤a:=le_max_left _ _
  have ha0:|x 0|≤a:=(le_max_left _ _).trans (le_max_right _ _)
  have ha2:|x 1|≤a:=(le_max_right _ _).trans (le_max_right _ _)
  have hScale:weightScale x≤3*a:=by unfold weightScale;linarith
  have hPoint: a^6*‖(spectrumOfSchwartz s).inverse x‖≤B:=by
    unfold a
    rcases le_total (max |x 0| |x 1|) 1 with H|H
    · rw [max_eq_left H,one_pow,one_mul];exact ((spectrumOfSchwartz s).inverse_bound x).trans h0
    · rw [max_eq_right H]
      have hPi:1≤2*Real.pi:=by linarith [Real.pi_gt_three]
      have hI (i:Fin 2):|x i|^6*‖(spectrumOfSchwartz s).inverse x‖≤B:=by
        have H1:|x i|≤2*Real.pi*|x i|:=le_mul_of_one_le_left (abs_nonneg _) hPi
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) H1 6) (norm_nonneg _)).trans
          ((actual_partial_moment s i 6 x).trans (h6 i))
      rcases le_total |x 0| |x 1| with hh|hh
      · rw [max_eq_right hh];exact hI 1
      · rw [max_eq_left hh];exact hI 0
  have hWeight:0<weightScale x:=by linarith [scale_ge_one x]
  have H1:(weightScale x)^6*‖(spectrumOfSchwartz s).inverse x‖≤729*B:=by
    have HH:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hWeight.le hScale 6) (norm_nonneg ((spectrumOfSchwartz s).inverse x))
    calc
      _≤(3*a)^6*‖(spectrumOfSchwartz s).inverse x‖:=HH
      _=729*(a^6*‖(spectrumOfSchwartz s).inverse x‖):=by ring
      _≤729*B:=mul_le_mul_of_nonneg_left hPoint (by norm_num)
  unfold weight
  rw [show (-6:ℤ)= -(6:ℤ) by decide,zpow_neg]
  change ‖(spectrumOfSchwartz s).inverse x‖≤729*B*(weightScale x^6)⁻¹
  rw [←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hWeight _)).mpr (by simpa [mul_comm] using H1)

end
end R210.Actual

end

/-! ## R210.ActualArcOverlap -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2500000

/-- Actual arc cells (their ambient objects are subsets of the Euclidean
frequency plane, not the list of previously computed overlap counts). -/
structure ArcCells (M:ℕ) (δ b B C:ℝ) where
  left:Fin M→ℝ
  right:Fin M→ℝ
  hWidth:∀ i,b*δ≤right i-left i
  hWidth' :∀ i,right i-left i≤B*δ
  hDisjoint:∀ i j,i≠j→ right i≤left j∨ right j≤left i
  hLeft:∀ i,-1<left i
  hRight:∀ i,right i<1
  cell:Fin M→Set Plane
  hCell:∀ i x,x∈cell i→ x 0∈Icc (left i) (right i)∧ |x 1-R210.upperArc (x 0)|≤C*δ^2

def ArcCells.center {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) (i:Fin M):ℝ:=(E.left i+E.right i)/2

lemma ArcCells.center_distance {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) (i j:Fin M) (hij:i≠j) (hbd:0≤b*δ):
    b*δ≤|E.center i-E.center j|:=by
  obtain h|h:=E.hDisjoint i j hij
  · rw [abs_of_nonpos (by unfold ArcCells.center;linarith [E.hWidth i,E.hWidth j])]
    unfold ArcCells.center;linarith [E.hWidth i,E.hWidth j]
  · rw [abs_of_nonneg (by unfold ArcCells.center;linarith [E.hWidth i,E.hWidth j])]
    unfold ArcCells.center;linarith [E.hWidth i,E.hWidth j]

lemma ArcCells.center_close {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) {i:Fin M} {x:Plane} (hx:x∈E.cell i):
    |E.center i-x 0|≤B*δ/2:=by
  obtain ⟨H,_⟩:=E.hCell _ _ hx
  unfold ArcCells.center
  exact abs_le.mpr ⟨by linarith [H.1,H.2,E.hWidth' i],by linarith [H.1,H.2,E.hWidth' i]⟩

lemma ArcCells.x_sq {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) {i:Fin M} {x:Plane} (hx:x∈E.cell i):
    (x 0)^2<1:=by
  have H:= (E.hCell _ _ hx).1
  have hL:=E.hLeft i
  have hR:=E.hRight i
  have h1:-1<x 0:=hL.trans_le H.1
  have h2:x 0<1:=H.2.trans_lt hR
  nlinarith [mul_pos (sub_pos.mpr h2) (by linarith:0<x 0+1)]

/-- Packing of separated centers in a bounded real window, using actual
Lebesgue measure of disjoint open intervals. -/
theorem separated_window_card {ι:Type*} [DecidableEq ι] (s:Finset ι) (r:ι→ℝ) {Δ W a:ℝ}
    (hΔ:0 < Δ) (hW:0≤W)
    (hsep:∀ i ∈ s,∀ j ∈ s,i≠j→ Δ≤|r i-r j|)
    (hw:∀ i ∈ s,|r i-a|≤W):
    (s.card:ℝ)*Δ≤2*W+Δ:=by
  let I:ι→Set ℝ:=fun i=>Ioo (r i-Δ/2) (r i+Δ/2)
  have hI:∀ i ∈ s,MeasurableSet (I i):=fun _ _=>measurableSet_Ioo
  have hD:(s : Set ι).PairwiseDisjoint I:=by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have h:=hsep i hi j hj hne
    change r i-Δ/2<x∧x<r i+Δ/2 at hxi
    change r j-Δ/2<x∧x<r j+Δ/2 at hxj
    rw [abs_sub_comm] at h
    have hlt:|r j-r i|<Δ:=abs_lt.mpr ⟨by linarith [hxi.1,hxi.2,hxj.1,hxj.2],by linarith [hxi.1,hxi.2,hxj.1,hxj.2]⟩
    linarith
  have hsub:(⋃ i∈s,I i)⊆Ioo (a-W-Δ/2) (a+W+Δ/2):=by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i,hi,hx⟩:=hx
    change r i-Δ/2<x∧x<r i+Δ/2 at hx
    have H:=abs_le.mp (hw i hi)
    exact ⟨by linarith [hx.1,H.1],by linarith [hx.2,H.2]⟩
  have H:=measure_mono (μ:=(volume:Measure ℝ)) hsub
  rw [measure_biUnion_finset hD hI] at H
  have hEach:∀ i,volume (I i)=ENNReal.ofReal Δ:=by intro i;rw [Real.volume_Ioo];congr 1;ring
  simp_rw [hEach,sum_const,nsmul_eq_mul] at H
  rw [Real.volume_Ioo] at H
  have hE:a+W+Δ/2-(a-W-Δ/2)=2*W+Δ:=by ring
  rw [hE,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)] at H
  exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp H

lemma ArcCells.pair_positions {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0≤δ) (hC:0≤C) {z x y x' y':Plane} {i j k l:Fin M}
    (hx:x∈E.cell i) (hy:y∈E.cell j) (hx':x'∈E.cell k) (hy':y'∈E.cell l)
    (h:x+y=z) (h':x'+y'=z):
    (|x 0-x' 0|≤Real.sqrt (4*C)*δ ∧ |y 0-y' 0|≤Real.sqrt (4*C)*δ) ∨
      (|x 0-y' 0|≤Real.sqrt (4*C)*δ ∧ |y 0-x' 0|≤Real.sqrt (4*C)*δ):=by
  let s:=z 0/2
  let v:=|x 0-y 0|/2
  let v':=|x' 0-y' 0|/2
  have h0:x 0+y 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h
  have h1:x 1+y 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h
  have h0':x' 0+y' 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h'
  have h1':x' 1+y' 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h'
  have Hside:(x 0=s+v∧y 0=s-v)∨(x 0=s-v∧y 0=s+v):=by
    by_cases h:y 0≤x 0
    · left;unfold s v;rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v;rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have Hside':(x' 0=s+v'∧y' 0=s-v')∨(x' 0=s-v'∧y' 0=s+v'):=by
    by_cases h:y' 0≤x' 0
    · left;unfold s v';rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v';rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have hh (a b:Plane) (ha:|a 1-R210.upperArc (a 0)|≤C*δ^2)
      (hb:|b 1-R210.upperArc (b 0)|≤C*δ^2) (h:b 1+a 1=z 1):
      |R210.upperArc (a 0)+R210.upperArc (b 0)-z 1|≤(2*C)*δ^2:=by
    rw [←h,show R210.upperArc (a 0)+R210.upperArc (b 0)-(b 1+a 1)=
      -(a 1-R210.upperArc (a 0))-(b 1-R210.upperArc (b 0)) by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg];linarith)
  have hA:=hh x y (E.hCell _ _ hx).2 (E.hCell _ _ hy).2 (by linarith)
  have hA':=hh x' y' (E.hCell _ _ hx').2 (E.hCell _ _ hy').2 (by linarith)
  have hv:0≤v:=by unfold v;positivity
  have hv':0≤v':=by unfold v';positivity
  have hvbound:|v-v'|≤Real.sqrt (4*C)*δ:=by
    have H:=R210.arc_curvature_overlap (s:=s) (v:=v) (v':=v') (ζ₂:=z 1) (C:=2*C) (δ:=δ) hv hv' (by positivity) hδ
    have A:(s+v)^2<1∧(s-v)^2<1∧ |R210.upperArc (s+v)+R210.upperArc (s-v)-z 1|≤2*C*δ^2:=by
      rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact E.x_sq hx,by rw [←hb];exact E.x_sq hy,by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact E.x_sq hy,by rw [←ha];exact E.x_sq hx,by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA⟩
    have A':(s+v')^2<1∧(s-v')^2<1∧ |R210.upperArc (s+v')+R210.upperArc (s-v')-z 1|≤2*C*δ^2:=by
      rcases Hside' with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact E.x_sq hx',by rw [←hb];exact E.x_sq hy',by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact E.x_sq hy',by rw [←ha];exact E.x_sq hx',by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA'⟩
    convert H A.1 A.2.1 A'.1 A'.2.1 A.2.2 A'.2.2 using 2 <;> ring
  have hPlus:|s+v-(s+v')|≤Real.sqrt (4*C)*δ:=by
    rw [show s+v-(s+v')=v-v' by ring];exact hvbound
  have hMinus:|s-v-(s-v')|≤Real.sqrt (4*C)*δ:=by
    rw [show s-v-(s-v')= -(v-v') by ring,abs_neg];exact hvbound
  rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases Hside' with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩

end
end R210.Actual

end

/-! ## R210.ActualArcCount -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2000000

/-- The actual set of Minkowski-sum frequency pairs which can overlap at z. -/
def ArcCells.pairs {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) (z:Plane):Finset (Fin M×Fin M):=
  univ.filter (fun ij=>z ∈ E.cell ij.1 + E.cell ij.2)

theorem ArcCells.pair_count {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0 < δ) (hb:0 < b) (hB:0≤B) (hC:0≤C) (z:Plane):
    ((E.pairs z).card:ℝ)≤2*(1+2*(B+Real.sqrt (4*C))/b)^2:=by
  let W:ℝ:=(B+Real.sqrt (4*C))*δ
  let Δ:=b*δ
  let D:=1+2*(B+Real.sqrt (4*C))/b
  have hW:0≤W:=by dsimp [W];positivity
  have hΔ:0<Δ:=mul_pos hb hδ
  have hD:0≤D:=by dsimp [D];positivity
  by_cases hEmpty:(E.pairs z).Nonempty
  · obtain ⟨ij,hij⟩:=hEmpty
    have hz:z ∈ E.cell ij.1 + E.cell ij.2:=(mem_filter.mp hij).2
    obtain ⟨x,hx,y,hy,hxy⟩:=hz
    let U:Finset (Fin M):=univ.filter (fun i=>|E.center i-x 0|≤W)
    let V:Finset (Fin M):=univ.filter (fun i=>|E.center i-y 0|≤W)
    have hU:(U.card:ℝ)≤D:=by
      have H:=separated_window_card U E.center hΔ hW
        (fun i hi j hj hh=>E.center_distance i j hh hΔ.le) (fun i hi=>(mem_filter.mp hi).2)
      have H':(U.card:ℝ)≤(2*W+Δ)/Δ:=(le_div_iff₀ hΔ).mpr H
      convert H' using 1
      dsimp [D,W,Δ];field_simp [hb.ne',hδ.ne'];ring
    have hV:(V.card:ℝ)≤D:=by
      have H:=separated_window_card V E.center hΔ hW
        (fun i hi j hj hh=>E.center_distance i j hh hΔ.le) (fun i hi=>(mem_filter.mp hi).2)
      have H':(V.card:ℝ)≤(2*W+Δ)/Δ:=(le_div_iff₀ hΔ).mpr H
      convert H' using 1
      dsimp [D,W,Δ];field_simp [hb.ne',hδ.ne'];ring
    have hSub:E.pairs z⊆U×ˢV∪V×ˢU:=by
      intro kl hkl
      have hz':z ∈ E.cell kl.1 + E.cell kl.2:=(mem_filter.mp hkl).2
      obtain ⟨x',hx',y',hy',hxy'⟩:=hz'
      have H:=E.pair_positions hδ.le hC hx hy hx' hy' hxy hxy'
      have Hc (i:Fin M) {p:Plane} (hp:p∈E.cell i) {a:ℝ}
          (h:|p 0-a|≤Real.sqrt (4*C)*δ):|E.center i-a|≤W:=by
        calc
          _ ≤ |E.center i-p 0|+|p 0-a|:=abs_sub_le _ _ _
          _ ≤ B*δ/2+Real.sqrt (4*C)*δ:=add_le_add (E.center_close hp) h
          _ ≤ W:=by dsimp [W];nlinarith
      rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
      · apply mem_union.mpr;left
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,Hc _ hx' (by rw [abs_sub_comm];exact h1)⟩,
          mem_filter.mpr ⟨mem_univ _,Hc _ hy' (by rw [abs_sub_comm];exact h2)⟩⟩
      · apply mem_union.mpr;right
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,Hc _ hx' (by rw [abs_sub_comm];exact h2)⟩,
          mem_filter.mpr ⟨mem_univ _,Hc _ hy' (by rw [abs_sub_comm];exact h1)⟩⟩
    have hCard: (E.pairs z).card≤(U×ˢV).card+(V×ˢU).card:=(Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    rw [card_product,card_product] at hCard
    have hR:((E.pairs z).card:ℝ)≤(U.card:ℝ)*(V.card:ℝ)+(V.card:ℝ)*(U.card:ℝ):=by exact_mod_cast hCard
    have h1:=mul_le_mul hU hV (Nat.cast_nonneg _) hD
    change ((E.pairs z).card:ℝ)≤2*D^2
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty,Finset.card_empty,Nat.cast_zero]
    positivity

end
end R210.Actual

end

/-! ## R210.ActualLpTools -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma mem2_normsq {g:Plane→ℂ} (hg:MemLp g 4 volume):
    MemLp (fun x=>‖g x‖^2) 2 volume:=by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  have H:=eLpNorm_norm_rpow g hg.aestronglyMeasurable (μ:=(volume:Measure Plane)) (p:=2) (q:=2) (by norm_num :0<(2:ℝ))
  norm_num [Real.rpow_two] at H
  rw [H]
  exact ENNReal.pow_lt_top hg.eLpNorm_lt_top

lemma square_norm_integrable {g:Plane→ℂ} (hg:MemLp g 4 volume):
    Integrable (fun x=>‖g x‖^4):=by
  have H:=hg.integrable_norm_rpow (by norm_num) (by norm_num)
  change Integrable (fun x=>‖g x‖^(4:ℝ)) volume at H
  simpa only [←Real.rpow_natCast _ 4,Nat.cast_ofNat] using H

lemma real_mem2_energy {g:Plane→ℝ} (hg:MemLp g 2 volume):
    ((eLpNorm g 2 volume).toReal)^2=∫ x,g x^2:=by
  rw [←Lp.norm_toLp g hg]
  let G:Plane→ℂ:=fun x=>g x
  have hG:MemLp G 2 volume:=hg.ofReal
  have hn:‖hG.toLp G‖=‖hg.toLp g‖:=by
    rw [Lp.norm_toLp,Lp.norm_toLp]
    congr 1
    exact eLpNorm_congr_norm_ae hG.aestronglyMeasurable hg.aestronglyMeasurable (Eventually.of_forall fun x=>by simp [G])
  rw [←hn,l2_energy]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx,show G x=(g x:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma weighted_cs_real {g h:Plane→ℝ} (hg:MemLp g 2 volume) (hh:MemLp h 2 volume)
    (hg0:∀ x,0≤g x) (hh0:∀ x,0≤h x):
    (∫ x,g x*h x)≤Real.sqrt (∫ x,g x^2)*Real.sqrt (∫ x,h x^2):=by
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (p:=2) (q:=2)
    Real.HolderConjugate.two_two (Eventually.of_forall hg0) (Eventually.of_forall hh0)
    (by simpa using hg) (by simpa using hh)
  simpa [Real.rpow_two,Real.sqrt_eq_rpow] using H

def squareProfile {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):ℝ:=∑ i,‖g i x‖^2
def squareEnergy {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):ℝ:=Real.sqrt (∫ x,(squareProfile g x)^2)

lemma squareProfile_nonneg {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):0 ≤ squareProfile g x:=sum_nonneg fun _ _=>sq_nonneg _

lemma squareProfile_mem2 {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):MemLp (squareProfile g) 2 volume:=by
  classical
  have H:=memLp_finsetSum (s:=univ) (fun i _=>mem2_normsq (hg i))
  exact H

lemma squareEnergy_integrable {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):
    Integrable (fun x=>(squareProfile g x)^2):=by
  have h:=squareProfile_mem2 hg
  simpa [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

lemma squareEnergy_sq {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):squareEnergy g^2=∫ x,(squareProfile g x)^2:=
  Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))

lemma pair_squareProfile {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume)
    {h:Plane→ℝ} (hh:MemLp h 2 volume) (hh0:∀ x,0≤h x):
    (∑ i,∫ x,‖g i x‖^2*h x) ≤ squareEnergy g*Real.sqrt (∫ x,h x^2):=by
  have H:=weighted_cs_real (squareProfile_mem2 hg) hh (squareProfile_nonneg g) hh0
  rw [←integral_finsetSum]
  · simpa [squareProfile,sum_mul,squareEnergy] using H
  · intro i hi
    exact (mem2_normsq (hg i)).integrable_mul hh
end
end R210.Actual

end

/-! ## R210.ActualSumSpectrum -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 2200000

def sumSpectrum {ι:Type*} [Fintype ι] (s:ι→Spectrum):Spectrum:=⟨fun ξ=>∑ i,s i ξ,
  Finset.measurable_sum _ (fun i _=>(s i).meas),
  integrable_finsetSum _ (fun i _=>(s i).int),
  by
    classical
    let C:ι→ℝ:=fun i=>(s i).bound.choose
    exact ⟨∑ i,C i,fun ξ=>(norm_sum_le _ _).trans (sum_le_sum fun i _=>(s i).bound.choose_spec ξ)⟩⟩

lemma sumSpectrum_inverse {ι:Type*} [Fintype ι] (s:ι→Spectrum) (x:Plane):
    (sumSpectrum s).inverse x=∑ i,(s i).inverse x:=by
  unfold Spectrum.inverse
  simp_rw [Real.fourierInv_eq']
  have he:(fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • sumSpectrum s ξ)=
      (fun ξ:Plane=>∑ i,Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • s i ξ):=by
    funext ξ;change _ • (∑ i,s i ξ)=_;rw [Finset.smul_sum]
  rw [he,integral_finsetSum]
  intro i hi
  apply (s i).int.norm.mono' (((show Continuous (fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)) from by fun_prop).measurable.smul (s i).meas).aestronglyMeasurable)
  filter_upwards with ξ
  simp [norm_smul,Complex.norm_exp]

lemma Spectrum.energy (s:Spectrum):
    (∫ x,‖s.inverse x‖^2)=∫ ξ,‖s ξ‖^2:=by
  calc
    _=‖s.l2‖^2:=by
      rw [l2_energy];apply integral_congr_ae
      filter_upwards [s.inverse_ae] with x hx;rw [hx]
    _=‖s.mem2.toLp s.fn‖^2:=by unfold Spectrum.l2;rw [F.symm.norm_map]
    _=_:=by
      rw [l2_energy];apply integral_congr_ae
      filter_upwards [s.mem2.coeFn_toLp] with x hx;rw [hx]

lemma finite_spectral_sum_cs {ι:Type*} [Fintype ι] (s:ι→Spectrum) (C:ℝ)
    (H:∀ ξ,((univ.filter fun i=>s i ξ≠0).card:ℝ)≤C):
    (∫ x,‖(sumSpectrum s).inverse x‖^2)≤C*∑ i,∫ x,‖(s i).inverse x‖^2:=by
  rw [Spectrum.energy]
  simp_rw [Spectrum.energy]
  rw [←integral_finsetSum,←integral_const_mul]
  · apply integral_mono
    · exact (memLp_two_iff_integrable_sq_norm (sumSpectrum s).meas.aestronglyMeasurable).mp (sumSpectrum s).mem2
    · exact (integrable_finsetSum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (s i).meas.aestronglyMeasurable).mp (s i).mem2)).const_mul C
    intro ξ
    let U:=univ.filter (fun i=>s i ξ≠0)
    have hS:(sumSpectrum s ξ)=∑ i∈U,s i ξ:=by
      change ∑ i,s i ξ=_
      symm;apply sum_subset (filter_subset _ _)
      intro i h hi
      simpa [U] using hi
    change ‖sumSpectrum s ξ‖^2≤C*∑ i,‖s i ξ‖^2
    rw [hS]
    have H1:‖∑ i∈U,s i ξ‖≤∑ i∈U,‖s i ξ‖:=norm_sum_le _ _
    have H2:(∑ i∈U,‖s i ξ‖)^2≤(U.card:ℝ)*∑ i∈U,‖s i ξ‖^2:=by
      simpa using (sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun i=>‖s i ξ‖))
    have he:∑ i∈U,‖s i ξ‖^2=∑ i,‖s i ξ‖^2:=by
      apply sum_subset (filter_subset _ _)
      intro i h hi
      have hh:s i ξ=0:=by simpa [U] using hi
      rw [hh,norm_zero,zero_pow (by norm_num)]
    exact (pow_le_pow_left₀ (norm_nonneg _) H1 2).trans (H2.trans (by rw [he]; exact mul_le_mul_of_nonneg_right (H ξ) (sum_nonneg fun i _=>sq_nonneg _)))
  · intro i hi
    exact (memLp_two_iff_integrable_sq_norm (s i).meas.aestronglyMeasurable).mp (s i).mem2

/-- Actual product-frequency overlap implies fourth moment summation. All
products and their inverses are genuine Fourier convolutions. -/
theorem actual_pair_overlap {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0 <δ) (hb:0 < b) (hB:0≤B) (hC:0≤C) (s:Fin M→Spectrum)
    (hs:∀ i ξ,ξ∉E.cell i→s i ξ=0):
    (∫ x,‖∑ i,(s i).inverse x‖^4)≤
      (2*(1+2*(B+Real.sqrt (4*C))/b)^2)*squareEnergy (fun i=>(s i).inverse)^2:=by
  let S:Fin M×Fin M→Spectrum:=fun ij=>(s ij.1).product (s ij.2)
  have HO:∀ ξ,((univ.filter fun ij=>S ij ξ≠0).card:ℝ)≤2*(1+2*(B+Real.sqrt (4*C))/b)^2:=by
    intro ξ
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (E.pair_count hδ hb hB hC ξ)
    intro ij hij
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra H
    exact (mem_filter.mp hij).2 (Spectrum.product_support (hs ij.1) (hs ij.2) ξ H)
  have HA:=finite_spectral_sum_cs S _ HO
  have he:∀ x,(sumSpectrum S).inverse x=(∑ i,(s i).inverse x)^2:=by
    intro x
    rw [sumSpectrum_inverse,pow_two,Fintype.sum_prod_type,sum_mul]
    simp_rw [mul_sum,S,Spectrum.inverse_product]
  simp_rw [he,norm_pow,←pow_mul] at HA
  norm_num only [Nat.reduceMul] at HA
  have hr:∑ ij,∫ x,‖(S ij).inverse x‖^2=∫ x,(squareProfile (fun i=>(s i).inverse) x)^2:=by
    rw [←integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with x
      rw [Fintype.sum_prod_type,squareProfile,pow_two,sum_mul]
      simp_rw [mul_sum,S,Spectrum.inverse_product,norm_mul,mul_pow]
    · intro ij hij
      exact (memLp_two_iff_integrable_sq_norm (S ij).inverse_mem2.aestronglyMeasurable).mp (S ij).inverse_mem2
  rwa [hr,←squareEnergy_sq] at HA
end
end R210.Actual

end

/-! ## R210.ActualKernelSobolev -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

lemma scale_four_bound (x:Plane):weightScale x^4≤81*(1+|x 0|^4+|x 1|^4):=by
  let a:=max 1 (max |x 0| |x 1|)
  have ha:0≤a:=le_trans zero_le_one (le_max_left _ _)
  have ha1:1≤a:=le_max_left _ _
  have ha0:|x 0|≤a:=(le_max_left _ _).trans (le_max_right _ _)
  have ha2:|x 1|≤a:=(le_max_right _ _).trans (le_max_right _ _)
  have H:weightScale x≤3*a:=by unfold weightScale;linarith
  have hA:a^4≤1+|x 0|^4+|x 1|^4:=by
    unfold a
    rcases le_total (max |x 0| |x 1|) 1 with h|h
    · rw [max_eq_left h];nlinarith [pow_nonneg (abs_nonneg (x 0)) 4,pow_nonneg (abs_nonneg (x 1)) 4]
    · rw [max_eq_right h];rcases le_total |x 0| |x 1| with hh|hh
      · rw [max_eq_right hh];nlinarith [pow_nonneg (abs_nonneg (x 0)) 4]
      · rw [max_eq_left hh];nlinarith [pow_nonneg (abs_nonneg (x 1)) 4]
  calc
    _≤(3*a)^4:=pow_le_pow_left₀ (by linarith [scale_ge_one x]) H 4
    _=81*a^4:=by ring
    _≤_:=mul_le_mul_of_nonneg_left hA (by norm_num)

lemma partial_second_moment_point (s:𝓢(Plane,ℂ)) (i:Fin 2) (x:Plane):
    |x i|^4*‖(spectrumOfSchwartz s).inverse x‖^2≤
      ‖(spectrumOfSchwartz (partialIter i 2 s)).inverse x‖^2:=by
  rw [actual_inverse_partial_iter,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity:0≤(2:ℝ)),abs_of_nonneg Real.pi_pos.le,mul_pow,←pow_mul]
  norm_num only [Nat.reduceMul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])) 4

/-- True Fourier Sobolev estimate using just two pure second derivatives.
This is the actual cancellation bound for a linear combination of
anisotropically normalized packets, with no assumption on Fourier norms. -/
theorem actual_kernel_sobolev (s:𝓢(Plane,ℂ)):
    (∫ x,‖(spectrumOfSchwartz s).inverse x‖)≤
      Real.sqrt (∫ x,weightMoment x)*Real.sqrt (81*((∫ ξ,‖s ξ‖^2)+
        (∫ ξ,‖partialIter 0 2 s ξ‖^2)+(∫ ξ,‖partialIter 1 2 s ξ‖^2))) :=by
  let K:Plane→ℂ:=(spectrumOfSchwartz s).inverse
  let U:Plane→ℝ:=fun x=>(weightScale x)^2*‖K x‖
  let V:Plane→ℝ:=fun x=>(weightScale x)^(-2:ℤ)
  let Q0:Plane→ℂ:=(spectrumOfSchwartz (partialIter 0 2 s)).inverse
  let Q1:Plane→ℂ:=(spectrumOfSchwartz (partialIter 1 2 s)).inverse
  have hS:∀ x,0<weightScale x:=fun x=>by linarith [scale_ge_one x]
  have hV:∀ x,V x^2=weightMoment x:=by
    intro x
    rw [weightMoment_eq]
    unfold V
    rw [←zpow_natCast ((weightScale x)^(-2:ℤ)) 2,←zpow_mul]
    norm_num
  have hVm:Measurable V:=by
    unfold V;apply Continuous.measurable
    apply Continuous.zpow₀ (by unfold weightScale;fun_prop)
    intro x;exact Or.inl (hS x).ne'
  have hV2:MemLp V 2 volume:=by
    apply (memLp_two_iff_integrable_sq_norm hVm.aestronglyMeasurable).mpr
    simp only [Real.norm_eq_abs,sq_abs,hV]
    exact weightMoment_integrable
  have hU0:∀ x,0≤U x:=fun x=>mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hV0:∀ x,0≤V x:=fun x=>(zpow_pos (hS x) _).le
  have hUm:Measurable U:=by
    unfold U K
    exact ((show Continuous weightScale from by unfold weightScale;fun_prop).pow 2).measurable.mul
      (spectrumOfSchwartz s).inverse_continuous.norm.measurable
  have hB:∀ x,U x^2≤81*(‖K x‖^2+‖Q0 x‖^2+‖Q1 x‖^2):=by
    intro x
    unfold U
    rw [mul_pow,←pow_mul];norm_num only [Nat.reduceMul]
    refine (mul_le_mul_of_nonneg_right (scale_four_bound x) (sq_nonneg _)).trans ?_
    have h0:=partial_second_moment_point s 0 x
    have h1:=partial_second_moment_point s 1 x
    change |x 0|^4*‖K x‖^2≤‖Q0 x‖^2 at h0
    change |x 1|^4*‖K x‖^2≤‖Q1 x‖^2 at h1
    nlinarith
  have hInt (t:𝓢(Plane,ℂ)):Integrable (fun x=>‖(spectrumOfSchwartz t).inverse x‖^2):=
    (memLp_two_iff_integrable_sq_norm (spectrumOfSchwartz t).inverse_mem2.aestronglyMeasurable).mp (spectrumOfSchwartz t).inverse_mem2
  have hi:Integrable (fun x=>81*(‖K x‖^2+‖Q0 x‖^2+‖Q1 x‖^2)):=
    (((hInt s).add (hInt (partialIter 0 2 s))).add (hInt (partialIter 1 2 s))).const_mul _
  have hUi:Integrable (fun x=>U x^2):=hi.mono' (hUm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hB x)
  have hU2:MemLp U 2 volume:=by
    apply (memLp_two_iff_integrable_sq_norm hUm.aestronglyMeasurable).mpr
    simpa [Real.norm_eq_abs,sq_abs] using hUi
  have HH:=weighted_cs_real hV2 hU2 hV0 hU0
  have hVU:∀ x,V x*U x=‖K x‖:=by
    intro x;unfold V U
    rw [←mul_assoc,←zpow_natCast (weightScale x) 2,←zpow_add₀ (hS x).ne'];norm_num
  simp_rw [hVU,hV] at HH
  have H1:(∫ x,U x^2)≤81*((∫ ξ,‖s ξ‖^2)+(∫ ξ,‖partialIter 0 2 s ξ‖^2)+(∫ ξ,‖partialIter 1 2 s ξ‖^2)):=by
    refine (integral_mono hUi hi hB).trans_eq ?_
    unfold K Q0 Q1
    rw [integral_const_mul,integral_add (f:=fun x=>‖(spectrumOfSchwartz s).inverse x‖^2+‖(spectrumOfSchwartz (partialIter 0 2 s)).inverse x‖^2) (g:=fun x=>‖(spectrumOfSchwartz (partialIter 1 2 s)).inverse x‖^2) ((hInt s).add (hInt (partialIter 0 2 s))) (hInt (partialIter 1 2 s)),
      integral_add (hInt s) (hInt (partialIter 0 2 s))]
    rw [Spectrum.energy,Spectrum.energy,Spectrum.energy]
    rfl
  exact HH.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt H1) (Real.sqrt_nonneg _))

end
end R210.Actual

end

/-! ## R210.ActualKernelBessel -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

lemma specPartial_sum {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ) (i:Fin 2) (k:ℕ):
    partialIter i k (∑ j,c j • s j)=∑ j,c j • partialIter i k (s j):=by
  induction k with
  | zero=>simp [partialIter]
  | succ k ih=>simp [partialIter,specPartial,ih,LineDeriv.lineDerivOp_smul]

lemma schwartz_sum_eval {ι:Type*} (U:Finset ι) (s:ι→𝓢(Plane,ℂ)) (x:Plane):
    (∑ j∈U,s j) x=∑ j∈U,s j x:=by
  classical
  induction U using Finset.induction_on with
  | empty=>simp
  | insert j U hj ih=>rw [sum_insert hj,sum_insert hj,SchwartzMap.add_apply,ih]

lemma schwartz_weighted_energy {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ)
    {R:ℝ} (hR:∀ ξ,((univ.filter fun j=>s j ξ≠0).card:ℝ)≤R)
    {B:ℝ} (hB:∀ j,(∫ ξ,‖s j ξ‖^2)≤B) :
    (∫ ξ,‖(∑ j,c j • s j) ξ‖^2)≤R*B*(∑ j,‖c j‖^2):=by
  let S:ι→Spectrum:=fun j=>spectrumOfSchwartz (c j • s j)
  have hS:∀ ξ,((univ.filter fun j=>S j ξ≠0).card:ℝ)≤R:=by
    intro ξ
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hR ξ)
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro h
    apply (mem_filter.mp hj).2
    change c j*(s j ξ)=0
    rw [h,mul_zero]
  have H:=finite_spectral_sum_cs S R hS
  rw [Spectrum.energy] at H
  simp_rw [Spectrum.energy] at H
  have he:∀ ξ,(sumSpectrum S ξ)= (∑ j,c j • s j) ξ:=by
    intro ξ
    simp [sumSpectrum,S,spectrumOfSchwartz,schwartz_sum_eval,smul_eq_mul]
  simp_rw [he] at H
  refine H.trans ?_
  have HH:∑ j,∫ x,‖S j x‖^2≤B*∑ j,‖c j‖^2:=by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    change (∫ x,‖c j*s j x‖^2)≤_
    simp_rw [norm_mul,mul_pow]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hB j) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hR0:0≤R:=(Nat.cast_nonneg _).trans (hR (0:Plane))
  exact (mul_le_mul_of_nonneg_left HH hR0).trans_eq (by ring)

lemma weighted_inverse_sum {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ) (x:Plane):
    (spectrumOfSchwartz (∑ j,c j • s j)).inverse x=∑ j,c j*(spectrumOfSchwartz (s j)).inverse x:=by
  unfold Spectrum.inverse
  change 𝓕⁻ (⇑(∑ j,c j • s j)) x=_
  simp_rw [Real.fourierInv_eq']
  have he:∀ ξ:Plane,Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • (∑ j,c j • s j) ξ=
      ∑ j,c j*(Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • s j ξ):=by
    intro ξ;rw [schwartz_sum_eval,smul_sum]
    apply sum_congr rfl;intro j hj;simp [smul_eq_mul];ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rfl
  · intro j hj
    apply (s j).integrable.norm.const_mul ‖c j‖ |>.mono' (by
      exact (measurable_const.mul ((show Continuous (fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)) from by fun_prop).measurable.smul (s j).continuous.measurable)).aestronglyMeasurable)
    filter_upwards with ξ
    simp [norm_mul,norm_smul,Complex.norm_exp]

/-- True uniform L¹ norm of arbitrary l²-normalized linear combinations
of actual spectra with bounded overlap and bounded derivative energy.
This is the endpoint square-multiplier Bessel mechanism. -/
theorem actual_kernel_bessel {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ))
    {R B:ℝ} (hB0:0≤B)
    (hO:∀ ξ,((univ.filter fun j=>s j ξ≠0).card:ℝ)≤R)
    (hD:∀ i:Fin 2,∀ ξ,((univ.filter fun j=>partialIter i 2 (s j) ξ≠0).card:ℝ)≤R)
    (hB:∀ j,(∫ ξ,‖s j ξ‖^2)≤B)
    (hBD:∀ i:Fin 2,∀ j,(∫ ξ,‖partialIter i 2 (s j) ξ‖^2)≤B)
    (c:ι→ℂ) (hc:∑ j,‖c j‖^2≤1):
    (∫ x,‖∑ j,c j*(spectrumOfSchwartz (s j)).inverse x‖)≤
      Real.sqrt (∫ x,weightMoment x)*Real.sqrt (243*R*B):=by
  let t:=∑ j,c j • s j
  have hR0:0≤R:=(Nat.cast_nonneg _).trans (hO (0:Plane))
  have H0:=schwartz_weighted_energy s c hO hB
  have H1:=schwartz_weighted_energy (fun j=>partialIter 0 2 (s j)) c (hD 0) (hBD 0)
  have H2:=schwartz_weighted_energy (fun j=>partialIter 1 2 (s j)) c (hD 1) (hBD 1)
  have HD (i:Fin 2):partialIter i 2 t=∑ j,c j • partialIter i 2 (s j):=specPartial_sum s c i 2
  have HT:81*((∫ ξ,‖t ξ‖^2)+(∫ ξ,‖partialIter 0 2 t ξ‖^2)+(∫ ξ,‖partialIter 1 2 t ξ‖^2))≤243*R*B:=by
    rw [HD,HD]
    have Hmax:R*B*(∑ j,‖c j‖^2)≤R*B:=by simpa using mul_le_mul_of_nonneg_left hc (mul_nonneg hR0 hB0)
    have A:=H0.trans Hmax
    have B':=H1.trans Hmax
    have C':=H2.trans Hmax
    change (∫ ξ,‖t ξ‖^2)≤R*B at A
    linarith
  have H:=actual_kernel_sobolev t
  simp_rw [t,weighted_inverse_sum] at H
  exact H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt HT) (Real.sqrt_nonneg _))

end
end R210.Actual

end

/-! ## R210.ActualSpectrumConvolution -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def Spectrum.symbol (s:Spectrum):Symbol:=⟨s.fn,s.meas,s.bound⟩

lemma Spectrum.fourier_inverse_ae (s:Spectrum) (hs:Integrable s.inverse):
    𝓕 s.inverse=ᵐ[volume] s.fn:=by
  have H:=R248.Actual.actualFourier_forward_ae hs s.inverse_mem2
  have E:s.inverse_mem2.toLp s.inverse=s.l2:=by
    apply Lp.ext
    exact s.inverse_mem2.coeFn_toLp.trans s.inverse_ae
  rw [E,show F s.l2=s.mem2.toLp s.fn from F.apply_symm_apply _] at H
  exact H.trans s.mem2.coeFn_toLp

lemma Spectrum.inverse_apply_convolution (a s:Spectrum) (ha:Integrable a.inverse) (x:Plane):
    (s.apply a.symbol).inverse x=∫ z,a.inverse z*s.inverse (x-z):=by
  let E:Plane→Plane→ℂ:=fun z ξ=>a.inverse z*(Complex.exp (↑(2*Real.pi*inner ℝ ξ (x-z))*Complex.I)*s ξ)
  have hEm:Measurable (Function.uncurry E):=by
    unfold E Function.uncurry
    exact (a.inverse_continuous.measurable.comp measurable_fst).mul
      ((show Continuous (fun p:Plane×Plane=>Complex.exp (↑(2*Real.pi*inner ℝ p.2 (x-p.1))*Complex.I)) from by fun_prop).measurable.mul
        (s.meas.comp measurable_snd))
  have hEn:∀ z ξ,‖E z ξ‖=‖a.inverse z‖*‖s ξ‖:=by
    intro z ξ
    unfold E
    rw [norm_mul,norm_mul,Complex.norm_exp]
    simp
  have hEi:Integrable (Function.uncurry E) (volume.prod volume):=by
    apply (integrable_prod_iff hEm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun z=>by
        apply (s.int.norm.const_mul ‖a.inverse z‖).mono'
          (hEm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        exact Eventually.of_forall (fun ξ=>le_of_eq (hEn z ξ))
    · have he:(fun z:Plane=>∫ ξ,‖E z ξ‖)=(fun z=>‖a.inverse z‖*(∫ ξ,‖s ξ‖)):=by
        funext z; simp_rw [hEn,integral_const_mul]
      change Integrable (fun z=>∫ ξ,‖E z ξ‖)
      rw [he];exact ha.norm.mul_const _
  have hF:∀ ξ,∫ z,E z ξ=Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*s ξ*(𝓕 a.inverse ξ):=by
    intro ξ
    rw [Real.fourier_eq']
    simp only [smul_eq_mul]
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold E
    rw [inner_sub_right]
    simp only [real_inner_comm z ξ]
    have he:((↑(2*Real.pi*(inner ℝ ξ x-inner ℝ z ξ)):ℂ)*Complex.I)=
      (↑(2*Real.pi*inner ℝ ξ x):ℂ)*Complex.I+(↑(-2*Real.pi*inner ℝ z ξ):ℂ)*Complex.I:=by push_cast;ring
    rw [he,Complex.exp_add];ring
  calc
    _ = ∫ ξ,Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*s ξ*(𝓕 a.inverse ξ):=by
      unfold Spectrum.inverse
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      filter_upwards [Spectrum.fourier_inverse_ae a ha] with ξ hξ
      simp only [smul_eq_mul]
      change _*(a ξ*s ξ)=_
      unfold Spectrum.inverse at hξ
      rw [hξ];ring
    _ = ∫ ξ,∫ z,E z ξ:=by simp_rw [hF]
    _ = ∫ z,∫ ξ,E z ξ:=integral_integral_swap hEi |>.symm
    _ = _:=by
      congr 1
      funext z
      unfold E
      rw [integral_const_mul]
      congr 1
      unfold Spectrum.inverse
      rw [Real.fourierInv_eq']
      rfl

/-- Exact translation of spectra is physical modulation; in particular the
modulation does not alter pointwise absolute values or mixed square profiles. -/
def Spectrum.translate (s:Spectrum) (c:Plane):Spectrum:=⟨fun ξ=>s (ξ-c),s.meas.comp (by fun_prop),s.int.comp_sub_right c,
    by obtain ⟨B,hB⟩:=s.bound;exact ⟨B,fun ξ=>hB (ξ-c)⟩⟩
lemma Spectrum.inverse_translate (s:Spectrum) (c x:Plane):
    (s.translate c).inverse x=Complex.exp (↑(2*Real.pi*inner ℝ c x)*Complex.I)*s.inverse x:=by
  unfold Spectrum.inverse
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  simp only [smul_eq_mul]
  rw [←integral_add_right_eq_self (fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*s.translate c ξ) c,
    ←integral_const_mul]
  congr 1
  funext ξ
  change Complex.exp (↑(2*Real.pi*inner ℝ (ξ+c) x)*Complex.I)*s (ξ+c-c)=_
  rw [add_sub_cancel_right,inner_add_left]
  have E:(↑(2*Real.pi*(inner ℝ ξ x+inner ℝ c x)):ℂ)*Complex.I=
      (↑(2*Real.pi*inner ℝ ξ x):ℂ)*Complex.I+(↑(2*Real.pi*inner ℝ c x):ℂ)*Complex.I:=by push_cast;ring
  rw [E,Complex.exp_add];ring

lemma Spectrum.inverse_translate_norm (s:Spectrum) (c x:Plane):‖(s.translate c).inverse x‖=‖s.inverse x‖:=by
  rw [Spectrum.inverse_translate,norm_mul,Complex.norm_exp]
  simp

end
end R210.Actual

end

/-! ## R210.ActualL2Convolution -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def kernelPairSpectrum (s:Spectrum) (x:Plane):Spectrum:=⟨
  fun ξ=>star (s ξ)*Complex.exp (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I),
  (continuous_star.measurable.comp s.meas).mul (by fun_prop),
  by
    apply s.int.norm.mono' (by
      exact ((continuous_star.measurable.comp s.meas).mul (show Measurable (fun ξ:Plane=>Complex.exp (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I)) from by fun_prop)).aestronglyMeasurable)
    filter_upwards with ξ
    simp [norm_mul,Complex.norm_exp],
  by
    obtain ⟨B,hB⟩:=s.bound
    exact ⟨B,fun ξ=>by simpa [norm_mul,Complex.norm_exp] using hB ξ⟩⟩

lemma kernelPair_inverse (s:Spectrum) (x y:Plane):
    (kernelPairSpectrum s x).inverse y=star (s.inverse (x-y)):=by
  unfold Spectrum.inverse
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  change _=(starRingEnd ℂ) (∫ v:Plane,Complex.exp (↑(2*Real.pi*inner ℝ v (x-y))*Complex.I) • s v)
  rw [←integral_conj]
  congr 1;funext ξ
  change Complex.exp (↑(2*Real.pi*inner ℝ ξ y)*Complex.I)*
      (star (s ξ)*Complex.exp (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I))=
    star (Complex.exp (↑(2*Real.pi*inner ℝ ξ (x-y))*Complex.I)*s ξ)
  rw [star_mul,inner_sub_right,←mul_assoc, mul_comm _ (star (s ξ)),mul_assoc,←Complex.exp_add]
  change _=star (s ξ)*(starRingEnd ℂ) (Complex.exp _)
  rw [←Complex.exp_conj]
  congr 2
  push_cast
  simp [map_ofNat]
  ring

/-- Genuine convolution realization of a bounded compact multiplier on
the full actual L² space, via Plancherel pairing. -/
theorem actual_L2_convolution (s:Spectrum) (g:L2) (x:Plane) :
    pointwiseT s.symbol g x=∫ y,s.inverse (x-y)*g y:=by
  let t:=kernelPairSpectrum s x
  calc
    _=inner ℂ (F t.l2) (F g):=by
      unfold pointwiseT
      rw [Real.fourierInv_eq',L2.inner_def,show F t.l2=t.mem2.toLp t.fn from F.apply_symm_apply _]
      apply integral_congr_ae
      filter_upwards [t.mem2.coeFn_toLp] with ξ hξ
      rw [RCLike.inner_apply,hξ]
      change Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*(s ξ*F g ξ)=F g ξ*star (t ξ)
      change _=F g ξ*star (star (s ξ)*Complex.exp (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I))
      rw [star_mul,star_star]
      change _=F g ξ*((starRingEnd ℂ) (Complex.exp _)*s ξ)
      rw [←Complex.exp_conj]
      have H:(starRingEnd ℂ) (↑(-2*Real.pi*inner ℝ ξ x)*Complex.I:ℂ)=↑(2*Real.pi*inner ℝ ξ x)*Complex.I:=by simp [map_ofNat] <;> ring
      rw [H];ring
    _=inner ℂ t.l2 g:=F.inner_map_map _ _
    _=_:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [t.inverse_ae] with y hy
      rw [RCLike.inner_apply,←hy]
      change g y*star ((kernelPairSpectrum s x).inverse y)=_
      rw [kernelPair_inverse,star_star,mul_comm]

lemma kernel_convolution_mem (s:Spectrum) (f:Plane→ℂ) (hF:MemLp f 2 volume) (x:Plane):
    Integrable (fun y=>s.inverse (x-y)*f y):=by
  let t:=kernelPairSpectrum s x
  have ht:MemLp (fun y=>s.inverse (x-y)) 2 volume:=by
    apply t.inverse_mem2.mono
    · exact (s.inverse_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      rw [show t.inverse y=star (s.inverse (x-y)) from kernelPair_inverse s x y]
      simp
  exact ht.integrable_mul hF

lemma actual_L2_convolution_rep (s:Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume) (x:Plane):
    pointwiseT s.symbol (hf.toLp f) x=∫ y,s.inverse (x-y)*f y:=by
  rw [actual_L2_convolution]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

end
end R210.Actual

end

/-! ## R210.ActualLayerInterpolation -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Weighted tail layer cake: the upper tail preserves the full fourth
moment, not a truncated or abstract probability surrogate. -/
theorem weighted_tail_moment {α:Type*} [MeasurableSpace α] (μ:Measure α)
    {f:α→ℝ} (hf:Measurable f) (hf0:∀ x,0≤f x) {B:ℝ} (hB:0≤B):
    (∫⁻ t:ℝ in Ioi 0,(μ.withDensity (fun x=>ENNReal.ofReal (f x^2))) {x|t<2*B*f x}*ENNReal.ofReal t)
      *2=ENNReal.ofReal (4*B^2)*(∫⁻ x,ENNReal.ofReal (f x^4) ∂μ):=by
  let ν:=μ.withDensity (fun x=>ENNReal.ofReal (f x^2))
  have hL:=lintegral_rpow_eq_lintegral_meas_lt_mul ν
    (f:=fun x=>2*B*f x) (Eventually.of_forall fun x=>mul_nonneg (by positivity) (hf0 x))
    (measurable_const.mul hf).aemeasurable (p:=2) (by norm_num)
  norm_num [Real.rpow_two] at hL
  have H:(∫⁻ x,ENNReal.ofReal ((2*B*f x)^2) ∂ν)=ENNReal.ofReal (4*B^2)*(∫⁻ x,ENNReal.ofReal (f x^4) ∂μ):=by
    unfold ν
    have hm : Measurable (fun x => ENNReal.ofReal ((2*B*f x)^2)) :=
      (show Measurable (fun x => (2*B*f x)^2) from by fun_prop).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul μ
      (f := fun x => ENNReal.ofReal (f x^2)) (hf.pow_const 2).ennreal_ofReal
      (g := fun x => ENNReal.ofReal ((2*B*f x)^2)) hm]
    have HE:∀ x,ENNReal.ofReal (f x^2)*ENNReal.ofReal ((2*B*f x)^2)=
        ENNReal.ofReal (4*B^2)*ENNReal.ofReal (f x^4):=by
      intro x
      rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (by positivity:0≤4*B^2)]
      congr 1;ring
    change (∫⁻ x,ENNReal.ofReal (f x^2)*ENNReal.ofReal ((2*B*f x)^2) ∂μ)=_
    simp_rw [HE]
    rw [lintegral_const_mul'' _ (hf.pow_const 4).ennreal_ofReal.aemeasurable]
  rw [H] at hL
  exact (mul_comm _ 2).trans hL.symm

/-- An actual L²–L∞ receiver in the fourth power: only a concrete level-set
tail inequality is needed, and the full L⁴ estimate follows without
complex interpolation or a new axiom. -/
theorem fourth_power_from_tail {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) (ν:Measure β) {f:α→ℝ} {g:β→ℝ}
    (hf:Measurable f) (hg:Measurable g) (hf0:∀ x,0≤f x) (hg0:∀ x,0≤g x)
    {A B:ℝ} (hA:0≤A) (hB:0≤B)
    (htail:∀ t:ℝ,0<t→ν {y|t<g y}*ENNReal.ofReal t^2≤
      ENNReal.ofReal (4*A^2)* (μ.withDensity (fun x=>ENNReal.ofReal (f x^2))) {x|t<2*B*f x}):
    (∫⁻ y,ENNReal.ofReal (g y^4) ∂ν)≤ENNReal.ofReal (32*A^2*B^2)*(∫⁻ x,ENNReal.ofReal (f x^4) ∂μ):=by
  let J:Measure α:=μ.withDensity (fun x=>ENNReal.ofReal (f x^2))
  let R:=∫⁻ t:ℝ in Ioi 0,J {x|t<2*B*f x}*ENNReal.ofReal t
  have H:=lintegral_rpow_eq_lintegral_meas_lt_mul ν (Eventually.of_forall hg0) hg.aemeasurable (p:=4) (by norm_num)
  have hE:∀ t:ℝ,0<t→ENNReal.ofReal (t^(4-1:ℝ))=ENNReal.ofReal t^2*ENNReal.ofReal t:=by
    intro t ht
    norm_num
    rw [ENNReal.ofReal_pow ht.le, pow_succ]
  have hT:(∫⁻ t:ℝ in Ioi 0,ν {y|t<g y}*ENNReal.ofReal (t^(4-1:ℝ)))≤ENNReal.ofReal (4*A^2)*R:=by
    have hMem:Measurable (fun t:ℝ=>J {x|t<2*B*f x}*ENNReal.ofReal t):=by
      have H:Antitone (fun t:ℝ=>J {x|t<2*B*f x}):=fun a b hab=>measure_mono fun x hx=>hab.trans_lt hx
      exact H.measurable.mul measurable_id.ennreal_ofReal
    unfold R
    rw [←lintegral_const_mul'' _ hMem.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht':0<t:=ht
    rw [hE t ht',←mul_assoc]
    exact (mul_le_mul_left (htail t ht') _).trans_eq (by ring)
  have hMoment:=weighted_tail_moment μ hf hf0 hB
  change R*2=ENNReal.ofReal (4*B^2)*(∫⁻ x,ENNReal.ofReal (f x^4) ∂μ) at hMoment
  have hL:(∫⁻ y,ENNReal.ofReal (g y^4) ∂ν)=4*(∫⁻ t:ℝ in Ioi 0,ν {y|t<g y}*ENNReal.ofReal (t^(4-1:ℝ))):=by
    simpa only [Real.rpow_ofNat, ENNReal.ofReal_ofNat] using H
  rw [hL]
  calc
    _ ≤4*(ENNReal.ofReal (4*A^2)*R):=mul_le_mul_right hT _
    _ =ENNReal.ofReal (8*A^2)*(R*2):=by
      rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ))]
      norm_num
      ring
    _ =_:=by
      rw [hMoment,←mul_assoc,←ENNReal.ofReal_mul (by positivity:0≤8*A^2)]
      congr 1;congr 1;ring
end
end R210.Actual

end

/-! ## R210.ActualSublinearInterpolation -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Chebyshev for an actual measurable nonnegative real function on an
arbitrary measure space, in the exact second-power form used below. -/
lemma cheb_square {β:Type*} [MeasurableSpace β] (ν:Measure β) {g:β→ℝ}
    (hg:Measurable g) {t:ℝ} (ht:0≤t):
    ν {y|t < g y}*ENNReal.ofReal (t^2)≤∫⁻ y,ENNReal.ofReal (g y^2) ∂ν:=by
  have hS:MeasurableSet {y|t < g y}:=measurableSet_lt measurable_const hg
  calc
    _ = ∫⁻ y in {y|t < g y},ENNReal.ofReal (t^2) ∂ν:=by rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
    _ = ∫⁻ y,{y|t < g y}.indicator (fun _=>ENNReal.ofReal (t^2)) y ∂ν:=(lintegral_indicator hS _).symm
    _ ≤ _:=by
      apply lintegral_mono
      intro y
      by_cases hy:t < g y
      · rw [indicator_of_mem (show y∈{y|t<g y} from hy)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht hy.le 2)
      · rw [indicator_of_notMem (show y∉{y|t<g y} from hy)];positivity

/-- True Marcinkiewicz interpolation in the L²–L∞ case, specialized to
L⁴. This accepts the independently proved actual endpoint inequalities
of a concrete sublinear map; no interpolation theorem is a premise. -/
theorem fourth_power_sublinear {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) (ν:Measure β) (S:(α→ℂ)→β→ℝ)
    {A B:ℝ} (hA:0≤A) (hB:0 < B)
    (hM:∀ f,Measurable f→MemLp f 2 μ→Measurable (S f))
    (h0:∀ f,Measurable f→MemLp f 2 μ→∀ x,0≤S f x)
    (hadd:∀ f g,Measurable f→Measurable g→MemLp f 2 μ→MemLp g 2 μ→∀ x,S (f+g) x≤S f x+S g x)
    (h2:∀ f,Measurable f→MemLp f 2 μ→(∫⁻ y,ENNReal.ofReal (S f y^2) ∂ν)≤
      ENNReal.ofReal (A^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂μ))
    (hTop:∀ f,Measurable f→MemLp f 2 μ→∀ a:ℝ,(∀ x,‖f x‖≤a)→∀ y,S f y≤B*a)
    (f:α→ℂ) (hf:Measurable f) (hf2:MemLp f 2 μ):
    (∫⁻ y,ENNReal.ofReal (S f y^4) ∂ν)≤ENNReal.ofReal (32*A^2*B^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^4) ∂μ):=by
  apply fourth_power_from_tail μ ν hf.norm (hM f hf hf2) (fun x=>norm_nonneg _) (h0 f hf hf2) hA hB.le
  intro t ht
  let D:Set α:={x|t < 2*B*‖f x‖}
  have hD:MeasurableSet D:=measurableSet_lt measurable_const (measurable_const.mul hf.norm)
  let hi:=D.indicator f
  let lo:=Dᶜ.indicator f
  have hhi:Measurable hi:=hf.indicator hD
  have hlo:Measurable lo:=hf.indicator hD.compl
  have hhi2:MemLp hi 2 μ:=hf2.indicator hD.nullMeasurableSet
  have hlo2:MemLp lo 2 μ:=hf2.indicator hD.compl.nullMeasurableSet
  have he:hi+lo=f:=by
    funext x
    by_cases hx:x∈D
    · simp [hi,lo,hx]
    · simp [hi,lo,hx]
  have hloBound:∀ x,‖lo x‖≤t/(2*B):=by
    intro x
    by_cases hx:x∈D
    · change ‖Dᶜ.indicator f x‖≤_
      rw [indicator_of_notMem (show x∉Dᶜ by simp [hx])];simp;positivity
    · change ‖Dᶜ.indicator f x‖≤_
      rw [indicator_of_mem (show x∈Dᶜ from hx)]
      apply (le_div_iff₀ (by positivity :0<2*B)).mpr
      have H:2*B*‖f x‖≤t:=le_of_not_gt hx
      nlinarith
  have Hlo:∀ y,S lo y≤t/2:=by
    intro y
    exact (hTop lo hlo hlo2 (t/(2*B)) hloBound y).trans_eq (by field_simp [hB.ne'] <;> ring)
  have hSub:{y|t < S f y}⊆{y|t/2<S hi y}:=by
    intro y hy
    change t < S f y at hy
    have H:=hadd hi lo hhi hlo hhi2 hlo2 y
    rw [he] at H
    change t/2<S hi y
    linarith [Hlo y]
  have Hcheb:=cheb_square ν (hM hi hhi hhi2) (show 0≤t/2 by positivity)
  have H1:ν {y|t < S f y}*ENNReal.ofReal ((t/2)^2)≤
      ENNReal.ofReal (A^2)*(∫⁻ x,ENNReal.ofReal (‖hi x‖^2) ∂μ):=
    ((mul_le_mul_left (measure_mono hSub) _).trans Hcheb).trans (h2 hi hhi hhi2)
  have HD:(∫⁻ x,ENNReal.ofReal (‖hi x‖^2) ∂μ)=(μ.withDensity (fun x=>ENNReal.ofReal (‖f x‖^2))) D:=by
    rw [withDensity_apply _ hD,←lintegral_indicator hD]
    apply lintegral_congr
    intro x
    by_cases hx:x∈D <;> simp [hi,hx]
  rw [HD] at H1
  have hT:ENNReal.ofReal t^2=4*ENNReal.ofReal ((t/2)^2):=by
    rw [←ENNReal.ofReal_pow ht.le,←show ENNReal.ofReal (4:ℝ)=(4:ℝ≥0∞) by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1;ring
  rw [hT]
  calc
    _ = 4*(ν {y|t < S f y}*ENNReal.ofReal ((t/2)^2)):=by ring
    _ ≤ 4*(ENNReal.ofReal (A^2)*(μ.withDensity (fun x=>ENNReal.ofReal (‖f x‖^2))) D):=mul_le_mul_right H1 _
    _ = _:=by rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))];norm_num;ring
end
end R210.Actual

end

/-! ## R210.ActualKernelSquare -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def packetConv (s:Spectrum) (f:Plane→ℂ) (x:Plane):ℂ:=∫ y,s.inverse (x-y)*f y

def packetSq {ι:Type*} [Fintype ι] (s:ι→Spectrum) (f:Plane→ℂ) (x:Plane):ℝ:=Real.sqrt (∑ j,‖packetConv (s j) f x‖^2)

lemma packetConv_continuous (s:Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):Continuous (packetConv s f):=by
  have hInt:Integrable (fun ξ=>s ξ*F (hf.toLp f) ξ):=s.mem2.integrable_mul (Lp.memLp _)
  have H:packetConv s f=𝓕⁻ (fun ξ=>s ξ*F (hf.toLp f) ξ):=by
    funext x
    exact (actual_L2_convolution_rep s hf x).symm
  rw [H];exact R493.fupInverse_continuous hInt

lemma packetConv_ae (s:Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):
    packetConv s f=ᵐ[volume] T s.symbol (hf.toLp f):=by
  have hInt:Integrable (fun ξ=>s ξ*F (hf.toLp f) ξ):=s.mem2.integrable_mul (Lp.memLp _)
  have H:packetConv s f=𝓕⁻ (fun ξ=>s ξ*F (hf.toLp f) ξ):=funext fun x=>(actual_L2_convolution_rep s hf x).symm
  rw [H]
  exact R493.fupInverse_ae hInt (frequency_mem s.symbol _)

lemma packetSq_sq {ι:Type*} [Fintype ι] (s:ι→Spectrum) (f:Plane→ℂ) (x:Plane):
    packetSq s f x^2=∑ j,‖packetConv (s j) f x‖^2:=Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)

lemma packetSq_continuous {ι:Type*} [Fintype ι] (s:ι→Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):
    Continuous (packetSq s f):=by
  unfold packetSq
  exact (continuous_finsetSum _ (fun j _=>(packetConv_continuous (s j) hf).norm.pow 2)).sqrt

lemma packetConv_add (s:Spectrum) {f g:Plane→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) (x:Plane):
    packetConv s (f+g) x=packetConv s f x+packetConv s g x:=by
  unfold packetConv
  simp_rw [Pi.add_apply,mul_add]
  exact integral_add (kernel_convolution_mem s f hf x) (kernel_convolution_mem s g hg x)

lemma packetSq_add {ι:Type*} [Fintype ι] (s:ι→Spectrum) {f g:Plane→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) (x:Plane):
    packetSq s (f+g) x≤packetSq s f x+packetSq s g x:=by
  let a:ι→ℝ:=fun j=>‖packetConv (s j) f x‖
  let b:ι→ℝ:=fun j=>‖packetConv (s j) g x‖
  have H:=Real.sum_mul_le_sqrt_mul_sqrt univ a b
  have HL:packetSq s (f+g) x^2≤(packetSq s f x+packetSq s g x)^2:=by
    rw [packetSq_sq]
    calc
      _≤∑ j,(a j+b j)^2:=by
        apply sum_le_sum
        intro j hj
        rw [packetConv_add _ hf hg]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _=(∑ j,a j^2)+(∑ j,b j^2)+2*(∑ j,a j*b j):=by
        simp_rw [show ∀ j,(a j+b j)^2=a j^2+b j^2+2*(a j*b j) by intro j;ring,sum_add_distrib,mul_sum]
      _≤_:=by
        change ∑ j,a j^2+∑ j,b j^2+2*∑ j,a j*b j≤_
        rw [show ∑ j,a j^2=packetSq s f x^2 from (packetSq_sq s f x).symm,
          show ∑ j,b j^2=packetSq s g x^2 from (packetSq_sq s g x).symm]
        change _≤_
        change ∑ j,a j*b j≤packetSq s f x*packetSq s g x at H
        nlinarith
  have h1:0≤packetSq s (f+g) x:=Real.sqrt_nonneg _
  have h2:0≤packetSq s f x+packetSq s g x:=add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Actual l² duality for the collection of physical convolutions. The
uniform L¹ bound of all complex linear combinations is the only input. -/
theorem packetSq_top {ι:Type*} [Fintype ι] (s:ι→Spectrum) {B:ℝ} (hB:0≤B)
    (hK:∀ c:ι→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(s j).inverse z)∧(∫ z,‖∑ j,c j*(s j).inverse z‖)≤B)
    {f:Plane→ℂ} (hf:MemLp f 2 volume) (a:ℝ) (ha:∀ x,‖f x‖≤a) (x:Plane):
    packetSq s f x≤B*a:=by
  let R:=packetSq s f x
  have hR:0≤R:=Real.sqrt_nonneg _
  have ha0:0≤a:=(norm_nonneg (f (0:Plane))).trans (ha _)
  by_cases h:R=0
  · change R≤_;rw [h];positivity
  let c:ι→ℂ:=fun j=>star (packetConv (s j) f x)/(R:ℂ)
  have hRpos:0<R:=lt_of_le_of_ne hR (Ne.symm h)
  have hC:∑ j,‖c j‖^2≤1:=by
    unfold c
    simp_rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR,div_pow,div_eq_mul_inv,←sum_mul]
    rw [←packetSq_sq s f x]
    change R^2*(R^2)⁻¹≤1
    rw [mul_inv_cancel₀ (pow_ne_zero 2 h)]
  have he:∑ j,c j*packetConv (s j) f x=(R:ℂ):=by
    unfold c
    simp_rw [div_mul_eq_mul_div,show ∀ z:ℂ,star z*z=((‖z‖^2:ℝ):ℂ) by intro z;rw [mul_comm,Complex.ofReal_pow];exact Complex.mul_conj' z]
    rw [←sum_div,←Complex.ofReal_sum]
    have HR:∑ j,‖packetConv (s j) f x‖^2=R^2:=(packetSq_sq s f x).symm
    rw [HR,Complex.ofReal_pow,pow_two,mul_div_cancel_left₀ _ (by exact_mod_cast h)]
  have hI:∀ j,Integrable (fun y=>c j*((s j).inverse (x-y)*f y)):=fun j=>(kernel_convolution_mem (s j) f hf x).const_mul _
  have H:(R:ℂ)=∫ y,(∑ j,c j*(s j).inverse (x-y))*f y:=by
    rw [←he]
    unfold packetConv
    simp_rw [←integral_const_mul]
    rw [←integral_finsetSum _ (fun j _=>hI j)]
    apply integral_congr_ae
    filter_upwards with y
    rw [sum_mul]
    apply sum_congr rfl;intro j hj;ring
  let K:Plane→ℝ:=fun z=>‖∑ j,c j*(s j).inverse z‖
  have HK:Integrable K:=(hK c hC).1.norm
  have HQ:Integrable (fun y=>K (x-y)*a):=(HK.comp_sub_left x).mul_const _
  have Hnorm:‖∫ y,(∑ j,c j*(s j).inverse (x-y))*f y‖≤∫ y,K (x-y)*a:=by
    apply norm_integral_le_of_norm_le HQ
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha y) (norm_nonneg _)
  rw [←H,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR] at Hnorm
  rw [integral_mul_const,integral_sub_left_eq_self] at Hnorm
  exact Hnorm.trans (mul_le_mul_of_nonneg_right (hK c hC).2 ha0)

end
end R210.Actual

end

/-! ## R210.ActualMixedSquareInterpolation -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma ofReal_integral_sq (g:Plane→ℂ) (hg:MemLp g 2 volume):
    (∫⁻ x,ENNReal.ofReal (‖g x‖^2))=ENNReal.ofReal (∫ x,‖g x‖^2):=by
  have hI:Integrable (fun x=>‖g x‖^2):=(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x=>sq_nonneg _) hI.aestronglyMeasurable,
    ENNReal.ofReal_toReal]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>sq_nonneg _)).mp hI.2 |>.ne

lemma packetConv_l2norm (s:Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):
    (∫⁻ x,ENNReal.ofReal (‖packetConv s f x‖^2))=ENNReal.ofReal (‖T s.symbol (hf.toLp f)‖^2):=by
  have Ha:=packetConv_ae s hf
  have H:=lintegral_congr_ae (Ha.mono fun x hx=>show ENNReal.ofReal (‖packetConv s f x‖^2)=ENNReal.ofReal (‖T s.symbol (hf.toLp f) x‖^2) by rw [hx])
  rw [H,ofReal_integral_sq _ (Lp.memLp _),←l2_energy]

lemma packetSq_lintegral {ι:Type*} [Fintype ι] (s:ι→Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):
    (∫⁻ x,ENNReal.ofReal (packetSq s f x^2))=
      ENNReal.ofReal (∑ j,‖T (s j).symbol (hf.toLp f)‖^2):=by
  simp_rw [packetSq_sq,ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg ‖packetConv (s j) f _‖)]
  rw [lintegral_finsetSum _ (fun j _=>(packetConv_continuous (s j) hf).norm.measurable.pow_const 2 |>.ennreal_ofReal)]
  simp_rw [packetConv_l2norm _ hf]
  exact (ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg ‖T (s j).symbol (hf.toLp f)‖)).symm

/-- Actual fourth-power estimate for a finite collection of packet groups.
The squared frequency norm bound is summed over *all* the groups, whereas
the L¹ combination bound is uniform on each group separately. -/
theorem actual_mixed_packet_fourth {I ι:Type*} [Fintype I] [Fintype ι] [MeasurableSpace I] [MeasurableSingletonClass I]
    (s:I→ι→Spectrum) {A B:ℝ} (hA:0≤A) (hB:0<B)
    (hSpec:∀ ξ,∑ i,∑ j,‖s i j ξ‖^2≤A^2)
    (hK:∀ i,∀ c:ι→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(s i j).inverse z)∧(∫ z,‖∑ j,c j*(s i j).inverse z‖)≤B)
    (f:Plane→ℂ) (hf:Measurable f) (hf2:MemLp f 2 volume):
    (∑ i,∫⁻ x,ENNReal.ofReal (packetSq (s i) f x^4))≤
      ENNReal.ofReal (32*A^2*B^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^4)):=by
  let ν:Measure (Plane×I):=volume.prod Measure.count
  let S: (Plane→ℂ)→Plane×I→ℝ:=fun f z=>packetSq (s z.2) f z.1
  have hM:∀ f,Measurable f→MemLp f 2 volume→Measurable (S f):=by
    intro f hf h2
    exact measurable_from_prod_countable_left (fun i=>(packetSq_continuous (s i) h2).measurable)
  have hProd (f:Plane→ℂ) (hf:Measurable f) (h2:MemLp f 2 volume) (k:ℕ):
      (∫⁻ y,ENNReal.ofReal (S f y^k) ∂ν)=∑ i,∫⁻ x,ENNReal.ofReal (packetSq (s i) f x^k):=by
    unfold ν
    rw [lintegral_prod_symm _ ((hM f hf h2).pow_const k).ennreal_ofReal.aemeasurable,
      lintegral_count,tsum_fintype]
  have h2:∀ f,Measurable f→MemLp f 2 volume→(∫⁻ y,ENNReal.ofReal (S f y^2) ∂ν)≤
      ENNReal.ofReal (A^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^2)):=by
    intro f hf hf2
    rw [hProd f hf hf2 2]
    simp_rw [packetSq_lintegral _ hf2]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>sum_nonneg fun j _=>sq_nonneg _),ofReal_integral_sq _ hf2]
    rw [←ENNReal.ofReal_mul (sq_nonneg A)]
    have he:‖hf2.toLp f‖^2=∫ x,‖f x‖^2:=by
      rw [l2_energy];apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx;rw [hx]
    rw [←he]
    apply ENNReal.ofReal_le_ofReal
    have H:=frequency_energy_bound (fun ij:I×ι=>(s ij.1 ij.2).symbol) (A:=A^2) (fun ξ=>by
      rw [Fintype.sum_prod_type];exact hSpec ξ) (hf2.toLp f)
    rw [Fintype.sum_prod_type] at H
    exact H
  have H:=fourth_power_sublinear volume ν S hA hB hM
    (fun f hf h y=>Real.sqrt_nonneg _) (fun f g hf hg hfg hgg y=>packetSq_add (s y.2) hfg hgg y.1)
    h2 (fun f hf h2 a ha y=>packetSq_top (s y.2) hB.le (hK y.2) h2 a ha y.1) f hf hf2
  rwa [hProd f hf hf2 4] at H

end
end R210.Actual

end

/-! ## R210.ActualAffineKernels -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Matrix
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def pullSchwartz (A:Plane≃ₗ[ℝ]Plane) (s:𝓢(Plane,ℂ)):𝓢(Plane,ℂ):=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv s

lemma pullSchwartz_apply (A:Plane≃ₗ[ℝ]Plane) (s:𝓢(Plane,ℂ)) (ξ:Plane):
    pullSchwartz A s ξ=s (A ξ):=rfl

lemma det_adjoint_real (B:Plane→ₗ[ℝ]Plane):
    LinearMap.det (LinearMap.adjoint B)=LinearMap.det B:=by
  let e:=EuclideanSpace.basisFun (Fin 2) ℝ
  rw [←LinearMap.det_toMatrix e.toBasis,←LinearMap.det_toMatrix e.toBasis,LinearMap.toMatrix_adjoint e e,Matrix.det_conjTranspose]
  rfl

lemma det_equiv_ne (A:Plane≃ₗ[ℝ]Plane):LinearMap.det A.toLinearMap≠0:=by rw [←LinearEquiv.coe_det];exact Units.ne_zero (LinearEquiv.det A)

lemma det_equiv_symm (A:Plane≃ₗ[ℝ]Plane):
    LinearMap.det A.symm.toLinearMap=(LinearMap.det A.toLinearMap)⁻¹:=LinearEquiv.det_coe_symm A

def jacobian (A:Plane≃ₗ[ℝ]Plane):ℝ:=|(LinearMap.det A.toLinearMap)⁻¹|
lemma jacobian_pos (A:Plane≃ₗ[ℝ]Plane):0<jacobian A:=abs_pos.mpr (inv_ne_zero (det_equiv_ne A))

/-- Exact genuine Fourier kernel covariance under arbitrary invertible real
frequency-linear normalization, with the actual Haar Jacobian. -/
theorem actual_linear_kernel (A:Plane≃ₗ[ℝ]Plane) (s:𝓢(Plane,ℂ)) (x:Plane):
    (spectrumOfSchwartz (pullSchwartz A s)).inverse x =
      (jacobian A:ℂ)*(spectrumOfSchwartz s).inverse (LinearMap.adjoint A.symm.toLinearMap x):=by
  unfold Spectrum.inverse
  simp_rw [Real.fourierInv_eq',smul_eq_mul]
  let F0:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ (LinearMap.adjoint A.symm.toLinearMap x))*Complex.I)*s ξ
  have hF:Measurable F0:=by unfold F0;exact (by fun_prop:Measurable (fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ (LinearMap.adjoint A.symm.toLinearMap x))*Complex.I))).mul s.continuous.measurable
  have HA:=integral_map A.toLinearMap.continuous_of_finiteDimensional.measurable.aemeasurable
    (hF.aestronglyMeasurable : AEStronglyMeasurable F0 (Measure.map A.toLinearMap (volume:Measure Plane)))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_equiv_ne A),integral_smul_measure] at HA
  change ENNReal.toReal (ENNReal.ofReal (jacobian A)) • (∫ ξ,F0 ξ)=_ at HA
  rw [ENNReal.toReal_ofReal (jacobian_pos A).le,Complex.real_smul] at HA
  calc
    _=∫ ξ,F0 (A ξ):=by
      apply integral_congr_ae
      filter_upwards with ξ
      change Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*pullSchwartz A s ξ=_
      rw [pullSchwartz_apply]
      unfold F0
      rw [LinearMap.adjoint_inner_right]
      change _=Complex.exp (↑(2*Real.pi*inner ℝ (A.symm (A ξ)) x)*Complex.I)*s (A ξ)
      rw [LinearEquiv.symm_apply_apply]
    _=_:=HA.symm

/-- L¹ of a linear combination of the kernels is exactly invariant under
a common invertible frequency normalization. This allows the fine
packets to use a common slope, without losing a scale-dependent factor. -/
theorem actual_linear_kernel_L1 {ι:Type*} [Fintype ι] (A:Plane≃ₗ[ℝ]Plane)
    (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ):
    (∫ x,‖∑ j,c j*(spectrumOfSchwartz (pullSchwartz A (s j))).inverse x‖)=
      ∫ x,‖∑ j,c j*(spectrumOfSchwartz (s j)).inverse x‖:=by
  let B:=LinearMap.adjoint A.symm.toLinearMap
  let J:=jacobian A
  have hJ:0<J:=jacobian_pos A
  let G:Plane→ℝ:=fun x=>‖∑ j,c j*(spectrumOfSchwartz (s j)).inverse x‖
  have hG:Measurable G:=((continuous_finsetSum _ (fun j _=>continuous_const.mul (spectrumOfSchwartz (s j)).inverse_continuous)).norm).measurable
  have hDet:LinearMap.det B=(LinearMap.det A.toLinearMap)⁻¹:=by
    unfold B;rw [det_adjoint_real,det_equiv_symm]
  have hDet':LinearMap.det B≠0:=by rw [hDet];exact inv_ne_zero (det_equiv_ne A)
  have H:=integral_map B.continuous_of_finiteDimensional.measurable.aemeasurable
    (hG.aestronglyMeasurable:AEStronglyMeasurable G (Measure.map B (volume:Measure Plane)))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hDet',integral_smul_measure,hDet,inv_inv] at H
  have hAbs:|LinearMap.det A.toLinearMap|=J⁻¹:=by unfold J jacobian;rw [abs_inv,inv_inv]
  rw [hAbs,ENNReal.toReal_ofReal (inv_nonneg.mpr hJ.le),smul_eq_mul] at H
  calc
    _=∫ x,J*G (B x):=by
      apply integral_congr_ae
      filter_upwards with x
      simp_rw [actual_linear_kernel]
      change ‖∑ j,c j*((J:ℂ)*(spectrumOfSchwartz (s j)).inverse (B x))‖=J*G (B x)
      simp_rw [show ∀ a z:ℂ,a*((J:ℂ)*z)=(J:ℂ)*(a*z) by intro a z;ring,←mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hJ.le]
      rfl
    _=J*(∫ x,G (B x)):=integral_const_mul _ _
    _=J*(J⁻¹*(∫ x,G x)):=by rw [←H]
    _=_:=by rw [←mul_assoc,mul_inv_cancel₀ hJ.ne',one_mul]

end
end R210.Actual

end

/-! ## R210.ActualSmoothParameter -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2600000

def jointPartial {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i:Fin 2) (F:E×Plane→ℂ):E×Plane→ℂ:=fun z=>fderiv ℝ F z (0,axis i)

def jointIter {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i:Fin 2):ℕ→(E×Plane→ℂ)→(E×Plane→ℂ)
  | 0, F => F
  | k+1, F => jointPartial i (jointIter i k F)

lemma jointIter_smooth {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i:Fin 2) (k:ℕ) {F:E×Plane→ℂ} (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F):
    ContDiff ℝ (↑(⊤:ℕ∞)) (jointIter i k F):=by
  induction k with
  | zero=>exact hF
  | succ k ih=>
    unfold jointIter jointPartial
    exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply contDiff_const

lemma partialIter_support (s:𝓢(Plane,ℂ)) (i:Fin 2) (k:ℕ) :
    tsupport (⇑(partialIter i k s)) ⊆ tsupport (⇑s):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    apply le_trans _ ih
    apply closure_minimal _ isClosed_closure
    intro x hx
    have H: x∈Function.support (fderiv ℝ (⇑(partialIter i k s))):=by
      intro H
      apply hx
      simp only [partialIter,specPartial,SchwartzMap.lineDerivOp_apply_eq_fderiv]
      change fderiv ℝ (⇑(partialIter i k s)) x=0 at H
      rw [H,_root_.zero_apply]
    exact support_fderiv_subset ℝ H

/-- True smooth compactly supported slice of a jointly smooth parameter
family, with no assumptions about the derivative bounds. -/
def parameterSlice {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F) (p:E)
    (K:Set Plane) (hK:IsCompact K) (hs:∀ x,x∉K→F (p,x)=0):𝓢(Plane,ℂ):=
  R493.actualSchwartzOfCompact (fun x=>F (p,x)) (hF.comp (contDiff_prodMk_right p))
    (HasCompactSupport.intro (K:=K) hK hs)

lemma parameterSlice_apply {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F) (p:E)
    (K:Set Plane) (hK:IsCompact K) (hs:∀ x,x∉K→F (p,x)=0) (x:Plane):
    parameterSlice F hF p K hK hs x=F (p,x):=rfl

lemma slice_partial_true {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i:Fin 2) (k:ℕ) (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F)
    (p:E) (K:Set Plane) (hK:IsCompact K) (hs:∀ x,x∉K→F (p,x)=0):
    ∀ x,partialIter i k (parameterSlice F hF p K hK hs) x=jointIter i k F (p,x):=by
  induction k with
  | zero=>intro x;rfl
  | succ k ih=>
    intro x
    unfold partialIter specPartial jointIter jointPartial
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,show ⇑(partialIter i k (parameterSlice F hF p K hK hs))=(fun x=>jointIter i k F (p,x)) from funext ih]
    have H:HasFDerivAt (fun x=>jointIter i k F (p,x))
        ((fderiv ℝ (jointIter i k F) (p,x)).comp (ContinuousLinearMap.inr ℝ E Plane)) x:=
      ((jointIter_smooth i k hF).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)
    rw [H.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]

/-- Compact parameter control of genuine pure partial derivatives,
uniform throughout a fixed compact spatial support. -/
theorem parameter_derivative_bound {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F)
    (P:Set E) (hP:IsCompact P) (K:Set Plane) (hK:IsCompact K)
    (hs:∀ p∈P,∀ x,x∉K→F (p,x)=0) (i:Fin 2) (k:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ p (hp:p∈P) x,
      ‖partialIter i k (parameterSlice F hF p K hK (hs p hp)) x‖≤C:=by
  have H:Continuous (fun z:E×Plane=>‖jointIter i k F z‖):=(jointIter_smooth i k hF).continuous.norm
  obtain ⟨C,hC⟩:=(hP.prod hK).bddAbove_image H.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp x
  by_cases hx:x∈K
  · rw [slice_partial_true]
    exact (hC ⟨(p,x),⟨hp,hx⟩,rfl⟩).trans (le_max_left _ _)
  · have hSupp:tsupport (⇑(parameterSlice F hF p K hK (hs p hp)))⊆K:=by
      apply closure_minimal _ hK.isClosed
      intro z hz;by_contra hh;exact hz (hs p hp z hh)
    have hD: x∉tsupport (⇑(partialIter i k (parameterSlice F hF p K hK (hs p hp)))):=
      fun h=>hx (hSupp (partialIter_support _ _ _ h))
    rw [Function.notMem_support.mp (fun h=>hD (subset_tsupport _ h)),norm_zero]
    exact le_max_right _ _

end
end R210.Actual

end

/-! ## R210.ActualSmoothParameterEnergy -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000

lemma uniform_derivative_energy {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F)
    (P:Set E) (hP:IsCompact P) (K:Set Plane) (hK:IsCompact K)
    (hs:∀ p∈P,∀ x,x∉K→F (p,x)=0) (i:Fin 2) (k l:ℕ) (hl:l≠0):
    ∃ B:ℝ,0≤B ∧ ∀ p (hp:p∈P),(∫ x,‖partialIter i k (parameterSlice F hF p K hK (hs p hp)) x‖^l)≤B:=by
  obtain ⟨C,hC,H⟩:=parameter_derivative_bound F hF P hP K hK hs i k
  let V:ℝ:=(volume K).toReal
  refine ⟨C^l*V,by unfold V;positivity,?_⟩
  intro p hp
  let s:=parameterSlice F hF p K hK (hs p hp)
  let g:=partialIter i k s
  have hSupp:tsupport (⇑s)⊆K:=closure_minimal (fun x hx=>by
    by_contra h;exact hx (hs p hp x h)) hK.isClosed
  have hG:tsupport (⇑g)⊆K:=(partialIter_support s i k).trans hSupp
  have hGint:Integrable (fun x=>‖g x‖^l):=by
    have hh:IntegrableOn (fun x=>‖g x‖^l) K volume:=(g.continuous.norm.pow l).continuousOn.integrableOn_compact hK
    apply (hh.integrable_indicator hK.measurableSet).congr
    filter_upwards with x
    by_cases hx:x∈K
    · simp [hx]
    · rw [indicator_of_notMem hx,Function.notMem_support.mp (fun h=>hx (hG (subset_tsupport _ h))),norm_zero,zero_pow hl]
  have hE:∀ x,‖g x‖^l≤K.indicator (fun _=>C^l) x:=by
    intro x;by_cases hx:x∈K
    · rw [indicator_of_mem hx];exact pow_le_pow_left₀ (norm_nonneg _) (H p hp x) l
    · rw [indicator_of_notMem hx,Function.notMem_support.mp (fun h=>hx (hG (subset_tsupport _ h))),norm_zero,zero_pow hl]
  have hKint:Integrable (K.indicator (fun _=>C^l)):=
    (integrableOn_const (μ:=volume) (s:=K) (C:=C^l) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  calc
    _≤∫ x,K.indicator (fun _=>C^l) x:=integral_mono hGint hKint hE
    _=_:=by rw [integral_indicator hK.measurableSet,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul];unfold V;ring

end
end R210.Actual

end

/-! ## R210.ActualTranslateSchwartz -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical SchwartzMap FourierTransform
noncomputable section
set_option maxHeartbeats 2400000

def translateCompactSchwartz (s:𝓢(Plane,ℂ)) (h:HasCompactSupport (⇑s)) (c:Plane):𝓢(Plane,ℂ):=
  R493.actualSchwartzOfCompact (fun x=>s (x-c)) (s.smooth'.comp (contDiff_id.sub contDiff_const))
    (HasCompactSupport.intro ((h.isCompact.image (continuous_id.add continuous_const))) (fun x hx=>by
      apply Function.notMem_support.mp
      intro hS
      apply hx
      exact ⟨x-c,subset_tsupport _ hS,sub_add_cancel _ _⟩))

lemma translateCompactSchwartz_apply (s:𝓢(Plane,ℂ)) (h:HasCompactSupport (⇑s)) (c x:Plane):
    translateCompactSchwartz s h c x=s (x-c):=rfl

lemma translate_partial_iter (s:𝓢(Plane,ℂ)) (h:HasCompactSupport (⇑s)) (c:Plane) (i:Fin 2) (k:ℕ):
    ∀ x,partialIter i k (translateCompactSchwartz s h c) x=partialIter i k s (x-c):=by
  induction k with
  | zero=>intro x;rfl
  | succ k ih=>
    intro x
    unfold partialIter specPartial
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv,show ⇑(partialIter i k (translateCompactSchwartz s h c))=(fun x=>partialIter i k s (x-c)) from funext ih]
    have H:HasFDerivAt (fun y:Plane=>partialIter i k s (y-c))
        (fderiv ℝ (⇑(partialIter i k s)) (x-c)) x:=by
      have HD:HasFDerivAt (fun y:Plane=>y-c) (ContinuousLinearMap.id ℝ Plane) x:=(hasFDerivAt_id x).sub_const c
      have he : (fun y : Plane => partialIter i k s (y-c)) =
          (⇑(partialIter i k s) ∘ fun y => y-c) := rfl
      rw [he]
      simpa only [ContinuousLinearMap.comp_id] using
        (partialIter i k s).differentiable.differentiableAt.hasFDerivAt.comp x HD
    rw [H.fderiv]

lemma translate_partial_energy (s:𝓢(Plane,ℂ)) (h:HasCompactSupport (⇑s)) (c:Plane) (i:Fin 2) (k l:ℕ):
    (∫ x,‖partialIter i k (translateCompactSchwartz s h c) x‖^l)=∫ x,‖partialIter i k s x‖^l:=by
  simp_rw [translate_partial_iter]
  exact integral_sub_right_eq_self (μ:=(volume:Measure Plane)) (fun x:Plane=>‖partialIter i k s x‖^l) c

/-- Kernel-combination integrability for genuine Schwartz multipliers. -/
lemma schwartz_kernel_sum_integrable {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ):
    Integrable (fun z=>∑ j,c j*(spectrumOfSchwartz (s j)).inverse z):=by
  apply integrable_finsetSum
  intro j hj
  apply Integrable.const_mul
  change Integrable (𝓕⁻ (⇑(s j))) volume
  rw [SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ (s j)).integrable

/-- True adjacent translated normalized packet family: bounded overlap of
actual supports also bounds derivative overlap, with energies unchanged. -/
theorem translated_packet_bessel {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ))
    (hs:∀ j,HasCompactSupport (⇑(s j))) (c:ι→Plane)
    {R B:ℝ} (hB0:0≤B)
    (hO:∀ ξ,((Finset.univ.filter fun j=>ξ-c j∈tsupport (⇑(s j))).card:ℝ)≤R)
    (hB:∀ j,(∫ ξ,‖s j ξ‖^2)≤B)
    (hBD:∀ i:Fin 2,∀ j,(∫ ξ,‖partialIter i 2 (s j) ξ‖^2)≤B)
    (A:Plane≃ₗ[ℝ]Plane) (a:ι→ℂ) (ha:∑ j,‖a j‖^2≤1):
    Integrable (fun z=>∑ j,a j*(spectrumOfSchwartz (pullSchwartz A (translateCompactSchwartz (s j) (hs j) (c j)))).inverse z)∧
    (∫ x,‖∑ j,a j*(spectrumOfSchwartz (pullSchwartz A (translateCompactSchwartz (s j) (hs j) (c j)))).inverse x‖)≤
      Real.sqrt (∫ x,weightMoment x)*Real.sqrt (243*R*B):=by
  let t:=fun j=>translateCompactSchwartz (s j) (hs j) (c j)
  have hD:∀ i:Fin 2,∀ k:ℕ,∀ ξ,((Finset.univ.filter fun j=>partialIter i k (t j) ξ≠0).card:ℝ)≤R:=by
    intro i k ξ
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hO ξ)
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have H:partialIter i k (t j) ξ≠0:=(Finset.mem_filter.mp hj).2
    rw [translate_partial_iter] at H
    exact partialIter_support _ _ _ (subset_tsupport _ H)
  have hO':∀ ξ,((Finset.univ.filter fun j=>t j ξ≠0).card:ℝ)≤R:=hD 0 0
  have hB':∀ j,(∫ ξ,‖t j ξ‖^2)≤B:=fun j=>by
    change (∫ ξ,‖partialIter 0 0 (t j) ξ‖^2)≤B
    rw [translate_partial_energy]
    exact hB j
  have hBD':∀ i:Fin 2,∀ j,(∫ ξ,‖partialIter i 2 (t j) ξ‖^2)≤B:=fun i j=>by
    rw [translate_partial_energy];exact hBD i j
  refine ⟨schwartz_kernel_sum_integrable (fun j=>pullSchwartz A (t j)) a,?_⟩
  change (∫ x,‖∑ j,a j*(spectrumOfSchwartz (pullSchwartz A (t j))).inverse x‖)≤_
  rw [actual_linear_kernel_L1]
  exact actual_kernel_bessel t hB0 hO' (fun i=>hD i 2) hB' hBD' a ha

end
end R210.Actual

end
