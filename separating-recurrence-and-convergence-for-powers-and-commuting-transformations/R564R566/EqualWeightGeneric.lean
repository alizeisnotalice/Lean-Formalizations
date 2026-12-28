module
public import R564R566.CyclicOrbit
public import R564R566.DistinctSample
public import R564R566.ScalarToPowerL2
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

universe extSys

variable {I:Type*} [Fintype I] [DecidableEq I]

def uniformSetWeight (B:Finset I) (i:I) : ℝ := if i∈B then 1/(B.card:ℝ) else 0

theorem uniformSetWeight_nonneg (B:Finset I) (i:I) : 0 ≤ uniformSetWeight B i := by
  unfold uniformSetWeight;split<;>positivity

theorem uniformSetWeight_sum (B:Finset I) (hB:B.Nonempty) : ∑ i,uniformSetWeight B i=1 := by
  unfold uniformSetWeight
  rw [←sum_filter]
  have h : (univ.filter fun i:I=>i∈B)=B := by ext i;simp
  rw [h,sum_const,nsmul_eq_mul]
  have hcard : (B.card:ℝ)≠0 := by exact_mod_cast hB.card_ne_zero
  field_simp

theorem uniformSetWeight_scalar (B:Finset I) (F:I → ℂ) :
    (∑i,(uniformSetWeight B i:ℂ)*F i)=(1/(B.card:ℂ))*(∑ i∈B,F i) := by
  classical
  simp_rw [uniformSetWeight,apply_ite (fun r:ℝ=>(r:ℂ)),Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast,ite_mul,Complex.ofReal_zero,zero_mul]
  rw [←sum_filter]
  have h : (univ.filter fun i:I=>i∈B)=B := by ext i;simp
  rw [h,mul_sum]

theorem normalize_weighted_sum (B:Finset I) (hB:B.Nonempty) (L ε:ℝ) (hL:0 < L)
    (hcard:|(B.card:ℝ)/L-1| ≤ ε) (F:I → ℂ) (hF:∀i,‖F i‖ ≤ 1) :
    ‖(∑i,(uniformSetWeight B i:ℂ)*F i)-(1/(L:ℂ))*(∑i∈B,F i)‖ ≤ ε := by
  rw [uniformSetWeight_scalar,←sub_mul,norm_mul]
  have hsum : ‖∑ i∈B,F i‖ ≤ (B.card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h:=sum_le_sum (s:=B) (fun i hi=>hF i)
    simpa using h
  refine (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans ?_
  have hB0 : (B.card:ℝ)≠0 := by exact_mod_cast hB.card_ne_zero
  have hc : 0 < (B.card:ℝ) := by exact_mod_cast hB.card_pos
  have hcast : (1/(B.card:ℂ)-1/(L:ℂ))=Complex.ofReal ((1:ℝ)/(B.card:ℝ)-1/L) := by
    push_cast; rfl
  rw [hcast,Complex.norm_real,Real.norm_eq_abs]
  calc
    _=|(1/(B.card:ℝ)-1/L)*(B.card:ℝ)| := by rw [abs_mul,abs_of_nonneg hc.le]
    _ ≤ _ := by
      have he : (1/(B.card:ℝ)-1/L)*(B.card:ℝ) = -( (B.card:ℝ)/L-1) := by field_simp <;> ring
      rwa [he,abs_neg]

theorem cyclic_row_scalar_bound {Ω:Type extSys} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (V:ProbabilityAction ℤ Ω μ) {k K:ℕ} (hK:0 < K) [NeZero (cyclicOrder k K)]
    (f:Fin (k+1) → Ω → ℂ) (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1)
    (D:ZMod (cyclicOrder k K) → ℝ) (hD:∀s,s.val>K → D s=0) (P z:ℤ)
    (a:ℝ) (ha:0 ≤ a) (hCube:cubeEnergy D (k+1) ≤ a^(2^(k+1))) :
    ‖∑s:ZMod (cyclicOrder k K),(D s:ℂ)*powerCorrelation V (fun i:Fin (k+1)=>(i.val:ℤ)) f (z+P*(s.val:ℤ))‖ ≤ 
      a*(cyclicOrder k K:ℝ)^2/(K:ℝ) := by
  have hNorm : ∀ω,‖cyclicCorrelation V f D P z ω‖ ≤ a := by
    intro ω
    exact le_of_pow_le_pow_left₀ (by positivity : (2^(k+1):ℕ)≠0) ha ((cyclicCorrelation_cube V f hb D P z ω).trans hCube)
  have hInt := norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ hNorm)
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at hInt
  rw [integrated_cyclic_correlation V hK f hf hb D hD P z,norm_mul,norm_div,norm_pow] at hInt
  simp only [Complex.norm_natCast] at hInt
  have hK0:0 < (K:ℝ) := by exact_mod_cast hK
  have hq0:0 < (cyclicOrder k K:ℝ) := by unfold cyclicOrder;positivity
  apply (le_div_iff₀ hK0).mpr
  have h1 := (div_le_iff₀ (sq_pos_of_pos hq0)).mp (show
    ((K:ℝ)*‖∑s:ZMod (cyclicOrder k K),(D s:ℂ)*powerCorrelation V (fun i:Fin (k+1)=>(i.val:ℤ)) f (z+P*(s.val:ℤ))‖)/(cyclicOrder k K:ℝ)^2 ≤ a by
      simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hInt)
  linarith

variable {Y:Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]

def extractionBudget (k K:ℕ) (Y:Type*) [Fintype Y] (a L M:ℝ) : ℝ :=
    ((Fintype.card Y:ℝ)*a*(cyclicOrder k K:ℝ)^2/(K:ℝ)+2*L^2/M)/L

/-- A finite weighted law in the cyclic model admits a distinct-column,
uniform equal-weight sample. The explicit error is independent of the
system, integer affine positions, and test functions. -/
theorem universal_extraction_generic (k K:ℕ) (hK:0 < K) [NeZero (cyclicOrder k K)]
    (π:Y×ZMod (cyclicOrder k K) → ℝ) (hπ:∀i,0 ≤ π i) (hπ1:∑i,π i=1)
    (hSupport:∀i,i.2.val=0 ∨ K < i.2.val  →  π i=0)
    (L M a:ℝ) (hL:0 < L) (hM:0 < M) (ha:0 ≤ a)
    (hAtom:∀i,L*π i ≤ 1) (hCap:∀s,∑y,π (y,s) ≤ 1/M)
    (hCube:2*((Fintype.card Y:ℝ)*4^(k+1)/(Fintype.card (ZMod (cyclicOrder k K)):ℝ)) ≤ a^(2^(k+1)))
    (hError:extractionBudget k K Y a L M < 1) :
    ∃ B:Finset (Y×ZMod (cyclicOrder k K)),B.Nonempty ∧
      (∀ i∈B,π i≠0) ∧ (∀i∈B,∀j∈B,i.2=j.2 → i=j) ∧
      |(B.card:ℝ)/L-1| ≤ extractionBudget k K Y a L M ∧
      (∀ {Ω:Type extSys} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
        (V:ProbabilityAction ℤ Ω μ) (P z:ℤ) (yVal:Y → ℤ) (f:Fin (k+1) → Ω → ℂ)
        (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1),
        ‖(∑ i,(uniformSetWeight B i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
            (z+yVal i.1+P*(i.2.val:ℤ))) -
          (∑ i,(π i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
            (z+yVal i.1+P*(i.2.val:ℤ)))‖ ≤ 2*extractionBudget k K Y a L M) := by
  classical
  let q := cyclicOrder k K
  let p : Y×ZMod q → ℝ := fun i=>L*π i
  have hp : ∀i,0 ≤ p i ∧ p i ≤ 1 := fun i=>⟨mul_nonneg hL.le (hπ i),hAtom i⟩
  have hp1 : ∑i,p i=L := by unfold p;rw [←mul_sum,hπ1,mul_one]
  have hpCap : ∀s,∑y,p (y,s) ≤ L/M := fun s=>by
    unfold p;rw [←mul_sum];simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hCap s) hL.le
  obtain ⟨ω,hω,hEnergy,hCol⟩ := bernCube_selected_outcome p hp (k+1) (by omega) L M hL hM hp1 hpCap
  let B := retainedSample ω
  have hπB : ∀i∈B,π i≠0 := by
    intro i hi he
    have hsel := retainedSample_subset ω hi
    have htrue := (mem_filter.mp hsel).2
    have hp0 : p i=0 := by simp [p,he]
    have hfalse:=bern_zero_probability p hp hω i hp0
    simp [htrue] at hfalse
  have hδ : ∀ y,∀s:ZMod q,K < s.val → bernRow p ω y s=0 := by
    intro y s hs
    have hp0 : p (y,s)=0:=by simp [p,hSupport (y,s) (Or.inr hs)]
    have he:=bern_zero_probability p hp hω (y,s) hp0
    simp [bernRow,bernCenter,boolReal,hp0,he]
  have H : ∀ {Ω:Type extSys} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
      (V:ProbabilityAction ℤ Ω μ) (P z:ℤ) (yVal:Y → ℤ) (f:Fin (k+1) → Ω → ℂ)
      (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1),
      ‖(1/(L:ℂ))*(∑ i∈B,powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
          (z+yVal i.1+P*(i.2.val:ℤ))) -
        (∑ i,(π i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
          (z+yVal i.1+P*(i.2.val:ℤ)))‖ ≤ extractionBudget k K Y a L M := by
    intro Ω _ μ _ V P z yVal f hf hb
    let cor := fun i:Y×ZMod q=>powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f (z+yVal i.1+P*(i.2.val:ℤ))
    have hCor : ∀i,‖cor i‖ ≤ 1 := fun i=>powerCorrelation_norm V _ f hb _
    have hrow : ∀y,‖∑s:ZMod q,(bernCenter p ω (y,s):ℂ)*cor (y,s)‖ ≤ a*(q:ℝ)^2/(K:ℝ) := by
      intro y
      exact cyclic_row_scalar_bound μ V hK f hf hb (bernRow p ω y) (hδ y) P (z+yVal y) a ha
        ((hEnergy y).trans hCube)
    have hSigned : ‖(∑i∈bernSelected ω,cor i)-(L:ℂ)*∑i,(π i:ℂ)*cor i‖ ≤ 
        (Fintype.card Y:ℝ)*a*(q:ℝ)^2/(K:ℝ) := by
      rw [selected_sum,mul_sum,←sum_sub_distrib]
      have he : ∀i,(boolReal (ω i):ℂ)*cor i-(L:ℂ)*((π i:ℂ)*cor i) =
        (bernCenter p ω i:ℂ)*cor i := by intro i; simp [bernCenter,p];ring
      simp_rw [he]
      rw [Fintype.sum_prod_type]
      refine (norm_sum_le _ _).trans ?_
      have h := sum_le_sum (fun y (_:y∈(univ:Finset Y))=>hrow y)
      simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc,mul_div_assoc] using h
    have hDelete:=retainedSample_cost ω cor hCor
    have hDiff : ‖(∑i∈B,cor i)-(L:ℂ)*∑i,(π i:ℂ)*cor i‖ ≤ 
        (Fintype.card Y:ℝ)*a*(q:ℝ)^2/(K:ℝ)+2*L^2/M := by
      have he : (∑i∈B,cor i)-(L:ℂ)*∑i,(π i:ℂ)*cor i =
        ((∑i∈bernSelected ω,cor i)-(L:ℂ)*∑i,(π i:ℂ)*cor i)-
        ((∑i∈bernSelected ω,cor i)-(∑i∈B,cor i)) := by ring
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add hSigned (hDelete.trans hCol))
    change ‖(1/(L:ℂ))*(∑i∈B,cor i)-∑i,(π i:ℂ)*cor i‖ ≤ _
    have hL' : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    rw [show (1/(L:ℂ))*(∑i∈B,cor i)-∑i,(π i:ℂ)*cor i =
      (1/(L:ℂ))*((∑i∈B,cor i)-(L:ℂ)*∑i,(π i:ℂ)*cor i) by field_simp [hL'] <;> ring,
      norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hL.le]
    exact (mul_le_mul_of_nonneg_left hDiff (by positivity)).trans_eq (by unfold extractionBudget;dsimp [q];ring)
  have hCard : |(B.card:ℝ)/L-1| ≤ extractionBudget k K Y a L M := by
    let Ω:=ULift.{extSys} Unit
    letI : MeasurableSpace Ω := ⊤
    let μ:Measure Ω := Measure.dirac (ULift.up ())
    letI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
    let V:ProbabilityAction ℤ Ω μ := {
      shift:=fun _ x=>x,shift_zero:=fun _=>rfl,shift_add:=fun _ _ _=>rfl,preserving:=fun _=>MeasurePreserving.id μ}
    have hh := H μ V 0 0 (fun _=>0) (fun _ _=>1) (by simp) (by simp)
    have hc : ∀ t, powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) (fun _ _=>1) t=1 := by
      intro t;simp [powerCorrelation,powerPoint]
    simp_rw [hc,mul_one,←Complex.ofReal_sum,hπ1,Complex.ofReal_one,sum_const,nsmul_eq_mul,mul_one] at hh
    have he : (1/(L:ℂ))*(B.card:ℂ)-1 = (((B.card:ℝ)/L-1):ℝ) := by push_cast;ring
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh
  have hB : B.Nonempty := by
    by_contra! hn
    rw [hn] at hCard
    simp at hCard
    linarith
  refine ⟨B,hB,hπB,fun i hi j hj he=>retainedSample_unique ω hi hj he,hCard,?_⟩
  intro Ω _ μ _ V P z yVal f hf hb
  let cor := fun i:Y×ZMod q=>powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f (z+yVal i.1+P*(i.2.val:ℤ))
  have hNorm := normalize_weighted_sum B hB L _ hL hCard cor (fun i=>powerCorrelation_norm V _ f hb _)
  have hSc := H μ V P z yVal f hf hb
  change ‖(∑i,(uniformSetWeight B i:ℂ)*cor i)-∑i,(π i:ℂ)*cor i‖ ≤ _
  have he : (∑i,(uniformSetWeight B i:ℂ)*cor i)-∑i,(π i:ℂ)*cor i =
      ((∑i,(uniformSetWeight B i:ℂ)*cor i)-(1/(L:ℂ))*∑i∈B,cor i)+
      ((1/(L:ℂ))*∑i∈B,cor i-∑i,(π i:ℂ)*cor i) := by ring
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

end PTZ.R564R566
