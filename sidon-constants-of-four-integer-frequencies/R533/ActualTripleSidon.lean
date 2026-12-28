module
public import R533.ActualTripleOrbit
public import Mathlib.Algebra.Ring.Int.Parity

@[expose] public section
namespace R533.Actual
open Real Complex Finset
open scoped BigOperators
noncomputable section

theorem relation_cos_pos {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    0<Real.cos (π/relationLength k):=by
  have hL:(4:ℝ)≤(relationLength k:ℝ):=by exact_mod_cast hl
  have hθ:π/(relationLength k:ℝ)≤π/4:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hL
  have hθ0:0≤π/(relationLength k:ℝ):=by positivity
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith[Real.pi_pos],by linarith[Real.pi_pos]⟩

theorem triple_length_ge_four {A B:ℤ}(hA:0<A)(hAB:A<B):4≤relationLength (tripleRelation A B):=by
  rw[triple_relation_length hA hAB]
  omega

theorem triple_sidon_upper {A B:ℤ}(hA:0<A)(hAB:A<B)(hcop:Int.gcd A B=1):
    sidonBound (tripleTuple A B) (Real.cos (π/relationLength (tripleRelation A B)))⁻¹ :=by
  let k:=tripleRelation A B
  have hl:4≤relationLength k:=triple_length_ge_four hA hAB
  let c:=Real.cos (π/relationLength k)
  have hc:0<c:=relation_cos_pos k hl
  intro a M hM
  by_cases ha:a=0
  · rw[(coefficientMass_eq_zero_iff a).2 ha]
    exact mul_nonneg (inv_nonneg.mpr hc.le) ((norm_nonneg _).trans (hM 1 norm_one))
  have ha0:=coefficientMass_pos a ha
  let w:Fin 3→ℝ:=fun i=>‖a i‖/coefficientMass a
  have hw:probabilityWeights w:=by
    refine ⟨fun i=>div_nonneg (norm_nonneg _) ha0.le,?_⟩
    unfold w
    rw[←Finset.sum_div]
    exact div_self ha0.ne'
  let φ:Fin 3→ℝ:=fun i=>(a i).arg
  obtain ⟨x,hx,hcos⟩:=rank_one_uniform_lower k hl w hw (relationDot k φ)
  have horbit:phaseOrbit (tripleTuple A B) φ x:=(triple_orbit_iff A B hcop φ x).2 hx
  have hNorm:=phaseOrbit_cos_bound_to_norm (tripleTuple A B) a x horbit
  have hCM:=circleNorm_le_of_bound _ _ hM
  have H:cosineWeight w x=(∑i,‖a i‖*Real.cos (x i))/coefficientMass a:=by
    unfold cosineWeight w
    rw[Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw[H] at hcos
  have hmul:= (le_div_iff₀ ha0).1 hcos
  apply (le_inv_mul_iff₀ hc).2
  exact (by
    change c*coefficientMass a≤M
    linarith : c*coefficientMass a≤M)

theorem triple_odd_coordinate {A B:ℤ}(hcop:Int.gcd A B=1):
    ∃j:Fin 3,Odd (tripleRelation A B j):=by
  have H:=Int.gcd_eq_gcd_ab A B
  rw[hcop] at H
  rcases Int.even_or_odd A with ha|ha
  · rcases Int.even_or_odd B with hb|hb
    · obtain ⟨a,ha⟩:=ha
      obtain ⟨b,hb⟩:=hb
      have h2: (1:ℤ)=2*(a*Int.gcdA A B+b*Int.gcdB A B):=by
        push_cast at H
        linear_combination H+(Int.gcdA A B)*ha+(Int.gcdB A B)*hb
      omega
    · exact ⟨1,by simpa[tripleRelation] using hb.neg⟩
  · exact ⟨2,by simpa[tripleRelation] using ha⟩

def oneNegativePhase {m:ℕ}(j:Fin m)(i:Fin m):ℝ:=if i=j then π else 0

theorem oneNegativePhase_row {m:ℕ}(k:Fin m→ℤ)(j:Fin m)(hj:Odd (k j)):
    phaseCongruent (relationDot k (oneNegativePhase j)) π:=by
  classical
  have hsum:relationDot k (oneNegativePhase j)=(k j:ℝ)*π:=by
    simp[relationDot,oneNegativePhase,mul_ite,Finset.sum_ite_eq']
  obtain ⟨r,hr⟩:=hj
  refine ⟨r,?_⟩
  rw[hsum,hr]
  push_cast
  ring

theorem weighted_phase_laurent_re {m:ℕ}(n:Fin m→ℤ)(w φ:Fin m→ℝ)(s t:ℝ):
    (cis s*evalLaurent n (fun i=>(w i:ℂ)*cis (φ i)) (cis t)).re=
      ∑i,w i*Real.cos (φ i+s+(n i:ℝ)*t):=by
  unfold evalLaurent
  rw[Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[←cis_zpow,show cis s*((w i:ℂ)*cis (φ i)*cis ((n i:ℝ)*t))=
      (w i:ℂ)*(cis (φ i)*cis s*cis ((n i:ℝ)*t)) by ring,
    ←cis_add,←cis_add,Complex.mul_re]
  simp[cis_re]

/-- A genuine signed real coefficient witness attaining the three-point
phase minimum; its real-sign image at 1 is exactly one. -/
theorem triple_real_sign_witness {A B:ℤ}(hA:0<A)(hAB:A<B)(hcop:Int.gcd A B=1):
    ∃a s:Fin 3→ℂ, (∀i,realSign (s i))∧
      laurentBound (tripleTuple A B) a (Real.cos (π/relationLength (tripleRelation A B))) ∧
      evalLaurent (tripleTuple A B) (fun i=>s i*a i) 1=1 :=by
  classical
  let k:=tripleRelation A B
  have hl:4≤relationLength k:=triple_length_ge_four hA hAB
  let w:=relationWeight k
  have hw:=relationWeight_probability k (by omega)
  obtain ⟨j,hj⟩:=triple_odd_coordinate hcop
  let φ:=oneNegativePhase j
  let a:Fin 3→ℂ:=fun i=>(w i:ℂ)*cis (φ i)
  let signs:Fin 3→ℂ:=fun i=>cis (φ i)
  have hsign(i):realSign (signs i):=by
    by_cases h:i=j
    · right; simp[signs,φ,oneNegativePhase,h,cis_pi]
    · left; simp[signs,φ,oneNegativePhase,h,cis_zero]
  have hrow:phaseCongruent (relationDot k φ) π:=oneNegativePhase_row k j hj
  refine ⟨a,signs,hsign,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht⟩:=cis_represent hz
    obtain ⟨s,hs⟩:=rotate_to_real (evalLaurent (tripleTuple A B) a z)
    let x:Fin 3→ℝ:=fun i=>φ i+s+((tripleTuple A B i):ℝ)*t
    have ho:phaseOrbit (tripleTuple A B) φ x:=⟨s,t,fun i=>phaseCongruent_refl _⟩
    have hx:=phaseCongruent_trans ((triple_orbit_iff A B hcop φ x).1 ho) hrow
    have hUpper:=(relation_repeated_upper k hl x hx).1
    have H:=weighted_phase_laurent_re (tripleTuple A B) w φ s t
    change (cis s*evalLaurent (tripleTuple A B) a (cis t)).re=cosineWeight w x at H
    rw[ht,hs,Complex.ofReal_re] at H
    rw[H]
    exact hUpper
  · unfold evalLaurent a
    simp only[one_zpow,mul_one]
    have he(i):signs i*((w i:ℂ)*cis (φ i))=(w i:ℂ):=by
      rcases hsign i with h|h <;>
        change cis (φ i)=_ at h <;> simp[h,signs]
    calc
      _=∑i,(w i:ℂ):=Finset.sum_congr rfl fun i _=>he i
      _=1:=by exact_mod_cast hw.2

theorem triple_exact_real_complex {A B:ℤ}(hA:0<A)(hAB:A<B)(hcop:Int.gcd A B=1):
    signOperatorConstant (tripleTuple A B) realSign=
      (Real.cos (π/relationLength (tripleRelation A B)))⁻¹ ∧
    sidonConstant (tripleTuple A B)=
      (Real.cos (π/relationLength (tripleRelation A B)))⁻¹ :=by
  have hn:=triple_tuple_injective hA hAB
  let k:=tripleRelation A B
  let c:=Real.cos (π/relationLength k)
  have hc:0<c:=relation_cos_pos k (triple_length_ge_four hA hAB)
  have hr:=realSignConstant_isLeast (by decide :0<3) (tripleTuple A B) hn
  have hC:=sidonConstant_isLeast (by decide :0<3) (tripleTuple A B) hn
  have hUpper:=hC.2 (triple_sidon_upper hA hAB hcop)
  obtain ⟨a,s,hs,hP,hout⟩:=triple_real_sign_witness hA hAB hcop
  have H:=hr.1 a c hP s hs 1 norm_one
  rw[hout,norm_one] at H
  have hLower:c⁻¹≤signOperatorConstant (tripleTuple A B) realSign:=by
    rw[←one_div]
    exact (div_le_iff₀ hc).2 H
  have hMid:=signConst_real_le_complex (by decide :0<3) (tripleTuple A B) hn
  exact ⟨le_antisymm (hMid.trans hUpper) hLower,le_antisymm hUpper (hLower.trans hMid)⟩
end
end R533.Actual
