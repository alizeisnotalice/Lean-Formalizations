module
public import R533.ActualFullSupportBranchLower

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- The paper's explicit weight correction, using the closest multiple of π. -/
def fullWitnessDelta {m:ℕ}(k b:Fin m→ℤ)(β:ℝ):Fin m→ℝ:=
  fun i=>β*fullSign k i*fullB0 k b i/(fullM k b*tan (π/(relationLength k:ℝ)))

theorem fullWitness_properties {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(β:ℝ):
    (∑i,fullWitnessDelta k b β i)=0∧
    fullBeta k b (fullWitnessDelta k b β)=β∧
    (tan (π/(relationLength k:ℝ)))^2*fullDeltaEnergy k (fullWitnessDelta k b β)=β^2/fullM k b:=by
  let M:=fullM k b
  let g:=tan (π/(relationLength k:ℝ))
  let d:=fullWitnessDelta k b β
  have hg:0<g:=fullTan_pos k hl
  have hMp:0<M:=hM
  have hS:∑i,fullB0 k b i*fullSign k i=0:=fullB0_sign_zero k b hl
  refine ⟨?_,?_,?_⟩
  · unfold fullWitnessDelta
    have he(i:Fin m):β*fullSign k i*fullB0 k b i/(M*g)=β/(M*g)*(fullB0 k b i*fullSign k i):=by ring
    change (∑i,β*fullSign k i*fullB0 k b i/(M*g))=0
    simp_rw[he,←Finset.mul_sum,hS,mul_zero]
  · unfold fullBeta
    change g*(∑i,fullB0 k b i*(fullSign k i*d i/relationWeight k i))=β
    have he(i:Fin m):fullB0 k b i*(fullSign k i*d i/relationWeight k i)=
      (β/(M*g))*((fullB0 k b i)^2/relationWeight k i):=by
      unfold d fullWitnessDelta
      change _=_
      have H:fullB0 k b i*(fullSign k i*(β*fullSign k i*fullB0 k b i/(M*g))/relationWeight k i)=
        β/(M*g)*((fullB0 k b i)^2/relationWeight k i)*(fullSign k i)^2:=by ring
      change fullB0 k b i*(fullSign k i*(β*fullSign k i*fullB0 k b i/(M*g))/relationWeight k i)=_
      rw[H,fullSign_sq k hk i,mul_one]
    simp_rw[he,←Finset.mul_sum]
    change g*(β/(M*g)*M)=β
    field_simp [hMp.ne',hg.ne']
  · unfold fullDeltaEnergy
    change g^2*(∑i,(d i)^2/relationWeight k i)=β^2/M
    have he(i:Fin m):(d i)^2/relationWeight k i=(β/(M*g))^2*((fullB0 k b i)^2/relationWeight k i):=by
      unfold d fullWitnessDelta
      change (β*fullSign k i*fullB0 k b i/(M*g))^2/relationWeight k i=_
      rw[div_pow,mul_pow,mul_pow,fullSign_sq k hk i,mul_one]
      ring
    simp_rw[he,←Finset.mul_sum]
    change g^2*((β/(M*g))^2*M)=β^2/M
    field_simp [hMp.ne',hg.ne'] <;> ring

theorem fullWitness_bound {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(hD:0<transverseDistance k b)(hm:transverseDistance k b^2≤fullM k b)
    (β:ℝ)(hβ:|β|≤π/2)(i:Fin m):
    |fullWitnessDelta k b β i|≤(π/(2*tan (π/(relationLength k:ℝ))))*(transverseDistance k b)⁻¹:=by
  let M:=fullM k b
  let g:=tan (π/(relationLength k:ℝ))
  let D:=transverseDistance k b
  have hg:0<g:=fullTan_pos k hl
  have hMp:0<M:=hM
  have hR:=fullWeight_pos k hl hk i
  have hr:relationWeight k i≤1:=by
    rw[←(relationWeight_probability k (by omega)).2]
    exact Finset.single_le_sum (f:=relationWeight k) (fun j _=>(fullWeight_pos k hl hk j).le) (mem_univ i)
  have hS:(fullB0 k b i)^2/relationWeight k i≤M:=Finset.single_le_sum
    (f:=fun j=>(fullB0 k b j)^2/relationWeight k j)
    (fun j _=>div_nonneg (sq_nonneg _) (fullWeight_pos k hl hk j).le) (mem_univ i)
  have hB:|fullB0 k b i|≤√M:=by
    apply (Real.le_sqrt (abs_nonneg _) hMp.le).2
    rw[sq_abs]
    calc
      _≤M*relationWeight k i:=(div_le_iff₀ hR).1 hS
      _≤M*1:=mul_le_mul_of_nonneg_left hr hMp.le
      _=_:=mul_one _
  have hD':D≤√M:=(Real.le_sqrt hD.le hMp.le).2 hm
  have hSqrt:0<√M:=Real.sqrt_pos.2 hMp
  unfold fullWitnessDelta
  change |β*fullSign k i*fullB0 k b i/(M*g)|≤(π/(2*g))*D⁻¹
  rw[abs_div,abs_mul,abs_mul,fullSign_abs k hk i,mul_one,abs_of_pos (mul_pos hMp hg)]
  calc
    _≤((π/2)*√M)/(M*g):=div_le_div_of_nonneg_right (mul_le_mul hβ hB (abs_nonneg _) (by positivity)) (by positivity)
    _=(π/(2*g))*(√M)⁻¹:=by
      have hEq: M=(√M)^2:=(Real.sq_sqrt hMp.le).symm
      calc
        _=((π/2)*√M)/((√M)^2*g):=by rw[Real.sq_sqrt hMp.le]
        _=_:=by field_simp [hSqrt.ne',hg.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left ((inv_le_inv₀ hSqrt hD).2 hD') (by positivity)

theorem fullWitness_branches {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(hD:0<transverseDistance k b)(hm:transverseDistance k b^2≤fullM k b):
    ∃s:ℝ,∃Δ:Fin m→ℝ,(∑i,Δ i)=0∧
      (∀i,|Δ i|≤(π/(2*tan (π/(relationLength k:ℝ))))*(transverseDistance k b)⁻¹)∧
      ∀e:ℝ,e=1∨e= -1→fullBranchValue k b Δ 0 s e=fullLeading k b:=by
  obtain ⟨j,β,hα,hβ,h1,h2⟩:=fullDistance_antipodal_exact (fullAlpha k b)
  let Δ:=fullWitnessDelta k b β
  obtain ⟨hsum,hB,hE⟩:=fullWitness_properties k b hl hk hM β
  have hβb:|β|≤π/2:=hβ ▸ (fullHalfDistance_bounds _).2
  have hβsq:β^2=fullA k b^2:=by rw[←sq_abs,hβ];rfl
  refine ⟨((j:ℝ)+1)*π,Δ,hsum,fullWitness_bound k b hl hk hM hD hm β hβb,fun e he=>?_⟩
  unfold fullBranchValue fullLeading
  change _=_
  rw[hB]
  have HH:cos (π/(relationLength k:ℝ))/2*(tan (π/(relationLength k:ℝ)))^2*fullDeltaEnergy k Δ=
    cos (π/(relationLength k:ℝ))/2*(β^2/fullM k b):=by rw[mul_assoc,hE]
  rw[HH,hβsq]
  rcases he with rfl|rfl
  · simp only[one_mul];rw[h1];ring
  · rw[show ((j:ℝ)+1)*π-(-1)*(fullAlpha k b-β)=((j:ℝ)+1)*π+(fullAlpha k b-β) by ring,h2]
    ring
end
end R533.Actual
