module

public import Gilbert.Signs

/-! ## Gilbert.Chi -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Signs
/-- Gaussian comparison plus a counting argument over q independent rows.
We use the finite sample space J^q itself, with no external probability oracle. -/
theorem square_tail {J : Type*} [Fintype J] [DecidableEq J] (q : ℕ) (X : J → ℝ) (V c Y : ℝ)
    (a0 : 0<1-V*c^2/2)
    (mgf : ∀ t:ℝ,(∑ i,Real.exp (t*X i))≤(Fintype.card J:ℝ)*Real.exp (V*t^2/2)) :
    ((Finset.univ.filter (fun j : Fin q→J => Y ≤ ∑ i,(X (j i))^2)).card:ℝ)*
      Real.exp (c^2*Y/4) ≤ ((Fintype.card J:ℝ)/Real.sqrt (1-V*c^2/2))^q := by
  classical
  let f (j : Fin q→J) := Real.exp (c^2*(∑ i,(X (j i))^2)/4)
  let B := Finset.univ.filter (fun j : Fin q→J => Y ≤ ∑ i,(X (j i))^2)
  have pt (j : Fin q→J) (hj : j∈B) : Real.exp (c^2*Y/4) ≤ f j := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hj).2 (sq_nonneg c)) (by norm_num)
  change (B.card:ℝ)*_ ≤ _
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply (Finset.sum_le_sum pt).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun j _ _ => (Real.exp_pos _).le)).trans
  have form (j : Fin q→J) : f j=∏ i,Real.exp ((c*X (j i))^2/4) := by
    dsimp only [f]
    rw [←Real.exp_sum]; congr 1
    rw [Finset.mul_sum,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  rw [Finset.sum_congr rfl (fun j _ => form j),←Fintype.prod_sum (fun (_ : Fin q) (j : J) => Real.exp ((c*X j)^2/4)),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (square_mgf X V c a0 mgf) _

/-- Exact chi-square Chernoff factor for q finite independent subgaussians. -/
theorem chi {J : Type*} [Fintype J] [DecidableEq J] (q : ℕ) (X : J → ℝ) {V ell : ℝ}
    (V0 : 0<V) (ell1 : 1≤ell) (mgf : ∀ t:ℝ,(∑ i,Real.exp (t*X i))≤(Fintype.card J:ℝ)*Real.exp (V*t^2/2)) :
    ((Finset.univ.filter (fun j : Fin q→J => (q:ℝ)*V*ell ≤ ∑ i,(X (j i))^2)).card:ℝ) ≤
      (Fintype.card J:ℝ)^q * Real.exp (-(q:ℝ)*(ell-1-Real.log ell)/2) := by
  classical
  let c := Real.sqrt (2*(1-1/ell)/V)
  have lp : 0<ell := by linarith
  have Q : 0≤1-1/ell := sub_nonneg.mpr ((div_le_one lp).mpr ell1)
  have cs : c^2=2*(1-1/ell)/V := Real.sq_sqrt (by positivity)
  have a : 1-V*c^2/2=1/ell := by rw [cs]; field_simp [V0.ne',lp.ne']; ring
  have ct : c^2*((q:ℝ)*V*ell)/4=(q:ℝ)*(ell-1)/2 := by rw [cs]; field_simp [V0.ne',lp.ne']; ring
  have T := square_tail q X V c ((q:ℝ)*V*ell) (by rw [a]; positivity) mgf
  rw [a,ct,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one,div_div_eq_mul_div,div_one,mul_pow] at T
  have sq : (Real.sqrt ell)^q = Real.exp ((q:ℝ)*(Real.log ell/2)) := by
    rw [Real.exp_nat_mul,←Real.log_sqrt lp.le,Real.exp_log (Real.sqrt_pos.mpr lp)]
  rw [sq] at T
  apply (mul_le_mul_iff_of_pos_right (Real.exp_pos ((q:ℝ)*(ell-1)/2))).mp
  apply T.trans
  apply le_of_eq
  rw [mul_assoc,←Real.exp_add]
  congr 2; ring

/-- Every matrix entry is a fair sign; the signed combination v is deterministic.
Taking coefficients in {−1,0,1} makes V precisely the number of selected coordinates. -/
theorem sign_matrix_chi (k q : ℕ) (v : Fin k→ℝ) (ell : ℝ) (L : 1≤ell)
    (pos : 0<∑ i,(v i)^2) :
    ((Finset.univ.filter (fun A : Fin q→Fin k→Bool =>
      (q:ℝ)*(∑ i,(v i)^2)*ell ≤ ∑ j,(∑ i,bit (A j i)*v i)^2)).card:ℝ) ≤
      ((2:ℝ)^k)^q*Real.exp (-(q:ℝ)*(ell-1-Real.log ell)/2) := by
  classical
  have D : (Fintype.card (Fin k→Bool):ℝ)=(2:ℝ)^k := by simp
  apply (chi q (fun σ : Fin k→Bool => ∑ i,bit (σ i)*v i) pos L (fun t => by
    rw [D,mul_comm (∑ i,(v i)^2)]; exact linear_mgf v t)).trans_eq
  rw [D]
end GS.Signs

end
end

/-! ## Gilbert.Frame -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Signs
/-- Simultaneous strict upper estimates for a finite library of nonzero tests,
with one common, genuinely discrete sign matrix. -/
theorem simultaneous {ι : Type*} [DecidableEq ι] (t : Finset ι) (k q : ℕ)
    (v : ι → Fin k → ℝ) (u : ι → ℝ) (h1 : ∀ j∈t,1≤u j)
    (hpos : ∀ j∈t,0<∑ i,(v j i)^2)
    (hbudget : (∑ j∈t,Real.exp (-(q:ℝ)*(u j-1-Real.log (u j))/2))<1) :
    ∃ A : Fin q → Fin k → Bool, ∀ j∈t,
      (∑ a,(∑ i,bit (A a i)*v j i)^2)<(q:ℝ)*(∑ i,(v j i)^2)*u j := by
  classical
  let N : ℝ := ((2:ℝ)^k)^q
  have N0 : 0<N := by positivity
  let B (j : ι) := Finset.univ.filter (fun A : Fin q→Fin k→Bool =>
      (q:ℝ)*(∑ i,(v j i)^2)*u j ≤ ∑ a,(∑ i,bit (A a i)*v j i)^2)
  have cardB (j : ι) (hj:j∈t) : ((B j).card:ℝ) ≤ N*Real.exp (-(q:ℝ)*(u j-1-Real.log (u j))/2) :=
    sign_matrix_chi _ _ _ _ (h1 j hj) (hpos j hj)
  have ub : ((t.biUnion B).card:ℝ) ≤ ∑ j∈t, ((B j).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (t.biUnion B).card ≤ ∑ j∈t,(B j).card)
  have strict : ((t.biUnion B).card:ℝ)<N := by
    apply (ub.trans (Finset.sum_le_sum cardB)).trans_lt
    rw [←Finset.mul_sum]; simpa using mul_lt_mul_of_pos_left hbudget N0
  by_contra! bad
  have eq : t.biUnion B=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro A
    obtain ⟨j,hj,hA⟩ := bad A
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩⟩
  rw [eq] at strict
  simpa [N] using strict
end GS.Signs

end
end

/-! ## Gilbert.FrameColumns -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Signs
def column {q k : ℕ} (A : Fin q → Fin k → Bool) (i : Fin k) : Space q :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm (fun j => bit (A j i)/Real.sqrt q)

theorem column_unit {q k : ℕ} (hq : 0<q) (A : Fin q→Fin k→Bool) (i : Fin k) : ‖column A i‖=1 := by
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have coord (j : Fin q) : ‖column A i j‖^2=1/(q:ℝ) := by
    change ‖bit (A j i)/Real.sqrt q‖^2=_
    rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt qp.le]
    cases A j i <;> norm_num [bit]
  have sq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin q => ℝ) (column A i)
  simp only [coord,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sq
  have M : (q:ℝ)*(1/(q:ℝ))=1 := by field_simp
  rw [M] at sq
  nlinarith [norm_nonneg (column A i)]

theorem norm_combination {k q : ℕ} (A : Fin q→Fin k→Bool) (v : Fin k→ℝ) :
    ‖∑ i,v i • column A i‖^2 = (∑ a,(∑ i,bit (A a i)*v i)^2)/(q:ℝ) := by
  let F := EuclideanSpace.equiv (Fin q) ℝ
  have calc_coord (j:Fin q) : (∑ i,v i • column A i) j=(∑ i,bit (A j i)*v i)/Real.sqrt q := by
    change F (∑ i,v i • column A i) j=_
    rw [map_sum,Finset.sum_apply,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    change v i*(bit (A j i)/Real.sqrt q)=_
    ring
  rw [PiLp.norm_sq_eq_of_L2,Finset.sum_div]
  apply Finset.sum_congr rfl; intro a _
  rw [calc_coord,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (Nat.cast_nonneg q)]

theorem exists_frame {ι : Type*} [DecidableEq ι] (t : Finset ι) (k q : ℕ) (hq : 0<q)
    (v : ι → Fin k → ℝ) (u : ι → ℝ) (h1 : ∀ j∈t,1≤u j)
    (hpos : ∀ j∈t,0<∑ i,(v j i)^2)
    (hbudget : (∑ j∈t,Real.exp (-(q:ℝ)*(u j-1-Real.log (u j))/2))<1) :
    ∃ E : Fin k→Space q, (∀ i,‖E i‖=1) ∧
      ∀ j∈t, ‖∑ i,v j i • E i‖^2 < (∑ i,(v j i)^2)*u j := by
  obtain ⟨A,hA⟩ := simultaneous t k q v u h1 hpos hbudget
  refine ⟨column A,column_unit hq A,fun j hj => ?_⟩
  rw [norm_combination]
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hq : 0<(q:ℝ))).mpr
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hA j hj

/-- Exact number of choices of s columns, with arbitrarily assigned signs, is
binom(k,s) 2^s, estimated in the entropy scale, not crudely by (2k)^s. -/
theorem signed_choices_le (k s : ℕ) (hs : 0<s) (hk : 0<k) :
    (k.choose s:ℝ)*2^s ≤ Real.exp ((s:ℝ)*(1+Real.log (2*k/s))) := by
  have sp : (0:ℝ)<s := by exact_mod_cast hs
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have M := Real.pow_div_factorial_le_exp (s:ℝ) sp.le s
  have e := mul_le_mul_of_nonneg_left M (by positivity : 0≤(2*(k:ℝ)/s)^s)
  have form : (2*(k:ℝ)/s)^s*((s:ℝ)^s/(s.factorial:ℝ))=(k:ℝ)^s/(s.factorial:ℝ)*2^s := by
    rw [div_pow,mul_pow]
    field_simp <;> ring
  rw [form] at e
  apply (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div s k) (by positivity : (0:ℝ)≤2^s)).trans
  apply e.trans_eq
  rw [add_comm 1, mul_add,Real.exp_add,Real.exp_nat_mul, Real.exp_log (by positivity),mul_one]
end GS.Signs

end
end

/-! ## Gilbert.SparseFrame -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Signs
abbrev Word (k : ℕ) := (S : Finset (Fin k)) × (S→Bool)
def wordCoeff {k : ℕ} (w : Word k) (i : Fin k) : ℝ :=
  if h : i∈w.1 then bit (w.2 ⟨i,h⟩) else 0
def tests (k s : ℕ) : Finset (Word k) := (Finset.univ.powersetCard s).sigma (fun _ => Finset.univ)

theorem coeff_energy {k : ℕ} (w : Word k) : (∑ i,(wordCoeff w i)^2)=(w.1.card:ℝ) := by
  classical
  have point (i : Fin k) : (wordCoeff w i)^2 = if i∈w.1 then 1 else 0 := by
    by_cases hi : i∈w.1
    · simp only [wordCoeff,dif_pos hi,if_pos hi]
      cases w.2 ⟨i,hi⟩ <;> norm_num [bit]
    · simp [wordCoeff,hi]
  simp [point]

theorem mem_tests {k s : ℕ} {w : Word k} : w∈tests k s ↔ w.1.card=s := by
  classical
  simp [tests,Finset.mem_powersetCard]

theorem count_tests (k s : ℕ) : (tests k s).card=k.choose s*2^s := by
  classical
  rw [tests, Finset.card_sigma]
  calc
    _ = ∑ _ ∈ Finset.univ.powersetCard s, 2^s := by
      apply Finset.sum_congr rfl; intro S hS
      have eq := (Finset.mem_powersetCard.mp hS).2
      simp [eq]
    _ = _ := by simp [Finset.card_powersetCard]

/-- An actual Euclidean frame satisfying every signed subset test, simultaneously,
under the stated explicit sum of failure probabilities. -/
theorem sparse_frame (k q : ℕ) (hq : 0<q) (u : ℕ→ℝ) (h1 : ∀ s∈Finset.Icc 1 k,1≤u s)
    (budget : (∑ s∈Finset.Icc 1 k, ((k.choose s:ℝ)*2^s)*
      Real.exp (-(q:ℝ)*(u s-1-Real.log (u s))/2)) < 1) :
    ∃ E : Fin k→Space q, (∀ i,‖E i‖=1) ∧ ∀ w : Word k, w.1.Nonempty →
      ‖∑ i,wordCoeff w i • E i‖^2 < (w.1.card:ℝ)*u w.1.card := by
  classical
  let T := (Finset.Icc 1 k).sigma (fun s => tests k s)
  have hb : (∑ z∈T, Real.exp (-(q:ℝ)*(u z.1-1-Real.log (u z.1))/2)) < 1 := by
    dsimp only [T]; rw [Finset.sum_sigma]
    simpa only [Finset.sum_const,nsmul_eq_mul,count_tests,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using budget
  obtain ⟨E,unit,size⟩ := exists_frame T k q hq (fun z => wordCoeff z.2) (fun z => u z.1)
    (fun z hz => h1 _ (Finset.mem_sigma.mp hz).1) (fun z hz => by
      rw [coeff_energy,mem_tests.mp (Finset.mem_sigma.mp hz).2]
      exact Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_sigma.mp hz).1).1) hb
  refine ⟨E,unit,fun w hw => ?_⟩
  have hsk : w.1.card≤k := by simpa using Finset.card_le_univ w.1
  have hz : (⟨w.1.card,w⟩ : Σ _ : ℕ, Word k) ∈ T :=
    Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hw,hsk⟩,mem_tests.mpr rfl⟩
  simpa only [coeff_energy] using size ⟨w.1.card,w⟩ hz
end GS.Signs

end
end

/-! ## Gilbert.SparseEntropy -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Signs
theorem log_tail (u : ℝ) (hu:8≤u) : u/2≤u-1-Real.log u := by
  have pos : 0<u/4 := by linarith
  have four : (Real.log 4)≤2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; linarith
  have H := Real.log_le_sub_one_of_pos pos
  rw [Real.log_div (by linarith) (by norm_num)] at H
  linarith

def sizeEntropy (k s : ℕ) : ℝ := (s:ℝ)*(1+Real.log (2*k/s))
def largeCut (k q s : ℕ) : ℝ := 8*(1+sizeEntropy k s/q)

theorem entropy_nonneg {k s : ℕ} (hs : s∈Finset.Icc 1 k) : 0 ≤ sizeEntropy k s := by
  have a : (0:ℝ)<s := by exact_mod_cast (Finset.mem_Icc.mp hs).1
  have b : (s:ℝ)≤k := by exact_mod_cast (Finset.mem_Icc.mp hs).2
  have c := Real.log_nonneg ((one_le_div a).mpr (by linarith : (s:ℝ)≤2*k))
  dsimp [sizeEntropy]; positivity

theorem largeCut_budget (k q : ℕ) (hq : 0<q) (s : ℕ) (hs : s∈Finset.Icc 1 k) :
    ((k.choose s:ℝ)*2^s)*Real.exp (-(q:ℝ)*(largeCut k q s-1-Real.log (largeCut k q s))/2) ≤
      Real.exp (-2*(q:ℝ)) := by
  let L := sizeEntropy k s
  let u := largeCut k q s
  have en : 0≤L := entropy_nonneg hs
  have pos : (0:ℝ)<q := by exact_mod_cast hq
  have hu : 8≤u := by
    change 8≤8*(1+L/q)
    linarith [div_nonneg en pos.le]
  have h := mul_le_mul_of_nonneg_left (log_tail u hu) pos.le
  have mul : (q:ℝ)*u=8*q+8*L := by dsimp only [u,largeCut,L]; field_simp <;> ring
  have sn : 0<s := (Finset.mem_Icc.mp hs).1
  have kn : 0<k := sn.trans_le (Finset.mem_Icc.mp hs).2
  apply (mul_le_mul_of_nonneg_right (signed_choices_le k s sn kn) (Real.exp_pos _).le).trans
  rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
  change L + -(q:ℝ)*(u-1-Real.log u)/2 ≤ _
  linarith only [h,mul,en]

/-- A single q-dimensional frame satisfying the correct signed sparse sum threshold
simultaneously at all nonzero cardinalities; condition for existence is completely
explicit (k < exp(2q)) and independent of the tested support. -/
theorem all_sizes_frame (k q : ℕ) (hq : 0<q) (hkq : (k:ℝ)*Real.exp (-2*(q:ℝ))<1) :
    ∃ E : Fin k→Space q, (∀ i,‖E i‖=1) ∧ ∀ w : Word k, w.1.Nonempty →
      ‖∑ i,wordCoeff w i • E i‖^2 < (w.1.card:ℝ)*largeCut k q w.1.card := by
  apply sparse_frame k q hq (largeCut k q)
  · intro s hs
    have e := entropy_nonneg hs
    dsimp [largeCut]; linarith [div_nonneg e (Nat.cast_nonneg q : (0:ℝ)≤q)]
  · apply (Finset.sum_le_sum (largeCut_budget k q hq)).trans_lt
    simpa using hkq
end GS.Signs

end
end

/-! ## Gilbert.FrameScopes -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Signs
def scopedTests {k : ℕ} (B : Finset (Fin k)) (s : ℕ) : Finset (Word k) :=
  (B.powersetCard s).sigma (fun _ => Finset.univ)

theorem mem_scoped {k s : ℕ} {B : Finset (Fin k)} {w:Word k} :
    w∈scopedTests B s ↔ w.1⊆B ∧ w.1.card=s := by
  simp [scopedTests,Finset.mem_powersetCard]

theorem count_scoped {k : ℕ} (B:Finset (Fin k)) (s:ℕ) :
    (scopedTests B s).card=B.card.choose s*2^s := by
  classical
  rw [scopedTests,Finset.card_sigma]
  calc
    _ = ∑ _∈B.powersetCard s, 2^s := by
      apply Finset.sum_congr rfl; intro S hS
      have h := (Finset.mem_powersetCard.mp hS).2
      simp [h]
    _ = _ := by simp [Finset.card_powersetCard]

/-- Distinct scopes may overlap freely. Each scope can test selected sizes with its
own threshold, e.g. all sizes within each level plus 2-sparse tests across levels. -/
theorem scope_frame {ι : Type*} [DecidableEq ι] (k q : ℕ) (hq:0<q) (F : Finset ι)
    (B : ι→Finset (Fin k)) (sizes : ι→Finset ℕ) (u : ι→ℕ→ℝ)
    (admiss : ∀ j∈F,∀ s∈sizes j, 0<s ∧ 1≤u j s)
    (budget : (∑ j∈F,∑ s∈sizes j, (((B j).card.choose s:ℝ)*2^s)*
       Real.exp (-(q:ℝ)*(u j s-1-Real.log (u j s))/2))<1) :
    ∃ E : Fin k→Space q,(∀ i,‖E i‖=1) ∧ ∀ j∈F,∀ w : Word k,w.1⊆B j →
      w.1.card∈sizes j → ‖∑ i,wordCoeff w i • E i‖^2 < (w.1.card:ℝ)*u j w.1.card := by
  classical
  let T := F.sigma (fun j => (sizes j).sigma (fun s => scopedTests (B j) s))
  let V := fun z : (Σ _ : ι, Σ _ : ℕ, Word k) => wordCoeff z.2.2
  let U := fun z : (Σ _ : ι, Σ _ : ℕ, Word k) => u z.1 z.2.1
  have admissT z (hz:z∈T) : 1≤U z ∧ 0<∑ i,(V z i)^2 := by
    obtain ⟨j,s,w⟩ := z
    obtain ⟨hj,hsw⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hs,hw⟩ := Finset.mem_sigma.mp hsw
    obtain ⟨hsp,hu⟩ := admiss j hj s hs
    refine ⟨hu,?_⟩
    change 0<∑ i,(wordCoeff w i)^2
    rw [coeff_energy,(mem_scoped.mp hw).2]; exact Nat.cast_pos.mpr hsp
  have hb : (∑ z∈T,Real.exp (-(q:ℝ)*(U z-1-Real.log (U z))/2))<1 := by
    dsimp only [T,U]; simp_rw [Finset.sum_sigma]
    simpa only [Finset.sum_const,nsmul_eq_mul,count_scoped,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using budget
  obtain ⟨E,hu,h⟩ := exists_frame T k q hq V U (fun z hz => (admissT z hz).1) (fun z hz => (admissT z hz).2) hb
  refine ⟨E,hu,fun j hj w hw hs => ?_⟩
  have hz : (⟨j,⟨w.1.card,w⟩⟩ : Σ _ : ι, Σ _ : ℕ, Word k)∈T :=
    Finset.mem_sigma.mpr ⟨hj,Finset.mem_sigma.mpr ⟨hs,mem_scoped.mpr ⟨hw,rfl⟩⟩⟩
  simpa only [V,U,coeff_energy] using h ⟨j,⟨w.1.card,w⟩⟩ hz

/-- A pointwise elementary chi-tail estimate near λ=1; no asymptotic Taylor
expansion or unspecified universal constant. -/
theorem small_chi {u : ℝ} (h0 : 0≤u) (h1:u≤1) : u^2/9 ≤ u-Real.log (1+u) := by
  let h := Real.sqrt (1+u)
  have sq : h^2=1+u := Real.sq_sqrt (by linarith)
  have pos : 0<h := Real.sqrt_pos.mpr (by linarith)
  have hi : h≤2 := by nlinarith
  have lo : 1≤h := by nlinarith
  have log := Real.log_le_sub_one_of_pos pos
  rw [←sq,Real.log_pow]; push_cast
  have fact : u=(h-1)*(h+1) := by nlinarith
  have ua : u≤3*(h-1) := by nth_rw 1 [fact]; nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have qa := mul_self_le_mul_self h0 ua
  nlinarith only [qa,log,sq]
end GS.Signs

end
end

/-! ## Gilbert.Coherence -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Signs
def pairWord {k : ℕ} (i j : Fin k) (b : Bool) : Word k :=
  ⟨{i,j}, fun t => if t.1=i then true else b⟩

theorem pair_sum {k d : ℕ} (E : Fin k→Space d) {i j:Fin k} (ij : i≠j) (b : Bool) :
    ∑ t,wordCoeff (pairWord i j b) t • E t = E i+bit b • E j := by
  classical
  have pt (t : Fin k) : wordCoeff (pairWord i j b) t • E t =
      (if t=i then E i else 0)+(if t=j then bit b • E j else 0) := by
    by_cases hi : t=i
    · subst t; simp [wordCoeff,pairWord,ij,bit]
    by_cases hj : t=j
    · subst t; simp [wordCoeff,pairWord,hi]
    · simp [wordCoeff,pairWord,hi,hj]
  simp [pt,Finset.sum_add_distrib]

theorem pair_coherent {k d : ℕ} (E : Fin k→Space d) (unit : ∀ i,‖E i‖=1) (μ : ℝ)
    (p : ∀ w:Word k,w.1.card=2 → ‖∑ i,wordCoeff w i • E i‖^2 < 2*(1+μ))
    (i j:Fin k) (ij:i≠j) : |⟪E i,E j⟫|<μ := by
  have hs (b) : (pairWord i j b).1.card=2 := by simp [pairWord,ij]
  have m := p _ (hs false)
  have a := p _ (hs true)
  rw [pair_sum _ ij,show bit false = -1 by rfl,neg_one_smul,←sub_eq_add_neg,norm_sub_sq_real,unit,unit] at m
  rw [pair_sum _ ij,show bit true = 1 by rfl,one_smul,norm_add_sq_real,unit,unit] at a
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem multi_scope_frame {k q M : ℕ} (hq : 0<q) (blocks : Fin M→Finset (Fin k)) (μ:ℝ)
    (μ0:0<μ) (μ1:μ≤1)
    (budget : (4*(k:ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18)+
      ∑ j,(blocks j).card*Real.exp (-2*(q:ℝ))<1) :
    ∃ E : Fin k→Space q,(∀ i,‖E i‖=1) ∧ (∀ i j,i≠j → |⟪E i,E j⟫|<μ) ∧
    ∀ j,∀ w : Word k,w.1⊆blocks j → w.1.Nonempty →
      ‖∑ i,wordCoeff w i • E i‖^2 < (w.1.card:ℝ)*largeCut (blocks j).card q w.1.card := by
  classical
  let B : Option (Fin M) → Finset (Fin k) := fun o => o.elim Finset.univ blocks
  let sizes : Option (Fin M) → Finset ℕ := fun o => o.elim {2} (fun j => Finset.Icc 1 (blocks j).card)
  let U : Option (Fin M) → ℕ → ℝ := fun o s => o.elim (1+μ) (fun j => largeCut (blocks j).card q s)
  have ad (o:Option (Fin M)) (_ : o∈(Finset.univ:Finset _)) (s:ℕ) (hs:s∈sizes o) : 0<s ∧ 1≤U o s := by
    cases o with
    | none =>
      change s∈({2}:Finset ℕ) at hs; simp only [Finset.mem_singleton] at hs; subst s
      exact ⟨by decide,by change 1≤1+μ; linarith⟩
    | some j =>
      change s∈Finset.Icc 1 (blocks j).card at hs
      refine ⟨(Finset.mem_Icc.mp hs).1,?_⟩
      change 1≤8*(1+sizeEntropy (blocks j).card s/q)
      linarith [div_nonneg (entropy_nonneg hs) (Nat.cast_nonneg q : (0:ℝ)≤q)]
  let rate (u : ℝ) := Real.exp (-(q:ℝ)*(u-1-Real.log u)/2)
  have pair : (((k.choose 2:ℝ)*2^2)*rate (1+μ)) ≤ (4*(k:ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18) := by
    have hK : (k.choose 2:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow k 2
    apply mul_le_mul (by linarith only [hK]) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (small_chi μ0.le μ1) (Nat.cast_nonneg q : (0:ℝ)≤q)
    linarith
  have hb : (∑ j,∑ s∈sizes j, (((B j).card.choose s:ℝ)*2^s)*rate (U j s))<1 := by
    rw [Fintype.sum_option]
    apply lt_of_le_of_lt _ budget
    apply add_le_add
    · simpa [sizes,B,U] using pair
    · apply Finset.sum_le_sum; intro j _
      change (∑ s∈Finset.Icc 1 (blocks j).card, _ * rate (largeCut (blocks j).card q s)) ≤ _
      simpa [B,rate] using Finset.sum_le_sum (largeCut_budget (blocks j).card q hq)
  obtain ⟨E,unit,h⟩ := scope_frame k q hq Finset.univ B sizes U ad hb
  refine ⟨E,unit,pair_coherent E unit μ (fun w hw => ?_),fun j w sub ne => ?_⟩
  · have h2 : w.1.card∈sizes none := by change _∈({2}:Finset ℕ); simp [hw]
    have hp := h none (Finset.mem_univ _) w (Finset.subset_univ _) h2
    simpa [U,hw] using hp
  · exact h (some j) (Finset.mem_univ _) w sub (Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ne,Finset.card_le_card sub⟩)
end GS.Signs

end
end

/-! ## Gilbert.SmallParameters -/

@[expose] public section
noncomputable section
namespace GS.Levels
/-- Parameter choice in Lemma 3.2. s₀ and b do not depend on the dimension,
number of levels, starting scale, or selected mass. -/
theorem uniform_transverse {p C η : ℝ} (hp:1/2<p) (hp':p<1) (Cp:0<C) (ep:0<η) :
    ∃ s₀ b : ℝ, 0<s₀ ∧ 0<b ∧ ∀ {x Y K q : ℝ}, 0<x → 0<Y → 0<K → 0<q →
    K≤b*q^(1/(2*(1-p))) → ∀ (n:ℕ) (s Z:ℝ→ℝ),
    (∀ r∈ladder n x,s r∈Set.Icc (0:ℝ) K) →
    (∀ r∈ladder n x,s r=0 ∨ s₀≤ s r) →
    (∀ r∈ladder n x,r*s r≤Y) →
    (∀ r∈ladder n x,Z r≤C*(Real.sqrt (s r)+s r*Real.sqrt (1+Real.log (K/s r))/Real.sqrt q)) →
    ((ladder n x).map (fun r => r^p*Z r)).sum ≤ η*Y^p := by
  let a := 1-p
  let t := p-1/2
  let g := (1+p)/2
  have ap:0<a := sub_pos.mpr hp'
  have tp:0<t := sub_pos.mpr hp
  have pg:p<g := by dsimp only [g]; linarith
  have g1:g<1 := by dsimp only [g]; linarith
  have pp:0<p := by linarith
  have denom (z:ℝ) (zp:0<z) : 0<1-(1/2:ℝ)^z :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) zp) -- replaced below
  let A := C/(1-(1/2:ℝ)^t)
  let D := Real.sqrt (1+1/(2*(1-g)))*(1/(1-(1/2:ℝ)^p)+1/(1-(1/2:ℝ)^(g-p)))
  let B := C*D
  have A0:0<A := div_pos Cp (denom t tp)
  have D0:0<D := by
    dsimp only [D]; have h := denom p pp; have h' := denom (g-p) (sub_pos.mpr pg)
    have hg : 0<1-g := sub_pos.mpr g1
    positivity
  have B0:0<B := mul_pos Cp D0
  let S := (2*A/η)^(1/t)
  let b := (η/(2*B))^(1/a)
  have S0:0<S := Real.rpow_pos_of_pos (by positivity) _
  have b0:0<b := Real.rpow_pos_of_pos (by positivity) _
  have i1 : S^(-t)=η/(2*A) := by
    dsimp only [S]; rw [←Real.rpow_mul (by positivity),show 1/t*(-t)= -1 by field_simp,Real.rpow_neg_one,inv_div]
  have i2 : b^a=η/(2*B) := by
    dsimp only [b]; rw [←Real.rpow_mul (by positivity),one_div_mul_cancel ap.ne',Real.rpow_one]
  refine ⟨S,b,S0,b0,?_⟩
  intro x Y K q xp yp kp qp kb n s Z ran big mass signed
  have hr := transverse_receiver hp pg g1 xp yp kp qp S0 Cp.le n s Z ran big mass signed
  have pow := Real.rpow_le_rpow kp.le kb ap.le
  have qa : (q^(1/(2*(1-p))) : ℝ)^a=Real.sqrt q := by
    rw [←Real.rpow_mul qp.le,Real.sqrt_eq_rpow]
    congr 1; change 1/(2*a)*a=1/2; field_simp <;> ring
  rw [Real.mul_rpow b0.le (Real.rpow_nonneg qp.le _),qa] at pow
  have bound := (div_le_iff₀ (Real.sqrt_pos.mpr qp)).mpr pow
  have H := mul_le_mul_of_nonneg_right bound D0.le
  have Y0 := Real.rpow_nonneg yp.le p
  apply hr.trans
  change C*Y^p*(S^(-t)/(1-(1/2:ℝ)^t)+(K^a/Real.sqrt q)*Real.sqrt _*_) ≤ _
  have Ystep := mul_le_mul_of_nonneg_left H (mul_nonneg Cp.le Y0)
  calc
    _ = Y^p*(A*S^(-t)+C*((K^a/Real.sqrt q)*D)) := by dsimp only [A,D]; ring
    _ ≤ Y^p*(A*S^(-t)+C*(b^a*D)) := by gcongr
    _ = Y^p*(A*S^(-t)+B*b^a) := by dsimp only [B]; ring
    _ = _ := by rw [i1,i2]; field_simp <;> ring
end GS.Levels

end
end

/-! ## Gilbert.SignBounds -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Signs
theorem norm_threshold {k q s : ℕ} (hq:0<q) (s0:0<s) (sk:s≤k) (X:ℝ)
    (H:X^2≤(s:ℝ)*largeCut k q s) :
    X ≤ 4*(Real.sqrt s+(s:ℝ)*Real.sqrt (1+Real.log ((k:ℝ)/s))/Real.sqrt q) := by
  classical
  have sp : (0:ℝ)<s := by exact_mod_cast s0
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have kp : (0:ℝ)<k := by exact_mod_cast s0.trans_le sk
  have ks : (s:ℝ)≤k := by exact_mod_cast sk
  let L := 1+Real.log ((k:ℝ)/s)
  have log0 : 0≤Real.log ((k:ℝ)/s) := Real.log_nonneg ((one_le_div sp).mpr ks)
  have L0:0≤L := by change 0≤1+_; linarith
  have ln2 : Real.log 2 ≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have sm : 1+Real.log (2*(k:ℝ)/s) ≤ 2*L := by
    rw [mul_div_assoc,Real.log_mul (by norm_num) (div_pos kp sp).ne']
    dsimp only [L]; linarith
  let b := (s:ℝ)*Real.sqrt L/Real.sqrt q
  have b0 : 0≤b := by positivity
  have b2 : b^2=(s:ℝ)^2*L/q := by
    dsimp only [b]; rw [div_pow,mul_pow,Real.sq_sqrt L0,Real.sq_sqrt qp.le]
  have sq : (s:ℝ)*largeCut k q s ≤ 8*s + 16*b^2 := by
    dsimp only [largeCut,sizeEntropy]; rw [b2]
    have h := mul_le_mul_of_nonneg_left sm (by positivity : 0≤(s:ℝ)^2)
    field_simp [qp.ne'] <;> nlinarith only [mul_le_mul_of_nonneg_left sm sp.le]
  have root := Real.sq_sqrt sp.le
  change X≤4*(Real.sqrt s+b)
  by_contra! bad
  have pos : 0≤4*(Real.sqrt s+b) := by positivity
  have less := mul_self_lt_mul_self pos bad
  nlinarith only [less,H.trans sq,root,mul_nonneg (Real.sqrt_nonneg (s:ℝ)) b0,sp]
end GS.Signs

end
end

/-! ## Gilbert.LevelFrames -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Signs
/-- All levels may be prescribed on arbitrary overlapping subsets of an index set.
Pairwise coherence is global while the entropy in the signed sum uses the size
of the individual level, never the size of the whole collection. -/
theorem level_frames {k q M:ℕ} (hq:0<q) (hk:0<k) (blocks:Fin M→Finset (Fin k))
    (dim : 18*Real.log (16*(k:ℝ)^2)≤q)
    (size : (∑ j,(blocks j).card*Real.exp (-2*(q:ℝ))) ≤ 1/2) :
    ∃ E : Fin k→Space q, (∀ i,‖E i‖=1) ∧
    (∀ i j,i≠j → |⟪E i,E j⟫| < Real.sqrt (18*Real.log (16*(k:ℝ)^2)/q)) ∧
    ∀ j,∀ w : Word k,w.1⊆blocks j → w.1.Nonempty →
      ‖∑ i,wordCoeff w i • E i‖ ≤ 4*(Real.sqrt w.1.card+
      (w.1.card:ℝ)*Real.sqrt (1+Real.log (((blocks j).card:ℝ)/w.1.card))/Real.sqrt q) := by
  classical
  let X := 16*(k:ℝ)^2
  have k1:(1:ℝ)≤k := by exact_mod_cast hk
  have x1:1<X := by dsimp only [X]; nlinarith [sq_nonneg ((k:ℝ)-1)]
  have lx := Real.log_pos x1
  have qp:(0:ℝ)<q := by exact_mod_cast hq
  let μ := Real.sqrt (18*Real.log X/q)
  have μ0:0<μ := Real.sqrt_pos.mpr (by positivity)
  have μ2:μ^2=18*Real.log X/q := Real.sq_sqrt (by positivity)
  have μ1:μ≤1 := by
    have h : 18*Real.log X/q ≤ 1 := (div_le_one qp).mpr dim
    nlinarith only [μ2,h,μ0]
  have rate : -(q:ℝ)*μ^2/18= -Real.log X := by rw [μ2]; field_simp <;> ring
  have mass : (4*(k:ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18)=1/4 := by
    rw [rate,Real.exp_neg,Real.exp_log (by linarith)]; dsimp only [X]; field_simp <;> ring
  obtain ⟨E,unit,coh,norm⟩ := multi_scope_frame hq blocks μ μ0 μ1 (by rw [mass];linarith)
  refine ⟨E,unit,coh,fun j w hw ne => ?_⟩
  exact norm_threshold hq (Finset.card_pos.mpr ne) (Finset.card_le_card hw) _ (norm j w hw ne).le
end GS.Signs

end
end

/-! ## Gilbert.OneLevelGap -/

@[expose] public section
noncomputable section
namespace GS.EqualLadder
/-- For t selected sinks out of n of equal mass, exact squared transverse
budget at axial latitude b=n^(p-1).  This bound is stronger on near-full sets. -/
theorem budget_major {t n p:ℝ} (hp:1/2<p) (hp':p<1) (t0:0<t) (tn:t≤n) :
    (2*(1-p))*(t^(2*p))*((n-t)/n) ≤ t^(2*p)-t^2*(n^(p-1))^2 := by
  have n0 := t0.trans_le tn
  let a := 2*(1-p)
  have a0:0≤a := by dsimp only [a]; linarith
  have a1:a≤1 := by dsimp only [a]; linarith
  have freq : -1≤t/n-1 := by linarith [div_nonneg t0.le n0.le]
  have H := rpow_one_add_le_one_add_mul_self freq a0 a1
  rw [show 1+(t/n-1)=t/n by ring] at H
  have pow : t^(2*p)*(t/n)^a=t^2*(n^(p-1))^2 := by
    rw [Real.div_rpow t0.le n0.le,←mul_div_assoc,←Real.rpow_add t0,
      show 2*p+a=2 by dsimp only [a];ring,Real.rpow_two]
    have eq : (n^(p-1))^2 = (n^a)⁻¹ := by
      rw [←Real.rpow_mul_natCast n0.le,show (p-1)*(2:ℕ)= -a by dsimp only [a];push_cast;ring,
       Real.rpow_neg n0.le]
    rw [eq,div_eq_mul_inv]
  rw [←pow]; have Z := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg t0.le (2*p))
  change a*t^(2*p)*((n-t)/n) ≤ _
  rw [sub_div,div_self n0.ne']; linarith only [Z]

theorem budget_min {t n p:ℝ} (hp:1/2<p) (hp':p<1) (t0:0<t) (tn:t≤n) :
    (1-p)*(min t (n-t))^(2*p) ≤ t^(2*p)-t^2*(n^(p-1))^2 := by
  have n0:= t0.trans_le tn
  apply le_trans _ (budget_major hp hp' t0 tn)
  by_cases sm : t≤n-t
  · rw [min_eq_left sm]
    have ratio : (1/2:ℝ)≤(n-t)/n := (le_div_iff₀ n0).mpr (by linarith)
    have m := mul_le_mul_of_nonneg_left ratio (mul_nonneg (by linarith) (Real.rpow_nonneg t0.le (2*p)) : 0≤(2*(1-p))*t^(2*p))
    linarith
  · have rt : n-t≤t := (lt_of_not_ge sm).le
    rw [min_eq_right rt]
    have rat : (1/2:ℝ)≤t/n := (le_div_iff₀ n0).mpr (by linarith)
    have r0 : 0≤n-t := sub_nonneg.mpr tn
    have h := Real.rpow_le_rpow r0 rt (by linarith : 0≤2*p-1)
    have decomp (x:ℝ) (hx:0≤x) : x^(2*p)=x^(2*p-1)*x :=
      (congrArg (fun u:ℝ => x^u) (show 2*p=(2*p-1)+1 by ring)).trans
        (Real.rpow_add_one' hx (by linarith))
    rw [decomp _ r0,decomp _ t0.le]
    have h1:= mul_le_mul_of_nonneg_right h r0
    have h2:= mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp'.le)
    have h3:= mul_le_mul_of_nonneg_left rat (mul_nonneg (mul_nonneg (by linarith : 0≤2*(1-p)) (Real.rpow_nonneg t0.le (2*p-1))) r0)
    apply h2.trans
    convert h3 using 1 <;> ring
end GS.EqualLadder

end
end

/-! ## Gilbert.Latitude -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS.EqualLadder
def cat {q : ℕ} (r : ℝ) (w : Space q) : Space (q+1) :=
  (EuclideanSpace.equiv (Fin (q+1)) ℝ).symm (Fin.cases r (fun j => w j))
@[simp] lemma cat_zero {q : ℕ} (r : ℝ) (w : Space q) : cat r w 0=r := rfl
@[simp] lemma cat_succ {q : ℕ} (r : ℝ) (w : Space q) (i:Fin q) : cat r w i.succ = w i := rfl
theorem cat_norm {q:ℕ} (r:ℝ) (w:Space q) : ‖cat r w‖^2=r^2+‖w‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
  simp only [cat_zero,cat_succ,Real.norm_eq_abs,sq_abs]
theorem cat_add {q:ℕ} (a b:ℝ) (u v:Space q) : cat a u+cat b v=cat (a+b) (u+v) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem cat_smul {q:ℕ} (c a:ℝ) (u:Space q) : c • cat a u=cat (c*a) (c • u) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem cat_eq_zero {q:ℕ} : cat 0 (0:Space q)=0 := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem cat_sum {α:Type*} {q:ℕ} (I:Finset α) (a:α→ℝ) (w:α→Space q) :
    ∑ i∈I,cat (a i) (w i)=cat (∑ i∈I,a i) (∑ i∈I,w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [cat_eq_zero]
  | insert i I hi ih => simp only [Finset.sum_insert hi,ih,cat_add]
theorem cat_injective_right {q:ℕ} (a:ℝ) : Function.Injective (cat (q:=q) a) := by
  intro u v h
  ext i; exact congrArg (fun x:Space (q+1) => x i.succ) h

def latitude {q : ℕ} (b:ℝ) (w:Space q) := cat b (Real.sqrt (1-b^2) • w)
theorem latitude_norm {q:ℕ} {b:ℝ} (h:0≤1-b^2) {w:Space q} (unit:‖w‖=1) : ‖latitude b w‖=1 := by
  have eq := cat_norm b (Real.sqrt (1-b^2) • w)
  rw [norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt h] at eq
  change ‖cat b (Real.sqrt (1-b^2) • w)‖=1
  nlinarith [norm_nonneg (cat b (Real.sqrt (1-b^2) • w))]
theorem latitude_sum {q:ℕ} {α:Type*} (w:α→Space q) (b:ℝ) (I:Finset α) :
    (∑ i∈I,latitude b (w i))=cat ((I.card:ℝ)*b) (Real.sqrt (1-b^2) • ∑ i∈I,w i) := by
  simp only [latitude,cat_sum,Finset.sum_const,nsmul_eq_mul,Finset.smul_sum]
theorem latitude_budget {q:ℕ} {α:Type*} (w:α→Space q) {b:ℝ} (b1:0≤1-b^2) (I:Finset α) :
    ‖∑ i∈I,latitude b (w i)‖^2=((I.card:ℝ)*b)^2+(1-b^2)*‖∑ i∈I,w i‖^2 := by
  rw [latitude_sum,cat_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow (Real.sqrt _),Real.sq_sqrt b1]
end GS.EqualLadder

end
end

/-! ## Gilbert.Antipodes -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.EqualLadder
open Signs
def anti {k q:ℕ} (E:Fin k→Space q) (j:Fin k×Bool) : Space q := bit j.2 • E j.1
def mask {k : ℕ} (I:Finset (Fin k×Bool)) : Word k :=
  ⟨Finset.univ.filter (fun i => ((i,true)∈I ∧ (i,false)∉I) ∨ ((i,false)∈I ∧ (i,true)∉I)),
    fun i => decide ((i.1,true)∈I)⟩

theorem mask_mem {k : ℕ} (I:Finset (Fin k×Bool)) (i:Fin k) :
    i∈(mask I).1 ↔ ((i,true)∈I ∧ (i,false)∉I) ∨ ((i,false)∈I ∧ (i,true)∉I) := by
  simp [mask]

theorem mask_card {k:ℕ} (I:Finset (Fin k×Bool)) :
    (mask I).1.card ≤ min I.card Iᶜ.card := by
  classical
  apply le_min
  · apply Finset.card_le_card_of_injOn (fun i : Fin k => (i,decide ((i,true)∈I)))
    · intro i hi; rcases (mask_mem I i).mp hi with ⟨ht,hf⟩|⟨hf,ht⟩ <;> simpa [ht,hf]
    · intro i hi j hj e; exact congrArg Prod.fst e
  · apply Finset.card_le_card_of_injOn (fun i : Fin k => (i,!decide ((i,true)∈I)))
    · intro i hi; rcases (mask_mem I i).mp hi with ⟨ht,hf⟩|⟨hf,ht⟩ <;> simpa [ht,hf]
    · intro i hi j hj e; exact congrArg Prod.fst e

theorem mask_sum {k q:ℕ} (I:Finset (Fin k×Bool)) (E:Fin k→Space q) :
    ∑ j∈I,anti E j = ∑ i,wordCoeff (mask I) i • E i := by
  classical
  have eq : (∑ j∈I,anti E j)=(∑ j,if j∈I then anti E j else 0) := by simp
  rw [eq,Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro i _
  rw [Fintype.sum_bool]
  by_cases ht : (i,true)∈I <;> by_cases hf : (i,false)∈I <;> simp [anti,wordCoeff,mask,ht,hf,bit]

theorem anti_sum_all {k q:ℕ} (E:Fin k→Space q) : ∑ j,anti E j=0 := by
  rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro i _
  simp [Fintype.sum_bool,anti,bit]

theorem anti_norm {k q:ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1) (j:Fin k×Bool) : ‖anti E j‖=1 := by
  rcases j with ⟨i,b⟩; cases b <;> simp [anti,bit,unit]

theorem anti_cross {k q:ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1) {μ:ℝ} (μ0:0≤μ)
    (coh:∀ i j,i≠j → |⟪E i,E j⟫|≤μ) {a b:Fin k×Bool} (ab:a≠b) :
    ⟪anti E a,anti E b⟫≤μ := by
  rcases a with ⟨i,s⟩; rcases b with ⟨j,t⟩
  change ⟪bit s • E i,bit t • E j⟫ ≤ μ
  rw [real_inner_smul_left,real_inner_smul_right]
  have bf : bit false= -1 := rfl
  have bt : bit true=1 := rfl
  by_cases eq : i=j
  · subst j
    rw [real_inner_self_eq_norm_sq,unit,one_pow]
    cases s <;> cases t <;> first | exact False.elim (ab rfl) | simp only [bf,bt]; linarith
  · obtain ⟨lb,ub⟩ := abs_le.mp (coh _ _ eq)
    cases s <;> cases t <;> simp only [bf,bt] <;> linarith

theorem anti_injective {k q:ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1) {μ:ℝ} (μ0:0≤μ)
    (μ1:μ<1) (coh:∀ i j,i≠j → |⟪E i,E j⟫|≤μ) : Function.Injective (anti E) := by
  intro a b e
  by_contra different
  have h := anti_cross E unit μ0 coh different
  rw [e,real_inner_self_eq_norm_sq,anti_norm E unit,one_pow] at h
  linarith
end GS.EqualLadder

end
end

/-! ## Gilbert.LatitudeRealization -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.EqualLadder
/-- A sufficient condition is phrased entirely in terms of finite signed sums of
transverse vectors. The conclusion constructs a true optimal free network. -/
theorem realized {q : ℕ} {α : Type*} [Fintype α] (W : α→Space q) (unit:∀ i,‖W i‖=1)
    (inj : Function.Injective W) (zero : ∑ i,W i=0) (hk : 2≤Fintype.card α)
    {p : ℝ} (hp : 0<p) (hp' : p<1)
    (cut : ∀ I : Finset α, let t := (I.card:ℝ); let b := ((Fintype.card α:ℕ):ℝ)^(p-1)
      (1-b^2)*‖∑ i∈I,W i‖^2 ≤ t^(2*p)-t^2*b^2) :
    Fintype.card α∈equalMassCounts (q+1) p := by
  classical
  let n := Fintype.card α
  let N := (n:ℝ)
  have n1: (1:ℝ)<N := by change 1<(n:ℝ); exact_mod_cast (show 1<n from by omega)
  have np : 0<N := by linarith
  let b:=N^(p-1)
  have b0:0<b := Real.rpow_pos_of_pos np _
  have b1:b<1 := Real.rpow_lt_one_of_one_lt_of_neg n1 (by linarith)
  have hs:0<1-b^2 := by nlinarith [mul_pos (sub_pos.mpr b1) (show 0<1+b by linarith)]
  let u := cat 1 (0:Space q)
  have un : ‖u‖=1 := by
    have eq := cat_norm 1 (0:Space q)
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),one_pow,add_zero] at eq
    change ‖cat 1 (0:Space q)‖=1; nlinarith [norm_nonneg (cat 1 (0:Space q))]
  let Z : α→Space (q+1) := fun i => latitude b (W i)
  have zu (i:α) : ‖Z i‖=1 := latitude_norm hs.le (unit _)
  have zi : Function.Injective Z := by
    intro i j eq
    exact inj (smul_right_injective _ (Real.sqrt_pos.mpr hs).ne' (cat_injective_right b eq))
  have sep i : Z i ≠ -u := by
    intro eq
    have H := congrArg (fun z:Space (q+1) => z 0) eq
    change b= -1 at H; linarith
  have bal : ∑ i,Z i=N^p • u := by
    change (∑ i,latitude b (W i))=_
    rw [latitude_sum,zero,smul_zero,Finset.card_univ,show N^p • u=cat (N^p) (0:Space q) from by
      dsimp only [u]; rw [cat_smul,mul_one,smul_zero]]
    apply congrArg (fun r:ℝ=>cat r (0:Space q)); change N*(N^(p-1))=N^p
    rw [←Real.rpow_one_add' np.le (by linarith : 1+(p-1) ≠ 0),show 1+(p-1)=p by ring]
  have test (I:Finset α) : ‖∑ i∈I,Z i‖ ≤ (I.card:ℝ)^p := by
    have T:= cut I
    change (1-b^2)*‖∑ i∈I,W i‖^2 ≤ (I.card:ℝ)^(2*p)-(I.card:ℝ)^2*b^2 at T
    have Y := latitude_budget W hs.le I
    have sq : ((I.card:ℝ)^p)^2=(I.card:ℝ)^(2*p) := by
      rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; push_cast; ring
    have P := Real.rpow_nonneg (Nat.cast_nonneg I.card) p
    change ‖∑ i∈I,latitude b (W i)‖ ≤ _
    apply le_of_not_gt; intro bad
    have G := mul_self_lt_mul_self P bad
    nlinarith only [G,T,Y,sq]
  let f := (Fintype.equivFin α).symm
  apply equal_mass_of_vectors (fun i => Z (f i)) u hk (fun i => zu _) (zi.comp f.injective) un (fun i => sep _) hp hp'
  · rw [f.sum_comp Z]; exact bal
  · intro I
    simpa [Finset.sum_map] using test (I.map f.toEmbedding)
end GS.EqualLadder

end
end

/-! ## Gilbert.SubsetCosts -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.EqualLadder
theorem gram_upper {α : Type*} {q:ℕ} (I:Finset α) (Z:α→Space q) (μ:ℝ)
    (unit:∀ i∈I,‖Z i‖=1) (off:∀ i∈I,∀ j∈I,i≠j→⟪Z i,Z j⟫≤μ) :
    ‖∑ i∈I,Z i‖^2 ≤ (I.card:ℝ)+μ*(I.card:ℝ)*((I.card:ℝ)-1) := by
  classical
  rw [←gram_linear_sum]
  have row (i:α) (hi:i∈I) : (∑ j∈I,⟪Z i,Z j⟫) ≤ 1+((I.card:ℝ)-1)*μ := by
    rw [←Finset.add_sum_erase I _ hi,real_inner_self_eq_norm_sq,unit i hi,one_pow]
    apply add_le_add_right
    calc
      _ ≤ ∑ _ ∈ I.erase i,μ := Finset.sum_le_sum (fun j hj =>
        off _ hi _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm)
      _ = _ := by simp [Finset.card_erase_of_mem hi,Nat.cast_sub (Finset.one_le_card.mpr ⟨i,hi⟩),nsmul_eq_mul]
  apply (Finset.sum_le_sum row).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem small_nontrivial {t p μ b S:ℝ} (hp:1/2<p) (t2:2≤t) (tS:t≤S)
    (μ0:0≤μ) (size : (μ+b^2)*S ≤ 2^(2*p-1)-1) :
    t^2*b^2+(1-b^2)*(t+μ*t*(t-1)) ≤ t^(2*p) := by
  have tp:0<t := by linarith
  have side : 0 ≤ t + μ*t*(t-1) := by 
    have h := mul_nonneg (mul_nonneg μ0 tp.le) (by linarith : 0≤t-1)
    linarith
  have spill := mul_nonneg (sq_nonneg b) side
  have c0 := add_nonneg μ0 (sq_nonneg b)
  have cf := mul_le_mul_of_nonneg_left tS c0
  have total := mul_le_mul_of_nonneg_left (cf.trans size) tp.le
  have power := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2) t2 (by linarith : 0≤2*p-1)
  have T := mul_le_mul_of_nonneg_right power tp.le
  have eq : t^(2*p)=t^(2*p-1)*t :=
    (congrArg (fun a:ℝ => t^a) (show 2*p=(2*p-1)+1 by ring)).trans (Real.rpow_add_one' tp.le (by linarith))
  rw [eq]; nlinarith only [spill,total,T,mul_nonneg μ0 tp.le]

theorem near_full {t n r p S:ℝ} (hp:1/2<p) (hp':p<1) (t0:0<t) (tn:t≤n)
    (half:n-t≤t) (rr:r=n-t) (rS:r≤S) (hS:S≤(1-p)*t^(2*p-1)) :
    r^2 ≤ t^(2*p)-t^2*(n^(p-1))^2 := by
  subst r
  have n0 := t0.trans_le tn
  have qt : (1/2:ℝ)≤t/n := (le_div_iff₀ n0).mpr (by linarith)
  have P := mul_le_mul_of_nonneg_right (rS.trans hS) (sub_nonneg.mpr tn)
  apply _root_.le_trans _ (budget_major hp hp' t0 tn)
  have F := mul_le_mul_of_nonneg_left qt (mul_nonneg (mul_nonneg (by linarith : 0≤2*(1-p)) (Real.rpow_nonneg t0.le (2*p-1))) (sub_nonneg.mpr tn))
  have eq : t^(2*p)=t^(2*p-1)*t :=
    (congrArg (fun a:ℝ => t^a) (show 2*p=(2*p-1)+1 by ring)).trans (Real.rpow_add_one' t0.le (by linarith))
  rw [eq]
  calc
    (n-t)^2 ≤ (1-p)*t^(2*p-1)*(n-t) := by nlinarith only [P]
    _ ≤ _ := by convert F using 1 <;> ring
end GS.EqualLadder

end
end

/-! ## Gilbert.OneLevelReceiver -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.EqualLadder
open Signs
theorem word_norm_le_card {k q : ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1) (w:Word k) :
    ‖∑ i,wordCoeff w i • E i‖≤(w.1.card:ℝ) := by
  classical
  apply (norm_sum_le _ _).trans_eq
  have pt (i:Fin k) : ‖wordCoeff w i • E i‖= if i∈w.1 then 1 else 0 := by
    rw [norm_smul,unit,mul_one]
    by_cases h:i∈w.1
    · simp only [wordCoeff,dif_pos h,if_pos h]
      cases w.2 ⟨i,h⟩ <;> norm_num [bit]
    · simp [wordCoeff,h]
  simp [pt]

theorem one_level_receiver {p C η : ℝ} (hp:1/2<p) (hp':p<1) (Cp:0<C) (ep:0<η) :
    ∃ s₀ b : ℝ, 0<s₀ ∧ 0<b ∧ ∀ {K q s Z:ℝ}, 0<K → 0<q → K≤b*q^(1/(2*(1-p))) →
      s₀≤ s → s≤K → Z≤C*(Real.sqrt s+s*Real.sqrt (1+Real.log (K/s))/Real.sqrt q) →
      Z ≤ η*s^p := by
  obtain ⟨s₀,b,sp,bp,H⟩ := Levels.uniform_transverse hp hp' Cp ep
  refine ⟨s₀,b,sp,bp,?_⟩
  intro K q s Z Kp qp Kb hs sK hZ
  have rpos := sp.trans_le hs
  have pt r (hr : r∈Levels.ladder 1 1) : r=1 := by simpa [Levels.ladder] using hr
  have out := H (x:=1) (Y:=s) (by norm_num) rpos Kp qp Kb 1 (fun _=>s) (fun _=>Z)
    (fun _ _=>⟨rpos.le,sK⟩) (fun _ _=>Or.inr hs) (fun r hr=>by rw [pt r hr,one_mul])
    (fun _ _=>hZ)
  simpa [Levels.ladder] using out

/-- Passing from the number of surviving signs to the number of minority leaves
costs no entropy even if many antipodal pairs cancel. -/
theorem large_minority {k q : ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1)
    (I:Finset (Fin k×Bool)) {p s₀ η r:ℝ} (p0:0≤p) (ep:0≤η)
    (mr : ((mask I).1.card:ℝ) ≤ r) (sr:s₀ ≤ η*r^p)
    (large : s₀≤((mask I).1.card:ℝ) →
      ‖∑ i,wordCoeff (mask I) i • E i‖ ≤ η*((mask I).1.card:ℝ)^p) :
    ‖∑ j∈I,anti E j‖ ≤ η*r^p := by
  rw [mask_sum]
  by_cases h:s₀≤((mask I).1.card:ℝ)
  · exact (large h).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) mr p0) ep)
  · exact (word_norm_le_card E unit _).trans ((le_of_not_ge h).trans sr)

end GS.EqualLadder

end
end

/-! ## Gilbert.OneLevelStar -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.EqualLadder
open Signs
/-- A finite one-level construction. Its inputs are estimates on an actual frame,
not optimality, network routing, or the desired all-subset inequality. -/
theorem one_level_star {k q:ℕ} (hk:0<k) (E:Fin k→Space q) (unit:∀ i,‖E i‖=1)
    {p μ s₀ S : ℝ} (hp:1/2<p) (hp':p<1) (μ0:0≤μ) (μ1:μ<1)
    (coh:∀ i j,i≠j → |⟪E i,E j⟫|≤μ) (sp:0<s₀) (Sp:0<S)
    (large : ∀ w:Word k,s₀≤(w.1.card:ℝ) →
       ‖∑ i,wordCoeff w i • E i‖ ≤ Real.sqrt (1-p)*(w.1.card:ℝ)^p)
    (sS : s₀≤Real.sqrt (1-p)*S^p)
    (small : (μ+((2*(k:ℝ))^(p-1))^2)*S ≤ 2^(2*p-1)-1)
    (full : S ≤ (1-p)*(k:ℝ)^(2*p-1)) :
    2*k∈equalMassCounts (q+1) p := by
  classical
  have card : Fintype.card (Fin k×Bool)=2*k := by simp [mul_comm]
  rw [←card]
  have pp:0<p := by linarith
  apply realized (anti E) (anti_norm E unit) (anti_injective E unit μ0 μ1 coh)
    (anti_sum_all E) (by rw [card];omega) pp hp'
  intro I
  let t := (I.card:ℝ)
  let N := 2*(k:ℝ)
  let b := N^(p-1)
  let r := min t (N-t)
  let z := ‖∑ i∈I,anti E i‖
  have eq : (Fintype.card (Fin k×Bool):ℝ)=N := by rw [card]; push_cast; rfl
  dsimp only; rw [eq]
  change (1-b^2)*z^2 ≤ t^(2*p)-t^2*b^2
  have K1 : (1:ℝ)≤k := by exact_mod_cast hk
  have N1 : 1<N := by dsimp only [N]; linarith
  have b0 : 0<b := Real.rpow_pos_of_pos (by linarith) _
  have b1 : b<1 := Real.rpow_lt_one_of_one_lt_of_neg N1 (by linarith)
  have bpos : 0≤1-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr b1.le) (by linarith : 0≤1+b)]
  have tN : t≤N := by rw [←eq]; dsimp only [t]; exact_mod_cast Finset.card_le_univ I
  have tc : (Iᶜ.card:ℝ)=N-t := by
    rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ I),eq]
  have r0:0≤r := le_min (Nat.cast_nonneg I.card) (sub_nonneg.mpr tN)
  have mr : ((mask I).1.card:ℝ)≤r := by
    have H := mask_card I
    have c : ((mask I).1.card:ℝ)≤ min (I.card:ℝ) (Iᶜ.card:ℝ) := by exact_mod_cast H
    simpa only [tc,t,r] using c
  have z0:0≤z := norm_nonneg _
  have zR : z≤r := by
    dsimp only [z]; rw [mask_sum]; exact (word_norm_le_card E unit _).trans mr
  by_cases empty : I=∅
  · subst I; simp [z,t,Real.zero_rpow (by linarith : 2*p≠0)]
  have One : 1≤I.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have t1:(1:ℝ)≤t := by dsimp only [t]; exact_mod_cast One
  have tp:0<t := by linarith
  by_cases sing : I.card=1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp sing
    simp [z,t,anti_norm E unit]
  by_cases big:S≤r
  · have pow := Real.rpow_le_rpow Sp.le big pp.le
    have pay := sS.trans (mul_le_mul_of_nonneg_left pow (Real.sqrt_nonneg _))
    have H := large_minority E unit I pp.le (Real.sqrt_nonneg _) mr pay (large _)
    change z≤_ at H
    have sq := mul_self_le_mul_self z0 H
    have E : (Real.sqrt (1-p)*r^p)^2=(1-p)*r^(2*p) := by
      rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hp'.le),←Real.rpow_mul_natCast r0]; congr 2; push_cast;ring
    have caps:=budget_min hp hp' tp tN
    change (1-p)*r^(2*p)≤t^(2*p)-t^2*b^2 at caps
    apply _root_.le_trans _ caps; nlinarith only [sq,E,mul_nonneg (sq_nonneg b) (sq_nonneg z)]
  · have rS: r≤S := (lt_of_not_ge big).le
    by_cases half : t≤N-t
    · have tS:t≤S := by simpa only [r,min_eq_left half] using rS
      have t2:(2:ℝ)≤t := by dsimp only [t]; exact_mod_cast (show 2 ≤ I.card by omega)
      have gram := gram_upper I (anti E) μ (fun j _=>anti_norm E unit j) (fun a _ b _ ab=>anti_cross E unit μ0 coh ab)
      change z^2≤t+μ*t*(t-1) at gram
      have H := mul_le_mul_of_nonneg_left gram bpos
      have S := small_nontrivial hp t2 tS μ0 small
      change t^2*b^2+(1-b^2)*(t+μ*t*(t-1))≤t^(2*p) at S
      linarith
    · have half' : N-t≤t := (le_of_not_ge half)
      have he : r=N-t := min_eq_right half'
      have kt : (k:ℝ)≤t := by dsimp only [N] at half';linarith
      have H := full.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg k) kt (by linarith)) (sub_nonneg.mpr hp'.le))
      have cap := near_full hp hp' tp tN half' he rS H
      change r^2≤t^(2*p)-t^2*b^2 at cap
      apply _root_.le_trans _ cap
      nlinarith only [mul_self_le_mul_self z0 zR,mul_nonneg (sq_nonneg b) (sq_nonneg z)]
end GS.EqualLadder

end
end

/-! ## Gilbert.PolynomialFrames -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology BigOperators RealInnerProductSpace
namespace GS.Signs
/-- Polynomially many columns give all signed subset inequalities with an
arbitrary fixed positive coherence. No hidden independence assumption. -/
theorem polynomial_frames (k : ℕ→ℕ) {C h μ : ℝ} (Cp:0<C) (μ0:0<μ) (μ1:μ≤1)
    (size : ∀ᶠ q:ℕ in atTop,(k q:ℝ)≤C*(q:ℝ)^h) :
    ∀ᶠ q:ℕ in atTop, ∃ E : Fin (k q)→Space q, (∀ i,‖E i‖=1) ∧
    (∀ i j,i≠j → |⟪E i,E j⟫|≤μ) ∧
    ∀ w:Word (k q),w.1.Nonempty → ‖∑ i,wordCoeff w i • E i‖≤
      4*(Real.sqrt w.1.card+(w.1.card:ℝ)*Real.sqrt (1+Real.log ((k q:ℝ)/w.1.card))/Real.sqrt q) := by
  let c := μ^2/18
  have cp:0<c := by positivity
  have zero1:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (h*2) c cp).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have zero2:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero h 2 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tend : Tendsto (fun q:ℕ => 4*C^2*((q:ℝ)^(h*2)*Real.exp (-c*(q:ℝ)))+
                              C*((q:ℝ)^h*Real.exp (-2*(q:ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (zero1.const_mul (4*C^2)).add (zero2.const_mul C)
  filter_upwards [eventually_ge_atTop (1:ℕ),size,tend.eventually_lt_const (by norm_num : (0:ℝ)<1)] with q qp ks small
  let blocks : Fin 1→Finset (Fin (k q)) := fun _ => Finset.univ
  have bound : (4*(k q:ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18)+(k q:ℝ)*Real.exp (-2*(q:ℝ))<1 := by
    apply lt_of_le_of_lt _ small
    have ks2:= pow_le_pow_left₀ (Nat.cast_nonneg _) ks 2
    have Q: ((q:ℝ)^h)^2=(q:ℝ)^(h*2) := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg q)]; norm_num
    rw [mul_pow,Q] at ks2
    have one:= mul_le_mul_of_nonneg_right ks2 (by positivity : 0≤4*Real.exp (-c*(q:ℝ)))
    have two:= mul_le_mul_of_nonneg_right ks (Real.exp_pos (-2*(q:ℝ))).le
    rw [show -(q:ℝ)*μ^2/18= -c*(q:ℝ) by dsimp only [c];ring];linarith only [one,two]
  obtain ⟨E,unit,coh,all⟩:=multi_scope_frame (k:=k q) (q:=q) qp blocks μ μ0 μ1 (by simpa [blocks] using bound)
  refine ⟨E,unit,fun i j ij => (coh i j ij).le,fun w ne => ?_⟩
  have f:=all 0 w (Finset.subset_univ _) ne
  simp only [blocks,Finset.card_univ,Fintype.card_fin] at f
  exact norm_threshold qp (Finset.card_pos.mpr ne) (by simpa using Finset.card_le_univ w.1) _ f.le
end GS.Signs

end
end

/-! ## Gilbert.EqualFixed -/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Filter Set
namespace GS.EqualLadder
open Signs
/-- The equal-mass line of the V2 fixed-exponent theorem: an actual optimal
network with order q^(1/(2(1-p))) sinks in every sufficiently large dimension q+1. -/
theorem fixed_equal_lower {p : ℝ} (hp:1/2<p) (hp':p<1) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ q:ℕ in atTop,
      ∃ n∈equalMassCounts (q+1) p, c*(q:ℝ)^(1/(2*(1-p))) ≤ (n:ℝ) := by
  classical
  let h := 1/(2*(1-p))
  let e := Real.sqrt (1-p)
  have pp:0<p := by linarith
  have ap:0<1-p := sub_pos.mpr hp'
  have ep:0<e := Real.sqrt_pos.mpr ap
  have hh:0<h := by dsimp only [h];positivity
  obtain ⟨s₀,b,s0,b0,receiver⟩ := one_level_receiver hp hp' (by norm_num : 0<(4:ℝ)) ep
  let S := (s₀/e)^(1/p)
  have Sp:0<S := Real.rpow_pos_of_pos (div_pos s0 ep) _
  have Sep : s₀=e*S^p := by
    dsimp only [S]; rw [←Real.rpow_mul (div_pos s0 ep).le,one_div_mul_cancel pp.ne',Real.rpow_one];field_simp
  let gap := (2:ℝ)^(2*p-1)-1
  have gapP:0<gap := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
  let μ := min (1/2) (gap/(4*S))
  have μp : 0<μ := lt_min (by norm_num) (div_pos gapP (by positivity))
  have μ1:μ<1 := (min_le_left _ _).trans_lt (by norm_num)
  have M : μ*S≤gap/4 := by
    calc
      _ ≤ (gap/(4*S))*S := mul_le_mul_of_nonneg_right (min_le_right _ _) Sp.le
      _ = _ := by field_simp <;> ring
  let k := fun q:ℕ => ⌊b*(q:ℝ)^h⌋₊
  have powT := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have bT : Tendsto (fun q:ℕ=>b*(q:ℝ)^h) atTop atTop := powT.const_mul_atTop b0
  have kT : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp bT
  have realK : Tendsto (fun q:ℕ=>(k q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp kT
  have Ntop : Tendsto (fun q:ℕ=>(2:ℝ)*k q) atTop atTop := realK.const_mul_atTop (by norm_num)
  have weak0 : Tendsto (fun q:ℕ=>(2*(k q:ℝ))^(p-1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub] using (tendsto_rpow_neg_atTop ap).comp Ntop
  have weak : Tendsto (fun q:ℕ=>((2*(k q:ℝ))^(p-1))^2*S) atTop (𝓝 0) := by
    simpa using (weak0.pow 2).mul_const S
  have high : Tendsto (fun q:ℕ=>(1-p)*(k q:ℝ)^(2*p-1)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0<2*p-1)).comp realK).const_mul_atTop ap
  have Kmax (q:ℕ) : (k q:ℝ)≤b*(q:ℝ)^h := Nat.floor_le (by positivity)
  have frames := polynomial_frames k b0 μp μ1.le (Eventually.of_forall Kmax)
  refine ⟨b,b0,?_⟩
  filter_upwards [frames, kT.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1:ℕ),
    bT.eventually (eventually_ge_atTop 2),weak.eventually_le_const (show 0<gap/2 by positivity),
    high.eventually (eventually_ge_atTop S)] with q frame hk hq ssize weak high
  obtain ⟨E,unit,coh,all⟩:=frame
  have kp : (0:ℝ)<k q := by exact_mod_cast hk
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  refine ⟨2*k q,one_level_star hk E unit hp hp' μp.le μ1 coh s0 Sp ?_ Sep.le ?_ high,?_⟩
  · intro w hw
    have pos := s0.trans_le hw
    have ne := Finset.card_pos.mp (Nat.cast_pos.mp pos)
    have bound := all w ne
    apply receiver kp qp (Kmax q) hw (by exact_mod_cast (show w.1.card≤k q by simpa using Finset.card_le_univ w.1)) bound
  · dsimp only [gap] at *; linarith only [M,weak,gapP]
  · have lo := Nat.lt_floor_add_one (b*(q:ℝ)^h)
    change b*(q:ℝ)^h<(k q:ℝ)+1 at lo
    push_cast;linarith
end GS.EqualLadder

end
end

/-! ## Gilbert.EqualFixedMatch -/

@[expose] public section
noncomputable section
open Filter Set
namespace GS.EqualLadder
/-- Exact two-sided fixed-p order of the equal-mass free-center problem in the
paper's ambient dimension d, not dimension d+1 or a subsequence. -/
theorem equal_fixed_order {p : ℝ} (hp:1/2<p) (hp':p<1) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ d:ℕ in atTop,
      between (equalMassCounts d p) (c*(d:ℝ)^(1/(2*(1-p)))) (C*(d:ℝ)^(1/(2*(1-p)))) := by
  obtain ⟨b,b0,lo⟩ := fixed_equal_lower hp hp'
  obtain ⟨C,C0,up⟩ := uniform_restricted_upper hp hp'
  let h := 1/(2*(1-p))
  have hp0:0<h := by dsimp only [h]; have := sub_pos.mpr hp';positivity
  have tw:0<(2:ℝ)^h := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨b/(2:ℝ)^h,C,div_pos b0 tw,C0,?_⟩
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp lo
  apply eventually_atTop.mpr; refine ⟨n₀+2,?_⟩
  intro d hd
  have d2:2≤d := by omega
  have hq:n₀≤d-1 := by omega
  obtain ⟨n,hn',B⟩ := hn (d-1) hq
  rw [show d-1+1=d by omega] at hn'
  have q0:0≤((d-1:ℕ):ℝ) := Nat.cast_nonneg _
  have bound : (d:ℝ)≤2*((d-1:ℕ):ℝ) := by exact_mod_cast (show d≤2*(d-1) by omega)
  have P := Real.rpow_le_rpow (Nat.cast_nonneg _) bound hp0.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) q0] at P
  have red : (b/(2:ℝ)^h)*(d:ℝ)^h≤b*((d-1:ℕ):ℝ)^h := by
    have m:=mul_le_mul_of_nonneg_left P (div_nonneg b0.le tw.le)
    apply m.trans_eq; field_simp <;> ring
  refine ⟨fun m hm => ?_,⟨n,hn',red.trans B⟩⟩
  have u := up d d2 (some 1) (some 1) (fun r hr => by simpa using le_of_eq (Option.some.inj hr)) m (Or.inl hm)
  have mf : massFactor d (some 1) (some 1)≤1 := by simp [massFactor]
  calc
    _ ≤ _ := u
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left mf (mul_nonneg C0.le (Real.rpow_nonneg (Nat.cast_nonneg d) h))
end GS.EqualLadder

end
end

/-! ## Gilbert.WeightedSubset -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
/-- Off-diagonal cost paid by coherence, with exact diagonal. -/
theorem gram_weighted {α : Type*} {d:ℕ} (I:Finset α) (v:α→Space d) (w:α→ℝ) (μ:ℝ)
    (μ0:0≤μ) (pos:∀ i∈I,0≤w i) (unit:∀ i∈I,‖v i‖≤1)
    (off:∀ i∈I,∀ j∈I,i≠j→⟪v i,v j⟫≤μ) :
    ‖∑ i∈I,w i • v i‖^2 ≤ (∑ i∈I,(w i)^2)+ μ*(∑ i∈I,w i)^2 := by
  classical
  rw [←gram_linear_sum]
  have pt (i : α) (hi:i∈I) (j:α) (hj:j∈I) :
      ⟪w i • v i,w j • v j⟫ ≤ (if i=j then (w i)^2 else 0)+μ*(w i*w j) := by
    rw [real_inner_smul_left,real_inner_smul_right]
    by_cases h:i=j
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq]
      have U := mul_self_le_mul_self (norm_nonneg _) (unit _ hi)
      have A := mul_le_mul_of_nonneg_left U (sq_nonneg (w i))
      nlinarith only [A,mul_nonneg μ0 (mul_self_nonneg (w i))]
    · rw [if_neg h,zero_add]
      have G:=mul_le_mul_of_nonneg_left (off i hi j hj h) (mul_nonneg (pos i hi) (pos j hj))
      linarith only [G]
  apply (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (pt i hi))).trans_eq
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_mul,Finset.mul_sum,sq]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl;intro i hi;simp [hi]
  · apply Finset.sum_congr rfl;intro i hi
    apply Finset.sum_congr rfl;intro j hj; ring

/-- The induction step when one selected leaf dominates. Real w are physical
masses and the induction hypothesis is imposed only on the proper remainder. -/
theorem dominant_step {α : Type*} {d:ℕ} (J:Finset α) (v:α→Space d) (w:α→ℝ) {p m y μ L:ℝ}
    (hp:1/2<p) (hp':p<1) (m0:0 < m) (y0:0≤y) (μ0:0≤μ)
    (u:Space d) (unit:‖u‖=1) (weights:∀ i∈J,0≤w i)
    (coh:∀ i∈J,⟪u,v i⟫≤μ)
    (scale:∑ i∈J,(w i)^p ≤ m^p*L*y)
    (small:2*μ*L≤p/2) (tiny:y^(2*p)≤p*y/2)
    (proper:‖∑ i∈J,(w i)^p • v i‖≤(m*y)^p) :
    ‖m^p • u + ∑ i∈J,(w i)^p • v i‖ ≤ (m*(1+y))^p := by
  classical
  let V := ∑ i∈J,(w i)^p • v i
  let t := m^p
  have tp:0<t := Real.rpow_pos_of_pos m0 _
  have cross : ⟪u,V⟫≤μ*∑ i∈J,(w i)^p := by
    dsimp only [V]; rw [inner_sum,Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi
    rw [real_inner_smul_right,mul_comm μ]
    exact mul_le_mul_of_nonneg_left (coh _ hi) (Real.rpow_nonneg (weights _ hi) _)
  have cg := mul_le_mul_of_nonneg_left (cross.trans (mul_le_mul_of_nonneg_left scale μ0)) (by positivity : 0≤2*t)
  have qy : ‖V‖^2≤t^2*y^(2*p) := by
    rw [Real.mul_rpow m0.le y0] at proper
    have h:=mul_self_le_mul_self (norm_nonneg _) proper
    have id : (y^p)^2=y^(2*p) := by rw [←Real.rpow_mul_natCast y0];congr 1;push_cast;ring
    rw [←id]; dsimp only [V,t]; nlinarith only [h]
  have square := norm_add_sq_real (t • u) V
  rw [real_inner_smul_left,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos tp] at square
  have b := one_add_mul_self_le_rpow_one_add (s:=y) (by linarith) (by linarith : 1≤2*p)
  have Q := mul_le_mul_of_nonneg_left tiny (sq_nonneg t)
  have Q' := mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg t) y0)
  have B := mul_le_mul_of_nonneg_left b (sq_nonneg t)
  rw [Real.mul_rpow m0.le (by linarith : 0≤1+y)]
  change ‖t • u+V‖≤t*(1+y)^p
  apply le_of_not_gt; intro bad
  have less := mul_self_lt_mul_self (mul_nonneg tp.le (Real.rpow_nonneg (by linarith : 0≤1+y) _)) bad
  have id : ((1+y)^p)^2=(1+y)^(2*p) := by
    rw [←Real.rpow_mul_natCast (by linarith : 0≤1+y)]; congr 1;push_cast;ring
  have nonneg := mul_nonneg (mul_nonneg (sq_nonneg t) y0) (by linarith : 0≤p)
  nlinarith only [less,id,qy,square,cg,Q,Q',B,nonneg]
end GS.Multiscale

end
end

/-! ## Gilbert.Occupancy -/

@[expose] public section
noncomputable section
namespace GS.Levels
theorem axial_scal (c p:ℝ) (φ:ℝ→ℝ) (xs:List ℝ) :
    axial p (fun x=>c*φ x) xs=c*axial p φ xs := by
  induction xs with
  | nil => simp [axial]
  | cons x xs ih => simp only [axial,ih]; ring

theorem selected_scal (c:ℝ) (φ:ℝ→ℝ) (xs:List ℝ) :
    selected (fun x=>c*φ x) xs=c*selected φ xs := by
  dsimp only [selected]
  convert sum_scal c xs (fun x=>x*φ x) using 3
  funext x;ring

theorem axial_le_selected {p:ℝ} (pp:0<p) (p1:p<1) (xs:List ℝ) (a:Admissible xs)
    (φ:ℝ→ℝ) (fr:∀ x∈xs,φ x∈Set.Icc (0:ℝ) 1) :
    axial p φ xs ≤ (selected φ xs)^p := by
  have D : 0≤defect p φ xs := List.sum_nonneg (fun y hy=>by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (positive_levels _ a _ hr).le p)
      (le_min (fr _ hr).1 (sub_nonneg.mpr (fr _ hr).2)))
  have G := first_gap p pp p1 φ xs a fr
  linarith only [G,mul_nonneg (by have := sub_pos.mpr p1;positivity : 0≤p*(1-p)*(2:ℝ)^(p-2)/4) D]

/-- Strict axial factor on light levels, including zeroed-out heavy levels. -/
theorem light_axial {p:ℝ} (pp:0<p) (p1:p<1) (xs:List ℝ) (a:Admissible xs)
    (φ:ℝ→ℝ) (fr:∀ r∈xs,φ r∈Set.Icc (0:ℝ) (1/2)) :
    axial p φ xs ≤ (2:ℝ)^(p-1)*(selected φ xs)^p := by
  have F0:0≤ selected φ xs := (selected_bounds φ xs a (fun r hr=>⟨(fr _ hr).1,by linarith [(fr _ hr).2]⟩)).1
  have G := axial_le_selected pp p1 xs a (fun x=>2*φ x) (fun r hr => ⟨by linarith [(fr _ hr).1],by linarith [(fr _ hr).2]⟩)
  rw [axial_scal,selected_scal,Real.mul_rpow (by norm_num : 0≤(2:ℝ)) F0] at G
  rw [Real.rpow_sub_one (by norm_num : (2:ℝ)≠0)];linarith

/-- The small signed populations in the majority-level branch. Both L¹ bounds
are used multiplicatively; no independence or Cauchy heuristic is assumed. -/
theorem small_populations {p x K s₀:ℝ} (pp:0<p) (xp:0<x) (K0:0≤K) (sp:0≤ s₀)
    (n:ℕ) (φ s:ℝ→ℝ) (h0:∀ r∈ladder n x,0≤ s r)
    (hK:∀ r∈ladder n x,s r≤K*min (φ r) (1-φ r)) :
    let xs := ladder n x
    let small := (xs.map (fun r => r^p * (if s r<s₀ then s r else 0))).sum
    small^2 ≤ (s₀*x^p/(1-(1/2:ℝ)^p))*(K*defect p φ xs) := by
  let xs:=ladder n x
  let f:=fun r:ℝ => if s r<s₀ then s r else 0
  let W := (xs.map (fun r=>r^p*f r)).sum
  have r0 r (hr:r∈xs) := (positive_levels _ (ladder_admissible _ _ xp).1 r hr).le
  have f0 r (hr:r∈xs) : 0≤f r := by dsimp only [f]; split_ifs <;> first | exact h0 _ hr | rfl
  have fs r (hr:r∈xs) : f r≤ s₀ := by dsimp only [f]; split_ifs with h;exact h.le;exact sp
  have fK r (hr:r∈xs) : f r≤K*min (φ r) (1-φ r) := by
    dsimp only [f];split_ifs;exact hK _ hr;exact (h0 _ hr).trans (hK _ hr)
  have W0:0≤W := List.sum_nonneg fun y hy => by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (r0 r hr) _) (f0 r hr)
  have ma:=sum_cmp xs (fun r=>r^p*f r) (fun r=>s₀*r^p) (fun r hr=>by
    rw [mul_comm s₀]; exact mul_le_mul_of_nonneg_left (fs r hr) (Real.rpow_nonneg (r0 r hr) _))
  rw [sum_scal] at ma
  have mb:=sum_cmp xs (fun r=>r^p*f r) (fun r=>K*(r^p*min (φ r) (1-φ r))) (fun r hr=>by
    rw [mul_left_comm K];exact mul_le_mul_of_nonneg_left (fK _ hr) (Real.rpow_nonneg (r0 r hr) _))
  rw [sum_scal] at mb
  have mA: W≤ s₀*x^p/(1-(1/2:ℝ)^p) := (ma.trans (mul_le_mul_of_nonneg_left (dyadic_sum_power pp n x xp) sp)).trans_eq (by ring)
  change W^2 ≤ _
  rw [sq]; exact mul_le_mul mA mb W0 (W0.trans mA)
end GS.Levels

end
end

/-! ## Gilbert.Majority -/

@[expose] public section
noncomputable section
namespace GS.Levels
/-- Explicit squared budget used in the majority branch: small groups are
controlled by the first axial gap, large ones by the second axial gap. -/
theorem majority_combine {F P D Kpow κ δ η A X Y:ℝ}
    (P0:0≤P) (FP:P≤F) (D0:0≤D) (X0:0≤X) (Y0:0≤Y)
    (κ0:0<κ) (δ0:0<δ) (K0:0≤Kpow) (A0:0≤A)
    (first:δ*D≤F-P) (second:κ*A^2≤F^2-P^2)
    (small:4*X^2≤Kpow^2*F*(δ*D)) (large:Y≤η*Kpow*A) (eta:0≤η)
    (choice:4*η^2≤κ) :
    (X+Y)^2 ≤ Kpow^2*(F^2-P^2) := by
  have f0:=P0.trans FP
  have B := mul_le_mul_of_nonneg_left first (mul_nonneg (sq_nonneg Kpow) f0)
  have Xb : 4*X^2 ≤ Kpow^2*(F^2-P^2) := by
    apply small.trans (B.trans _)
    have := mul_nonneg P0 (sub_nonneg.mpr FP)
    calc
      Kpow^2*F*(F-P) = Kpow^2*(F*(F-P)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [this]) (sq_nonneg Kpow)
  have C:=mul_le_mul_of_nonneg_right choice (sq_nonneg A)
  have E:=mul_le_mul_of_nonneg_left (C.trans second) (sq_nonneg Kpow)
  have S:=mul_self_le_mul_self Y0 large
  nlinarith only [Xb,E,S,sq_nonneg (X-Y)]

theorem monotone_entropy_envelope {s k K:ℝ} (s0:0≤ s) (sk:s≤k) (kK:k≤K) :
    s*Real.sqrt (1+Real.log (K/s)) ≤ k*Real.sqrt (1+Real.log (K/k)) := by
  rcases s0.eq_or_lt with h|sp
  · subst s; simpa using mul_nonneg sk (Real.sqrt_nonneg _)
  have kp:=sp.trans_le sk
  have Kp:=kp.trans_le kK
  have L0:=Real.log_nonneg ((one_le_div kp).mpr kK)
  have T0:=Real.log_nonneg ((one_le_div sp).mpr (sk.trans kK))
  have logeq : Real.log (K/s)=Real.log (K/k)+Real.log (k/s) := by
    rw [Real.log_div Kp.ne' sp.ne',Real.log_div Kp.ne' kp.ne',Real.log_div kp.ne' sp.ne'];ring
  have L:=Real.log_le_sub_one_of_pos (div_pos kp sp)
  have mk:=mul_le_mul_of_nonneg_left L (sq_nonneg s)
  have q : s^2*(k/s-1)=s*(k-s) := by field_simp <;> ring
  rw [q] at mk
  have ss:=mul_self_le_mul_self sp.le sk
  have mm:=mul_le_mul_of_nonneg_right ss L0
  have pp:=mul_nonneg (sub_nonneg.mpr sk) kp.le
  have bound : s^2*(1+Real.log (K/s)) ≤ k^2*(1+Real.log (K/k)) := by rw [logeq];nlinarith only [mk,ss,mm,pp]
  have r1:=Real.sq_sqrt (show 0≤1+Real.log (K/s) by linarith)
  have r2:=Real.sq_sqrt (show 0≤1+Real.log (K/k) by linarith)
  have sq : (s*Real.sqrt (1+Real.log (K/s)))^2 ≤ (k*Real.sqrt (1+Real.log (K/k)))^2 := by simpa [mul_pow,r1,r2] using bound
  exact (sq_le_sq₀ (mul_nonneg sp.le (Real.sqrt_nonneg _)) (mul_nonneg kp.le (Real.sqrt_nonneg _))).mp sq
end GS.Levels

end
end

/-! ## Gilbert.MajorityLevels -/

@[expose] public section
noncomputable section
namespace GS.Levels
/-- Actual two-gap bound on the sum of the small signed residues and the
large-residue contribution.  The explicit scale condition is the second part
of (3.6) before passage to large dimension. -/
theorem majority_levels {p x K s₀ η Q:ℝ} (hp:1/2<p) (hp':p<1) (xp:0<x)
    (kp:0<K) (sp:0<s₀) (eta:0≤η) (Q0:0≤Q)
    (n:ℕ) (φ s:ℝ→ℝ) (fr:∀ r∈ladder n x,φ r∈Set.Icc (0:ℝ) 1)
    (s0:∀ r∈ladder n x,0≤ s r) (sm:∀ r∈ladder n x,s r≤K*min (φ r) (1-φ r))
    (choice:4*η^2≤p*δ p/(2*(1+δ p)))
    (size:4*(s₀*x^p/(1-(1/2:ℝ)^p))*K ≤ (K^p)^2*(selected φ (ladder n x))^p*δ p)
    (high:Q≤η*(K*selected (fun r=>min (φ r) (1-φ r)) (ladder n x))^p) :
    let xs:=ladder n x
    let X:=(xs.map (fun r=>r^p*(if s r<s₀ then s r else 0))).sum
    (X+Q)^2≤(K^p)^2*((selected φ xs)^(2*p)-(axial p φ xs)^2) := by
  let xs:=ladder n x
  let ψ:=fun r=>min (φ r) (1-φ r)
  let F:=selected φ xs
  let M:=selected ψ xs
  let P:=axial p φ xs
  let D:=defect p φ xs
  let X:=(xs.map (fun r=>r^p*(if s r<s₀ then s r else 0))).sum
  let U:=s₀*x^p/(1-(1/2:ℝ)^p)
  have pp:0<p:=by linarith
  have ap:0<1-p:=sub_pos.mpr hp'
  have adm:= (ladder_admissible n x xp).1
  have pos r (hr:r∈xs) := (positive_levels _ adm r hr).le
  have pf r (hr:r∈xs) : ψ r∈Set.Icc (0:ℝ) 1 := ⟨le_min (fr r hr).1 (sub_nonneg.mpr (fr r hr).2), (min_le_left _ _).trans (fr r hr).2⟩
  have M0:0≤M := (selected_bounds ψ xs adm pf).1
  have F0:0≤F := (selected_bounds φ xs adm fr).1
  have dp:0<δ p := by unfold δ;positivity
  have d0:0≤D := List.sum_nonneg fun y hy=>by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (pos r hr) _) (pf _ hr).1
  have W0:0≤X := List.sum_nonneg fun y hy=>by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy
    apply mul_nonneg (Real.rpow_nonneg (pos r hr) _);split_ifs;exact s0 _ hr;rfl
  have P0:0≤P := axial_nonneg pp.le φ xs adm (fun r hr=>(fr _ hr).1)
  have gap:=first_gap p pp hp' φ xs adm fr
  change P+δ p*D≤F^p at gap
  have gap2:=second_gap hp hp' φ xs adm fr
  have power (y:ℝ)(y0:0≤y) : y^(2*p)=(y^p)^2 := by rw [mul_comm (2:ℝ),Real.rpow_mul y0,Real.rpow_two]
  change (p*δ p/(2*(1+δ p)))*M^(2*p) ≤ F^(2*p)-P^2 at gap2
  rw [power M M0,power F F0] at gap2
  have S:=small_populations pp xp kp.le sp.le n φ s s0 sm
  change X^2≤U*(K*D) at S
  have S':4*X^2≤(K^p)^2*F^p*(δ p*D) := by
    have m:=mul_le_mul_of_nonneg_right size d0
    change 4*U*K*D≤(K^p)^2*F^p*δ p*D at m
    linarith only [S,m]
  change Q≤η*(K*M)^p at high
  rw [Real.mul_rpow kp.le M0] at high
  change (X+Q)^2≤(K^p)^2*(F^(2*p)-P^2)
  rw [power F F0]
  exact majority_combine P0 (axial_le_selected pp hp' xs adm φ fr) d0 W0 Q0
    (by positivity : 0<p*δ p/(2*(1+δ p))) dp (Real.rpow_nonneg kp.le p)
    (Real.rpow_nonneg M0 p) (by linarith only [gap]) gap2 S' (by simpa only [mul_assoc] using high) eta choice

/-- On sparsely occupied dyadic levels, the weighted count is controlled by
the largest occupied mass, not by the number of levels. -/
theorem low_level_count {p x W s₀:ℝ} (pp:0<p) (xp:0<x) (Wp:0<W) (sp:0≤ s₀)
    (n:ℕ)(k:ℝ→ℝ) (size:∀ r∈ladder n x,k r=0 ∨ r≤W) :
    ((ladder n x).map (fun r=> r^p*(if k r<s₀ then k r else 0))).sum
      ≤ s₀*W^p/(1-(1/2:ℝ)^p) := by
  let f:=fun r:ℝ => if r≤W then r^p else 0
  have cmp:=sum_cmp (ladder n x) (fun r=>r^p*(if k r<s₀ then k r else 0)) (fun r=>s₀*f r) (fun r hr=>by
    try dsimp only
    have rr:=Real.rpow_nonneg (positive_levels _ (ladder_admissible n x xp).1 _ hr).le p
    by_cases rW:r≤W
    · dsimp only [f];rw [if_pos rW,mul_comm s₀];apply mul_le_mul_of_nonneg_left _ rr;split_ifs with h;exact h.le;exact sp
    · dsimp only [f];rw [if_neg rW,(size _ hr).resolve_right rW];simp)
  rw [sum_scal] at cmp
  apply (cmp.trans (mul_le_mul_of_nonneg_left (dyadic_small pp n x W xp Wp) sp)).trans_eq
  ring
end GS.Levels

end
end

/-! ## Gilbert.AxialWeights -/

@[expose] public section
noncomputable section
namespace GS.Levels
/-- The smallest level of the nonempty ladder, extended to n=0 so the
geometric telescoping identity holds without an exceptional endpoint. -/
def floorScale (n:ℕ) (x:ℝ) := 2*x/(2:ℝ)^n
theorem floorScale_step (n:ℕ)(x:ℝ) : floorScale (n+1) x=floorScale n (x/2) := by
  simp only [floorScale,pow_succ];ring
theorem ladder_sum (n:ℕ)(x:ℝ) : (ladder n x).sum=2*x-floorScale n x := by
  induction n generalizing x with
  | zero => simp [ladder,floorScale]
  | succ n ih => simp only [ladder,List.sum_cons,ih,floorScale_step];ring
theorem floorScale_positive (n:ℕ){x:ℝ}(xp:0<x) : 0<floorScale n x := by unfold floorScale;positivity
theorem ladder_range {n:ℕ}{x r:ℝ} (xp:0<x) (hr:r∈ladder n x) :
    floorScale n x ≤ r ∧ r≤x := by
  induction n generalizing x with
  | zero => simp [ladder] at hr
  | succ n ih =>
    rw [floorScale_step]
    rcases List.mem_cons.mp hr with eq|hh
    · subst r
      have non:=sum_nonnegative _ (ladder_admissible n (x/2) (by positivity)).1
      rw [ladder_sum] at non;exact ⟨by linarith,le_rfl⟩
    · obtain ⟨rr,rx⟩:=ih (by positivity : 0<x/2) hh
      exact ⟨rr,by linarith⟩
theorem ladder_nodup (n:ℕ){x:ℝ}(xp:0<x) : (ladder n x).Nodup := by
  induction n generalizing x with
  | zero => simp [ladder]
  | succ n ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun h=>by have := (ladder_range (by positivity : 0<x/2) h).2;linarith,ih (by positivity)⟩

/-- Coefficient of axial latitude at scale r, with l equal to the smallest
positive mass. It depends only on the scale, not a choice of enumeration. -/
def coeff (p l r:ℝ) := ((2*r-l)^p-(r-l)^p)/r^p
theorem coeff_bounds {p l r:ℝ} (pp:0<p) (p1:p≤1) (rp:0<r) (h:l≤r) :
    coeff p l r∈Set.Icc (0:ℝ) 1 := by
  have t0:=sub_nonneg.mpr h
  have P:=Real.rpow_pos_of_pos rp p
  have pos:=Real.rpow_le_rpow t0 (by linarith : r-l≤2*r-l) pp.le
  have hi:=diminishing_increment (p:=p) pp p1 (A:=0) (T:=r-l) le_rfl t0 rp.le
  rw [zero_add,Real.zero_rpow pp.ne',sub_zero,show r-l+r=2*r-l by ring] at hi
  exact ⟨div_nonneg (sub_nonneg.mpr pos) P.le,(div_le_one P).mpr hi⟩
theorem axial_as_sum {p x:ℝ} (xp:0<x) (n:ℕ)(φ:ℝ→ℝ) :
    axial p φ (ladder n x) =
    ((ladder n x).map (fun r=>φ r*(coeff p (floorScale n x) r*r^p))).sum := by
  induction n generalizing x with
  | zero => simp [axial,ladder]
  | succ n ih =>
    simp only [ladder,axial,List.map_cons,List.sum_cons,ih (by positivity : 0<x/2),floorScale_step]
    apply congrArg (·+_)
    apply congrArg (φ x*·)
    rw [coeff,div_mul_cancel₀ _ (Real.rpow_pos_of_pos xp p).ne',ladder_sum,
      show 2*(x/2)=x by ring,show x-floorScale n (x/2)+x=2*x-floorScale n (x/2) by ring]
theorem axial_full {p:ℝ} (pp:0<p) (xs:List ℝ) :
    axial p (fun _=>1) xs=xs.sum^p := by
  induction xs with
  | nil=>simp [axial,Real.zero_rpow pp.ne']
  | cons x xs ih => simp only [axial,List.sum_cons,one_mul,ih,sub_add_cancel];rw [add_comm]
end GS.Levels

end
end

/-! ## Gilbert.LightAssembly -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
/-- The non-dominant light branch, normalized by total mass to the power p.
The two squared components are assembled with a uniform strict margin. -/
theorem light_glue {u θ A c δ x y z:ℝ} (θ0:0≤θ) (θ1:θ≤1) (u0:0≤u) (u2:u^2≤θ)
    (A0:0≤A) (A1:A≤1) (c0:0≤c) (c1:c≤1) (d0:0≤δ) (d1:δ≤1)
    (margin:max (A^2) c+9*δ ≤ 1) (x0:0≤x) (y0:0≤y) (z0:0≤z)
    (ax:x≤A*u+δ) (trans:y≤δ+z) (low:z^2≤c*(1-θ)+δ^2) :
    x^2+y^2≤1 := by
  have u1:u≤1 := by nlinarith only [u2,θ1,sq_nonneg (u-1)]
  have au0:=mul_nonneg A0 u0
  have au1: A*u≤1 := (mul_le_mul A1 u1 u0 (by norm_num)).trans_eq (by ring)
  have cz:c*(1-θ)≤1 := (mul_le_mul_of_nonneg_left (by linarith : 1-θ≤1) c0).trans (by simpa using c1)
  have dd:=mul_le_mul_of_nonneg_left d1 d0
  have z2:z≤2 := by nlinarith only [low,cz,dd,d1,sq_nonneg (z-2)]
  have xa:=mul_self_le_mul_self x0 ax
  have ya:=mul_self_le_mul_self y0 trans
  have ea:=mul_le_mul_of_nonneg_right au1 d0
  have ey:=mul_le_mul_of_nonneg_right z2 d0
  have X:=mul_le_mul_of_nonneg_left u2 (sq_nonneg A)
  have cx:=mul_le_mul_of_nonneg_right (le_max_left (A^2) c) θ0
  have cy:=mul_le_mul_of_nonneg_right (le_max_right (A^2) c) (sub_nonneg.mpr θ1)
  nlinarith only [xa,ya,ea,ey,dd,low,X,cx,cy,margin]

/-- Exact diagonal budget for a class of small leaves of mass at most βW. -/
theorem light_gram {α:Type*} {d:ℕ} (I:Finset α) (v:α→Space d) (m t:α→ℝ)
    {p μ B W Z:ℝ} (hp:1/2<p) (μ0:0≤μ) (B0:0≤B) (Z0:0≤Z)
    (mass:∀ i∈I,0 ≤ m i) (cap:∀ i∈I,m i ≤ B) (coef:∀ i∈I,t i∈Set.Icc (0:ℝ) 1)
    (unit:∀ i∈I,‖v i‖≤1) (coh:∀ i∈I,∀ j∈I,i≠j→⟪v i,v j⟫≤μ)
    (sum:∑ i∈I,m i≤W) (small:∑ i∈I,(m i)^p≤Z) :
    ‖∑ i∈I,(t i*(m i)^p) • v i‖^2 ≤ B^(2*p-1)*W+μ*Z^2 := by
  classical
  let w:=fun i=>t i*(m i)^p
  have nn i (hi:i∈I):0≤w i := mul_nonneg (coef i hi).1 (Real.rpow_nonneg (mass i hi) p)
  have capw i (hi:i∈I):w i≤(m i)^p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (coef i hi).2 (Real.rpow_nonneg (mass i hi) p)
  have R:=gram_weighted I v w μ μ0 nn unit coh
  have diag i (hi:i∈I) : (w i)^2≤B^(2*p-1)*m i := by
    have pow:((m i)^p)^2=(m i)^(2*p) := by rw [mul_comm (2:ℝ),Real.rpow_mul (mass i hi),Real.rpow_two]
    have identity : (m i)^(2*p)=(m i)^(2*p-1)*m i := by
      conv_lhs => rw [show 2*p=(2*p-1)+1 by ring]
      exact Real.rpow_add_one' (mass _ hi) (by linarith)
    have ww:=mul_self_le_mul_self (nn i hi) (capw i hi)
    rw [←sq,←sq,pow,identity] at ww
    exact ww.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mass _ hi) (cap _ hi) (by linarith)) (mass _ hi))
  have D:=Finset.sum_le_sum diag
  rw [←Finset.mul_sum] at D
  have S:∑ i∈I,w i≤Z := (Finset.sum_le_sum capw).trans small
  have ss:=mul_self_le_mul_self (Finset.sum_nonneg nn) S
  rw [←sq,←sq] at ss
  exact R.trans (add_le_add (D.trans (mul_le_mul_of_nonneg_left sum (Real.rpow_nonneg B0 _))) (mul_le_mul_of_nonneg_left ss μ0))
end GS.Multiscale

end
end

/-! ## Gilbert.SourceTransfer -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Strict subadditivity used to rule out two parallel outgoing leaves,
including the case of unequal outgoing masses. -/
theorem strict_mass_sum {a b p:ℝ} (a0:0<a) (b0:0<b) (hp:p<1) :
    (a+b)^p<a^p+b^p := by
  have x:=Real.rpow_lt_rpow_of_neg a0 (show a<a+b by linarith) (show p-1<0 by linarith)
  have y:=Real.rpow_lt_rpow_of_neg b0 (show b<a+b by linarith) (show p-1<0 by linarith)
  have e (t:ℝ) (t0:0<t) : t^p=t^(p-1)*t := by
    conv_lhs => rw [show p=(p-1)+1 by ring]
    rw [Real.rpow_add_one t0.ne']
  rw [e _ (add_pos a0 b0),e _ a0,e _ b0]
  nlinarith only [mul_lt_mul_of_pos_right x a0,mul_lt_mul_of_pos_right y b0]

/-- Every realized one-source free-star count is realized by an optimal
source-centred network with exactly the same outgoing mass spectrum. -/
theorem star_to_source {d n:ℕ} {p:ℝ} (p0:0<p) (p1:p<1) {H:Option ℕ} {R:Option ℝ}
    (h:n∈starSinkCounts d p H R) : n∈sourceDegrees d p H R := by
  classical
  obtain ⟨G,z,v,opt,star,restr,deg⟩:=h
  let S:=Finset.univ.filter (fun i=>G.tail i=v)
  have ns:S.card=n := by have t:=G.star_outgoing_degree star;change G.degree v=S.card+1 at t;omega
  have n0:0<n := by have := star.2.1.2;omega
  let f:Fin n ≃ S := (S.equivFinOfCardEq ns).symm
  let emb:Fin n ↪ Fin G.n := f.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i:Fin n) : emb i∈S := (f i).2
  let e := fun i:Fin n => G.outward v (emb i)
  let m := fun i:Fin n => G.mass (emb i)
  have unit i : ‖e i‖=1 := G.outward_unit _ _ (Or.inl (Finset.mem_filter.mp (mem i)).2)
  have pos i : 0 < m i := G.positive (emb i)
  have test (I:Finset (Fin n)) : ‖∑ i∈I,m i^p • e i‖ ≤ (∑ i∈I,m i)^p := by
    simpa only [Finset.sum_map,m,e] using G.split_unsigned p p0.le opt v (I.map emb)
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ij
    have B:=test {i,j}
    simp only [Finset.sum_insert (Finset.notMem_singleton.mpr ij),Finset.sum_singleton,eq,←add_smul,norm_smul,
       Real.norm_eq_abs,abs_of_pos (add_pos (Real.rpow_pos_of_pos (pos i) _) (Real.rpow_pos_of_pos (pos j) _)),unit,mul_one] at B
    exact (not_lt.mpr B) (strict_mass_sum (pos _) (pos _) p1)
  let F := sourceStar e m pos unit inj
  have Fopt := sourceStar_optimal e m pos unit inj n0 p0 p1 test
  have nonzero i : e i≠0 := by intro he; have :=unit i;rw [he,norm_zero] at this; norm_num at this
  have src : F.IsOnlySource 0 := by
    have mass : 0<∑ i,m i := Finset.sum_pos' (fun i _ => (pos i).le) ⟨⟨0,n0⟩,Finset.mem_univ _,pos _⟩
    constructor
    · rw [sourceStar_boundary,sinkBoundary_eval];simpa [nonzero] using mass
    · intro x hx
      rw [sourceStar_boundary,sinkBoundary_eval,if_neg hx.symm,sub_zero]
      exact Finset.sum_nonneg fun i _=>by split_ifs <;> first | exact (pos _).le | exact le_rfl
  have same : F.outgoingMasses 0 = G.outgoingMasses v := by
    ext b
    simp only [Network.outgoingMasses,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,_,rfl⟩; exact ⟨emb i,(Finset.mem_filter.mp (mem i)).2,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      let j' : S := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      refine ⟨f.symm j',rfl,?_⟩
      change G.mass (f (f.symm j')).val = G.mass j
      rw [f.apply_symm_apply]
  refine ⟨F,0,Fopt,src,?_,?_⟩
  · unfold Network.restricted at restr ⊢; rwa [same]
  · simp [F,sourceStar,Network.degree] <;> exact Fintype.card_fin n
end GS

end
end

/-! ## Gilbert.LayerGeometry -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder
theorem map_sum_finset {α β:Type*} [AddCommMonoid β] [DecidableEq α] (xs:List α) (nd:xs.Nodup) (f:α→β) :
    (xs.map f).sum=∑ r∈xs.toFinset,f r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    simp [nd.1,ih nd.2]
theorem selected_finset (n:ℕ) {x:ℝ}(xp:0<x)(φ:ℝ→ℝ) :
    selected φ (ladder n x)=∑ r∈(ladder n x).toFinset,r*φ r :=
  map_sum_finset _ (ladder_nodup n xp) _
theorem axial_finset (n:ℕ) {x p:ℝ}(xp:0<x)(φ:ℝ→ℝ) :
    axial p φ (ladder n x)=∑ r∈(ladder n x).toFinset,φ r*(coeff p (floorScale n x) r*r^p) :=
  (axial_as_sum xp n φ).trans (map_sum_finset _ (ladder_nodup n xp) _)

/-- Select the transverse antipodal indices of the given mass without
enumerating a powerset of the whole system. -/
def row {k:ℕ} (I:Finset (ℝ×(Fin k×Bool))) (r:ℝ) : Finset (Fin k×Bool) :=
  Finset.univ.filter (fun i=>(r,i)∈I)

theorem sum_rows {k:ℕ} {A:Type*} [AddCommMonoid A] (S:Finset ℝ) (I:Finset (ℝ×(Fin k×Bool)))
    (inside:∀ i∈I,i.1∈S) (f:ℝ×(Fin k×Bool)→A) :
    ∑ i∈I,f i=∑ r∈S,∑ j∈row I r,f (r,j) := by
  classical
  calc
    _ = ∑ i∈S ×ˢ (Finset.univ:Finset (Fin k×Bool)),(if i∈I then f i else 0) := by
      rw [←Finset.sum_filter]
      have e: ((S ×ˢ (Finset.univ:Finset (Fin k×Bool))).filter (·∈I))=I := by
        ext j; simp; exact fun hj => inside j hj
      rw [e]
    _ = _ := by rw [Finset.sum_product]; apply Finset.sum_congr rfl; intro r hr;rw [row,Finset.sum_filter]
def occupancy {k:ℕ} (I:Finset (ℝ×(Fin k×Bool))) (r:ℝ) : ℝ := (row I r).card / (2*(k:ℝ))
theorem occupancy_range {k:ℕ} (k0:0<k) (I:Finset (ℝ×(Fin k×Bool))) (r:ℝ) :
    occupancy I r∈Set.Icc (0:ℝ) 1 := by
  have Kp:(0:ℝ)<2*k := by exact_mod_cast (show 0<2*k by omega)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) Kp.le
  · apply (div_le_one Kp).mpr
    have c:=Finset.card_le_univ (row I r)
    simp [Fintype.card_prod,Nat.mul_comm] at c
    exact_mod_cast (show (row I r).card≤2*k by omega)

theorem row_card_eq {k:ℕ} (k0:0<k) (I:Finset (ℝ×(Fin k×Bool))) (r:ℝ) :
    ((row I r).card:ℝ)=(2*k)*occupancy I r := by
  have Kp:(0:ℝ)<2*k := by exact_mod_cast (show 0<2*k by omega)
  unfold occupancy;field_simp

theorem row_mass {k n:ℕ} {x:ℝ} (k0:0<k) (xp:0<x) (I:Finset (ℝ×(Fin k×Bool)))
    (inside:∀ i∈I,i.1∈ladder n x) :
    ∑ i∈I,i.1=(2*k:ℝ)*selected (occupancy I) (ladder n x) := by
  rw [sum_rows (ladder n x).toFinset I (fun i hi=>List.mem_toFinset.mpr (inside i hi)) Prod.fst,selected_finset _ xp,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r hr
  simp only [Finset.sum_const,nsmul_eq_mul,row_card_eq k0]; ring

def dir {q k:ℕ} (p l:ℝ) (E:ℝ→Fin k→Space q) (i:ℝ×(Fin k×Bool)) : Space (q+1) :=
  latitude (coeff p l i.1*(2*(k:ℝ))^(p-1)) (anti (E i.1) i.2)
def scale {k:ℕ} (p l r:ℝ) := Real.sqrt (1-(coeff p l r*(2*(k:ℝ))^(p-1))^2)
theorem actual_components {q k n:ℕ} {p x:ℝ} (k0:0<k) (xp:0<x) (p0:0<p)
    (E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x) :
    let l:=floorScale n x
    ∑ i∈I,i.1^p • dir p l E i =
      cat ((2*(k:ℝ))^p*axial p (occupancy I) (ladder n x))
      (∑ r∈(ladder n x).toFinset,(r^p*scale (k:=k) p l r) • ∑ j∈row I r,anti (E r) j) := by
  classical
  let l:=floorScale n x
  let K:=2*(k:ℝ)
  have Kp:0<K:=by dsimp only [K];positivity
  have id:K*K^(p-1)=K^p := by rw [←Real.rpow_one_add' Kp.le (by linarith : 1+(p-1)≠0),show 1+(p-1)=p by ring]
  dsimp only
  rw [sum_rows (ladder n x).toFinset I (fun i hi=>List.mem_toFinset.mpr (inside i hi)) (fun i=>i.1^p • dir p l E i)]
  simp only [dir,latitude,cat_smul,cat_sum,Finset.sum_const,nsmul_eq_mul,smul_smul]
  rw [axial_finset _ xp,Finset.mul_sum]
  apply congrArg₂ cat
  · apply Finset.sum_congr rfl;intro r hr
    rw [row_card_eq k0];change (K*occupancy I r)*(r^p*(coeff p l r*K^(p-1)))=K^p*(occupancy I r*(coeff p l r*r^p))
    rw [←id];ring
  · apply Finset.sum_congr rfl;intro r hr;rw [Finset.smul_sum]; rfl
end GS.Multiscale

end
end

/-! ## Gilbert.ScaledReceiver -/

@[expose] public section
noncomputable section
namespace GS.Multiscale
open GS.Levels
def Receiver (p x K q C η s₀:ℝ)(n:ℕ) : Prop :=
    ∀ Y:ℝ,0<Y  →  ∀ s Z:ℝ → ℝ,
    (∀ r∈ladder n x,s r∈Set.Icc (0:ℝ) K)  → 
    (∀ r∈ladder n x,s r=0 ∨ s₀≤ s r)  → 
    (∀ r∈ladder n x,r*s r≤Y)  → 
    (∀ r∈ladder n x,Z r≤C*(Real.sqrt (s r)+s r*Real.sqrt (1+Real.log (K/s r))/Real.sqrt q))  → 
    ((ladder n x).map (fun r => r^p*Z r)).sum ≤ η*Y^p
/-- Apply Lemma 3.2 after masking a subset of levels, including the case
where that subset carries zero mass. -/
theorem receive_mask {p x K q C η s₀ Y:ℝ} {n:ℕ} (pp:0<p) (xp:0<x) (kp:0<K) (yp:0≤Y)
    (recv:Receiver p x K q C η s₀ n) (g:ℝ → Prop)[DecidablePred g] (s Z:ℝ → ℝ)
    (range:∀ r∈ladder n x,g r → s r∈Set.Icc (0:ℝ) K)
    (big:∀ r∈ladder n x,g r → s₀≤ s r) (budget:∀ r∈ladder n x,g r → r*s r≤Y)
    (cap:∀ r∈ladder n x,g r → Z r≤C*(Real.sqrt (s r)+s r*Real.sqrt (1+Real.log (K/s r))/Real.sqrt q)) :
    ((ladder n x).map (fun r=>r^p*(if g r then Z r else 0))).sum≤η*Y^p := by
  classical
  let f:=fun r=>if g r then s r else 0
  let z:=fun r=>if g r then Z r else 0
  have range' r (hr:r∈ladder n x) : f r∈Set.Icc (0:ℝ) K := by
    dsimp only [f];split_ifs with h;exact range _ hr h;exact ⟨le_rfl,kp.le⟩
  have big' r (hr:r∈ladder n x) : f r=0 ∨ s₀≤f r := by
    dsimp only [f];split_ifs with h;exact Or.inr (big _ hr h);exact Or.inl rfl
  have budget' r (hr:r∈ladder n x) : r*f r≤Y := by
    dsimp only [f];split_ifs with h;exact budget _ hr h;simpa using yp
  have cap' r (hr:r∈ladder n x) : z r≤C*(Real.sqrt (f r)+f r*Real.sqrt (1+Real.log (K/f r))/Real.sqrt q) := by
    dsimp only [f,z];split_ifs with h;exact cap _ hr h;simp
  rcases yp.eq_or_lt with hh|hyp
  · subst Y
    rw [Real.zero_rpow pp.ne',mul_zero]
    rw [map_sum_finset _ (ladder_nodup n xp)]
    apply Finset.sum_nonpos
    intro r hn;have hr:=List.mem_toFinset.mp hn
    have r0:= positive_levels _ (ladder_admissible _ _ xp).1 _ hr
    have e : f r=0 := le_antisymm (by by_contra bad;exact (not_lt.mpr (budget' r hr)) (mul_pos r0 (lt_of_not_ge bad))) (range' _ hr).1
    have cap0:=cap' r hr;rw [e] at cap0;simp at cap0
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg r0.le _) cap0
  · exact recv Y hyp f z range' big' budget' cap'
theorem individual_budget {x:ℝ} {n:ℕ} (xp:0<x) (g:ℝ → ℝ) (gn:∀ r∈ladder n x,0≤g r)
    {r:ℝ}(hr:r∈ladder n x) : r*g r≤ selected g (ladder n x) := by
  rw [selected_finset _ xp]
  exact Finset.single_le_sum (fun k hk=>mul_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 _ (List.mem_toFinset.mp hk)).le (gn _ (List.mem_toFinset.mp hk))) (List.mem_toFinset.mpr hr)
end GS.Multiscale

end
end

/-! ## Gilbert.PhysicalMajority -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
def count {k:ℕ}(I:Finset (ℝ×(Fin k×Bool)))(r:ℝ) : ℝ := (mask (row I r)).1.card
def rowNorm {k q:ℕ}(E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool)))(r:ℝ) : ℝ := ‖∑ j∈row I r,anti (E r) j‖
theorem count_bound {k:ℕ}(k0:0<k)(I:Finset (ℝ×(Fin k×Bool)))(r:ℝ) :
    count I r ≤ (2*k)*min (occupancy I r) (1-occupancy I r) := by
  let K:=2*(k:ℝ)
  have kp:0<K := by dsimp only [K]; positivity
  have C:=mask_card (row I r)
  have CC: Fintype.card (Fin k×Bool)=2*k := by simp [mul_comm]
  have c: ((mask (row I r)).1.card:ℝ) ≤ min ((row I r).card:ℝ) (((row I r)ᶜ).card:ℝ) := by exact_mod_cast C
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _),CC,Nat.cast_mul,Nat.cast_ofNat,row_card_eq k0] at c
  change count I r ≤ K*min _ _
  rw [mul_min_of_nonneg _ _ kp.le]
  simpa only [count,mul_sub,mul_one] using c

theorem rowNorm_count {k q:ℕ}(E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool)))(r:ℝ)
    (u:∀ j,‖E r j‖=1) : rowNorm E I r≤count I r := by
  unfold rowNorm count; rw [mask_sum]; exact word_norm_le_card _ u _

theorem scale_in_unit {k:ℕ} {p l r:ℝ} (pp:0<p) (p1:p<1) (k0:0<k) (rp:0<r) (lr:l≤r) :
    scale (k:=k) p l r∈Set.Icc (0:ℝ) 1 := by
  unfold scale
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (coeff p l r*(2*(k:ℝ))^(p-1))])⟩

theorem transverse_split {q:ℕ} {p x:ℝ} (xp:0<x) (n:ℕ)(V:ℝ→Space q)(c s:ℝ→ℝ)(s₀:ℝ)
    (scaleOK:∀ r∈ladder n x,c r∈Set.Icc (0:ℝ) 1)
    (small:∀ r∈ladder n x,‖V r‖≤ s r) :
    ‖∑ r∈(ladder n x).toFinset,(r^p*c r) • V r‖ ≤
    ((ladder n x).map (fun r=>r^p*(if s r<s₀ then s r else 0))).sum+
    ((ladder n x).map (fun r=>r^p*(if s₀≤ s r then ‖V r‖ else 0))).sum := by
  classical
  simp only [map_sum_finset _ (ladder_nodup n xp),←Finset.sum_add_distrib]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum _)
  intro r hr
  have mem:=List.mem_toFinset.mp hr
  have rp:=Real.rpow_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 _ mem).le p
  have c01:=scaleOK r mem
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg rp c01.1)]
  have c1:=mul_le_mul_of_nonneg_right c01.2 (norm_nonneg (V r))
  rw [one_mul] at c1
  rw [mul_assoc]
  by_cases h:s r<s₀
  · rw [if_pos h,if_neg (not_le.mpr h),mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (c1.trans (small _ mem)) rp
  · rw [if_neg h,if_pos (le_of_not_gt h),mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left c1 rp

/-- For the actual finite signed network geometry, the majority case of every
subset test follows from a frame estimate and the explicit dimension budget. -/
theorem physical_majority {k q n:ℕ} {p x s₀ η:ℝ} (hp:1/2<p) (p1:p<1) (k0:0<k) (xp:0<x)
    (sp:0<s₀) (η0:0≤η) (E:ℝ→Fin k→Space q) (unit:∀ r∈ladder n x,∀ i,‖E r i‖=1)
    (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x)
    (recv:Receiver p x (2*k) q 4 η s₀ n)
    (wbound:∀ r∈ladder n x, s₀≤count I r → rowNorm E I r≤4*(Real.sqrt (count I r)+count I r*Real.sqrt (1+Real.log ((2*k)/count I r))/Real.sqrt q))
    (choice:4*η^2≤p*δ p/(2*(1+δ p)))
    (size:4*(s₀*x^p/(1-(1/2:ℝ)^p))*(2*k)≤((2*(k:ℝ))^p)^2*(selected (occupancy I) (ladder n x))^p*δ p) :
    ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖ ≤ (∑ i∈I,i.1)^p := by
  classical
  let K:=2*(k:ℝ)
  let φ:=occupancy I
  let ψ:=fun r=>min (φ r) (1-φ r)
  let xs:=ladder n x
  let s:=count I
  let Z:=rowNorm E I
  have pp:0<p:=by linarith
  have Kp:0<K:=by dsimp only [K];positivity
  have fr r (_:r∈xs):φ r∈Set.Icc (0:ℝ) 1:=occupancy_range k0 _ _
  have ψ0 r (hr:r∈xs):0≤ψ r:=le_min (fr _ hr).1 (sub_nonneg.mpr (fr _ hr).2)
  have Y0:0≤K*selected ψ xs := mul_nonneg Kp.le ((selected_bounds ψ xs (ladder_admissible n x xp).1 (fun r hr=>⟨ψ0 _ hr,(min_le_left _ _).trans (fr _ hr).2⟩)).1)
  have loc (r:ℝ)(hr:r∈xs):r*s r≤K*selected ψ xs := by
    have t:=mul_le_mul_of_nonneg_left (count_bound k0 I r) (positive_levels _ (ladder_admissible n x xp).1 _ hr).le
    have j:=mul_le_mul_of_nonneg_left (individual_budget xp ψ ψ0 hr) Kp.le
    dsimp only [K,s,ψ,φ] at *;linarith only [t,j]
  have high:=receive_mask pp xp Kp Y0 recv (fun r=>s₀≤ s r) s Z
    (fun r hr _ => ⟨Nat.cast_nonneg _,(count_bound k0 I r).trans (by
      apply le_trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (fr r hr).2) Kp.le);rw [mul_one])⟩)
    (fun _ _ h=>h) (fun r hr _=>loc r hr) wbound
  let Y:=(xs.map (fun r=>r^p*(if s₀≤ s r then Z r else 0))).sum
  have y0:0≤Y := List.sum_nonneg fun y hy=>by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy;apply mul_nonneg (Real.rpow_nonneg (positive_levels _ (ladder_admissible n x xp).1 _ hr).le _)
    split_ifs;exact norm_nonneg _;rfl
  have major:=majority_levels hp p1 xp Kp sp η0 y0 n φ s fr (fun r _=>Nat.cast_nonneg _) (fun r _=>count_bound k0 I r) choice size high
  have tri:=transverse_split (p:=p) xp n (fun r=>∑ j∈row I r,anti (E r) j) (scale (k:=k) p (floorScale n x)) s s₀
    (fun r hr=>scale_in_unit pp p1 k0 (positive_levels _ (ladder_admissible n x xp).1 _ hr) (ladder_range xp hr).1)
    (fun r hr=>rowNorm_count _ _ _ (unit r hr))
  have triSq:=mul_self_le_mul_self (norm_nonneg _) tri
  rw [←sq,←sq] at triSq
  have T:=triSq.trans major
  have comp:=actual_components k0 xp pp E I inside
  rw [comp, row_mass k0 xp I inside,Real.mul_rpow Kp.le (selected_bounds φ xs (ladder_admissible n x xp).1 fr).1]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg Kp.le p) (Real.rpow_nonneg (selected_bounds φ xs (ladder_admissible n x xp).1 fr).1 p))).mp
  rw [cat_norm,mul_pow,mul_pow]; try dsimp only at T
  have F0:0≤ selected φ xs := (selected_bounds φ xs (ladder_admissible n x xp).1 fr).1
  have e:(selected φ xs)^(2*p)=((selected φ xs)^p)^2 := by rw [mul_comm (2:ℝ),Real.rpow_mul F0,Real.rpow_two]
  rw [e] at T
  linarith only [T]
end GS.Multiscale

end
end

/-! ## Gilbert.PhysicalDominant -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
theorem cat_inner {q:ℕ}(r s:ℝ)(u v:Space q) : ⟪cat r u,cat s v⟫=r*s+⟪u,v⟫ := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]
theorem actual_direction {q k:ℕ}{p l:ℝ}(pp:0<p)(p1:p<1)(kp:0<k)(E:ℝ→Fin k→Space q)
    (i:ℝ×(Fin k×Bool))(rp:0 < i.1)(fl:l ≤ i.1)(unit:∀ j,‖E i.1 j‖=1):
    ‖dir p l E i‖=1 ∧ (coeff p l i.1)*(2*(k:ℝ))^(p-1)∈Set.Icc (0:ℝ) ((2*(k:ℝ))^(p-1)) := by
  let K:=2*(k:ℝ);let b:=K^(p-1)
  have K1:1 ≤ K := by dsimp only [K];exact_mod_cast (show 1 ≤ 2*k by omega)
  have B:b∈Set.Icc (0:ℝ) 1 := ⟨Real.rpow_nonneg (by linarith) _,Real.rpow_le_one_of_one_le_of_nonpos K1 (by linarith)⟩
  have cr:=coeff_bounds pp p1.le rp fl
  have A:coeff p l i.1*b∈Set.Icc (0:ℝ) b := ⟨mul_nonneg cr.1 B.1,by simpa using mul_le_mul_of_nonneg_right cr.2 B.1⟩
  exact ⟨latitude_norm (by nlinarith only [mul_self_le_mul_self A.1 (A.2.trans B.2)]) (anti_norm _ unit _),A⟩
theorem actual_inner {q k:ℕ}{p l μ:ℝ}(pp:0<p)(p1:p<1)(kp:0<k)(μ0:0 ≤ μ)(E:ℝ→Fin k→Space q)
    (i j:ℝ×(Fin k×Bool))(ri:0 < i.1)(rj:0 < j.1)(li:l ≤ i.1)(lj:l ≤ j.1)
    (ui:∀ a,‖E i.1 a‖=1)(uj:∀ a,‖E j.1 a‖=1)
    (cross:⟪anti (E i.1) i.2,anti (E j.1) j.2⟫ ≤ μ) :
    ⟪dir p l E i,dir p l E j⟫  ≤  μ+((2*(k:ℝ))^(p-1))^2 := by
  let K:=2*(k:ℝ); let b:=K^(p-1)
  have Ki:= (actual_direction pp p1 kp E i ri li ui).2
  have Kj:= (actual_direction pp p1 kp E j rj lj uj).2
  have A:=mul_le_mul Ki.2 Kj.2 Kj.1 (Ki.1.trans Ki.2)
  have σi:=scale_in_unit (k:=k) pp p1 kp ri li
  have σj:=scale_in_unit (k:=k) pp p1 kp rj lj
  have C:=mul_le_mul σi.2 σj.2 σj.1 (by norm_num : (0:ℝ) ≤ 1)
  rw [one_mul] at C
  have base:=mul_nonneg σi.1 σj.1
  have S:=(mul_le_mul_of_nonneg_left cross base).trans (by simpa using mul_le_mul_of_nonneg_right C μ0)
  unfold dir latitude;rw [cat_inner,real_inner_smul_left,real_inner_smul_right]
  dsimp only [scale] at S; nlinarith only [A,S]
theorem physical_dominant {q k n:ℕ}{p x μ L β:ℝ}(hp:1/2<p)(p1:p<1)(kp:0<k)(xp:0<x)
    (μ0:0 ≤ μ)(β0:0<β)(β1:β ≤ 1)(tiny:((1-β)/β)^(2*p-1) ≤ p/2)
    (E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool)))(u:ℝ×(Fin k×Bool))(hu:u∈I)
    (inside:∀ i∈I,i.1∈ladder n x)(unit:∀ r∈ladder n x,∀ j,‖E r j‖=1)
    (dominant:β*(∑ i∈I,i.1)<u.1)
    (coh:∀ j∈I,u≠j → ⟪anti (E u.1) u.2,anti (E j.1) j.2⟫ ≤ μ)
    (scale: (floorScale n x)^(p-1)  ≤  L*x^(p-1)) (L0:0 ≤ L)
    (small:2*(μ+((2*(k:ℝ))^(p-1))^2)*L ≤ p/2)
    (IH:‖∑ j∈I.erase u,j.1^p • dir p (floorScale n x) E j‖  ≤  (∑ j∈I.erase u,j.1)^p) :
    ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖  ≤  (∑ i∈I,i.1)^p := by
  classical
  let J:=I.erase u; let l:=floorScale n x;let m:=u.1; let y:=(∑ j∈J,j.1)/m
  have pp:0<p:=by linarith
  have pos i (hi:i∈I):0 < i.1 := positive_levels _ (ladder_admissible _ _ xp).1 _ (inside i hi)
  have lim i (hi:i∈I) := ladder_range xp (inside i hi)
  have m0:0 < m:=pos _ hu
  have sum0:=Finset.sum_nonneg (s:=J) (fun j hj=>(pos j (Finset.mem_erase.mp hj).2).le)
  have y0:0 ≤ y:=div_nonneg sum0 m0.le
  have rem:m*y=(∑ j∈J,j.1):=by dsimp only [y];field_simp
  have W:m+(∑ j∈J,j.1)=(∑ j∈I,j.1):=Finset.add_sum_erase I Prod.fst hu
  have ym:y  ≤  (1-β)/β := by
    apply (le_div_iff₀ β0).mpr
    apply (mul_le_mul_iff_of_pos_right m0).mp
    rw [←W] at dominant;rw [←rem] at dominant;dsimp only [m] at *;nlinarith only [dominant]
  have tiny' : y^(2*p) ≤ p*y/2 := by
    have h:=(Real.rpow_le_rpow y0 ym (by linarith : 0 ≤ 2*p-1)).trans tiny
    have eq : y^(2*p)=y^(2*p-1)*y := by
      conv_lhs=>rw [show 2*p=(2*p-1)+1 by ring]
      exact Real.rpow_add_one' y0 (by linarith)
    rw [eq];linarith only [mul_le_mul_of_nonneg_right h y0]
  have massbound : (∑ i∈J,i.1^p) ≤ m^p*L*y := by
    have each i (hi:i∈J) : i.1^p  ≤  (L*m^(p-1))*i.1 := by
      have mem: i∈I := (Finset.mem_erase.mp hi).2
      have pw:=Real.rpow_le_rpow_of_nonpos (floorScale_positive n xp) (lim i mem).1 (by linarith : p-1 ≤ 0)
      have mn:=Real.rpow_le_rpow_of_nonpos m0 (lim _ hu).2 (by linarith : p-1 ≤ 0)
      have H:=pw.trans (scale.trans (mul_le_mul_of_nonneg_left mn L0))
      conv_lhs => rw [show p=(p-1)+1 by ring,Real.rpow_add_one (pos _ mem).ne']
      exact mul_le_mul_of_nonneg_right H (pos _ mem).le
    rw [show m^p*L*y=(L*m^(p-1))*(m*y) by rw [show m^p=m^(p-1)*m by rw [←Real.rpow_add_one m0.ne',show p-1+1=p by ring]];ring,rem,Finset.mul_sum]
    exact Finset.sum_le_sum each
  have T:=dominant_step J (dir p l E) Prod.fst hp p1 m0 y0 (add_nonneg μ0 (sq_nonneg _))
    (dir p l E u) (actual_direction pp p1 kp E u m0 (lim _ hu).1 (unit _ (inside _ hu))).1
    (fun j hj=>(pos j (Finset.mem_erase.mp hj).2).le)
    (fun j hj=>actual_inner pp p1 kp μ0 E u j m0 (pos _ (Finset.mem_erase.mp hj).2) (lim _ hu).1
      (lim _ (Finset.mem_erase.mp hj).2).1 (unit _ (inside _ hu)) (unit _ (inside _ (Finset.mem_erase.mp hj).2))
      (coh _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm))
    massbound small tiny' (by rwa [rem])
  rw [←Finset.add_sum_erase I _ hu,←W,←rem]
  simpa only [mul_add,mul_one] using T
end GS.Multiscale

end
end

/-! ## Gilbert.PhysicalLightParts -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
def keep {k:ℕ} (I:Finset (ℝ×(Fin k×Bool))) (g:ℝ→Prop) [DecidablePred g] :=
  I.filter (fun i=>g i.1)
theorem row_keep {k:ℕ}(I:Finset (ℝ×(Fin k×Bool)))(g:ℝ→Prop)[DecidablePred g] (r:ℝ) :
    row (keep I g) r=if g r then row I r else ∅ := by
  classical
  by_cases h:g r <;> ext j <;> simp [row,keep,h]
theorem occupancy_keep {k:ℕ}(I:Finset (ℝ×(Fin k×Bool)))(g:ℝ→Prop)[DecidablePred g] (r:ℝ) :
    occupancy (keep I g) r = if g r then occupancy I r else 0 := by
  unfold occupancy;rw [row_keep];split_ifs <;>simp
theorem low_mass_powers {k n:ℕ}{x p s₀ W:ℝ} (pp:0<p) (xp:0<x) (Wp:0<W) (sp:0≤ s₀)
    (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x)
    (budget:∀ i∈I,i.1≤W) :
    ∑ i∈keep I (fun r=>((row I r).card:ℝ)<s₀),i.1^p≤ s₀*W^p/(1-(1/2:ℝ)^p) := by
  classical
  let g:=fun r=>((row I r).card:ℝ)<s₀
  have F (r:ℝ)(_hr:r∈ladder n x): ((row I r).card:ℝ)=0 ∨ r≤W := by
    by_cases h:(row I r).Nonempty
    · obtain ⟨j,hj⟩:=h; exact Or.inr (budget (r,j) (Finset.mem_filter.mp hj).2)
    · exact Or.inl (by rw [Finset.not_nonempty_iff_eq_empty.mp h];simp)
  have lh:=low_level_count pp xp Wp sp n (fun r=>(row I r).card) F
  rw [map_sum_finset _ (ladder_nodup _ xp)] at lh
  rw [sum_rows (ladder n x).toFinset (keep I g) (fun i hi=>List.mem_toFinset.mpr (inside _ (Finset.mem_filter.mp hi).1)) (fun i=>i.1^p)]
  apply le_trans (le_of_eq ?_) lh
  apply Finset.sum_congr rfl; intro r hr
  rw [row_keep];by_cases h:g r <;> simp [h,g,Finset.sum_const,nsmul_eq_mul,mul_comm] at *

def ax {k:ℕ} (p l:ℝ)(I:Finset (ℝ×(Fin k×Bool))) : ℝ :=
  ∑ i∈I,i.1^p*(coeff p l i.1*(2*(k:ℝ))^(p-1))
def trn {q k:ℕ} (p l:ℝ) (E:ℝ→Fin k→Space q) (I:Finset (ℝ×(Fin k×Bool))) : Space q :=
  ∑ i∈I,(i.1^p*scale (k:=k) p l i.1) • anti (E i.1) i.2
theorem actual_parts {q k:ℕ} (p l:ℝ) (E:ℝ→Fin k→Space q) (I:Finset (ℝ×(Fin k×Bool))) :
    ∑ i∈I,i.1^p • dir p l E i=cat (ax p l I) (trn p l E I) := by
  simp only [ax,trn,dir,latitude,cat_smul,cat_sum,smul_smul];rfl
theorem parts_eq {q k n:ℕ} {p x:ℝ} (k0:0<k) (pp:0<p) (xp:0<x)
    (E:ℝ→Fin k→Space q) (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x) :
    let l:=floorScale n x
    ax p l I=(2*(k:ℝ))^p*axial p (occupancy I) (ladder n x) ∧
    trn p l E I=(∑ r∈(ladder n x).toFinset,(r^p*scale (k:=k) p l r) • ∑ j∈row I r,anti (E r) j) := by
  have both:=(actual_parts p (floorScale n x) E I).symm.trans (actual_components k0 xp pp E I inside)
  constructor
  · exact congrArg (fun v:Space (q+1)=>v 0) both
  · ext j;exact congrArg (fun v:Space (q+1)=>v j.succ) both

theorem sparse_axial {k n:ℕ} {p x T:ℝ} (kp:0<k) (hp:0<p) (p1:p≤1) (xp:0<x)
    (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x)
    (powers:(∑ i∈I,i.1^p)≤T) :
    ax p (floorScale n x) I ≤ (2*(k:ℝ))^(p-1)*T := by
  let b:=(2*(k:ℝ))^(p-1)
  have b0:0≤b := by dsimp only [b];positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left powers b0)
  rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i hi
  have mpos:=positive_levels _ (ladder_admissible n x xp).1 _ (inside _ hi)
  have h:=coeff_bounds hp p1 mpos (ladder_range xp (inside _ hi)).1
  have W:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.2 b0) (Real.rpow_nonneg mpos.le p)
  simpa only [one_mul,mul_comm b (i.1^p)] using W

theorem split_parts {q k:ℕ}(p l:ℝ)(E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool)))
    (g:ℝ→Prop)[DecidablePred g] :
    ax p l I = ax p l (keep I g)+ax p l (keep I (fun r=>¬g r)) ∧
    trn p l E I = trn p l E (keep I g)+trn p l E (keep I (fun r=>¬g r)) := by
  constructor <;> apply Eq.symm <;> apply Finset.sum_filter_add_sum_filter_not
end GS.Multiscale

end
end

/-! ## Gilbert.CrowdedLevels -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
theorem crowded_levels {k q n:ℕ} {p x s₀ η:ℝ} (hp:1/2<p) (p1:p<1) (k0:0<k) (xp:0<x)
    (E:ℝ→Fin k→Space q) (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x)
    (light:∀ r∈ladder n x,occupancy I r≤1/2)
    (recv:Receiver p x (2*k) q 4 η s₀ n)
    (wbound:∀ r∈ladder n x,rowNorm E I r≤4*(Real.sqrt (count I r)+count I r*Real.sqrt (1+Real.log ((2*k)/count I r))/Real.sqrt q)) :
    let J:=keep I (fun r=>s₀≤((row I r).card:ℝ))
    let W:=∑ i∈J,i.1
    ax p (floorScale n x) J≤(2:ℝ)^(p-1)*W^p ∧ ‖trn p (floorScale n x) E J‖≤η*W^p := by
  classical
  let h:=fun r=>s₀≤((row I r).card:ℝ)
  let J:=keep I h
  let W:=∑ i∈J,i.1
  let K:=2*(k:ℝ)
  have Kp:0<K := by dsimp only [K];positivity
  have pp:0<p:=by linarith
  have insideJ i (hi:i∈J):i.1∈ladder n x := inside i (Finset.mem_filter.mp hi).1
  have φ (r:ℝ)(hr:r∈ladder n x):occupancy J r∈Set.Icc (0:ℝ) (1/2) := by
    change occupancy (keep I h) r∈_;rw [occupancy_keep];split_ifs;exact ⟨(occupancy_range k0 _ _).1,light _ hr⟩;norm_num
  have F0:0≤ selected (occupancy J) (ladder n x) := (selected_bounds _ _ (ladder_admissible n x xp).1 (fun r _=>occupancy_range k0 _ _)).1
  have Wf:W=K*selected (occupancy J) (ladder n x) := row_mass k0 xp J insideJ
  have W0:0≤W := Wf.symm ▸ mul_nonneg Kp.le F0
  have parts:=parts_eq k0 pp xp E J insideJ
  refine ⟨?_,?_⟩
  · change ax p (floorScale n x) J≤(2:ℝ)^(p-1)*W^p
    rw [parts.1,Wf,Real.mul_rpow Kp.le F0,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (light_axial pp p1 _ (ladder_admissible n x xp).1 _ φ) (Real.rpow_nonneg Kp.le _)
  · let c:=fun r=>((row I r).card:ℝ)
    have cr (r:ℝ):c r∈Set.Icc (0:ℝ) K := by
      refine ⟨Nat.cast_nonneg _,?_⟩
      rw [show c r=K*occupancy I r from row_card_eq k0 I r]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (occupancy_range k0 I r).2 Kp.le
    have ss (r:ℝ):count I r≤c r := by dsimp only [count,c];exact_mod_cast (le_trans (mask_card (row I r)) (min_le_left _ _))
    have loc r (hr:r∈ladder n x) (hh:h r):r*c r≤W := by
      rw [Wf,show c r=K*occupancy I r from row_card_eq k0 I r,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ Kp.le
      have t:=individual_budget xp (occupancy J) (fun a _=>(occupancy_range k0 _ _).1) hr
      have eq:occupancy J r=occupancy I r:=by rw [show J=keep I h from rfl,occupancy_keep,if_pos hh]
      rwa [eq] at t
    have cap r (hr:r∈ladder n x) : rowNorm E I r≤4*(Real.sqrt (c r)+c r*Real.sqrt (1+Real.log (K/c r))/Real.sqrt q) := by
      apply (wbound r hr).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num : 0≤(4:ℝ))
      exact add_le_add (Real.sqrt_le_sqrt (ss _)) (div_le_div_of_nonneg_right (monotone_entropy_envelope (Nat.cast_nonneg _) (ss _) (cr _).2) (Real.sqrt_nonneg _))
    have res:=receive_mask pp xp Kp W0 recv h c (rowNorm E I) (fun r _ _=>cr r) (fun _ _ t=>t) loc (fun r hr _=>cap r hr)
    rw [map_sum_finset _ (ladder_nodup _ xp)] at res
    change ‖trn p (floorScale n x) E J‖≤η*W^p
    rw [parts.2]
    apply (norm_sum_le _ _).trans ((Finset.sum_le_sum _).trans res)
    intro r hr;have mem:=List.mem_toFinset.mp hr
    have range:=scale_in_unit (k:=k) pp p1 k0 (positive_levels _ (ladder_admissible _ _ xp).1 _ mem) (ladder_range xp mem).1
    have rp:=Real.rpow_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 _ mem).le p
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg rp range.1),mul_assoc,show J=keep I h from rfl,row_keep]
    split_ifs with yes
    · exact mul_le_mul_of_nonneg_left (by simpa [rowNorm] using mul_le_mul_of_nonneg_right range.2 (norm_nonneg (∑ j∈row I r,anti (E r) j))) rp
    · simp
end GS.Multiscale

end
end
