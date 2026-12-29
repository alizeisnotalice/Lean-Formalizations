module
public import R532.OS29.BranchLengthGain
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace R532.OS29
open Set Filter Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def roundedLeft (m:ℕ)(a:ℝ):ℕ:=⌈(m:ℝ)*a⌉₊
def roundedRight (m:ℕ)(b:ℝ):ℕ:=⌊(m:ℝ)*b⌋₊

theorem rounded_left_bounds {m:ℕ}{x:ℝ}(hm:0<m)(hx:0≤x):
    x≤(roundedLeft m x:ℝ)/m ∧ (roundedLeft m x:ℝ)/m≤x+1/m:=by
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  constructor
  · apply (le_div_iff₀ hm').2; simpa [roundedLeft,mul_comm] using Nat.le_ceil (m*x)
  · apply (div_le_iff₀ hm').2
    have hh:=Nat.ceil_lt_add_one (show 0≤(m:ℝ)*x by positivity)
    change (roundedLeft m x:ℝ)<(m:ℝ)*x+1 at hh
    calc
      _ ≤ _:=hh.le
      _ = _:=by field_simp [hm'.ne']

theorem rounded_right_bounds {m:ℕ}{x:ℝ}(hm:0<m)(hx:0≤x):
    x-1/m≤(roundedRight m x:ℝ)/m ∧ (roundedRight m x:ℝ)/m≤x:=by
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  constructor
  · apply (le_div_iff₀ hm').2
    have hh:=Nat.lt_floor_add_one ((m:ℝ)*x)
    change (m:ℝ)*x<(roundedRight m x:ℝ)+1 at hh
    calc
      _ = (m:ℝ)*x-1:=by field_simp [hm'.ne']
      _ ≤ _:=by nlinarith
  · apply (div_le_iff₀ hm').2
    simpa [roundedRight,mul_comm] using Nat.floor_le (show 0≤(m:ℝ)*x by positivity)

structure RoundedBranch (f:ℝ→ℝ)(s ε:ℝ)(m:ℕ) where
  size : ℕ
  a : Fin size→ℕ
  b : Fin size→ℕ
  u : Fin size→ℝ
  good : Fin size→Bool
  bounds : ∀i,a i<b i∧b i≤m
  slopes : ∀i,u i∈Icc s 2
  affine : ∀i,good i=true→branchAffine f ((a i:ℝ)/m) ((b i:ℝ)/m) (u i) ε
  normal : ∀i,good i=false→u i=s∧branchNormal f ((a i:ℝ)/m) ((b i:ℝ)/m) s ε
  disjoint : ∀i j,i≠j→b i≤a j∨b j≤a i

theorem actual_round_branch {f:ℝ→ℝ}{s ε τ:ℝ}{m:ℕ}
    (hf:LipschitzWith 2 f)(hs:0≤s)(hs2:s≤2)(hε:0<ε)(hτ:0<τ)(hτ1:τ≤1)
    (hm:0<m)(hmτ:4/(m:ℝ)≤τ)(hmε:32/(m:ℝ)≤ε*τ)
    (D:BranchDecomposition f s (ε/4))(hD:∀i,τ≤D.b i-D.a i):
    ∃R:RoundedBranch f s ε m,
      R.size=D.size ∧ (∀i,τ/2≤((R.b i:ℝ)-R.a i)/m)∧
      (∑i,(((R.b i:ℝ)-R.a i)/m))≥1-ε/4-2/(m*τ)∧
      ∀t:ℝ, (∑i∈Finset.univ.filter (fun i=>D.good i=true∧t≤D.u i),(D.b i-D.a i))
        -2/(m*τ)≤ ∑i∈Finset.univ.filter (fun i=>R.good i=true∧t≤R.u i),(((R.b i:ℝ)-R.a i)/m):=by
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  let a:=fun i=>roundedLeft m (D.a i)
  let b:=fun i=>roundedRight m (D.b i)
  let a' :=fun i=>(a i:ℝ)/m
  let b' :=fun i=>(b i:ℝ)/m
  have ha:∀i,D.a i≤a' i∧a' i≤D.a i+1/m:=fun i=>rounded_left_bounds hm (D.bounds i).1
  have hb:∀i,D.b i-1/m≤b' i∧b' i≤D.b i:=fun i=>rounded_right_bounds hm ((D.bounds i).1.trans (D.bounds i).2.1.le)
  have hlen:∀i,D.b i-D.a i-2/m≤b' i-a' i:=fun i=>by
    have h1:=(ha i).2; have h2:=(hb i).1
    simp only [div_eq_mul_inv,one_mul] at h1 h2 ⊢
    linarith
  have hhalf:∀i,(D.b i-D.a i)/2≤b' i-a' i:=fun i=>by
    have h1:=hlen i; have h2:=hD i
    simp only [div_eq_mul_inv] at hmτ h1 ⊢
    linarith
  have hmin:∀i,τ/2≤b' i-a' i:=fun i=>by nlinarith [hhalf i,hD i]
  have hpos:∀i,a' i<b' i:=fun i=>by nlinarith [hmin i]
  have hNat:∀i,a i<b i∧b i≤m:=by
    intro i
    have h1:(a i:ℝ)<b i:=(div_lt_div_iff_of_pos_right hm').mp (hpos i)
    have h2:(b i:ℝ)≤m:=by
      have hh: b' i≤1:=(hb i).2.trans (D.bounds i).2.2
      have h:=(div_le_iff₀ hm').mp hh
      simpa using h
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hLip:∀x y:ℝ,|f x-f y|≤2*|x-y|:=by intro x y; simpa [Real.dist_eq] using hf.dist_le_mul x y
  have hEa:∀i,|f (a' i)-f (D.a i)|≤2/m:=by
    intro i; have h:|a' i-D.a i|≤1/m:=by rw [abs_of_nonneg (sub_nonneg.mpr (ha i).1)]; nlinarith [(ha i).2]
    exact (hLip _ _).trans (by simp only [div_eq_mul_inv,one_mul] at h ⊢; linarith)
  have hEb:∀i,|f (b' i)-f (D.b i)|≤2/m:=by
    intro i; have h:|b' i-D.b i|≤1/m:=by rw [abs_of_nonpos (sub_nonpos.mpr (hb i).2)]; nlinarith [(hb i).1]
    exact (hLip _ _).trans (by simp only [div_eq_mul_inv,one_mul] at h ⊢; linarith)
  have hScale:∀i,ε/4*(D.b i-D.a i)+8/m≤ε*(b' i-a' i):=by
    intro i
    have h1:=mul_le_mul_of_nonneg_left (hhalf i) hε.le
    have h2:=mul_le_mul_of_nonneg_left (hD i) hε.le
    simp only [div_eq_mul_inv] at hmε h1 h2 ⊢
    nlinarith
  have haff:∀i,D.good i=true→branchAffine f (a' i) (b' i) (D.u i) ε:=by
    intro i hi x hx
    have hx':x∈Icc (D.a i) (D.b i):=⟨(ha i).1.trans hx.1,hx.2.trans (hb i).2⟩
    have h1:=abs_le.mp (D.affine i hi x hx')
    have h2:=abs_le.mp (hEa i)
    have h3:0≤D.u i*(a' i-D.a i):=mul_nonneg (hs.trans (D.slopes i).1) (sub_nonneg.mpr (ha i).1)
    have h4:D.u i*(a' i-D.a i)≤2/m:=by
      calc
        _ ≤ 2*(a' i-D.a i):=mul_le_mul_of_nonneg_right (D.slopes i).2 (sub_nonneg.mpr (ha i).1)
        _ ≤ _:=by have hh:=(ha i).2; simp only [div_eq_mul_inv,one_mul] at hh ⊢; linarith
    have h5:=hScale i
    simp only [div_eq_mul_inv] at h1 h2 h4 h5 ⊢
    exact abs_le.mpr ⟨by nlinarith [h1.1,h1.2,h2.1,h2.2],by nlinarith [h1.1,h1.2,h2.1,h2.2]⟩
  have hnorm:∀i,D.good i=false→D.u i=s∧branchNormal f (a' i) (b' i) s ε:=by
    intro i hi
    obtain ⟨hu,hN,hB⟩:=D.normal i hi
    have h2:=abs_le.mp (hEa i)
    have h3:0≤s*(a' i-D.a i):=mul_nonneg hs (sub_nonneg.mpr (ha i).1)
    have h4:s*(a' i-D.a i)≤2/m:=by
      calc
        _ ≤ 2*(a' i-D.a i):=mul_le_mul_of_nonneg_right hs2 (sub_nonneg.mpr (ha i).1)
        _ ≤ _:=by have hh:=(ha i).2; simp only [div_eq_mul_inv,one_mul] at hh ⊢; linarith
    have h5:s*(D.b i-b' i)≤2/m:=by
      calc
        _ ≤ 2*(D.b i-b' i):=mul_le_mul_of_nonneg_right hs2 (sub_nonneg.mpr (hb i).2)
        _ ≤ _:=by have hh:=(hb i).1; simp only [div_eq_mul_inv,one_mul] at hh ⊢; linarith
    have h6:0≤s*(D.b i-b' i):=mul_nonneg hs (sub_nonneg.mpr (hb i).2)
    refine ⟨hu,?_,?_⟩
    · intro x hx
      have hh:=hN x ⟨(ha i).1.trans hx.1,hx.2.trans (hb i).2⟩
      have hS:=hScale i
      simp only [div_eq_mul_inv] at h2 h4 hS ⊢
      nlinarith [h2.1,h2.2]
    · have h1:=abs_le.mp hB
      have h7:=abs_le.mp (hEb i)
      have hS:=hScale i
      simp only [div_eq_mul_inv] at h1 h2 h4 h5 h7 hS ⊢
      exact abs_le.mpr ⟨by nlinarith [h1.1,h1.2,h2.1,h2.2,h7.1,h7.2],by nlinarith [h1.1,h1.2,h2.1,h2.2,h7.1,h7.2]⟩
  have hdisj:∀i j,i≠j→b i≤a j∨b j≤a i:=by
    intro i j hij
    rcases disjoint_open_intervals (D.bounds i).2.1 (D.bounds j).2.1 (D.disjoint hij) with h|h
    · left
      have hh:b' i≤a' j:=(hb i).2.trans (h.trans (ha j).1)
      have h':(b i:ℝ)≤a j:=(div_le_div_iff_of_pos_right hm').mp hh
      exact_mod_cast h'
    · right
      have hh:b' j≤a' i:=(hb j).2.trans (h.trans (ha i).1)
      have h':(b j:ℝ)≤a i:=(div_le_div_iff_of_pos_right hm').mp hh
      exact_mod_cast h'
  let R:RoundedBranch f s ε m:=⟨D.size,a,b,D.u,D.good,hNat,D.slopes,haff,hnorm,hdisj⟩
  have hsum:∀S:Finset (Fin D.size),
    (∑i∈S,(D.b i-D.a i))-2/(m*τ)≤∑i∈S,(((b i:ℝ)-a i)/m):=by
    intro S
    have h:(∑i∈S,(D.b i-D.a i-2/m))≤∑i∈S,(((b i:ℝ)-a i)/m):=by
      apply Finset.sum_le_sum
      intro i hi
      rw [←div_sub_div_same]
      exact hlen i
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
    have hcard:S.card≤D.size:=by simpa using Finset.card_le_univ S
    have hSize:(S.card:ℝ)≤1/τ:=(by exact_mod_cast hcard : (S.card:ℝ)≤D.size).trans (D.size_le hτ hD)
    have hh:=mul_le_mul_of_nonneg_right hSize (show 0≤2/(m:ℝ) by positivity)
    have he:(1/τ)*(2/(m:ℝ))=2/(m*τ):=by ring
    rw [he] at hh
    nlinarith
  refine ⟨R,rfl,?_,?_,?_⟩
  · intro i; change τ/2≤((b i:ℝ)-a i)/m; rw [←div_sub_div_same]; exact hmin i
  · nlinarith [hsum Finset.univ,D.total]
  · intro t; exact hsum _

end
end R532.OS29
