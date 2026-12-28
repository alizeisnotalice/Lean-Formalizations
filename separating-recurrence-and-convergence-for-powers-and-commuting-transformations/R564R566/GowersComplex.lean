module
public import R564R566.GowersReal
@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset Complex
namespace PTZ.R564R566
variable {G:Type*} [Fintype G] [AddCommGroup G]

def meanC {I:Type*} [Fintype I] (f:I→ℂ) : ℂ := 𝔼 i,f i

theorem meanC_comm {I J:Type*} [Fintype I] [Fintype J] (f:I→J→ℂ) :
    meanC (fun i=>meanC (f i))=meanC (fun j=>meanC (fun i=>f i j)) :=
  Finset.expect_comm _ _ f

theorem meanC_mul_left {I:Type*} [Fintype I] (f:I→ℂ) (c:ℂ) :
    meanC (fun i=>c*f i)=c*meanC f := (Finset.mul_expect _ _ _).symm

theorem meanC_re {I:Type*} [Fintype I] (f:I→ℂ) :
    (meanC f).re=meanR (fun i=>(f i).re) := Complex.re_expect _ _

theorem meanC_ofReal {I:Type*} [Fintype I] (f:I→ℝ) :
    meanC (fun i=>(f i:ℂ))=(meanR f:ℂ) := (Complex.ofReal_expect _ _).symm

theorem meanC_conj {I:Type*} [Fintype I] (f:I→ℂ) :
    conj (meanC f)=meanC (fun i=>conj (f i)) := by
  change star (meanC f)=meanC (fun i=>star (f i))
  simp [meanC,Finset.expect,star_smul,star_sum]

theorem meanC_norm_le {I:Type*} [Fintype I] (f:I→ℂ) :
    ‖meanC f‖ ≤ meanR (fun i=>‖f i‖) := RCLike.norm_expect_le (K:=ℂ)

abbrev CLinearFactor (G:Type*) := ℤ×(G→ℂ)

def cLinearFactors (L:List (CLinearFactor G)) (x s:G) : ℂ :=
    (L.map fun f=>f.2 (x+f.1 • s)).prod

def cLinearCorrelation (D:G→ℝ) (L:List (CLinearFactor G)) : ℂ :=
  meanC fun x:G=>meanC fun s:G=>(D s:ℂ)*cLinearFactors L x s

def cDifferFactors (L:List (CLinearFactor G)) (j:ℤ) (h:G) : List (CLinearFactor G) :=
    L.map fun f=>(f.1,fun z=>f.2 z*conj (f.2 (z+(f.1-j) • h)))

theorem cLinearFactors_diff (L:List (CLinearFactor G)) (j:ℤ) (x s h:G) :
    cLinearFactors L x s*conj (cLinearFactors L (x-j • h) (s+h)) =
      cLinearFactors (cDifferFactors L j h) x s := by
  induction L with
  | nil => simp [cLinearFactors,cDifferFactors]
  | cons f L ih =>
    simp only [cLinearFactors,List.map_cons,List.prod_cons,cDifferFactors,map_mul] at ih ⊢
    have he : x-j • h+f.1 • (s+h)=x+f.1 • s+(f.1-j) • h := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    change (f.2 (x+f.1 • s)*cLinearFactors L x s) *
      (conj (f.2 (x+f.1 • s+(f.1-j) • h))*conj (cLinearFactors L (x-j • h) (s+h))) = 
        f.2 (x+f.1 • s)*conj (f.2 (x+f.1 • s+(f.1-j) • h))*cLinearFactors (cDifferFactors L j h) x s
    change cLinearFactors L x s * conj (cLinearFactors L (x-j • h) (s+h)) =
      cLinearFactors (cDifferFactors L j h) x s at ih
    rw [←ih]; ring

theorem cLinearFactors_cons (f:CLinearFactor G) (L:List (CLinearFactor G)) (x s:G) :
    cLinearFactors (f::L) x s=f.2 (x+f.1 • s)*cLinearFactors L x s := by simp [cLinearFactors]

theorem cLinearCorrelation_shear (D:G→ℝ) (j:ℤ) (f:G→ℂ) (L:List (CLinearFactor G)) :
    cLinearCorrelation D ((j,f)::L)=
      meanC (fun z:G=>f z*meanC (fun s:G=>(D s:ℂ)*cLinearFactors L (z-j • s) s)) := by
  unfold cLinearCorrelation
  rw [meanC_comm]
  trans meanC (fun s:G=>meanC (fun z:G=>(D s:ℂ)*(f z*cLinearFactors L (z-j • s) s)))
  · congr 1; funext s
    exact Fintype.expect_equiv (Equiv.addRight (j • s)) _ _ fun x=>by
      rw [cLinearFactors_cons]; simp
  · rw [meanC_comm]
    congr 1; funext z
    rw [←meanC_mul_left]
    congr 1; funext s; ring

theorem norm_meanC_square (K:G→ℂ) :
    ‖meanC K‖^2=meanR (fun s:G=>meanR (fun h:G=>(K s*conj (K (s+h))).re)) := by
  have h : ‖meanC K‖^2=((meanC K)*conj (meanC K)).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [h,meanC_conj]
  change ((𝔼 s,K s)*(𝔼 t,conj (K t))).re=_
  rw [Fintype.expect_mul_expect]
  change (meanC (fun s:G=>meanC (fun t:G=>K s*conj (K t)))).re=_
  simp_rw [meanC_re]
  congr 1; funext s
  exact Fintype.expect_equiv (Equiv.addLeft (-s)) _ _ (fun t=>by simp)

theorem cLinearCorrelation_CS (D:G→ℝ) (j:ℤ) (f:G→ℂ) (L:List (CLinearFactor G))
    (hf:∀z,‖f z‖ ≤ 1) :
    ‖cLinearCorrelation D ((j,f)::L)‖^2 ≤ meanR (fun h:G=>(cLinearCorrelation (differWeight D h) (cDifferFactors L j h)).re) := by
  rw [cLinearCorrelation_shear]
  let K : G→G→ℂ := fun z s=>(D s:ℂ)*cLinearFactors L (z-j • s) s
  let H : G→ℂ := fun z=>meanC (K z)
  have hc : ‖meanC (fun z=>f z*H z)‖^2 ≤ meanR (fun z=>‖H z‖^2) := by
    have h0 := meanC_norm_le (fun z=>f z*H z)
    have h1 : meanR (fun z=>‖f z*H z‖) ≤ meanR (fun z=>‖H z‖) := by
      apply meanR_mono; intro z
      calc
        ‖f z*H z‖ = ‖f z‖*‖H z‖ := norm_mul _ _
        _ ≤ ‖H z‖ := mul_le_of_le_one_left (norm_nonneg _) (hf z)
    exact (pow_le_pow_left₀ (norm_nonneg _) (h0.trans h1) 2).trans (meanR_sq _)
  apply hc.trans_eq
  change meanR (fun z=> ‖meanC (K z)‖^2)=_
  simp_rw [norm_meanC_square]
  rw [meanR_comm]
  trans meanR (fun s:G=>meanR (fun h:G=>meanR (fun z:G=>(K z s*conj (K z (s+h))).re)))
  · congr 1; funext s; exact meanR_comm _
  rw [meanR_comm]
  congr 1; funext h
  unfold cLinearCorrelation
  simp_rw [meanC_re]
  conv_rhs => rw [meanR_comm]
  congr 1; funext s
  exact Fintype.expect_equiv (Equiv.addRight (-(j • s))) _ _ (fun z=>by
    dsimp [K]
    have h1 : z+ -(j • s)=z-j • s := by abel
    change ((D s:ℂ)*cLinearFactors L (z-j • s) s *
      conj ((D (s+h):ℂ)*cLinearFactors L (z-j • (s+h)) (s+h))).re = _
    rw [show z-j • (s+h)=(z-j • s)-j • h by rw [smul_add]; abel]
    unfold differWeight
    rw [h1,←cLinearFactors_diff,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    congr 1
    ring)

theorem cLinearCorrelation_re_cube (D:G→ℝ) (L:List (CLinearFactor G))
    (hL:∀ f∈L,∀ z,‖f.2 z‖ ≤ 1) :
    ((cLinearCorrelation D L).re)^(2^L.length) ≤ cubeEnergy D L.length := by
  have claim : ∀ n (D:G→ℝ) (L:List (CLinearFactor G)),L.length=n →
      (∀ f∈L,∀z,‖f.2 z‖ ≤ 1) → ((cLinearCorrelation D L).re)^(2^n) ≤ cubeEnergy D n := by
    intro n
    induction n with
    | zero =>
      intro D L hlen hBound
      rw [List.length_eq_zero_iff.mp hlen]
      simp [cLinearCorrelation,cLinearFactors,cubeEnergy,meanC_re,meanR_const,meanR_comm (fun (_:G) (s:G)=>D s)]
    | succ n ih =>
      intro D L hlen hBound
      cases L with
      | nil => simp at hlen
      | cons f L =>
        have h := cLinearCorrelation_CS D f.1 f.2 L (hBound f (List.mem_cons_self ..))
        have h' := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (cLinearCorrelation D (f::L))) 2
        rw [sq_abs] at h'
        have hp := pow_le_pow_left₀ (sq_nonneg _) (h'.trans h) (2^n)
        rw [←pow_mul] at hp
        simp only [cubeEnergy]
        rw [show 2^(n+1)=2*2^n by rw [pow_succ,mul_comm]]
        refine hp.trans ((meanR_pow_two _ _).trans (meanR_mono fun h=>?_))
        have hD : ∀ g∈cDifferFactors L f.1 h,∀z,‖g.2 z‖ ≤ 1 := by
          intro g hg z
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
          simp only [norm_mul,norm_conj]
          exact mul_le_one₀ (hBound a (List.mem_cons_of_mem _ ha) _) (norm_nonneg _) (hBound a (List.mem_cons_of_mem _ ha) _)
        exact ih (differWeight D h) (cDifferFactors L f.1 h) (by simp [cDifferFactors]; simp at hlen; exact hlen) hD
  exact claim _ _ _ rfl hL

/-- Original complex Gowers inequality, with constant one and arbitrary
integer slopes in every finite additive group. No prime assumption. -/
theorem cLinearCorrelation_cube (D:G→ℝ) (L:List (CLinearFactor G)) (hn:L≠[])
    (hL:∀ f∈L,∀z,‖f.2 z‖ ≤ 1) :
    ‖cLinearCorrelation D L‖^(2^L.length) ≤ cubeEnergy D L.length := by
  cases L with
  | nil=>exact False.elim (hn rfl)
  | cons f L =>
    have h := cLinearCorrelation_CS D f.1 f.2 L (hL f (List.mem_cons_self ..))
    have hp := pow_le_pow_left₀ (sq_nonneg _) h (2^L.length)
    rw [←pow_mul] at hp
    simp only [List.length_cons,cubeEnergy]
    rw [show 2^(L.length+1)=2*2^L.length by rw [pow_succ,mul_comm]]
    refine hp.trans ((meanR_pow_two _ _).trans (meanR_mono fun h=>?_))
    have hD : ∀ g∈cDifferFactors L f.1 h,∀z,‖g.2 z‖ ≤ 1 := by
      intro g hg z
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      simp only [norm_mul,norm_conj]
      exact mul_le_one₀ (hL a (List.mem_cons_of_mem _ ha) _) (norm_nonneg _) (hL a (List.mem_cons_of_mem _ ha) _)
    simpa [cDifferFactors] using cLinearCorrelation_re_cube (differWeight D h) (cDifferFactors L f.1 h) hD

end PTZ.R564R566
