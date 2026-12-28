module
public import Mathlib
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

variable {G:Type*} [Fintype G] [AddCommGroup G]

def meanR {I:Type*} [Fintype I] (f:I→ℝ) : ℝ := 𝔼 i,f i

theorem meanR_const {I:Type*} [Fintype I] [Nonempty I] (a:ℝ) :
    meanR (fun _:I=>a)=a := Fintype.expect_const a

theorem meanR_mono {I:Type*} [Fintype I] {f g:I→ℝ} (h:∀i,f i ≤ g i) :
    meanR f ≤ meanR g := Finset.expect_le_expect fun i _=>h i

theorem meanR_equiv {I J:Type*} [Fintype I] [Fintype J] (e:I≃J) (f:J→ℝ) :
    meanR (fun i=>f (e i))=meanR f := Fintype.expect_equiv e _ _ (fun _=>rfl)

theorem meanR_comm {I J:Type*} [Fintype I] [Fintype J] (f:I→J→ℝ) :
    meanR (fun i=>meanR (f i))=meanR (fun j=>meanR (fun i=>f i j)) :=
  Finset.expect_comm _ _ f

theorem meanR_mul {I:Type*} [Fintype I] (f:I→ℝ) (c:ℝ) :
    meanR (fun i=>f i*c)=meanR f*c := (Finset.expect_mul _ _ _).symm

theorem meanR_mul_left {I:Type*} [Fintype I] (f:I→ℝ) (c:ℝ) :
    meanR (fun i=>c*f i)=c*meanR f := (Finset.mul_expect _ _ _).symm

theorem meanR_mul_mean {I J:Type*} [Fintype I] [Fintype J] (f:I→ℝ) (g:J→ℝ) :
    meanR f*meanR g=meanR (fun i=>meanR (fun j=>f i*g j)) :=
    Fintype.expect_mul_expect f g

theorem meanR_sq {I:Type*} [Fintype I] [Nonempty I] (f:I→ℝ) :
    (meanR f)^2 ≤ meanR (fun i=>(f i)^2) := by
  simpa [meanR,Fintype.expect_const] using
    (Finset.expect_mul_sq_le_sq_mul_sq (univ:Finset I) (fun _=>1: I→ℝ) f)

theorem meanR_pow_two {I:Type*} [Fintype I] [Nonempty I] (m:ℕ) (f:I→ℝ) :
    meanR f^(2^m) ≤ meanR (fun i=>f i^(2^m)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have h := pow_le_pow_left₀ (sq_nonneg (meanR f)) (meanR_sq f) (2^m)
    rw [←pow_mul] at h
    have h2 : 2^ (m+1) = 2*2^m := by rw [pow_succ,mul_comm]
    rw [h2]
    exact h.trans (by simpa only [pow_mul] using ih (fun i=>f i^2))

abbrev LinearFactor (G:Type*) := ℤ×(G→ℝ)

def linearFactors (L:List (LinearFactor G)) (x s:G) : ℝ :=
    (L.map fun f=>f.2 (x+f.1 • s)).prod

def linearCorrelation (D:G→ℝ) (L:List (LinearFactor G)) : ℝ :=
  meanR fun x:G=>meanR fun s:G=>D s*linearFactors L x s

def differWeight (D:G→ℝ) (h:G) : G→ℝ := fun s=>D s*D (s+h)

def differFactors (L:List (LinearFactor G)) (j:ℤ) (h:G) : List (LinearFactor G) :=
    L.map fun f=>(f.1,fun z=>f.2 z*f.2 (z+(f.1-j) • h))

def cubeEnergy (D:G→ℝ) : ℕ→ℝ
  | 0 => meanR D
  | n+1 => meanR (fun h:G=>cubeEnergy (differWeight D h) n)

theorem linearFactors_diff (L:List (LinearFactor G)) (j:ℤ) (x s h:G) :
    linearFactors L x s*linearFactors L (x-j • h) (s+h)=
      linearFactors (differFactors L j h) x s := by
  induction L with
  | nil => simp [linearFactors,differFactors]
  | cons f L ih =>
    simp only [linearFactors,List.map_cons,List.prod_cons,differFactors] at ih ⊢
    have he : x-j • h+f.1 • (s+h)=x+f.1 • s+(f.1-j) • h := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    change (f.2 (x+f.1 • s)*linearFactors L x s) *
      (f.2 (x+f.1 • s+(f.1-j) • h)*linearFactors L (x-j • h) (s+h)) =
        f.2 (x+f.1 • s)*f.2 (x+f.1 • s+(f.1-j) • h)*linearFactors (differFactors L j h) x s
    change linearFactors L x s*linearFactors L (x-j • h) (s+h)=linearFactors (differFactors L j h) x s at ih
    rw [←ih]
    ring

theorem linearFactors_cons (f:LinearFactor G) (L:List (LinearFactor G)) (x s:G) :
    linearFactors (f::L) x s=f.2 (x+f.1 • s)*linearFactors L x s := by simp [linearFactors]

theorem linearCorrelation_shear (D:G→ℝ) (j:ℤ) (f:G→ℝ) (L:List (LinearFactor G)) :
    linearCorrelation D ((j,f)::L)=
      meanR (fun z:G=>f z*meanR (fun s:G=>D s*linearFactors L (z-j • s) s)) := by
  unfold linearCorrelation
  rw [meanR_comm]
  trans meanR (fun s:G=>meanR (fun z:G=>D s*(f z*linearFactors L (z-j • s) s)))
  · congr 1; funext s
    exact Fintype.expect_equiv (Equiv.addRight (j • s)) _ _ fun x=>by
      rw [linearFactors_cons]; simp
  · rw [meanR_comm]
    congr 1; funext z
    rw [←meanR_mul_left]
    congr 1; funext s; ring

theorem square_mean_shift (K:G→ℝ) :
    (meanR K)^2=meanR (fun s:G=>meanR (fun h:G=>K s*K (s+h))) := by
  rw [pow_two,meanR_mul_mean]
  congr 1; funext s
  exact Fintype.expect_equiv (Equiv.addLeft (-s)) _ _ (fun t=>by simp [add_assoc])

theorem linearCorrelation_CS (D:G→ℝ) (j:ℤ) (f:G→ℝ) (L:List (LinearFactor G))
    (hf:∀z,|f z| ≤ 1) :
    linearCorrelation D ((j,f)::L)^2 ≤ meanR (fun h:G=>linearCorrelation (differWeight D h) (differFactors L j h)) := by
  rw [linearCorrelation_shear]
  let K : G→G→ℝ := fun z s=>D s*linearFactors L (z-j • s) s
  let H : G→ℝ := fun z=>meanR (K z)
  have hc : (meanR fun z=>f z*H z)^2 ≤ meanR (fun z=>H z^2) := by
    have h := Finset.expect_mul_sq_le_sq_mul_sq (univ:Finset G) f H
    change (meanR fun z=>f z*H z)^2 ≤ (meanR fun z=>f z^2)*meanR (fun z=>H z^2) at h
    have he : meanR (fun z=>f z^2) ≤ 1 := by
      rw [←meanR_const (I:=G) 1]
      exact meanR_mono fun z=>by nlinarith [abs_le.mp (hf z)]
    have hn : 0 ≤ meanR (fun z=>H z^2) := Finset.expect_nonneg fun z _=>sq_nonneg _
    exact h.trans (by nlinarith)
  apply hc.trans_eq
  change meanR (fun z=> (meanR (K z))^2)=_
  simp_rw [square_mean_shift]
  rw [meanR_comm]
  -- z,s,h coordinates are independent; translate z back to x+j*s.
  trans meanR (fun s:G=>meanR (fun h:G=>meanR (fun z:G=>K z s*K z (s+h))))
  · congr 1; funext s; exact meanR_comm _
  rw [meanR_comm]
  congr 1; funext h
  unfold linearCorrelation
  conv_rhs => rw [meanR_comm]
  congr 1; funext s
  exact Fintype.expect_equiv (Equiv.addRight (-(j • s))) _ _ (fun z=>by
    dsimp [K]
    have he : z+ -(j • s)-j • h = z-j • (s+h) := by rw [smul_add]; abel
    have h1 : z+ -(j • s)=z-j • s := by abel
    change (D s*linearFactors L (z-j • s) s)*(D (s+h)*linearFactors L (z-j • (s+h)) (s+h)) = _
    rw [show z-j • (s+h)=(z-j • s)-j • h by rw [smul_add]; abel]
    unfold differWeight
    rw [h1,←linearFactors_diff]
    ring)

theorem linearCorrelation_cube (D:G→ℝ) (L:List (LinearFactor G))
    (hL:∀ f∈L,∀z,|f.2 z| ≤ 1) :
    linearCorrelation D L^(2^L.length) ≤ cubeEnergy D L.length := by
  have claim : ∀ n (D:G→ℝ) (L:List (LinearFactor G)),L.length=n →
      (∀ f∈L,∀z,|f.2 z|≤1) → linearCorrelation D L^(2^n)≤cubeEnergy D n := by
    intro n
    induction n with
    | zero =>
      intro D L hlen hBound
      have hnil : L=[] := List.length_eq_zero_iff.mp hlen
      subst L
      simp [linearCorrelation,linearFactors,cubeEnergy,meanR_const,meanR_comm (fun (_:G) (s:G)=>D s)]
    | succ n ih =>
      intro D L hlen hBound
      cases L with
      | nil => simp at hlen
      | cons f L =>
        have h1 := linearCorrelation_CS D f.1 f.2 L (hBound f (List.mem_cons_self ..))
        have hp := pow_le_pow_left₀ (sq_nonneg _) h1 (2^n)
        rw [←pow_mul] at hp
        simp only [cubeEnergy]
        rw [show 2^(n+1)=2*2^n by rw [pow_succ,mul_comm]]
        refine hp.trans ((meanR_pow_two _ _).trans (meanR_mono fun h=>?_))
        have hD : ∀ g∈differFactors L f.1 h,∀z,|g.2 z|≤1 := by
          intro g hg z
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
          simp only [abs_mul]
          exact mul_le_one₀ (hBound a (List.mem_cons_of_mem _ ha) _) (abs_nonneg _) (hBound a (List.mem_cons_of_mem _ ha) _)
        exact ih (differWeight D h) (differFactors L f.1 h) (by simp [differFactors]; simp at hlen; exact hlen) hD
  exact claim _ _ _ rfl hL

end PTZ.R564R566
