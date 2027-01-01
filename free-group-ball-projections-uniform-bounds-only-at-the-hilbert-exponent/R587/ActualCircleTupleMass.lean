module
public import R587.ActualCircleTupleSeries
@[expose] public section
noncomputable section
namespace R587

def circleTupleMass (δ:ℝ)(α:ℕ→ℝ)(a n:ℕ)(x:CircleTuple n):ℝ:=‖circleTupleCoefficient δ α a n x‖^2

theorem circleTupleMass_nonneg (δ:ℝ)(α:ℕ→ℝ)(a n:ℕ)(x:CircleTuple n):0≤circleTupleMass δ α a n x:=sq_nonneg _

theorem circleTupleMass_succ (δ:ℝ)(α:ℕ→ℝ)(a n:ℕ)(x:CircleTuple (n+1)):
    circleTupleMass δ α a (n+1) x=‖circleSignedCoeff δ (α a) x.1‖^2*circleTupleMass δ α (a+1) n x.2:=by
  rw [circleTupleMass,circleTupleCoefficient,norm_mul,mul_pow,circleTupleMass]

theorem hasSum_nonnegative_mul {I J:Type*}{f:I→ℝ}{g:J→ℝ}{a b:ℝ}
    (hf:HasSum f a)(hg:HasSum g b)(hf₀:∀i,0≤f i)(hg₀:∀j,0≤g j):
    HasSum (fun z:I×J=>f z.1*g z.2) (a*b):=by
  apply hf.mul hg
  apply summable_mul_of_summable_norm
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (hf₀ _)] using hf.summable
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (hg₀ _)] using hg.summable

theorem circleTupleMass_hasSum (δ:ℝ)(α:ℕ→ℝ)(hδ:0<δ)(hδ1:δ≤1):∀n a:ℕ,
    HasSum (circleTupleMass δ α a n) 1:=by
  intro n
  induction n with
  | zero=>intro a;change HasSum (fun _ :PUnit=>‖(1:ℂ)‖^2) 1;simpa using hasSum_fintype (fun _ :PUnit=>‖(1:ℂ)‖^2)
  | succ n ih=>
    intro a
    have H:=hasSum_nonnegative_mul (circleSignedCoeff_mass δ (α a) hδ hδ1) (ih (a+1))
      (fun _=>sq_nonneg _) (circleTupleMass_nonneg δ α (a+1) n)
    change HasSum (fun x:CircleExponentIndex×CircleTuple n=>circleTupleMass δ α a (n+1) x) 1
    simp_rw [circleTupleMass_succ]
    simpa using H

theorem circleTupleMass_degree_hasSum (δ:ℝ)(α:ℕ→ℝ)(hδ:0<δ)(hδ1:δ≤1):∀n a:ℕ,
    HasSum (fun x:CircleTuple n=>(circleTupleDegree n x:ℝ)*circleTupleMass δ α a n x)
      ((n:ℝ)*(2/circleWaveNormSq δ)):=by
  intro n
  induction n with
  | zero=>intro a;simp [circleTupleDegree,circleTupleMass,circleTupleCoefficient]
  | succ n ih=>
    intro a
    have H₁:=hasSum_nonnegative_mul (circleSignedCoeff_degree_mass δ (α a) hδ hδ1)
      (circleTupleMass_hasSum δ α hδ hδ1 n (a+1)) (fun _=>by positivity)
      (circleTupleMass_nonneg δ α (a+1) n)
    have H₂:=hasSum_nonnegative_mul (circleSignedCoeff_mass δ (α a) hδ hδ1)
      (ih (a+1)) (fun _=>sq_nonneg _)
      (fun x=>mul_nonneg (Nat.cast_nonneg _) (circleTupleMass_nonneg δ α (a+1) n x))
    have H:=H₁.add H₂
    change HasSum (fun x:CircleExponentIndex×CircleTuple n=>(circleTupleDegree (n+1) x:ℝ)*circleTupleMass δ α a (n+1) x)
      (((n+1:ℕ):ℝ)*(2/circleWaveNormSq δ))
    convert H using 1
    · funext x
      simp only [circleTupleDegree,circleTupleMass_succ,Nat.cast_add]
      ring
    · push_cast;ring

theorem circleTupleMass_total_degree (δ:ℝ)(α:ℕ→ℝ)(hδ:0<δ)(hδ1:δ≤1)(n a:ℕ):
    HasSum (fun x:CircleTuple n=>((n:ℝ)+(circleTupleDegree n x:ℝ))*circleTupleMass δ α a n x)
      ((n:ℝ)*(1+2/circleWaveNormSq δ)):=by
  have H:=(circleTupleMass_hasSum δ α hδ hδ1 n a).mul_left (n:ℝ)
  have H':=circleTupleMass_degree_hasSum δ α hδ hδ1 n a
  convert H.add H' using 1
  · funext x;ring
  · ring

end R587
