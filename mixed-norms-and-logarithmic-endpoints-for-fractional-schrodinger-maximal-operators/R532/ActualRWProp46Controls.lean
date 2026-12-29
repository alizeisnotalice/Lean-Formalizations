module
public import R532.ActualRWProp46Rounding

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem rwScale_rpow (N:ℕ)(a:ℝ):(rwScale 2 N)^a=(2:ℝ)^(-a*N):= by
  rw [rwScale_as_rpow,←Real.rpow_mul (by norm_num)]
  congr 1;ring

theorem rwProp46_log_poly {L N p:ℕ}(hL:(L:ℝ)≤(8*((N:ℝ)+1))^5):
    (L:ℝ)^p≤8^(5*p)*((N:ℝ)+3)^(5*p):= by
  calc
    _≤((8*((N:ℝ)+1))^5)^p:= pow_le_pow_left₀ (Nat.cast_nonneg _) hL _
    _=(8:ℝ)^(5*p)*((N:ℝ)+1)^(5*p):= by rw [←pow_mul,mul_pow]
    _≤ _:= mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

/-- Actual numerical log and epsilon absorptions in Prop4.6. The
constant inputs are fixed scale-independent constants; the final
radius and all geometric data remain arbitrary. -/
theorem rwProp46_power_controls (e:ℕ)(he:32≤ e){A C₀ K₀:ℝ}(hA:1≤ A)(hC₀:1≤ C₀)(hK₀:1≤ K₀):
    let η:ℝ:=1/(e:ℝ)
    let n:=e*16
    ∃N₀:ℕ,∀N≥ N₀,∀L:ℕ,1≤ L→(L:ℝ)≤(8*((N:ℝ)+1))^5→
      ∀C K:ℝ,1≤ C→1≤ K→ C≤ C₀*(rwScale 2 N)^(-η^2)→ K≤ K₀*(rwScale 2 N)^(-η^2)→
      (∀H:ℕ,4*η*(N:ℝ)≤(H*n:ℕ)→
       8*A^(n+1)*C^2*(2:ℝ)^H*(L:ℝ)^(12*n+13)≤(rwScale 2 (H*n))^(-η))∧
      2*(8*(L:ℝ)^(4*n+5))*(L:ℝ)*(⌈1200*K^2*(N+1)*(L:ℝ)^(3*n+3)⌉₊:ℝ)≤(rwScale 2 N)^(-η)∧
      2400*K^2*(N+1)≤(rwScale 2 N)^(-η):= by
  dsimp only
  let η:ℝ:=1/(e:ℝ)
  let n:=e*16
  have heR:32≤(e:ℝ):= by exact_mod_cast he
  have hη:0<η:= by dsimp[η];positivity
  have hηsmall:η≤1/32:= by dsimp[η];exact one_div_le_one_div_of_le (by norm_num) heR
  let p:=12*n+13
  obtain ⟨N₁,hN₁⟩:= rwDyadic_poly_eventual (η:=η^2/2) (by positivity)
    (8*A^(n+1)*C₀^2*8^(5*p)) (by positivity) (5*p)
  let q:=7*n+9
  obtain ⟨N₂,hN₂⟩:= rwDyadic_poly_eventual (η:=η/2) (by positivity)
    (38400*K₀^2*8^(5*q)) (by positivity) (5*q+1)
  obtain ⟨N₃,hN₃⟩:= rwDyadic_poly_eventual (η:=η/2) (by positivity)
    (2400*K₀^2) (by positivity) 1
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN L hL hLp C K hC hK hCb hKb
  have hN1:N₁≤ N:=(le_max_left _ _).trans hN
  have hN2:N₂≤ N:=(le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3:N₃≤ N:=(le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hSquare:((rwScale 2 N)^(-η^2))^2=(2:ℝ)^(2*η^2*N):=by
    rw [rwScale_rpow]
    rw [←Real.rpow_natCast ((2:ℝ)^(-(-η^2)*N)) 2,←Real.rpow_mul (by norm_num)]
    congr 1;ring
  have hC2:C^2≤C₀^2*(2:ℝ)^(2*η^2*N):=by
    change C≤C₀*(rwScale 2 N)^(-η^2) at hCb
    have H:=pow_le_pow_left₀ (zero_le_one.trans hC) hCb 2
    rwa [mul_pow,hSquare] at H
  have hK2:K^2≤K₀^2*(2:ℝ)^(2*η^2*N):=by
    change K≤K₀*(rwScale 2 N)^(-η^2) at hKb
    have H:=pow_le_pow_left₀ (zero_le_one.trans hK) hKb 2
    rwa [mul_pow,hSquare] at H
  have hE:2*η^2*(N:ℝ)+η/2*N≤η*N:= by
    have hh:= mul_le_mul_of_nonneg_left hηsmall hη.le
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N),show 0≤η*N by positivity]
  constructor
  · intro H hM
    have hM':4*η*(N:ℝ)≤(H:ℝ)*(n:ℝ):= by exact_mod_cast hM
    have hH:(H:ℝ)=(η/16)*((H:ℝ)*(n:ℝ)):= by dsimp[η,n];push_cast;field_simp <;> ring
    have hExp:2*η^2*(N:ℝ)+(η^2/2)*N+(H:ℝ)≤η*((H:ℝ)*(n:ℝ)):= by
      have HH:= mul_le_mul_of_nonneg_left hM' hη.le
      nlinarith only [HH,hH,show 0≤η*((H:ℝ)*(n:ℝ)) by positivity]
    have hLp':(L:ℝ)^p≤8^(5*p)*((N:ℝ)+3)^(5*p):= rwProp46_log_poly hLp
    have hPol:8*A^(n+1)*C₀^2*(L:ℝ)^p≤(2:ℝ)^(η^2/2*N):= by
      exact (mul_le_mul_of_nonneg_left hLp' (by positivity)).trans ((by ring : 8*A^(n+1)*C₀^2*(8^(5*p)*((N:ℝ)+3)^(5*p))=
        (8*A^(n+1)*C₀^2*8^(5*p))*((N:ℝ)+3)^(5*p)).le.trans (hN₁ N hN1))
    calc
      _≤8*A^(n+1)*(C₀^2*(2:ℝ)^(2*η^2*N))*(2:ℝ)^H*(L:ℝ)^p:= by gcongr
      _=(8*A^(n+1)*C₀^2*(L:ℝ)^p)*(2:ℝ)^(2*η^2*N)*(2:ℝ)^H:= by ring
      _≤(2:ℝ)^(η^2/2*N)*(2:ℝ)^(2*η^2*N)*(2:ℝ)^H:= by gcongr
      _≤ _:= by
        rw [←Real.rpow_natCast (2:ℝ) H,←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num),rwScale_rpow,Nat.cast_mul]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [hExp]
  constructor
  · let B:=1200*K^2*(N+1)*(L:ℝ)^(3*n+3)
    have hB:1≤B:=by
      dsimp[B]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK))
          (by linarith [Nat.cast_nonneg (α:=ℝ) N])) (one_le_pow₀ (by exact_mod_cast hL))
    have hCeil:(⌈B⌉₊:ℝ)≤2*B:= by
      have HH:= Nat.ceil_lt_add_one (show 0≤ B from zero_le_one.trans hB)
      linarith
    have hLp':(L:ℝ)^q≤8^(5*q)*((N:ℝ)+3)^(5*q):= rwProp46_log_poly hLp
    have hPol:38400*K₀^2*(N+1)*(L:ℝ)^q≤(2:ℝ)^(η/2*N):= by
      calc
        _≤38400*K₀^2*((N:ℝ)+3)*(8^(5*q)*((N:ℝ)+3)^(5*q)):= by gcongr;linarith
        _=(38400*K₀^2*8^(5*q))*((N:ℝ)+3)^(5*q+1):= by rw [pow_succ];ring
        _≤ _:= hN₂ N hN2
    calc
      _≤2*(8*(L:ℝ)^(4*n+5))*(L:ℝ)*(2*B):= by gcongr
      _=38400*K^2*(N+1)*(L:ℝ)^q:= by
        dsimp[B,q]
        rw [show 7*n+9=(4*n+5)+(3*n+3)+1 by omega]
        simp only [pow_add,pow_one]
        ring
      _≤38400*(K₀^2*(2:ℝ)^(2*η^2*N))*(N+1)*(L:ℝ)^q:= by gcongr
      _=(38400*K₀^2*(N+1)*(L:ℝ)^q)*(2:ℝ)^(2*η^2*N):= by ring
      _≤(2:ℝ)^(η/2*N)*(2:ℝ)^(2*η^2*N):= by gcongr
      _≤ _:= by
        rw [←Real.rpow_add (by norm_num),rwScale_rpow]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [hE]
  · have hPol:2400*K₀^2*(N+1)≤(2:ℝ)^(η/2*N):= by
      exact (mul_le_mul_of_nonneg_left (show (N:ℝ)+1≤(N:ℝ)+3 by linarith) (by positivity)).trans
        (by simpa only [pow_one] using hN₃ N hN3)
    calc
      _≤2400*(K₀^2*(2:ℝ)^(2*η^2*N))*(N+1):= by gcongr
      _=(2400*K₀^2*(N+1))*(2:ℝ)^(2*η^2*N):= by ring
      _≤(2:ℝ)^(η/2*N)*(2:ℝ)^(2*η^2*N):= by gcongr
      _≤ _:= by
        rw [←Real.rpow_add (by norm_num),rwScale_rpow]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [hE]

end
end R532
