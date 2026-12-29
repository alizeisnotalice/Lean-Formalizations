module
public import R532.ActualSPParameters
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spPowDelta (n:ℕ):ℝ:=((2:ℝ)^n)⁻¹

theorem spPowDelta_pos (n:ℕ):0  <  spPowDelta n:=by unfold spPowDelta;positivity

theorem spPowDelta_rpow (n:ℕ)(s:ℝ):
    (spPowDelta n)^s=(2:ℝ)^(-(n:ℝ)*s):=by
  rw [spPowDelta,←Real.rpow_natCast,←Real.rpow_neg (by norm_num:0 ≤ (2:ℝ)),←Real.rpow_mul (by norm_num:0 ≤ (2:ℝ))]

theorem spPowDelta_mono {m n:ℕ}(h:m ≤  n):spPowDelta n ≤  spPowDelta m:=by
  unfold spPowDelta
  rw [←one_div,←one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem spPowDelta_lt_one {n:ℕ}(hn:0  <  n):spPowDelta n  <  1:=by
  unfold spPowDelta
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hn.ne')

theorem spPowDelta_split (T N k:ℕ)(hk:k ≤  N):
    spPowDelta (T*N)*(2:ℝ)^(T*k)=spPowDelta (T*(N-k)):=by
  unfold spPowDelta
  rw [show T*N=T*(N-k)+T*k by rw [←Nat.mul_add,Nat.sub_add_cancel hk],pow_add]
  field_simp

theorem spSlopeNC_scale {T N:ℕ}{ε κ:ℝ}(hκ:0 < κ)(hε:ε*T ≤ κ/2){r:ℝ}(hr:0 < r)
    (hrB:r ≤ spPowDelta N):
    (spPowDelta (T*N))^(-ε)*r^κ ≤ r^(κ/2):=by
  have h1: (spPowDelta (T*N))^(-ε) * r^(κ/2)  ≤  1:=by
    calc
      _  ≤  (spPowDelta (T*N))^(-ε)*(spPowDelta N)^(κ/2):=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrB (by positivity)) (Real.rpow_nonneg (spPowDelta_pos _).le _)
      _ = (2:ℝ)^((T:ℝ)*N*ε-(N:ℝ)*(κ/2)):=by rw [spPowDelta_rpow,spPowDelta_rpow,←Real.rpow_add (by norm_num)];push_cast;congr 1;ring
      _  ≤  (2:ℝ)^(0:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have H:=mul_le_mul_of_nonneg_right hε (show 0 ≤ (N:ℝ) by positivity)
        linarith)
      _=1:=by simp
  calc
    _ = ((spPowDelta (T*N))^(-ε)*r^(κ/2))*r^(κ/2):=by rw [mul_assoc,←Real.rpow_add hr];congr 2;ring
    _  ≤  _:=by simpa using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr.le _)

def spDiscreteNC (δ ε κ:ℝ)(A:Finset ℕ):Prop:=
  ∀r≥δ,∀x∈A,((A.filter (fun y:ℕ=>|δ*(x:ℝ)-δ*(y:ℝ)| ≤ r)).card:ℝ) ≤ δ^(-ε)*r^κ*A.card

theorem spAncestorNC_from_physical {T N C E Q:ℕ}{ε κ:ℝ}{A:Finset ℕ}
    (hκ:0 < κ)(hε:0 ≤ ε)(hC:(C:ℝ) ≤ κ*T/4)(hQ:0 < Q)(hεQ:ε*(2*(Q:ℝ)) ≤ κ/2)
    (hE:N ≤ 2*Q*E)
    (hNC:spDiscreteNC (spPowDelta (T*N)) ε κ A):
    spAncestorNC T N C E A:=by
  intro k hk hke p hp
  let M:ℕ:=2^T
  let F:=A.filter (fun i=>i/M^k=p)
  let δ:=spPowDelta (T*N)
  let r:=spPowDelta (T*(N-k))
  have hM:0 < M:=by dsimp[M];positivity
  obtain ⟨x,hx,hxp⟩:=Finset.mem_image.mp hp
  have hSub:F⊆ A.filter (fun y:ℕ=>|δ*(x:ℝ)-δ*(y:ℝ)| ≤ r):=by
    intro y hy
    obtain ⟨hyA,hyp⟩:=Finset.mem_filter.mp hy
    have hX := spNode_center_bounds hM hxp
    have hY := spNode_center_bounds hM hyp
    have h1 : |(x:ℝ)-(y:ℝ)|  ≤  ((M^k:ℕ):ℝ) := by
      have hX1 : ((p*M^k:ℕ):ℝ) ≤ x := by exact_mod_cast hX.1
      have hX2 : (x:ℝ) < (((p+1)*M^k:ℕ):ℝ) := by exact_mod_cast hX.2
      have hY1 : ((p*M^k:ℕ):ℝ) ≤ y := by exact_mod_cast hY.1
      have hY2 : (y:ℝ) < (((p+1)*M^k:ℕ):ℝ) := by exact_mod_cast hY.2
      push_cast at *
      exact abs_le.mpr ⟨by linarith only [hX1,hY2],by linarith only [hY1,hX2]⟩
    have hR : δ*((M^k:ℕ):ℝ)=r:=by
      dsimp[δ,r,M]
      push_cast
      rw [←pow_mul,spPowDelta_split T N k hk]
    refine Finset.mem_filter.mpr ⟨hyA,?_⟩
    rw [←mul_sub,abs_mul,abs_of_pos (spPowDelta_pos _),←hR]
    exact mul_le_mul_of_nonneg_left h1 (spPowDelta_pos _).le
  have hrδ:δ ≤ r:=spPowDelta_mono (by gcongr;omega)
  have hFC : (F.card:ℝ) ≤ ((A.filter (fun y:ℕ=>|δ*(x:ℝ)-δ*(y:ℝ)| ≤ r)).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
  have hF:(F.card:ℝ) ≤ δ^(-ε)*r^κ*A.card:= hFC.trans (hNC r hrδ x hx)
  have hKexpr:(ε:ℝ)*(T:ℝ)*N ≤ κ*T*(N-k:ℕ)/2:=by
    have hN':(N:ℝ) ≤ 2*(Q:ℝ)*(N-k:ℕ):=by
      exact_mod_cast (hE.trans (Nat.mul_le_mul_left (2*Q) hke))
    have H1:=mul_le_mul_of_nonneg_left hN' hε
    have H2:=mul_le_mul_of_nonneg_right hεQ (show (0:ℝ) ≤ (N-k:ℕ) by positivity)
    have HH : ε*(N:ℝ) ≤ κ/2*(N-k:ℕ):=by nlinarith only [H1,H2]
    have H3:=mul_le_mul_of_nonneg_left HH (show (0:ℝ) ≤ T by positivity)
    nlinarith only [H3]
  have hCE:(C:ℝ)*(N-k:ℕ) ≤ κ*T*(N-k:ℕ)/4:=by
    have H:=mul_le_mul_of_nonneg_right hC (show (0:ℝ) ≤ (N-k:ℕ) by positivity)
    linarith
  have hNon : 0 ≤ κ*T*(N-k:ℕ):=by positivity
  have hExp: δ^(-ε)*r^κ*(2:ℝ)^(C*(N-k)) ≤ 1:=by
    dsimp[δ,r]
    rw [spPowDelta_rpow,spPowDelta_rpow,←Real.rpow_natCast,←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
    rw [←Real.rpow_zero (2:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [hKexpr,hCE,hNon]
  change F.card*2^(C*(N-k)) ≤  A.card
  have H : (F.card:ℝ)*(2:ℝ)^(C*(N-k)) ≤  A.card := by
    calc
      _  ≤  δ^(-ε)*r^κ*(A.card:ℝ)*(2:ℝ)^(C*(N-k)):=mul_le_mul_of_nonneg_right hF (by positivity)
      _ = (δ^(-ε)*r^κ*(2:ℝ)^(C*(N-k)))*(A.card:ℝ):=by ring
      _  ≤  _:=by simpa using mul_le_mul_of_nonneg_right hExp (show 0 ≤ (A.card:ℝ) by positivity)
  exact_mod_cast H

end
end R532
