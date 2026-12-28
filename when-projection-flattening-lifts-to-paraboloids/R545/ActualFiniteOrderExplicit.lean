module
public import R545.ActualFiniteOrder

@[expose] public section
namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

/-- A single coefficient for all directions and level choices with
common radii/moduli and derivative bounds. -/
def finiteOrderCoeff (d:ℕ)(ell ρ C r₀ a m R B:ℝ)(n:ℕ):ℝ :=
  C*(1/(m*min R (min a r₀)))^ρ*(9:ℝ)^d+
    (n:ℝ)*(C*(1/(min a (min r₀ (ell/(1+B)))))^ρ*(9:ℝ)^d)

theorem actual_finite_order_tube_explicit {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {ell:NNReal}{ρ C r₀:ℝ}(hell:0 < ell) (hρ:0 < ρ) (hC:1 ≤ C) (hr₀:0 < r₀)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀ (b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → ∀ (z:EVec d) (r t:ℝ), 0 < r → r ≤ r₀ → 0 < t → t < 1 → μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (S:Set (EVec d)) (hS:TotallyBounded S){a m:ℝ}(hm:0 < m)
    (n:ℕ) (f:ℕ → EVec d → ℝ) (L:ℕ → EVec d → EVec d →L[ℝ] ℝ) (e:ℕ → EVec d)
    (hChain:ActualDerivativeChain S a (n+1) f L e m)
    {R B:ℝ}(hR:0<R) (hB:0≤B)
    (hTop:∀x∈S,∀y∈ball x R,‖L n y-L n x‖≤(ell:ℝ)*m)
    (hLow:∀j<n,∀x∈S,∀y∈ball x a,‖L j y-L j x‖≤B*dist y x)
    (b v:ℝ) (hv:0<v) (hv1:v<1):
    μ (S∩{x| |f 0 x-b|≤v})≤
      ENNReal.ofReal (finiteOrderCoeff d (ell:ℝ) ρ C r₀ a m R B n*v^(finiteOrderExponent ρ n)):=by
  induction n generalizing f L e b v with
  | zero =>
    have hGrad (x:EVec d) (hx:x∈S):m ≤ ‖L 0 x‖:=by
      have ht:=hChain.top x hx
      rw [hChain.next 0 (by omega) x hx] at ht
      refine ht.trans ?_
      simpa [Real.norm_eq_abs,hChain.unit 0 (by omega)] using (L 0 x).le_opNorm (e 0)
    let s:=min R (min a r₀)
    have hs:0<s:=lt_min hR (lt_min hChain.radius_pos hr₀)
    have hEst:=actual_gradient_tube μ hρ hC hpert S hS (f 0) (L 0) hs
      ((min_le_right _ _).trans (min_le_right _ _)) hv hm hGrad
      (fun x hx y hy=>hChain.derivative 0 (by omega) x hx y
        (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy))
      (fun x hx y hy=>(hTop x hx y (ball_subset_ball (min_le_left _ _) hy)).trans
        (mul_le_mul_of_nonneg_left (hGrad x hx) (by positivity))) b
    refine hEst.trans (le_of_eq ?_)
    dsimp [finiteOrderCoeff,finiteOrderExponent,s]
    rw [pow_zero,mul_one,show v/(m*s)=(1/(m*s))*v by ring,
      Real.mul_rpow (by positivity : 0 ≤ 1/(m*s)) hv.le]
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),Nat.cast_pow]
    congr 1
    norm_num
    ring
  | succ n ih =>
    let D:=finiteOrderCoeff d (ell:ℝ) ρ C r₀ a m R B n
    have ha:0<a:=hChain.radius_pos
    have hellR:0<(ell:ℝ):=by exact_mod_cast hell
    have hD:0<D:=by dsimp[D,finiteOrderCoeff];positivity
    have hTop':∀x∈S,∀y∈ball x R,‖L (n+1) y-L (n+1) x‖≤(ell:ℝ)*m:=hTop
    have hBvar:=hLow
    let s:=min a (min r₀ ((ell:ℝ)/(1+B)))
    have hs:0 < s:=lt_min hChain.radius_pos (lt_min hr₀ (by positivity))
    have hsl: B*s ≤ (ell:ℝ):=by
      have h:= (min_le_right a _).trans (min_le_right r₀ ((ell:ℝ)/(1+B)))
      have hh: s*(1+B) ≤ (ell:ℝ):=(le_div_iff₀ (by positivity)).mp h
      nlinarith
    let D':ℝ:=C*(1/s)^ρ*(9:ℝ)^d
    have hD':0 < D':=by dsimp[D'];positivity

    let G:ℝ:=v^(1/4:ℝ)
    have hG:0 < G:=Real.rpow_pos_of_pos hv _
    have hG1:G < 1:=by dsimp[G];exact Real.rpow_lt_one hv.le hv1 (by norm_num)
    let U:=S∩{x| G < ‖L 0 x‖}
    let V:=S∩{x| |f 1 x| ≤ G}
    have hsub:S∩{x| |f 0 x-b| ≤ v}⊆V∪(U∩{x| |f 0 x-b| ≤ v}):=by
      intro x hx
      by_cases hg:G < ‖L 0 x‖
      · exact Or.inr ⟨⟨hx.1,hg⟩,hx.2⟩
      · apply Or.inl
        refine ⟨hx.1,?_⟩
        change |f 1 x|≤G
        rw[show f 1 x=L 0 x (e 0) from hChain.next 0 (by omega) x hx.1]
        exact ((show |L 0 x (e 0)| ≤ ‖L 0 x‖ by
          simpa [Real.norm_eq_abs,hChain.unit 0 (by omega)] using (L 0 x).le_opNorm (e 0))).trans (le_of_not_gt hg)
    have hV:μ V≤ENNReal.ofReal (D*G^(finiteOrderExponent ρ n)):=by
      have hh:=ih (fun j=>f (j+1)) (fun j=>L (j+1)) (fun j=>e (j+1)) hChain.tail
        hTop' (fun j hj=>hLow (j+1) (by omega)) 0 G hG hG1
      simpa [V,D] using hh
    let r:=s*G
    have hr:0 < r:=mul_pos hs hG
    have hrs:r ≤ s:=by dsimp[r];nlinarith
    have hrA:r ≤ a:=hrs.trans (min_le_left _ _)
    have hr0:r ≤ r₀:=hrs.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hU:=actual_gradient_tube μ hρ hC hpert U (hS.subset inter_subset_left)
      (f 0) (L 0) hr hr0 hv hG (fun x hx=>hx.2.le)
      (fun x hx y hy=>hChain.derivative 0 (by omega) x hx.1 y (ball_subset_ball hrA hy))
      (fun x hx y hy=>by
        refine (hBvar 0 (by omega) x hx.1 y (ball_subset_ball hrA hy)).trans ?_
        have hd:dist y x < r:=hy
        calc
          _ ≤ B*r:=mul_le_mul_of_nonneg_left hd.le hB
          _ = (B*s)*G:=by dsimp[r];ring
          _ ≤ (ell:ℝ)*‖L 0 x‖:=mul_le_mul hsl hx.2.le hG.le (by positivity)) b
    have hgpow:G*G=v^(1/2:ℝ):=by dsimp[G];rw[←Real.rpow_add hv];norm_num
    have hquot:v/(G*r)= (1/s)*v^(1/2:ℝ):=by
      dsimp[r]
      have hVpow:v^(1/2:ℝ)*v^(1/2:ℝ)=v:=by rw[←Real.rpow_add hv];norm_num
      field_simp [hG.ne',hs.ne']
      rw[pow_two,hgpow,hVpow]
    have hbase:G^(finiteOrderExponent ρ n)=v^(finiteOrderExponent ρ (n+1)):=by
      dsimp[G];rw[←Real.rpow_mul hv.le]
      congr 1
      simp only [finiteOrderExponent,pow_succ];ring
    have hα:finiteOrderExponent ρ (n+1) ≤ ρ/2:=by
      unfold finiteOrderExponent
      have hn:(1/4:ℝ)^n ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
      rw[pow_succ];nlinarith
    have hpower:v^(ρ/2) ≤ v^(finiteOrderExponent ρ (n+1)):=
      Real.rpow_le_rpow_of_exponent_ge hv hv1.le hα
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add hV hU).trans ?_))
    rw[hbase,hquot,Real.mul_rpow (by positivity : 0 ≤ 1/s) (by positivity : 0 ≤ v^(1/2:ℝ)),
      ←Real.rpow_mul hv.le,show (1/2:ℝ)*ρ=ρ/2 by ring]
    have hterm:ENNReal.ofReal (C*((1/s)^ρ*v^(ρ/2)))*((9^d:ℕ):ℝ≥0∞) ≤ ENNReal.ofReal (D'*v^(finiteOrderExponent ρ (n+1))):=by
      rw[←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),Nat.cast_pow]
      apply ENNReal.ofReal_le_ofReal
      dsimp[D']
      push_cast
      calc
        _ = C*(1/s)^ρ*9^d*v^(ρ/2):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hpower (by positivity)
    refine (add_le_add le_rfl hterm).trans (le_of_eq ?_)
    rw[←ENNReal.ofReal_add (by positivity) (by positivity)]
    dsimp[D,D',finiteOrderCoeff,s]
    push_cast
    ring


end
end R545.Actual
