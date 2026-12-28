module
public import R545.ActualTubeCover

@[expose] public section
namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

/-- A genuine ordered partial derivative chain. Every indicated derivative
is the actual Fréchet derivative on a neighborhood of S, not a formal
independent scalar sequence. The last equality is the nonzero jet hypothesis. -/
structure ActualDerivativeChain {d:ℕ}(S:Set (EVec d)) (a:ℝ) (l:ℕ)
    (f:ℕ → EVec d → ℝ) (L:ℕ → EVec d → EVec d →L[ℝ] ℝ) (e:ℕ → EVec d) (m:ℝ):Prop where
  radius_pos:0 < a
  unit:∀j < l,‖e j‖=1
  derivative:∀j < l,∀x∈S,∀y∈ball x a,HasFDerivAt (f j) (L j y) y
  next:∀j < l,∀x∈S,f (j+1) x=L j x (e j)
  top:∀x∈S,m ≤ |f l x|
  top_uniform:∀ε>0,∃r>0,∀x∈S,∀y∈ball x r,
    ‖L (l-1) y-L (l-1) x‖ ≤ ε
  lower_lipschitz:∃B≥0,∀j:ℕ,j+1 < l → ∀x∈S,∀y∈ball x a,‖L j y-L j x‖ ≤ B*dist y x

theorem ActualDerivativeChain.tail {d:ℕ}{S:Set (EVec d)}{a m:ℝ}{n:ℕ}
    {f:ℕ → EVec d → ℝ}{L:ℕ → EVec d → EVec d →L[ℝ] ℝ}{e:ℕ → EVec d}
    (h:ActualDerivativeChain S a (n+2) f L e m):
    ActualDerivativeChain S a (n+1) (fun j=>f (j+1)) (fun j=>L (j+1)) (fun j=>e (j+1)) m:=by
  refine ⟨h.radius_pos,?_,?_,?_,?_,?_,?_⟩
  · intro j hj;exact h.unit _ (by omega)
  · intro j hj;exact h.derivative _ (by omega)
  · intro j hj;exact h.next _ (by omega)
  · exact h.top
  · intro ε hε
    simpa only [show n+1-1+1=n+2-1 by omega] using h.top_uniform ε hε
  · obtain ⟨B,hB,hbound⟩:=h.lower_lipschitz
    exact ⟨B,hB,fun j hj=>hbound (j+1) (by omega)⟩

/-- The power has the literal exponent dependence on derivative order,
independent of all derivative size and continuity constants. -/
def finiteOrderExponent (ρ:ℝ) (n:ℕ):ℝ:=ρ*(1/4:ℝ)^n

theorem finiteOrderExponent_pos {ρ:ℝ}(hρ:0 < ρ) (n:ℕ):0 < finiteOrderExponent ρ n:=by
  unfold finiteOrderExponent;positivity

theorem actual_finite_order_tube {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {ell:NNReal}{ρ C r₀:ℝ}(hell:0 < ell) (hρ:0 < ρ) (hC:1 ≤ C) (hr₀:0 < r₀)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀ (b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → ∀ (z:EVec d) (r t:ℝ), 0 < r → r ≤ r₀ → 0 < t → t < 1 → μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (S:Set (EVec d)) (hS:TotallyBounded S){a m:ℝ}(hm:0 < m)
    (n:ℕ) (f:ℕ → EVec d → ℝ) (L:ℕ → EVec d → EVec d →L[ℝ] ℝ) (e:ℕ → EVec d)
    (hChain:ActualDerivativeChain S a (n+1) f L e m):
    ∃D>0,∀b v:ℝ,0 < v → v < 1 → μ (S∩{x| |f 0 x-b| ≤ v}) ≤ ENNReal.ofReal (D*v^(finiteOrderExponent ρ n)):=by
  induction n generalizing f L e with
  | zero =>
    have hGrad (x:EVec d) (hx:x∈S):m ≤ ‖L 0 x‖:=by
      have ht:=hChain.top x hx
      rw [hChain.next 0 (by omega) x hx] at ht
      refine ht.trans ?_
      simpa [Real.norm_eq_abs,hChain.unit 0 (by omega)] using (L 0 x).le_opNorm (e 0)
    obtain ⟨r,hr,hvar⟩:=hChain.top_uniform ((ell:ℝ)*m) (by positivity)
    let s:=min r (min a r₀)
    have hs:0 < s:=lt_min hr (lt_min hChain.radius_pos hr₀)
    let D:=C*(1/(m*s))^ρ*(9:ℝ)^d
    refine ⟨D,by dsimp[D];positivity,fun b v hv hv1=>?_⟩
    have hEst:=actual_gradient_tube μ hρ hC hpert S hS (f 0) (L 0) hs
      ((min_le_right _ _).trans (min_le_right _ _)) hv hm hGrad
      (fun x hx y hy=>hChain.derivative 0 (by omega) x hx y
        (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy))
      (fun x hx y hy=>(hvar x hx y (ball_subset_ball (min_le_left _ _) hy)).trans
        (mul_le_mul_of_nonneg_left (hGrad x hx) (by positivity))) b
    refine hEst.trans (le_of_eq ?_)
    dsimp [D,finiteOrderExponent]
    rw [pow_zero,mul_one,show v/(m*s)=(1/(m*s))*v by ring,
      Real.mul_rpow (by positivity : 0 ≤ 1/(m*s)) hv.le]
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),Nat.cast_pow]
    congr 1
    norm_num
    ring
  | succ n ih =>
    obtain ⟨D,hD,hsmall⟩:=ih (fun j=>f (j+1)) (fun j=>L (j+1)) (fun j=>e (j+1)) hChain.tail
    obtain ⟨B,hB,hBvar⟩:=hChain.lower_lipschitz
    let s:=min a (min r₀ ((ell:ℝ)/(1+B)))
    have hs:0 < s:=lt_min hChain.radius_pos (lt_min hr₀ (by positivity))
    have hsl: B*s ≤ (ell:ℝ):=by
      have h:= (min_le_right a _).trans (min_le_right r₀ ((ell:ℝ)/(1+B)))
      have hh: s*(1+B) ≤ (ell:ℝ):=(le_div_iff₀ (by positivity)).mp h
      nlinarith
    let D':ℝ:=C*(1/s)^ρ*(9:ℝ)^d
    have hD':0 < D':=by dsimp[D'];positivity
    refine ⟨D+D',by positivity,fun b v hv hv1=>?_⟩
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
    have hV:μ V ≤ ENNReal.ofReal (D*G^(finiteOrderExponent ρ n)):=by simpa [V] using hsmall 0 G hG hG1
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
    ring_nf

end
end R545.Actual
