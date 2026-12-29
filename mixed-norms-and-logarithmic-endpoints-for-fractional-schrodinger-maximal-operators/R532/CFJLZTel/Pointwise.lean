module
public import R532.CFJLZTel.Error

@[expose] public section
namespace R532.CFJLZSelection
open Set Finset Filter R532.Decoupling
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact eventual scalar error budget in the original completion;
H>K/L, lambda≥K^(-5), u is small and v>u/2. -/
theorem tel_eventual_budget (L u v C B A:ℝ)(hL:1≤L)(hu:0<u)(hu':u<1)
    (hv:u/2<v)(hC:0≤C)(hB:0≤B)(hA:0≤A):
    ∀ᶠK:ℝ in atTop,1≤K∧∀H:ℝ,0<H→H≤K→K≤L*H→
      ∀lam:ℝ,K^(-5:ℝ)≤lam→
        (2*H)*(C*H^(-102:ℝ)*B)+A*K^(-v)*lam≤K^(-u/2)*lam:=by
  have h1:0<96-u/2:=by linarith
  have h2:0<v-u/2:=by linarith
  have hL0:0<L:=by linarith
  have hEv1:∀ᶠK:ℝ in atTop,4*C*B*L^(101:ℝ)≤K^(96-u/2):=
    (tendsto_rpow_atTop h1).eventually (eventually_ge_atTop _)
  have hEv2:∀ᶠK:ℝ in atTop,2*A≤K^(v-u/2):=
    (tendsto_rpow_atTop h2).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1:ℝ),hEv1,hEv2] with K hK h1 h2
  refine ⟨hK,?_⟩
  intro H hH hHK hKH lam hLam
  have hK0:0<K:=by linarith
  have hLam0:0≤lam:=(Real.rpow_nonneg hK0.le _).trans hLam
  have hKH':K/L≤H:=(div_le_iff₀ hL0).mpr (by simpa only [mul_comm H L] using hKH)
  have hDec:H^(-101:ℝ)≤(K/L)^(-101:ℝ):=Real.rpow_le_rpow_of_nonpos (div_pos hK0 hL0) hKH' (by norm_num)
  have hR:(K/L)^(-101:ℝ)=L^(101:ℝ)*K^(-101:ℝ):=by
    rw [Real.div_rpow hK0.le hL0.le,Real.rpow_neg hL0.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hL0 (101:ℝ))]
  have hE:(2*H)*(C*H^(-102:ℝ)*B)=2*C*B*H^(-101:ℝ):=by
    have hP:H*H^(-102:ℝ)=H^(-101:ℝ):=by
      calc
        _=H^(1:ℝ)*H^(-102:ℝ):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hH];norm_num
    calc
      _=2*C*B*(H*H^(-102:ℝ)):=by ring
      _=_:=by rw [hP]
  have hB1:2*C*B*H^(-101:ℝ)≤K^(-u/2)*lam/2:=by
    have h3:=mul_le_mul_of_nonneg_left hDec (by positivity :0≤2*C*B)
    rw [hR] at h3
    have h4:=mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hK0.le (-101:ℝ))
    rw [←Real.rpow_add hK0] at h4
    have h5:K^(-5-u/2)≤K^(-u/2)*lam:=by
      rw [show -5-u/2=-u/2+(-5:ℝ) by ring,Real.rpow_add hK0]
      exact mul_le_mul_of_nonneg_left hLam (Real.rpow_nonneg hK0.le _)
    have h4':4*C*B*L^(101:ℝ)*K^(-101:ℝ)≤K^(-5-u/2):=by
      convert h4 using 1 <;> congr 1 <;> ring
    nlinarith only [h3,h4',h5]
  have hB2:A*K^(-v)*lam≤K^(-u/2)*lam/2:=by
    have h3:=mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hK0.le (-v))
    rw [←Real.rpow_add hK0,show v-u/2+(-v)= -u/2 by ring] at h3
    have h4:=mul_le_mul_of_nonneg_right h3 hLam0
    nlinarith only [h4]
  rw [hE]
  linarith only [hB1,hB2]

theorem telPath_prod_le_one (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (χ:ℕ → ℕ → ℂ)(hχ:∀I,T.validNode I→‖χ I.1 I.2‖≤1):
    ‖(telPath T χ P P.1 T.depth).prod‖≤1:=by
  apply list_norm_prod_le_one
  intro a ha
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ha
  have hR:=(telLevels_mem hP.1).mp hr
  have hA:=telParentAt_ancestor T P hR.1.le
  exact hχ _ (T.ancestor_valid hP hR.2 hA)

/-- Exact logical endpoint of (2.27): the actual large free physical
piece forces a large cutoff-tree value. All geometric terms have
already been tied to their literal physical first-heavy nodes. -/
theorem actual_tel_pointwise_large (L u v C B A:ℝ)(hL:1≤L)(hu:0<u)(hu':u<1)
    (hv:u/2<v)(hC:0≤C)(hB:0≤B)(hA:0≤A):
    ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree),T.H≤K→K≤L*T.H→
      ∀(ι X:Type*) (S:Finset ι)(leaf:ι → ℕ)(e:ι → X → ℝ)(β Λ θ:ℝ)(z:X)
        (P:FrequencyNode)(hP:T.validNode P)(F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ)(lam:ℝ),
        K^(-5:ℝ)≤lam→
        2*K^(-u/2)*lam≤‖rawTree (telTree T) F P.1 P.2‖→
        (∀I,T.validNode I→‖χ I.1 I.2‖≤1∧‖1-χ I.1 I.2‖≤1)→
        (∀I,T.validNode I→betaTreeCap T β Λ I.1≤betaTreeMass T S leaf e β Λ I.1 I.2 z→
            ‖χ I.1 I.2‖≤C*T.H^(-102:ℝ))→
        (∀I,T.validNode I→betaTreeMass T S leaf e β Λ I.1 I.2 z≤θ*betaTreeCap T β Λ I.1→
            ‖1-χ I.1 I.2‖≤C*T.H^(-102:ℝ))→
        (∀I,T.validNode I→‖rawTree (telTree T) F I.1 I.2‖≤B)→
        ∀score:FrequencyNode → ℝ,
        (∀I∈firstHeavyNodes T S leaf e β Λ θ z,0≤score I)→
        (∀I∈firstHeavyNodes T S leaf e β Λ θ z,T.validNode I→
          (T.nodeInterval I∩T.nodeInterval P).Nonempty→‖telIntersectRaw T P I F‖≤score I)→
        (∑I∈(firstHeavyNodes T S leaf e β Λ θ z).filter
            (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),score I)≤A*K^(-v)*lam→
        K^(-u/2)*lam≤‖cutoffTree (telTree T) F χ P.1 P.2‖:=by
  filter_upwards [tel_eventual_budget L u v C B A hL hu hu' hv hC hB hA] with K hK
  intro T hHK hKH ι X S leaf e β Λ θ z P hP F χ lam hLam hRawP hχ hHigh hLow hRaw score hPos hScore hSum
  have hErr:=actual_tel_error_227 T S leaf e β Λ θ z P hP F χ (C*T.H^(-102:ℝ)) B
    (mul_nonneg hC (Real.rpow_nonneg T.H_pos.le _)) hB hχ hHigh hLow hRaw score hPos hScore
  let X₀:=rawTree (telTree T) F P.1 P.2
  let Y:=cutoffTree (telTree T) F χ P.1 P.2
  let a:=(telPath T χ P P.1 T.depth).prod
  have hErr':‖X₀-a*Y‖≤K^(-u/2)*lam:=
    hErr.trans ((add_le_add_right hSum _).trans (hK.2 T.H T.H_pos hHK hKH lam hLam))
  have hNorm:‖a‖≤1:=telPath_prod_le_one T P hP χ (fun I hI=>(hχ I hI).1)
  have hh:‖a*Y‖≤‖Y‖:=by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg Y) hNorm
  have ht:=norm_add_le (X₀-a*Y) (a*Y)
  rw [sub_add_cancel] at ht
  change 2*K^(-u/2)*lam≤‖X₀‖ at hRawP
  change K^(-u/2)*lam≤‖Y‖
  linarith only [hRawP,hErr',hh,ht]

end
end R532.CFJLZSelection
