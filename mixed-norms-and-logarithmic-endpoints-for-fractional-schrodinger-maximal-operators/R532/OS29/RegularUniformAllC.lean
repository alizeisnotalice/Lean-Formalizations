module
public import R532.OS29.RegularUniformC
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Uniform genuine gain on the full compact range of dimensions
t'∈[t,2]. Continuity of the loss exponents and compactness, not
an assumed uniformity of the external theorem. -/
theorem actual_regular_uniform_all_C {s t:ℝ}(hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2)
    :
    ∃a:ℝ,0 < a∧a ≤ 1∧∀C:ℝ,1 ≤ C→∃N:ℕ,∀n ≥ N,∀u∈Icc t 2,∀M:ℕ,0 < M→
      ∀D:NiceConfig (n+n) s ((delta n)^(-a)) C M,
      pointNC (delta (n+n)) u ((delta n)^(-a)) D.P→
      ((D.P.image (coarseLabel n)).card:ℝ) ≤ (delta n)^(-a)*(delta n)^(-u)→
      (delta n)^(-a)*(delta (n+n))^(-s) < (D.U.card:ℝ)/M:=by
  let T:=Icc t 2
  have hδ:=fun u:T=>actual_regular_ratio_uniform_C hs hs1 (hst.trans_le u.prop.1) u.prop.2
  choose A hA hA1 hNC using hδ
  let V:=fun u:T=>Ioo ((u:ℝ)-A u/4) ((u:ℝ)+A u/4)
  have hV:∀u:T,IsOpen (V u):=fun _=>isOpen_Ioo
  have hCover:T⊆⋃u:T,V u:=by
    intro u hu
    refine Set.mem_iUnion.mpr ⟨⟨u,hu⟩,?_⟩
    exact ⟨by linarith [hA ⟨u,hu⟩],by linarith [hA ⟨u,hu⟩]⟩
  obtain ⟨S,hS⟩:=isCompact_Icc.elim_finite_subcover V hV hCover
  let a:=∏u∈S,A u/4
  have ha:0 < a:=Finset.prod_pos fun u hu=>by positivity [hA u]
  have ha1:a ≤ 1:=Finset.prod_le_one₀ (fun u hu=>by positivity [hA u]) (fun u hu=>by linarith [hA1 u])
  have hsmall:∀u∈S,a ≤ A u/4:=by
    intro u hu
    have h: (∏v∈S.erase u,A v/4) ≤ 1:=Finset.prod_le_one₀ (fun v hv=>by positivity [hA v]) (fun v hv=>by linarith [hA1 v])
    dsimp [a]
    rw [←Finset.prod_erase_mul _ _ hu]
    simpa using mul_le_mul_of_nonneg_right h (by positivity [hA u] : 0 ≤ A u/4)
  refine ⟨a,ha,ha1,?_⟩
  intro C hC
  have hNC':=fun w:T=>hNC w C hC
  choose N hN using hNC'
  refine ⟨S.sup N,?_⟩
  intro n hn u hu M hM D hP hCov
  obtain ⟨w,hwS,hw⟩:=Set.mem_iUnion₂.mp (hS hu)
  have hNear:|u-(w:ℝ)|≤A w/4:=abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have haw:=hsmall w hwS
  have hNw:N w ≤ n:=(Finset.le_sup hwS).trans hn
  let d:=delta n
  let K:=d^(-a)
  let L:=d^(-A w)
  have hd:=delta_pos n
  have hd1:=delta_le_one n
  have hK1:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hKL:K ≤ L:=Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith [hA w])
  let D':=D.enlarge hKL
  have hNC:pointNC (delta (n+n)) (w:ℝ) L D'.P:=by
    apply pointNC_enlarge (delta_pos _) _
      (pointNC_change_exponent (delta_pos _) (delta_le_one _) (by linarith [hu.1]) (by linarith [w.prop.1]) (by positivity : 0 ≤ K)
        (by positivity [hA w] : 0 ≤ A w/4) hNear hP)
    rw [max_eq_right hK1,show delta (n+n)=(delta n)^2 by rw [←two_mul,delta_double,pow_two]]
    rw [←Real.rpow_natCast,←Real.rpow_mul hd.le]
    change d^(-a)*d^(2*(-(A w/4))) ≤ d^(-A w)
    rw [←Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith [hA w])
  have hCov':((D'.P.image (coarseLabel n)).card:ℝ) ≤ L*d^(-(w:ℝ)):=by
    change ((D.P.image (coarseLabel n)).card:ℝ) ≤ _
    apply hCov.trans
    change d^(-a)*d^(-u) ≤ d^(-A w)*d^(-(w:ℝ))
    rw [←Real.rpow_add hd,←Real.rpow_add hd]
    have hh:=abs_le.mp hNear
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith [hA w])
  have h:=hN w n hNw M hM D' hNC hCov'
  change L*(delta (n+n))^(-s) < (D.U.card:ℝ)/M at h
  exact (mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg (delta_pos _).le _)).trans_lt h

end
end R532.OS29
