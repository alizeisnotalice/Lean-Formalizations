module
public import R587.ActualStrongCFC
@[expose] public section
noncomputable section
namespace R587
open Filter Set
open scoped Topology ENNReal InnerProductSpace
variable {Γ:Type*}[Group Γ][DecidableEq Γ]

theorem groupVN_column_eq_right (A:GroupOp Γ)(hA:A∈groupVN Γ)(g:Γ):
    A (deltaAt g)=rightRegular g⁻¹ (A deltaIdentity):=by
  rw [←rightRegular_delta]
  have H:=congrArg (fun T:GroupOp Γ=>T deltaIdentity) (groupVN_right_commute A hA g⁻¹)
  exact H.symm

theorem deltaAt_smul (g:Γ)(z:ℂ):(z•deltaAt g:GroupHilbert Γ)=lp.single 2 g z:=by
  apply lp.ext
  funext t
  by_cases h:t=g <;> simp [deltaAt,lp.single_apply,h]

/-- If bounded genuine VN operators have a Cauchy canonical column,
the sequence is Cauchy on every actual Hilbert vector. -/
theorem strongColumn_cauchy (A:ℕ→GroupOp Γ)(hA:∀n,A n∈groupVN Γ)
    (C:ℝ)(hC:0≤C)(hbound:∀n,‖A n‖≤C)
    (v:GroupHilbert Γ)(hv:Tendsto (fun n=>A n deltaIdentity) atTop (𝓝 v))
    (x:GroupHilbert Γ):CauchySeq (fun n=>A n x):=by
  letI : Fact (1≤(2:ℝ≥0∞)):=⟨by norm_num⟩
  have H : HasSum (fun g:Γ=>lp.single 2 g (x g)) x:=lp.hasSum_single (by norm_num) x
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let e:=ε/(4*(C+1))
  have he:0<e:=by dsimp [e];positivity
  obtain ⟨S,hS⟩:∃S:Finset Γ,dist (∑g∈S,lp.single 2 g (x g)) x<e:=
    (Metric.tendsto_nhds.mp H e he).exists
  let y:=∑g∈S,lp.single 2 g (x g)
  have hy:‖x-y‖<e:=by rw [norm_sub_rev,←dist_eq_norm];exact hS
  have ht:∀g:Γ,Tendsto (fun n=>A n (lp.single 2 g (x g))) atTop
      (𝓝 ((x g)•rightRegular g⁻¹ v)):=by
    intro g
    have he':∀n,A n (lp.single 2 g (x g))=(x g)•rightRegular g⁻¹ (A n deltaIdentity):=by
      intro n
      rw [←deltaAt_smul,map_smul,groupVN_column_eq_right _ (hA n)]
    simp_rw [he']
    exact ((rightRegular g⁻¹).continuous.tendsto v |>.comp hv).const_smul _
  have hyt : Tendsto (fun n=>A n y) atTop (𝓝 (∑g∈S,(x g)•rightRegular g⁻¹ v)):=by
    simpa [y,map_sum] using tendsto_finsetSum S (fun g hg=>ht g)
  have hcy:=Metric.cauchySeq_iff.mp hyt.cauchySeq (ε/2) (by positivity)
  obtain ⟨N,hN⟩:=hcy
  refine ⟨N,?_⟩
  intro n hn m hm
  have hnm:=hN n hn m hm
  rw [dist_eq_norm] at hnm ⊢
  have h₁:‖A n (x-y)‖≤C*‖x-y‖:=
    ((A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))
  have h₂:‖A m (x-y)‖≤C*‖x-y‖:=
    ((A m).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound m) (norm_nonneg _))
  have heq:A n x-A m x=A n (x-y)+(A n y-A m y)-A m (x-y):=by
    rw [map_sub,map_sub];abel
  rw [heq]
  have h₃:=norm_sub_le (A n (x-y)+(A n y-A m y)) (A m (x-y))
  have h₄:=norm_add_le (A n (x-y)) (A n y-A m y)
  have hz: C*‖x-y‖<ε/4:=by
    have hy':‖x-y‖*(4*(C+1))<ε:=(lt_div_iff₀ (by positivity)).mp hy
    nlinarith [norm_nonneg (x-y)]
  linarith

/-- Strong limits of members of the actual double commutant remain in
the same von Neumann algebra, by passing actual commuting identities. -/
theorem groupVN_strong_closed (A:ℕ→GroupOp Γ)(hA:∀n,A n∈groupVN Γ)
    (B:GroupOp Γ)(hB:∀x,Tendsto (fun n=>A n x) atTop (𝓝 (B x))):
    B∈groupVN Γ:=by
  change B∈(groupVN Γ:Set (GroupOp Γ))
  rw [groupVN_carrier]
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  apply ContinuousLinearMap.ext
  intro x
  have h₁ : Tendsto (fun n=>T (A n x)) atTop (𝓝 (T (B x))):=
    (T.continuous.tendsto _).comp (hB x)
  have h₂:=hB (T x)
  have he:∀n,T (A n x)=A n (T x):=by
    intro n
    have H:=hA n
    change A n∈(groupVN Γ:Set (GroupOp Γ)) at H
    rw [groupVN_carrier] at H
    exact congrArg (fun C:GroupOp Γ=>C x) (Set.mem_centralizer_iff.mp H T hT)
  simp_rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₂

/-- Construct a true bounded strong limit on all of counting Hilbert
space, not just a coefficient-level candidate. -/
theorem exists_strongColumn_limit (A:ℕ→GroupOp Γ)(hA:∀n,A n∈groupVN Γ)
    (C:ℝ)(hC:0≤C)(hbound:∀n,‖A n‖≤C)
    (v:GroupHilbert Γ)(hv:Tendsto (fun n=>A n deltaIdentity) atTop (𝓝 v)):
    ∃B:GroupOp Γ,B∈groupVN Γ ∧ ‖B‖≤C ∧
      (∀x,Tendsto (fun n=>A n x) atTop (𝓝 (B x))) ∧ B deltaIdentity=v:=by
  choose b hb using fun x=>cauchySeq_tendsto_of_complete
    (strongColumn_cauchy A hA C hC hbound v hv x)
  let F:GroupHilbert Γ→ₗ[ℂ] GroupHilbert Γ:=
    {toFun:=b
     map_add':=fun x y=>tendsto_nhds_unique (hb (x+y)) (by simpa only [map_add] using (hb x).add (hb y))
     map_smul':=fun c x=>tendsto_nhds_unique (hb (c•x)) (by simpa only [map_smul,RingHom.id_apply] using (hb x).const_smul c)}
  have hF : ∀x,‖F x‖≤C*‖x‖:=by
    intro x
    exact le_of_tendsto (hb x |>.norm) (Eventually.of_forall (fun n=>
      ((A n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))))
  let B:=F.mkContinuous C hF
  have hh:∀x,Tendsto (fun n=>A n x) atTop (𝓝 (B x)):=hb
  exact ⟨B,groupVN_strong_closed A hA B hh,LinearMap.mkContinuous_norm_le _ hC hF,hh,
    tendsto_nhds_unique (hh deltaIdentity) hv⟩

end R587
