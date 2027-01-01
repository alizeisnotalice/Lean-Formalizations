module
public import R604.ActualLemma22

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap Topology
noncomputable section

def substitutionPadW {n s b K:ℕ}(L:Fin s→ℕ)
    (W:Fin K→(i:Fin s)→Fin (L i)→Ambient n)(σ:Fin K)(i:Fin s)(a:Fin b):Ambient n:=
  if h:a.val<L i then W σ i ⟨a,h⟩ else 0

def substitutionPadC {s b K:ℕ}(L:Fin s→ℕ)
    (c:Fin K→(i:Fin s)→Fin (L i)→ℝ)(σ:Fin K)(i:Fin s)(a:Fin b):ℝ:=
  if h:a.val<L i then c σ i ⟨a,h⟩ else 0

theorem substitutionPad_sum {n s b K:ℕ}(L:Fin s→ℕ)(hL:∀i,L i≤b)
    (W:Fin K→(i:Fin s)→Fin (L i)→Ambient n)
    (c:Fin K→(i:Fin s)→Fin (L i)→ℝ)(σ:Fin K)(i:Fin s):
    ∑a:Fin b,substitutionPadC L c σ i a • substitutionPadW L W σ i a=
      ∑a:Fin (L i),c σ i a • W σ i a:=by
  let F:ℕ→Ambient n:=fun j=>if h:j<L i then c σ i ⟨j,h⟩ • W σ i ⟨j,h⟩ else 0
  have hF:∀a:Fin b,substitutionPadC L c σ i a • substitutionPadW L W σ i a=F a.val:=by
    intro a
    simp [substitutionPadC,substitutionPadW,F]
    split <;> simp
  simp_rw [hF,Fin.sum_univ_eq_sum_range F]
  rw [←Finset.sum_filter_add_sum_filter_not (s:=Finset.range b) (p:=fun j=>j<L i)]
  have hZero:(∑j∈(Finset.range b).filter (fun j=>¬j<L i),F j)=0:=by
    apply Finset.sum_eq_zero;intro j hj
    simp [F,(Finset.mem_filter.mp hj).2]
  rw [hZero,add_zero]
  have hEq:(Finset.range b).filter (fun j=>j<L i)=Finset.range (L i):=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h=>h.2,fun h=>⟨h.trans_le (hL i),h⟩⟩
  rw [hEq,←Fin.sum_univ_eq_sum_range F]
  apply Finset.sum_congr rfl
  intro a _
  simp [F,a.isLt]

theorem substitutionPad_good {n s b K:ℕ}(L:Fin s→ℕ)
    (V:Fin s→Ambient n)(W:Fin K→(i:Fin s)→Fin (L i)→Ambient n)
    (c:Fin K→(i:Fin s)→Fin (L i)→ℝ)(B:ℝ)(hB:0≤B)(ξ:Ambient n)
    (h:∃σ:Fin K,∀i a,|c σ i a*⟪ξ,W σ i a⟫_ℝ|≤B*|⟪ξ,V i⟫_ℝ|):
    ∃σ:Fin K,∀i (a:Fin b),|substitutionPadC L c σ i a*⟪ξ,substitutionPadW L W σ i a⟫_ℝ|≤B*|⟪ξ,V i⟫_ℝ|:=by
  obtain ⟨σ,hs⟩:=h
  refine ⟨σ,fun i a=>?_⟩
  by_cases ha:a.val<L i
  · simpa [substitutionPadC,substitutionPadW,ha] using hs i ⟨a,ha⟩
  · simp [substitutionPadC,substitutionPadW,ha,mul_nonneg hB (abs_nonneg _)]

theorem actual_lemma_2_2_uniform_sup {n s d K:ℕ}:
    ∃N:ℕ,∃C:ℝ,0<C∧∀{ι:Type*}(E:Finset ι)
      (I:ι→Fin K→Fin s→Finset (Fin d))(J:ι→Fin d→Fin K)
      (B:ℝ)(hB:1≤B)(w:ι→Fin d→Ambient (n+1))
      (c:ι→(Fin s→ℝ)→Fin d→ℝ)(f:AmbientL2 (n+1)),
      ∃R:({z // z∈E})→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀(z:{z // z∈E}) r,(actualBoundedMultiplier (actualAlternativeOperator (I z) (J z) B hB (w z) (c z r)) f:
          Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
        ∀ᵐx:Ambient (n+1)∂volume,
          (⨆z:({z // z∈E}),⨆r:Fin s→ℝ,⨆(_ : ∀i,0<r i),ENNReal.ofReal ‖R z r x‖)≤
            ENNReal.ofReal (C*B^N)*groupMaximal E w f x:=by
  obtain ⟨N,C,hC,H⟩:=actual_alternative_substitution_all_radii n s d K
  refine ⟨N,C,hC,fun E I J B hB w c f=>?_⟩
  obtain ⟨R,hR,h⟩:=H E I J B hB w c f
  refine ⟨R,hR,?_⟩
  filter_upwards [h] with x hx
  exact iSup_le fun z=>iSup_le fun r=>iSup_le fun _=>hx z r

end
end R604
