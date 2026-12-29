module
public import R532.ActualParabolaIrregularCaps

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

@[simp] theorem mass6_zero:mass6 (0:Packet)=0:=by
  simp [mass6,packetNorm]

/-- Literal CFJLZ parabola cap family, with actual arbitrary separated
centers and cap thickness, Lebesgue measure and complex Schwartz
functions. The constants depend only on aperture, thickness,
separation and the requested subpower exponent, never on L or K. -/
theorem actual_CFJLZ_parabola_L6 {R Q sep ρ:ℝ}
    (hR:0 ≤ R)(hQ:0 ≤ Q)(hsep:0 <sep)(hρ:0 <ρ):
    ∃A:ℝ,0 <A ∧ ∀(n:ℕ){ι:Type*}(S:Finset ι)(c:ι → ℝ)(f:ι → Packet),
      (∀i ∈ S,∀j ∈ S,i ≠ j → sep*gridWidth 1 n ≤ |c i-c j|)  → 
      (∀i ∈ S,Function.support (fun x:Plane=>𝓕 (f i) x) ⊆ localizedCap R Q (gridWidth 1 n) (c i))  → 
      energy6 (∑i ∈ S,f i) ≤ A*(2:ℝ)^(ρ*(n:ℝ))*(∑i ∈ S,mass6 (f i))^3:=by
  classical
  let C:=localizedAperture R Q
  have hC:0 ≤ C:=by unfold C localizedAperture; positivity
  obtain ⟨A,hA,hgrid⟩:=actual_parabola_dyadic_L6 hC hρ
  obtain ⟨B,hB⟩:=exists_nat_ge (2*(R+1)/sep)
  let P:ℝ:=(B+1:ℕ)
  refine ⟨A*P^3,by unfold P; positivity,?_⟩
  intro n ι S c f hse hfreq
  let r:=gridWidth 1 n
  have hr:0 <r:=gridWidth_pos (by norm_num:0 <(1:ℝ)) n
  let T:=S.filter fun i=>f i ≠ 0
  have hTS:T ⊆ S:=Finset.filter_subset _ _
  have hnon:∀i ∈ T,∃x:Plane,𝓕 (f i) x ≠ 0:=
    fun i hi=>forwardFreq_nonempty (Finset.mem_filter.mp hi).2
  let rep:=fun i=>if h:i ∈ T then Classical.choose (hnon i h) else (0:Plane)
  have hrep:∀i ∈ T,rep i ∈ localizedCap R Q r (c i):=by
    intro i hi
    have he:𝓕 (f i) (rep i) ≠ 0:=by
      unfold rep
      rw [dif_pos hi]
      exact Classical.choose_spec (hnon i hi)
    exact hfreq i (hTS hi) he
  let b:=fun i=>capBucket n (rep i 0)
  have hbucket:∀i ∈ T,b i ∈ Finset.range (2^n):=by
    intro i hi
    exact Finset.mem_range.mpr (capBucket_bound n (hrep i hi).1).1
  let F:=fun j=>∑i ∈ T.filter (fun i=>b i=j),f i
  have hdist:∀i ∈ T, |c i-gridCenter (-1/2) 1 n (b i)| ≤ (R+1)*r:=by
    intro i hi
    have hi':=hrep i hi
    have hd:|rep i 0-gridCenter (-1/2) 1 n (b i)| ≤ r:=(capBucket_bound n hi'.1).2
    have e:c i-gridCenter (-1/2) 1 n (b i)=
        -(rep i 0-c i)+(rep i 0-gridCenter (-1/2) 1 n (b i)):=by ring
    rw [e]
    calc
      _  ≤  |-(rep i 0-c i)|+|rep i 0-gridCenter (-1/2) 1 n (b i)|:=abs_add_le _ _
      _  ≤  R*r+r:=by rw [abs_neg]; exact add_le_add hi'.2.2 hd
      _ = _:=by ring
  have hcap:gridForwardSupport C (-1/2) 1 n F:=by
    intro j hj
    apply forwardFreq_sum
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiT,hij⟩
    have hd:|rep i 0-gridCenter (-1/2) 1 n (b i)| ≤ r:=(capBucket_bound n (hrep i hiT).1).2
    rw [hij] at hd
    exact (hfreq i (hTS hiT)).trans
      (localizedCap_subset_bucket hR hQ hr (hrep i hiT) hd)
  have hc:∀j:ℕ,(T.filter fun i=>b i=j).card ≤ B+1:=by
    intro j
    let d:=gridCenter (-1/2) 1 n j
    let a:=d-(R+1)*r
    let z:=d+(R+1)*r
    have hδ:0 <sep*r:=mul_pos hsep hr
    have hBB:z-a ≤ (sep*r)*(B:ℝ):=by
      have hh:2*(R+1) ≤ sep*(B:ℝ):=(div_le_iff₀ hsep).mp hB |>.trans_eq (by ring)
      have hh':=mul_le_mul_of_nonneg_right hh hr.le
      unfold z a
      nlinarith
    apply real_separated_card (T.filter fun i=>b i=j) c hδ hBB
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiT,hij⟩
      have hh:=hdist i hiT
      rw [hij] at hh
      rcases abs_le.mp hh with ⟨hlo,hhi⟩
      exact ⟨by unfold a d; linarith,by unfold z d; linarith⟩
    · intro i hi j' hj hij
      exact hse i (hTS (Finset.mem_filter.mp hi).1) j' (hTS (Finset.mem_filter.mp hj).1) hij
  have hsumF:(∑j ∈ Finset.range (2^n),F j)=∑i ∈ T,f i:=
    Finset.sum_fiberwise_of_maps_to hbucket f
  have hsumT:(∑i ∈ T,f i)=∑i ∈ S,f i:=by
    apply Finset.sum_subset hTS
    intro i hi hn
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hi,hne⟩)
  have hmassT:(∑i ∈ T,mass6 (f i))=∑i ∈ S,mass6 (f i):=by
    apply Finset.sum_subset hTS
    intro i hi hn
    have hz:f i=0:=by by_contra hne; exact hn (Finset.mem_filter.mpr ⟨hi,hne⟩)
    rw [hz,mass6_zero]
  have hsumM: (∑j ∈ Finset.range (2^n),mass6 (F j)) ≤ P*∑i ∈ S,mass6 (f i):=by
    calc
      _  ≤  ∑j ∈ Finset.range (2^n),P*∑i ∈ T.filter (fun i=>b i=j),mass6 (f i):=by
        apply Finset.sum_le_sum
        intro j hj
        apply (mass6_trivial _ f).trans
        exact mul_le_mul_of_nonneg_right (by unfold P; exact_mod_cast hc j)
          (Finset.sum_nonneg fun i hi=>mass6_nonneg _)
      _ = _:=by rw [←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to hbucket,hmassT]
  have h:=hgrid (-1/2) 1 (by norm_num) n F hcap
  rw [hsumF,hsumT] at h
  apply h.trans
  have hh:=pow_le_pow_left₀ (Finset.sum_nonneg fun j hj=>mass6_nonneg _) hsumM 3
  calc
    _  ≤  A*(2:ℝ)^(ρ*(n:ℝ))*(P*∑i ∈ S,mass6 (f i))^3:=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _:=by ring

/-- CFJLZ formula at its literal large power-of-two scale L=2^n:
R₂ L⁻² vertical thickness, R L⁻¹ horizontal width, and sep L⁻¹
separation. This is the actual unweighted analytic inequality in Lemma 2.7. -/
theorem actual_CFJLZ_parabola_literal {R R₂ sep ρ:ℝ}
    (hR:0 ≤ R)(hR₂:0 ≤ R₂)(hsep:0 <sep)(hρ:0 <ρ):
    ∃A:ℝ,0 <A ∧ ∀(n:ℕ)(L:ℝ),L=(2:ℝ)^n → ∀{ι:Type*}
      (S:Finset ι)(c:ι → ℝ)(Y:ι → Packet),
      (∀i ∈ S,∀j ∈ S,i ≠ j → sep/L ≤ |c i-c j|)  → 
      (∀i ∈ S,Function.support (fun x:Plane=>𝓕 (Y i) x) ⊆ 
        {x | |x 0| ≤ 1/4 ∧ |x 1-(x 0)^2| ≤ R₂/L^2 ∧ |x 0-c i| ≤ R/L})  → 
      (∫x,‖(∑i ∈ S,Y i) x‖^6) ≤ 
        A*L^ρ*(∑i ∈ S,(lpNorm (fun x=>Y i x) 6 volume)^2)^3:=by
  obtain ⟨A,hA,h⟩:=actual_CFJLZ_parabola_L6 hR hR₂ hsep hρ
  refine ⟨A,hA,?_⟩
  intro n L hL ι S c Y hse hfreq
  subst L
  have hse':∀i ∈ S,∀j ∈ S,i ≠ j → sep*gridWidth 1 n ≤ |c i-c j|:=by
    intro i hi j hj hij
    simpa [gridWidth,div_eq_mul_inv] using hse i hi j hj hij
  have hfreq':∀i ∈ S,Function.support (fun x:Plane=>𝓕 (Y i) x) ⊆ localizedCap R R₂ (gridWidth 1 n) (c i):=by
    intro i hi x hx
    rcases hfreq i hi hx with ⟨h₁,h₂,h₃⟩
    refine ⟨h₁,?_,?_⟩
    · unfold gridWidth
      rwa [div_pow,one_pow,mul_one_div]
    · unfold gridWidth
      rwa [mul_one_div]
  have hh:=h n S c Y hse' hfreq'
  unfold energy6 mass6 packetNorm at hh
  rw [←Real.rpow_natCast_mul (by norm_num:0 ≤ (2:ℝ)),mul_comm (n:ℝ) ρ]
  exact hh

end
end R532.Decoupling
