module
public import R532.OS29.UniformRows

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem bad_cost_degree {α:Type*}(U:Finset α)(degree cost:α→ℝ){L E F:ℝ}
    (hL:0<L)(hE:0<E)(hF:0<F)
    (hd:∀u∈U,0≤degree u)(hc:∀u∈U,0≤cost u)
    (hSq:∑u∈U,degree u^2≤E)(hCost:∑u∈U,cost u≤F):
    ∑u∈U.filter (fun u=>16*F*E/L^2<cost u),degree u≤L/4:=by
  let B:=U.filter (fun u=>16*F*E/L^2<cost u)
  let T:=16*F*E/L^2
  have hT:0<T:=by positivity
  have hcard:(B.card:ℝ)*T≤F:=by
    calc
      _ = ∑u∈B,T:=by simp [nsmul_eq_mul]
      _ ≤ ∑u∈B,cost u:=Finset.sum_le_sum fun u hu=>(Finset.mem_filter.mp hu).2.le
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u hu _=>hc u hu)).trans hCost
  have hC:(B.card:ℝ)*E≤(L/4)^2:=by
    have h:0<L^2:=sq_pos_of_pos hL
    dsimp [T] at hcard
    have hh: (B.card:ℝ)*(16*F*E)≤F*L^2:=by
      rwa [←mul_div_assoc,div_le_iff₀ h] at hcard
    apply (mul_le_mul_iff_left₀ hF).mp
    nlinarith
  have hcs: (∑u∈B,degree u)^2≤(L/4)^2:=by
    calc
      _ ≤ (B.card:ℝ)*(∑u∈B,degree u^2):=sq_sum_le_card_mul_sum_sq
      _ ≤ (B.card:ℝ)*E:=mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u hu _=>sq_nonneg _)).trans hSq) (by positivity)
      _ ≤ _:=hC
  have hSum:0≤∑u∈B,degree u:=Finset.sum_nonneg fun u hu=>hd u (Finset.mem_filter.mp hu).1
  nlinarith [sq_nonneg ((∑u∈B,degree u)-L/4)]

/-- Simultaneously remove the fine-tube-heavy and fiber-energy-heavy
columns. The retained actual column has the claimed number of points. -/
theorem select_common_column {α:Type*}(U:Finset α)(hU:U.Nonempty)
    (degree fine energy:α→ℝ){L E F G:ℝ}(hL:0<L)(hE:0<E)(hF:0<F)(hG:0<G)
    (hd:∀u∈U,0≤degree u)(hf:∀u∈U,0≤fine u)(hg:∀u∈U,0≤energy u)
    (hDegree:L≤∑u∈U,degree u)(hSq:∑u∈U,degree u^2≤E)
    (hFine:∑u∈U,fine u≤F)(hEnergy:∑u∈U,energy u≤G):
    ∃u∈U,L/(2*U.card)≤degree u ∧ fine u≤16*F*E/L^2 ∧ energy u≤16*G*E/L^2:=by
  let V:=U.filter (fun u=>fine u≤16*F*E/L^2 ∧ energy u≤16*G*E/L^2)
  let B:=U.filter (fun u=>¬(fine u≤16*F*E/L^2 ∧ energy u≤16*G*E/L^2))
  have hpart:∑u∈V,degree u+∑u∈B,degree u=∑u∈U,degree u:=
    Finset.sum_filter_add_sum_filter_not U (fun u=>fine u≤16*F*E/L^2∧energy u≤16*G*E/L^2) degree
  have hB:∑u∈B,degree u≤L/2:=by
    let B₁:=U.filter (fun u=>16*F*E/L^2<fine u)
    let B₂:=U.filter (fun u=>16*G*E/L^2<energy u)
    have hsub:B⊆B₁∪B₂:=by
      intro u hu
      obtain ⟨hu',hbad⟩:=Finset.mem_filter.mp hu
      simp only [not_and_or,not_le] at hbad
      rw [Finset.mem_union]
      exact hbad.imp (fun h=>Finset.mem_filter.mpr ⟨hu',h⟩) (fun h=>Finset.mem_filter.mpr ⟨hu',h⟩)
    have h1:=bad_cost_degree U degree fine hL hE hF hd hf hSq hFine
    have h2:=bad_cost_degree U degree energy hL hE hG hd hg hSq hEnergy
    have hn:∀u∈B₁∪B₂,0≤degree u:=by
      intro u hu; rcases Finset.mem_union.mp hu with hu|hu <;> exact hd u (Finset.mem_filter.mp hu).1
    calc
      _ ≤ ∑u∈B₁∪B₂,degree u:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _=>hn u hu)
      _ ≤ (∑u∈B₁,degree u)+(∑u∈B₂,degree u):=by
        have hDisj:Disjoint (B₁ \ B₂) B₂:=Finset.disjoint_left.mpr fun u hu hu'=> (Finset.mem_sdiff.mp hu).2 hu'
        rw [show B₁∪B₂=(B₁ \ B₂)∪B₂ by ext u; simp only [Finset.mem_union,Finset.mem_sdiff]; tauto,
          Finset.sum_union hDisj]
        exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun u hu _=>hd u (Finset.mem_filter.mp hu).1)) _
      _ ≤ _:=by linarith
  have hVmass:L/2≤∑u∈V,degree u:=by linarith
  have hV:V.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hVmass
    linarith
  obtain ⟨u,hu,hmax⟩:=Finset.exists_max_image V degree hV
  have hs:∑u'∈V,degree u'≤(U.card:ℝ)*degree u:=by
    calc
      _ ≤ ∑u'∈V,degree u:=Finset.sum_le_sum hmax
      _ = (V.card:ℝ)*degree u:=by simp [nsmul_eq_mul]
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
        (hd u (Finset.mem_filter.mp hu).1)
  have hUp:0<(U.card:ℝ):=by exact_mod_cast hU.card_pos
  refine ⟨u,(Finset.mem_filter.mp hu).1,?_,(Finset.mem_filter.mp hu).2.1,(Finset.mem_filter.mp hu).2.2⟩
  apply (div_le_iff₀ (by positivity : 0<2*(U.card:ℝ))).2
  linarith [hVmass.trans hs]

/-- The actual common coarse tube, with true regularized (t-s) fiber
energy and actual fine tube count. -/
theorem actual_common_coarse_tube (n:ℕ){s τ t A B C M m F:ℝ}
    (hs:0≤s)(hτ:0≤τ)(hst:s+τ≤t)(hA:1≤A)(hB:0<B)(hC:1≤C)(hm:0<m)(hM:0<M)(hF:0<F)
    (P:Finset GridPoint)(hP0:P.Nonempty)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (fine:TubeLabel→ℕ)(hFine:∑T∈U,(fine T:ℝ)≤F)
    (hP:pointNC (delta n) t B P)(hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta n) s A (rows p))
    (hrow:∀p∈P,m≤(rows p).card∧(rows p).card≤M)
    (hinc:∀p∈P,∀T∈rows p,incidence (delta n) C p T∧|gridX (delta n) T|≤1):
    let E:=A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^s)*(P.card:ℝ)^2
    let G:=A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^(s+τ))*(P.card:ℝ)^2
    let L:=m*P.card
    ∃T∈U, L/(2*U.card)≤(fiber P rows T).card ∧
      (fine T:ℝ)≤16*F*E/L^2 ∧
      (∑p∈fiber P rows T,∑q∈fiber P rows T,positiveWeight (delta n) τ (gridDist (delta n) p q))≤16*G*E/L^2:=by
  dsimp only
  let E:=A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^s)*(P.card:ℝ)^2
  let G:=A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^(s+τ))*(P.card:ℝ)^2
  let L:=m*P.card
  have hPp:0<(P.card:ℝ):=by exact_mod_cast hP0.card_pos
  have hUp:U.Nonempty:=by
    obtain ⟨p,hp⟩:=hP0
    have hrowp:0<((rows p).card:ℝ):=hm.trans_le (hrow p hp).1
    obtain ⟨T,hT⟩:=Finset.card_pos.mp (by exact_mod_cast hrowp : 0<(rows p).card)
    exact ⟨T,hsub p hp hT⟩
  have hL:0<L:=by positivity [hm,hPp]
  have hEp:0<E:=by dsimp [E]; positivity [delta_pos n,hPp]
  have hGp:0<G:=by dsimp [G]; positivity [delta_pos n,hPp]
  let degree:=fun T=>((fiber P rows T).card:ℝ)
  let energy:=fun T=>∑p∈fiber P rows T,∑q∈fiber P rows T,positiveWeight (delta n) τ (gridDist (delta n) p q)
  have hDeg:L≤∑T∈U,degree T:=by
    rw [fiber_card_sum P U rows hsub]
    simpa [L,nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (s:=P)
      (f:=fun _=>m) (g:=fun p=>((rows p).card:ℝ)) (fun p hp=>(hrow p hp).1)
  have hs0: s≤t:=by linarith
  have hEbound:=actual_fiber_energy n hs (le_refl (0:ℝ)) (show s+0≤t by simpa using hs0) hA hB.le hC hM.le
    P U rows hP hD hsub hNC (fun p hp=>(hrow p hp).2) hinc
  have hSq:∑T∈U,degree T^2≤E:=by
    simpa [degree,E,positiveWeight,Finset.sum_const,nsmul_eq_mul,pow_two] using hEbound
  have hEnergy:∑T∈U,energy T≤G:=actual_fiber_energy n hs hτ hst hA hB.le hC hM.le P U rows hP hD hsub hNC
    (fun p hp=>(hrow p hp).2) hinc
  exact select_common_column U hUp degree (fun T=>(fine T:ℝ)) energy hL hEp hF hGp
    (fun T hT=>by dsimp [degree]; positivity) (fun T hT=>by positivity)
    (fun T hT=>Finset.sum_nonneg fun p hp=>Finset.sum_nonneg fun q hq=>positiveWeight_nonneg (delta_pos n) _ _)
    hDeg hSq hFine hEnergy

end
end R532.OS29
