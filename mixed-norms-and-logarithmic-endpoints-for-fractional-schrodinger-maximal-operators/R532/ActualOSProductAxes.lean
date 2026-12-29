module
public import R532.ActualOSProductRow
public import R532.ActualOSProductTriple
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem osProduct_axes_diameter {δ d r:ℝ}(hδ:0 < δ)(hd:0 < d)(hd1:d ≤ 1)(hr:0 ≤ r)
    (u v:ℕ)(hu:δ*(u:ℝ) ≤ 1)(hSep:d ≤ |δ*(u:ℝ)-δ*(v:ℝ)|)(p q:ℤ × ℤ)
    (hU:|osProductProj δ u p-osProductProj δ u q| ≤ r*δ)
    (hV:|osProductProj δ v p-osProductProj δ v q| ≤ r*δ):
    |(p.1:ℝ)-(q.1:ℝ)| ≤ 3*r/d ∧ |(p.2:ℝ)-(q.2:ℝ)| ≤ 3*r/d:=by
  let x:ℝ:=(p.1:ℝ)-(q.1:ℝ)
  let y:ℝ:=(p.2:ℝ)-(q.2:ℝ)
  have hU' : |x*(δ*(u:ℝ))+y| ≤ r:=by
    have H:osProductProj δ u p-osProductProj δ u q=δ*(x*(δ*(u:ℝ))+y):=by dsimp[osProductProj,x,y];ring
    rw [H,abs_mul,abs_of_pos hδ] at hU
    exact le_of_mul_le_mul_left (by nlinarith only [hU]) hδ
  have hV' : |x*(δ*(v:ℝ))+y| ≤ r:=by
    have H:osProductProj δ v p-osProductProj δ v q=δ*(x*(δ*(v:ℝ))+y):=by dsimp[osProductProj,x,y];ring
    rw [H,abs_mul,abs_of_pos hδ] at hV
    exact le_of_mul_le_mul_left (by nlinarith only [hV]) hδ
  have hX:|x| ≤ 2*r/d:=by
    have H: |x*(δ*(u:ℝ)-δ*(v:ℝ))| ≤ 2*r:=by
      rw [show x*(δ*(u:ℝ)-δ*(v:ℝ))=(x*(δ*(u:ℝ))+y)-(x*(δ*(v:ℝ))+y) by ring]
      linarith only [abs_sub (x*(δ*(u:ℝ))+y) (x*(δ*(v:ℝ))+y),hU',hV']
    rw [abs_mul] at H
    apply (le_div_iff₀ hd).2
    exact (mul_le_mul_of_nonneg_left hSep (abs_nonneg _)).trans H
  have hY:|y| ≤ r+2*r/d:=by
    rw [show y=(x*(δ*(u:ℝ))+y)-x*(δ*(u:ℝ)) by ring]
    have H: |x*(δ*(u:ℝ))| ≤ 2*r/d:=by
      rw [abs_mul,abs_of_nonneg (by positivity:0 ≤ δ*(u:ℝ))]
      exact (mul_le_mul_of_nonneg_left hu (abs_nonneg x)).trans (by simpa using hX)
    linarith only [abs_sub (x*(δ*(u:ℝ))+y) (x*(δ*(u:ℝ))),hU',H]
  have hrd:r ≤ r/d:=(le_div_iff₀ hd).2 (by nlinarith only [mul_le_mul_of_nonneg_left hd1 hr])
  rw [show 2*r/d=2*(r/d) by ring] at hX hY
  rw [show 3*r/d=3*(r/d) by ring]
  exact ⟨hX.trans (by linarith only [hrd,hr,show 0 ≤ r/d by positivity]),hY.trans (by linarith only [hrd])⟩

theorem osProduct_pair_image_bound (A:Finset (ℤ × ℤ))(R:ℝ)(hR:0 ≤ R)
    (h:∀p∈A,∀q∈A,|(p.1:ℝ)-(q.1:ℝ)| ≤ R ∧ |(p.2:ℝ)-(q.2:ℝ)| ≤ R):
    (A.card:ℝ) ≤ (R+1)^2:=by
  let X:=A.image Prod.fst
  let Y:=A.image Prod.snd
  have hX:(X.card:ℝ) ≤ R+1:=by
    apply oswInteger_diameter_card _ hR
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    exact (h p hp q hq).1
  have hY:(Y.card:ℝ) ≤ R+1:=by
    apply oswInteger_diameter_card _ hR
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    exact (h p hp q hq).2
  have hSub:A⊆X ×ˢ Y:=fun p hp=>Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  have HC:(A.card:ℝ) ≤ (X.card:ℝ)*(Y.card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans_eq (Finset.card_product X Y)
  exact HC.trans (by rw [pow_two];gcongr)

theorem osProduct_axes_fiber {β:Type*}{δ d r:ℝ}(hδ:0 < δ)(hd:0 < d)(hd1:d ≤ 1)(hr:0 ≤ r)
    (u v:ℕ)(hu:δ*(u:ℝ) ≤ 1)(hSep:d ≤ |δ*(u:ℝ)-δ*(v:ℝ)|)
    (S:Finset (ℤ × ℤ))(f:(ℤ × ℤ)→β)
    (hEq:∀p∈S,∀q∈S,f p=f q→
      |osProductProj δ u p-osProductProj δ u q| ≤ r*δ ∧
      |osProductProj δ v p-osProductProj δ v q| ≤ r*δ):
    (S.card:ℝ) ≤ (3*r/d+1)^2*((S.image f).card:ℝ):=by
  let F(z:β):Finset (ℤ × ℤ):= S.filter (fun p=>f p=z)
  have hC(z:β):(F z).card ≤ (3*r/d+1)^2:=by
    apply osProduct_pair_image_bound (F z) (3*r/d) (by positivity)
    intro p hp q hq
    obtain ⟨hp',hpz⟩:=Finset.mem_filter.mp hp
    obtain ⟨hq',hqz⟩:=Finset.mem_filter.mp hq
    obtain ⟨h1,h2⟩:=hEq p hp' q hq' (hpz.trans hqz.symm)
    exact osProduct_axes_diameter hδ hd hd1 hr u v hu hSep p q h1 h2
  have hSub:S⊆(S.image f).biUnion F:=fun p hp=>Finset.mem_biUnion.mpr ⟨f p,Finset.mem_image_of_mem _ hp,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have H:(S.card:ℝ) ≤ ∑z∈S.image f,((F z).card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  exact H.trans ((Finset.sum_le_sum (fun z _=>hC z)).trans_eq (by simp [mul_comm]))

end
end R532
