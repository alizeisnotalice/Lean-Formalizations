module
public import R532.ActualOSProductRuzsaTransfer
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem osAxisSet_near_row {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n){y:ℕ}(hy:y∈D.Y):
    ∀z∈osAxisSet (spPowDelta n) y (D.row y),∃x∈D.X y,|z-spPowDelta n*(x:ℝ)| ≤ 3*spPowDelta n:=by
  let δ:=spPowDelta n
  have hδ:=spPowDelta_pos n
  intro z hz
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨x,hx,hpx⟩:=Finset.mem_biUnion.mp hp
  refine ⟨x,hx,?_⟩
  have H:=D.R_residual y hy x hx p hpx
  change |osProductProj δ y p-δ*(x:ℝ)| ≤ 2*δ at H
  have H2:=osSnap_error hδ (osProductProj δ y p)
  change |δ*(spFloor δ (osProductProj δ y p):ℝ)-δ*(x:ℝ)| ≤ 3*δ
  linarith only [H,H2,abs_sub_le (δ*(spFloor δ (osProductProj δ y p):ℝ)) (osProductProj δ y p) (δ*(x:ℝ))]

theorem osGridInterval_count {δ r:ℝ}(hδ:0 < δ)(hr:0 ≤ r)(X:Finset ℝ)(hX:spIsGrid δ X)(a:ℝ):
    ((X.filter (fun z=>|z-a| ≤ r*δ)).card:ℝ) ≤ 2*r+1:=by
  let F:=X.filter (fun z=>|z-a| ≤ r*δ)
  have hF:spIsGrid δ F:=spIsGrid_mono hX (Finset.filter_subset _ _)
  rw [←spIsGrid_card hδ hF]
  unfold spN
  apply oswInteger_diameter_card _ (by positivity)
  intro z hz t ht
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ht
  have hx':|x-a| ≤ r*δ:=(Finset.mem_filter.mp hx).2
  have hy':|y-a| ≤ r*δ:=(Finset.mem_filter.mp hy).2
  obtain ⟨sx,rfl⟩:=hF x hx
  obtain ⟨sy,rfl⟩:=hF y hy
  rw [spGrid_floor_mul hδ,spGrid_floor_mul hδ]
  have H: |δ*(sx:ℝ)-δ*(sy:ℝ)| ≤ 2*r*δ:=by
    linarith only [abs_sub_le (δ*(sx:ℝ)) a (δ*(sy:ℝ)),hx',show |a-δ*(sy:ℝ)| ≤ r*δ by rwa [abs_sub_comm]]
  rw [←mul_sub,abs_mul,abs_of_pos hδ] at H
  exact le_of_mul_le_mul_left (by linarith only [H]) hδ

theorem osAxisSet_local_count {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n)(hs:0 < s)(hs1:s ≤ 1)
    {y:ℕ}(hy:y∈D.Y){X:Finset ℝ}(hX:X⊆osAxisSet (spPowDelta n) y (D.row y))
    {z:ℝ}(hz:z∈X){r:ℝ}(hr:spPowDelta n ≤ r):
    ((X.filter (fun t=>|z-t| ≤ r)).card:ℝ) ≤ 
      49*(spPowDelta n)^(-ε)*r^s*((D.X y).card:ℝ):=by
  let δ:=spPowDelta n
  have hδ:=spPowDelta_pos n
  have hr0:0 < r:=hδ.trans_le hr
  obtain ⟨x₀,hx₀,hNear⟩:=osAxisSet_near_row D hy z (hX hz)
  let F:=X.filter (fun t=>|z-t| ≤ r)
  let U:Finset ℕ:=(D.X y).filter (fun x:ℕ=>|δ*(x₀:ℝ)-δ*(x:ℝ)| ≤ 7*r)
  let I(x:ℕ):Finset ℝ:=X.filter (fun t=>|t-δ*(x:ℝ)| ≤ 3*δ)
  have hSub:F⊆U.biUnion I:=by
    intro t ht
    obtain ⟨htX,htD⟩:=Finset.mem_filter.mp ht
    obtain ⟨x,hx,htx⟩:=osAxisSet_near_row D hy t (hX htX)
    have hU:|δ*(x₀:ℝ)-δ*(x:ℝ)| ≤ 7*r:=by
      linarith only [abs_sub_le (δ*(x₀:ℝ)) z (δ*(x:ℝ)),abs_sub_le z t (δ*(x:ℝ)),htD,htx,hr,
        show |δ*(x₀:ℝ)-z| ≤ 3*δ by rwa [abs_sub_comm]]
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hU⟩,Finset.mem_filter.mpr ⟨htX,htx⟩⟩
  have hGrid:spIsGrid δ X:=spIsGrid_mono (spIsGrid_axis δ y _) hX
  have hI(x:ℕ):((I x).card:ℝ) ≤ 7:=by
    simpa only [show (2:ℝ)*3+1=7 by norm_num] using osGridInterval_count hδ (by norm_num:0 ≤ (3:ℝ)) X hGrid (δ*(x:ℝ))
  have hCount:(F.card:ℝ) ≤ 7*(U.card:ℝ):=by
    have H:(F.card:ℝ) ≤ ∑x∈U,((I x).card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    exact H.trans ((Finset.sum_le_sum (fun x _=>hI x)).trans_eq (by simp [mul_comm]))
  have hU:(U.card:ℝ) ≤ δ^(-ε)*(7*r)^s*((D.X y).card:ℝ):=
    D.X_nc y hy (7*r) (by linarith only [hr,hr0]) x₀ hx₀
  have h7:(7:ℝ)^s ≤ 7:=by calc
    _≤(7:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
    _=_:=Real.rpow_one _
  calc
    _ ≤ 7*(U.card:ℝ):=hCount
    _ ≤ 7*(δ^(-ε)*(7*r)^s*((D.X y).card:ℝ)):=mul_le_mul_of_nonneg_left hU (by norm_num)
    _=7*((7:ℝ)^s)*(δ^(-ε)*r^s*((D.X y).card:ℝ)):=by rw [Real.mul_rpow (by norm_num) hr0.le];ring
    _ ≤ 7*7*(δ^(-ε)*r^s*((D.X y).card:ℝ)):=by gcongr <;> first | apply Real.rpow_nonneg hδ.le | positivity
    _=_:=by ring

theorem osAxisSet_bounded {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n){y:ℕ}(hy:y∈D.Y):
    ∀z∈osAxisSet (spPowDelta n) y (D.row y),z∈Icc (-3:ℝ) 7:=by
  let δ:=spPowDelta n
  have hδ:=spPowDelta_pos n
  have hδ1:δ ≤ 1:=by unfold δ spPowDelta;exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  intro z hz
  obtain ⟨x,hx,hD⟩:=osAxisSet_near_row D hy z hz
  have hx4:x < 4*2^n:=Finset.mem_range.mp (D.X_box y hy hx)
  have hX:δ*(x:ℝ) < 4:=by
    have H: (x:ℝ) < 4*(2:ℝ)^n:=by exact_mod_cast hx4
    have H':=mul_lt_mul_of_pos_left H hδ
    have hEq:δ*(4*(2:ℝ)^n)=4:=by dsimp[δ,spPowDelta];field_simp
    exact H'.trans_eq hEq
  have hx0:0 ≤ δ*(x:ℝ):=mul_nonneg hδ.le (by positivity)
  obtain ⟨h1,h2⟩:=abs_le.mp hD
  exact ⟨by linarith only [h1,hx0,hδ1],by linarith only [h2,hX,hδ1]⟩

end
end R532
