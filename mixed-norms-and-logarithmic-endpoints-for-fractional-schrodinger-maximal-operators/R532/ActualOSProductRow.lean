module
public import R532.ActualSPRuzsaTriangle
public import R532.ActualOSProductIntersection
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def osProductProj (δ:ℝ)(y:ℕ)(p:ℤ × ℤ):ℝ :=
  δ*(p.1:ℝ)*(δ*(y:ℝ))+δ*(p.2:ℝ)

theorem osProduct_nat_interval_card (A:Finset ℕ)(z r:ℝ)(hr:0 ≤ r):
    ((A.filter (fun x:ℕ=>|(x:ℝ)-z| ≤ r)).card:ℝ) ≤ 2*r+1:=by
  let B:Finset ℤ:=(A.filter (fun x:ℕ=>|(x:ℝ)-z| ≤ r)).image Int.ofNat
  have hB:B.card=(A.filter (fun x:ℕ=>|(x:ℝ)-z| ≤ r)).card:=
    Finset.card_image_of_injective _ Int.ofNat_injective
  rw [←hB]
  apply oswInteger_diameter_card B (by positivity)
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
  have hx':|(x:ℝ)-z| ≤ r:=(Finset.mem_filter.mp hx).2
  have hy':|(y:ℝ)-z| ≤ r:=(Finset.mem_filter.mp hy).2
  change |(x:ℝ)-(y:ℝ)| ≤ 2*r
  linarith only [abs_sub_le (x:ℝ) z (y:ℝ),hx',show |z-(y:ℝ)| ≤ r by rwa [abs_sub_comm]]

theorem osProduct_row_subset {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n){y:ℕ}(hy:y∈D.Y):
    D.row y⊆D.tubes:=fun _ hp=>Finset.mem_biUnion.mpr ⟨y,hy,hp⟩

theorem osProduct_row_multiplicity {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n){y:ℕ}(hy:y∈D.Y)(p:ℤ × ℤ):
    (((D.X y).filter (fun x=>p∈D.R y x)).card:ℝ) ≤ 5:=by
  let δ:=spPowDelta n
  have hδ:=spPowDelta_pos n
  let z:=osProductProj δ y p/δ
  have hSub:(D.X y).filter (fun x=>p∈D.R y x)⊆(D.X y).filter (fun x:ℕ=>|(x:ℝ)-z| ≤ 2):=by
    intro x hx
    obtain ⟨hx',hp⟩:=Finset.mem_filter.mp hx
    have H:=D.R_residual y hy x hx' p hp
    change |osProductProj δ y p-δ*(x:ℝ)| ≤ 2*δ at H
    refine Finset.mem_filter.mpr ⟨hx',?_⟩
    rw [abs_sub_comm]
    change |osProductProj δ y p/δ-(x:ℝ)| ≤ 2
    -- use absolute value with positive δ
    apply le_of_mul_le_mul_right _ hδ
    rw [show |osProductProj δ y p/δ-(x:ℝ)| * δ=|osProductProj δ y p-δ*(x:ℝ)| by
        calc
          _ = |(osProductProj δ y p/δ-(x:ℝ))*δ| := by rw [abs_mul,abs_of_pos hδ]
          _ = _ := by congr 1;field_simp [show δ≠0 from hδ.ne']]
    exact H
  have H : (((D.X y).filter (fun x=>p∈D.R y x)).card:ℝ) ≤ 
      ((D.X y).filter (fun x:ℕ=>|(x:ℝ)-z| ≤ 2)).card:=by exact_mod_cast Finset.card_le_card hSub
  exact H.trans (by simpa only [show (2:ℝ)*2+1=5 by norm_num] using osProduct_nat_interval_card (D.X y) z 2 (by norm_num))

theorem osProduct_row_lower {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n){y:ℕ}(hy:y∈D.Y):
    (spPowDelta n)^(-s+ε)*(spPowDelta n)^(-s+ε)/5 ≤ ((D.row y).card:ℝ):=by
  let U:=D.row y
  let δ:=spPowDelta n
  have hδ:=spPowDelta_pos n
  have hEq:(∑x∈D.X y,((D.R y x).card:ℝ))=
      ∑p∈U,(((D.X y).filter (fun x=>p∈D.R y x)).card:ℝ):=by
    have H(x:ℕ)(hx:x∈D.X y):D.R y x⊆U:=fun p hp=>Finset.mem_biUnion.mpr ⟨x,hx,hp⟩
    have he(x:ℕ)(hx:x∈D.X y):D.R y x=U.filter (fun p=>p∈D.R y x):=by ext p;simp only [Finset.mem_filter];exact ⟨fun h=>⟨H x hx h,h⟩,And.right⟩
    calc
      _=∑x∈D.X y,((U.filter (fun p=>p∈D.R y x)).card:ℝ):=Finset.sum_congr rfl (fun x hx=>by rw [←he x hx])
      _=_:=by simp_rw [bsgCard_filter_real];exact Finset.sum_comm
  have hLow:δ^(-s+ε)*δ^(-s+ε) ≤ ∑x∈D.X y,((D.R y x).card:ℝ):=by
    calc
      _ ≤ ((D.X y).card:ℝ)*δ^(-s+ε):=mul_le_mul_of_nonneg_right (D.X_pos y hy) (Real.rpow_nonneg hδ.le _)
      _=∑_x∈D.X y,δ^(-s+ε):=by simp
      _ ≤ _:=Finset.sum_le_sum (D.R_pos y hy)
  have hU:(∑x∈D.X y,((D.R y x).card:ℝ)) ≤ 5*(U.card:ℝ):=by
    rw [hEq]
    calc
      _ ≤ ∑_p∈U,(5:ℝ):=Finset.sum_le_sum (fun p _=>osProduct_row_multiplicity D hy p)
      _=_:=by simp [mul_comm]
  exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hLow,hU])

theorem osProduct_row_projection_count {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n){y:ℕ}(hy:y∈D.Y):
    spN (spPowDelta n) ((D.row y).image (osProductProj (spPowDelta n) y)) ≤ 7*((D.X y).card:ℝ):=by
  let δ:=spPowDelta n
  let X:=spPhysicalGrid δ (D.X y)
  let V:=(D.row y).image (osProductProj δ y)
  have hδ:=spPowDelta_pos n
  have hN:spNear δ 2 V X:=by
    intro u hu
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨x,hx,hpx⟩:=Finset.mem_biUnion.mp hp
    refine ⟨δ*x,Finset.mem_image_of_mem (fun x:ℕ=>δ*(x:ℝ)) hx,?_⟩
    exact D.R_residual y hy x hx p hpx
  have H:=spNear_grid_bound hδ (by norm_num:0 ≤ (2:ℝ)) hN
  rw [spPhysicalGrid_count hδ] at H
  norm_num at H
  exact H

end
end R532
