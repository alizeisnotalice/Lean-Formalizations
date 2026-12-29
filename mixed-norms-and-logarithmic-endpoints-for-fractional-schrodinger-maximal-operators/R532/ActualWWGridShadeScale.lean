module
public import R532.ActualWWGridShadeUniform
public import R532.ActualWWLocalIntervalNC
public import R532.ActualWWAllRadiusGamma

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

theorem ww_grid_shade_coordinate {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){i:ℕ}(hi:i∈H.S p):
    gridX (delta (m*N)) (H.F p i)=(H.q p:ℝ)+delta (m*N)*i:=by
  unfold gridX
  rw[H.F_slope p hp i hi,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have h:=delta_mul_base (m*N)
  rw[mul_add,show delta (m*N)*((H.q p:ℝ)*(gridBase (m*N):ℝ))=(H.q p:ℝ)*(delta (m*N)*(gridBase (m*N):ℝ)) by ring,h,mul_one]

theorem ww_grid_shade_inj {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P):
    Set.InjOn (H.F p) (↑(H.S p):Set ℕ):=by
  intro i hi j hj he
  have h1:=H.F_slope p hp i hi
  have h2:=H.F_slope p hp j hj
  have he':=(congrArg Prod.fst he)
  omega

theorem ww_grid_shade_indexKT {m N M:ℕ}{s A C β Γ:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P)
    (hKT:wwRowKT (delta (m*N)) β Γ (D.rows p)):
    ∀a r:ℝ,delta (m*N) ≤ r →
      (((H.S p).filter (fun i:ℕ=>|delta (m*N)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ Γ*(r/delta (m*N))^β:=by
  intro a r hr
  let V:=(H.S p).filter (fun i:ℕ=>|delta (m*N)*(i:ℝ)-a| ≤ r)
  have hImg:V.image (H.F p)⊆(D.rows p).filter (fun T=>|gridX (delta (m*N)) T-(a+(H.q p:ℝ))| ≤ r):=by
    intro T hT;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨hiS,hiR⟩:=Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨H.F_mem p hp i hiS,?_⟩
    rwa[ww_grid_shade_coordinate H hp hiS,show (H.q p:ℝ)+delta (m*N)*(i:ℝ)-(a+(H.q p:ℝ))=delta (m*N)*(i:ℝ)-a by ring]
  have hC: (V.image (H.F p)).card=V.card:=Finset.card_image_of_injOn (fun i hi j hj he=>
    ww_grid_shade_inj H hp (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he)
  have H':(V.card:ℝ) ≤ (((D.rows p).filter (fun T=>|gridX (delta (m*N)) T-(a+(H.q p:ℝ))| ≤ r)).card:ℝ):=by
    rw[←hC];exact_mod_cast Finset.card_le_card hImg
  exact H'.trans (hKT (a+(H.q p:ℝ)) r hr)

theorem ww_grid_shade_oneCell (m N i:ℕ):wwOneCell m N i (delta (m*N)*i):=by
  unfold wwOneCell
  exact ⟨le_rfl,by linarith [delta_pos (m*N)]⟩

/-- Actual common selected scale: exact terminal leaf count, local
relative interval NC, and global absolute gamma retained on the
same coarse horizontal projections. Also exact full/coarse
branching dictionary (needed by the recursive coarse cases). -/
theorem ww_actual_grid_shade_scale {m N M:ℕ}{s A C β Γ η:ℝ}{D:NiceConfig (m*N) s A C M}
    (hm:0 < m)(hN:0 < N)(H:WWUniformGridShade D)(hη:0 < η)(hη1:η ≤ 1)
    (hβ:0 ≤ β)(hβ1:β ≤ 1)(hΓ:0 ≤ Γ)
    (hKT:∀p∈D.P,wwRowKT (delta (m*N)) β Γ (D.rows p)):
    ∃b<N,η^(⌈1/η⌉₊+1)*(N:ℝ) ≤ (N:ℝ)-b∧
      let u:=wwDyadicTailSlope N (wwActualOneProfile H.g) b
      wwDyadicTailSlope N (wwActualOneProfile H.g) 0 ≤ u ∧ 0 ≤ u ∧ u ≤ 1 ∧
      ∀p∈H.P,
        let U:=wwNodeSet (2^m) (H.S p) (N-b)
        (∀a r:ℝ,delta (m*b) ≤ r → r ≤ 1 →
          ((U.filter (fun i:ℕ=>|delta (m*b)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤
            5*(2:ℝ)^m*Γ*(r/delta (m*b))^β) ∧
        (∀q∈U,let V:=(H.S p).filter (fun i=>i/(2^m)^(N-b)=q)
          (V.card:ℝ)=(delta (m*(N-b)))^(-u) ∧
          ∀a r:ℝ,delta (m*N) ≤ r → r ≤ delta (m*b) →
            ((V.filter (fun i:ℕ=>|delta (m*N)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ 
              5*(2:ℝ)^m*(delta (m*(N-b)))^(-η)*(r/delta (m*b))^u*V.card):=by
  have hStep:=ww_actual_one_profile_steps hm H.g
  obtain ⟨b,hb,hLen,hSlope,hGood,hGamma⟩:=ww_actual_dyadic_tail_gamma hStep hN (t:=β) hη hη1
  have hBounds:=wwDyadicTailSlope_bounds hStep hb
  refine ⟨b,hb,hLen,hSlope,hBounds.1,hBounds.2,?_⟩
  intro p hp U
  have hFine:wwDyadicGamma H.g β N ≤ Γ:=by
    apply ww_actual_one_gamma_lower hm le_rfl (H.S_pos p hp) (H.S_profile p hp)
      (fun i=>delta (m*N)*(i:ℝ))
    · simpa only [Nat.sub_self,wwNodeSet_zero] using fun i (_:i∈H.S p)=>ww_grid_shade_oneCell m N i
    · simpa only [Nat.sub_self,wwNodeSet_zero] using fun a r hr _=>ww_grid_shade_indexKT H hp (hKT p (H.P_sub hp)) a r hr
  have hCoarse:wwDyadicGamma H.g β b ≤ Γ:=(ww_actual_dyadic_gamma_not_increase H.g β hb.le hGamma).trans hFine
  refine ⟨?_,?_⟩
  · intro a r hr hr1
    have H':=ww_actual_one_gamma_all_radii hm hb.le (H.S_profile p hp) hβ hβ1
      (fun i=>delta (m*b)*(i:ℝ)) (fun i hi=>ww_grid_shade_oneCell m b i) a r hr hr1
    exact H'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCoarse (by positivity))
      (Real.rpow_nonneg (div_nonneg ((delta_pos _).le.trans hr) (delta_pos _).le) _))
  · intro q hq
    exact ww_actual_local_interval_NC hm (H.S_profile p hp) hb hη.le hGood hq
      (fun i=>delta (m*N)*(i:ℝ)) (fun i hi=>ww_grid_shade_oneCell m N i)

end
end R532.OS29
