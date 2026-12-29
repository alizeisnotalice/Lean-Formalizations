module
public import R532.ActualCFJLZDyadicCover

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem maximalDyadic_width_le {a b c d:ℝ}(hab:a<b){n k:ℕ}
    (h:maximalDyadic a b c d n k):dyadicWidth a b n ≤ d-c:=by
  have H:=(dyadicCell_subset_iff hab n k).mp h.2.1
  linarith only [H.1,H.2,show a+((k:ℝ)+1)*dyadicWidth a b n=
    a+(k:ℝ)*dyadicWidth a b n+dyadicWidth a b n by ring]

theorem dyadicWidth_shift (a b:ℝ){n m:ℕ}(hm:m ≤ n):
    dyadicWidth a b n=dyadicWidth a b m*(1/2:ℝ)^(n-m) :=by
  unfold dyadicWidth
  conv_lhs=>rw [show n=m+(n-m) by omega,pow_add]
  simp [div_pow,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem maximalDyadic_ae_cover {a b c d:ℝ}(hab:a<b)(hac:a ≤ c)(hdb:d ≤ b):
    (⋃p:{p:ℕ×ℕ // maximalDyadic a b c d p.1 p.2},dyadicCell a b p.1.1 p.1.2)
      =ᵐ[(volume:Measure ℝ)] Ico c d :=by
  have hSub:(⋃p:{p:ℕ×ℕ // maximalDyadic a b c d p.1 p.2},dyadicCell a b p.1.1 p.1.2) ⊆ Ico c d:=
    Set.iUnion_subset (fun p=>p.2.2.1)
  have hSub':Ioo c d⊆_:=maximalDyadic_covers_interior hab hac hdb
  filter_upwards [show ∀ᵐx:ℝ ∂volume,x≠c by simp [ae_iff,measure_singleton]] with x hx
  constructor
  · exact fun h=>hSub h
  · intro h
    exact hSub' ⟨lt_of_le_of_ne h.1 (Ne.symm hx),h.2⟩

/-- True interval integral estimate from a uniform bound on all dyadic
pieces. The geometric sum has at most two pieces per level and starts
at the actual smallest depth whose width is  ≤  the test interval. -/
theorem dyadic_integral_control {a b c d ε C:ℝ}(hab:a<b)(hac:a ≤ c)(hcd:c<d)(hdb:d ≤ b)
    (hε:0<ε)(hC:0 ≤ C)(f:ℝ → ℂ)(hf:IntegrableOn f (Ico a b))
    (hF:∀n k,k<2^n → ‖∫x in dyadicCell a b n k,f x‖ ≤ C*(dyadicWidth a b n)^ε):
    ‖∫x in Ico c d,f x‖ ≤ 2*C*(d-c)^ε/(1-(1/2:ℝ)^ε) :=by
  let P:Type:={p:ℕ×ℕ // maximalDyadic a b c d p.1 p.2}
  let V:=fun p:P=>dyadicCell a b p.1.1 p.1.2
  let g:=fun p:P=>∫x in V p,f x
  have hUnion:(⋃p:P,V p)⊆Ico c d:=Set.iUnion_subset (fun p=>p.2.2.1)
  have hInt:=hf.mono_set (hUnion.trans (Set.Ico_subset_Ico hac hdb))
  have hEq:(∫x in ⋃p:P,V p,f x)=∫x in Ico c d,f x:=
    setIntegral_congr_set (maximalDyadic_ae_cover hab hac hdb)
  have hSum:HasSum g (∫x in Ico c d,f x):=by
    rw [←hEq]
    exact hasSum_integral_iUnion (fun _=>measurableSet_Ico) (maximalDyadic_pairwiseDisjoint hab) hInt
  let H:∃n:ℕ,dyadicWidth a b n ≤ d-c:=by
    obtain ⟨n,hn⟩:=eventually_atTop.1 ((dyadicWidth_tendsto_zero a b).eventually (Iio_mem_nhds (sub_pos.mpr hcd)))
    exact ⟨n,(hn n le_rfl).le⟩
  let n₀:=Nat.find H
  have hn₀:dyadicWidth a b n₀ ≤ d-c:=Nat.find_spec H
  have hDepth:∀p:P,n₀ ≤ p.1.1:=fun p=>Nat.find_min' H (maximalDyadic_width_le hab p.2)
  let q:ℝ:=(1/2:ℝ)^ε
  have hq:0 ≤ q:=by positivity
  have hq1:q<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hG (p:P):‖g p‖ ≤ (C*(d-c)^ε)*q^(p.1.1-n₀):=by
    have hh:=hF p.1.1 p.1.2 p.2.1
    apply hh.trans
    rw [dyadicWidth_shift a b (hDepth p),Real.mul_rpow (dyadicWidth_pos hab _).le (by positivity),
      ←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (↑(p.1.1-n₀):ℝ) ε,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (dyadicWidth_pos hab _).le hn₀ hε.le) hC) (pow_nonneg hq _)
  have hFinite (S:Finset P):
      ∑p∈S,‖g p‖ ≤ 2*C*(d-c)^ε/(1-q):=by
    let L:=fun p:P=>p.1.1-n₀
    let R:=S.image L
    have hCard (r:ℕ):((S.filter (fun p=>L p=r)).card:ℝ) ≤ 2:=by
      let U:=S.filter (fun p=>L p=r)
      let F:Finset ℕ:=(Finset.range (2^(r+n₀))).filter (fun k=>maximalDyadic a b c d (r+n₀) k)
      have hLevel (p:P)(hp:p∈U):p.1.1=r+n₀:=by
        have H: L p=r:=(Finset.mem_filter.mp hp).2
        unfold L at H
        have hh:=hDepth p
        omega
      have hMap:∀p∈U,p.1.2∈F:=by
        intro p hp
        have H:=p.2
        have h:=hLevel p hp
        rw [h] at H
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr H.1,H⟩
      have hInj:∀p∈U,∀t∈U,p.1.2=t.1.2 → p=t:=by
        intro p hp t ht he
        exact Subtype.ext (Prod.ext ((hLevel p hp).trans (hLevel t ht).symm) he)
      have H:U.card ≤ F.card:=Finset.card_le_card_of_injOn (fun p:P=>p.1.2) hMap hInj
      exact_mod_cast H.trans (maximalDyadic_count hab (r+n₀))
    calc
      _ ≤ ∑p∈S,(C*(d-c)^ε)*q^(L p):=Finset.sum_le_sum (fun p _=>hG p)
      _=∑r∈R,∑p∈S.filter (fun p=>L p=r),(C*(d-c)^ε)*q^(L p):=by
        exact (Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem L hp) _).symm
      _ ≤ ∑r∈R,2*(C*(d-c)^ε)*q^r:=by
        apply Finset.sum_le_sum
        intro r hr
        calc
          _=∑p∈S.filter (fun p=>L p=r),(C*(d-c)^ε)*q^r:=by
            exact Finset.sum_congr rfl (fun p hp=>by rw [(Finset.mem_filter.mp hp).2])
          _=((S.filter (fun p=>L p=r)).card:ℝ)*((C*(d-c)^ε)*q^r):=by simp
          _ ≤ _:=by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hCard r)
              (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (sub_pos.mpr hcd).le _)) (pow_nonneg hq _))
      _=2*(C*(d-c)^ε)*(∑r∈R,q^r):=by rw [Finset.mul_sum]
      _ ≤ 2*(C*(d-c)^ε)*(∑'r:ℕ,q^r):=mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hq hq1).sum_le_tsum _ (fun r _=>pow_nonneg hq _)) (by positivity)
      _=_:=by rw [tsum_geometric_of_lt_one hq hq1];ring
  apply le_of_tendsto hSum.norm
  exact Filter.Eventually.of_forall (fun S=> (norm_sum_le _ _).trans (hFinite S))

end R532.CFJLZSelection
