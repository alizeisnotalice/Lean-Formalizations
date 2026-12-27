module

public import R210.Basic
public import R210.DyadicMax

/-! ## R210.ActualDyadicMax -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma variation_segment (m:ℕ→ℂ) (a B:ℕ):‖m (a+B) - m a‖≤∑ k∈range B,‖m (a+k+1) - m (a+k)‖:=by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ]
    have h:=norm_add_le (m (a+B+1) - m (a+B)) (m (a+B) - m a)
    have he:m (a+B+1) - m a=(m (a+B+1) - m (a+B))+(m (a+B) - m a):=by ring
    rw [←Nat.add_assoc,he]
    linarith

lemma variation_blocks (m:ℕ→ℂ) (B K:ℕ):
    ∑ k∈range K,‖m ((k+1)*B) - m (k*B)‖ ≤ ∑ j∈range (K*B),‖m (j+1) - m j‖:=by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ,Nat.succ_mul,sum_range_add]
    have h:=variation_segment m (K*B) B
    exact add_le_add ih h

lemma pow_mul_sub (L ℓ:ℕ) (h:ℓ≤L):2^(L-ℓ)*2^ℓ=2 ^ L:=by rw [←pow_add,Nat.sub_add_cancel h]

lemma logDepth_le (M:ℕ) : ((Nat.log 2 M+2:ℕ):ℝ)≤3*(Real.log (2+(M:ℝ)))/Real.log 2:=by
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hpow:=Nat.pow_log_le_add_one 2 M
  have H: (2:ℝ)^Nat.log 2 M ≤ (M:ℝ)+1 :=by exact_mod_cast hpow
  have hlog' := Real.strictMonoOn_log.monotoneOn (show (2:ℝ)^Nat.log 2 M ∈ Set.Ioi 0 by simp)
    (show (M:ℝ)+1 ∈ Set.Ioi 0 by change 0<(M:ℝ)+1; positivity) H
  rw [Real.log_pow] at hlog'
  have hL:Real.log 2≤Real.log (2+(M:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have hL':Real.log ((M:ℝ)+1)≤Real.log (2+(M:ℝ)):=Real.log_le_log (by positivity) (by linarith)
  rw [le_div_iff₀ hlog]
  push_cast
  nlinarith

/-- Actual finite L² energy of the chosen dyadic increments on each scale. -/
theorem actual_dyadic_energy (m:ℕ→Symbol) (f:L2) (L:ℕ) {TV:ℝ}
    (hTV:∀ ξ, ∑ k∈range (2 ^ L),‖m (k+1) ξ - m k ξ‖≤TV)
    (ℓ:ℕ) (hℓ:ℓ<L):
    ∑ k∈range (2^(L-ℓ)),‖T (m ((k+1)*2^ℓ)) f-T (m (k*2^ℓ)) f‖^2≤TV^2*‖f‖^2:=by
  simp_rw [←T_subsymbol]
  rw [←Fin.sum_univ_eq_sum_range]
  apply frequency_energy_bound
  intro ξ
  change (∑ i:Fin (2^(L-ℓ)),‖m ((i.val+1)*2^ℓ) ξ - m (i.val*2^ℓ) ξ‖^2)≤_
  rw [Fin.sum_univ_eq_sum_range (fun i=>‖m ((i+1)*2^ℓ) ξ - m (i*2^ℓ) ξ‖^2)]
  apply R210.dyadic_block_l2_le_tv_sq (fun j=>m j ξ) ℓ _ TV
  unfold R210.blockInc
  exact (variation_blocks (fun j=>m j ξ) (2^ℓ) (2^(L-ℓ))).trans (by rw [pow_mul_sub L ℓ hℓ.le];exact hTV ξ)

def blockSq (m:ℕ→Symbol) (f:L2) (L ℓ:ℕ) (x:Plane):ℝ:=
  ∑ k∈range (2^(L-ℓ)),‖T (m ((k+1)*2^ℓ)) f x-T (m (k*2^ℓ)) f x‖^2

lemma blockSq_integrable (m:ℕ→Symbol) (f:L2) (L ℓ:ℕ):Integrable (blockSq m f L ℓ):=by
  unfold blockSq
  apply integrable_finsetSum
  intro k hk
  apply (l2_energy_integrable (T (m ((k+1)*2^ℓ)) f-T (m (k*2^ℓ)) f)).congr
  filter_upwards [Lp.coeFn_sub (T (m ((k+1)*2^ℓ)) f) (T (m (k*2^ℓ)) f)] with x hx
  rw [hx,Pi.sub_apply]

lemma blockSq_integral (m:ℕ→Symbol) (f:L2) (L ℓ:ℕ):
    ∫ x,blockSq m f L ℓ x=∑ k∈range (2^(L-ℓ)),‖T (m ((k+1)*2^ℓ)) f-T (m (k*2^ℓ)) f‖^2:=by
  unfold blockSq
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k hk
    rw [l2_energy]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T (m ((k+1)*2^ℓ)) f) (T (m (k*2^ℓ)) f)] with x hx
    rw [hx,Pi.sub_apply]
  · intro k hk
    apply (l2_energy_integrable (T (m ((k+1)*2^ℓ)) f-T (m (k*2^ℓ)) f)).congr
    filter_upwards [Lp.coeFn_sub (T (m ((k+1)*2^ℓ)) f) (T (m (k*2^ℓ)) f)] with x hx
    rw [hx,Pi.sub_apply]

lemma square_sum_with_first (b:ℝ) (a:ℕ→ℝ) (L:ℕ):
    (b+∑ ℓ∈range L,a ℓ)^2 ≤ ((L:ℝ)+1)*(b^2+∑ ℓ∈range L,a ℓ^2):=by
  let S:Fin (L+1)→ℝ:=Fin.cases b (fun i:Fin L=>a i)
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin (L+1))) S (fun _=> (1:ℝ))
  simp [S,Fin.sum_univ_succ,Fin.sum_univ_eq_sum_range] at H
  rw [Fin.sum_univ_eq_sum_range (fun i=>a i^2)] at H
  simpa [add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using H

theorem dyadic_energy_pointwise (m:ℕ→Symbol) (f:L2) (L j:ℕ) (hj:j<2 ^ L) (x:Plane):
    ‖T (m j) f x‖^2≤((L:ℝ)+1)*(‖T (m 0) f x‖^2+∑ ℓ∈range L,blockSq m f L ℓ x):=by
  have h:=R210.dyadic_max_pointwise (fun i=>T (m i) f x) L j hj
  change ‖T (m j) f x‖≤‖T (m 0) f x‖+∑ ℓ∈range L,Real.sqrt (blockSq m f L ℓ x) at h
  have H:=square_sum_with_first ‖T (m 0) f x‖ (fun ℓ=>Real.sqrt (blockSq m f L ℓ x)) L
  have hnn:∀ ℓ,0≤blockSq m f L ℓ x:=fun ℓ=>sum_nonneg (fun _ _=>sq_nonneg _)
  simp_rw [Real.sq_sqrt (hnn _)] at H
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans H

/-- A measurable choice of any index has actual L² maximal energy.
No Mihklin/variation-to-norm hypothesis. This is a generic Fourier
PTZ receiver for true symbols on the plane. -/
theorem actual_dyadic_max_energy (m:ℕ→Symbol) (f:L2) (L:ℕ) {V:ℝ}
    (hV:0≤V) (h0:∀ ξ,‖m 0 ξ‖≤V)
    (hTV:∀ ξ,∑ k∈range (2 ^ L),‖m (k+1) ξ - m k ξ‖≤V)
    (g:Plane→ℝ) (hg:AEStronglyMeasurable g volume)
    (hchoose:∀ᵐ x ∂(volume:Measure Plane),∃ j<2 ^ L,g x=‖T (m j) f x‖):
    Integrable (fun x=>g x^2) ∧ (∫ x,g x^2)≤(((L:ℝ)+1)*V*‖f‖)^2:=by
  let Q:Plane→ℝ:=fun x=>((L:ℝ)+1)*(‖T (m 0) f x‖^2+∑ ℓ∈range L,blockSq m f L ℓ x)
  have hQ:Integrable Q:=((l2_energy_integrable (T (m 0) f)).add (integrable_finsetSum _ (fun ℓ _=>blockSq_integrable m f L ℓ))).const_mul _
  have hbound:∀ᵐ x ∂(volume:Measure Plane),g x^2≤Q x:=by
    filter_upwards [hchoose] with x hx
    obtain ⟨j,hj,hj'⟩:=hx
    rw [hj']
    exact dyadic_energy_pointwise m f L j hj x
  have hi:Integrable (fun x=>g x^2):=hQ.mono' (hg.pow 2) (hbound.mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hx)
  refine ⟨hi,(integral_mono_ae hi hQ hbound).trans ?_⟩
  unfold Q
  rw [integral_const_mul,integral_add (l2_energy_integrable _) (integrable_finsetSum _ (fun ℓ _=>blockSq_integrable m f L ℓ)),
    ←l2_energy,integral_finsetSum _ (fun ℓ _=>blockSq_integrable m f L ℓ)]
  have h0' : ‖T (m 0) f‖^2≤V^2*‖f‖^2:=by rw [←mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) (T_norm_le _ h0 _) 2
  have hS:∑ ℓ∈range L,(∫ x,blockSq m f L ℓ x)≤(L:ℝ)*(V^2*‖f‖^2):=by
    calc
      _ ≤ ∑ ℓ∈range L,V^2*‖f‖^2:=sum_le_sum (fun ℓ hℓ=>by rw [blockSq_integral];exact actual_dyadic_energy m f L hTV ℓ (mem_range.mp hℓ))
      _ = _:=by simp
  calc
    _ ≤ ((L:ℝ)+1)*(V^2*‖f‖^2+(L:ℝ)*(V^2*‖f‖^2)):=mul_le_mul_of_nonneg_left (add_le_add h0' hS) (by positivity)
    _ = _:=by ring

end
end R210.Actual

end

/-! ## R210.ActualVariation -/

@[expose] public section
namespace R210.Actual
open Finset Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def clip (a b x:ℝ):ℝ := max a (min b x)

lemma clip_monotone (a b:ℝ):Monotone (clip a b):=fun _ _ h=>max_le_max_left _ (min_le_min_left _ h)
lemma clip_mem {a b:ℝ} (hab:a≤b) (x:ℝ):clip a b x∈Icc a b:=⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
lemma clip_of_mem {a b x:ℝ} (h:x∈Icc a b):clip a b x=x:=by simp [clip,min_eq_right h.2,max_eq_right h.1]
lemma clip_below {a b x:ℝ} (h:x≤a):clip a b x=a:=by simp [clip,max_eq_left ((min_le_right b x).trans h)]
lemma clip_above {a b x:ℝ} (hab:a≤b) (h:b≤x):clip a b x=b:=by simp [clip,min_eq_left h,max_eq_right hab]

def variation {E:Type*} [NormedAddCommGroup E] (r:ℕ→E) (K:ℕ):ℝ:=
  ∑ j∈range K,‖r (j+1)-r j‖

lemma variation_nonneg {E:Type*} [NormedAddCommGroup E] (r:ℕ→E) (K:ℕ):0≤variation r K:=sum_nonneg (fun _ _=>norm_nonneg _)

lemma variation_mono_sequence (r:ℕ→ℝ) (hr:Monotone r) (K:ℕ):variation r K=r K-r 0:=by
  unfold variation
  induction K with
  | zero=>simp
  | succ K ih=>rw [sum_range_succ,ih,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hr (Nat.le_succ K)))];ring

lemma variation_anti_sequence (r:ℕ→ℝ) (hr:Antitone r) (K:ℕ):variation r K=r 0-r K:=by
  unfold variation
  induction K with
  | zero=>simp
  | succ K ih=>rw [sum_range_succ,ih,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hr (Nat.le_succ K)))];ring

lemma variation_bounded_monotonic (r:ℕ→ℝ) (K:ℕ) (a b:ℝ)
    (hr:Monotone r∨Antitone r) (ha:∀ j,a≤r j) (hb:∀ j,r j≤b):variation r K≤b-a:=by
  rcases hr with h|h
  · rw [variation_mono_sequence r h]; linarith [ha 0,hb K]
  · rw [variation_anti_sequence r h]; linarith [ha K,hb 0]

/-- A five-interval telescoping identity, including discontinuous functions. -/
lemma split_five {E:Type*} [AddCommGroup E] (f:ℝ→E) {t:ℝ}
    (ht:t∈Icc (-Real.pi) (4*Real.pi)):
    f t=f (-Real.pi)+
      (f (clip (-Real.pi) 0 t)-f (-Real.pi))+
      (f (clip 0 Real.pi t)-f 0)+
      (f (clip Real.pi (2*Real.pi) t)-f Real.pi)+
      (f (clip (2*Real.pi) (3*Real.pi) t)-f (2*Real.pi))+
      (f (clip (3*Real.pi) (4*Real.pi) t)-f (3*Real.pi)):=by
  have p:=Real.pi_pos
  by_cases h0:t≤0
  · rw [clip_of_mem ⟨ht.1,h0⟩,clip_below h0,clip_below (by linarith:t≤Real.pi),
      clip_below (by linarith:t≤2*Real.pi),clip_below (by linarith:t≤3*Real.pi)]; abel
  by_cases h1:t≤Real.pi
  · rw [clip_above (by linarith:-Real.pi≤0) (by linarith:0≤t),clip_of_mem ⟨by linarith,h1⟩,
      clip_below h1,clip_below (by linarith:t≤2*Real.pi),clip_below (by linarith:t≤3*Real.pi)];abel
  by_cases h2:t≤2*Real.pi
  · rw [clip_above (by linarith:-Real.pi≤0) (by linarith:0≤t),
      clip_above (by linarith:0≤Real.pi) (by linarith:Real.pi≤t),
      clip_of_mem ⟨by linarith,h2⟩,clip_below h2,clip_below (by linarith:t≤3*Real.pi)];abel
  by_cases h3:t≤3*Real.pi
  · rw [clip_above (by linarith:-Real.pi≤0) (by linarith:0≤t),
      clip_above (by linarith:0≤Real.pi) (by linarith:Real.pi≤t),
      clip_above (by linarith:Real.pi≤2*Real.pi) (by linarith:2*Real.pi≤t),
      clip_of_mem ⟨by linarith,h3⟩,clip_below h3];abel
  · rw [clip_above (by linarith:-Real.pi≤0) (by linarith:0≤t),
      clip_above (by linarith:0≤Real.pi) (by linarith:Real.pi≤t),
      clip_above (by linarith:Real.pi≤2*Real.pi) (by linarith:2*Real.pi≤t),
      clip_above (by linarith:2*Real.pi≤3*Real.pi) (by linarith:3*Real.pi≤t),
      clip_of_mem ⟨by linarith,ht.2⟩];abel

lemma variation_split_five (f:ℝ→ℝ) (t:ℕ→ℝ) (K:ℕ)
    (ht:∀ j,t j∈Icc (-Real.pi) (4*Real.pi)):
    variation (f∘t) K ≤
      variation (f∘clip (-Real.pi) 0∘t) K+
      variation (f∘clip 0 Real.pi∘t) K+
      variation (f∘clip Real.pi (2*Real.pi)∘t) K+
      variation (f∘clip (2*Real.pi) (3*Real.pi)∘t) K+
      variation (f∘clip (3*Real.pi) (4*Real.pi)∘t) K:=by
  unfold variation
  simp only [←sum_add_distrib,Function.comp_apply]
  apply sum_le_sum
  intro j hj
  rw [split_five f (ht (j+1)),split_five f (ht j)]
  let d0 := f (clip (-Real.pi) 0 (t (j+1)))-f (clip (-Real.pi) 0 (t j))
  let d1 := f (clip 0 Real.pi (t (j+1)))-f (clip 0 Real.pi (t j))
  let d2 := f (clip Real.pi (2*Real.pi) (t (j+1)))-f (clip Real.pi (2*Real.pi) (t j))
  let d3 := f (clip (2*Real.pi) (3*Real.pi) (t (j+1)))-f (clip (2*Real.pi) (3*Real.pi) (t j))
  let d4 := f (clip (3*Real.pi) (4*Real.pi) (t (j+1)))-f (clip (3*Real.pi) (4*Real.pi) (t j))
  have he: f (-Real.pi)+(f (clip (-Real.pi) 0 (t (j+1)))-f (-Real.pi))+
      (f (clip 0 Real.pi (t (j+1)))-f 0)+(f (clip Real.pi (2*Real.pi) (t (j+1)))-f Real.pi)+
      (f (clip (2*Real.pi) (3*Real.pi) (t (j+1)))-f (2*Real.pi))+
      (f (clip (3*Real.pi) (4*Real.pi) (t (j+1)))-f (3*Real.pi))-
    (f (-Real.pi)+(f (clip (-Real.pi) 0 (t j))-f (-Real.pi))+
      (f (clip 0 Real.pi (t j))-f 0)+(f (clip Real.pi (2*Real.pi) (t j))-f Real.pi)+
      (f (clip (2*Real.pi) (3*Real.pi) (t j))-f (2*Real.pi))+
      (f (clip (3*Real.pi) (4*Real.pi) (t j))-f (3*Real.pi)))=d0+d1+d2+d3+d4:=by dsimp [d0,d1,d2,d3,d4];ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)

lemma cos_mono_negative : MonotoneOn Real.cos (Icc (-Real.pi) 0):=by
  intro x hx y hy h
  rw [←Real.cos_neg x,←Real.cos_neg y]
  exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hy.2],by linarith [hy.1]⟩ ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)

lemma cos_anti_positive : AntitoneOn Real.cos (Icc 0 Real.pi):=Real.strictAntiOn_cos.antitoneOn

lemma cos_mono_second : MonotoneOn Real.cos (Icc Real.pi (2*Real.pi)):=by
  intro x hx y hy h
  have hx':x-Real.pi∈Icc 0 Real.pi:=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy':y-Real.pi∈Icc 0 Real.pi:=⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H:=cos_anti_positive hx' hy' (show x-Real.pi≤y-Real.pi by linarith)
  rw [Real.cos_sub_pi,Real.cos_sub_pi] at H
  linarith

lemma cos_anti_third : AntitoneOn Real.cos (Icc (2*Real.pi) (3*Real.pi)):=by
  intro x hx y hy h
  have hx':x-2*Real.pi∈Icc 0 Real.pi:=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy':y-2*Real.pi∈Icc 0 Real.pi:=⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H:=cos_anti_positive hx' hy' (show x-2*Real.pi≤y-2*Real.pi by linarith)
  simpa [Real.cos_sub_two_pi] using H

lemma cos_mono_fourth : MonotoneOn Real.cos (Icc (3*Real.pi) (4*Real.pi)):=by
  intro x hx y hy h
  have hx':x-2*Real.pi∈Icc Real.pi (2*Real.pi):=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy':y-2*Real.pi∈Icc Real.pi (2*Real.pi):=⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H:=cos_mono_second hx' hy' (show x-2*Real.pi≤y-2*Real.pi by linarith)
  simpa [Real.cos_sub_two_pi] using H

/-- Actual bounded monotone observable of a sinusoid, with arbitrary amplitude:
the entire turn has a fixed variation budget after clipping. -/
theorem cosine_monotone_observable_variation (φ:ℝ→ℝ) (A a b:ℝ)
    (hA:0≤A) (hφ:Monotone φ) (ha:∀ x,a≤φ x) (hb:∀ x,φ x≤b)
    (t:ℕ→ℝ) (htm:Monotone t) (ht:∀ j,t j∈Icc (-Real.pi) (4*Real.pi)) (K:ℕ):
    variation (fun j=>φ (A*Real.cos (t j))) K≤5*(b-a):=by
  let f:ℝ→ℝ:=fun s=>φ (A*Real.cos s)
  have H:=variation_split_five f t K ht
  have hMono {l r:ℝ} (hlr:l≤r) (hc:MonotoneOn Real.cos (Icc l r)):
      Monotone (f∘clip l r∘t):=by
    intro i j hij
    exact hφ (mul_le_mul_of_nonneg_left (hc (clip_mem hlr _) (clip_mem hlr _) (clip_monotone l r (htm hij))) hA)
  have hAnti {l r:ℝ} (hlr:l≤r) (hc:AntitoneOn Real.cos (Icc l r)):
      Antitone (f∘clip l r∘t):=by
    intro i j hij
    exact hφ (mul_le_mul_of_nonneg_left (hc (clip_mem hlr _) (clip_mem hlr _) (clip_monotone l r (htm hij))) hA)
  have hB {l r:ℝ} (hm:Monotone (f∘clip l r∘t)∨Antitone (f∘clip l r∘t)):
      variation (f∘clip l r∘t) K≤b-a:=variation_bounded_monotonic _ _ _ _ hm (fun _=>ha _) (fun _=>hb _)
  have p:=Real.pi_pos
  have h0:=hB (Or.inl (hMono (by linarith:-Real.pi≤0) cos_mono_negative))
  have h1:=hB (Or.inr (hAnti (by linarith:0≤Real.pi) cos_anti_positive))
  have h2:=hB (Or.inl (hMono (by linarith:Real.pi≤2*Real.pi) cos_mono_second))
  have h3:=hB (Or.inr (hAnti (by linarith:2*Real.pi≤3*Real.pi) cos_anti_third))
  have h4:=hB (Or.inl (hMono (by linarith:3*Real.pi≤4*Real.pi) cos_mono_fourth))
  change variation (f∘t) K≤_
  linarith

end
end R210.Actual

end

/-! ## R210.ActualRotatingSymbols -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def normal (θ:ℝ):Plane := !₂[Real.cos θ,Real.sin θ]
def tangent (θ:ℝ):Plane := !₂[-Real.sin θ,Real.cos θ]
def coord (θ:ℝ) (ξ:Plane):ℝ:=ξ 0*Real.cos θ+ξ 1*Real.sin θ
def tac (θ:ℝ) (ξ:Plane):ℝ:= -(ξ 0)*Real.sin θ+ξ 1*Real.cos θ

lemma normal_inner (θ:ℝ) (ξ:Plane):inner ℝ (normal θ) ξ=coord θ ξ:=by
  simp [normal,coord,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
lemma tangent_inner (θ:ℝ) (ξ:Plane):inner ℝ (tangent θ) ξ=tac θ ξ:=by
  simp [tangent,tac,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]

lemma coord_continuous (θ:ℝ):Continuous (coord θ):=by unfold coord;fun_prop
lemma tac_continuous (θ:ℝ):Continuous (tac θ):=by unfold tac;fun_prop

def frequencyComplex (ξ:Plane):ℂ:=⟨ξ 0,ξ 1⟩
lemma coord_cos (θ:ℝ) (ξ:Plane):
    coord θ ξ=‖frequencyComplex ξ‖*Real.cos (θ-(frequencyComplex ξ).arg):=by
  have h0:=Complex.norm_mul_cos_arg (frequencyComplex ξ)
  have h1:=Complex.norm_mul_sin_arg (frequencyComplex ξ)
  change ‖frequencyComplex ξ‖*Real.cos (frequencyComplex ξ).arg=ξ 0 at h0
  change ‖frequencyComplex ξ‖*Real.sin (frequencyComplex ξ).arg=ξ 1 at h1
  unfold coord
  rw [←h0,←h1,Real.cos_sub];ring

lemma tac_cos (θ:ℝ) (ξ:Plane):
    tac θ ξ=‖frequencyComplex ξ‖*Real.cos (θ-(frequencyComplex ξ).arg+Real.pi/2):=by
  have h0:=Complex.norm_mul_cos_arg (frequencyComplex ξ)
  have h1:=Complex.norm_mul_sin_arg (frequencyComplex ξ)
  change ‖frequencyComplex ξ‖*Real.cos (frequencyComplex ξ).arg=ξ 0 at h0
  change ‖frequencyComplex ξ‖*Real.sin (frequencyComplex ξ).arg=ξ 1 at h1
  unfold tac
  rw [←h0,←h1,Real.cos_add_pi_div_two,Real.sin_sub];ring

structure Cutoff where
  fn : ℝ→ℝ
  smooth : ContDiff ℝ 1 fn
  compact : HasCompactSupport fn
instance : CoeFun Cutoff (fun _=>ℝ→ℝ):=⟨Cutoff.fn⟩

def phase (u x:ℝ):ℂ:=Complex.exp ((↑(-2*Real.pi*u*x):ℂ)*Complex.I)
lemma phase_norm (u x:ℝ):‖phase u x‖=1:=by rw [phase,Complex.norm_exp];simp

lemma phase_derivative (u x:ℝ):HasDerivAt (phase u) (phase u x*(↑(-2*Real.pi*u):ℂ)*Complex.I) x:=by
  have h:HasDerivAt (fun t:ℝ=>-2*Real.pi*u*t) (-2*Real.pi*u) x:=by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-2*Real.pi*u)
  have H:HasDerivAt (fun t:ℝ=>(↑(-2*Real.pi*u*t):ℂ)*Complex.I) ((↑(-2*Real.pi*u):ℂ)*Complex.I) x:=h.ofReal_comp.mul_const _
  have he : phase u = (fun t : ℝ => Complex.exp ((↑(-2*Real.pi*u*t):ℂ)*Complex.I)) := rfl
  rw [he]
  simpa only [mul_assoc] using H.cexp

lemma phase_diff (u x y:ℝ):‖phase u x-phase u y‖≤2*Real.pi*|u| * ‖x-y‖:=by
  have D:∀ z∈(univ:Set ℝ),HasDerivWithinAt (phase u) (phase u z*(↑(-2*Real.pi*u):ℂ)*Complex.I) univ z:=
    fun z _=>(phase_derivative u z).hasDerivWithinAt
  have B:∀ z∈(univ:Set ℝ),‖phase u z*(↑(-2*Real.pi*u):ℂ)*Complex.I‖≤2*Real.pi*|u|:=by
    intro z hz
    rw [norm_mul,norm_mul,phase_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul]
    simp [abs_of_pos Real.pi_pos]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le D B (mem_univ _) (mem_univ _)

def wave (b:Cutoff) (u x:ℝ):ℂ:=(b x:ℂ)*phase u x
lemma wave_norm (b:Cutoff) (u x:ℝ):‖wave b u x‖=‖b x‖:=by simp [wave,norm_mul,phase_norm]

lemma norm_prod_diff (a b c d:ℂ):
    ‖a*b-c*d‖≤‖a-c‖*‖b‖+‖c‖*‖b-d‖:=by
  have h:a*b-c*d=(a-c)*b+c*(b-d):=by ring
  rw [h];exact (norm_add_le _ _).trans_eq (by simp [norm_mul])

lemma cutoff_constants (b:Cutoff):∃ R B K:ℝ,1≤R∧0≤B∧0≤K∧
    (∀ x,‖b x‖≤B)∧(∀ x, R≤|x|→b x=0)∧
    (∀ x y,‖b x-b y‖≤K*‖x-y‖):=by
  obtain ⟨B,hB⟩:=b.compact.exists_bound_of_continuous b.smooth.continuous
  obtain ⟨K,hK⟩:=b.smooth.lipschitzWith_of_hasCompactSupport b.compact (by norm_num)
  obtain ⟨r,hr⟩:=b.compact.isCompact.isBounded.subset_closedBall (0:ℝ)
  let R:=max r 0+1
  refine ⟨R,B,K,by dsimp [R];linarith [le_max_right r 0],(norm_nonneg _).trans (hB 0),K.coe_nonneg,hB,?_,fun x y=>hK.norm_sub_le x y⟩
  intro x hx
  apply Function.notMem_support.mp
  intro h
  have H:=hr (subset_tsupport _ h)
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at H
  dsimp [R] at hx
  linarith [le_max_left r 0]

lemma wave_clip (b:Cutoff) {R:ℝ} (hR:1≤R) (h:∀ x,R≤|x|→b x=0) (u x:ℝ) :
    wave b u x=wave b u (clip (-R) R x):=by
  by_cases hl:x≤-R
  · rw [clip_below hl,wave,wave,h x (by rw [abs_of_nonpos (by linarith)];linarith),h (-R) (by rw [abs_neg,abs_of_nonneg (by linarith)])];simp
  by_cases hu:R≤x
  · rw [clip_above (by linarith) hu,wave,wave,h x (by rw [abs_of_nonneg (by linarith)];linarith),h R (by rw [abs_of_nonneg (by linarith)])];simp
  · rw [clip_of_mem ⟨by linarith,by linarith⟩]

lemma wave_diff (b:Cutoff) {B K:ℝ} (hB:∀ x,‖b x‖≤B)
    (hK:∀ x y,‖b x-b y‖≤K*‖x-y‖) (u x y:ℝ):
    ‖wave b u x-wave b u y‖≤(K+2*Real.pi*|u| * B)*‖x-y‖:=by
  have H:=norm_prod_diff (↑(b x):ℂ) (phase u x) (↑(b y):ℂ) (phase u y)
  simp only [←Complex.ofReal_sub,Complex.norm_real,phase_norm,mul_one] at H
  have H1:=hK x y
  have H2:=mul_le_mul (hB y) (phase_diff u x y) (norm_nonneg _) ((norm_nonneg _).trans (hB y))
  unfold wave
  calc
    _ ≤ _:=H
    _ ≤ K*‖x-y‖ + B*(2*Real.pi*|u| * ‖x-y‖):=add_le_add H1 H2
    _ = _:=by ring

theorem wave_cos_variation (b:Cutoff) {R B K:ℝ} (hR:1≤R)
    (hB:∀ x,‖b x‖≤B) (hz:∀ x,R≤|x|→b x=0)
    (hK:∀ x y,‖b x-b y‖≤K*‖x-y‖) (hK0:0≤K)
    (u A:ℝ) (hA:0≤A) (t:ℕ→ℝ) (htm:Monotone t) (ht:∀ j,t j∈Icc (-Real.pi) (4*Real.pi)) (n:ℕ):
    variation (fun j=>wave b u (A*Real.cos (t j))) n≤10*R*(K+2*Real.pi*|u| * B):=by
  have h:=cosine_monotone_observable_variation (clip (-R) R) A (-R) R hA (clip_monotone _ _)
    (fun x=>(clip_mem (by linarith:-R≤R) x).1)
    (fun x=>(clip_mem (by linarith:-R≤R) x).2) t htm ht n
  let C:=K+2*Real.pi*|u| * B
  have hB0:0≤B:=(norm_nonneg _).trans (hB 0)
  have hC:0≤C:=by dsimp [C]; positivity
  have H:variation (fun j=>wave b u (A*Real.cos (t j))) n≤
      C*variation (fun j=>clip (-R) R (A*Real.cos (t j))) n:=by
    unfold variation
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    dsimp only
    rw [wave_clip b hR hz u (A*Real.cos (t (j+1))),wave_clip b hR hz u (A*Real.cos (t j))]
    exact wave_diff b hB hK u _ _
  calc
    _ ≤ C*(5*(R-(-R))):=H.trans (mul_le_mul_of_nonneg_left h hC)
    _ = _:=by dsimp [C];ring

lemma sign_mono : Monotone R210.realSign:=by
  intro x y h
  unfold R210.realSign
  split_ifs <;> linarith

lemma sign_measurable : Measurable R210.realSign:=by
  unfold R210.realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

lemma sign_cos_variation (A:ℝ) (hA:0≤A) (t:ℕ→ℝ) (htm:Monotone t)
    (ht:∀ j,t j∈Icc (-Real.pi) (4*Real.pi)) (n:ℕ):
    variation (fun j=>R210.hilbertSymbol (A*Real.cos (t j))) n≤10:=by
  have H:=cosine_monotone_observable_variation R210.realSign A (-1) 1 hA sign_mono
    (fun x=>(abs_le.mp (R210.abs_realSign_le_one x)).1)
    (fun x=>(abs_le.mp (R210.abs_realSign_le_one x)).2) t htm ht n
  have E:variation (fun j=>R210.hilbertSymbol (A*Real.cos (t j))) n=
      variation (fun j=>R210.realSign (A*Real.cos (t j))) n:=by
    unfold variation
    apply sum_congr rfl
    intro j hj
    unfold R210.hilbertSymbol
    rw [←mul_sub,←Complex.ofReal_sub,norm_mul,Complex.norm_real,norm_neg,Complex.norm_I,one_mul]
  rw [E]; norm_num at H;exact H

lemma wave_measurable (b:Cutoff) (u:ℝ):Measurable (wave b u):=by
  unfold wave phase
  exact (Complex.continuous_ofReal.comp b.smooth.continuous).measurable.mul (by fun_prop)

def rotateWave (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool) (ξ:Plane):ℂ:=
  wave β u (tac θ ξ/lam)*wave γ v (coord θ ξ/mu)*
    (if H then R210.hilbertSymbol (coord θ ξ) else 1)

lemma rotateWave_measurable (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool):
    Measurable (rotateWave β γ lam mu θ u v H):=by
  unfold rotateWave
  apply Measurable.mul ((wave_measurable β u).comp ((tac_continuous θ).measurable.div_const lam) |>.mul
    ((wave_measurable γ v).comp ((coord_continuous θ).measurable.div_const mu)))
  split
  · exact measurable_const.mul (Complex.measurable_ofReal.comp (sign_measurable.comp (coord_continuous θ).measurable))
  · exact measurable_const

lemma hilbertSymbol_norm_le (x:ℝ):‖R210.hilbertSymbol x‖≤1:=by
  simpa [R210.hilbertSymbol,norm_mul,Complex.norm_real,Real.norm_eq_abs] using R210.abs_realSign_le_one x

lemma rotateWave_bound (β γ:Cutoff) {Bβ Bγ:ℝ} (hβ:∀ x,‖β x‖≤Bβ) (hγ:∀ x,‖γ x‖≤Bγ)
    (lam mu θ u v:ℝ) (H:Bool) (ξ:Plane):‖rotateWave β γ lam mu θ u v H ξ‖≤Bβ*Bγ:=by
  unfold rotateWave
  rw [norm_mul,norm_mul,wave_norm,wave_norm]
  have H0:‖(if H then R210.hilbertSymbol (coord θ ξ) else 1 :ℂ)‖≤1:=by split; exact hilbertSymbol_norm_le _;simp
  have h0:=mul_le_mul (hβ (tac θ ξ/lam)) (hγ (coord θ ξ/mu)) (norm_nonneg _) ((norm_nonneg _).trans (hβ 0))
  have hβ0:0≤Bβ:=(norm_nonneg _).trans (hβ 0)
  have hγ0:0≤Bγ:=(norm_nonneg _).trans (hγ 0)
  exact (mul_le_mul h0 H0 (norm_nonneg _) (mul_nonneg hβ0 hγ0)).trans_eq (mul_one _)

end
end R210.Actual

end

/-! ## R210.ActualRotatingVariation -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma variation_mul (a b:ℕ→ℂ) {A B:ℝ} (ha:∀ j,‖a j‖≤A) (hb:∀ j,‖b j‖≤B) (n:ℕ):
    variation (fun j=>a j*b j) n≤B*variation a n+A*variation b n:=by
  unfold variation
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun j hj=>(norm_prod_diff _ _ _ _).trans
    (add_le_add (by rw [mul_comm];exact mul_le_mul_of_nonneg_right (hb (j+1)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _))))

lemma coord_angle_bounds (θ:ℕ→ℝ) (hθ:∀ j,θ j∈Icc 0 (2*Real.pi)) (ξ:Plane) :
    (∀ j,θ j-(frequencyComplex ξ).arg∈Icc (-Real.pi) (4*Real.pi)) ∧
    (∀ j,θ j-(frequencyComplex ξ).arg+Real.pi/2∈Icc (-Real.pi) (4*Real.pi)):=by
  have h1:=Complex.arg_le_pi (frequencyComplex ξ)
  have h2:=Complex.neg_pi_lt_arg (frequencyComplex ξ)
  have hp:=Real.pi_pos
  constructor <;> intro j
  · exact ⟨by linarith [(hθ j).1],by linarith [(hθ j).2]⟩
  · exact ⟨by linarith [(hθ j).1],by linarith [(hθ j).2]⟩

theorem actual_rotate_variation (β γ:Cutoff):
    ∃ C:ℝ,0 < C∧∀ (lam mu u v:ℝ),0 < lam→0 < mu→∀ (H:Bool) (θ:ℕ→ℝ),
      Monotone θ→(∀ j,θ j∈Icc 0 (2*Real.pi))→∀ n ξ,
      ‖rotateWave β γ lam mu (θ 0) u v H ξ‖≤C*(1 + |u| + |v|) ∧
      variation (fun j=>rotateWave β γ lam mu (θ j) u v H ξ) n≤C*(1 + |u| + |v|):=by
  obtain ⟨Rβ,Bβ,Kβ,hRβ,hBβ0,hKβ0,hBβ,hzβ,hKβ⟩:=cutoff_constants β
  obtain ⟨Rγ,Bγ,Kγ,hRγ,hBγ0,hKγ0,hBγ,hzγ,hKγ⟩:=cutoff_constants γ
  let C:=1+11*Bβ*Bγ+10*Rβ*Bγ*(Kβ+2*Real.pi*Bβ)+10*Rγ*Bβ*(Kγ+2*Real.pi*Bγ)
  have hRβ0:0≤Rβ:=by linarith
  have hRγ0:0≤Rγ:=by linarith
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro lam mu u v hlam hmu H θ hθm hθ n ξ
  let a:=fun j=>wave β u (tac (θ j) ξ/lam)
  let b:=fun j=>wave γ v (coord (θ j) ξ/mu)
  let c:=fun j=>if H then R210.hilbertSymbol (coord (θ j) ξ) else 1
  have hab:∀ j,‖a j‖≤Bβ:=fun j=>by rw [show a j=wave β u (tac (θ j) ξ/lam) from rfl,wave_norm];exact hBβ _
  have hbb:∀ j,‖b j‖≤Bγ:=fun j=>by rw [show b j=wave γ v (coord (θ j) ξ/mu) from rfl,wave_norm];exact hBγ _
  have hcb:∀ j,‖c j‖≤1:=by intro j;dsimp [c];split;exact hilbertSymbol_norm_le _;simp
  have hAng:=coord_angle_bounds θ hθ ξ
  have hav:variation a n≤10*Rβ*(Kβ+2*Real.pi * |u| * Bβ):=by
    have X:=wave_cos_variation β hRβ hBβ hzβ hKβ hKβ0 u (‖frequencyComplex ξ‖/lam)
      (by positivity) (fun j=>θ j-(frequencyComplex ξ).arg+Real.pi/2) (by intro i j h;dsimp;linarith [hθm h]) hAng.2 n
    have he:a=(fun j=>wave β u (‖frequencyComplex ξ‖/lam*Real.cos (θ j-(frequencyComplex ξ).arg+Real.pi/2))):=by
      funext j;unfold a;rw [tac_cos,mul_div_right_comm]
    rw [he];exact X
  have hbv:variation b n≤10*Rγ*(Kγ+2*Real.pi * |v| * Bγ):=by
    have X:=wave_cos_variation γ hRγ hBγ hzγ hKγ hKγ0 v (‖frequencyComplex ξ‖/mu)
      (by positivity) (fun j=>θ j-(frequencyComplex ξ).arg) (by intro i j h;dsimp;linarith [hθm h]) hAng.1 n
    have he:b=(fun j=>wave γ v (‖frequencyComplex ξ‖/mu*Real.cos (θ j-(frequencyComplex ξ).arg))):=by
      funext j;unfold b;rw [coord_cos,mul_div_right_comm]
    rw [he];exact X
  have hcv:variation c n≤10:=by
    cases H
    · simp [c,variation]
    · simp only [c,if_pos rfl,coord_cos]
      exact sign_cos_variation _ (norm_nonneg _) _ (by intro i j h;dsimp;linarith [hθm h]) hAng.1 n
  have habv:=variation_mul a b hab hbb n
  have hAB:∀ j,‖a j*b j‖≤Bβ*Bγ:=fun j=>by rw [norm_mul];exact mul_le_mul (hab j) (hbb j) (norm_nonneg _) hBβ0
  have hABcv:=variation_mul (fun j=>a j*b j) c hAB hcb n
  have hh:variation (fun j=>rotateWave β γ lam mu (θ j) u v H ξ) n≤
      Bγ*(10*Rβ*(Kβ+2*Real.pi * |u| * Bβ))+Bβ*(10*Rγ*(Kγ+2*Real.pi * |v| * Bγ))+(Bβ*Bγ)*10:=by
    change variation (fun j=>a j*b j*c j) n≤_
    rw [one_mul] at hABcv
    exact hABcv.trans (add_le_add (habv.trans (add_le_add (mul_le_mul_of_nonneg_left hav hBγ0)
      (mul_le_mul_of_nonneg_left hbv hBβ0))) (mul_le_mul_of_nonneg_left hcv (mul_nonneg hBβ0 hBγ0)))
  let W:=1 + |u| + |v|
  have hW:1≤W:=by dsimp [W];linarith [abs_nonneg u,abs_nonneg v]
  have hW0:0≤W:=by linarith
  have hu:|u|≤W:=by dsimp [W];linarith [abs_nonneg u,abs_nonneg v]
  have hv:|v|≤W:=by dsimp [W];linarith [abs_nonneg u,abs_nonneg v]
  have hβw:Kβ+2*Real.pi * |u| * Bβ≤(Kβ+2*Real.pi*Bβ)*W:=by
    calc
      _ ≤ Kβ*W + (2*Real.pi*Bβ)*W:=add_le_add (by nlinarith) (by
        rw [show 2*Real.pi * |u| * Bβ=2*Real.pi*Bβ * |u| by ring]
        exact mul_le_mul_of_nonneg_left hu (by positivity))
      _= _:=by ring
  have hγw:Kγ+2*Real.pi * |v| * Bγ≤(Kγ+2*Real.pi*Bγ)*W:=by
    calc
      _ ≤ Kγ*W + (2*Real.pi*Bγ)*W:=add_le_add (by nlinarith) (by
        rw [show 2*Real.pi * |v| * Bγ=2*Real.pi*Bγ * |v| by ring]
        exact mul_le_mul_of_nonneg_left hv (by positivity))
      _= _:=by ring
  constructor
  · exact (rotateWave_bound β γ hBβ hBγ lam mu (θ 0) u v H ξ).trans (by
      change Bβ*Bγ≤C*W
      have h0:Bβ*Bγ≤C:=by
        dsimp [C]
        have h1:0≤10*Rβ*Bγ*(Kβ+2*Real.pi*Bβ):=by positivity
        have h2:0≤10*Rγ*Bβ*(Kγ+2*Real.pi*Bγ):=by positivity
        nlinarith [mul_nonneg hBβ0 hBγ0]
      exact h0.trans (by simpa using mul_le_mul_of_nonneg_left hW (show 0≤C by dsimp [C];positivity)))
  · refine hh.trans ?_
    change _≤C*W
    have A:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβw (show 0≤10*Rβ by positivity)) hBγ0
    have B:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγw (show 0≤10*Rγ by positivity)) hBβ0
    have D:=mul_le_mul_of_nonneg_left hW (show 0≤10*Bβ*Bγ by positivity)
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg hBβ0 hBγ0) hW0]

def rotateSymbol (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool):Symbol:=
  ⟨rotateWave β γ lam mu θ u v H,rotateWave_measurable β γ lam mu θ u v H,by
    obtain ⟨Bβ,hβ⟩:=β.compact.exists_bound_of_continuous β.smooth.continuous
    obtain ⟨Bγ,hγ⟩:=γ.compact.exists_bound_of_continuous γ.smooth.continuous
    exact ⟨Bβ*Bγ,rotateWave_bound β γ hβ hγ lam mu θ u v H⟩⟩

/-- Actual rotating/translated localized multipliers L² energy bound for every
finite ordered list in one angular turn. The test g is any actual measurable finite
selector (in particular the finite maximum). -/
theorem actual_rotating_selector (β γ:Cutoff):
  ∃ C:ℝ,0 < C∧∀ (lam mu u v:ℝ),0 < lam→0 < mu→∀ (H:Bool) (θ:ℕ→ℝ),
    Monotone θ→(∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (f:L2) (g:Plane→ℝ),
    AEStronglyMeasurable g volume→
    (∀ᵐ x ∂(volume:Measure Plane),∃ j≤M,g x=‖T (rotateSymbol β γ lam mu (θ j) u v H) f x‖)→
    Integrable (fun x=>g x^2)∧(∫ x,g x^2)≤(C*(1 + |u| + |v|)*Real.log (2+(M:ℝ))*‖f‖)^2:=by
  obtain ⟨A,hA,hV⟩:=actual_rotate_variation β γ
  let C:=3*A/Real.log 2
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro lam mu u v hlam hmu H θ hm hθ M f g hg hchoose
  let L:=Nat.log 2 M+1
  let m:=fun j=>rotateSymbol β γ lam mu (θ j) u v H
  let W:=1 + |u| + |v|
  have W0:0≤W:=by dsimp [W];positivity
  have hm0:∀ ξ,‖m 0 ξ‖≤A*W:=fun ξ=>(hV lam mu u v hlam hmu H θ hm hθ (2^L) ξ).1
  have hTV:∀ ξ,∑ k∈range (2^L),‖m (k+1) ξ-m k ξ‖≤A*W:=fun ξ=>(hV lam mu u v hlam hmu H θ hm hθ (2^L) ξ).2
  have hc:∀ᵐ x ∂(volume:Measure Plane),∃ j < 2^L,g x=‖T (m j) f x‖:=by
    filter_upwards [hchoose] with x hx
    obtain ⟨j,hj,hj'⟩:=hx
    exact ⟨j,hj.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) M),hj'⟩
  obtain ⟨hi,h⟩:=actual_dyadic_max_energy m f L (mul_nonneg hA.le W0) hm0 hTV g hg hc
  refine ⟨hi,h.trans ?_⟩
  have hL:((L:ℝ)+1)≤3*Real.log (2+(M:ℝ))/Real.log 2:=by
    have H:=logDepth_le M
    push_cast at H
    dsimp [L];push_cast;linarith
  apply pow_le_pow_left₀ (by positivity)
  dsimp [C]
  have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (mul_nonneg hA.le W0)) (norm_nonneg f)
  change ((L:ℝ)+1)*(A*W)*‖f‖≤3*A/Real.log 2*W*Real.log (2+(M:ℝ))*‖f‖
  convert HH using 1 <;> ring

end
end R210.Actual

end
