module
public import R532.OS23.DirectionUniform
public import R532.OS23.ProjectionScaleSplit

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem delta_neg_mono {a b:ℕ}{t:ℝ}(hab:a ≤ b)(ht:0 ≤ t):
    (delta a)^(-t) ≤ (delta b)^(-t):=by
  have hδ:delta b≤delta a:=by rw [←show a+(b-a)=b by omega];exact delta_add_le_left _ _
  exact Real.rpow_le_rpow_of_nonpos (delta_pos b) hδ (neg_nonpos.mpr ht)

theorem regular_cover_shift_exact {k d g:ℕ}{t K:ℝ}{P Q:Finset GridPoint}(hQ:Q⊆P)
    (hP:regularCover (k+d) t K P)(a:GridPoint)
    (i j:ℕ)(hi:g ≤ i)(hij:i ≤ j)(hj:j ≤ d+g)(z:GridPoint):
    ((pointFiber (j-i) ((Q.image (gridTranslate a d)).image (coarseLabel (d+g-j))) z).card:ℝ)
      ≤ K*(delta (j-i))^(-t):=by
  let i₀:=i-g
  let j₀:=j-g
  have hid:i₀≤d:=by dsimp [i₀];omega
  have hjd:j₀≤d:=by dsimp [j₀];omega
  have hij₀:i₀≤j₀:=by dsimp [i₀,j₀];omega
  have hji:j-i=j₀-i₀:=by dsimp [i₀,j₀];omega
  have hrest:d+g-j=d-j₀:=by dsimp [j₀];omega
  have hImage:((Q.image (gridTranslate a d)).image (coarseLabel (d+g-j)))=
      (Q.image (coarseLabel (d-j₀))).image (gridTranslate a j₀):=by
    rw [Finset.image_image,Finset.image_image,hrest]
    apply congrArg (fun f:GridPoint→GridPoint=>Q.image f)
    funext p
    simp only [Function.comp_apply]
    have h:=gridTranslate_coarse a j₀ (d-j₀) p
    rwa [show j₀+(d-j₀)=d by omega] at h
  let W:=Q.image (coarseLabel (d-j₀))
  let b:=gridTranslate (-a.1,-a.2) i₀ z
  have hInv:gridTranslate a i₀ b=z:=by
    apply Prod.ext <;> simp [b,gridTranslate] <;> ring
  have hFib:pointFiber (j-i) (W.image (gridTranslate a j₀)) z=
      (pointFiber (j-i) W b).image (gridTranslate a j₀):=by
    ext p
    simp only [pointFiber,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hz⟩
      refine ⟨q,⟨hq,?_⟩,rfl⟩
      apply gridTranslate_inj a i₀
      have h:=gridTranslate_coarse a i₀ (j-i) q
      rw [show i₀+(j-i)=j₀ by omega,hz] at h
      rw [hInv,←h]
    · rintro ⟨q,⟨hq,hqb⟩,rfl⟩
      refine ⟨⟨q,hq,rfl⟩,?_⟩
      have h:=gridTranslate_coarse a i₀ (j-i) q
      rwa [show i₀+(j-i)=j₀ by omega,hqb,hInv] at h
  rw [hImage,hFib,Finset.card_image_of_injective _ (gridTranslate_inj a j₀)]
  have hh:=hP (k+i₀) (by omega) (k+j₀) (by omega) (by omega) b
  rw [show k+j₀-(k+i₀)=j-i by omega,show k+d-(k+j₀)=d-j₀ by omega] at hh
  exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image hQ)):
    ((pointFiber (j-i) W b).card:ℝ) ≤ _).trans hh

/-- Real rescaling in a translated union of root grid cells. Coarser
levels lose at most the fixed number of translated cells. -/
theorem regular_cover_shift_patch {k d g:ℕ}{t K:ℝ}{P Q:Finset GridPoint}(ht:0≤t)(hK:1≤K)
    (hQ:Q⊆P)(hP:regularCover (k+d) t K P)(a:GridPoint)
    (hBox:∀p∈Q,inBox (d+g) (gridTranslate a d p)):
    regularCover (d+g) t (((2:ℝ)^g)^2*K) (Q.image (gridTranslate a d)):=by
  let S:=Q.image (gridTranslate a d)
  have hSbox:∀p∈S,inBox (d+g) p:=by
    intro p hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp;exact hBox q hq
  have hC:1≤((2:ℝ)^g)^2:=one_le_pow₀ (one_le_pow₀ (by norm_num))
  intro i hi j hj hij z
  by_cases hgi:g ≤ i
  · exact (regular_cover_shift_exact hQ hP a i j hgi hij hj z).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith : 0≤K) hC) (Real.rpow_nonneg (delta_pos _).le _))
  · let V:=S.image (coarseLabel (d+g-j))
    have hVbox:∀v∈V,inBox j v:=by
      intro v hv
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
      exact coarseLabel_box_general j (d+g-j) (by rw [show j+(d+g-j)=d+g by omega];exact hSbox p hp)
    have hsub:(pointFiber (j-i) V z).card≤V.card:=Finset.card_filter_le _ _
    have hpow:1≤(delta (j-i))^(-t):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (neg_nonpos.mpr ht)
    by_cases hjg:j ≤ g
    · have hcard:((V.card):ℝ)≤((2:ℝ)^g)^2:=by
        calc
          _ ≤ ((2:ℝ)^j)^2:=by exact_mod_cast gridBox_card j V hVbox
          _ ≤ _:=pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hjg) _
      exact (by exact_mod_cast hsub : ((pointFiber (j-i) V z).card:ℝ)≤V.card).trans
        (hcard.trans (by have hh:1≤K*(delta (j-i))^(-t):=one_le_mul_of_one_le_of_one_le hK hpow
                         simpa only [mul_assoc] using le_mul_of_one_le_right (by positivity : 0≤((2:ℝ)^g)^2) hh))
    · have hgj:g ≤ j:=by omega
      let A:=V.image (coarseLabel (j-g))
      have hAbox:∀v∈A,inBox g v:=by
        intro v hv
        obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
        exact coarseLabel_box_general g (j-g) (by rw [show g+(j-g)=j by omega];exact hVbox p hp)
      have hA:((A.card):ℝ)≤((2:ℝ)^g)^2:=by exact_mod_cast gridBox_card g A hAbox
      have hV:((V.card):ℝ)≤((A.card):ℝ)*(K*(delta (j-g))^(-t)):=by
        rw [←pointFiber_card_sum (j-g) V]
        calc
          _ ≤ ∑q∈A,K*(delta (j-g))^(-t):=Finset.sum_le_sum fun q _=>regular_cover_shift_exact hQ hP a g j le_rfl hgj hj q
          _ = _:=by simp [nsmul_eq_mul]
      exact (by exact_mod_cast hsub : ((pointFiber (j-i) V z).card:ℝ)≤V.card).trans
        (hV.trans (by
          calc
            _ ≤ ((2:ℝ)^g)^2*(K*(delta (j-g))^(-t)):=mul_le_mul_of_nonneg_right hA (mul_nonneg (by linarith) (Real.rpow_nonneg (delta_pos _).le _))
            _ ≤ _:=by
              rw [←mul_assoc]
              exact mul_le_mul_of_nonneg_left (delta_neg_mono (show j-g≤j-i by omega) ht) (mul_nonneg (by positivity) (by linarith))))

end
end R532.OS23
