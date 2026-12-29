module
public import R532.ActualABCPopularDifference

@[expose] public section
namespace R532
open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Translation followed by physical δ-nearness costs only seven
quantizer bins, uniformly in the real translation. -/
theorem abc_near_translate_bound {d a:ℝ}(hd:0<d)(Z Y:Finset ℝ)
    (hNear:∀z∈Z,∃y∈Y,|z+a-y|≤d):
    spN d Z≤7*spN d Y := by
  let S:Finset ℤ := (spGrid d Y).image (fun j=>j-spFloor d a)
  let I:Finset ℤ := Finset.Icc (-3) 3
  have hSub:spGrid d Z⊆S+I:=by
    intro q hq
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨y,hy,he⟩:=hNear z hz
    have hClose:=spFloor_close hd hd.le he
    rw [div_self hd.ne'] at hClose
    have hMem:spFloor d y-spFloor d a∈S:=
      Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hy,rfl⟩
    let t:=spFloor d z-(spFloor d y-spFloor d a)
    have hT : t∈I:=by
      rw [Finset.mem_Icc]
      have hu: |(t:ℝ)|≤3:=by
        rcases spFloor_add d z a with h|h <;> rw [h] at hClose <;>
          push_cast at hClose ⊢ <;> dsimp[t] <;> push_cast <;>
          rw [abs_le] at hClose ⊢ <;> constructor <;> linarith
      have huv:=abs_le.mp hu
      exact ⟨by exact_mod_cast huv.1,by exact_mod_cast huv.2⟩
    exact Finset.mem_add.mpr ⟨_,hMem,t,hT,by dsimp[t]; ring⟩
  have hI : I.card=7 := by simp [I,Int.card_Icc]
  have hS : S.card≤(spGrid d Y).card := Finset.card_image_le
  have hN: (spGrid d Z).card≤7*(spGrid d Y).card:=by
    calc
      _≤(S+I).card:=Finset.card_le_card hSub
      _≤S.card*I.card:=Finset.card_add_le
      _≤_:=by rw [hI];omega
  unfold spN
  exact_mod_cast hN

/-- Metric sum-product weak reduction with explicit inputs from the
genuine robust expansion property. In particular, asymmetric BSG is
not required: choose a large Plünnecke subset *before* averaging
collisions, and transfer a single popular translated C-subset. -/
theorem abc_weak_from_expansion {d K:ℝ}(hd:0<d)(hK:0<K)
    (A B C:Finset ℝ)(hA:A.Nonempty)(hB:B.Nonempty)(hC:C.Nonempty)
    (hSep:∀a∈A,∀b∈A,a≠b→d≤|a-b|)
    (c₁ c₂:ℝ)(hc₁:c₁∈C)(hc₂:c₂∈C)
    (E:Finset (ℝ×ℝ))(hE:(E.card:ℝ)≤(B.card:ℝ)^2/(8*K))
    (hExpand:∀b∈B,∀b'∈B,(b,b')∉E→∀C'⊆C,(C.card:ℝ)/(8*K)≤C'.card→
       1344*K^2*A.card<spN d (abcDil (b'-b) C'+abcDil c₁ B+abcDil c₂ B)):
    ∃c∈C,K*A.card<spN d (A+abcDil c B) := by
  by_contra hNo
  push_neg at hNo
  have hInj:Set.InjOn (spFloor d) (↑A:Set ℝ):=by
    simpa only [add_zero] using abc_shift_floor_inj hd A hSep 0
  obtain ⟨X,hX,hhalf,hGrowth⟩:=abc_metric_large_plunnecke d A (abcDil c₁ B) (abcDil c₂ B) hA hInj hK.le
    (hNo c₁ hc₁) (hNo c₂ hc₂)
  have hSepX:∀a∈X,∀b∈X,a≠b→d≤|a-b|:=fun a ha b hb hne=>hSep a (hX ha) b (hX hb) hne
  obtain ⟨b,hb,b',hb',hbad,a,ha,hC'⟩:=abc_difference_popular hd hK A X B C hX hA hB hC hhalf hSepX hNo E hE
  let C':=abcGoodC d X C a b b'
  have hCsub:C'⊆C:=Finset.filter_subset _ _
  let Z:=abcDil (b'-b) C'+abcDil c₁ B+abcDil c₂ B
  let Y:=X+abcDil c₁ B+abcDil c₂ B
  have hNear:∀z∈Z,∃y∈Y,|z+a-y|≤d:=by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨t,ht,w,hw,rfl⟩:=Finset.mem_add.mp hu
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨hcC,x,hx,hEq⟩:=Finset.mem_filter.mp hc
    have hdist:=abc_same_floor_close hd hEq
    refine ⟨x+w+v,Finset.mem_add.mpr ⟨_,Finset.mem_add.mpr ⟨x,hx,w,hw,rfl⟩,v,hv,rfl⟩,?_⟩
    rw [show (b'-b)*c+w+v+a-(x+w+v)=-(x+c*b-(a+c*b')) by ring,abs_neg]
    exact hdist.le
  have hUpper:=abc_near_translate_bound hd Z Y hNear
  have hLower:=hExpand b hb b' hb' hbad C' hCsub hC'
  have hXcard:(X.card:ℝ)≤A.card:=by exact_mod_cast Finset.card_le_card hX
  have hFinal:spN d Z≤1344*K^2*A.card:=
    hUpper.trans ((mul_le_mul_of_nonneg_left hGrowth (by norm_num)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hXcard (show 0≤1344*K^2 by positivity)]))
  exact (not_lt_of_ge hFinal) hLower

end
end R532
