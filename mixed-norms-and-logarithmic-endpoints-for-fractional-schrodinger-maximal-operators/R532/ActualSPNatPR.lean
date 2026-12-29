module
public import R532.ActualSPTreeCount
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spIntNat (S:Finset ℕ):Finset ℤ:=S.image Int.ofNat

theorem spIntNat_card (S:Finset ℕ):(spIntNat S).card=S.card:=by
  exact Finset.card_image_of_injective S (fun _ _ h=>Int.ofNat.inj h)

theorem spIntNat_add (S U:Finset ℕ):spIntNat (S+U)=spIntNat S+spIntNat U:=by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,huz⟩:=Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.mem_add.mp hu
    exact Finset.mem_add.mpr ⟨(x:ℤ),Finset.mem_image_of_mem _ hx,(y:ℤ),Finset.mem_image_of_mem _ hy,by rw [←Int.natCast_add,hxy];exact huz⟩
  · intro hz
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.mem_add.mp hz
    obtain ⟨u,hu,hux⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,hvy⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨u+v,Finset.mem_add.mpr ⟨u,hu,v,hv,rfl⟩,by change ((u+v:ℕ):ℤ)=z;rw [Int.natCast_add];exact (congrArg₂ (·+·) hux hvy).trans hxy⟩

theorem spIntNat_nsmul (S:Finset ℕ)(m:ℕ):spIntNat (m • S)=m • spIntNat S:=by
  induction m with
  |zero=>simp [spIntNat,←Finset.singleton_zero]
  |succ m ih=>rw [succ_nsmul,succ_nsmul,spIntNat_add,ih]

/-- Actual integer Plünnecke bound, with a dyadic cardinal
doubling constant. -/
theorem spNatPR_actual {A:Finset ℕ}(hA:A.Nonempty){D:ℕ}
    (hD:(A+A).card≤ 2^D*A.card)(m:ℕ):
    (m • A).card≤ 2^(D*m)*A.card:=by
  let U:=spIntNat A
  have hU:U.Nonempty:=hA.image Int.ofNat
  have hPos:(0:ℚ≥0)<U.card:=by exact_mod_cast hU.card_pos
  have hSum:(U+U).card≤ 2^D*U.card:=by
    dsimp [U]
    rw [←spIntNat_add,spIntNat_card,spIntNat_card]
    exact hD
  have hSumQ:((U+U).card:ℚ≥0)≤ (2:ℚ≥0)^D*U.card:=by exact_mod_cast hSum
  have H:=Finset.pluennecke_ruzsa_inequality_nsmul_add hU U m
  have hQ:((m • U).card:ℚ≥0)≤ (2:ℚ≥0)^(D*m)*U.card:=by
    apply H.trans
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hPos).2 hSumQ) _) hPos.le
  have hN:(m • U).card≤ 2^(D*m)*U.card:=by exact_mod_cast hQ
  dsimp [U] at hN
  rwa [←spIntNat_nsmul,spIntNat_card,spIntNat_card] at hN

end
end R532
