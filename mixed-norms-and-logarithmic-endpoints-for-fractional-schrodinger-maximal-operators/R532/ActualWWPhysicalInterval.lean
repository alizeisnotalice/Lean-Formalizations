module
public import R532.ActualWWPhysicalGamma
public import R532.OS29.BranchGridNC

@[expose] public section
namespace R532
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4200000

/-- Original one-dimensional physical coordinate of a fine label.
An arbitrary point belongs to its actual half-open interval. -/
def wwOneCell (m a i:ℕ)(x:ℝ):Prop:=
  OS29.delta (m*a)*(i:ℝ) ≤ x∧x < OS29.delta (m*a)*((i:ℝ)+1)

theorem wwOneMesh_mul_parent {m a j:ℕ}(hj:j ≤ a):
    OS29.delta (m*a)*(((2^m)^ (a-j):ℕ):ℝ)=OS29.delta (m*j):=by
  have he:m*j+m*(a-j)=m*a:=by rw [←Nat.mul_add];congr;omega
  have H:=OS29.delta_mul_subscale_base (m*j) (m*(a-j))
  rw [he,OS29.gridBase_real] at H
  simpa [Nat.cast_pow,pow_mul] using H

/-- True ancestor of any fine physical cell at the chosen coarser
dyadic depth, including its boundary convention. -/
theorem wwOneCell_parent {m a j i:ℕ}(hj:j ≤ a){x:ℝ}(hx:wwOneCell m a i x):
    wwOneCell m j (i/(2^m)^(a-j)) x:=by
  let M:ℕ:=(2^m)^(a-j)
  let q:=i/M
  have hM:0 < M:=by dsimp[M];positivity
  have hL:q*M ≤ i:=Nat.div_mul_le_self _ _
  have hR:i+1 ≤ (q+1)*M:=by
    have H:=Nat.mod_add_div i M
    have H':=Nat.mod_lt i hM
    dsimp[q]
    rw [Nat.add_mul,one_mul]
    nlinarith
  have hmesh:OS29.delta (m*a)*(M:ℝ)=OS29.delta (m*j):=wwOneMesh_mul_parent hj
  have hδ:=OS29.delta_pos (m*a)
  have hL':(q:ℝ)*M ≤ i:=by exact_mod_cast hL
  have hR':(i:ℝ)+1 ≤ ((q:ℝ)+1)*M:=by exact_mod_cast hR
  change OS29.delta (m*j)*(q:ℝ) ≤ x∧x < OS29.delta (m*j)*((q:ℝ)+1)
  rw [←hmesh]
  have hLL:OS29.delta (m*a)*(M:ℝ)*(q:ℝ) ≤ OS29.delta (m*a)*(i:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_left hL' hδ.le]
  have hRR:OS29.delta (m*a)*((i:ℝ)+1) ≤ OS29.delta (m*a)*(M:ℝ)*((q:ℝ)+1):=by nlinarith only [mul_le_mul_of_nonneg_left hR' hδ.le]
  exact ⟨hLL.trans hx.1,hx.2.trans_le hRR⟩

/-- At any actual physical interval of radius r no larger than the
selected dyadic scale, at most five coarse cells can be touched.
The arbitrary fine positions remain inside their actual cells. -/
theorem ww_actual_one_interval_parent_count {m a j:ℕ}(hj:j ≤ a)
    (S:Finset ℕ)(x:ℕ → ℝ)(hX:∀i∈S,wwOneCell m a i (x i))
    (c r:ℝ)(hr:0 ≤ r)(hrD:r ≤ OS29.delta (m*j)):
    (((S.filter (fun i=> |x i-c| ≤ r)).image (fun i=> i/(2^m)^(a-j))).card:ℝ) ≤ 5:=by
  let P:=S.filter (fun i=> |x i-c| ≤ r)
  let Q:=P.image (fun i=> i/(2^m)^(a-j))
  let Z:=Q.image Int.ofNat
  let D:=OS29.delta (m*j)
  have hD:=OS29.delta_pos (m*j)
  have hQ:∀z∈Z,|D*(z:ℝ)-c| ≤ 2*D:=by
    intro z hz
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨hiS,hiR⟩:=Finset.mem_filter.mp hi
    obtain ⟨hL,hR⟩:=wwOneCell_parent hj (hX i hiS)
    obtain ⟨h1,h2⟩:=abs_le.mp hiR
    change |D*((i/(2^m)^(a-j):ℕ):ℝ)-c| ≤ 2*D
    dsimp[D]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have H:=OS29.integer_interval_count D hD c (2*D) (by positivity) Z hQ
  have he:2*(2*D)/D+1=5:=by field_simp [show D≠0 from hD.ne'] <;> ring
  rw [he,Finset.card_image_of_injective _ Int.ofNat_injective] at H
  exact H

theorem ww_actual_one_interval_count {m a j:ℕ}(hj:j ≤ a)
    (S:Finset ℕ)(x:ℕ → ℝ)(hX:∀i∈S,wwOneCell m a i (x i))
    (c r K:ℝ)(hr:0 ≤ r)(hrD:r ≤ OS29.delta (m*j))(hK:0 ≤ K)
    (hFiber:∀q∈S.image (fun i=> i/(2^m)^(a-j)),
      ((S.filter (fun i=> i/(2^m)^(a-j)=q)).card:ℝ) ≤ K):
    ((S.filter (fun i=> |x i-c| ≤ r)).card:ℝ) ≤ 5*K:=by
  let P:=S.filter (fun i=> |x i-c| ≤ r)
  let v:=fun i:ℕ=> i/(2^m)^(a-j)
  have hCard:((P.image v).card:ℝ) ≤ 5:=ww_actual_one_interval_parent_count hj S x hX c r hr hrD
  have H:P.card=∑q∈P.image v,(P.filter (fun i=> v i=q)).card:=Finset.card_eq_sum_card_image _ _
  change (P.card:ℝ) ≤ _
  rw [H,Nat.cast_sum]
  calc
    _ ≤ ∑q∈P.image v,K:=Finset.sum_le_sum (fun q hq=> 
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) :
        ((P.filter (fun i=> v i=q)).card:ℝ) ≤ (S.filter (fun i=> v i=q)).card).trans
        (hFiber q (Finset.image_subset_image (Finset.filter_subset _ _) hq)))
    _=((P.image v).card:ℝ)*K:=by simp [nsmul_eq_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right hCard hK

end
end R532
