module
public import R532.ActualSPBinaryChooser
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact signed gap between real integer leaves in two actual children. -/
theorem spLeaf_gap_of_div {M k u v a b q:ℕ}(hM:0<M)(hq:0<q)
    (hu:u/M^k=a)(hv:v/M^k=b)(hGap:4*q≤ b-a)(hHi:b-a<8*q):
    (3*(q:ℝ)*(M:ℝ)^k≤(v:ℝ)-(u:ℝ))∧
      (v:ℝ)-(u:ℝ)≤ 9*(q:ℝ)*(M:ℝ)^k:=by
  have hAB:a<b:=by omega
  have huL:a*M^k≤ u:=(Nat.le_div_iff_mul_le (by positivity)).1 hu.ge
  have huU:u<(a+1)*M^k:=(Nat.div_lt_iff_lt_mul (by positivity)).1 (by omega)
  have hvL:b*M^k≤ v:=(Nat.le_div_iff_mul_le (by positivity)).1 hv.ge
  have hvU:v<(b+1)*M^k:=(Nat.div_lt_iff_lt_mul (by positivity)).1 (by omega)
  have huL':(a:ℝ)*(M:ℝ)^k≤ u:=by exact_mod_cast huL
  have huU':(u:ℝ)<((a:ℝ)+1)*(M:ℝ)^k:=by exact_mod_cast huU
  have hvL':(b:ℝ)*(M:ℝ)^k≤ v:=by exact_mod_cast hvL
  have hvU':(v:ℝ)<((b:ℝ)+1)*(M:ℝ)^k:=by exact_mod_cast hvU
  have hG:4*(q:ℝ)≤(b:ℝ)-(a:ℝ):=by
    have H:4*(q:ℝ)+a≤(b:ℝ):=by exact_mod_cast (show 4*q+a≤b by omega)
    linarith only [H]
  have hH:(b:ℝ)-(a:ℝ)<8*(q:ℝ):=by
    have H:(b:ℝ)<(a:ℝ)+8*q:=by exact_mod_cast (show b<a+8*q by omega)
    linarith only [H]
  have hq1:(1:ℝ)≤q:=by exact_mod_cast hq
  have hP:0≤(M:ℝ)^k:=by positivity
  constructor
  · have H:3*(q:ℝ)≤(b:ℝ)-(a:ℝ)-1:=by linarith only [hG,hq1]
    nlinarith only [mul_le_mul_of_nonneg_right H hP,huU',hvL']
  · have H:(b:ℝ)-(a:ℝ)+1≤ 9*(q:ℝ):=by linarith only [hH,hq1]
    nlinarith only [mul_le_mul_of_nonneg_right H hP,huL',hvU']

/-- Binary first-difference geometry on genuine leaves, all paths
retaining their exact physical parent. -/
theorem spBinaryLeaf_signed {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (C:SPBinaryChoice T N S b e)(p:ℕ)(hp:p∈wwNodeSet (2^T) S N)
    (u v:ℕ→Bool)(k:ℕ)(hk:k<N)(hb:0<b k)
    (hSame:∀j,k<j→ j<N→ u j=v j)(hu:u k=false)(hv:v k=true):
    3*(2:ℝ)^(e k)*(2^T:ℝ)^k≤(spDescend C.child v N p:ℝ)-(spDescend C.child u N p:ℝ)∧
      (spDescend C.child v N p:ℝ)-(spDescend C.child u N p:ℝ)≤ 9*(2:ℝ)^(e k)*(2^T:ℝ)^k:=by
  obtain ⟨q,hq,h1,h2⟩:=spDescend_common C u v k N le_rfl hk p hp hSame
  have hC0:=(C.mem k hk q hq false).1
  have hC1:=(C.mem k hk q hq true).1
  have huE:spDescend C.child u (k+1) q/(2^T)^k=C.child k q false:=by
    change spDescend C.child u k (C.child k q (u k))/(2^T)^k=_
    rw [hu]
    exact (spDescend_actual C u k hk.le _ hC0).2
  have hvE:spDescend C.child v (k+1) q/(2^T)^k=C.child k q true:=by
    change spDescend C.child v k (C.child k q (v k))/(2^T)^k=_
    rw [hv]
    exact (spDescend_actual C v k hk.le _ hC1).2
  obtain ⟨hLt,hG,hHi⟩:=C.active k hk q hq hb
  rw [h1,h2]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using spLeaf_gap_of_div (M:=2^T) (by positivity)
    (show 0<2^(e k) by positivity) huE hvE hG hHi

structure SPBinaryLeaf (T N:ℕ)(S:Finset ℕ)(b e:ℕ→ℕ) where
  leaf : (ℕ→Bool)→ℕ
  mem : ∀p,leaf p∈S
  signed : ∀u v:ℕ→Bool,∀k<N,0<b k→
    (∀j,k<j→ j<N→ u j=v j)→ u k=false→ v k=true→
      3*(2:ℝ)^(e k)*(2^T:ℝ)^k≤(leaf v:ℝ)-(leaf u:ℝ)∧
      (leaf v:ℝ)-(leaf u:ℝ)≤ 9*(2:ℝ)^(e k)*(2^T:ℝ)^k

theorem spBinaryLeaf_actual {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hS:S.Nonempty)(hP:spProfile T N S b e):
    Nonempty (SPBinaryLeaf T N S b e):=by
  obtain ⟨C⟩:=spBinaryChoice_exists hP
  obtain ⟨p,hp⟩:=hS.image (fun i=>i/(2^T)^N)
  refine ⟨⟨fun u=>spDescend C.child u N p,fun u=>(spDescend_actual C u N le_rfl p hp).1,?_⟩⟩
  exact fun u v k hk hb hsame h0 h1=>spBinaryLeaf_signed C p hp u v k hk hb hsame h0 h1

theorem spBinaryLeaf_same {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (C:SPBinaryChoice T N S b e)(u v:ℕ→Bool):
    ∀k≤N,∀p:ℕ,(∀j<k,u j=v j)→
      spDescend C.child u k p=spDescend C.child v k p:=by
  intro k
  induction k with
  |zero=>simp [spDescend]
  |succ k ih=>
    intro hk p h
    simp only [spDescend,h k (by omega)]
    exact ih (by omega) _ (fun j hj=>h j (by omega))

end
end R532
