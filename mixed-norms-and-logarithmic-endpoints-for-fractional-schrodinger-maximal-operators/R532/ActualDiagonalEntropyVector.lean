module
public import R532.ActualDiagonalEntropyScalar
@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section

def diagonalEntropy {ι:Type*}(S:Finset ι)(q:ι→ℝ):ℝ:= -∑i∈S,q i*Real.log (q i)

theorem diagonalEntropy_bounds {ι:Type*}(S:Finset ι)(q:ι→ℝ)
    (hq:∀i∈S,0≤q i)(hSum:∑i∈S,q i=1):
    0≤diagonalEntropy S q∧diagonalEntropy S q≤Real.log S.card:=by
  have hS:S.Nonempty:=by by_contra H;rw[Finset.not_nonempty_iff_eq_empty.mp H,Finset.sum_empty] at hSum;norm_num at hSum
  have hCard:0<(S.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hS
  have hle (i:ι)(hi:i∈S):q i≤1:=by rw[←hSum];exact Finset.single_le_sum hq hi
  constructor
  · unfold diagonalEntropy
    apply neg_nonneg.mpr
    exact Finset.sum_nonpos (fun i hi=>mul_nonpos_of_nonneg_of_nonpos (hq i hi) (Real.log_nonpos (hq i hi) (hle i hi)))
  · let d:ℝ:=(S.card:ℝ)⁻¹
    have hd:0<d:=inv_pos.mpr hCard
    have hP:∀i∈S,0≤q i*Real.log (q i)+q i*Real.log S.card-q i+d:=by
      intro i hi
      rcases eq_or_lt_of_le (hq i hi) with hz|hp
      · simp[←hz,hd.le]
      have H:=mul_nonneg hd.le (diagonalEntropyPhi_nonneg (div_nonneg hp.le hd.le))
      unfold diagonalEntropyPhi at H
      have hQ:q i/d=q i*S.card:=by dsimp[d];rw[div_inv_eq_mul]
      rw[hQ,Real.log_mul hp.ne' hCard.ne'] at H
      have hMul:d*(q i*(S.card:ℝ))=q i:=by dsimp[d];field_simp
      have he:d*(q i*(S.card:ℝ)*(Real.log (q i)+Real.log S.card)-q i*(S.card:ℝ)+1)=
          q i*Real.log (q i)+q i*Real.log S.card-q i+d:=by
        calc
          _=(d*(q i*S.card))*(Real.log (q i)+Real.log S.card)-d*(q i*S.card)+d:=by ring
          _=_:=by rw[hMul];ring
      rwa[he] at H
    have H:=Finset.sum_nonneg hP
    rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ←Finset.sum_mul,hSum,one_mul,Finset.sum_const,nsmul_eq_mul] at H
    have hD:(S.card:ℝ)*d=1:=by dsimp[d];field_simp
    rw[hD] at H
    unfold diagonalEntropy
    linarith

theorem diagonalEntropy_parent_step {ι κ:Type*}(P:Finset ι)(I:Finset κ)
    (w:ι→ℝ)(q:ι→κ→ℝ)(W:ℝ)(p:κ→ℝ)
    (hw:∀i∈P,0≤w i)(hq:∀i∈P,∀k∈I,0≤q i k)(hW:0≤W)(hp:∀k∈I,0≤p k)
    (hws:∑i∈P,w i=W)(hps:∀k∈I,∑i∈P,w i*q i k=W*p k):
    diagonalEntropyC*(∑i∈P,∑k∈I,if 2*p k<q i k then w i*q i k else 0)≤
      W*diagonalEntropy I p-∑i∈P,w i*diagonalEntropy I (q i):=by
  rw[Finset.sum_comm,Finset.mul_sum]
  calc
    _≤∑k∈I,((∑i∈P,w i*q i k*Real.log (q i k))-W*p k*Real.log (p k)):=by
      apply Finset.sum_le_sum
      intro k hk
      exact diagonalEntropy_scalar_step P w (fun i=>q i k) W (p k) hw (fun i hi=>hq i hi k hk) hW (hp k hk) hws (hps k hk)
    _=W*diagonalEntropy I p-∑i∈P,w i*diagonalEntropy I (q i):=by
      rw[Finset.sum_sub_distrib,Finset.sum_comm]
      unfold diagonalEntropy
      simp only[mul_neg,Finset.sum_neg_distrib]
      have he:(∑i∈P,w i*(∑k∈I,q i k*Real.log (q i k)))=
          ∑i∈P,∑k∈I,w i*q i k*Real.log (q i k):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw[Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      have hP:(∑k∈I,W*p k*Real.log (p k))=W*(∑k∈I,p k*Real.log (p k)):=by
        rw[Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      rw[he,hP]
      ring
end
end R532
