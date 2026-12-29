module
public import R532.ActualSPUnusedLevels
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spPhysicalBlocks_exp_valid {N bot top:ℕ}{b:ℕ→ℕ}{Qs:List SPPhysicalBlock}
    (h:spPhysicalBlocksValid N bot b Qs top):
    ∀Q∈Qs,Q.m≤ Q.exp b:=by
  induction Qs generalizing top with
  |nil=>simp
  |cons Q rest ih=>
    obtain ⟨ht,h1,h2,h3,hm,hRest⟩:=h
    intro Q' hQ'
    rcases List.mem_cons.mp hQ' with he|hOld
    · rwa [he]
    · exact ih hRest Q' hOld

theorem spAmpLedger (T:ℕ)(b e:ℕ→ℕ)(Qs:List SPPhysicalBlock)
    (h:∀Q∈Qs,Q.m≤ Q.exp b):
    let sh:=Qs.map (SPPhysicalBlock.layer T b e)
    spAmpLeafExp sh=spPhysicalExpSum b Qs∧
    spAmpBase sh+spPhysicalMSum Qs=spPhysicalExpSum b Qs+2*Qs.length∧
    spAmpBudget sh=spPhysicalMSum Qs+2*Qs.length:=by
  induction Qs with
  |nil=>simp [spAmpLeafExp,spAmpBase,spAmpBudget,spPhysicalExpSum,spPhysicalMSum]
  |cons Q rest ih=>
    have hm:=h Q (by simp)
    obtain ⟨hExp,hBase,hBud⟩:=ih (fun Q' hQ'=>h Q' (List.mem_cons_of_mem _ hQ'))
    simp only [List.map_cons,spAmpLeafExp,spAmpBase,spAmpBudget,spPhysicalExpSum,spPhysicalMSum,List.length_cons,SPPhysicalBlock.layer]
    change Q.m+(Q.exp b-Q.m)+spAmpLeafExp (List.map (SPPhysicalBlock.layer T b e) rest)=Q.exp b+spPhysicalExpSum b rest∧
      (Q.exp b-Q.m+2+spAmpBase (List.map (SPPhysicalBlock.layer T b e) rest))+(Q.m+spPhysicalMSum rest)=Q.exp b+spPhysicalExpSum b rest+2*(rest.length+1)∧
      Q.m+2+spAmpBudget (List.map (SPPhysicalBlock.layer T b e) rest)=Q.m+spPhysicalMSum rest+2*(rest.length+1)
    omega

/-- Arithmetic end of the true finite amplification.  The gain is
uniformly exponential in the number of coarse blocks, after every
actual branch thinning and the entire coarse-tail loss. -/
theorem spAmp_gain_budget {N P₀ Q₀ L B t a E M d U V G Z:ℕ}
    (hN:0<N)(ht:t≤ N)(ha:a≤ t)(hGood:N≤ P₀*t)
    (hQ:100*P₀≤ Q₀)(hTail:Q₀*(t-a)≤ N)
    (hB:1000*P₀*(L+10)≤ B)
    (hDepth:d≤ t)(hM:B*a≤ 2*M+t)(hLoss:100*V≤ 100*E+B*a+100*t)
    (hUnused:U≤ B*(t-a))
    (hLedger:2*Z+M≤ 2*E+6*d+2)
    (hTotal:G=V+U):
    G+L*N+10*N+Z≤ 2*E:=by
  have hRem:100*(t-a)≤ t:=by
    have H1:=Nat.mul_le_mul_right (t-a) hQ
    have H2:100*P₀*(t-a)≤ P₀*t:=H1.trans (hTail.trans hGood)
    by_contra! hn
    have hp:0<P₀:=by by_contra! hz;rw [show P₀=0 by omega,zero_mul] at hGood;omega
    have HH:=Nat.mul_lt_mul_of_pos_left hn hp
    nlinarith only [H2,HH]
  have hRemB:100*(B*(t-a))≤ B*t:=by
    have H:=Nat.mul_le_mul_left B hRem
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
  have hBAeq:B*t=B*a+B*(t-a):=by rw [←Nat.mul_add,Nat.add_sub_of_le ha]
  have hRemSmall:50*(B*(t-a))≤ B*a:=by omega
  have ha2:t≤ 2*a:=by omega
  have hGood2:N≤ 2*P₀*a:=hGood.trans (by have H:=Nat.mul_le_mul_left P₀ ha2;simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H)
  have hBa:500*(L+10)*N≤ B*a:=by
    have H1:=Nat.mul_le_mul_left (500*(L+10)) hGood2
    have H2:=Nat.mul_le_mul_right a hB
    exact H1.trans (by nlinarith only [H2])
  have hBa':500*(L*N)+5000*N≤ B*a:=by nlinarith only [hBa]
  omega

end
end R532
