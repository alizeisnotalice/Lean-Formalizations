module
public import R604.ActualConflictMomentBound
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

def markOrderKey {α κ:Type*}[Fintype α] (key:α→κ)(a:α):Lex (κ×Fin (Fintype.card α)):=
  toLex (key a,Fintype.equivFin α a)

theorem markOrderKey_injective {α κ:Type*}[Fintype α] (key:α→κ):Function.Injective (markOrderKey key):=by
  intro a b h
  exact (Fintype.equivFin α).injective (congrArg Prod.snd ((toLex.injective h)))

def markRank {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    (key:α→κ)(a:α):ℕ:=((Finset.univ:Finset α).filter (fun b=>markOrderKey key b<markOrderKey key a)).card

theorem markRank_strict {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    (key:α→κ){a b:α}(h:markOrderKey key a<markOrderKey key b):markRank key a<markRank key b:=by
  unfold markRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.trans h⟩
  · intro hEq
    have hn:a∉(Finset.univ:Finset α).filter (fun x=>markOrderKey key x<markOrderKey key a):=by simp
    exact hn (hEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem markRank_lt_iff {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    (key:α→κ)(a b:α):markRank key a<markRank key b↔markOrderKey key a<markOrderKey key b:=by
  constructor
  · intro h
    rcases lt_trichotomy (markOrderKey key a) (markOrderKey key b) with h1|h1|h1
    · exact h1
    · have he:=markOrderKey_injective key h1
      simp [he] at h
    · have H:=markRank_strict key h1
      omega
  · exact markRank_strict key

theorem markRank_injective {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    (key:α→κ):Function.Injective (markRank key):=by
  intro a b h
  rcases lt_trichotomy (markOrderKey key a) (markOrderKey key b) with h1|h1|h1
  · have H:=markRank_strict key h1
    omega
  · exact markOrderKey_injective key h1
  · have H:=markRank_strict key h1
    omega

theorem markRank_of_key_lt {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    (key:α→κ){a b:α}(h:key a<key b):markRank key a<markRank key b:=by
  apply markRank_strict key
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

theorem markRank_congr_on {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    {key key':α→κ}{a b:α}(ha:key a=key' a)(hb:key b=key' b):
    markRank key a<markRank key b↔markRank key' a<markRank key' b:=by
  simp only [markRank_lt_iff,markOrderKey,ha,hb]

theorem adjacentPairs_rank_congr {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    (A:Finset α)(key key':α→κ)(h:∀a∈A,key a=key' a):
    adjacentPairs A (markRank key)=adjacentPairs A (markRank key'):=by
  ext p
  rcases p with ⟨a,b⟩
  rw [adjacentPairs_mem,adjacentPairs_mem]
  constructor <;> rintro ⟨ha,hb,hab,hG⟩
  · refine ⟨ha,hb,(markRank_congr_on (h a ha) (h b hb)).mp hab,?_⟩
    intro c hc hC
    exact hG c hc ⟨(markRank_congr_on (h a ha) (h c hc)).mpr hC.1,(markRank_congr_on (h c hc) (h b hb)).mpr hC.2⟩
  · refine ⟨ha,hb,(markRank_congr_on (h a ha) (h b hb)).mpr hab,?_⟩
    intro c hc hC
    exact hG c hc ⟨(markRank_congr_on (h a ha) (h c hc)).mp hC.1,(markRank_congr_on (h c hc) (h b hb)).mp hC.2⟩

end
end R604
