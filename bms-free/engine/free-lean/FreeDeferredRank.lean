import FreeDeferredLower
import FreeDeferredTurn
/-! A marked source can delay low edges until a later high cut.
The target can have arbitrary backwards parents in any height. -/
namespace BM.Table.Free.Deferred.Maps
set_option autoImplicit false
variable {h : Nat} {A B : Table h} {f : Nat → Nat}

theorem match_terms (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked) (k : Nat) :
    ∃ l g, Maps (A.expand k) (B.expand l) g := by
  by_cases big : 1 < A.top
  · have hb := a.live hl he
    obtain ⟨g,v,d,en,ur⟩ := a.skip hl he ht hu hm big
    refine ⟨1+k,?_⟩
    rw [← hb.expand_add]
    exact v.aligned hl en (by rw [hb.turn_top,ht]) ur hm d k
  exact ⟨k,a.aligned hl he ht hu hm (a.ready_low (by omega)) k⟩

theorem rank [Rank h] (a : Maps A B f) (hm : A.Marked) : A ≼ʳ B := by
  induction B using (Below.wellFounded h).induction generalizing A f with
  | h B ih =>
    rcases Nat.eq_or_lt_of_le a.bound with he|lt
    · by_cases hl : A.Live
      · have l := a.live hl he
        by_cases e : A.top = B.top ∧ f A.root = B.root
        · apply Weak.of_terms
          intro k _
          obtain ⟨j,g,b⟩ := a.match_terms hl he e.1 e.2 hm k
          have t := expand_below l.npos j
          exact (ih _ t b (hm.expand k)).thenBelow t
        by_cases high : 1 < B.top
        · exact (ih _ l.lower_below (a.lower hl he high e) hm).trans l.lower_below.weak
        have tl := a.top_le hl he
        have al : A.top = 1 := Nat.le_antisymm (by omega) hl
        have bl : B.top = 1 := by omega
        obtain ⟨g,v⟩ := a.jump hl he al bl (by omega)
        have t := expand_below l.npos 1
        exact (ih _ t v hm).trans t.weak
      apply Weak.of_terms
      intro k hn
      have hp := a.pos hn (Nat.le_refl _)
      have t := (drop_step (by omega : 0 < B.n)).below
      rw [inert hl]
      have c : A.top ≤ 1 := by unfold Live at hl; omega
      exact (ih _ t (a.drop (a.ready_low c) hn) (hm.take _)).thenBelow t
    have hd : (B.take (f A.n)).n = f A.n := Nat.min_eq_left (Nat.le_of_lt lt)
    have p := B.take_pre (f A.n)
    have db : B.take (f A.n) ≺ʳ B := p.desc.strict (fun e => by rw [e] at lt; omega)
    exact (ih _ db (a.cut p (by omega)) hm).trans db.weak

end BM.Table.Free.Deferred.Maps

#print axioms BM.Table.Free.Deferred.Maps.rank
