import RiseWhole
/-! Erasure is the inverse of a verified separation. A singleton return
is exactly the exceptional control in the separation rule. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


namespace Whole

theorem erase (l : Whole Q a m S (T.push a b)) (w : Whole P a m (.more d b S) T)
    (syn : Tail.Sync a s p T) (e : ¬branch s p b) (old : P.take a = Q.take a) :
    Twin Q P a d := by
  have h0 := w.pos
  have hs := w.size
  rw [Spine.span] at hs
  have hl := l.size
  have h1 : 0 < d := w.legal.1
  have h2 : P.control a < d := w.lower
  have h3 : m ≤ d := w.height
  have h4 := l.small
  have h5 := l.top
  rw [Tail.len_push] at h4 h5
  refine ⟨w.pos,by have := l.tip;omega,by omega,fun hi => common_initial old hi,?_,
    fun h h' _ hr => l.body w h h' hr,?_⟩
  · intro r hr
    rw [w.first hr,Spine.depth,← common_initial old (Nat.le_refl _)]
    by_cases hd : r ≤ d
    · rw [if_pos hd,if_pos hd]
    rw [if_neg hd,if_neg hd,P.above_control (by omega : P.control a < r)]
  intro r hr
  by_cases ht : r ≤ S.mass+b
  · have f : ¬ (r = Q.top ∧ Q.Except a d) := by
      rintro ⟨he,eq,_⟩
      have f : T.len = 0 := by omega
      have := (syn.no e).1 f
      have gt : a < Q.p Q.n r := by rw [l.size];exact l.inner hr (by omega)
      rw [l.live.root_eq,←he] at eq;omega
    rw [if_neg f]
    by_cases hc : r ≤ S.mass
    · exact l.recent w hr hc
    exact l.cutBack w (fun _ hi hj => T.front hi hj) (by omega) ht
  obtain ⟨e1,e2⟩ := l.jump w (by omega : S.mass+b < r)
  rw [e1,e2]
  have le := w.track.le (r-(S.mass+b))
  rcases Nat.eq_or_lt_of_le le with ea|ea
  · have n := (w.track.nz (by omega : 0 < r-(S.mass+b))).mp (by omega)
    have u := w.track.mono (by omega : 1 ≤ r-(S.mass+b)) Nat.one_pos
    have h := (syn.no e).2 (by have := w.track.le 1;omega)
    have hr' : r = Q.top := by omega
    have ex : Q.Except a d := ⟨by rw [l.live.root_eq,←hr',e2,ea],by omega⟩
    rw [if_pos ⟨hr',ex⟩,ea]
  have ex : ¬ (r = Q.top ∧ Q.Except a d) := by
    rintro ⟨h,he,_⟩
    rw [l.live.root_eq,←h,e2] at he;omega
  rw [if_neg ex,move_lt ea]

end Whole
structure Work (P : Table h) (a m s p : Nat) (S : Spine) (T : Tail) : Prop
    extends Raw P a m S T where
  ord : P.Ordinary
  syn : Tail.Sync a s p T
  post : Detached P a S.depth (a+S.span)

theorem loosen (e : Detached P a d p) (h1 : a ≤ b) (h2 : b ≤ p) (h3 : d ≤ t) :
    Detached P b t p := by
  refine ⟨h2,e.le,?_⟩
  intro i r hi hi' hr hy
  have u := e.safe hi hi' hr hy
  unfold Safe at *;omega

namespace Work

theorem erase [R : Rank h] (w : Work P a m s p (.more d b S) T)
    (e : ¬branch s p b) :
    ∃ Q, Slot P Q a d (a+(Spine.more d b S).span) (a+S.span) ∧
      P.take a = Q.take a ∧ P ≈ʳ Q ∧ Work Q a m (s+b) b S (T.push a b) := by
  have hd : 0 < d := w.legal.1
  obtain ⟨Q,slot,same,ord,raw,_⟩ := w.stay.splice w.ord w.post
    (w.path (Nat.le_refl _) (by omega) (Nat.le_refl _)) hd
  have z := raw.whole.witness (ord.take _) hd w.tall
  have old : (P.take (a+(Spine.more d b S).span)).take a =
      (Q.take (a+S.span)).take a := by
    rw [take_take,take_take,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    exact same
  have t := raw.whole.erase w.whole w.syn e old
  refine ⟨Q,slot,same,(z.extend t slot.flip ord.marked).symm,raw,ord,w.syn.stay e,?_⟩
  exact loosen slot.flip.detached (Nat.le_refl _) (by omega) (Nat.le_of_lt w.tall)

end Work
end BM.Table.Rise
