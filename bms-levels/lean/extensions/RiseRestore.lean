import RiseFork
/-! After the left call, the old chain and its terminal have moved
as a single intact suffix. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


theorem after (slot : Frame P Q a a q) (hi : 0 < i) (hl : a+i ≤ P.n) (hr : 0 < r) :
    Q.p (q+i) r = move (a+1) (q-a) (P.p (a+i) r) := by
  have := slot.size
  have := slot.right
  rw [slot.reloc hi (by omega) hr,relocate,move]
  split <;> split <;> omega

namespace Raw

theorem moved (w : Raw P a m (.more d b S) T) (slot : Frame P Q a a q) :
    Head Q (q+1) a d ∧ Raw Q (q+1) m S (T.push (q+1) b) := by
  have l := w.end_le
  rw [Spine.span] at l
  have hq := slot.right
  have hp := slot.ge
  have hl := slot.size
  have ge : q+1+S.span ≤ Q.n := by omega
  have hd : Head Q (q+1) a d := by
    intro r hr
    rw [after slot Nat.one_pos (by omega) hr,w.first hr,Spine.depth]
    split
    · exact move_lt (Nat.lt_succ_self _) _
    exact move_lt (Nat.succ_pos _) _
  have z := w.toSeed.fixed (Q := Q) (by omega)
    (fun _ hi r => (common_initial slot.common hi r).symm)
  refine ⟨hd,z.shift hd,ge,?_⟩
  intro i r hi hi' hr
  rw [show q+1+i=q+(1+i) by omega,after slot (by omega : 0 < 1+i) (by omega) hr,
    show a+(1+i)=a+1+i by omega,w.advance.cells hi hi' hr]
  rcases Nat.eq_or_lt_of_le hi' with f|f
  · subst i
    rw [Spine.raw_last,Spine.raw_last]
    by_cases h : r ≤ S.mass
    · rw [move_ge (Nat.le_of_lt (S.leaf_range _ _ hr h).1),
        show q+1 = a+1+(q-a) by omega]
      exact (S.leaf_up _ _ _ _ hr h).symm
    rw [S.leaf_back _ _ (by omega : S.mass < r),S.leaf_back _ _ (by omega : S.mass < r)]
    by_cases hu : r-S.mass ≤ b
    · rw [T.front (by omega) hu,T.front (by omega) hu,move_self];omega
    rw [T.back (by omega : b < r-S.mass),T.back (by omega : b < r-S.mass)]
    exact move_lt (Nat.lt_succ_of_le (w.track.le _)) _
  rw [S.raw_head _ _ hi f,S.raw_head _ _ hi f]
  split
  · rw [move_ge (by omega : a+1 ≤ a+1+i-1)];omega
  exact move_lt (Nat.succ_pos _) _

end Raw

theorem Work.right (w : Work P a m s p (.more d b S) T) (e : branch s p b)
    (slot : Frame P Q a a q) (ord : Q.Ordinary) :
    Frame P Q a (a+(Spine.more d b S).span) (q+1+S.span) ∧
    Head Q (q+1) a d ∧ Work Q (q+1) m (s+b) b S (T.push (q+1) b) := by
  have t := through slot w.post
  have f := frame t slot.common w.legal.depth_le
  have eq : q+(Spine.more d b S).span = q+1+S.span := by rw [Spine.span];omega
  rw [eq] at t f
  obtain ⟨hd,raw⟩ := w.moved slot
  have v : a < q+1 := Nat.lt_succ_of_le slot.right
  exact ⟨f,hd,raw,ord,w.syn.right e v (w.track.le _),
    loosen t.flip.detached (Nat.le_of_lt v) (by omega) (Nat.le_of_lt w.tall)⟩

end BM.Table.Rise
