import RisePromote
/-! Insert the new left branch and retain a common continuation. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


abbrev Frame (P Q : Table h) (a p q : Nat) := Slot P Q a h p q

theorem frame (slot : Slot P Q a s p q) (same : P.take a = Q.take a) (hs : s ≤ h) :
    Frame P Q a p q :=
  slot.restrict (Nat.le_refl _) same
    (loosen slot.flip.detached (Nat.le_refl _) slot.right hs)

theorem through (slot : Frame P Q a p q) (det : Detached P a s (p+k)) :
    Slot P Q a s (p+k) (q+k) := by
  have := slot.size
  have := slot.right
  have := det.le
  refine ⟨det.base,by omega,det.le,by omega,by omega,
    fun e => common_initial slot.common e.le _,?_⟩
  intro u hu hv r hr
  have l := slot.tail (show 0 < k+u by omega) (by omega) r hr
  rw [←Nat.add_assoc,←Nat.add_assoc] at l
  by_cases f : P.p (p+k+u) r ≤ p+k
  · have h := det.safe (by omega) (by omega) hr f
    have le := Nat.le_trans h.le slot.left
    exact .inl ⟨(l.same le).1,h⟩
  rcases l with ⟨_,d⟩|⟨x,hx,eq,eq'⟩
  · have := d.le;have := slot.left;omega
  exact .inr ⟨x-k,by omega,by omega,by omega⟩

theorem via (slot : Frame P Q a p q) (det : Detached P b s p) (hb : b ≤ a) :
    Slot P Q b s p q :=
  (slot.flip.restrict hb (same_pre slot.common.symm hb) det).flip

namespace Work

theorem start (w : Work P a m s p S T) : Detached P a S.depth a := by
  refine ⟨Nat.le_refl _,w.le,?_⟩
  intro i r hi hi' hr hy
  by_cases e : P.p i r < a
  · exact .inl e
  have eq : P.p i r = a := by omega
  rw [eq]
  by_cases h1 : a+S.span < i
  · exact eq ▸ (w.post.safe h1 hi' hr (by omega))
  apply Safe.of_le (Nat.le_refl _)
  by_cases h2 : i = a+S.span
  · subst i
    by_cases h3 : m < r
    · rw [w.zero h3] at eq;have := w.pos;omega
    exact Nat.le_trans (by omega) w.height
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
  rw [w.head (by omega : 0 < y) (by omega) hr] at eq
  split at eq
  · rename_i er
    rw [show y=1 by omega,Spine.at_one] at er
    exact er
  have := w.pos;omega

theorem fork [R : Rank h] (w : Work P a m s p (.more d b S) T)
    (e : branch s p b) :
    ∃ Q, Frame P Q a a (a+S.span) ∧ P ≈ʳ Q ∧
      Work Q a m (s+b) b S (.run a (leftCount s b)) := by
  have d' : Detached P a (d+1) a :=
    loosen w.start (Nat.le_refl _) (Nat.le_refl _) (by rw [Spine.depth];omega)
  have z := w.left w.syn
  obtain ⟨Q,slot,same,ord,raw,pre⟩ := z.splice w.ord d' (.refl _) (Nat.succ_pos _)
  have fr := frame slot same (Nat.le_trans w.tall z.legal.depth_le)
  have old : (P.take (a+(Spine.more d b S).span)).take a =
      (fresh P a S (.run a (leftCount s b))).take a := by
    rw [take_take,Nat.min_eq_right (by omega),fresh_take _ w.le]
  have pad := z.whole.pad w.whole w.syn e old (P.take_pre _)
  have em : Emb (P.take a) (Q.take (a+S.span)) id := by
    rw [same];exact (Emb.id _).extend (take_pre_of_le _ (by omega))
  refine ⟨Q,fr,⟨(fr.emb em (fun _ _ => rfl)).rank ord.marked,?_⟩,
    raw,ord,w.syn.left e,loosen slot.flip.detached (Nat.le_refl _) slot.right w.tall⟩
  exact pad.low slot pre w.ord ord.marked

end Work
end BM.Table.Rise
