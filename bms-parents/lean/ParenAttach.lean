import ParenEnd
/-!
Attach a common suffix after an anchor has changed. In an
intermediate table an unused interval may occur just before
the suffix. The operation stitch is shared with the level algorithm.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat} {U V : Table h}

theorem Wall.detached (w : Wall P a p) (mp : P.Marked)
    (cap : Capped P a s p) : Detached P a s p := by
  refine ⟨w.base,w.le,?_⟩
  intro i r hi hi' hr he
  rcases Nat.eq_or_lt_of_le (w.limit mp hi hi' hr he) with e|lt
  · exact .inr ⟨e,.inr (Nat.le_of_not_gt fun h => cap hi hi' h e)⟩
  exact .inl lt

theorem Wall.detach (w : Wall P a p) (mp : P.Marked) : Detached P a h p := by
  refine ⟨w.base,w.le,?_⟩
  intro i r hi hi' hr he
  exact (w.parent mp hi hi' hr).resolve_right (Nat.not_lt_of_ge he)

theorem Detached.wall (d : Detached P a s p) : Wall P a p :=
  ⟨d.base,d.le,fun _ hi hi' h => (d.safe hi hi' (by omega : 0 < 1) h).le⟩

theorem Detached.hinge (w : Detached P a s p) (ha : a ≤ Q.n)
    (same : ∀ ⦃x r⦄, Safe a (s-1) r x → Q.p x r = P.p x r) :
    Hinge P (P.stitch Q p) a s p Q.n := by
  have h1 := w.le
  refine ⟨w.base,ha,h1,by rw [stitch_n];omega,by rw [stitch_n];omega,?_,?_⟩
  · intro x r e
    rw [←same e,(P.stitch_pre Q p).eq (Nat.le_trans e.le ha)]
  intro u hu hv r hr
  rw [stitch_n] at hv
  rw [w.row ha hu (by omega) hr,relocate]
  split
  · rename_i hy
    exact .fixed (w.safe (by omega) (by omega) hr hy)
  exact .inr ⟨P.p (p+u) r-p,by omega,by omega,rfl⟩

theorem Hinge.reloc (w : Hinge P Q a s p q) (hu : 0 < u) (hv : q+u ≤ Q.n) (hr : 0 < r) :
    Q.p (q+u) r = relocate p q (P.p (p+u) r) := by
  unfold relocate
  rcases w.tail hu hv r hr with ⟨e,sa⟩|⟨v,hv,h1,h2⟩
  · rw [if_pos (Nat.le_trans sa.le w.left),e]
  rw [h1,h2,if_neg (by omega : ¬p+v ≤ p),Nat.add_sub_cancel_left]

theorem Hinge.detached (l : Hinge P Q a s p q) : Detached P a s p := by
  refine ⟨l.left,l.le,?_⟩
  intro i r hi hi' hr hy
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
  exact ((l.tail (by omega : 0 < v) (by have := l.size;omega) r hr).same hy).2

theorem Hinge.trans (e : Hinge P Q a s p q) (d : Hinge Q U a s q v) :
    Hinge P U a s p v := by
  refine ⟨e.left,d.right,e.le,d.ge,e.len.trans d.len,
    fun hf => (e.fixed hf).trans (d.fixed hf),?_⟩
  intro u hu hv r hr
  have := d.size
  exact (e.tail hu (by omega) _ hr).trans (d.tail hu hv _ hr) e.right


theorem Slot.hinge (e : Slot P Q a s p q) : Hinge P Q a s p q :=
  ⟨e.left,e.right,e.le,e.ge,e.len,fun {i r} h =>
    e.fixed (by unfold Safe at *;omega : Safe a s r i),fun hu hv r hr => e.tail hu hv _ hr⟩

theorem Slot.narrow (l : Slot P Q p h q p) (e : Detached Q a s p) :
    Slot P Q a s q p := by
  have := l.left
  have lo := e.base
  refine ⟨by omega,lo,l.le,l.ge,l.len,fun d => common_initial l.common (Nat.le_trans d.le lo) _,?_⟩
  intro u hu hv r hr
  rcases l.tail hu hv _ hr with ⟨eq,safe⟩|v
  · rw [eq]
    exact .fixed (e.safe (by omega) hv hr (eq ▸ safe.le))
  exact .inr v

theorem Hinge.joined (e : Hinge P Q a s b p) (v : Slot X Q p h q p) :
    Hinge P X a s b q := e.trans (v.narrow e.flip.detached).flip.hinge

theorem Hinge.past (e : Hinge P Q a s p q) (hi : i < a) (r : Nat) : P.p i r = Q.p i r :=
  e.fixed (.inl hi)

theorem Hinge.same (e : Hinge P Q a s p q) (hi : i ≤ a) (hr : r < s) :
    P.p i r = Q.p i r := e.fixed (.of_le hi (by omega))

theorem Hinge.prolong (e : Hinge P Q a s p q)
    (bridge : Chain P s (P.p a s) (Q.p a s)) (mq : Q.Marked)
    (b : Pre X P) (n : X.n = p) (mx : X.Marked) : P.Marked :=
  e.marked mq (by rw [←n,b.take_eq];exact mx) bridge

theorem Detached.delete (d : Detached P a h p) :
    Slot P (P.stitch (P.take a) p) a h p a := by
  have len : (P.take a).n = a := Nat.min_eq_left (Nat.le_trans d.base d.le)
  have f := d.slot (Q := P.take a) (by omega) (fun _ _ h => P.take_p h.le _)
  rw [len] at f; exact f

theorem Detached.shorter (d : Detached P a h p) (mp : P.Marked) :
    (P.stitch (P.take a) p).Marked :=
  d.delete.flip.marked mp (by rw [←d.delete.common];exact mp.take _)

end BM.Table
