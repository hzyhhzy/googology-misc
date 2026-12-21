import ParenEarlierBed
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A root whose old and new private intervals end no later than
the common suffix. Extra material before that suffix must make no
direct high use of the root after its new private interval. -/
structure RootGuard (P Q : Table h) (i t v p q : Nat) : Prop
    extends TailMirror P Q i i p q where
  mp : P.Marked
  mq : Q.Marked
  old : Watch P i t
  tp : t≤p
  vq : v≤q
  one : P.p i 1=Q.p i 1
  fixed : ∀ ⦃u r⦄, 0<u → q+u≤Q.n → 0<r → Q.p (q+u) r<i → P.p (p+u) r=Q.p (q+u) r
  lateUse : ∀ ⦃x r⦄, v<x → x≤Q.n → 1<r → Q.p x r=i → q<x
  stemEq : ∀ ⦃x r s⦄, q<x → x≤Q.n → 1<r → Q.p x r=i → 0<s → s<r → P.p i s=Q.p i s

def FrontSafe (Q : Table h) (i v q : Nat) :=
  ∀ ⦃x r⦄, i<x → x≤q → 0<r → Q.p i 1≤Q.p x r → Q.p x r<i →
    Q.p x r=Q.p i 1 ∧ x=v ∧ Q.Lead r i x

namespace RootGuard
variable (w : RootGuard P Q i t v p q)
include w

theorem stem : StemCheck Q i v := by
  intro x r vx n hr e
  have qx := w.lateUse vx n hr e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt qx)
  have hx := (w.hit (by omega) n (by omega)).mpr e
  have d := w.old.stem (by have := w.tp;omega) (by have := w.size;omega) hr hx
  rw [←w.one]
  exact ⟨d.1,fun _ s l => (w.stemEq qx n hr e s l).symm.trans (d.2 s l)⟩

theorem ending : FinalCheck Q i v := by
  intro s u l vu e
  obtain ⟨x,r,ux,xl,sr,h⟩ := e.hit
  have g := w.lateUse (by omega : v<x) (Nat.le_trans xl e.right.le) (Nat.lt_trans e.high sr) h
  have a := w.late e.toLastSpan (by omega)
  exact w.toTailMirror.ending w.mp w.mq w.old a (by have := w.tp;omega)
    e.high e.toLastSpan e.low e.back e.pos

theorem forbid (old : Forbidden P i t (p+u)) (fresh : FrontSafe Q i v q) :
    Forbidden Q i v (q+u) := by
  have d := w.wall old.right
  refine ⟨d,by have := w.vq;omega,w.cap old.capped,?_⟩
  intro x r ix n hr lo h
  by_cases xq : x≤q
  · obtain ⟨eq,b⟩ := fresh ix xq hr lo h
    exact ⟨eq,.inl b⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  have ne := Nat.le_trans n d.le
  have eq := w.fixed (by omega) ne hr h
  rw [←w.one,←eq] at lo ⊢
  obtain ⟨g,⟨e,_⟩|⟨e,l⟩⟩ := old.avoid (by have := w.left.base;omega : i<p+k)
    (by omega) hr lo (by omega)
  · have := w.tp;omega
  exact ⟨g,.inr ⟨by omega,(w.ctrl (by omega) ne).symm.trans l⟩⟩

theorem watch (fresh : ∀ ⦃l⦄, p<l → Forbidden P i t l → FrontSafe Q i v q) :
    Watch Q i v := by
  refine .ofChecks w.stem ?_ w.ending
  intro h
  have no (l : Nat) (e : l≤p) : ¬Capped P i 1 l := by
    intro c
    apply h
    intro x r hx n hr hit
    have lt := w.lateUse hx n hr hit
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    exact c (by omega : l<p+k) (by have := w.size;omega) hr ((w.hit (by omega) n (by omega)).mpr hit)
  obtain ⟨l,b⟩ := w.old.zone (no t w.tp)
  have g : p<l := Nat.lt_of_not_ge fun v => no l v b.capped
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt g)
  exact ⟨q+k,w.forbid b (fresh g b)⟩
end RootGuard

end BM.Table
