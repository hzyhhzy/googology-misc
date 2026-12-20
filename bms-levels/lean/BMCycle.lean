import BMReserve
/-! A closed body, expressed by local conditions preserved during
replacement of the lower background. The stored descent is always on the
original matrices, even when the current background is merely marked. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


structure Cycle (X P G : Table h) (d : Nat) : Prop where
  mx : X.Marked
  mp : P.Marked
  mg : G.Marked
  live : G.Live
  pos : P.Live
  left : G.root < P.n
  right : P.n ≤ G.n
  len : X.n = P.n+d*G.w
  prior : ∀ ⦃i⦄, i < P.n → ∀ r, P.p i r = G.p i r
  prev : ∀ ⦃i⦄, i < X.n → ∀ r, X.p i r = (G.pump d).p i r
  top : X.top = P.top
  low : ∀ ⦃r⦄, r < P.top → X.p X.n r = move G.root (d*G.w) (P.p P.n r)
  modes : (G.root ≤ P.root ∧ (G.root = P.root → G.top ≤ P.top) ∧ X.root = P.root+d*G.w) ∨
    (P.root ≤ G.root ∧ (P.root = G.root → P.top < G.top) ∧ X.root = P.root)
  supply : P = G ∨ ∃ t, G.root ≤ t ∧ Reserve P G t

namespace Cycle

theorem active (w : Cycle X P G d) : X.Live := by unfold Live;rw [w.top];exact w.pos

theorem long (w : Cycle X P G d) : G.root+d*G.w < X.n := by
  rw [w.len];exact Nat.add_lt_add_right w.left _

theorem old (w : Cycle X P G d) (hi : i < P.n) (r : Nat) : X.p i r = P.p i r := by
  have := w.right
  rw [w.prev (by rw [w.len];omega : i < X.n),pump_old (by omega : i < G.n),w.prior hi]

theorem before (w : Cycle X P G d) (hi : i ≤ G.root) (r : Nat) : X.p i r = G.p i r := by
  have h := Nat.lt_of_le_of_lt hi w.left
  rw [w.old h,w.prior h]

theorem common (w : Cycle X P G d) : X.take G.root = G.take G.root :=
  take_same _ (by have := w.long;omega) (Nat.le_of_lt w.live.lt) fun _ h => w.before h

theorem leading (w : Cycle X P G d) :
    X.take (G.root+d*G.w) = (G.pump d).take (G.root+d*G.w) :=
  take_same _ (Nat.le_of_lt w.long)
    (by rw [w.live.pump_n];have := w.live.lt;omega)
    fun _ hi => w.prev (Nat.lt_of_le_of_lt hi w.long)

theorem returns (w : Cycle X P G d) (hr : r < G.top) :
    Chain X r (G.root+d*G.w) G.root :=
  (w.live.pump_ret w.mg hr d).same fun _ _ hi => w.prev (Nat.lt_of_le_of_lt hi w.long) _

theorem high (w : Cycle X P G d) (hr : G.top ≤ r) :
    X.p (G.root+d*G.w) r = P.p G.root r := by
  rw [w.prev w.long,w.live.pump_head _ _ hr,w.prior w.left]

theorem copy (w : Cycle X P G d) (hi : G.root < i) (hi' : i < P.n) (r : Nat) :
    X.p (i+d*G.w) r = move G.root (d*G.w) (P.p i r) := by
  rw [w.prev (by rw [w.len];omega : i+d*G.w < X.n),
    w.live.pump_copy hi (by have := w.right;omega),w.prior hi']

theorem early (w : Cycle X P G d) : Slide P.drop X.drop G.root (d*G.w) G.top := by
  have hn := w.left
  have hx := w.long
  refine ⟨w.live.pos,by rw [drop_n];omega,by rw [drop_n,drop_n,w.len];omega,?_,?_,?_,?_⟩
  · intro i r h
    rw [drop_p (by omega : i < X.n),drop_p (by omega : i < P.n),w.old (by omega)]
  · intro r hr
    rw [drop_p hx,drop_p hn,w.high hr]
  · intro r hr;exact (w.returns hr).cut (X.take_pre _) (by rw [drop_n];omega)
  intro i hi hu r
  rw [drop_n] at hu
  rw [drop_p (by rw [w.len];omega : i+d*G.w < X.n),drop_p (by omega : i < P.n),
    w.copy hi (by omega)]

theorem inner (w : Cycle X P G d) (u : G.root ≤ P.root) (e : X.root = P.root+d*G.w) :
    Slide P X G.root (d*G.w) G.top := by
  have h := w.left
  refine ⟨w.live.pos,Nat.le_of_lt h,w.len,fun he => w.old (by omega) _,
    fun hr => w.high hr,fun hr => w.returns hr,?_⟩
  intro i hi hi' r
  rcases Nat.eq_or_lt_of_le hi' with eq|lt
  · subst i
    rw [←w.len]
    rcases Nat.lt_trichotomy r P.top with lo|eq|gt
    · exact w.low lo
    · subst r
      rw [←w.pos.root_eq,move_ge u,←w.top,←w.active.root_eq,e]
    rw [top_zero gt,top_zero (by rw [w.top];exact gt : X.top < r),move_lt w.live.pos]
  exact w.copy hi lt r

theorem identity (w : Cycle X G G d) : X = G.pump d := by
  have u : X.root = G.root+d*G.w := by
    rcases w.modes with h|h
    · exact h.2.2
    exact False.elim (Nat.lt_irrefl _ (h.2.1 rfl))
  apply Common.eq ⟨by rw [w.len,w.live.pump_n],fun _ hi => w.prev hi⟩
  intro r _
  rw [w.len,w.live.pump_n,w.live.pump_copy w.live.lt (Nat.le_refl _),
    (w.inner (Nat.le_refl _) u).copy w.live.lt (Nat.le_refl _)]

end Cycle
end BM.Table
