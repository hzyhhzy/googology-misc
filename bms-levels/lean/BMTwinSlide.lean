import BMTwinValid
namespace BM
set_option autoImplicit false
variable {a u d i : Nat}

theorem move_lift (hu : u ≤ a) (x d w : Nat) :
    move u d (move a w x) = move (a+d) w (move u d x) := by
  unfold move
  repeat' first | split | omega

theorem move_injective (u d : Nat) {x y : Nat} :
    move u d x = move u d y ↔ x = y := move_eq_iff

namespace Table
variable {h j k l b p q v x y t r s m : Nat} {P Q U V : Table h}

namespace Slide

theorem rebase (w : Slide P U u d m) : Rebase P U u (u+d) (move u d) :=
  (Rebase.id _ w.le).slide w (Nat.le_refl _)

theorem high_at (w : Slide P U u d m) (ha : u ≤ a) (hb : a ≤ P.n)
    (hm : u = a → m ≤ r) :
    U.p (a+d) r = move u d (P.p a r) := by
  rcases Nat.eq_or_lt_of_le ha with e|e
  · subst a
    rw [w.high (hm rfl),move_lt (P.lt w.pos _)]
  exact w.copy e hb _

theorem top_eq (w : Slide P U u d m) (hu : u < P.n) : U.top = P.top := w.rebase.top_eq hu

theorem root_eq (w : Slide P U u d m) (hu : u < P.n) (hl : P.Live) :
    U.root = move u d P.root := (w.rebase.root_eq hu hl).symm

theorem last (w : Slide P U u d m) (hu : u < P.n) (r : Nat) :
    U.p U.n r = move u d (P.p P.n r) := by rw [w.len,w.copy hu (Nat.le_refl _)]

theorem through (w : Slide P U u d m) (hu : u < P.n) (hl : P.Live)
    (ha : u ≤ a) : U.Except (a+d) t ↔ P.Except a t := by
  unfold Except
  rw [w.root_eq hu hl,w.top_eq hu,←move_ge ha d,move_eq_iff]

end Slide

theorem Twin.raised (c : Twin P Q a t) (hl : P.Live)
    (p : Slide P U u d m) (q : Slide Q V u d m)
    (ha : u ≤ a) (hm : u = a → m ≤ t+1)
    (bg : ∀ i, i ≤ a+d → ∀ r, V.p i r = U.p i r) :
    Twin U V (a+d) t := by
  have := c.lt
  have := c.len
  have := p.len
  have := q.len
  have htip : a+d+1 = a+1+d := by omega
  refine ⟨by have := c.pos;omega,by omega,by omega,fun h => bg _ h,?_,?_,?_⟩
  · intro r hr
    rw [htip,q.copy (by omega : u < a+1) (by omega),c.tip _ hr]
    split
    · exact move_ge ha _
    rw [p.high_at ha (by omega) (by intro hu;have := hm hu;omega)]
  · intro i hi hi' r hr
    let j := i-d
    have hj : a < j := by unfold j;omega
    have hj' : j < P.n := by unfold j;omega
    rw [show i+1=j+1+d by unfold j;omega,show i=j+d by unfold j;omega,
      q.copy (by omega : u < j+1) (by omega),p.copy (by omega : u < j) (by omega),
      c.copy hj hj' _ hr,move_lift ha]
  intro r hr
  rw [q.last (by omega) r,p.last (by omega) r,c.last _ hr,p.top_eq (by omega)]
  simp only [p.through (by omega) hl ha]
  split
  · exact move_ge ha _
  rw [move_lift ha]

theorem Twin.raised_slot (c : Twin P Q a t) (hl : P.Live)
    (p : Slide P U u d m) (q : Slide Q V u d m) (ha : Safe a t m u)
    (slot : Slot U V (a+d) t x y) :
    Twin U V (a+d) t := by
  have he : u = a → m ≤ t := fun eq => ha.limit p.pos eq
  apply c.raised hl p q ha.le (fun eq => Nat.le.step (he eq))
  intro i hi r
  by_cases e : Safe (a+d) t r i
  · exact (slot.fixed e).symm
  have h := c.lt
  have := c.len
  unfold Safe at e
  rw [show i=a+d by omega,q.high_at ha.le (by omega) (by intro eq;have := he eq;omega),
    p.high_at ha.le (by omega) (by intro eq;have := he eq;omega),c.old (Nat.le_refl _)]

end Table
end BM
