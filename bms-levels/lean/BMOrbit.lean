import BMCeiling
/-!
Coordinates of the critical failure. A critical seam with control equal
to the generating control is counted as the end of the preceding copy.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u : Nat} {P Q A B C G : Table h}

theorem Pre.pull {A B C : Table h} (left : Pre A C) (right : Pre B C) (len : A.n ≤ B.n) :
    Pre A B := ⟨len,fun hi r => (left.eq hi r).trans (right.eq (Nat.le_trans hi len) r).symm⟩

theorem Gate.fit (w : Gate P G) (l : P.n ≤ (G.pump k).n) :
    Pre P (G.pump k).lower := by
  have g := w.live.pump k
  have e := g.lower_pre (Nat.succ_pos P.n)
  rw [w.live.expand_add] at e
  exact (w.pre.trans (G.expand_pre (show P.n ≤ k+(P.n+1) by omega))).pull e
    (by rw [g.lower_n]; exact l)

theorem Gate.seam (w : Gate C.lower G) (l : C.Live) (e : C.n = (G.pump k).n) :
    C.lower = (G.pump k).lower := by
  have d := w.fit (show C.lower.n ≤ (G.pump k).n by rw [l.lower_n,e];omega)
  exact Pre.unique _ d (.refl _) (by rw [l.lower_n,e,(w.live.pump k).lower_n])

theorem Gate.force (w : Gate C.lower G) (o : C.Ordinary) (l : C.Live)
    (e : C.n = (G.pump k).n) (ht : C.top ≤ G.top) : C = G.pump k := by
  have z := w.seam l e
  have g := w.live.pump k
  have past : Common C (G.pump k) := .from_drop e
    (l.lower_drop.symm.trans (by rw [z,g.lower_drop]))
  refine (w.live.ceiling w.std _).forced past o (w.std.ordinary.pump w.live _) l g
    (by rw [w.live.pump_top];exact ht) ?_
  intro r _
  rw [z,g.lower_n,g.lower_last]

def copies (C G : Table h) : Nat :=
  let d := (C.n-G.root)/G.w
  if C.n = G.root + d*G.w ∧ C.top = G.top then d-1 else d

def landing (C G : Table h) := G.root + C.copies G * G.w

structure Orbit (C G : Table h) (d : Nat) : Prop where
  critical : C.Critical
  ordinary : C.Ordinary
  gate : Gate C.lower G
  pos : 0 < d
  left : G.root+d*G.w ≤ C.n
  right : C.n ≤ G.n+d*G.w
  high : C.n = G.root+d*G.w → G.top < C.top
  full : C.n = G.n+d*G.w → C = G.pump d

namespace Orbit

theorem find (c : C.Critical) (o : C.Ordinary) (g : Gate C.lower G) :
    Orbit C G (C.copies G) := by
  have hw := g.live.wpos
  have hp := g.live.pos
  have hle := g.short
  rw [c.live.lower_n] at hle
  have hr := g.live.root_w
  let n := C.n-G.root
  let t := n / G.w
  have ht : 0 < t := Nat.div_pos (by unfold n;omega) hw
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hk' : (C.n-G.root)/G.w = k+1 := hk
  have lo : G.root+(k+1)*G.w ≤ C.n := by
    have e := Nat.div_mul_le_self (C.n-G.root) G.w
    rw [hk'] at e;omega
  have hi : C.n < G.n + (k+1)*G.w := by
    have e := Nat.mod_add_div (C.n-G.root) G.w
    rw [hk',Nat.mul_comm G.w] at e
    have := Nat.mod_lt (C.n-G.root) hw
    omega
  by_cases e : C.n = G.root+(k+1)*G.w
  · have e' : C.n = (G.pump k).n := by rw [g.live.pump_n];rw [Nat.succ_mul] at e;omega
    rcases Nat.lt_or_ge G.top C.top with gt|le
    · rw [copies,hk',if_neg (by omega)]
      exact ⟨c,o,g,by omega,lo,by omega,fun _ => gt,by omega⟩
    · have eq := g.force o c.live e' le
      have hd : 0 < k := by
        by_cases ez : k = 0
        · rw [ez,pump_zero] at eq
          exact False.elim (c.bad (eq.symm ▸ g.std))
        omega
      have htop : C.top = G.top := by rw [eq,g.live.pump_top]
      rw [copies]
      rw [hk',if_pos ⟨e,htop⟩,Nat.add_sub_cancel]
      rw [g.live.pump_n] at e'
      exact ⟨c,o,g,hd,by omega,by omega,by omega,fun _ => eq⟩
  rw [copies]
  rw [hk',if_neg (by omega)]
  exact ⟨c,o,g,by omega,lo,by omega,by omega,by omega⟩

theorem live (w : Orbit C G d) : G.Live := w.gate.live

theorem std (w : Orbit C G d) : G.Standard := w.gate.std

theorem le (w : Orbit C G d) : G.n ≤ G.root+d*G.w := by
  have h := Nat.mul_le_mul_right G.w w.pos
  rw [Nat.one_mul] at h
  have := w.live.root_w;omega

theorem lt (w : Orbit C G d) : G.root < G.root+d*G.w :=
  Nat.lt_of_lt_of_le w.live.lt w.le

theorem fit (w : Orbit C G d) : Pre C.lower (G.pump d).lower :=
  w.gate.fit (by rw [w.critical.live.lower_n,w.live.pump_n];exact w.right)

theorem old (w : Orbit C G d) (hi : i < G.n) (r : Nat) : C.p i r = G.p i r := by
  have := w.left
  have := w.le
  rw [←lower_old (by omega : i < C.n),w.fit.eq (by rw [w.critical.live.lower_n];omega),
    lower_old (by rw [w.live.pump_n];omega),pump_old hi]

theorem track (w : Orbit C G d) (hi : i < C.n) (r : Nat) :
    C.p i r = (G.pump d).p i r := by
  rw [←lower_old hi,w.fit.eq (by rw [w.critical.live.lower_n];omega),lower_old (by
    rw [w.live.pump_n];have := w.right;omega)]

theorem seam (w : Orbit C G d) (e : C.n = G.root+d*G.w) :
    C.lower = (G.pump (d-1)).lower := by
  apply w.gate.seam w.critical.live
  rw [w.live.pump_n]
  have := w.live.root_w
  have ha : d*G.w=(d-1)*G.w+G.w := by
    rw [←Nat.succ_mul,show (d-1).succ=d by have := w.pos;omega]
  omega

end Orbit
end BM.Table
