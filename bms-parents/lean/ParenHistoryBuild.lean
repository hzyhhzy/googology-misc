import ParenProvenance
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Fringe
variable (w : Fringe P Q a b p q)
include w

theorem history (v : Provenance P Q a q) (hi : 0<i) (root : Wall P i t) (ta : t≤a)
    (narrow : ∀ ⦃d s⦄, a<d → d<b → d≤p → Wall P i d → 1<s → Capped P i s d →
      ∃ l, l≤q ∧ Wall Q i l ∧ Capped Q i s l) :
    History P Q a b p q i t := by
  refine ⟨w,root,ta,fun _ _ => w.retain v,fun _ => w.quiet v hi ta root,?_⟩
  intro s d hs _ dp e c
  by_cases l : d≤a
  · exact ⟨d,Nat.le_trans l w.aq,w.retain v l e,w.quiet v hi l e (by omega) c⟩
  by_cases g : d<b
  · exact narrow (by omega) g dp e hs c
  have ia := Nat.le_trans root.base ta
  exact ⟨q,Nat.le_refl _,w.middle ia (by omega) dp e (.inl (by omega)),w.later ia d dp c⟩

theorem simple (eq : b=a+1) (v : Provenance P Q a q) (hi : 0<i)
    (root : Wall P i t) (ta : t≤a) : History P Q a b p q i t :=
  w.history v hi root ta (fun _ _ u l => False.elim (by omega))

theorem sameLead (y0 : y≤a) (ia : i≤a) (v : P.Lead r i y) : Q.Lead r i y :=
  v.same (fun _ _ => w.past ia _) (fun _ _ => w.past y0 _)

theorem sameCtrl (y0 : y≤a) : P.control y=Q.control y := control_eq (w.past y0)

theorem preserve (v : Provenance P Q a q) (hi : 0<i) (l : Forbidden P i t d) (lo : d≤a) :
    Forbidden Q i t d := by
  have ia := Nat.le_trans l.right.base lo
  refine ⟨w.retain v lo l.right,l.after,w.quiet v hi lo l.right (by omega) l.capped,?_⟩
  intro y r iy yd hr g e
  have ya := Nat.le_trans yd lo
  rw [←w.past ia,←w.past ya] at g ⊢
  rw [←w.past ya] at e
  obtain ⟨eq,h⟩ := l.avoid iy yd hr g e
  refine ⟨eq,?_⟩
  rcases h with ⟨u,h⟩|⟨u,h⟩
  · exact .inl ⟨u,w.sameLead ya ia h⟩
  exact .inr ⟨u,(w.sameCtrl ya).symm.trans h⟩

end Fringe

def Admissible (Q : Table h) (i a v l : Nat) :=
  ∀ ⦃x r⦄, a<x → x≤v → 0<r → Q.p i 1≤Q.p x r → Q.p x r<i →
    Q.p x r=Q.p i 1 ∧ x=l ∧ Q.control x=r

def Perimeter (Q : Table h) (a q i : Nat) :=
  ∃ l, a≤l ∧ l≤q ∧ Wall Q i l ∧ Capped Q i 1 l ∧ Admissible Q i a l l

end BM.Table
