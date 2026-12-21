import ParenFringeCalm
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


def FinalCheck (P : Table h) (i t : Nat) :=
  ∀ ⦃s u l⦄, t≤u → Incident P i s u l → Interior P i u l

def StemCheck (P : Table h) (i t : Nat) :=
  ∀ ⦃x r⦄, t<x → x≤P.n → 1<r → P.p x r=i →
    0<P.p i 1 ∧ ∀ ⦃s⦄, 0<s → s<r → P.p i s=P.p i 1

def ZoneCheck (P : Table h) (i t : Nat) :=
  ¬Capped P i 1 t → ∃ l, Forbidden P i t l

theorem Watch.ofChecks (s : StemCheck P i t) (z : ZoneCheck P i t) (l : FinalCheck P i t) :
    Watch P i t := ⟨s,z,fun _ _ _ hs h u v e p => l h ⟨u,hs,v,e,p⟩⟩

namespace History
variable (w : History P Q a b p q i t)
include w

theorem stem (old : Watch P i t) : StemCheck Q i t := by
  intro x r hx n hr h
  have e : ¬Capped P i (r-1) t := fun g => w.quiet (by omega) g hx n (by omega) h
  have pick : ∃ y k, t<y ∧ y≤P.n ∧ r≤k ∧ P.p y k=i := by
    apply Classical.byContradiction
    intro no
    exact e (fun y k l n hk h => no ⟨y,k,l,n,by omega,h⟩)
  obtain ⟨y,k,l,hk,g,d⟩ := pick
  obtain ⟨p,b⟩ := old.stem l hk (by omega) d
  rw [←w.past w.ia];exact ⟨p,fun _ j s => (w.past w.ia _).symm.trans (b j (by omega))⟩

theorem after (old : Watch P i t) (h : Incident Q i s u l) (g : q≤u) : Interior Q i u l := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le g
  have d := (w.rightWall w.ia).mpr h.left
  have z := (w.toParallel.after h.left.le).mirror (.fixed w.ia) d h.left
  exact z.ending w.mp w.mq old (Nat.le_refl _) (by have := w.before;have := w.ap;omega)
    h.high h.toLastSpan h.low h.back h.pos

theorem check (old : Watch P i t) (ord : (P.take a).Ordinary)
    (mid : ∀ ⦃s u l⦄, t≤u → Incident Q i s u l → a<l → l≤q → Interior Q i u l)
    (cross : ∀ ⦃s d u v⦄, Echo P Q a b p q i t s d u v → t≤u → u<q →
      StableRoot P Q a b p q i ∧ (∀ ⦃x⦄, u<x → a<x → x≤q → Calm Q i x)) :
    FinalCheck Q i t := by
  intro s u l tu c
  have ok (x : Nat) (g : x≤a) : Calm Q i x := by
    rw [w.early] at ord
    have e : x≤(Q.take a).n := by rw [take_n];have := w.aq;have := w.ge;omega
    exact (ord.calm e _).pre (Q.take_pre _) e
  by_cases e : l≤a
  · exact Calm.interior fun _ _ g => ok _ (by omega)
  by_cases f : l≤q
  · exact mid tu c (by omega) f
  by_cases g : q≤u
  · exact w.after old c g
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤l)
  have h := w.echo c (by omega)
  obtain ⟨z,b0⟩ := cross h tu (by omega)
  apply Calm.interior
  intro x ux xl
  by_cases small : x≤q
  · rcases Nat.lt_or_ge a x with ax|ax
    · exact b0 ux ax small
    exact ok _ ax
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  exact w.calm w.ia z (by omega) (Nat.le_trans xl c.right.le)
    (h.calm old ux (by omega) (by omega))

end History

end BM.Table
