import ParenHistoryBuild
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Fringe
variable (w : Fringe P Q a b p q)
include w

theorem enclose (g : i≤a) (ta : t≤a) (h : Forbidden P i t d) (l : a<d)
    (av : a≤v) (wall : Wall Q i v) (cap : Capped Q i 1 v)
    (ad : Admissible Q i a v v) : Forbidden Q i t v := by
  refine ⟨wall,Nat.le_trans ta av,cap,?_⟩
  intro x r hx n hr lo lt
  rcases Nat.lt_or_ge a x with e|e
  · obtain ⟨y,c⟩ := ad e n hr lo lt
    exact ⟨y,.inr c⟩
  rw [←w.past g,←w.past e] at lo ⊢
  rw [←w.past e] at lt
  obtain ⟨eq,⟨v,b⟩|⟨v,_⟩⟩ := h.avoid hx (by omega) hr lo lt
  · exact ⟨eq,.inl ⟨v,w.sameLead e g b⟩⟩
  omega

theorem finishZone (ia : i≤a) (ta : t≤a) (h : Forbidden P i t d) (l : a<d)
    (ok : Perimeter Q a q i ∨ (b≤d ∨ p≤d) ∧ Admissible Q i a q (q+(d-p))) :
    ∃ v, Forbidden Q i t v := by
  have ap := w.ap;have aq := w.aq
  rcases ok with ⟨v,av,_,c,e,d⟩|⟨far,ad⟩
  · exact ⟨v,w.enclose ia ta h l av c e d⟩
  by_cases pd : p≤d
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le pd
    rw [Nat.add_sub_cancel_left] at ad
    refine ⟨q+u,w.enclose ia ta h l (by omega) ((w.rightWall ia).mp h.right)
      ((w.rightCap ia).mp h.capped) ?_⟩
    intro x r ax n hr lo hi
    by_cases m : x≤q
    · exact ad ax m hr lo hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
    have vn : q+k≤Q.n := by have := w.size;have := h.right.le;omega
    have t := w.edge (by omega) vn hr
    have e := (w.eq t (.fixed (Nat.le_trans (Nat.le_of_lt hi) ia))).mpr rfl
    rw [←w.past ia] at lo ⊢
    obtain ⟨g,⟨eq,_⟩|⟨eq,last⟩⟩ := h.avoid (by omega : i<p+k) (by omega) hr
      (by rw [e];exact lo) (by rw [e];exact hi)
    · omega
    exact ⟨e.symm.trans g,by omega,(w.ctrl (by omega) vn).symm.trans last⟩
  have bd := far.resolve_right pd
  have dp : d≤p := by omega
  rw [Nat.sub_eq_zero_of_le dp,Nat.add_zero] at ad
  exact ⟨q,w.enclose ia ta h l aq (w.middle ia (by omega) dp h.right (.inl bd))
    (w.later ia d dp h.capped) ad⟩

end Fringe

end BM.Table
