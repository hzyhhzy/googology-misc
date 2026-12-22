import SCGGeodesic

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W}
  {s : Set V} {x y z : V} {n m : ℕ} {p q r : Dart V}

theorem Steps.minimal (h : Steps G s x y n) : Steps G s x y (G.lengthIn s x y) := by
  rw [lengthIn,dif_pos (show ∃ n, Steps G s x y n from ⟨_,h⟩)]
  exact Nat.find_spec _

theorem at_self (a : x ∈ s) : G.lengthIn s x x = 0 :=
  Nat.eq_zero_of_le_zero (Steps.le (.refl a))

theorem Steps.pos (h : Steps G s x y n) (a : x ≠ y) : 0 < G.lengthIn s x y := by
  have t := h.minimal
  by_contra! u
  rw [Nat.eq_zero_of_le_zero u] at t
  cases t
  exact a rfl

namespace Leg

variable (l : Leg G s x p)

theorem part (n m : ℕ) (h : n + m ≤ G.lengthIn s x p.1) :
    Steps G s (l.edge n).1 (l.edge (n+m)).1 m := by
  induction m generalizing n with
  | zero => exact .refl (l.stay _ h)
  | succ m ih =>
    rw [show n + (m + 1) = n + 1 + m by omega] at h ⊢
    exact .step (l.stay n (by omega)) ⟨(l.edge n).2,l.chain n (by omega)⟩ (ih _ h)

theorem before (h : n ≤ G.lengthIn s x p.1) : Steps G s x (l.edge n).1 n := by
  simpa only [l.head,zero_add] using l.part 0 n (by omega)

theorem after (h : n ≤ G.lengthIn s x p.1) :
    Steps G s (l.edge n).1 p.1 (G.lengthIn s x p.1 - n) := by
  simpa only [Nat.add_sub_of_le h,l.last] using
    l.part n (G.lengthIn s x p.1 - n) (by omega)

theorem index (h : n ≤ G.lengthIn s x p.1) : G.lengthIn s x (l.edge n).1 = n := by
  have a := l.before h
  have b := (a.minimal.trans (l.after h)).le
  exact le_antisymm a.le (by omega)

def Has (l : Leg G s x p) (q : Dart V) : Prop :=
  ∃ n, n ≤ G.lengthIn s x p.1 ∧ l.edge n = q

theorem first : ∃ i, l.Has (x,i) :=
  ⟨(l.edge 0).2,0,Nat.zero_le _,Prod.ext l.head rfl⟩

theorem ends : l.Has p := ⟨_,le_rfl,l.last⟩

variable {l}

namespace Has

theorem stay (h : l.Has q) : q.1 ∈ s := by
  obtain ⟨i,b,rfl⟩ := h
  exact l.stay _ b

theorem steps (h : l.Has q) : Steps G s x q.1 (G.lengthIn s x q.1) := by
  obtain ⟨i,b,rfl⟩ := h
  exact (l.before b).minimal

theorem same (h : l.Has q) (k : l.Has r) (e : q.1 = r.1) : q = r := by
  obtain ⟨i,b,rfl⟩ := h
  obtain ⟨j,c,rfl⟩ := k
  exact congrArg l.edge ((l.index b).symm.trans ((congrArg (G.lengthIn s x) e).trans (l.index c)))

theorem sum_le (h : l.Has q) :
    G.lengthIn s x q.1 + G.lengthIn s q.1 p.1 ≤ G.lengthIn s x p.1 := by
  obtain ⟨i,b,rfl⟩ := h
  rw [l.index b]
  have := (l.after b).le
  omega

theorem prev (h : l.Has q) (a : q.1 ≠ x) : ∃ r, l.Has r ∧ (G.mate r).1 = q.1 := by
  obtain ⟨_|i,b,rfl⟩ := h
  · exact (a l.head).elim
  exact ⟨l.edge i,⟨i,by omega,rfl⟩,l.chain i b⟩

theorem next (h : l.Has q) (a : q ≠ p) :
    (∃ r, l.Has r ∧ (G.mate q).1 = r.1) ∧
    G.lengthIn s x (G.mate q).1 = G.lengthIn s x q.1 + 1 := by
  obtain ⟨i,b,rfl⟩ := h
  have k : i < G.lengthIn s x p.1 :=
    lt_of_le_of_ne b fun e => a (e.symm ▸ l.last)
  exact ⟨⟨_,⟨i+1,k,rfl⟩,l.chain i k⟩,by rw [l.chain i k,l.index k,l.index b]⟩

end Has
end Leg

end
end SCG.Graph
