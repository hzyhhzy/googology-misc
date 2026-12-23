import FreeReturn
/-! Expose a whole final block by taking one genuine term on the right. -/
namespace BM.Table.Free.Return
open Emb
set_option autoImplicit false
variable {h i j k a b r s t u : Nat} {A B C P Q : Table h} {f g D E : Nat → Nat}

theorem Maps.fiber (m : Maps A B f D) (w : Body A B f D A.n a t)
    (l : a < i) (u : i ≤ A.n) : Body A B f D i a t := by
  have e : f a = f i :=
    Nat.le_antisymm (m.mono (Nat.le_of_lt l) u)
      (Nat.le_trans (m.mono u (Nat.le_refl _)) (Nat.le_of_eq w.same.symm))
  have ne : ¬ Head f i := fun h => Nat.ne_of_lt (m.lt h l u) e
  obtain ⟨b,s,y⟩ := m.body (by omega) u ne
  have p := y.lt
  have x := m.unique y.first w.first (by omega) (by omega) (y.same.trans e.symm)
  subst b
  have q := y.call.symm.trans w.call
  subst s
  exact y

theorem Maps.reveal (m : Maps A B f D) (w : Body A B f D A.n a t)
    (e : f A.n = B.n) (high : B.top = D a) : B.Live ∧ ∃ g, Maps A (B.expand 1) g D := by
  have hn := w.lt
  have ha := w.first
  have fa := w.same.trans e
  have pos := w.pos
  have live : B.Live := by rw [Live,high]; exact w.level
  have root : B.root = t := by rw [live.root_eq,high,←fa,w.call]
  have size := live.root_w
  have gap := w.before
  let g := fun i => if i ≤ a then f i else B.n+(i-a)
  have old : ∀ {i}, i ≤ a → g i = f i := fun h => if_pos h
  have new : ∀ {i}, a ≤ i → g i = B.n+(i-a) := by
    intro i h
    rcases Nat.eq_or_lt_of_le h with rfl|l
    · rw [old (Nat.le_refl _),fa]; omega
    exact if_neg (by omega)
  have left : ∀ {i}, i ≤ a → (Head g i ↔ Head f i) := by
    intro i h; simp only [Head,old h,old (by omega : i-1 ≤ a)]
  have right : ∀ {i}, a ≤ i → g i < g (i+1) := by
    intro i h; rw [new h,new (by omega : a ≤ i+1)];omega
  have first : ∀ {i}, a ≤ i → Head g i := by
    intro i h
    rcases Nat.eq_or_lt_of_le h with rfl|l
    · exact (left (Nat.le_refl _)).mpr ha
    unfold Head
    rw [new h,new (by omega : a ≤ i-1)]
    omega
  refine ⟨live,g,?_,?_,?_,?_,?_⟩
  · rw [old (Nat.zero_le _),m.zero]
  · rw [new (by omega : a ≤ A.n),live.expand_n,Nat.one_mul]; omega
  · intro i j ij jn
    by_cases h : j ≤ a
    · rw [old h,old (Nat.le_trans ij h)]; exact m.mono ij jn
    rw [new (by omega : a ≤ j)]
    by_cases d : i ≤ a
    · rw [old d]; have := m.within (Nat.le_trans ij jn); omega
    rw [new (by omega : a ≤ i)]; omega
  · intro i hi v r hr z
    have lt := A.lt_of_ne (Nat.ne_of_gt z)
    by_cases h : i ≤ a
    · obtain ⟨d,c,x⟩ := m.edge hi ((left h).mp v) r hr z
      have u : A.p i r ≤ a := by omega
      refine ⟨(left u).mpr d,?_,?_⟩
      · intro p; rw [old u,old (by omega : A.p i r+1 ≤ a)]; exact c p
      rw [old h,old u,←x]
      rcases Nat.eq_or_lt_of_le h with rfl|l
      · have y : r < B.top := by
          by_cases q : D i ≤ r
          · rw [w.flat _ q] at z;omega
          omega
        rw [fa,live.expand_seam (by omega),seam,if_pos y]
      have y := m.lt ha l (by omega)
      exact expand_old (by omega) _ _
    have b : a < i := by omega
    obtain ⟨u,x⟩ := (m.fiber w b hi).link r hr z
    refine ⟨first u,fun _ => right u,?_⟩
    have c : t+(i-a) < B.n := by omega
    have y := live.expand_copy (by omega : B.root < t+(i-a)) c (Nat.le_refl 1) r
    rw [Nat.one_mul,x,move_ge (by omega : B.root ≤ t+(A.p i r-a))] at y
    rw [new (Nat.le_of_lt b),new u,show B.n+(i-a) = t+(i-a)+B.w by omega,y]
    omega
  intro i pi hi v
  have l : i < a := Nat.lt_of_not_le (fun x => v (first x))
  have q : i ≤ a := Nat.le_of_lt l
  obtain ⟨b,s,y⟩ := m.body pi hi (fun x => v ((left q).mpr x))
  have d := y.lt
  have x : b ≤ a := by omega
  have yb := m.lt ha (by omega : b < a) (by omega)
  have lim := y.before
  refine ⟨b,s,(left x).mpr y.first,d,?_,y.level,y.flat,?_,y.pos,?_,?_⟩
  · rw [old x,old q,y.same]
  · rw [old x,expand_old (by omega : f b < B.n),y.call]
  · rw [old x]; exact lim
  intro r hr p
  rw [expand_old (by omega : s+(i-b) < B.n)]
  exact y.link r hr p

end BM.Table.Free.Return
