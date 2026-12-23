import FreeThin
/-!
Local labels certifying that a shortcut along a specified row stays valid
when multiple higher rows are allowed to overwrite the same address.
-/
namespace BM.Table.Free.Guard
set_option autoImplicit false

abbrev Tags := Nat → Nat

def shade (erase : Tags) (dark : Bool) (v : Nat) : Nat :=
  if dark then erase v else v

structure Model (h r : Nat) where
  erase : Tags
  pin : Nat
  keep : Nat → Prop
  ok : Nat → Tags → Prop
  zero : erase 0 = 0
  fixed : ∀ v, erase (erase v) = erase v
  hot : ∀ {v}, keep v → erase v ≠ v
  fresh : ∀ v, erase v ≠ pin
  descend : ∀ {v c}, ok v c → keep v → v ≠ pin → keep (c r)
  read : ∀ {v c d}, ok v c → (∀ s, r ≤ s → s ≤ h → c s = d s) → ok v d
  off : ∀ {v c}, ok v c → ok (erase v) (erase ∘ c)
  join : ∀ {w v u c m} {x y : Bool}, ok w c → ok v u → r < m → m ≤ h →
    c m = v → (v = pin → x ≠ y) → (x ≠ y → v = pin ∨ erase v = v) →
    ok (shade erase y v)
      (fun s => if s < m then shade erase x (c s) else shade erase y (u s))

variable {h r a b i m j n k : Nat} {Q T : Table h} {M : Model h r} {t : Tags}
abbrev Model.dim (M : Model h r) := shade M.erase

theorem Model.dim_zero (M : Model h r) (x : Bool) : M.dim x 0 = 0 := by
  cases x <;> simp [Model.dim,shade,M.zero]

theorem Model.darken (M : Model h r) {v : Nat} {c : Tags} (h : M.ok v c) (x : Bool) :
    M.ok (M.dim x v) (M.dim x ∘ c) := by
  cases x
  · exact h
  exact M.off h

/-- The final column's type is needed only if it carries a higher control. -/
structure Label (M : Model h r) (Q : Table h) (a : Nat) (t : Tags) : Prop where
  zero : t 0 = 0
  pos : 0 < a
  lt : a < Q.n
  pre : ∀ {i}, i < a → M.erase (t i) = t i
  pin : ∀ {i}, i ≤ Q.n → (t i = M.pin ↔ i = a)
  good : ∀ {i}, 0 < i → i ≤ Q.n → (i < Q.n ∨ r < Q.top) → M.ok (t i) (t ∘ Q.p i)

def Reach (Q : Table h) (r a b : Nat) : Prop :=
  ∃ (M : Model h r) (t : Tags), Label M Q a t ∧ M.keep (t b)

theorem Reach.le (z : Reach Q r a b) : a ≤ b := by
  obtain ⟨M,_,l,k⟩ := z
  exact Nat.le_of_not_lt (fun v => M.hot k (l.pre v))

theorem Reach.down (z : Reach Q r a b) (ab : a < b) (bn : b < Q.n) :
    Reach Q r a (Q.p b r) := by
  obtain ⟨M,t,l,k⟩ := z
  have f := l.good (by omega : 0 < b) (by omega) (.inl bn)
  exact ⟨M,t,l,M.descend f k (fun e => by have := (l.pin (Nat.le_of_lt bn)).mp e;omega)⟩

theorem Reach.trim (z : Reach Q r a b) (bn : b < T.n) (size : T.n ≤ Q.n)
    (before : ∀ {i}, i < T.n → ∀ s, T.p i s = Q.p i s)
    (last : r < T.top → ∀ s, T.p T.n s = Q.p T.n s)
    (top : r < T.top → T.n = Q.n → r < Q.top) :
    Reach T r a b := by
  have e := z.le
  obtain ⟨M,t,l,k⟩ := z
  refine ⟨M,t,⟨l.zero,l.pos,by omega,l.pre,fun v => l.pin (Nat.le_trans v size),?_⟩,k⟩
  intro i pi v c
  rcases Nat.eq_or_lt_of_le v with h|h
  · subst i
    have g : r < T.top := c.resolve_left (Nat.lt_irrefl _)
    have d : T.n < Q.n ∨ r < Q.top := by
      rcases Nat.eq_or_lt_of_le size with w|w
      · exact .inr (top g w)
      exact .inl w
    apply M.read (l.good pi size d)
    intro s _ _
    simp only [Function.comp_apply,last g]
  apply M.read (l.good pi (by omega) (.inl (by omega)))
  intro s _ _
  simp only [Function.comp_apply,before h]

theorem Reach.drop (z : Reach Q r a b) (bn : b < Q.drop.n) : Reach Q.drop r a b := by
  have h := Q.drop_n
  exact z.trim bn (by omega) (fun v => drop_p (by omega)) (fun _ => drop_p (by omega))
    (fun _ _ => by omega)

end BM.Table.Free.Guard
