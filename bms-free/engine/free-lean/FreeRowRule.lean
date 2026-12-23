import ParenRead
/-!
A rule for changing row numbers locally. A label denotes the original
column from which a vertex was copied. Each allowed edge remembers
both row numbers, together with the tags of the two endpoints.
-/
namespace BM.Table.Free
set_option autoImplicit false
variable {h n i j k a b x y t r s m d u v z l : Nat} {P Q A B C : Table h}
variable {f g : Nat → Nat}

structure Rules where
  edge : Nat → Nat → Nat → Nat → Prop
  carry : ∀ {i m n j r s a}, edge i m n j → edge i r s a →
    r < m → s < n → edge j r s a
  compare : ∀ {i m n j r s a}, edge i m n j → edge j r s a →
    (r < m ↔ s < n)

variable {E : Rules} {p q p' q' : Nat → Nat}

/-- Match the positive entries of one column, in increasing row order. -/
structure Pair (E : Rules) (f : Nat → Nat) (i : Nat) (p q : Nat → Nat)
    (g : Nat → Nat) : Prop where
  pos : ∀ r, 0 < r → 0 < p r → 0 < g r
  cells : ∀ r, 0 < r → 0 < p r → q (g r) = p r
  rule : ∀ r, 0 < r → 0 < p r → E.edge (f i) r (g r) (f (p r))
  onto : ∀ s, 0 < s → 0 < q s → ∃ r, 0 < r ∧ 0 < p r ∧ g r = s
  strict : ∀ r s, 0 < r → r < s → 0 < p r → 0 < p s → g r < g s

def Match (E : Rules) (f : Nat → Nat) (i : Nat) (p q : Nat → Nat) :=
  ∃ g, Pair E f i p q g

structure Related (E : Rules) (f : Nat → Nat) (A B : Table h) : Prop where
  size : A.n = B.n
  col : ∀ i, 0 < i → i ≤ A.n → Match E f i (A.p i) (B.p i)

theorem Pair.bound (d : Pair E f i p q g) (hr : 0 < r) (hm : 0 < m)
    (hp : 0 < p r) (hc : 0 < p m) : r < m ↔ g r < g m := by
  refine ⟨fun a => d.strict _ _ hr a hp hc,?_⟩
  intro b
  rcases Nat.lt_trichotomy r m with a|a|a
  · exact a
  · rw [a] at b;omega
  have := d.strict _ _ hm a hc hp
  omega

theorem Match.shift {j : Nat} {F L : Nat → Nat} (d : Match E f i p q)
    (zero : F 0 = 0) (nz : ∀ x, 0 < x → 0 < F x)
    (le : L j = f i) (lab : ∀ r, 0 < r → 0 < p r → L (F (p r)) = f (p r))
    (e : ∀ r, 0 < r → p' r = F (p r)) (a : ∀ s, 0 < s → q' s = F (q s)) :
    Match E L j p' q' := by
  obtain ⟨g,d⟩ := d
  have pp : ∀ r, 0 < r → 0 < p' r → 0 < p r := by
    intro r hr hpr
    by_cases z : p r = 0
    · rw [e _ hr,z,zero] at hpr;omega
    omega
  refine ⟨g,fun r hr p₀ => d.pos r hr (pp _ hr p₀),?_,?_,?_,?_⟩
  · intro r hr hpr
    have pr := pp _ hr hpr
    rw [a _ (d.pos _ hr pr),d.cells _ hr pr,e _ hr]
  · intro r hr hpr
    have pr := pp _ hr hpr
    rw [le,e _ hr,lab _ hr pr]
    exact d.rule _ hr pr
  · intro s hs hqs
    by_cases z : q s = 0
    · rw [a _ hs,z,zero] at hqs;omega
    obtain ⟨r,hr,pr,eq⟩ := d.onto _ hs (by omega)
    exact ⟨r,hr,by rw [e _ hr]; exact nz _ pr,eq⟩
  · intro r s hr ht pr ps
    exact d.strict _ _ hr ht (pp _ hr pr) (pp _ (by omega) ps)

theorem Pair.splice {F G : Nat → Nat} (d : Pair E f i p q g)
    (b : Pair E f j p' q' G) (hm : 0 < m) (pm : 0 < p m)
    (root : p m = j) (lf : F i = f j)
    (low : ∀ r, 0 < r → r < m → 0 < p r → F (p r) = f (p r))
    (high : ∀ r, 0 < r → m ≤ r → 0 < p' r → F (p' r) = f (p' r)) :
    Match E F i (fun r => if r < m then p r else p' r)
      (fun s => if s < g m then q s else q' s) := by
  have top := d.rule _ hm pm
  rw [root] at top
  have cmp : ∀ r, 0 < r → 0 < p' r → (r < m ↔ G r < g m) :=
    fun r hr hp => E.compare top (b.rule r hr hp)
  let t := fun r => if r < m then g r else G r
  have split₁ : ∀ r, 0 < r → r < m → 0 < p r → t r < g m := by
    intro r hr l pr
    rw [show t r = g r from if_pos l]
    exact d.strict _ _ hr l pr pm
  have split₂ : ∀ r, 0 < r → ¬r < m → 0 < p' r → g m ≤ t r := by
    intro r hr l pr
    rw [show t r = G r from if_neg l]
    exact Nat.not_lt.mp (fun h => l ((cmp r hr pr).mpr h))
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · intro r hr pr
    by_cases l : r < m
    · simp only [t,if_pos l] at pr ⊢
      exact d.pos _ hr pr
    simp only [t,if_neg l] at pr ⊢
    exact b.pos _ hr pr
  · intro r hr pr
    by_cases l : r < m
    · rw [if_pos l] at pr
      rw [if_pos (split₁ r hr l pr),show t r = g r from if_pos l,
        d.cells _ hr pr,if_pos l]
    rw [if_neg l] at pr
    rw [if_neg (Nat.not_lt.mpr (split₂ r hr l pr)),show t r = G r from if_neg l,
      b.cells _ hr pr,if_neg l]
  · intro r hr pr
    rw [lf]
    by_cases l : r < m
    · rw [if_pos l] at pr ⊢
      rw [low r hr l pr,show t r = g r from if_pos l]
      exact E.carry top (d.rule _ hr pr) l (d.strict _ _ hr l pr pm)
    rw [if_neg l] at pr ⊢
    rw [high r hr (by omega) pr,show t r = G r from if_neg l]
    exact b.rule _ hr pr
  · intro s hs qs
    by_cases l : s < g m
    · rw [if_pos l] at qs
      obtain ⟨r,hr,pr,rfl⟩ := d.onto _ hs qs
      have a := (d.bound hr hm pr pm).mpr l
      exact ⟨r,hr,by rw [if_pos a];exact pr,if_pos a⟩
    rw [if_neg l] at qs
    obtain ⟨r,hr,pr,rfl⟩ := b.onto _ hs qs
    have a : ¬r < m := fun z => l ((cmp r hr pr).mp z)
    exact ⟨r,hr,by rw [if_neg a];exact pr,if_neg a⟩
  · intro r s hr lt pr ps
    by_cases y : s < m
    · have x : r < m := by omega
      rw [if_pos y] at ps
      rw [if_pos x] at pr
      rw [show t r = g r from if_pos x,show t s = g s from if_pos y]
      exact d.strict _ _ hr lt pr ps
    rw [if_neg y] at ps
    by_cases x : r < m
    · rw [if_pos x] at pr
      exact Nat.lt_of_lt_of_le (split₁ _ hr x pr) (split₂ _ (by omega) y ps)
    rw [if_neg x] at pr
    rw [show t r = G r from if_neg x,show t s = G s from if_neg y]
    exact b.strict _ _ hr lt pr ps

end BM.Table.Free
