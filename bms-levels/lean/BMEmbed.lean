import BMCopy
/-!
A cover is a strictly increasing simultaneous embedding of the individual
row forests, fixing the zero address. The target is required to be marked
only when proving the expansion rank inequality.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k x y z t r s : Nat} {P Q A B C : Table h} {f g : Nat → Nat}

structure Emb (P Q : Table h) (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  bound : f P.n ≤ Q.n
  mono : ∀ {i j}, i < j → j ≤ P.n → f i < f j
  edge : ∀ {i}, i ≤ P.n → ∀ r, 0 < r → Chain Q r (f i) (f (P.p i r))

namespace Emb

theorem id (P : Table h) : Emb P P _root_.id :=
  ⟨rfl,Nat.le_refl _,fun h _ => h,fun _ _ _ => Chain.one _ _ _⟩

theorem weak (e : Emb P Q f) (hi : i ≤ j) (hj : j ≤ P.n) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le hi with rfl | h₁
  · exact Nat.le_refl _
  exact Nat.le_of_lt (e.mono h₁ hj)

theorem pos (e : Emb P Q f) (hi : 0 < i) (hi' : i ≤ P.n) : 0 < f i :=
  e.zero ▸ e.mono hi hi'

theorem size (e : Emb P Q f) (hi : i ≤ P.n) : f i ≤ Q.n :=
  Nat.le_trans (e.weak hi (Nat.le_refl _)) e.bound

theorem tall (e : Emb P Q f) (hi : i ≤ P.n) : i ≤ f i := by
  induction i with
  | zero => omega
  | succ i ih =>
    exact Nat.lt_of_le_of_lt (ih (by omega)) (e.mono (Nat.lt_succ_self i) hi)

theorem hit (e : Emb P Q f) (hi : i ≤ P.n) (r : Nat) : Chain Q r (f i) (f (P.p i r)) := by
  by_cases hr : r = 0
  · subst r
    exact .base _ (e.weak (P.le _ _) hi)
  exact e.edge hi _ (by omega)

theorem next (e : Emb P Q f) (hi : i ≤ P.n) (r : Nat) :
    Chain Q r (Q.p (f i) r) (f (P.p i r)) := by
  by_cases hz : i = 0
  · rw [hz,P.zero,e.zero]
    exact .zero _ _ _
  exact (e.hit hi r).next (Nat.ne_of_gt (e.mono (P.lt (by omega) _) hi))

theorem path (e : Emb P Q f) (hx : x ≤ P.n) (c : Chain P r x y) :
    Chain Q r (f x) (f y) :=
  c.map _ fun _ _ hi => e.hit (Nat.le_trans hi hx) _

theorem comp (a : Emb A B f) (b : Emb B C g) : Emb A C (g ∘ f) :=
  ⟨by simp [a.zero,b.zero], b.size a.bound,
    fun hij hj => b.mono (a.mono hij hj) (a.size hj),
    fun hi r _ => b.path (a.size hi) (a.hit hi r)⟩

theorem extend (a : Emb A B f) (b : Pre B C) : Emb A C f :=
  ⟨a.zero,Nat.le_trans a.bound b.le,a.mono,
    fun hi r _ => (a.hit hi r).pre b (a.size hi)⟩

theorem cut (a : Emb A C f) (b : Pre B C) (hn : f A.n ≤ B.n) : Emb A B f :=
  ⟨a.zero,hn,a.mono,
    fun hi r _ => (a.hit hi r).cut b (Nat.le_trans (a.weak hi (Nat.le_refl _)) hn)⟩

theorem pre (a : Emb B C f) (b : Pre A B) : Emb A C f :=
  ⟨a.zero,a.size b.le, fun hij hj => a.mono hij (Nat.le_trans hj b.le),
    fun hi r _ => by rw [b.eq hi]; exact a.hit (Nat.le_trans hi b.le) r⟩

theorem drop (a : Emb A B f) (hx : 0 < A.n) : Emb A.drop B.drop f := by
  apply (a.pre (A.take_pre (A.n-1))).cut (B.take_pre (B.n-1))
  change f A.drop.n ≤ B.drop.n
  rw [drop_n,drop_n]
  have := a.mono (Nat.sub_lt hx (by omega : 0 < 1)) (Nat.le_refl _)
  have := a.bound
  omega

theorem root_at_le (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n) :
    Chain B A.top (B.p B.n A.top) (f A.root) := by
  rw [hl.root_eq,← he]
  exact a.next (Nat.le_refl _) _

theorem top_le (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n) :
    A.top ≤ B.top := by
  have hp := a.pos hl.pos (Nat.le_of_lt hl.lt)
  have hs := (a.root_at_le hl he).le
  by_cases ht : B.top < A.top
  · rw [top_zero ht] at hs; omega
  omega

theorem live (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n) : B.Live :=
  Nat.lt_of_lt_of_le hl (a.top_le hl he)

theorem lower (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n)
    (hne : ¬(A.top = B.top ∧ f A.root = B.root)) : Emb A B.lower f := by
  have hb := a.live hl he
  have htop := a.top_le hl he
  refine ⟨a.zero,by rw [hb.lower_n]; exact a.bound,a.mono,?_⟩
  intro i hi r _
  apply Chain.step
  rcases Nat.eq_or_lt_of_le hi with e | l
  · subst i
    rw [he,hb.lower_last]
    by_cases hr : A.top < r
    · rw [top_zero hr,a.zero]
      exact .zero _ _ _
    by_cases hx : r < B.top
    · rw [seam,if_pos hx]
      have c := a.next (Nat.le_refl _) r
      rw [he] at c
      exact c.same fun j _ hj => lower_old (Nat.lt_of_le_of_lt hj (B.lt hb.npos _)) _
    have hu : A.top = B.top := by omega
    have ht : r = A.top := by omega
    subst r
    have c := a.root_at_le hl he
    rw [hu,← hb.root_eq] at c
    rw [← hl.root_eq,seam,if_neg hx,hu]
    exact (c.next (fun e => hne ⟨hu,e.symm⟩)).same fun j _ hj =>
      lower_old (Nat.lt_of_le_of_lt hj (Nat.lt_trans (B.lt hb.pos _) hb.lt)) _
  have lt : f i < B.n := by rw [← he]; exact a.mono l (Nat.le_refl _)
  rw [lower_old lt]
  exact (a.next hi _).same fun j _ hj =>
    lower_old (Nat.lt_of_le_of_lt hj (Nat.lt_of_le_of_lt (B.le _ _) lt)) _

/-- Translate the end of the embedding in tandem with one turn. -/
def extendTurn (A B : Table h) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < A.n then f i else f (i-A.w)+B.w

theorem turn (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : B.Marked) :
    Emb A.turn B.turn (extendTurn A B f) ∧ extendTurn A B f A.turn.n = B.turn.n ∧
    extendTurn A B f A.turn.root = B.turn.root := by
  have hb := a.live hl he
  let F := extendTurn A B f
  have hn := hl.npos
  have hW := hl.root_w
  have hW' := hb.root_w
  have hs : F A.n = B.n := by
    unfold F extendTurn
    rw [if_neg (Nat.lt_irrefl _),show A.n-A.w=A.root by omega,hu,hW']
  have hn' : F A.turn.n = B.turn.n := by
    simp [F,extendTurn,he,show ¬A.n+A.w<A.n by omega]
  have ho : ∀ i, i < A.n → F i = f i := fun i hi => if_pos hi
  have hnew : ∀ i, A.n ≤ i → F i = f (i-A.w) + B.w :=
    fun _ hi => if_neg (Nat.not_lt.mpr hi)
  have shift : ∀ j, j ≤ A.n → F (move A.root A.w j) = move B.root B.w (f j) := by
    intro j hj
    by_cases hlt : j < A.root
    · have hj' := a.mono hlt (Nat.le_of_lt hl.lt)
      rw [hu] at hj'
      rw [move_lt hlt,ho _ (Nat.lt_trans hlt hl.lt),move_lt hj']
    have hj' := a.weak (by omega : A.root ≤ j) hj
    rw [hu] at hj'
    rw [move_ge (by omega : A.root ≤ j),hnew _ (by omega),Nat.add_sub_cancel,move_ge hj']
  change Emb A.turn B.turn F ∧ F A.turn.n = B.turn.n ∧ F A.turn.root = B.turn.root
  refine ⟨⟨by rw [ho _ hn,a.zero],Nat.le_of_eq hn',?_,?_⟩,hn',?_⟩
  · intro i j hij hj
    rw [turn_n] at hj
    by_cases hy : j < A.n
    · rw [ho _ (by omega),ho _ hy]; exact a.mono hij (by omega)
    rw [hnew j (by omega)]
    by_cases hx : i < A.n
    · rw [ho _ hx]
      have h1 := a.mono hx (Nat.le_refl _)
      have h2 := a.weak (by omega : A.root ≤ j-A.w) (by omega)
      omega
    rw [hnew _ (by omega)]
    exact Nat.add_lt_add_right (a.mono (by omega) (by omega)) _
  · intro i hi r hr
    rw [turn_n] at hi
    rcases Nat.lt_trichotomy i A.n with hx | hx | hx
    · have hy : f i < B.n := by rw [←he]; exact a.mono hx (Nat.le_refl _)
      rw [ho _ hx,turn_old hx,ho _ (Nat.lt_of_le_of_lt (A.le _ _) hx)]
      exact (a.hit (Nat.le_of_lt hx) _).turn_old hy
    · subst i
      apply Chain.step
      rw [hs,hb.turn_seam,hl.turn_seam,seam,seam,← ht]
      by_cases hy : r < A.top
      · rw [if_pos hy,if_pos hy,ho _ (A.lt hn _)]
        have c := a.next (Nat.le_refl _) r
        rw [he] at c
        exact c.turn_old (B.lt hb.npos _)
      rw [if_neg hy,if_neg hy,ho _ (Nat.lt_trans (A.lt hl.pos _) hl.lt)]
      have c := a.next (Nat.le_of_lt hl.lt) r
      rw [hu] at c
      exact c.turn_old (Nat.lt_trans (B.lt hb.pos _) hb.lt)
    · let j := i-A.w
      have hj : A.root < j := by unfold j; omega
      have hj' : j ≤ A.n := by unfold j; omega
      rw [show i = j+A.w by unfold j; omega,hl.turn_copy hj hj',
        ← move_ge (Nat.le_of_lt hj) A.w,shift _ hj',shift _ (Nat.le_trans (A.le _ _) hj')]
      exact (a.hit hj' _).turn_move (a.size hj') hm hb
  rw [hl.turn_root,hb.turn_root,hs]

theorem aligned (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : B.Marked) (k : Nat) :
    ∃ g, Emb (A.expand k) (B.expand k) g := by
  have hb := a.live hl he
  have aux : ∃ g, Emb (A.pump k) (B.pump k) g ∧ g (A.pump k).n = (B.pump k).n ∧
      g (A.pump k).root = (B.pump k).root := by
    induction k with
    | zero => exact ⟨f,a,he,hu⟩
    | succ k ih =>
      obtain ⟨g,b,n,u⟩ := ih
      exact ⟨_,b.turn (hl.pump k) n (by rw [hl.pump_top,hb.pump_top,ht]) u (hm.pump hb k)⟩
  obtain ⟨g,b,_⟩ := aux
  rw [hl.expand,hb.expand]
  exact ⟨_, b.drop (hl.pump k).npos⟩

end Emb
end BM.Table
