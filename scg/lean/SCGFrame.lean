import SCGBill
import SCGRank

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}

/-- A changing supply of labels, with the ordinal parameters visible at each state.
All such parameters are below the current level. -/
structure Frame (j : ℕ) where
  Pt : Type 1
  ext : Pt → Pt → Prop
  refl : ∀ s, ext s s
  trans : ∀ {r s t}, ext r s → ext s t → ext r t
  names : Pt → Set O
  grow : ∀ {r s}, ext r s → names r ⊆ names s
  small : ∀ {s a}, a ∈ names s → a < κo j

structure Family (P : Frame j) (A : Type) where
  on : P.Pt → A → Prop
  grow : ∀ {s s' x}, P.ext s s' → on s x → on s' x

def Fresh (R : A → A → Prop) (l : List A) (x : A) := ∀ y ∈ l, ¬R y x

def Bad (R : A → A → Prop) : List A → Prop
  | [] => True
  | x :: l => Bad R l ∧ Fresh R l x

theorem Fresh.cons (h : Fresh R l x) (k : ¬ R y x) : Fresh R (y::l) x := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|e
  · exact k
  exact h _ e

theorem Fresh.append (h : Fresh R l x) (k : Fresh R m x) : Fresh R (l ++ m) x := by
  intro z hz
  exact (List.mem_append.mp hz).elim (h _) (k _)

theorem Fresh.reflect {f : A → B} (h : Fresh R l x)
    (r : ∀ y ∈ l, S (f y) (f x) → R y x) : Fresh S (l.map f) (f x) := by
  intro z hz
  obtain ⟨y,e,rfl⟩ := List.mem_map.mp hz
  exact fun p => h y e (r _ e p)

variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

structure Live (D : Family P A) (R : A → A → Prop) (s : P.Pt) (l : List A) : Prop where
  bad : Bad R l
  all : ∀ x ∈ l, D.on s x

theorem Live.nil (s : P.Pt) : Live D R s [] := ⟨trivial,by simp⟩

theorem Live.grow (h : Live D R s l) (k : P.ext s s') : Live D R s' l :=
  ⟨h.bad,fun _ e => D.grow k (h.all _ e)⟩

theorem Live.cons (h : Live D R s l) (k : D.on s x) (f : Fresh R l x) :
    Live D R s (x::l) := by
  refine ⟨⟨h.bad,f⟩,?_⟩
  intro y e
  rcases List.mem_cons.mp e with rfl|e
  · exact k
  exact h.all _ e

theorem Live.tail (h : Live D R s (x::l)) : Live D R s l :=
  ⟨h.bad.1,fun _ a => h.all _ (List.mem_cons_of_mem _ a)⟩

/-- A uniform bad-sequence rank on every menu. New available labels cannot
increase the rank of a list already present. -/
structure Gauge (D : Family P A) (R : A → A → Prop) (γ : O) where
  val : P.Pt → List A → O
  bound : ∀ {s l}, Live D R s l → val s l < κo (j+1)
  ctrl : ∀ {s l}, Live D R s l → Hull γ (P.names s) (val s l)
  mono : ∀ {s s' l}, P.ext s s' → Live D R s l → val s' l ≤ val s l
  step : ∀ {s x l}, Live D R s (x::l) → val s (x::l) < val s l

abbrev Ranked (D : Family P A) (R : A → A → Prop) (γ : O) :=
  Nonempty (Gauge D R γ)

theorem Gauge.down (g : Gauge D R γ) (k : P.ext s s') (h : Live D R s l)
    (e : D.on s' x) (f : Fresh R l x) : g.val s' (x::l) < g.val s l :=
  (g.step ((h.grow k).cons e f)).trans_le (g.mono k h)

def Gauge.raise (g : Gauge D R γ) (b : γ ≤ δ) : Gauge D R δ :=
  {g with ctrl := fun h => (g.ctrl h).mono b (Set.Subset.refl _)}

/-- A later frame can carry additional names and choose smaller menus. -/
structure Base (P : Frame j) (Q : Frame k) where
  atP : Q.Pt → P.Pt
  le : j ≤ k
  mono : ∀ {s s'}, Q.ext s s' → P.ext (atP s) (atP s')
  names : ∀ s, P.names (atP s) ⊆ Q.names s

def Family.pull (D : Family P A) (f : Base P Q) : Family Q A :=
  ⟨fun s => D.on (f.atP s),fun e => D.grow (f.mono e)⟩

def Gauge.pull (g : Gauge D R γ) (f : Base P Q) : Gauge (D.pull f) R γ where
  val s := g.val (f.atP s)
  bound h := (g.bound ⟨h.bad,h.all⟩).trans_le (by
    rcases f.le.eq_or_lt with eq|eq
    · exact (congrArg (fun n => κo (n+1)) eq).le
    exact (level_lt (Nat.succ_lt_succ eq)).le)
  ctrl h := (g.ctrl ⟨h.bad,h.all⟩).mono le_rfl (f.names _)
  mono e h := g.mono (f.mono e) ⟨h.bad,h.all⟩
  step h := g.step ⟨h.bad,h.all⟩

end
end SCG.Upper
