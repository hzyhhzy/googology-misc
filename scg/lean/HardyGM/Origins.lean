import HardyGM.WidthPost
import GM.OrbitTangles

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Family P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


/-- Every object has a source clock. All structural data at a given
    source size are covered by a common monotone envelope. -/
structure OrderedSize (time z : I → ℕ) : Prop where
  positive : ∀ x, 0 < time x
  profile : ∃ u : ℕ → ℕ, Monotone u ∧ (∀ n, n ≤ u n) ∧ ∀ x, z x = u (time x)

theorem OrderedSize.pre {J : Type} (a : OrderedSize time z) (k : J → I) :
    OrderedSize (time ∘ k) (z ∘ k) := by
  obtain ⟨u,h,l,m⟩ := a.profile
  exact ⟨fun _ => a.positive _,u,h,l,fun _ => m _⟩

theorem OrderedSize.post (a : OrderedSize time z) {g : ℕ → ℕ}
    (l : Monotone g) (p : ∀ n, n ≤ g n) : OrderedSize time (fun x => g (z x)) := by
  obtain ⟨u,h,b,m⟩ := a.profile
  exact ⟨a.positive,g ∘ u,l.comp h,fun n => (b _).trans (p _),fun x => congrArg g (m x)⟩

/-- Minimum ordinal and minimum startup size at which inherited
    alphabet estimates can be reused. -/
structure Credit where
  rank : O
  reserve : ℕ

def snapshot (w : Lane) (c i : ℕ) : Credit := ⟨w.step i,w.setup c i⟩

structure Active (u : Credit) (w : Lane) (c i : ℕ) : Prop where
  low : u.rank ≤ w.step i
  budget : u.reserve ≤ w.setup c i

variable {u' : Credit}

theorem Active.now (w : Lane) (c i : ℕ) : Active (snapshot w c i) w c i :=
  ⟨le_rfl,le_rfl⟩

theorem Active.up (a : Active u' w c i) (v : i ≤ n) : Active u' w c n :=
  ⟨a.low.trans (w.monotone v),a.budget.trans (Nat.pow_le_pow_left (Nat.add_le_add_left v _) _)⟩

theorem Active.openAt (a : Active u' w c i) (v : k ≤ w.top) :
    Active u' (w.inner i k) (w.fund c i k) 0 :=
  ⟨a.low, by rw [Lane.inner_setup _ _ _ _ v]; exact a.budget⟩

theorem Active.transfer {D : Family P A} (a : Active u' w c i) (f : Base P Q)
    (m : ∀ s, M (f.atP s) ≤ N s) (b : Priced D R u'.rank M u'.reserve h) :
    Posted w c (D.pull f) R N i h :=
  (b.pull f m).enlarge a.low a.budget

/-- The original internal alphabet can carry a smaller ordinal cap
    than auxiliary labels introduced at later frame levels. -/
structure Origin (P : Frame j) (Ω : Type) where
  funds : P.Pt → ℕ
  base : ℕ → ℕ
  allowed : P.Pt → ℕ → Ω → Prop
  credit : Credit := ⟨Λ,0⟩

def Origin.pull (a : Origin P Ω) (f : Base P Q) : Origin Q Ω :=
  ⟨a.funds ∘ f.atP,a.base,a.allowed ∘ f.atP,a.credit⟩

structure Carried (a : Origin P Ω) (ι : Ω ↪o Φ) (H : I → Patchwork Φ α β)
    (D : Family P I) (M : P.Pt → ℕ) (time L z : I → ℕ) : Prop where
  funds : ∀ s, a.funds s ≤ M s
  size : OrderedSize time z
  price : ∀ s x, D.on s x → a.base (time x) ≤ L x
  label : ∀ s x, D.on s x → ∀ e ∈ (H x).G.edgeSet, ∀ y, (H x).φ e = ι y →
    a.allowed s (time x) y

variable {orig : Origin P Ω} {ι : Ω ↪o Φ} {G : I → Patchwork Φ α β}

theorem Carried.pick {J : Type} {Y : Family P J} {R' : J → Patchwork Φ α β}
    {p : J → I} (a : Carried orig ι G D M time L z)
    (u : ∀ s y, Y.on s y → D.on s (p y)) (l : ∀ y, R' y = G (p y)) :
    Carried orig ι R' Y M (time ∘ p) (L ∘ p) (z ∘ p) := by
  refine ⟨a.funds,a.size.pre p,fun s y d => a.price s _ (u _ _ d),?_⟩
  intro s y d
  rw [l y]
  exact a.label _ _ (u _ _ d)

theorem Carried.sub {Y : Family P I} (a : Carried orig ι G D M time L z)
    (u : ∀ s x, Y.on s x → D.on s x) : Carried orig ι G Y M time L z :=
  a.pick (p := id) u (fun _ => rfl)

theorem Carried.pull (a : Carried orig ι G D M time L z)
    (f : Base P Q) (l : ∀ s, M (f.atP s) ≤ N s) :
    Carried (orig.pull f) ι G (D.pull f) N time L z :=
  ⟨fun s => (a.funds _).trans (l s),a.size,fun _ _ u => a.price _ _ u,
    fun _ _ u => a.label _ _ u⟩

end Costs
#print axioms Costs.Carried.pull
end
end SCG.Hardy
