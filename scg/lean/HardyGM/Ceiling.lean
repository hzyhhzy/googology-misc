import HardyGM.QuoteRules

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

open TreesOf
namespace Costs
variable {F G : Fare} {U V : ℕ → Fare} {u v : Amplifier} {K : ℕ → ℕ}

def total (F : Fare) (n : ℕ) :=
  max (max F.margin F.steps) (max (F.initial n) (F.gain n))

def amplified (u : Amplifier) (p : ℕ) : Amplifier where
  val n := u (max p n)
  pos _ := u.pos _
  mono _ _ h := u.mono (max_le_max le_rfl h)
  tame := u.tame.comp ((Tame.const p).max Tame.var)

def ceiling (u : Amplifier) (p : ℕ) : Fare :=
  ⟨u p,u p,amplified u p,amplified u p⟩

theorem Uniform.compose (a : Uniform U) (k : Tame K) :
    Uniform (fun n => U (K n)) := by
  have t {A : ℕ → Amplifier} (h : TameOn A) : TameOn (fun n => A (K n)) := by
    obtain ⟨f,v,h⟩ := h
    exact ⟨_,v.comp (k.upper.tame.max Tame.var),fun p q n i j =>
      h _ _ _ (((k.dominated p).trans (k.upper.mono i)).trans (le_max_left ..))
        (j.trans (le_max_right ..))⟩
  exact ⟨a.margin.comp k,a.steps.comp k,t a.initial,t a.gain⟩

theorem Uniform.total_tame (h : Uniform U) : Tame (fun n => total (U n) n) := by
  obtain ⟨f,p,r⟩ := h.gain
  exact (h.margin.max h.steps).max ((h.used Tame.var).max (p.of_le (fun _ => r _ _ _ le_rfl le_rfl)))

theorem ceiling_uniform (u : Amplifier) : Uniform (ceiling u) :=
  let t : TameOn (amplified u) :=
    ⟨_,u.tame,fun _ _ _ i j => u.mono (max_le i j)⟩
  ⟨u.tame,u.tame,t,t⟩

theorem ceiling_mono (u : Amplifier) (l : k ≤ n) :
    FitsFee (ceiling u k) (ceiling u n) :=
  ⟨u.mono l,u.mono l,fun _ => u.mono (max_le_max l le_rfl),
    fun _ => u.mono (max_le_max l le_rfl)⟩

theorem ceiling_fits (h : ∀ t ≥ n, total F t ≤ u t) : FitsFee F (ceiling u n) := by
  have a := (max_le_iff.mp (max_le_iff.mp (h n le_rfl)).1)
  refine ⟨a.1,a.2,?_,?_⟩
  · intro t
    exact (F.initial.mono (le_max_right n t)).trans
      (max_le_iff.mp (max_le_iff.mp (h _ (le_max_left ..))).2).1
  intro t
  exact (F.gain.mono (le_max_right n t)).trans
    (max_le_iff.mp (max_le_iff.mp (h _ (le_max_left ..))).2).2

theorem finite_ceiling {I : Type} [Preorder I] [LocallyFiniteOrderBot I]
    (B : ℕ → I) (F : I → Fare) (k : Monotone B)
    (h : ∀ f : ℕ → I, (∀ p, f p ≤ B p) → Uniform (fun p => F (f p))) :
    ∃ u : Amplifier, ∀ n i, i ≤ B n → FitsFee (F i) (ceiling u n) := by
  choose f v w using fun n => Finset.exists_max_image (Finset.Iic (B n))
    (fun q => total (F q) n) Finset.nonempty_Iic
  have r := (h f (fun n => Finset.mem_Iic.mp (v n))).total_tame
  exact ⟨r.upper,fun n i a => ceiling_fits fun t l =>
    (w t i (Finset.mem_Iic.mpr (a.trans (k l)))).trans (r.dominated t)⟩

theorem ceiling_four (F : ℕ → ℕ → ℕ → ℕ → Fare)
    (h : ∀ {a b c d : ℕ → ℕ}, Tame a → Tame b → Tame c → Tame d →
      Uniform (fun p => F (a p) (b p) (c p) (d p))) :
    ∃ u : Amplifier, ∀ {n a b c d}, a ≤ n → b ≤ n → c ≤ n → d ≤ n →
      FitsFee (F a b c d) (ceiling u n) := by
  let B := fun n : ℕ => (n,n,n,n)
  let f := fun p : ℕ × ℕ × ℕ × ℕ => F p.1 p.2.1 p.2.2.1 p.2.2.2
  have a : Monotone B := by intro i j v;exact ⟨v,v,v,v⟩
  have ht (g : ℕ → ℕ × ℕ × ℕ × ℕ) (m : ∀ n, g n ≤ B n) :
      Uniform (fun n => f (g n)) :=
    h (a := fun n => (g n).1) (b := fun n => (g n).2.1)
      (c := fun n => (g n).2.2.1) (d := fun n => (g n).2.2.2)
      (Tame.var.of_le (fun n => (m n).1)) (Tame.var.of_le (fun n => (m n).2.1))
      (Tame.var.of_le (fun n => (m n).2.2.1)) (Tame.var.of_le (fun n => (m n).2.2.2))
  obtain ⟨u,g⟩ := finite_ceiling B f a ht
  exact ⟨u,fun {_ a b c d} x y z t => g _ (a,b,c,d) ⟨x,y,z,t⟩⟩

end Costs
#print axioms Costs.ceiling_four

end
end SCG.Hardy
