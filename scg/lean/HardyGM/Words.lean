import HardyGM.Amounts
import HardyGM.Grid
import HardyBag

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

variable {b₀ : Charge}

def wordLevel (j n : ℕ) := max n (j+4)+3
def wordStart (j n c d : ℕ) := d+3*c+3*n+6*j+64

theorem word_cost (v : Shown P M b₀.start c)
    (h : Priced D R (Upper.limit b₀ n) M d f) :
    Freight (tails D R) (Upper.limit b₀ (max n (j+4)+2)) M
      (d+2*c+2*n+3*j+42) (wordPrice f) (wordStep f) := by
  intro Q q Y N p _ _ w _
  let m := max n (j+4)+1
  let t := d+c+n+j+20
  have v' := v.pull q p
  have a := h.pull q p
  have y := w.priced.enlarge (limit_large b₀ n) (Nat.zero_le d)
  have u := (Priced.grid (limit_large ..) (v'.limit n) a y).fee_limit
  have k := (Priced.discrete (limit_large ..) (v'.limit n) (allOf Q Unit) Eq
    (fun _ => rfl)).fee_limit
  rw [Fintype.card_unit] at k
  have a' := u.enlarge (le_refl (Upper.limit b₀ m)) (show _ ≤ t by unfold t;omega)
  have b' := k.enlarge (le_refl (Upper.limit b₀ m)) (show _ ≤ t by unfold t;omega)
  have g := (Priced.sum (limit_large ..) (v'.limit m) b' a').fee_limit
  have r := (g.raise_limit (show _ ≤ max n (j+4)+2 by unfold m;omega)).enlarge le_rfl
    (show _ ≤ d+2*c+2*n+3*j+42 by unfold t m;omega)
  apply r.rename headTail
  · rintro s (_|⟨x,l⟩) e
    · exact trivial
    exact ⟨e.1 _ (List.mem_cons_self ..),e.2 _ ⟨x,rfl⟩⟩
  · exact fun _ _ _ => le_rfl
  rintro s (_|⟨x,l⟩) (_|⟨y,m⟩) _ _ e
  · exact .nil _
  · exact .nil _
  · cases e
  cases e with | right a => exact .cons a.1 a.2

theorem Priced.words (v : Shown P M b₀.start c)
    (h : Priced D R (Upper.limit b₀ n) M d f) :
    Priced D.words (Subword R) (Upper.limit b₀ (wordLevel j n)) M
      (wordStart j n c d) (wordPrice f) := by
  have u := (transport (word_cost v h) (word_gap f)
    (limit_large ..) (v.limit _)).fee_limit
  exact (u.raise_limit (show _ ≤ wordLevel j n by unfold wordLevel;omega)).enlarge le_rfl
    (by unfold wordStart;omega)

theorem Priced.bag (v : Shown P M b₀.start c)
    (h : Priced E S (Upper.limit b₀ n) M d g)
    (I : A → Type) [∀ x, Fintype (I x)] (label : ∀ x, I x → B)
    (on : ∀ s x, D.on s x → ∀ i, E.on s (label x i))
    (price : ∀ s x, D.on s x → wordPrice g (Upper.pack (label x)) ≤ f x)
    (refl : ∀ s x y, D.on s x → D.on s y → ∀ f : I x → I y, Function.Injective f →
      (∀ i, S (label x i) (label y (f i))) → R x y) :
    Priced D R (Upper.limit b₀ (wordLevel j n)) M (wordStart j n c d) f := by
  refine (h.words v).rename (fun x => Upper.pack (label x)) ?_ price ?_
  · intro s x d y m
    obtain ⟨i,rfl⟩ := pack_mem m
    exact on _ _ d i
  intro s x y a b h
  obtain ⟨f,u,p⟩ := pack_match h
  exact refl _ _ _ a b f u p

#print axioms Priced.words
#print axioms Priced.bag

end
end SCG.Hardy
