import SCGEncoding

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

/-- Two schedules for finite charges. In a fixed interval charges
increase by cardinals Ωₙ with finite n. With rising set to true we may
use all finite stages ψ_ω(Ωₙ) below ψ_ω(Λ). -/
structure Charge where
  start : O
  large : Λ ≤ start
  rising : Bool

def highCharge : Charge := ⟨apex,apex_large,false⟩

variable {b0 : Charge}

def Visible (b0 : Charge) (P : Frame j) := ∀ s, Hull Λ (P.names s) b0.start

def increment (rising : Bool) (n : ℕ) : O :=
  if rising then psi ⊤ (κo n) else κo n

def limit (b0 : Charge) (n : ℕ) := b0.start + increment b0.rising n

theorem increment_ge (u : Bool) (n : ℕ) : κo n ≤ increment u n := by
  cases u
  · exact le_rfl
  exact (below_limit n).le.trans (le_psi ⊤ _)

theorem increment_lt {m n : ℕ} (u : Bool) (l : m < n) : increment u m < increment u n := by
  cases u
  · exact level_lt l
  exact psi_strict (.base (below_limit _)) (level_lt l)

theorem limit_base (b0 : Charge) (n : ℕ) : b0.start + κo n ≤ limit b0 n :=
  add_le_add_right (increment_ge _ _) _

theorem Visible.pull (h : Visible b0 P) (f : Base P Q) : Visible b0 Q :=
  fun s => (h (f.atP s)).mono le_rfl (f.names _)

theorem Visible.high (P : Frame j) : Visible highCharge P :=
  fun _ => apex_ctrl.mono le_rfl (Set.empty_subset _)

theorem limit_large (b0 : Charge) (n : ℕ) : Λ ≤ limit b0 n := b0.large.trans le_self_add

theorem limit_mono : Monotone (limit b0) := by
  apply StrictMono.monotone
  intro m n l
  exact add_lt_add_right (increment_lt _ l) _

theorem Visible.name (h : Visible b0 P) (s : P.Pt) (n : ℕ) : Hull Λ (P.names s) (limit b0 n) := by
  apply (h s).add
  cases b0.rising
  · exact Hull.cardinal (Ω_pos _) _
  exact (Hull.cardinal (Ω_pos _) ↑n).psi (below_limit n).le (.base (below_limit n))

theorem limit_fee (b0 : Charge) (n j : ℕ) : fee (limit b0 n) j ≤ limit b0 (max n (j+3) + 1) := by
  let i := max n (j+3) + 1
  have p : Principal (increment b0.rising i) := by
    cases b0.rising
    · exact Ω_principal ↑i
    exact psi_principal _ _
  have u : j+3 < i := by unfold i; omega
  unfold limit fee
  rw [add_assoc]
  exact (add_lt_add_right (p (increment_lt _ (show n < i by unfold i; omega))
    ((level_lt u).trans_le (increment_ge _ _))) _).le

structure Paid (b0 : Charge) (D : Family P A) (R : A → A → Prop) : Prop where
  vis : Visible b0 P
  cost : ∃ n, Ranked D R (limit b0 n)

theorem Paid.pull (h : Paid b0 D R) (f : Base P Q) : Paid b0 (D.pull f) R := by
  obtain ⟨n,⟨g⟩⟩ := h.cost
  exact ⟨h.vis.pull f,n,⟨g.pull f⟩⟩

theorem Paid.of_ranked {n : ℕ} (v : Visible b0 P) (h : Ranked D R γ) (l : γ ≤ limit b0 n) : Paid b0 D R :=
  ⟨v,n,Ranked.mono h l⟩

theorem Light.paid (h : Light D R) (v : Visible b0 P) : Paid b0 D R :=
  Paid.of_ranked v h.ranked (limit_large b0 0)

theorem Paid.pair (h : Paid b0 D R) (k : Paid b0 E S) :
    ∃ n, Ranked D R (limit b0 n) ∧ Ranked E S (limit b0 n) := by
  obtain ⟨a,g⟩ := h.cost
  obtain ⟨b,f⟩ := k.cost
  exact ⟨max a b,Ranked.mono g (limit_mono (le_max_left ..)),
    Ranked.mono f (limit_mono (le_max_right ..))⟩

theorem Encoding.paid (e : Encoding D R E S) (h : Paid b0 E S) : Paid b0 D R :=
  ⟨h.vis,h.cost.imp fun _ => e.ranked⟩

theorem Paid.represent (h : Paid b0 E S) (p : A → B → Prop)
    (get : ∀ s x, D.on s x → ∃ b, E.on s b ∧ p x b)
    (back : ∀ x y b c, p x b → p y c → S b c → R x y) : Paid b0 D R :=
  Encoding.paid ⟨fun _ => p,fun _ a => a,fun d => get _ _ d,fun a b => back _ _ _ _ a b⟩ h

theorem Paid.rename {f : A → B} (h : Paid b0 E S)
    (e : ∀ s x, D.on s x → E.on s (f x))
    (r : ∀ s x y, D.on s x → D.on s y → S (f x) (f y) → R x y) : Paid b0 D R := by
  refine Encoding.paid ⟨fun s x b => D.on s x ∧ b = f x,fun t u => ⟨D.grow t u.1,u.2⟩,
    fun d => ⟨_,e _ _ d,d,rfl⟩,?_⟩ h
  rintro _ x y _ _ ⟨d,rfl⟩ ⟨a,rfl⟩
  exact r _ x y d a

theorem Paid.sub {U : Family P A} (h : Paid b0 U R) (t : ∀ s x, D.on s x → U.on s x) :
    Paid b0 D R := h.rename (f := id) t (fun _ _ _ _ _ g => g)

theorem high_iff : Paid highCharge D R ↔ Fixed D R :=
  ⟨fun h => h.cost,fun h => ⟨Visible.high P,h⟩⟩

#print axioms Paid.rename
#print axioms high_iff

end
end SCG.Upper
