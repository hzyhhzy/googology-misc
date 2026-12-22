import HardyCover
import HardyRepresent
import SCGProduct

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

abbrev Tiered (D : Family P A) (R : A → A → Prop) (M : P.Pt → ℕ)
    (n d : ℕ) (f : A → ℕ) := Priced D R (budget n) M d f

theorem Tiered.mono (h : Tiered D R M n d f)
    (u : n ≤ k) (v : d ≤ e) {g : A → ℕ} (w : ∀ x, f x ≤ g x) :
    Tiered D R M k e g := h.relax v (budget_mono u) (fun _ => le_rfl) w

theorem Tiered.join (h : Tiered D R M n d f) (u : n ≤ k) (v : d ≤ e) :
    Tiered D R M k e f := Tiered.mono h u v (fun _ => le_rfl)

theorem standard_fee (j n : ℕ) : fee (budget n) j ≤ budget (n+j+4) :=
  (fee_le n j).trans (budget_mono (by omega))

theorem from_fee (h : Priced D R (fee (budget n) j) M d f) :
    Tiered D R M (n+j+4) d f :=
  h.relax le_rfl (standard_fee ..) (fun _ => le_rfl) (fun _ => le_rfl)

theorem budget_short (l : n+6 ≤ d) : Short d (budget n) :=
  (Short.of_name (Named.index n)).more l

structure Valid (D : Family P A) (R : A → A → Prop) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ)
    (s : P.Pt) (d : ℕ) (p : Stage A) : Prop where
  level : j+2 ≤ d
  small : p.cap < κo (j+1)
  fits : Sized D R γ M f s p.prev p.cap d

namespace Valid
variable {p : Stage A}

theorem grow (h : Valid D R γ M f s d p) (e : P.ext s s') :
    Valid D R γ M f s' d p := ⟨h.level,h.small,h.fits.grow e⟩

theorem more (h : Valid D R γ M f s d p) (v : d ≤ e) :
    Valid D R γ M f s e p := ⟨h.level.trans v,h.small,h.fits.more v⟩

theorem initial (h : Priced D R γ M c f) (s : P.Pt)
    (l : j+2 ≤ d) (p : M s+c ≤ d) :
    ∃ r : Stage A, Valid D R γ M f s d r ∧ r.prev = [] := by
  obtain ⟨a,v,u⟩ := h s
  exact ⟨⟨[],a⟩,⟨l,v,u.more p⟩,rfl⟩

theorem step (h : Valid D R γ M f s d p) (v : D.on s x) (r : Fresh R p.prev x)
    (m : max d (M s)+f x ≤ e) :
    ∃ q, Valid D R γ M f s e q ∧ q.cap < p.cap ∧ q.prev = x::p.prev := by
  obtain ⟨b,t,u⟩ := h.fits.step (P.refl _) v r
  exact ⟨⟨x::p.prev,b⟩,⟨h.level.trans (by omega),t.trans h.small,u.more m⟩,t,rfl⟩

theorem charge (h : Valid D R γ M f s d p) :
    Named (2^(d+1)) (ψ (j+2) p.cap) :=
  h.fits.size.charge (h.small.trans (level_lt (Nat.lt_succ_self _))) h.level

end Valid

theorem height_le (u : (2:ℕ)^(d+k) ≤ 2^e) : d ≤ e :=
  (Nat.le_add_right d k).trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u)

theorem uniform_load {I : Type 1} (w : I → ℕ) (L : List I) (n : ℕ)
    (h : ∀ i ∈ L, w i ≤ 2^n) : load w L ≤ 2^(n+L.length) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons i L ih =>
    rw [load_cons,List.length_cons,← Nat.add_assoc,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add ((h i (List.mem_cons_self ..)).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right ..)))
      (ih fun j a => h _ (List.mem_cons_of_mem _ a))

#print axioms Valid.step
#print axioms uniform_load

end
end SCG.Hardy
