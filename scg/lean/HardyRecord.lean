import HardyCaps

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
open Upper.Parts
variable {T : Parts D R} {v w : List (A × O)}

structure Record (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ) extends T.History γ where
  budget : ℕ
  frame_le : M pt ≤ budget
  level : j+2 ≤ budget
  time_le : Short budget time
  paid : Capped T γ M f pt budget log

namespace Record
variable {h h' : Record T γ M f}

def frame (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ) : Frame (j+1) where
  Pt := Record T γ M f
  ext h h' := History.ext h.toHistory h'.toHistory
  refl _ := (History.frame T γ).refl _
  trans e g := (History.frame T γ).trans e g
  names h := (History.frame T γ).names h.toHistory
  grow e := (History.frame T γ).grow e
  small a := (History.frame T γ).small a

def project (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ) :
    Base P (frame T γ M f) where
  atP h := h.pt
  le := Nat.le_succ _
  mono e := e.1
  names h := (History.project T γ).names h.toHistory

def parts (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ) :
    Family (frame T γ M f) A where
  on h x := T.seen h.log x
  grow e a := (History.parts T γ).grow e a

def amount : (frame T γ M f).Pt → ℕ := fun h => h.budget
def rates (f : A → ℕ) : A → ℕ := fun x => f x + 1

theorem through (p : Paid D R γ M f h.pt l d h.log a)
    (e : (frame T γ M f).ext h h') :
    Paid D R γ M f h'.pt l d h'.log a := by
  obtain ⟨v,_,w,g⟩ := e
  rw [g]
  exact (p.change v le_rfl).extend w

theorem reoccur {a : O} {l : List A} {d : ℕ} {h : Record T γ M f}
    (p : Paid D R γ M f h.pt l d h.log a) :
    Sized (parts T γ M f) R Λ amount (rates f) h l a (d+1) := by
  have e := p.plain
  refine Sized.mk (Hull.name ⟨e.fit.trans h.caps.total.1,e.ctrl h.caps⟩) p.size ?_
  intro t y ext on' fresh
  change Record T γ M f at t
  have q : T.seen t.log y := on'
  obtain ⟨b,g,u⟩ := (through (h' := t) p ext).step t.paid t.caps t.frame_le t.live.bad
    (Or.inl q) (History.on (h := t.toHistory) q) fresh
  refine ⟨b,g,(reoccur (h := t) u).more ?_⟩
  change max d t.budget + f y + 1 ≤ max (d+1) t.budget + (f y+1)
  omega
termination_by a
decreasing_by exact g

theorem parts_priced (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ) :
    Priced (parts T γ M f) R Λ amount 0 (rates f) := by
  intro h
  change Record T γ M f at h
  refine ⟨κo (j+1),level_lt (Nat.lt_succ_self _),Sized.mk (Hull.cardinal (Ω_pos _) _)
    (Short.cardinal ?_) ?_⟩
  · exact (Nat.le_succ _).trans h.level
  intro t y ext on' _
  change Record T γ M f at t
  have q : T.seen t.log y := on'
  obtain ⟨a,e⟩ := Paid.start (l := [y]) t.paid q (by simp)
  refine ⟨a,(e.plain.fit.trans t.caps.total.1).trans (ψ_small _ _),(reoccur (h := t) e).more ?_⟩
  change t.budget+1 ≤ max (h.budget+0) t.budget + (f y+1)
  omega

abbrev joined (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ) :=
  T.assembled (project T γ M f) (parts T γ M f)

theorem supports (h : Record T γ M f) :
    Live (joined T γ M f) R h (raw h.log) := ⟨h.live.bad,fun x e => ⟨h.live.all _ e,fun _ r => ⟨x,e,r⟩⟩⟩

end Record

#print axioms Record.parts_priced

end
end SCG.Hardy
