import HardyGM.Posting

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

/-- Prices vary with the individual object, and decrease weakly on
    taking children. The input size and label cost need not be recoverable
    from the number of nodes below the current vertex. -/
structure Flow (U : Layers A) where
  val : A → ℕ
  pos : ∀ x, 0 < val x
  mono : ∀ {x y}, U.edge x y → val y ≤ val x

variable {U : Layers A}
instance : CoeFun (Flow U) (fun _ => A → ℕ) := ⟨Flow.val⟩

namespace Flow
variable (F G L : Flow U)

def unit : Flow U := ⟨fun _ => 1,fun _ => by decide,fun _ => le_rfl⟩
def constant (m : ℕ) (p : 0 < m := by decide) : Flow U :=
  ⟨fun _ => m,fun _ => p,fun _ => le_rfl⟩

def times : Flow U := ⟨fun x => F x*G x,fun x => Nat.mul_pos (F.pos x) (G.pos x),
  fun e => Nat.mul_le_mul (F.mono e) (G.mono e)⟩

@[simp] theorem apply (x : A) : (F.times L) x = F x * L x := rfl

theorem covers (x : A) : L x ≤ (F.times L) x := Nat.le_mul_of_pos_left _ (F.pos _)

theorem assoc : (F.times G).times L = F.times (G.times L) := by
  unfold times
  congr 1
  exact funext (fun _ => Nat.mul_assoc ..)

def base : Flow U :=
  ⟨fun x => 3*U.size x + F x + 10,fun _ => by omega,fun e =>
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (U.drop e).le) (F.mono e)) _⟩

def before : Flow U := ⟨fun x => F.base x ^ U.size x,fun x => Nat.pow_pos (F.base.pos x),
  fun e => (Nat.pow_le_pow_left (F.base.mono e) _).trans
    (Nat.pow_le_pow_right (F.base.pos _) (U.drop e).le)⟩

def after : Flow U := F.base.times F.before

theorem edge (e : U.edge x y) : (F.after.times L) y ≤ (F.before.times L) x := by
  apply Nat.mul_le_mul _ (L.mono e)
  change F.base y * (F.base y)^U.size y ≤ (F.base x)^U.size x
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact (Nat.pow_le_pow_left (F.base.mono e) _).trans
    (Nat.pow_le_pow_right (F.base.pos _) (U.drop e))

theorem room (x : A) : 3*U.size x + (F.times (F.before.times L)) x +
    (F.before.times L) x + 7 ≤ (F.after.times L) x := by
  let v := (F.before.times L) x
  have p : 0 < v := (F.before.times L).pos x
  have b := Nat.le_mul_of_pos_right (3*U.size x) p
  rw [after,assoc]
  change 3*U.size x + F x*v + v+7 ≤ (3*U.size x+F x+10)*v
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem enough (T : Parts D R) (h : ∀ x, T.size x = U.size x)
    (w : ∀ x y, T.part y x → (F.after.times L) y ≤ (F.before.times L) x) :
    Enough T (F.after.times L) (F.times (F.before.times L)) := by
  constructor
  · intro x
    have l := F.room L x
    rw [h]
    omega
  intro x y e
  have l := F.room L x
  have a := w x y e
  omega

end Flow

#print axioms Flow.edge
#print axioms Flow.enough

end
end SCG.Hardy
