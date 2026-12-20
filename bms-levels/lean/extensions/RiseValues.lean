import RisePlanRank
/-! Active coordinates for numeric random access. Only the chosen path
is evaluated. The cache contains the anchor and earlier referenced rows. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


abbrev Cache := Nat → Nat → Nat

def readHead (H : Cache) (a d r : Nat) :=
  if r ≤ d then H a r + 1 else 0

def save (H : Cache) (a v d : Nat) : Cache :=
  fun x r => if x = v then readHead H a d r else H x r

def readTail (H : Cache) (T : Tail) (r : Nat) :=
  if T.get r = 0 then 0 else H (T.get r) r + 1

def Spine.value : Spine → Nat → Nat → Nat → Tail → Cache → Nat → Nat → Nat
| .tip d b, _, _, a, T, H, i, r =>
  if i = 1 then readHead H a d r
  else readTail (save H a (a+1) d) (T.push (a+1) b) r
| .more d b S, s, p, a, T, H, i, r =>
  if branch s p b then
    let w := S.width (s+b) b
    if i < w then S.value (s+b) b a (.run a (leftCount s b)) H i r
    else if i = w then readHead H a d r
    else S.value (s+b) b (a+w) (T.push (a+w) b) (save H a (a+w) d) (i-w) r
  else S.value (s+b) b a (T.push a b) H i r

def Plan.value (C : Plan) (i r : Nat) :=
  if i = 1 then 0 else
    C.spine.value C.initial C.initial 1 (.run 1 C.initial) (fun _ _ => 0) (i-1) r

structure Active (P : Table h) (a : Nat) (T : Tail) (H : Cache) : Prop where
  anchor : ∀ r, 0 < r → H a r = P.depth a r
  known : ∀ i r, 0 < i → 0 < r → T.get i ≠ 0 → H (T.get i) r = P.depth (T.get i) r

variable {H : Cache}

namespace Active

theorem run (eq : ∀ r, 0 < r → H a r = P.depth a r) (b : Nat) :
    Active P a (.run a b) H := by
  refine ⟨eq,?_⟩
  intro i r hi hr hp
  rw [Tail.run_get _ _ hi] at hp ⊢
  by_cases f : i ≤ b
  · rw [if_pos f];exact eq _ hr
  rw [if_neg f] at hp;contradiction

theorem pure (w : Active P a T H) (b : Nat) :
    Active P a (.run a b) H := run w.anchor b

theorem stay (w : Active P a T H) (b : Nat) : Active P a (T.push a b) H := by
  refine ⟨w.anchor,?_⟩
  intro i r hi hr hp
  by_cases f : i ≤ b
  · rw [T.front hi f];exact w.anchor r hr
  rw [T.back (by omega : b < i)] at hp ⊢
  exact w.known _ _ (by omega) hr hp

theorem head (w : Active P a T H) (ha : 0 < a) (e : Head P v a d) (hr : 0 < r) :
    readHead H a d r = P.depth v r := by
  unfold readHead
  by_cases f : r ≤ d
  · have eq := e.low hr f
    rw [if_pos f,depth_next (by omega : P.p v r ≠ 0),eq,w.anchor r hr]
  rw [if_neg f,depth_zero (e.high (by omega : d < r))]

theorem next (w : Active P a T H) (ha : 0 < a) (e : Head P v a d) (b : Nat) :
    Active P v (T.push v b) (save H a v d) := by
  apply Active.stay
  refine ⟨?_,?_⟩
  · intro r hr
    rw [save,if_pos rfl,w.head ha e hr]
  intro i r hi hr hp
  by_cases f : T.get i = v
  · rw [f,save,if_pos rfl,w.head ha e hr]
  rw [save,if_neg f,w.known i r hi hr hp]

theorem tail (w : Active P a T H) (hr : 0 < r) (e : P.p i r = T.get r) :
    readTail H T r = P.depth i r := by
  unfold readTail
  by_cases f : T.get r = 0
  · rw [if_pos f,depth_zero (e.trans f)]
  rw [if_neg f,w.known r r hr hr f,depth_next (by omega : P.p i r ≠ 0),e]

end Active
end BM.Table.Rise
