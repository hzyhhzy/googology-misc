import HardyGrains

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}

open Graph Upper.CutNode
namespace SocketCode
variable {p n r : ℕ} {x y : CutNode p}


abbrev Bundle (n : ℕ) := Σ k : Fin (n+1), Tables k.val × (Fin k.val → Domain n)

def Decode (x : LargeCore p) (q : Bundle n) : Prop :=
  ∃ (d : Scheme x.parent q.1.val), x.plan = d.plan ∧ d.table = q.2.1 ∧
    ∀ i, Code (d.atSlot i) (q.2.2 i)

theorem from_scheme {m : ℕ} {d : Scheme x m} {u : Scheme y m}
    (e : d.table = u.table)
    (r : ∀ i, rel (d.atSlot i) (u.atSlot i))
    (s : 4 < d.plan.n) (t : 4 < u.plan.n) :
    LargeCore.relates ⟨x,d.plan,s⟩ ⟨y,u.plan,t⟩ := by
  change d.plan.map.table = u.plan.map.table at e
  exact LargeCore.of_exact_order _ _ id (RegionMap.sameCore e)
    (RegionMap.aligned e none) (fun i => RegionMap.aligned e (some i)) r

theorem bundle_rel {v z : LargeCore p} {q : Bundle n} (h : Decode v q) (k : Decode z q) :
    v.relates z := by
  obtain ⟨x,w,m⟩ := v
  obtain ⟨y,w',m'⟩ := z
  simp only [Decode] at h k
  obtain ⟨d,hd,td,cd⟩ := h
  obtain ⟨u,hu,tu,cu⟩ := k
  change w = d.plan at hd
  change w' = u.plan at hu
  subst w w'
  refine from_scheme (td.trans tu.symm) ?_ m m'
  intro i
  obtain ⟨d',hd',ed'⟩ := cd i
  obtain ⟨u',hu',eu'⟩ := cu i
  exact decode hd' hu' (ed'.trans eu'.symm)

theorem plan_size (x : CutNode p) (d : Plan x) : d.n ≤ x.size := by
  choose g hg using fun i => (d.div.branch i).joined.some
  have t := mass.lift g (fun i j h => by
    have e : d.tag (g i) = i := (hg i).2
    have e' : d.tag (g j) = j := (hg j).2
    exact e.symm.trans ((congrArg d.tag h).trans e')) (u := x.side)
    (fun i => (hg i).1)
  rwa [Fintype.card_fin] at t

theorem bundle (x : LargeCore p) (h : x.parent.size ≤ n) : ∃ q : Bundle n, Decode x q := by
  let d := x.plan.scheme (n := x.plan.n) rfl
  have q : d.plan = x.plan := rfl
  have h' := (plan_size x.parent x.plan).trans h
  choose k hk using fun i => encode (d.atSlot i) (((d.plan.edge i).1.le).trans h)
  exact ⟨⟨⟨_,Nat.lt_succ_of_le h'⟩,d.table,k⟩,d,q.symm,rfl,hk⟩

def bundleKey (x : LargeCore p) (h : x.parent.size ≤ n) := (bundle x h).choose

theorem bundleKey_rel (x y : LargeCore p) (h : x.parent.size ≤ n) (k : y.parent.size ≤ n)
    (e : bundleKey x h = bundleKey y k) : x.relates y := by
  have hx : Decode x (bundleKey x h) := (bundle x h).choose_spec
  rw [e] at hx
  exact bundle_rel hx (bundle y k).choose_spec

end SocketCode
#print axioms SocketCode.bundleKey_rel

end
end SCG.Hardy
