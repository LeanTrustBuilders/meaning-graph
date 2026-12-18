import MeaningGraph

/-!
# The meaning hash, and the graph it is computed with

Checked on declarations of this file. Two versions of a small library are written side by side,
in namespaces `V1` and `V2`: the meaning hash does not depend on names, so what a change does to it
can be read by comparing the two. Not a `module`, like the other tests.

Run with `lake build MeaningGraphTest`.
-/

open Lean Meta MeaningGraph MeaningGraph.Hash

namespace MeaningGraph.TestHash

/-- The walk over `names`, under the suite's rule. -/
def walk (names : Array Name) : MetaM Walk := do
  (Walk.new (← getEnv)).visit names

/-- The meaning hash of each of `names`, from one walk. -/
def meanings (names : Array Name) : MetaM (Array UInt64) := do
  let w ← walk names
  return names.map fun n => (w.meaning? n).getD 0

/-- The content hash of each of `names`, from one walk that keeps proofs. -/
def contents (names : Array Name) : MetaM (Array UInt64) := do
  let w ← (Walk.new (← getEnv) (keepProofs := true)).visit names
  return names.map fun n => (w.content? n).getD 0

/-- Whether `a` and `b` have the same meaning hash. -/
def same (a b : Name) : MetaM Bool := do
  let hs ← meanings #[a, b]
  return hs[0]! == hs[1]!

/-- The declarations `n`'s content reaches, looking through helpers: under the walk that erases
proofs, or, with `keepProofs`, the one that keeps them. -/
def targets (n : Name) (statement := false) (keepProofs := false) : MetaM (Array Name) := do
  let w ← (Walk.new (← getEnv) (keepProofs := keepProofs)).visit #[n]
  let some b := w.blocks.get? (blockHead w.env n) | return #[]
  return (w.targets (if statement then b.statementMentions else b.mentions)).1

/-! ## What the hash leaves out -/

def PosNat := { n : Nat // 0 < n }
def one₁ : PosNat := ⟨1, Nat.one_pos⟩
def one₂ : PosNat := ⟨1, by decide⟩
def two : PosNat := ⟨2, by decide⟩

theorem addZero₁ {a : Nat} : a + 0 = a := rfl
theorem addZero₂ (b : Nat) : b + 0 = b := by simp

-- Proofs, binder names and binder kinds are not meaning; the value is.
/-- info: (true, false, true) -/
#guard_msgs in
#eval show MetaM _ from do
  return (← same ``one₁ ``one₂, ← same ``one₁ ``two, ← same ``addZero₁ ``addZero₂)

-- A proof inside a statement is erased: what it mentions is not a dependency. (The ascription to
-- `PosNat` is not in the elaborated statement, `Subtype` is.)
theorem valOne : (⟨1, Nat.one_pos⟩ : PosNat).val = 1 := rfl

/-- info: (false, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let ts ← targets ``valOne
  return (ts.contains ``Nat.one_pos, ts.contains ``Subtype)

-- An instance of a `Prop` class is a proof: an argument it fills is erased.
class Good (n : Nat) : Prop where
  pos : 0 < n
instance : Good 1 := ⟨by decide⟩
def needsGood (n : Nat) [Good n] : Nat := n
def usesGood : Nat := needsGood 1

/-- info: (true, false) -/
#guard_msgs in
#eval show MetaM _ from do
  let ts ← targets ``usesGood
  return (ts.contains ``needsGood, ts.contains ``instGoodOfNatNat)

/-! ## Declarations and helpers -/

private def secret : Nat := 3
def revealsSecret : Nat := secret + 1

def byCases : Nat → Nat
  | 0 => 1
  | n + 1 => n

-- A private declaration is a declaration; a matcher is a helper, looked through.
/-- info: (true, true, false, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let env ← getEnv
  let secretName := (env.constants.map₂.toList.find? fun (n, _) =>
    privateToUserName n == `MeaningGraph.TestHash.secret).map (·.1) |>.getD .anonymous
  let ts ← targets ``revealsSecret
  let bs ← targets ``byCases
  return (isDeclaration env secretName (env.find? secretName).get!, ts.contains secretName,
    bs.any (·.toString.endsWith "match_1"), bs.all fun t => (env.find? t).any (isDeclaration env t ·))

-- A constructor is a reference to its inductive type.
def mkPos : PosNat := Subtype.mk 3 (by decide)

/-- info: true -/
#guard_msgs in
#eval show MetaM _ from do return (← targets ``mkPos).contains ``Subtype

/-! ## A change changes exactly what rests on it

Version 2 changes `base`. What mentions it, directly or not, changes meaning hash; nothing else
does. Version 3 changes only proofs, and a binder name. -/

namespace V1
def base (n : Nat) : Nat := n + 1
def uses (n : Nat) : Nat := base n * 2
theorem aboutUses : uses 0 = 2 := rfl
def other (n : Nat) : Nat := n * 3
theorem aboutOther : other 1 = 3 := rfl
structure S where
  x : Nat
  h : base x > 0
def mkS : S := ⟨0, by decide⟩
def pair : Nat × Nat := (other 1, 2)
end V1

namespace V2
def base (n : Nat) : Nat := 1 + n
def uses (n : Nat) : Nat := base n * 2
theorem aboutUses : uses 0 = 2 := rfl
def other (n : Nat) : Nat := n * 3
theorem aboutOther : other 1 = 3 := rfl
structure S where
  x : Nat
  h : base x > 0
def mkS : S := ⟨0, by decide⟩
def pair : Nat × Nat := (other 1, 2)
end V2

namespace V3
def base (m : Nat) : Nat := m + 1
def uses (n : Nat) : Nat := base n * 2
theorem aboutUses : uses 0 = 2 := by decide
def other (n : Nat) : Nat := n * 3
theorem aboutOther : other 1 = 3 := by simp [other]
structure S where
  x : Nat
  h : base x > 0
def mkS : S := ⟨0, Nat.succ_pos 0⟩
def pair : Nat × Nat := (other 1, 2)
end V3

def library : List String := ["base", "uses", "aboutUses", "other", "aboutOther", "S", "S.mk", "mkS", "pair"]

/-- The declarations of `decls` whose meaning hash (or other hash, `hashes`) differs between
versions `a` and `b`. -/
def changed (a b : Name) (hashes : Array Name → MetaM (Array UInt64) := meanings)
    (decls : List String := library) : MetaM (List String) := do
  let names (v : Name) := decls.toArray.map fun s => v ++ s.toName
  let ha ← hashes (names a)
  let hb ← hashes (names b)
  return (decls.zip (ha.zip hb).toList).filterMap fun (s, x, y) => if x != y then some s else none

/-- info: ["base", "uses", "aboutUses", "S", "S.mk", "mkS"] -/
#guard_msgs in
#eval changed `MeaningGraph.TestHash.V1 `MeaningGraph.TestHash.V2

/-- info: [] -/
#guard_msgs in
#eval changed `MeaningGraph.TestHash.V1 `MeaningGraph.TestHash.V3

/-- What rests on `target`, by a graph: the declarations of `decls`, in version `v`, whose closure
reaches it, along the edges of the walk that erases proofs (the `meaning` graph) or, with
`keepProofs`, of the one that keeps them (the `term` graph). -/
def restsOn (v : Name) (target : String) (decls : List String := library) (keepProofs := false) :
    MetaM (List String) := do
  let mut out := []
  for s in decls do
    let mut seen : Std.HashSet Name := {}
    let mut todo := #[v ++ s.toName]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      for t in ← targets n (keepProofs := keepProofs) do
        if !seen.contains t then
          seen := seen.insert t
          todo := todo.push t
    if s == target || seen.contains (v ++ target.toName) then out := out ++ [s]
  return out

-- The same list: the graph and the hash agree. (`S.mk` is not a declaration; it rests on `base`
-- through `S`.)
/-- info: ["base", "uses", "aboutUses", "S", "S.mk", "mkS"] -/
#guard_msgs in
#eval restsOn `MeaningGraph.TestHash.V1 "base"

/-! ## The local hash -/

/-- The local hash of `n`. -/
def localOf (n : Name) : MetaM UInt64 := do
  let w ← walk #[n]
  return (w.localHash n).1

-- References to other declarations are by name: `V1.uses` and `V2.uses` have the same text, but
-- refer to different names, so differ; `V1.other`'s and `V2.other`'s are the same.
/-- info: (false, true) -/
#guard_msgs in
#eval show MetaM _ from do
  return ((← localOf ``V1.uses) == (← localOf ``V2.uses),
    (← localOf ``V1.other) == (← localOf ``V2.other))

-- It changes with the declaration's own content, whatever its dependencies' content.
/-- info: (true, false) -/
#guard_msgs in
#eval show MetaM _ from do
  let w ← walk #[``V1.uses, ``V2.uses]
  -- Pretend `V1.base` had `V2.base`'s content: `V1.uses`' local hash does not move, its meaning
  -- hash would.
  let w' := { w with blocks := w.blocks.insert ``V1.base (w.blocks.get! ``V2.base) }
  return ((w.localHash ``V1.uses).1 == (w'.localHash ``V1.uses).1,
    (w.meaning? ``V1.uses) == (w.meaning? ``V2.uses))

/-! ## The content hash

A walk that keeps proofs hashes them too: its hash moves when a proof changes, which the meaning hash
never does. It leaves names out as the meaning hash does. -/

-- A proof is content; a binder name, and the declaration's own name, are not.
/-- info: (false, true, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let hs ← contents #[``one₁, ``one₂, ``V1.base, ``V3.base, ``V1.other, ``V2.other]
  return (hs[0]! == hs[1]!, hs[2]! == hs[3]!, hs[4]! == hs[5]!)

-- What changes meaning changes content.
/-- info: ["base", "uses", "aboutUses", "S", "S.mk", "mkS"] -/
#guard_msgs in
#eval changed `MeaningGraph.TestHash.V1 `MeaningGraph.TestHash.V2 contents

-- Version 3 changes only proofs, which the meaning hash did not see: the content hash sees each.
/-- info: ["aboutUses", "aboutOther", "mkS"] -/
#guard_msgs in
#eval changed `MeaningGraph.TestHash.V1 `MeaningGraph.TestHash.V3 contents

-- The walk that keeps proofs reaches what only proofs mention.
/-- info: (false, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let w ← walk #[``one₁]
  let wc ← (Walk.new (← getEnv) (keepProofs := true)).visit #[``one₁]
  return (w.blocks.contains ``Nat.one_pos, wc.blocks.contains ``Nat.one_pos)

/-! ## The content hash follows the `term` graph

`W2` changes only the proof of `pos`, which `threePos` uses, which `three` uses inside its value.
(Through a theorem of its own: Lean shares an auxiliary proof between declarations with the same
statement, so a proof written inside `three` would be `W1`'s in both versions.) -/

namespace W1
theorem pos (n : Nat) : 0 < n + 1 := Nat.succ_pos n
theorem threePos : 0 < 3 := pos 2
def three : PosNat := ⟨3, threePos⟩
def four : Nat := 4
end W1

namespace W2
theorem pos (n : Nat) : 0 < n + 1 := by omega
theorem threePos : 0 < 3 := pos 2
def three : PosNat := ⟨3, threePos⟩
def four : Nat := 4
end W2

def small : List String := ["pos", "threePos", "three", "four"]

-- `threePos` is what `three` rests on along `term`, not along `meaning`, where its proof is erased.
/-- info: (false, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let (deps, _) ← (Context.of (← getEnv) `MeaningGraph.TestHash).depsOf #[``W1.three]
  let d := deps[0]!.2
  return (d.meaning.contains ``W1.threePos, d.term.contains ``W1.threePos)

-- No meaning hash moves; the content hashes that move are those of what rests on `pos` along `term`.
/-- info: ([], ["pos", "threePos", "three"], ["pos", "threePos", "three"]) -/
#guard_msgs in
#eval show MetaM _ from do
  return (← changed `MeaningGraph.TestHash.W1 `MeaningGraph.TestHash.W2 meanings small,
    ← changed `MeaningGraph.TestHash.W1 `MeaningGraph.TestHash.W2 contents small,
    ← restsOn `MeaningGraph.TestHash.W1 "pos" small (keepProofs := true))

/-! ## Tactic defaults

`autoParam T tac`, which elaboration fills by running `tac`, is `T`: the tactic is not meaning. `D2`
changes every tactic of `D1`; `D3` has none. A tactic that fills a data argument is recorded in the
defaults hash, one that fills a proof is not. -/

namespace D1
def withDefault (n : Nat := by exact 3) : Nat := n + 1
def withProof (n : Nat) (_h : 0 < n := by decide) : Nat := n
structure Pt where
  x : Nat
  pos : 0 < x + 1 := by omega
end D1

namespace D2
def withDefault (n : Nat := by exact 4) : Nat := n + 1
def withProof (n : Nat) (_h : 0 < n := by omega) : Nat := n
structure Pt where
  x : Nat
  pos : 0 < x + 1 := by simp
end D2

namespace D3
def withDefault (n : Nat) : Nat := n + 1
def withProof (n : Nat) (_h : 0 < n) : Nat := n
structure Pt where
  x : Nat
  pos : 0 < x + 1
end D3

def withDefaults : List String := ["withDefault", "withProof", "Pt"]

/-- The local hash of each of `names`, from one walk. -/
def locals (names : Array Name) : MetaM (Array UInt64) := do
  let w ← walk names
  return names.map fun n => (w.localHash n).1

/-- The defaults hash of each of `names`, from one walk. -/
def defaultsOf (names : Array Name) : MetaM (Array UInt64) := do
  let w ← walk names
  return names.map fun n => (w.defaults? n).getD 0

-- Neither the meaning nor the local hash sees a tactic, or whether there is one.
/-- info: ([], [], [], []) -/
#guard_msgs in
#eval show MetaM _ from do
  let (d1, d2, d3) := (`MeaningGraph.TestHash.D1, `MeaningGraph.TestHash.D2, `MeaningGraph.TestHash.D3)
  return (← changed d1 d2 meanings withDefaults, ← changed d1 d3 meanings withDefaults,
    ← changed d1 d2 locals withDefaults, ← changed d1 d3 locals withDefaults)

-- The defaults hash sees the tactic that fills a data argument; the content hash sees every tactic.
/-- info: (["withDefault"], ["withDefault"], ["withDefault", "withProof", "Pt"]) -/
#guard_msgs in
#eval show MetaM _ from do
  let (d1, d2, d3) := (`MeaningGraph.TestHash.D1, `MeaningGraph.TestHash.D2, `MeaningGraph.TestHash.D3)
  return (← changed d1 d2 defaultsOf withDefaults, ← changed d1 d3 defaultsOf withDefaults,
    ← changed d1 d2 contents withDefaults)

-- What the tactics mention is no dependency: not `autoParam`, and not the `Syntax` they are.
/-- info: (false, false, false) -/
#guard_msgs in
#eval show MetaM _ from do
  let w ← walk #[``D1.withDefault, ``D1.Pt]
  return ((← targets ``D1.Pt).contains ``autoParam, w.blocks.contains ``autoParam,
    w.blocks.contains ``Lean.Syntax)

/-! ## Linear in the distinct subterms

An expression can share subterms so much that it is a tree of 10⁸ nodes on a few hundred (Tau Ceti's
F4 root system). Here, `Nat.add x x` nested 64 times on one shared `x`: 2⁶⁴ nodes as a tree, 65 as
a graph. Erasing and hashing it only finish if both are memoised. -/

/-- `Nat.add x x`, nested `n` times on one shared `x`. -/
def doubling : Nat → Expr
  | 0 => mkConst ``Nat.zero
  | n + 1 => let x := doubling n; mkApp2 (mkConst ``Nat.add) x x

/-- info: (true, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let e := doubling 64
  let h : UInt64 := Id.run ((hashExpr [] (fun _ => 7) e).run' {})
  let e' ← (erase e).run' {}
  return (h != 0, e' == e)

/-! ## Private names with macro scopes

The private candidate of a private name with macro scopes is in its module, with the macro scopes
of `p`: `privatePrefix?` is the prefix `_private.M.0` alone, so `++` never meets two names with
macro scopes, which panics. -/

/-- `_private.M.0.<s>`, a private name of module `M`. -/
def privateName (s : String) : Name := .mkStr (.mkNum `_private.M 0) s

#guard privateCandidate? (privateName "foo") `bar == some (privateName "bar")
#guard privateCandidate? (addMacroScope `M (privateName "foo") 3) (addMacroScope `M `bar 4) ==
  some (addMacroScope `M (privateName "bar") 4)
#guard privateCandidate? `foo `bar == none

/-! ## Restoring a root's old hash

`V2.base` was rewritten. Given `V1.base`'s hash, everything resting on it in version 2 has its
version 1 hash again, `S` and `mkS` included; and each rests on `base` alone. -/

/-- info: (true, true, #[`V2.base], #[]) -/
#guard_msgs in
#eval show MetaM _ from do
  let names := #[`uses, `aboutUses, `S, `mkS, `other, `pair]
  let v1 ← meanings (names.map (`MeaningGraph.TestHash.V1 ++ ·))
  let w ← (Walk.new (← getEnv)).restore #[(``V2.base, (← meanings #[``V1.base])[0]!)]
    |>.visit (names.map (`MeaningGraph.TestHash.V2 ++ ·))
  let v2 := names.map fun n => (w.meaning? (`MeaningGraph.TestHash.V2 ++ n)).getD 0
  let r := w.reaching ((∅ : Std.HashSet Name).insert ``V2.base) #[``V2.uses, ``V2.other]
  let short (n : Name) := n.replacePrefix `MeaningGraph.TestHash .anonymous
  return (v1 == v2, (← meanings #[``V2.uses]) != #[v1[0]!], (r.getD ``V2.uses #[]).map short,
    (r.getD ``V2.other #[]).map short)

/-! ## Restoring a structure's old hash

`W2.T` repackages `W1.T`'s `Prop` field in a class, its data field unchanged. Given `W1.T`'s hash,
what rests on `W2.T` has its version 1 hash again through its constructor (`one`), its projection
(`get`) and its type (`get_one`), and each rests on `W2.T`. A match on it (`isOne`) binds the
`Prop` field with its type, in its matcher's type: its hash stays version 2's. -/

namespace W1
structure T where
  x : Nat
  pos : 0 < x
def one : T := ⟨1, Nat.one_pos⟩
def get (t : T) : Nat := t.x
def isOne : T → Bool
  | ⟨x, _⟩ => x == 1
theorem get_one : ∀ t : T, t = one → get t = 1 := by intro t h; subst h; rfl
end W1

namespace W2
class Pos (x : Nat) : Prop where
  pos : 0 < x
structure T where
  x : Nat
  pos : Pos x
def one : T := ⟨1, ⟨Nat.one_pos⟩⟩
def get (t : T) : Nat := t.x
def isOne : T → Bool
  | ⟨x, _⟩ => x == 1
theorem get_one : ∀ t : T, t = one → get t = 1 := by intro t h; subst h; rfl
end W2

/-- info: (#[true, true, false, true], true, #[`W2.T], #[`W2.T], #[`W2.T], #[`W2.T]) -/
#guard_msgs in
#eval show MetaM _ from do
  let names := #[`one, `get, `isOne, `get_one]
  let v1 ← meanings (names.map (`MeaningGraph.TestHash.W1 ++ ·))
  let w ← (Walk.new (← getEnv)).restore #[(``W2.T, (← meanings #[``W1.T])[0]!)]
    |>.visit (names.map (`MeaningGraph.TestHash.W2 ++ ·))
  let v2 := names.map fun n => (w.meaning? (`MeaningGraph.TestHash.W2 ++ n)).getD 0
  let r := w.reaching ((∅ : Std.HashSet Name).insert ``W2.T) (names.map (`MeaningGraph.TestHash.W2 ++ ·))
  let short (n : Name) := n.replacePrefix `MeaningGraph.TestHash .anonymous
  return ((v1.zip v2).map fun (a, b) => a == b, (← meanings #[``W2.one]) != #[v1[0]!],
    (r.getD ``W2.one #[]).map short, (r.getD ``W2.get #[]).map short, (r.getD ``W2.isOne #[]).map short,
    (r.getD ``W2.get_one #[]).map short)

/-! ## The property hash

`P2.big` computes what `P1.big` does in another way. Its characterization `big_iff` has the same
property hash in both versions, though `big` and `big_iff` have other meaning hashes. The property of
`big_iff'` in version 2 is another one. No property hash for a characterization that mentions the
definition on both sides (`self`), nor for one whose property rests on it through another declaration
(`around`), though each is proved. -/

namespace P1
def big (n : Nat) : Nat := n + 10
theorem big_iff (n m : Nat) : m = big n ↔ m = n + 10 := Iff.rfl
theorem big_iff' (n m : Nat) : m = big n ↔ m = n + 10 := Iff.rfl
end P1

namespace P2
def big : Nat → Nat
  | 0 => 10
  | n + 1 => big n + 1
theorem big_eq (n : Nat) : big n = n + 10 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [big, ih]
theorem big_iff (n m : Nat) : m = big n ↔ m = n + 10 := by rw [big_eq]
theorem big_iff' (n m : Nat) : m = big n ↔ m = 10 + n := by rw [big_eq, Nat.add_comm]
def bigger (n : Nat) : Nat := big n + 1
theorem self (n m : Nat) : m = big n ↔ m = big n := Iff.rfl
theorem around (n m : Nat) : m = big n ↔ m + 1 = bigger n := by simp [bigger]
end P2

/-- info: (true, true, true, true, #[none, none, none]) -/
#guard_msgs in
#eval show MetaM _ from do
  let w ← (Walk.new (← getEnv)).visit #[``P1.big_iff, ``P1.big_iff', ``P2.big_iff, ``P2.big_iff', ``P2.self, ``P2.around]
  let p1 := w.propertyHash? ``P1.big_iff ``P1.big
  let p2 := w.propertyHash? ``P2.big_iff ``P2.big
  return (p1.isSome && p1 == p2, w.meaning? ``P1.big != w.meaning? ``P2.big, w.meaning? ``P1.big_iff != w.meaning? ``P2.big_iff,
    (w.propertyHash? ``P2.big_iff' ``P2.big).isSome && p2 != w.propertyHash? ``P2.big_iff' ``P2.big,
    #[w.propertyHash? ``P2.self ``P2.big, w.propertyHash? ``P2.around ``P2.big, w.propertyHash? ``P2.big_iff ``P2.bigger])

/-! In a restored walk, the property is hashed with the old hashes: `Q2.twice` rests on `Q2.one`,
rewritten; with `Q1.one`'s hash, its property hash is version 1's. A constant restored rests on
nothing: the property of `Q2.twice'` mentions `Q2.thrice`, which rests on `Q2.twice'`, and has a hash
once `Q2.thrice` is restored, its two versions proved equal by other means. -/

namespace Q1
def one : Nat := 1
def twice (n : Nat) : Nat := n + n + one
theorem twice_iff (n m : Nat) : m = twice n ↔ m = n + n + one := Iff.rfl
end Q1

namespace Q2
def one : Nat := Nat.succ 0
def twice (n : Nat) : Nat := one + 2 * n
theorem twice_iff (n m : Nat) : m = twice n ↔ m = n + n + one := by simp only [twice]; omega
def twice' (n : Nat) : Nat := n + n
def thrice (n : Nat) : Nat := twice' n + n
theorem twice'_iff (n m : Nat) : m = twice' n ↔ m + n = thrice n := by simp only [twice', thrice]; omega
end Q2

/-- info: (true, true, none, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let names := #[``Q1.twice_iff, ``Q2.twice_iff, ``Q2.twice'_iff]
  let w ← (Walk.new (← getEnv)).visit names
  let r ← ((Walk.new (← getEnv)).restore #[(``Q2.one, (w.meaning? ``Q1.one).getD 0), (``Q2.thrice, 7)]).visit names
  let old := w.propertyHash? ``Q1.twice_iff ``Q1.twice
  return (old.isSome && old != w.propertyHash? ``Q2.twice_iff ``Q2.twice, old == r.propertyHash? ``Q2.twice_iff ``Q2.twice,
    w.propertyHash? ``Q2.twice'_iff ``Q2.twice', (r.propertyHash? ``Q2.twice'_iff ``Q2.twice').isSome)

/-! ## Literals

A byte array literal `b"…"` is hashed by its bytes, as a string literal is by its characters. -/

def bytesAB : ByteArray := b"ab"
def bytesAB' : ByteArray := b"ab"
def bytesAC : ByteArray := b"ac"

/-- info: (true, false) -/
#guard_msgs in
#eval show MetaM _ from do
  let hs ← meanings #[``bytesAB, ``bytesAB', ``bytesAC]
  return (hs[0]! == hs[1]!, hs[0]! == hs[2]!)

end MeaningGraph.TestHash
