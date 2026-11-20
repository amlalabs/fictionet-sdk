import SshChannelCapacity

/-! # Check 5 for the SSH engine: counted primitives and algorithm negotiation

Check 5 asks that every step costs a bounded amount of work per input byte
or per event. Each engine function has a counted form `fooW` returning the
engine's own result with its work, and `*_work` theorems bound the work.

Two kinds of counted form:
* Iterations (`find?`, `any`, `filter`, byte comparison, `erase`, the plan
  fold, duplicate removal, the first-free number search, key extension,
  algorithm matching) are mirrored by recursion; `*_value` theorems prove
  the mirror computes the engine's value, so its count is a count of the
  engine's own iterations.
* A transition that branches without iterating returns the engine's own
  function as its result (`*_value` is `rfl`) and is charged every counted
  walk any of its branches performs, on the same arguments, plus a constant
  for its record updates, appends and scalar tests, read off the
  definition: an over-approximation of the branch taken.

The unit model, stated once for the whole `SshWork` library:
* A list walk costs one per cell visited plus one, and the counted
  predicate's own work on each cell visited (`findW`, `anyW`, `filterW`).
  A `map` over a list costs one per cell plus one.
* Comparing two byte strings walks their common prefix: at most the shorter
  length plus one (`bytesEqW`). Byte strings carry their length; taking or
  dropping a prefix is one operation (a slice, as the owned ranges below the
  engine are).
* Appending `k` items to a queue costs `k` (queues keep their tail).
  Queues and lists carry their length.
* A lookup or update of a function table (`requestsIn`, `requestsOut`,
  `accounts`) is one operation.
* A call to an external service is one operation: `Crypto` (SHA-1,
  signing, verification, cookies, exponents and the two DH modular
  exponentiations of RFC 4253 section 8), `Codec`, and the configured
  policies and account storage (`plans`, `normalizeUser`, `authorize*`,
  `portAvailable`, `listenerMatches`, ...). Their internal cost belongs to
  those services. What they return and the engine then walks is counted.
* `Message.number` reads the message's tag: one operation.
* Matching a name against the fixed names of an RFC table (`dhGroupOf`,
  `Ssh.signingKeyAlgs`) is counted byte by byte like any comparison.

This is a specification traversal measure: unit-cost record operations
and arithmetic, not machine instructions or bit complexity. Decoding a
payload into a `Message` is the codec's work and is not counted here; the
packet collector's per-byte work is `SshPacketFraming.framing_work`. -/

set_option autoImplicit false

namespace SshSpec.Counted

open Ssh SshSpec

/-! ## Walks -/

/-- Visiting every cell of `l` with per-cell cost `cost`: one per cell, the
cells' costs, and one. -/
def walk {α : Type} (cost : α → Nat) (l : List α) : Nat := (l.map cost).sum + l.length + 1

/-- Counted `List.find?` with a counted predicate. -/
def findW {α : Type} (p : α → Bool × Nat) : List α → Option α × Nat
  | [] => (none, 1)
  | x :: xs =>
    if (p x).1 then (some x, (p x).2 + 2)
    else ((findW p xs).1, (p x).2 + 1 + (findW p xs).2)

theorem findW_value {α : Type} (p : α → Bool × Nat) (l : List α) :
    (findW p l).1 = l.find? (fun x => (p x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [findW, List.find?_cons]
    cases h : (p x).1 <;> simp [ih]

theorem findW_work {α : Type} (p : α → Bool × Nat) (l : List α) :
    (findW p l).2 ≤ walk (fun x => (p x).2) l := by
  induction l with
  | nil => simp [findW, walk]
  | cons x xs ih =>
    simp only [walk, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    simp only [findW]
    split <;> omega

/-- Counted `List.any` with a counted predicate. -/
def anyW {α : Type} (p : α → Bool × Nat) : List α → Bool × Nat
  | [] => (false, 1)
  | x :: xs =>
    if (p x).1 then (true, (p x).2 + 2)
    else ((anyW p xs).1, (p x).2 + 1 + (anyW p xs).2)

theorem anyW_value {α : Type} (p : α → Bool × Nat) (l : List α) :
    (anyW p l).1 = l.any (fun x => (p x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [anyW, List.any_cons]
    cases h : (p x).1 <;> simp [ih]

theorem anyW_work {α : Type} (p : α → Bool × Nat) (l : List α) :
    (anyW p l).2 ≤ walk (fun x => (p x).2) l := by
  induction l with
  | nil => simp [anyW, walk]
  | cons x xs ih =>
    simp only [walk, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    simp only [anyW]
    split <;> omega

/-- Counted `List.filter` with a counted predicate. -/
def filterW {α : Type} (p : α → Bool × Nat) : List α → List α × Nat
  | [] => ([], 1)
  | x :: xs =>
    if (p x).1 then (x :: (filterW p xs).1, (p x).2 + 1 + (filterW p xs).2)
    else ((filterW p xs).1, (p x).2 + 1 + (filterW p xs).2)

theorem filterW_value {α : Type} (p : α → Bool × Nat) (l : List α) :
    (filterW p l).1 = l.filter (fun x => (p x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterW, List.filter_cons]
    cases h : (p x).1 <;> simp [ih]

theorem filterW_work {α : Type} (p : α → Bool × Nat) (l : List α) :
    (filterW p l).2 = walk (fun x => (p x).2) l := by
  induction l with
  | nil => simp [filterW, walk]
  | cons x xs ih =>
    simp only [walk, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    simp only [filterW]
    split <;> omega

/-- A walk whose cells each cost at most `k`. -/
theorem walk_le {α : Type} (cost : α → Nat) (l : List α) (k : Nat) (each : ∀ x ∈ l, cost x ≤ k) :
    walk cost l ≤ (k + 1) * l.length + 1 := by
  induction l with
  | nil => simp [walk]
  | cons x xs ih =>
    have hx := each x (List.mem_cons_self ..)
    have rest := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp only [walk, List.map_cons, List.sum_cons, List.length_cons] at rest ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem walk_mono {α : Type} (cost cost' : α → Nat) (l : List α)
    (each : ∀ x ∈ l, cost x ≤ cost' x) : walk cost l ≤ walk cost' l := by
  induction l with
  | nil => simp [walk]
  | cons x xs ih =>
    have hx := each x (List.mem_cons_self ..)
    have rest := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp only [walk, List.map_cons, List.sum_cons, List.length_cons] at rest ⊢
    omega

/-! ## Byte strings -/

/-- Counted equality of byte strings: the common prefix and one more. -/
def bytesEqW : Bytes → Bytes → Bool × Nat
  | [], [] => (true, 1)
  | x :: xs, y :: ys =>
    if x = y then ((bytesEqW xs ys).1, (bytesEqW xs ys).2 + 1) else (false, 1)
  | _, _ => (false, 1)

theorem bytesEqW_value (a b : Bytes) : (bytesEqW a b).1 = decide (a = b) := by
  induction a generalizing b with
  | nil => cases b <;> simp [bytesEqW]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesEqW]
    | cons y ys =>
      simp only [bytesEqW, List.cons.injEq]
      split <;> simp_all

theorem bytesEqW_work (a b : Bytes) : (bytesEqW a b).2 ≤ min a.length b.length + 1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [bytesEqW]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesEqW]
    | cons y ys =>
      have := ih ys
      simp only [bytesEqW, List.length_cons]
      split <;> omega

theorem bytesEqW_le (a b : Bytes) : (bytesEqW a b).2 ≤ a.length + 1 :=
  (bytesEqW_work a b).trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1)

theorem bytesEqW_le_right (a b : Bytes) : (bytesEqW a b).2 ≤ b.length + 1 :=
  (bytesEqW_work a b).trans (Nat.add_le_add_right (Nat.min_le_right _ _) 1)

/-- Counted membership of a byte string in a list of byte strings. -/
def memW (a : Bytes) (l : List Bytes) : Bool × Nat := anyW (fun x => bytesEqW x a) l

theorem memW_value (a : Bytes) (l : List Bytes) : (memW a l).1 = decide (a ∈ l) := by
  rw [memW, anyW_value]
  simp only [bytesEqW_value]
  by_cases m : a ∈ l
  · simp only [m, decide_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨a, m, rfl⟩
  · simp only [m, decide_false, List.any_eq_false, decide_eq_true_eq]
    intro x mem same
    exact m (same ▸ mem)

theorem memW_contains (a : Bytes) (l : List Bytes) : (memW a l).1 = l.contains a := by
  rw [memW_value]
  simp

theorem memW_work (a : Bytes) (l : List Bytes) : (memW a l).2 ≤ (a.length + 2) * l.length + 1 :=
  (anyW_work _ l).trans (walk_le _ l (a.length + 1) (fun x _ => bytesEqW_le_right x a))

/-! ## Name-lists (RFC 4251 section 5) -/

/-- The bytes of a name-list's names plus one per name: what walking it
reads. Its encoding is at least this long (`names_le_encoding`). -/
def names (l : List Bytes) : Nat := (l.map (fun a => a.length + 1)).sum

theorem sum_le_mul {α : Type} (l : List α) (f g : α → Nat) (k : Nat)
    (each : ∀ x ∈ l, f x ≤ k * g x) : (l.map f).sum ≤ k * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := each x (List.mem_cons_self ..)
    have rest := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem sum_map_mul {α : Type} (l : List α) (k : Nat) (f : α → Nat) :
    (l.map (fun a => k * f a)).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_succ {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun a => f a + 1)).sum = (l.map f).sum + l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem names_filter_le (p : Bytes → Bool) (l : List Bytes) : names (l.filter p) ≤ names l := by
  induction l with
  | nil => simp [names]
  | cons x xs ih =>
    simp only [names, List.filter_cons] at ih ⊢
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem length_le_names (l : List Bytes) : l.length ≤ names l := by
  induction l with
  | nil => simp [names]
  | cons x xs ih => simp only [names, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- RFC 4253 section 7.1: the first client name the server also lists. -/
def firstCommonW (client server : List Bytes) : Option Bytes × Nat :=
  findW (fun a => memW a server) client

theorem firstCommonW_value (client server : List Bytes) :
    (firstCommonW client server).1 = firstCommon client server := by
  rw [firstCommonW, findW_value]
  simp only [firstCommon, Ssh.chooseFirst, memW_contains]

/-- Matching is one walk of the client list, each name compared with every
server name: linear in the client's name-list for a fixed server list. -/
theorem firstCommonW_work (client server : List Bytes) :
    (firstCommonW client server).2 ≤ 2 * (server.length + 3) * names client + 1 := by
  have walked := findW_work (fun a => memW a server) client
  have each : ∀ a ∈ client, (memW a server).2 + 1 ≤ 2 * (server.length + 3) * (a.length + 1) := by
    intro a _
    have := memW_work a server
    grind
  have summed := sum_le_mul client (fun a => (memW a server).2 + 1) (fun a => a.length + 1)
    (2 * (server.length + 3)) each
  rw [sum_map_succ] at summed
  have shape : (firstCommonW client server).2 = (findW (fun a => memW a server) client).2 := rfl
  unfold walk at walked
  unfold names
  omega

/-- Counted `(dhGroupOf a).isSome`: comparisons with the names of RFC 4253
sections 8.1 and 8.2 and RFC 9142 section 3.2.2. -/
def dhGroupW (a : Bytes) : Bool × Nat :=
  let one := bytesEqW a (nm "diffie-hellman-group1-sha1")
  let fourteen := bytesEqW a (nm "diffie-hellman-group14-sha1")
  let wide := bytesEqW a (nm "diffie-hellman-group14-sha256")
  ((one.1 || fourteen.1 || wide.1), one.2 + fourteen.2 + wide.2)

theorem dhGroupW_value (a : Bytes) : (dhGroupW a).1 = (Ssh.dhGroupOf a).isSome := by
  simp only [dhGroupW, bytesEqW_value, Ssh.dhGroupOf]
  by_cases h1 : a = nm "diffie-hellman-group1-sha1"
  · rw [decide_eq_true h1, ite_eq_left h1]; rfl
  · rw [decide_eq_false h1, ite_eq_right h1]
    by_cases h14 : a = nm "diffie-hellman-group14-sha1"
    · rw [decide_eq_true h14, ite_eq_left h14]; rfl
    · rw [decide_eq_false h14, ite_eq_right h14]
      by_cases h256 : a = nm "diffie-hellman-group14-sha256"
      · rw [decide_eq_true h256, ite_eq_left h256]; rfl
      · rw [decide_eq_false h256, ite_eq_right h256]; rfl

theorem dhGroupW_work (a : Bytes) : (dhGroupW a).2 ≤ 3 * (a.length + 1) := by
  have := bytesEqW_le a (nm "diffie-hellman-group1-sha1")
  have := bytesEqW_le a (nm "diffie-hellman-group14-sha1")
  have := bytesEqW_le a (nm "diffie-hellman-group14-sha256")
  simp only [dhGroupW]
  omega

theorem signingKeyAlgs_length : Ssh.signingKeyAlgs.length = 7 := rfl

/-! ## Algorithm negotiation (RFC 4253 section 7.1) -/

/-- The server-side list widths the client's names are matched against. -/
def offerWidth (k : KexInit) : Nat :=
  k.kexAlgs.length + k.hostKeyAlgs.length + k.encC2S.length + k.encS2C.length +
    k.macC2S.length + k.macS2C.length + k.compC2S.length + k.compS2C.length

/-- What negotiation reads of a received KEXINIT: its eight algorithm
name-lists. -/
def kexinitNames (k : KexInit) : Nat :=
  names k.kexAlgs + names k.hostKeyAlgs + names k.encC2S + names k.encS2C +
    names k.macC2S + names k.macS2C + names k.compC2S + names k.compS2C

theorem mem_names_le {a : Bytes} {l : List Bytes} (h : a ∈ l) : a.length + 1 ≤ names l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [names, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- Counted test that the chosen key exchange name is a DH method
(`(firstCommon ..).filter`): one `dhGroupW` of the chosen name. -/
def chosenDhW (o : Option Bytes) : Option Bytes × Nat :=
  match o with
  | some a => (if (dhGroupW a).1 then some a else none, (dhGroupW a).2)
  | none => (none, 0)

theorem chosenDhW_value (o : Option Bytes) :
    (chosenDhW o).1 = o.filter (fun a => (Ssh.dhGroupOf a).isSome) := by
  cases o with
  | none => rfl
  | some a => simp [chosenDhW, dhGroupW_value, Option.filter]

theorem chosenDhW_work (client server : List Bytes) :
    (chosenDhW (firstCommonW client server).1).2 ≤ 4 * names client + 1 := by
  rw [firstCommonW_value]
  cases hf : firstCommon client server with
  | none => simp [chosenDhW]
  | some a =>
    have found : client.find? (server.contains ·) = some a := hf
    have := mem_names_le (List.mem_of_find?_eq_some found)
    have := dhGroupW_work a
    simp only [chosenDhW]
    omega

/-- Counted `negotiate`: the host key filter, the eight matches and the test
of the chosen key exchange name. All are charged even when an earlier
category already failed. -/
def negotiateW (c s : KexInit) : Option Negotiated × Nat :=
  let hosts := filterW (fun a => memW a Ssh.signingKeyAlgs) c.hostKeyAlgs
  let common := firstCommonW c.kexAlgs s.kexAlgs
  let host := firstCommonW hosts.1 s.hostKeyAlgs
  let kex := chosenDhW common.1
  let ec := firstCommonW c.encC2S s.encC2S
  let es := firstCommonW c.encS2C s.encS2C
  let mc := firstCommonW c.macC2S s.macC2S
  let ms := firstCommonW c.macS2C s.macS2C
  let cc := firstCommonW c.compC2S s.compC2S
  let cs := firstCommonW c.compS2C s.compS2C
  ((do
      let host ← host.1
      let kex ← kex.1
      let ec ← ec.1
      let es ← es.1
      let mc ← mc.1
      let ms ← ms.1
      let cc ← cc.1
      let cs ← cs.1
      return ⟨kex, host, ec, es, mc, ms, cc, cs⟩),
    hosts.2 + kex.2 + host.2 + common.2 + ec.2 + es.2 + mc.2 + ms.2 + cc.2 + cs.2)

theorem negotiateW_value (c s : KexInit) : (negotiateW c s).1 = negotiate c s := by
  simp only [negotiateW, firstCommonW_value, filterW_value, memW_value, chosenDhW_value, negotiate]

theorem hosts_work (l : List Bytes) :
    (filterW (fun a => memW a Ssh.signingKeyAlgs) l).2 ≤ 16 * names l + 1 := by
  rw [filterW_work]
  unfold walk
  have summed := sum_le_mul l (fun a => (memW a Ssh.signingKeyAlgs).2) (fun a => a.length + 1) 15
    (fun a _ => by
      have := memW_work a Ssh.signingKeyAlgs
      rw [signingKeyAlgs_length] at this
      omega)
  have := length_le_names l
  unfold names at this ⊢
  omega

/-- RFC 4253 section 7.1 negotiation reads each client name-list once per
server name of its category: for a fixed local offer, linear in the bytes
of the received name-lists. -/
theorem negotiateW_work (c s : KexInit) :
    (negotiateW c s).2 ≤ 2 * (offerWidth s + 11) * (kexinitNames c + 1) := by
  simp only [negotiateW]
  have h1 := hosts_work c.hostKeyAlgs
  have h2 := chosenDhW_work c.kexAlgs s.kexAlgs
  have f1 := names_filter_le (fun a => (memW a Ssh.signingKeyAlgs).1) c.hostKeyAlgs
  rw [← filterW_value] at f1
  have m1 := firstCommonW_work (filterW (fun a => memW a Ssh.signingKeyAlgs) c.hostKeyAlgs).1
    s.hostKeyAlgs
  have m2 := firstCommonW_work c.kexAlgs s.kexAlgs
  have m3 := firstCommonW_work c.encC2S s.encC2S
  have m4 := firstCommonW_work c.encS2C s.encS2C
  have m5 := firstCommonW_work c.macC2S s.macC2S
  have m6 := firstCommonW_work c.macS2C s.macS2C
  have m7 := firstCommonW_work c.compC2S s.compC2S
  have m8 := firstCommonW_work c.compS2C s.compS2C
  -- Each category's match is at most `2 * (offerWidth s + 11)` per name read.
  have w := fun (n m : Nat) (le : n ≤ offerWidth s) =>
    Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 (Nat.add_le_add_right le 3))
  have e1 := Nat.le_trans (Nat.mul_le_mul_left _ f1)
    (w s.hostKeyAlgs.length (names c.hostKeyAlgs) (by unfold offerWidth; omega))
  have e2 := w s.kexAlgs.length (names c.kexAlgs) (by unfold offerWidth; omega)

  have e3 := w s.encC2S.length (names c.encC2S) (by unfold offerWidth; omega)
  have e4 := w s.encS2C.length (names c.encS2C) (by unfold offerWidth; omega)
  have e5 := w s.macC2S.length (names c.macC2S) (by unfold offerWidth; omega)
  have e6 := w s.macS2C.length (names c.macS2C) (by unfold offerWidth; omega)
  have e7 := w s.compC2S.length (names c.compC2S) (by unfold offerWidth; omega)
  have e8 := w s.compS2C.length (names c.compS2C) (by unfold offerWidth; omega)
  have total : 2 * (offerWidth s + 11) * (kexinitNames c + 1) =
      2 * (offerWidth s + 3) * names c.kexAlgs + 2 * (offerWidth s + 3) * names c.hostKeyAlgs +
      2 * (offerWidth s + 3) * names c.encC2S + 2 * (offerWidth s + 3) * names c.encS2C +
      2 * (offerWidth s + 3) * names c.macC2S + 2 * (offerWidth s + 3) * names c.macS2C +
      2 * (offerWidth s + 3) * names c.compC2S + 2 * (offerWidth s + 3) * names c.compS2C +
      16 * kexinitNames c + 2 * (offerWidth s + 11) := by
    unfold kexinitNames
    grind
  have kn : names c.hostKeyAlgs + names c.kexAlgs ≤ kexinitNames c := by
    unfold kexinitNames; omega
  omega

/-- The negotiation bound for a received KEXINIT `k` against our offer `own`. -/
def negotiateBound (own k : KexInit) : Nat := 2 * (offerWidth own + 11) * (kexinitNames k + 1)

theorem negotiateW_bound (c s : KexInit) : (negotiateW c s).2 ≤ negotiateBound s c :=
  negotiateW_work c s

#print axioms negotiateW_value
#print axioms negotiateW_work

end SshSpec.Counted
