import Http3EngineSpec.TableWork
import Http3EngineSpec.RowBudgetRun
import Http3EngineSpec.BlockedRefinement
import Http3EngineSpec.PendingStateRun

set_option autoImplicit false

noncomputable section

/-!
Counted forms of the engine's peer-input transitions (RFC 9114 sections 4,
6 and 7; RFC 9204 sections 2.1 to 4.5). Each returns the engine's own
successor (erasure theorems `*_value`) together with its work.

The unit model, stated once:
* A row lookup or update in `streams` or `pushes` is one operation. Membership
  of an identity in the live index (`streamIds`, `pushIds`) is decided by the
  same lookup: the catalog invariant (`EncodingState`) makes index membership
  and row presence equivalent (`index_decided`).
* A temporary set built within one step (the seen identifiers of a
  duplicate check) is a list, not a row map: a membership test walks it,
  one comparison per element visited plus one for the end (`memW`).
* Appending new items to an output queue costs one per item appended.
* Byte strings carry their length.
* Structural lists the engine walks (rows, pushes, pending entries, settings,
  table entries, feedback, permissions, representations) cost one per cell.
* The receiver's local SETTINGS values are fixed configuration.
* Field-list semantics after decoding (`normalize`, `repairFields`, the shared
  HTTP field grammar, `applicationFields`, `contentLength`, `values`,
  `ExpectsContinue`, `PushRequest`, the `HttpServices` policies, `peerCode`'s
  method lookup) count one operation per call. Their internal cost is the
  shared HTTP semantics' and is not bounded here; their inputs are decoded
  field lists, which the decode bounds by the advertised field-section size.
-/

namespace Http3Engine.Work

open Http3Engine.Refinement (pendingRequired)
open Http3Engine.RowCount (rowLimit)

/-! ## Primitives -/

theorem index_decided {s : Connection} (valid : EncodingState s) (id : Nat) :
    id ∈ s.streamIds ↔ s.streams id ≠ none := by
  rw [valid.streamCatalog id]
  constructor
  · rintro ⟨row, found⟩
    simp [found]
  · intro present
    exact Option.ne_none_iff_exists'.mp present

theorem push_index_decided {s : Connection} (valid : EncodingState s) (push : Nat) :
    push ∈ s.pushIds ↔ s.pushes push ≠ none := by
  rw [valid.pushCatalog push]
  constructor
  · rintro ⟨row, found⟩
    simp [found]
  · intro present
    exact Option.ne_none_iff_exists'.mp present

/-- Membership in a list, walked from the front: one comparison per element
visited, and one for reaching the end without a match. -/
def memW {α : Type} [DecidableEq α] (x : α) : List α → Bool × Nat
  | [] => (false, 1)
  | y :: ys => if y = x then (true, 1) else let r := memW x ys; (r.1, r.2 + 1)

theorem memW_value {α : Type} [DecidableEq α] (x : α) (l : List α) : (memW x l).1 = decide (x ∈ l) := by
  induction l with
  | nil => simp [memW]
  | cons y ys ih =>
    simp only [memW]
    split
    · rename_i same
      simp [same]
    · rename_i other
      simp only [ih, List.mem_cons]
      apply decide_eq_decide.mpr
      exact ⟨Or.inr, fun h => h.resolve_left (fun e => other e.symm)⟩

theorem memW_work {α : Type} [DecidableEq α] (x : α) (l : List α) : (memW x l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [memW]
  | cons y ys ih =>
    simp only [memW, List.length_cons]
    split
    · omega
    · simp only; omega

/-- A test that finds nothing visits every element: its cost is exact. -/
theorem memW_absent {α : Type} [DecidableEq α] (x : α) (l : List α) (absent : x ∉ l) :
    (memW x l).2 = l.length + 1 := by
  induction l with
  | nil => simp [memW]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at absent
    simp only [memW, List.length_cons]
    split
    · rename_i same
      exact absurd same.symm absent.1
    · simp only [ih absent.2]

/-- The comparisons `List.elem` performs: up to and including the first
match, or every element when there is none. -/
def elemComparisons {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if y = x then 1 else elemComparisons x ys + 1

/-- The counted membership charges at least every comparison it makes. -/
theorem elemComparisons_le_memW {α : Type} [DecidableEq α] (x : α) (l : List α) :
    elemComparisons x l ≤ (memW x l).2 := by
  induction l with
  | nil => simp [elemComparisons]
  | cons y ys ih =>
    simp only [elemComparisons, memW]
    split
    · simp
    · simp only; omega

def putStreamW (s : Connection) (id : Nat) (v : Stream) : Connection × Nat := (putStream s id v, 2)
def putPushW (s : Connection) (id : Nat) (v : Push) : Connection × Nat := (putPush s id v, 2)
def emitW (s : Connection) (lower : List Lower) (upper : List Upper) : Connection × Nat :=
  (emit s lower upper, lower.length + upper.length + 1)
def connectionErrorW (s : Connection) (error : Error) : Connection × Nat :=
  let e := emitW { s with closed := true } [.close error] [.closed (.application error.code)]
  (e.1, e.2 + 1)

theorem connectionErrorW_value (s : Connection) (error : Error) :
    (connectionErrorW s error).1 = connectionError s error := rfl

theorem connectionErrorW_work (s : Connection) (error : Error) : (connectionErrorW s error).2 = 4 := rfl

def emitControlW (s : Connection) (frame : Frame) : Connection × Nat :=
  match s.localControl with
  | some id => let e := emitW s [.frame id frame] []; (e.1, e.2 + 1)
  | none => ({ s with deferredControl := s.deferredControl ++ [frame] }, 2)

theorem emitControlW_value (s : Connection) (frame : Frame) :
    (emitControlW s frame).1 = emitControl s frame := by
  unfold emitControlW emitControl
  cases h : s.localControl <;> rfl

theorem emitControlW_work (s : Connection) (frame : Frame) : (emitControlW s frame).2 ≤ 3 := by
  unfold emitControlW
  split <;> simp [emitW]

def receiveUnknownW (c : Config) (s : Connection) (count : Nat) : Connection × Nat :=
  if s.unknownBytes + count ≤ c.maximumUnknownBytes then ({ s with unknownBytes := s.unknownBytes + count }, 2)
  else let e := connectionErrorW s .excessiveLoad; (e.1, e.2 + 2)

theorem receiveUnknownW_value (c : Config) (s : Connection) (count : Nat) :
    (receiveUnknownW c s count).1 = receiveUnknown c s count := by
  unfold receiveUnknownW receiveUnknown
  split_ifs <;> rfl

theorem receiveUnknownW_work (c : Config) (s : Connection) (count : Nat) :
    (receiveUnknownW c s count).2 ≤ 6 := by
  unfold receiveUnknownW
  split <;> simp [connectionErrorW_work]

/-! ## Cancellation -/

def abandonW (c : Config) (s : Connection) (id : Nat) : Connection × Nat :=
  match s.streams id with
  | none => (s, 1)
  | some r =>
    if (settingsValues c.localSettings).table = 0 ∨ r.decodingAbandoned then (s, 2) else
    let next := putStreamW s id { r with decodingAbandoned := true }
    ({ next.1 with qpack := { s.qpack with feedback := s.qpack.feedback ++ [(.streamCancel id, 0)] } },
      next.2 + 3)

theorem abandonW_value (c : Config) (s : Connection) (id : Nat) :
    (abandonW c s id).1 = abandon c s id := by
  unfold abandonW abandon
  cases h : s.streams id with
  | none => rfl
  | some r => simp only; split_ifs <;> rfl

theorem abandonW_work (c : Config) (s : Connection) (id : Nat) : (abandonW c s id).2 ≤ 5 := by
  unfold abandonW
  split
  · simp
  · split <;> simp [putStreamW]

def cancelStreamW (c : Config) (s : Connection) (id : Nat) (error : Error)
    (knownUnprocessed : Bool := false) : Connection × Nat := by
  classical
  exact match s.streams id with
  | none => (s, 1)
  | some r =>
    let wire := if c.role = .client ∧ error = .requestRejected ∧
      r.peerAskedRejected = false then .requestCancelled else error
    let lower : List Lower := (if r.sendingOpen then [.reset id wire] else []) ++
      (if r.receivingOpen then [.stop id wire] else [])
    let retry := decide (RetrySafe c r knownUnprocessed)
    let upper : List Upper := (if r.tunnel then [.tunnelClosed id true] else []) ++
      (if (c.role = .client ∧ r.receiving.complete) ∨ r.cancellationNotified then []
       else [.cancelled id error retry])
    let r' := { r with receivingOpen := false, sendingOpen := false, pending := [], cancellationNotified := true, peerAskedRejected := r.peerAskedRejected || (c.role == .server && wire == .requestRejected) }
    let put := putStreamW s id r'
    let ab := abandonW c put.1 id
    let pushed : Connection × Nat := match r.kind with
      | .push push => match ab.1.pushes push with
        | none => (ab.1, 1)
        | some p => let q := putPushW ab.1 push { p with cancelled := true }; (q.1, q.2 + 1)
      | _ => (ab.1, 0)
    let em := emitW pushed.1 lower upper
    (em.1, put.2 + ab.2 + pushed.2 + em.2 + 4)

theorem cancelStreamW_value (c : Config) (s : Connection) (id : Nat) (error : Error) (known : Bool) :
    (cancelStreamW c s id error known).1 = cancelStream c s id error known := by
  unfold cancelStreamW cancelStream
  cases h : s.streams id with
  | none => rfl
  | some r =>
    simp only [emitW, putStreamW, abandonW_value]
    cases kind : r.kind <;> simp only
    case push push =>
      cases (abandon c (putStream s id _) id).pushes push <;> rfl

theorem two_items_le {α : Type} (a b : Bool) (x y : α) :
    ((if a = true then [x] else []) ++ (if b = true then [y] else [])).length ≤ 2 := by
  cases a <;> cases b <;> simp

theorem cancel_upper_le {α : Type} (a : Bool) (q : Prop) [Decidable q] (x y : α) :
    ((if a = true then [x] else []) ++ (if q then [] else [y])).length ≤ 2 := by
  cases a <;> by_cases q <;> simp [*]

theorem cancel_sum_le (put ab pushed lower upper : Nat) (h1 : put ≤ 2) (h2 : ab ≤ 5) (h3 : pushed ≤ 3)
    (h4 : lower ≤ 2) (h5 : upper ≤ 2) : put + ab + pushed + (lower + upper + 1) + 4 ≤ 20 := by
  omega

theorem cancelStreamW_work (c : Config) (s : Connection) (id : Nat) (error : Error) (known : Bool) :
    (cancelStreamW c s id error known).2 ≤ 20 := by
  unfold cancelStreamW
  split
  · simp
  · simp only [emitW, putStreamW]
    refine cancel_sum_le _ _ _ _ _ (Nat.le_refl _) (abandonW_work _ _ _) ?_ (two_items_le _ _ _ _)
      (cancel_upper_le _ _ _ _)
    split
    · split
      · simp
      · simp [putPushW]
    · simp

def faultResultW (c : Config) (s : Connection) (id : Nat) (f : Fault) (escalate : Bool) : Connection × Nat :=
  if f.scope = .connection ∨ escalate then let e := connectionErrorW s f.error; (e.1, e.2 + 1)
  else let x := cancelStreamW c s id f.error; (x.1, x.2 + 1)

theorem faultResultW_value (c : Config) (s : Connection) (id : Nat) (f : Fault) (escalate : Bool) :
    (faultResultW c s id f escalate).1 = faultResult c s id f escalate := by
  unfold faultResultW faultResult
  split_ifs
  · rfl
  · exact cancelStreamW_value c s id f.error false

theorem faultResultW_work (c : Config) (s : Connection) (id : Nat) (f : Fault) (escalate : Bool) :
    (faultResultW c s id f escalate).2 ≤ 21 := by
  unfold faultResultW
  split
  · simp [connectionErrorW_work]
  · have := cancelStreamW_work c s id f.error false
    simp only
    omega

def oversizedHeadersW (c : Config) (s : Connection) (id : Nat) (r : Stream) : Connection × Nat :=
  if c.role = .server ∧ r.kind = .request ∧ r.receiving.phase = .initial ∧
    r.sending.phase = .initial then
    let put := putStreamW s id { r with receivingOpen := false, sendingOpen := false, pending := [], sending := { phase := .finished, complete := true } }
    let ab := abandonW c put.1 id
    let em := emitW ab.1 ([.frame id (.headers (literalSection (statusFields 431))), .finish id] ++
      if r.receivingOpen then [.stop id .noError] else []) []
    (em.1, put.2 + ab.2 + em.2 + 1)
  else let x := cancelStreamW c s id .message; (x.1, x.2 + 1)

theorem oversizedHeadersW_value (c : Config) (s : Connection) (id : Nat) (r : Stream) :
    (oversizedHeadersW c s id r).1 = oversizedHeaders c s id r := by
  unfold oversizedHeadersW oversizedHeaders
  by_cases chosen : c.role = .server ∧ r.kind = .request ∧ r.receiving.phase = .initial ∧
      r.sending.phase = .initial
  · simp only [chosen, and_self, ite_true, emitW, putStreamW, abandonW_value]
  · simp only [chosen, ite_false]
    exact cancelStreamW_value c s id .message false

theorem oversizedHeadersW_work (c : Config) (s : Connection) (id : Nat) (r : Stream) :
    (oversizedHeadersW c s id r).2 ≤ 21 := by
  unfold oversizedHeadersW
  split
  · have := abandonW_work c (putStream s id { r with receivingOpen := false, sendingOpen := false, pending := [], sending := { phase := .finished, complete := true } }) id
    simp only [emitW, putStreamW, List.length_append, List.length_cons, List.length_nil]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  · have := cancelStreamW_work c s id .message false
    simp only
    omega

end Http3Engine.Work

end

#print axioms Http3Engine.Work.cancelStreamW_value
#print axioms Http3Engine.Work.cancelStreamW_work
#print axioms Http3Engine.Work.oversizedHeadersW_work
#print axioms Http3Engine.Work.memW_value
#print axioms Http3Engine.Work.memW_work
#print axioms Http3Engine.Work.memW_absent
#print axioms Http3Engine.Work.elemComparisons_le_memW
