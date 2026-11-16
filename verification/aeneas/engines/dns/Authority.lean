import Shape
import Slots

/-! The DNS authority, through every `step` and every `next`.

`Table` is what the authority is, seen from outside: its rows and its
counters. Each function below says what one item does to a table. The
theorems say the Aeneas translation of the real engine does exactly that,
and never fails. The loops are not proved here: they are the shared ones in
`Shape.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_engines dns.state DnsSpec DnsProofs ShapeProofs

namespace AuthorityProofs

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false

/-! ## One row, one signal -/

/-- A row whose deadline has come is free. -/
def expireRow (now : U64) : Slot → Slot
  | .Empty => .Empty
  | .Question id q rd shown => if now ≥ q.deadline then .Empty else .Question id q rd shown
  | .Answer q rd a ttl => if now ≥ q.deadline then .Empty else .Answer q rd a ttl

/-- Whether time frees the row. -/
def expires (now : U64) : Slot → Bool
  | .Empty => false
  | .Question _ q _ _ => decide (now ≥ q.deadline)
  | .Answer q _ _ _ => decide (now ≥ q.deadline)

/-- A free row keeps a question. -/
def askRow (id : U64) (q : Query) (rd : Bool) : Slot → Slot × Bool
  | .Empty => (.Question id q rd false, true)
  | s => (s, false)

/-- An announced question with that name takes a valid answer. -/
def answerRow (id : U64) (a : Option Address) (ttl : U32) : Slot → Slot
  | .Question qid q rd true =>
    if qid = id then
      match a with
      | none => .Answer q rd none ttl
      | some v => if addressKind v = q.kind then .Answer q rd (some v) ttl
          else .Question qid q rd true
    else .Question qid q rd true
  | s => s

def isAnswer : Slot → Bool
  | .Answer _ _ _ _ => true
  | _ => false

/-- What a signal does to a row, and whether it changed it. -/
def rowOn : Signal → Slot → Slot × Bool
  | .Expire now, s => (expireRow now s, expires now s)
  | .Ask id q rd, s => askRow id q rd s
  | .Answer id a ttl, s =>
    (answerRow id a ttl s, !isAnswer s && isAnswer (answerRow id a ttl s))

theorem expire_eq (s : Slot) (now : U64) : Slot.expire s now = ok (expireRow now s) := by
  cases s with
  | Empty => rfl
  | Question id q rd shown =>
    by_cases h : now ≥ q.deadline <;> simp [Slot.expire, expireRow, h]
  | Answer q rd a ttl =>
    by_cases h : now ≥ q.deadline <;> simp [Slot.expire, expireRow, h]

theorem answer_eq (s : Slot) (id : U64) (a : Option Address) (ttl : U32) :
    Slot.answer s id a ttl = ok (answerRow id a ttl s) := by
  cases s with
  | Empty => rfl
  | Answer q rd value lifetime => rfl
  | Question qid q rd shown =>
    cases shown with
    | false => rfl
    | true =>
      by_cases same : qid = id
      · cases a with
        | none => simp [Slot.answer, answerRow, same]
        | some v =>
          by_cases valid : addressKind v = q.kind
          · simp [Slot.answer, answerRow, same, authority_address_kind, valid]
          · have values : (addressKind v).val ≠ q.kind.val :=
              fun equal => valid (UScalar.eq_of_val_eq equal)
            simp [Slot.answer, answerRow, same, authority_address_kind, valid, values]
      · simp [Slot.answer, answerRow, same]

/-- The row machine of the real engine is `rowOn`, for every signal. -/
theorem on_eq (sig : Signal) (s : Slot) :
    Slot.Insts.Fictionet_enginesShapeRowSignal.on s sig = ok (rowOn sig s) := by
  cases sig with
  | Expire now =>
    simp only [Slot.Insts.Fictionet_enginesShapeRowSignal.on, expire_eq, bind_ok, rowOn]
    cases s with
    | Empty => simp [Slot.empty, expireRow, expires]
    | Question id q rd shown =>
      by_cases h : now ≥ q.deadline <;> simp [Slot.empty, expireRow, expires, h]
    | Answer q rd a ttl =>
      by_cases h : now ≥ q.deadline <;> simp [Slot.empty, expireRow, expires, h]
  | Ask id q rd =>
    cases s <;> rfl
  | Answer id a ttl =>
    simp only [Slot.Insts.Fictionet_enginesShapeRowSignal.on, answer_eq, bind_ok, rowOn]
    cases s with
    | Empty => simp [Slot.answered, answerRow, isAnswer]
    | Answer q rd value lifetime => simp [Slot.answered, answerRow, isAnswer]
    | Question qid q rd shown =>
      generalize answerRow id a ttl (.Question qid q rd shown) = next
      cases next <;> simp [Slot.answered, isAnswer]

/-! ### Each row signal is a transition of the specification -/

theorem expireRow_spec (now : U64) (s : Slot) :
    AuthorityExpire now (observeSlot s) (observeSlot (expireRow now s)) := by
  obtain ⟨next, h, rel⟩ := authority_expiration_refines_spec s now
  rw [expire_eq, ok.injEq] at h
  rw [h]
  exact rel

theorem answerRow_spec (id : U64) (a : Option Address) (ttl : U32) (s : Slot) :
    AuthorityAnswer id a ttl (observeSlot s) (observeSlot (answerRow id a ttl s)) := by
  obtain ⟨next, h, rel⟩ := authority_answer_refines_spec s id a ttl
  rw [answer_eq, ok.injEq] at h
  rw [h]
  exact rel

/-! ## The table -/

/-- The authority seen from outside. -/
structure Table where
  «local» : Endpoint
  timeout : U64
  serial : Option U64
  slots : List Slot
  dropped : Nat

def view {N : Usize} (a : dns.Authority N) : Table :=
  ⟨a.local, a.timeout, a.serial, a.slots.val, a.dropped.val⟩

/-- A count that stops at the largest `u64`. -/
def capped (n : Nat) : Nat := min U64.max n

/-- Time frees every row whose deadline has come and counts them. -/
def tickT (t : Table) (now : fictionet_core.Time) : Bool × Table :=
  (false, { t with
    slots := t.slots.map (expireRow now)
    dropped := capped (t.dropped + t.slots.countP (expires now)) })

def dueRow : Slot → Option fictionet_core.Time
  | .Empty => none
  | .Question _ q _ _ => some q.deadline
  | .Answer q _ _ _ => some q.deadline

/-- The earliest deadline of any row. -/
def wakeT (t : Table) : Option fictionet_core.Time :=
  (t.slots.map dueRow).foldl soonerOf none

/-- The question an arrival asks, if it is a query for this authority that
can still be named and timed. -/
def askOf (t : Table) (now : fictionet_core.Time) : dns.Heard → Option (U64 × Signal)
  | .Junk => none
  | .Message source destination m =>
    if destination = t.local ∧ m.flags &&& 33280#u16 = 0#u16 then
      match t.serial, U64.checked_add now t.timeout with
      | some question, some deadline =>
        if deadline ≤ now then none
        else some (question, .Ask question
          ⟨m.id, m.name, m.kind, source, t.local, deadline⟩ (m.flags &&& 256#u16 != 0#u16))
      | _, _ => none
    else none

/-- One arrival: a question goes to the first free row and takes the next
name. Anything else, or a full table, is counted as dropped. -/
def heardT (t : Table) (now : fictionet_core.Time) (item : dns.Heard) : Table :=
  match askOf t now item with
  | none => { t with dropped := capped (t.dropped + 1) }
  | some (question, sig) =>
    if (offerRows (rowOn sig) t.slots).2
    then { t with slots := (offerRows (rowOn sig) t.slots).1
                  serial := U64.checked_add question 1#u64 }
    else { t with slots := (offerRows (rowOn sig) t.slots).1
                  dropped := capped (t.dropped + 1) }

/-- One command: the answer goes to every row; only its question takes it. -/
def commandT (t : Table) (_now : fictionet_core.Time) : AuthorityCommand → Table
  | .Answer id a ttl => { t with slots := t.slots.map (answerRow id a ttl) }

/-! ## The real engine, one item at a time -/

abbrev RowI := Slot.Insts.Fictionet_enginesShapeRowSignal
abbrev RowCopy := Slot.Insts.CoreMarkerCopy
abbrev SignalCopy := Signal.Insts.CoreMarkerCopy
abbrev TimedI (N : Usize) := dns.Authority.Insts.Fictionet_enginesShapeTimed N
abbrev TakesHeard (N : Usize) := dns.Authority.Insts.Fictionet_enginesShapeTakesHeard N
abbrev TakesCommand (N : Usize) := dns.Authority.Insts.Fictionet_enginesShapeTakesAuthorityCommand N

theorem on_row (sig : Signal) (s : Slot) : RowI.on s sig = ok (rowOn sig s) :=
  on_eq sig s

theorem sat64 (x y : U64) :
    (core.num.U64.saturating_add x y).val = capped (x.val + y.val) := by
  have hmax : UScalar.max .U64 = U64.max := by scalar_tac
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, capped, hmax]
  simp
  exact Or.inl (by scalar_tac)

variable {N : Usize}

theorem slots_length (a : dns.Authority N) : a.slots.val.length = N.val := by
  simp

theorem tick_eq (a : dns.Authority N) (now : fictionet_core.Time) :
    ∃ a1, (TimedI N).tick a now = ok ((tickT (view a) now).1, a1) ∧
      view a1 = (tickT (view a) now).2 := by
  obtain ⟨n, rows1, heach, hrows, hn⟩ :=
    each_spec RowI RowCopy (.Expire now) (rowOn (.Expire now)) SignalCopy
      (fun r => on_row _ r) a.slots.to_slice
  have hlen : rows1.val.length = N.val := by simp [hrows, eachRows, Array.to_slice]
  refine ⟨{ a with slots := Array.from_slice a.slots rows1
                   dropped := core.num.U64.saturating_add a.dropped (UScalar.cast .U64 n) },
    ?_, ?_⟩
  · simp [dns.Authority.Insts.Fictionet_enginesShapeTimed.tick, lift, Array.to_slice_mut, heach,
      tickT]
  · simp [view, tickT, Array.from_slice_val _ _ hlen, hrows, hn, eachRows, sat64,
      Array.to_slice, rowOn]

theorem due_row (s : Slot) : Slot.Insts.Fictionet_enginesShapeDue.due s = ok (dueRow s) := by
  cases s <;> rfl

theorem wake_eq (a : dns.Authority N) : (TimedI N).wake a = ok (wakeT (view a)) := by
  simp [dns.Authority.Insts.Fictionet_enginesShapeTimed.wake, lift,
    earliest_spec Slot.Insts.Fictionet_enginesShapeDue dueRow due_row, wakeT, view, Array.to_slice]

theorem command_eq (a : dns.Authority N) (now : fictionet_core.Time) (c : AuthorityCommand) :
    ∃ a1, (TakesCommand N).take a now c = ok a1 ∧ view a1 = commandT (view a) now c := by
  cases c with
  | Answer id ad ttl =>
    obtain ⟨n, rows1, heach, hrows, hn⟩ :=
      each_spec RowI RowCopy (.Answer id ad ttl) (rowOn (.Answer id ad ttl)) SignalCopy
        (fun r => on_row _ r) a.slots.to_slice
    have hlen : rows1.val.length = N.val := by simp [hrows, eachRows, Array.to_slice]
    refine ⟨{ a with slots := Array.from_slice a.slots rows1 }, ?_, ?_⟩
    · simp [dns.Authority.Insts.Fictionet_enginesShapeTakesAuthorityCommand.take, lift,
        Array.to_slice_mut, heach]
    · simp [view, commandT, Array.from_slice_val _ _ hlen, hrows, eachRows, Array.to_slice,
        rowOn]

/-- The authority after one more drop. -/
def dropOne (a : dns.Authority N) : dns.Authority N :=
  { a with dropped := core.num.U64.saturating_add a.dropped 1#u64 }

theorem drop_eq (a : dns.Authority N) : dns.Authority.drop_one a = ok (dropOne a) := by
  simp [dns.Authority.drop_one, lift, dropOne]

theorem heard_eq (a : dns.Authority N) (now : fictionet_core.Time) (item : dns.Heard) :
    ∃ a1, (TakesHeard N).take a now item = ok a1 ∧ view a1 = heardT (view a) now item := by
  cases item with
  | Junk =>
    exact ⟨dropOne a, by simp [dns.Authority.Insts.Fictionet_enginesShapeTakesHeard.take, drop_eq],
      by simp [heardT, askOf, view, dropOne, sat64]⟩
  | Message source destination m =>
    by_cases hd : destination = a.local
    · by_cases hf : m.flags &&& 33280#u16 = 0#u16
      · cases hs : a.serial with
        | none =>
          exact ⟨dropOne a, by simp [dns.Authority.Insts.Fictionet_enginesShapeTakesHeard.take,
              endpoint_equality, hd, hf, lift, dns.Authority.ask, hs, drop_eq],
            by simp [heardT, askOf, view, hd, hf, hs, dropOne, sat64]⟩
        | some question =>
          cases hc : U64.checked_add now a.timeout with
          | none =>
            exact ⟨dropOne a, by simp [dns.Authority.Insts.Fictionet_enginesShapeTakesHeard.take,
                endpoint_equality, hd, hf, lift, dns.Authority.ask, hs, hc, drop_eq],
              by simp [heardT, askOf, view, hd, hf, hs, hc, dropOne, sat64]⟩
          | some deadline =>
            by_cases hl : deadline ≤ now
            · have hlv : deadline.val ≤ now.val := hl
              exact ⟨dropOne a, by simp [dns.Authority.Insts.Fictionet_enginesShapeTakesHeard.take,
                  endpoint_equality, hd, hf, lift, dns.Authority.ask, hs, hc, hlv, drop_eq],
                by simp [heardT, askOf, view, hd, hf, hs, hc, hl, dropOne, sat64]⟩
            · have hlv : ¬ deadline.val ≤ now.val := hl
              obtain ⟨rows1, hoffer, hrows⟩ :=
                offer_spec Slot.Insts.Fictionet_enginesShapeRowSignal Slot.Insts.CoreMarkerCopy
                  (.Ask question ⟨m.id, m.name, m.kind, source, a.local, deadline⟩
                    (m.flags &&& 256#u16 != 0#u16))
                  (rowOn (.Ask question ⟨m.id, m.name, m.kind, source, a.local, deadline⟩
                    (m.flags &&& 256#u16 != 0#u16)))
                  Signal.Insts.CoreMarkerCopy (fun r => on_row _ r) a.slots.to_slice
              have hlen : rows1.val.length = N.val := by
                simp [hrows, offerRows_length, Array.to_slice]
              have hval : a.slots.to_slice.val = a.slots.val := by simp [Array.to_slice]
              rw [hval] at hoffer hrows
              by_cases hk : (offerRows (rowOn (.Ask question
                  ⟨m.id, m.name, m.kind, source, a.local, deadline⟩
                  (m.flags &&& 256#u16 != 0#u16))) a.slots.val).2 = true
              · refine ⟨{ a with serial := U64.checked_add question 1#u64
                                 slots := Array.from_slice a.slots rows1 }, ?_, ?_⟩
                · simp [dns.Authority.Insts.Fictionet_enginesShapeTakesHeard.take,
                    endpoint_equality, hd, hf, lift, dns.Authority.ask, hs, hc, hlv,
                    Array.to_slice_mut, hoffer, hk]
                · simp [heardT, askOf, view, hd, hf, hs, hc, hl, hk,
                    Array.from_slice_val _ _ hlen, hrows]
              · refine ⟨dropOne { a with slots := Array.from_slice a.slots rows1 }, ?_, ?_⟩
                · simp [dns.Authority.Insts.Fictionet_enginesShapeTakesHeard.take,
                    endpoint_equality, hd, hf, lift, dns.Authority.ask, hs, hc, hlv,
                    Array.to_slice_mut, hoffer, hk, drop_eq]
                · simp [heardT, askOf, view, hd, hf, hs, hc, hl, hk,
                    Array.from_slice_val _ _ hlen, hrows, dropOne, sat64]
      · exact ⟨dropOne a, by simp [dns.Authority.Insts.Fictionet_enginesShapeTakesHeard.take,
            endpoint_equality, hd, hf, lift, drop_eq],
          by simp [heardT, askOf, view, hd, hf, dropOne, sat64]⟩
    · exact ⟨dropOne a, by simp [dns.Authority.Insts.Fictionet_enginesShapeTakesHeard.take,
          endpoint_equality, hd, drop_eq],
        by simp [heardT, askOf, view, hd, dropOne, sat64]⟩

/-! ## Every step -/

/-- Arrivals: the engine's four functions are the table's. -/
theorem heard_lawful :
    Lawful (TakesHeard N) (fun _ => True) view tickT wakeT (fun _ => true) heardT where
  tick_eq s now _ := by
    obtain ⟨a1, h1, h2⟩ := tick_eq s now
    exact ⟨a1, h1, h2, trivial⟩
  wake_eq s _ := wake_eq s
  room_eq s _ := rfl
  take_eq s now x _ _ := by
    obtain ⟨a1, h1, h2⟩ := heard_eq s now x
    exact ⟨a1, h1, h2, trivial⟩

/-- Commands: the engine's four functions are the table's. -/
theorem command_lawful :
    Lawful (TakesCommand N) (fun _ => True) view tickT wakeT (fun _ => true) commandT where
  tick_eq s now _ := by
    obtain ⟨a1, h1, h2⟩ := tick_eq s now
    exact ⟨a1, h1, h2, trivial⟩
  wake_eq s _ := wake_eq s
  room_eq s _ := rfl
  take_eq s now x _ _ := by
    obtain ⟨a1, h1, h2⟩ := command_eq s now x
    exact ⟨a1, h1, h2, trivial⟩

/-- A step on arrivals, from any first-in, first-out input: time passes,
then every arrival is taken in order. Nothing is left in the input. -/
theorem step_heard {I : Type} (src : fictionet_core.Source I dns.Heard)
    (held : I → List dns.Heard) (valid : I → Prop) (hI : Fifo src held valid)
    (a : dns.Authority N) (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ a1 i1, valid i1 ∧
      (dns.Authority.Insts.Fictionet_coreSMHeard N).step src a now i =
        ok (answered tickT wakeT (fun _ => true) heardT now (view a) (held i), a1, i1) ∧
      view a1 = (held i).foldl (heardT · now) (tickT (view a) now).2 ∧ held i1 = [] := by
  have hM := (heard_lawful (N := N))
  obtain ⟨a0, htick, hview0, hgood⟩ := hM.tick_eq a now trivial
  obtain ⟨a1, i1, hv, hstep, hview, hheld, _, _⟩ :=
    drive_refines (TakesHeard N) src (fun _ => True) view tickT wakeT (fun _ => true) heardT
      held valid hM.room_eq hM.take_eq hM.wake_eq now a a0 i
      htick hview0 hgood (fun _ => hI) hi
  refine ⟨a1, i1, hv, hstep, ?_, ?_⟩
  · rw [hview, stepped, feed_always]
  · rw [hheld, stepped, feed_always]

/-- A step on commands, from any first-in, first-out input: time passes,
then every command is taken in order. Nothing is left in the input. -/
theorem step_command {I : Type} (src : fictionet_core.Source I AuthorityCommand)
    (held : I → List AuthorityCommand) (valid : I → Prop) (hI : Fifo src held valid)
    (a : dns.Authority N) (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ a1 i1, valid i1 ∧
      (dns.Authority.Insts.Fictionet_coreSMAuthorityCommand N).step src a now i =
        ok (answered tickT wakeT (fun _ => true) commandT now (view a) (held i), a1, i1) ∧
      view a1 = (held i).foldl (commandT · now) (tickT (view a) now).2 ∧ held i1 = [] := by
  have hM := (command_lawful (N := N))
  obtain ⟨a0, htick, hview0, hgood⟩ := hM.tick_eq a now trivial
  obtain ⟨a1, i1, hv, hstep, hview, hheld, _, _⟩ :=
    drive_refines (TakesCommand N) src (fun _ => True) view tickT wakeT (fun _ => true)
      commandT held valid hM.room_eq hM.take_eq hM.wake_eq now a a0 i
      htick hview0 hgood (fun _ => hI) hi
  refine ⟨a1, i1, hv, hstep, ?_, ?_⟩
  · rw [hview, stepped, feed_always]
  · rw [hheld, stepped, feed_always]

/-! ## Every output -/

/-- A question not yet shown to the application is shown once. -/
def announceRow : Slot → Slot × Option AuthorityEvent
  | .Question id q rd false => (.Question id q rd true, some (.Question id q))
  | s => (s, none)

theorem announce_eq (s : Slot) : Slot.announce s = ok (announceRow s) := by
  cases s with
  | Empty => rfl
  | Answer q rd a ttl => rfl
  | Question id q rd shown => cases shown <;> rfl

/-- The flags of a reply: a response, authoritative with an address,
refused without one, with the query's recursion bit. -/
def replyFlags (rd : Bool) (a : Option Address) : U16 :=
  (32768#u16 ||| (if rd then 256#u16 else 0#u16)) ||| (if a.isSome then 1024#u16 else 5#u16)

/-- An answered row gives its reply once and is free again. -/
def replyRow («local» : Endpoint) : Slot → Slot × Option dns.Said
  | .Answer q rd a ttl =>
    (.Empty, some ⟨«local», q.local, ⟨q.id, replyFlags rd a, q.name, q.kind, a⟩, ttl⟩)
  | s => (s, none)

theorem reply_eq (s : Slot) («local» : Endpoint) :
    Slot.reply s «local» = ok (replyRow «local» s) := by
  cases s with
  | Empty => rfl
  | Question id q rd shown => rfl
  | Answer q rd a ttl =>
    cases rd <;> cases a <;> simp [Slot.reply, replyRow, replyFlags, lift]

/-- One row asked for an output. -/
def giveRow {O : Type} (f : Slot → Slot × Option O) (t : Table) (row : Nat) : Option O × Table :=
  match t.slots[row]? with
  | none => (none, t)
  | some s => ((f s).2, { t with slots := t.slots.set row (f s).1 })

abbrev GivesEvent (N : Usize) := dns.Authority.Insts.Fictionet_enginesShapeGivesAuthorityEvent N
abbrev GivesSaid (N : Usize) := dns.Authority.Insts.Fictionet_enginesShapeGivesSaid N

theorem give_event_eq (a : dns.Authority N) (row : Usize) (hrow : row.val < N.val) :
    ∃ a1, (GivesEvent N).give a row = ok ((giveRow announceRow (view a) row.val).1, a1) ∧
      view a1 = (giveRow announceRow (view a) row.val).2 := by
  have hlt : row.val < a.slots.val.length := by simpa using hrow
  have hlen : ((Array.to_slice a.slots).set_opt row
      (some (announceRow (a.slots.val[row.val]'hlt)).1)).val.length = N.val := by
    simp [Array.to_slice, set_opt_some]
  refine ⟨{ a with slots := Array.from_slice a.slots ((Array.to_slice a.slots).set_opt row
      (some (announceRow (a.slots.val[row.val]'hlt)).1)) }, ?_, ?_⟩
  · simp [dns.Authority.Insts.Fictionet_enginesShapeGivesAuthorityEvent.give, lift,
      Array.to_slice_mut, core.slice.Slice.get_mut, Array.to_slice,
      List.getElem?_eq_getElem hlt, announce_eq, giveRow, view]
    rfl
  · simp [view, giveRow, List.getElem?_eq_getElem hlt, Array.from_slice_val _ _ hlen,
      Array.to_slice, set_opt_some]

theorem give_said_eq (a : dns.Authority N) (row : Usize) (hrow : row.val < N.val) :
    ∃ a1, (GivesSaid N).give a row =
        ok ((giveRow (replyRow (view a).local) (view a) row.val).1, a1) ∧
      view a1 = (giveRow (replyRow (view a).local) (view a) row.val).2 := by
  have hlt : row.val < a.slots.val.length := by simpa using hrow
  have hlen : ((Array.to_slice a.slots).set_opt row
      (some (replyRow a.local (a.slots.val[row.val]'hlt)).1)).val.length = N.val := by
    simp [Array.to_slice, set_opt_some]
  refine ⟨{ a with slots := Array.from_slice a.slots ((Array.to_slice a.slots).set_opt row
      (some (replyRow a.local (a.slots.val[row.val]'hlt)).1)) }, ?_, ?_⟩
  · simp [dns.Authority.Insts.Fictionet_enginesShapeGivesSaid.give, lift,
      Array.to_slice_mut, core.slice.Slice.get_mut, Array.to_slice,
      List.getElem?_eq_getElem hlt, reply_eq, giveRow, view]
    rfl
  · simp [view, giveRow, List.getElem?_eq_getElem hlt, Array.from_slice_val _ _ hlen,
      Array.to_slice, set_opt_some]

/-- A table whose rows number `n`, and stay so. -/
def sized (n : Nat) (t : Table) : Prop := t.slots.length = n

/-- The rows asked in order from the first: the first row that has an output
gives it, and no other row changes. -/
def firstGive {O : Type} (f : Slot → Slot × Option O) : List Slot → List Slot × Option O
  | [] => ([], none)
  | s :: l =>
    match (f s).2 with
    | some o => ((f s).1 :: l, some o)
    | none => (s :: (firstGive f l).1, (firstGive f l).2)

theorem sweep_first {O : Type} (f : Slot → Slot × Option O)
    (quiet : ∀ s, (f s).2 = none → (f s).1 = s) (n k : Nat) (t : Table) (r : Nat)
    (g : Table → Nat → Option O × Table) (hg : ∀ row, g t row = giveRow f t row)
    (hn : t.slots.length = n) (hk : r + k = n) :
    ((sweepRows g n k t r).1.map (·.2), (sweepRows g n k t r).2) =
      ((firstGive f (t.slots.drop r)).2,
        { t with slots := t.slots.take r ++ (firstGive f (t.slots.drop r)).1 }) := by
  induction k generalizing r with
  | zero =>
    have hdrop : t.slots.drop r = [] := by simp; omega
    have htake : t.slots.take r = t.slots := by simp; omega
    simp [sweepRows, hdrop, firstGive, htake]
  | succ k ih =>
    have hlt : r < t.slots.length := by omega
    rw [drop_cons t.slots r hlt]
    cases ho : (f (t.slots[r]'hlt)).2 with
    | some o =>
      simp [sweepRows, hg, giveRow, List.getElem?_eq_getElem hlt, ho, firstGive,
        set_parts t.slots r hlt]
    | none =>
      have hq := quiet _ ho
      have hsame : g t r = (none, t) := by
        simp [hg, giveRow, List.getElem?_eq_getElem hlt, ho, hq]
      by_cases hwrap : r + 1 ≥ n
      · have hk0 : k = 0 := by omega
        subst hk0
        have hdrop : t.slots.drop (r + 1) = [] := by simp; omega
        have htake : t.slots.take r ++ [t.slots[r]'hlt] = t.slots := by
          rw [← List.take_succ_eq_append_getElem hlt]
          simp
          omega
        simp [sweepRows, hsame, firstGive, ho, hdrop, htake]
      · have := ih (r + 1) (by omega)
        simp only [sweepRows, hsame, firstGive, ho, hwrap, ↓reduceIte]
        rw [this]
        simp only [List.take_succ_eq_append_getElem hlt, List.append_assoc, List.singleton_append]

theorem announce_quiet (s : Slot) (h : (announceRow s).2 = none) : (announceRow s).1 = s := by
  cases s with
  | Empty => rfl
  | Answer q rd a ttl => rfl
  | Question id q rd shown => cases shown <;> simp_all [announceRow]

theorem reply_quiet («local» : Endpoint) (s : Slot) (h : (replyRow «local» s).2 = none) :
    (replyRow «local» s).1 = s := by
  cases s <;> simp_all [replyRow]

/-- A reply asked of one row of a table. -/
def saidRow (t : Table) (row : Nat) : Option dns.Said × Table :=
  giveRow (replyRow t.local) t row

theorem event_giving :
    Giving (GivesEvent N) (fun _ => True) view N.val (giveRow announceRow) where
  rows_eq m _ := ⟨Slice.len (Array.to_slice m.slots),
    by simp [dns.Authority.Insts.Fictionet_enginesShapeGivesAuthorityEvent.rows, lift],
    by simp [Array.to_slice]⟩
  give_eq m row _ hrow := by
    obtain ⟨a1, h1, h2⟩ := give_event_eq m row hrow
    exact ⟨a1, h1, h2, trivial⟩

theorem said_giving : Giving (GivesSaid N) (fun _ => True) view N.val saidRow where
  rows_eq m _ := ⟨Slice.len (Array.to_slice m.slots),
    by simp [dns.Authority.Insts.Fictionet_enginesShapeGivesSaid.rows, lift],
    by simp [Array.to_slice]⟩
  give_eq m row _ hrow := by
    obtain ⟨a1, h1, h2⟩ := give_said_eq m row hrow
    exact ⟨a1, h1, h2, trivial⟩

/-- What pulling an event leaves: the first question not yet shown is shown. -/
def eventT (t : Table) : Option AuthorityEvent × Table :=
  ((firstGive announceRow t.slots).2, { t with slots := (firstGive announceRow t.slots).1 })

/-- What pulling a reply leaves: the first answered row gives its reply and
is free. -/
def saidT (t : Table) : Option dns.Said × Table :=
  ((firstGive (replyRow t.local) t.slots).2,
    { t with slots := (firstGive (replyRow t.local) t.slots).1 })

/-- Pulling an event from the real engine. -/
theorem next_event (a : dns.Authority N) :
    ∃ a1, (dns.Authority.Insts.Fictionet_coreSourceAuthorityEvent N).next a =
        ok ((eventT (view a)).1, a1) ∧ view a1 = (eventT (view a)).2 := by
  obtain ⟨res, a1, hsweep, hres, hview, _⟩ :=
    sweep_spec (GivesEvent N) (fun _ => True) view N.val (giveRow announceRow) event_giving
      a 0#usize trivial
  have hfirst := sweep_first announceRow announce_quiet N.val N.val (view a) 0
    (giveRow announceRow) (fun _ => rfl) (by simp [view]) (by simp)
  have hz : (if (0#usize).val < N.val then (0#usize).val else 0) = 0 := by simp
  rw [hz] at hres hview
  simp only [List.drop_zero, List.take_zero, List.nil_append, Prod.mk.injEq] at hfirst
  refine ⟨a1, ?_, ?_⟩
  · have hout : res.map (·.2) = (firstGive announceRow (view a).slots).2 := by
      rw [← hfirst.1, ← hres]
      cases res <;> simp
    simp only [dns.Authority.Insts.Fictionet_coreSourceAuthorityEvent.next, hsweep, bind_ok,
      eventT, ← hout]
    cases res <;> rfl
  · rw [hview, hfirst.2, eventT]

/-- Pulling a reply from the real engine. -/
theorem next_said (a : dns.Authority N) :
    ∃ a1, (dns.Authority.Insts.Fictionet_coreSourceSaid N).next a =
        ok ((saidT (view a)).1, a1) ∧ view a1 = (saidT (view a)).2 := by
  obtain ⟨res, a1, hsweep, hres, hview, _⟩ :=
    sweep_spec (GivesSaid N) (fun _ => True) view N.val saidRow said_giving a 0#usize trivial
  have hfirst := sweep_first (replyRow (view a).local) (reply_quiet _) N.val N.val (view a) 0
    saidRow (fun _ => rfl) (by simp [view]) (by simp)
  have hz : (if (0#usize).val < N.val then (0#usize).val else 0) = 0 := by simp
  rw [hz] at hres hview
  simp only [List.drop_zero, List.take_zero, List.nil_append, Prod.mk.injEq] at hfirst
  refine ⟨a1, ?_, ?_⟩
  · have hout : res.map (·.2) = (firstGive (replyRow (view a).local) (view a).slots).2 := by
      rw [← hfirst.1, ← hres]
      cases res <;> simp
    simp only [dns.Authority.Insts.Fictionet_coreSourceSaid.next, hsweep, bind_ok,
      saidT, ← hout]
    cases res <;> rfl
  · rw [hview, hfirst.2, saidT]

/-! ## Every sequence of calls -/

/-- One call a world can make on the authority. -/
inductive Call where
  | arrivals (now : fictionet_core.Time) (items : List dns.Heard)
  | commands (now : fictionet_core.Time) (items : List AuthorityCommand)
  | event
  | reply

/-- What a call answers with. -/
inductive Out where
  | time (wake : Option fictionet_core.Time)
  | event (event : Option AuthorityEvent)
  | said (said : Option dns.Said)

/-- An input that holds a list. -/
def listSource (T : Type) : fictionet_core.Source (List T) T :=
  { next := fun l => ok (l.head?, l.tail)
    ready := fun _ => ok (Slice.from [] (by simp))
    skip := fun l _ => ok l }

theorem list_fifo (T : Type) : Fifo (listSource T) id (fun _ => True) where
  next_eq i _ := by
    cases i with
    | nil => exact ⟨[], rfl, trivial, rfl⟩
    | cons x l => exact ⟨l, rfl, trivial, rfl⟩

/-- A call on the table. -/
def callT (t : Table) : Call → Out × Table
  | .arrivals now items =>
    (.time (answered tickT wakeT (fun _ => true) heardT now t items),
      items.foldl (heardT · now) (tickT t now).2)
  | .commands now items =>
    (.time (answered tickT wakeT (fun _ => true) commandT now t items),
      items.foldl (commandT · now) (tickT t now).2)
  | .event => (.event (eventT t).1, (eventT t).2)
  | .reply => (.said (saidT t).1, (saidT t).2)

/-- The same call on the real engine. -/
def call (a : dns.Authority N) : Call → Result (Out × dns.Authority N)
  | .arrivals now items => do
    let (wake, a1, _) ←
      (dns.Authority.Insts.Fictionet_coreSMHeard N).step (listSource dns.Heard) a now items
    ok (.time wake, a1)
  | .commands now items => do
    let (wake, a1, _) ←
      (dns.Authority.Insts.Fictionet_coreSMAuthorityCommand N).step
        (listSource AuthorityCommand) a now items
    ok (.time wake, a1)
  | .event => do
    let (event, a1) ← (dns.Authority.Insts.Fictionet_coreSourceAuthorityEvent N).next a
    ok (.event event, a1)
  | .reply => do
    let (said, a1) ← (dns.Authority.Insts.Fictionet_coreSourceSaid N).next a
    ok (.said said, a1)

theorem call_refines (a : dns.Authority N) (c : Call) :
    ∃ a1, call a c = ok ((callT (view a) c).1, a1) ∧ view a1 = (callT (view a) c).2 := by
  cases c with
  | arrivals now items =>
    obtain ⟨a1, i1, _, hstep, hview, _⟩ :=
      step_heard (listSource dns.Heard) id (fun _ => True) (list_fifo _) a now items trivial
    dsimp only [dns.Authority.Insts.Fictionet_coreSMHeard] at hstep
    exact ⟨a1, by simp only [call]; rw [hstep]; simp [callT], by simp [callT, hview]⟩
  | commands now items =>
    obtain ⟨a1, i1, _, hstep, hview, _⟩ :=
      step_command (listSource AuthorityCommand) id (fun _ => True) (list_fifo _) a now items
        trivial
    dsimp only [dns.Authority.Insts.Fictionet_coreSMAuthorityCommand] at hstep
    exact ⟨a1, by simp only [call]; rw [hstep]; simp [callT], by simp [callT, hview]⟩
  | event =>
    obtain ⟨a1, hnext, hview⟩ := next_event a
    dsimp only [dns.Authority.Insts.Fictionet_coreSourceAuthorityEvent] at hnext
    exact ⟨a1, by simp only [call]; rw [hnext]; simp [callT], by simp [callT, hview]⟩
  | reply =>
    obtain ⟨a1, hnext, hview⟩ := next_said a
    dsimp only [dns.Authority.Insts.Fictionet_coreSourceSaid] at hnext
    exact ⟨a1, by simp only [call]; rw [hnext]; simp [callT], by simp [callT, hview]⟩

/-- Calls in order on the table. -/
def runT (t : Table) : List Call → List Out × Table
  | [] => ([], t)
  | c :: cs => ((callT t c).1 :: (runT (callT t c).2 cs).1, (runT (callT t c).2 cs).2)

/-- The same calls in order on the real engine. -/
def run (a : dns.Authority N) : List Call → Result (List Out × dns.Authority N)
  | [] => ok ([], a)
  | c :: cs => do
    let (out, a1) ← call a c
    let (outs, a2) ← run a1 cs
    ok (out :: outs, a2)

/-- For every sequence of steps and pulls, with any arrivals, any commands
and any times, from any state: the real engine never fails, and it answers
and ends exactly as the table does. -/
theorem authority_refines (calls : List Call) (a : dns.Authority N) :
    ∃ a1, run a calls = ok ((runT (view a) calls).1, a1) ∧
      view a1 = (runT (view a) calls).2 := by
  induction calls generalizing a with
  | nil => exact ⟨a, rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨a1, hcall, hview⟩ := call_refines a c
    obtain ⟨a2, hrun, hview2⟩ := ih a1
    rw [hview] at hrun hview2
    exact ⟨a2, by simp [run, hcall, hrun, runT], by simp [runT, hview2]⟩

/-! ## The table against the specification's rows

The table functions above are built from one row function each. Each row
function is a transition of `Spec.lean`, so each table function is that
transition on every row, or on the first row that takes it. -/

theorem forall2_map {α : Type} (R : α → α → Prop) (f : α → α) (h : ∀ x, R x (f x))
    (l : List α) : List.Forall₂ R l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (h x) ih

/-- Time is the specification's expiry on every row. -/
theorem tick_rows (t : Table) (now : fictionet_core.Time) :
    List.Forall₂ (fun s s' => AuthorityExpire now (observeSlot s) (observeSlot s'))
      t.slots (tickT t now).2.slots :=
  forall2_map _ _ (expireRow_spec now) t.slots

/-- A command is the specification's answer on every row. -/
theorem command_rows (t : Table) (now : fictionet_core.Time) (id : U64) (a : Option Address)
    (ttl : U32) :
    List.Forall₂ (fun s s' => AuthorityAnswer id a ttl (observeSlot s) (observeSlot s'))
      t.slots (commandT t now (.Answer id a ttl)).slots :=
  forall2_map _ _ (answerRow_spec id a ttl) t.slots

/-- A kept question is the specification's receive on the first free row,
and no other row changes. A question not kept changes no row, and no row
was free. -/
theorem ask_rows (id : U64) (q : Query) (rd : Bool) (l : List Slot) :
    if (offerRows (rowOn (.Ask id q rd)) l).2 then
      ∃ pre post, l = pre ++ .Empty :: post ∧ (∀ s ∈ pre, s ≠ .Empty) ∧
        (offerRows (rowOn (.Ask id q rd)) l).1 = pre ++ .Question id q rd false :: post ∧
        AuthorityReceive id q rd (observeSlot .Empty) (observeSlot (.Question id q rd false))
    else (offerRows (rowOn (.Ask id q rd)) l).1 = l ∧ ∀ s ∈ l, s ≠ .Empty := by
  induction l with
  | nil => simp [offerRows]
  | cons s l ih =>
    cases s with
    | Empty =>
      simp only [offerRows, rowOn, askRow, ↓reduceIte]
      exact ⟨[], l, rfl, by simp, rfl, .question⟩
    | Question qid qq qrd shown =>
      simp only [offerRows, rowOn, askRow, Bool.false_eq_true, ↓reduceIte]
      split at ih
      · rename_i hk
        obtain ⟨pre, post, hl, hpre, hres, hspec⟩ := ih
        simp only [hk, ↓reduceIte]
        exact ⟨.Question qid qq qrd shown :: pre, post, by simp [hl],
          by simpa using hpre, by simp [hres], hspec⟩
      · rename_i hk
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp [ih.1], by simpa using ih.2⟩
    | Answer qq qrd a ttl =>
      simp only [offerRows, rowOn, askRow, Bool.false_eq_true, ↓reduceIte]
      split at ih
      · rename_i hk
        obtain ⟨pre, post, hl, hpre, hres, hspec⟩ := ih
        simp only [hk, ↓reduceIte]
        exact ⟨.Answer qq qrd a ttl :: pre, post, by simp [hl],
          by simpa using hpre, by simp [hres], hspec⟩
      · rename_i hk
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp [ih.1], by simpa using ih.2⟩

/-- An output comes from the first row that has one, and no other row
changes. With no output, no row changes and no row had one. -/
theorem first_rows {O : Type} (f : Slot → Slot × Option O) (l : List Slot) :
    match (firstGive f l).2 with
    | some o => ∃ pre s post, l = pre ++ s :: post ∧ (∀ x ∈ pre, (f x).2 = none) ∧
        (f s).2 = some o ∧ (firstGive f l).1 = pre ++ (f s).1 :: post
    | none => (firstGive f l).1 = l ∧ ∀ x ∈ l, (f x).2 = none := by
  induction l with
  | nil => simp [firstGive]
  | cons s l ih =>
    cases ho : (f s).2 with
    | some o =>
      simp only [firstGive, ho]
      exact ⟨[], s, l, rfl, by simp, ho, rfl⟩
    | none =>
      simp only [firstGive, ho]
      split at ih
      · rename_i o hk
        obtain ⟨pre, x, post, hl, hpre, hx, hres⟩ := ih
        exact ⟨s :: pre, x, post, by simp [hl], by simpa [ho] using hpre, hx, by simp [hres]⟩
      · rename_i hk
        exact ⟨by simp [ih.1], by simpa [ho] using ih.2⟩

/-- An event is the specification's announcement of its row. -/
theorem announceRow_spec (s : Slot) :
    AuthorityAnnounce (observeSlot s) (announceRow s).2 (observeSlot (announceRow s).1) := by
  obtain ⟨next, event, h, rel⟩ := authority_announcement_refines_spec s
  rw [announce_eq, ok.injEq] at h
  rw [h]
  exact rel

/-- A reply is the specification's publication of its row. -/
theorem replyRow_spec («local» : Endpoint) (s : Slot) (said : dns.Said)
    (h : (replyRow «local» s).2 = some said) :
    AuthorityPublish (observeSlot s) (observeSlot (replyRow «local» s).1) := by
  cases s with
  | Empty => simp [replyRow] at h
  | Question id q rd shown => simp [replyRow] at h
  | Answer q rd a ttl => exact .answer q rd a ttl

end
end AuthorityProofs
