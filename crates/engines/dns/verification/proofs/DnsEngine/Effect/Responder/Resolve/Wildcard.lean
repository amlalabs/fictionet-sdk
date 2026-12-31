import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::wildcard`, the one place proofs read it

The answer from the wildcard at `star` for the name at `at` (RFC 4592 3.3.1,
3.3.3): every record there of zone `z` the QTYPE selects, and its CNAME
unless the QTYPE's own RRset beside it answers (`beside_answers`), added with
the name as owner (`Owner::Staged`); then the CNAME's target, unless the
QTYPE is CNAME or `*`; with nothing added, NODATA (`negative`); otherwise
the additional addresses (`additional`).

`Walk` is the walk over the zone rows and its end; `At` is what one row is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Whether zone row `row` goes to a wildcard's answer: of zone `z`, and
selected by the QTYPE (`selected`) or a CNAME when CNAMEs are taken. -/
def takesB (row : responder.RecordRow) (z : Usize) (selected cname : Bool) : Bool :=
  (row.zone = z) && (selected || ((row.kind = responder.store.CNAME) && cname))

/-- The name to follow after a record is added: its RDATA, at `data`, when
it is a CNAME and the QTYPE is neither CNAME nor `*`; else the one before. -/
def nextOf (row : responder.RecordRow) (qtype : Std.U16) (data : Usize)
    (next : Option (Usize × Usize)) : Option (Usize × Usize) :=
  if ((row.kind = responder.store.CNAME) && (qtype != responder.store.CNAME)) &&
      (qtype != responder.resolve.ANY)
  then some (data, row.data_len) else next

variable {M Z R B O S X : Type}

namespace Wildcard

/-- Zone row `i` is `row`, and whether it goes to the answer: one the walk
takes, owned by the wildcard at `star`. -/
inductive At (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z star : Usize)
    (qtype : Std.U16) (cname : Bool) (i : Usize) : responder.RecordRow → Bool → Prop
  | untaken {row : responder.RecordRow} {sel : Bool} (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row)
      (selects : responder.resolve.selects qtype row.kind = ok sel)
      (untaken : takesB row z sel cname = false) :
      At MI s z star qtype cname i row false
  | taken {row : responder.RecordRow} {sel : Bool} {o st : Slice U8} {b : Bool}
      (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row)
      (selects : responder.resolve.selects qtype row.kind = ok sel)
      (taken : takesB row z sel cname = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (owner : zones.same_name o row.owner st star = ok b) :
      At MI s z star qtype cname i row b

/-- The walk over the zone rows from `i`, `next` the name to follow so far
and `added` the records added so far. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (z at_ len star : Usize)
    (qtype wanted : Std.U16) (cname : Bool) :
    responder.Server M Z R B O S X → responder.write.Reply → Option (Usize × Usize) → I32 → Usize →
      core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | pass {s s' : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
      {next : Option (Usize × Usize)} {added : I32} {i i1 : Usize} {row : responder.RecordRow}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      (cell : At MI s z star wanted cname i row false) (step : i1.val = i.val + 1)
      (rest : Walk MI z at_ len star qtype wanted cname s reply next added i1 res s' reply') :
      Walk MI z at_ len star qtype wanted cname s reply next added i res s' reply'
  | added {s s1 s' : responder.Server M Z R B O S X} {reply reply1 reply' : responder.write.Reply}
      {next : Option (Usize × Usize)} {added added1 : I32} {i i1 d : Usize}
      {row : responder.RecordRow}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      (cell : At MI s z star wanted cname i row true)
      (add : responder.resolve.Server.add MI s reply .Answer i (.Staged at_ len) =
        ok (.Ok d, s1, reply1))
      (count : added1.val = added.val + 1) (step : i1.val = i.val + 1)
      (rest : Walk MI z at_ len star qtype wanted cname s1 reply1 (nextOf row qtype d next) added1 i1 res s'
        reply') :
      Walk MI z at_ len star qtype wanted cname s reply next added i res s' reply'
  | full {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {next : Option (Usize × Usize)} {added : I32} {i : Usize} {row : responder.RecordRow}
      (cell : At MI s z star wanted cname i row true)
      (add : responder.resolve.Server.add MI s reply .Answer i (.Staged at_ len) =
        ok (.Err (), s1, reply1)) :
      Walk MI z at_ len star qtype wanted cname s reply next added i (.Err ()) s1 reply1
  | follow {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {added : I32}
      {i t l : Usize} (past : s.records_len.val ≤ i.val) :
      Walk MI z at_ len star qtype wanted cname s reply (some (t, l)) added i (.Ok (.Next t l)) s reply
  | nodata {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply} {i : Usize}
      {r : core.result.Result Unit responder.resolve.Full} (past : s.records_len.val ≤ i.val)
      (neg : responder.resolve.Server.negative MI s reply z responder.write.NOERROR =
        ok (r, s1, reply1)) :
      Walk MI z at_ len star qtype wanted cname s reply none 0#i32 i (doneOr r) s1 reply1
  | answered {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {added : I32} {i : Usize} {r : core.result.Result Unit responder.resolve.Full}
      (past : s.records_len.val ≤ i.val) (some : added ≠ 0#i32)
      (addl : responder.resolve.Server.additional MI s reply = ok (r, s1, reply1)) :
      Walk MI z at_ len star qtype wanted cname s reply none added i (doneOr r) s1 reply1

/-- What a run of `wildcard` answered: `wanted` from `answered_type`, CNAMEs
taken unless `wanted`'s RRset at the wildcard answers, then the walk from the
first zone row. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len star : Usize) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | mk {w : Std.U16} {b : Bool} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (answered : responder.resolve.Server.answered_type MI s reply z star = ok (.Ok w))
      (beside : responder.resolve.Server.beside_answers MI s z star w = ok b)
      (walk : Walk MI z at_ len star reply.qtype w (¬ b) s reply none 0#i32 0#usize res s' reply') :
      Run MI s reply z at_ len star res s' reply'
  /-- The wildcard has no record of the TYPE that is tried. -/
  | unheld (answered : responder.resolve.Server.answered_type MI s reply z star = ok (.Err ())) : Run MI s reply z at_ len star (.Err ()) s reply

variable {MI : responder.Memory M Z R B O S X}

private theorem takes_eq (row : responder.RecordRow) (z : Usize) (sel cname : Bool) :
    ((row.zone = z) && (sel || ((row.kind = responder.store.CNAME) && cname))) =
      takesB row z sel cname := rfl

private theorem next_ok (row : responder.RecordRow) (qtype : Std.U16) (d : Usize)
    (next : Option (Usize × Usize)) :
    (if ((row.kind = responder.store.CNAME) && (qtype != responder.store.CNAME)) &&
        (qtype != responder.resolve.ANY)
      then ok (some (d, row.data_len)) else ok next : Result (Option (Usize × Usize))) =
      ok (nextOf row qtype d next) := by
  unfold nextOf; split <;> rfl

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len star : Usize}
    {qtype wanted : Std.U16} {cname : Bool} {next : Option (Usize × Usize)} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (walk : Walk MI z at_ len star qtype wanted cname s reply next added i res s' reply') :
    responder.resolve.Server.wildcard_rows_loop MI s reply z star wanted at_ len qtype cname next added i =
      ok (res, s', reply') := by
  induction walk with
  | @pass s s' reply reply' next added i i1 row res cell step rest ih =>
    unfold responder.resolve.Server.wildcard_rows_loop
    cases cell with
    | untaken lt read selects untaken =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok]
      rw [takes_eq, untaken]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok]
      rw [takes_eq, taken]
      simp only [↓reduceIte, octets, view, owner, bind_ok, Bool.false_eq_true]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @added s s1 s' reply reply1 reply' next added added1 i i1 d row res cell add count step rest ih =>
    unfold responder.resolve.Server.wildcard_rows_loop
    cases cell with
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok]
      rw [takes_eq, taken]
      simp only [↓reduceIte, octets, view, owner, bind_ok, add, uncurry_apply_pair, branch_ok]
      rw [i32_add_eq_of_val (by simp; omega), bind_ok, next_ok, bind_ok,
        add_eq_of_val (by simp; omega), bind_ok]
      exact ih
  | @full s s1 reply reply1 next added i row cell add =>
    unfold responder.resolve.Server.wildcard_rows_loop
    cases cell with
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok]
      rw [takes_eq, taken]
      simp only [↓reduceIte, octets, view, owner, bind_ok, add, uncurry_apply_pair, branch_err,
        residual_err]
  | @follow s reply added i t l past =>
    unfold responder.resolve.Server.wildcard_rows_loop
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte, uncurry_apply_pair]
  | @nodata s s1 reply reply1 i r past neg =>
    unfold responder.resolve.Server.wildcard_rows_loop
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte, neg, bind_ok, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]
  | @answered s s1 reply reply1 added i r past some addl =>
    unfold responder.resolve.Server.wildcard_rows_loop
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte, eq_false some, addl, bind_ok, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len star : Usize}
    {qtype wanted : Std.U16} {cname : Bool} {next : Option (Usize × Usize)} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.wildcard_rows_loop MI s reply z star wanted at_ len qtype cname next added i =
      ok (res, s', reply')) :
    Walk MI z at_ len star qtype wanted cname s reply next added i res s' reply' := by
  unfold responder.resolve.Server.wildcard_rows_loop at h
  split at h
  · rename_i lt
    have lt' : i.val < s.records_len.val := by scalar_tac
    obtain ⟨row, read, h⟩ := bind_inv h
    obtain ⟨sel, selects, h⟩ := bind_inv h
    rw [takes_eq] at h
    cases ht : takesB row z sel cname
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_inv h
      have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
      exact .pass (.untaken lt' read selects ht) step (to_walk h)
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨o, octets, h⟩ := bind_inv h
      obtain ⟨st, view, h⟩ := bind_inv h
      obtain ⟨bo, owner, h⟩ := bind_inv h
      cases bo
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_inv h
        have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
        exact .pass (.taken lt' read selects ht octets view owner) step (to_walk h)
      · simp only [↓reduceIte] at h
        have cell : At MI s z star wanted cname i row true := .taken lt' read selects ht octets view owner
        obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
        have add := hbind.run; have h := hbind.rest
        simp only [uncurry_apply_pair] at h
        cases ra with
        | Ok d =>
          simp only [branch_ok, bind_ok] at h
          obtain ⟨added1, ha1, h⟩ := bind_inv h
          rw [next_ok, bind_ok] at h
          obtain ⟨i1, hi1, h⟩ := bind_inv h
          have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
          exact .added cell add (by have := i32_add_val ha1; simpa using this) step (to_walk h)
        | Err u =>
          cases u
          simp only [branch_err, bind_ok, residual_err] at h
          obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
          exact .full cell add
  · rename_i ge
    have past : s.records_len.val ≤ i.val := by scalar_tac
    cases next with
    | some p =>
      obtain ⟨t, l⟩ := p
      simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .follow past
    | none =>
      simp only at h
      by_cases zero : added = 0#i32
      · subst zero
        simp only [↓reduceIte] at h
        obtain ⟨r, s1, reply1, hbind⟩ := bind_inv3 h
        have neg := hbind.run; have h := hbind.rest
        simp only [uncurry_apply_pair] at h
        cases r with
        | Ok u =>
          simp only [branch_ok, bind_ok] at h
          obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
          exact .nodata (r := .Ok u) past neg
        | Err u =>
          cases u
          simp only [branch_err, bind_ok, residual_err] at h
          obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
          exact .nodata (r := .Err ()) past neg
      · simp only [eq_false zero, ↓reduceIte] at h
        obtain ⟨r, s1, reply1, hbind⟩ := bind_inv3 h
        have addl := hbind.run; have h := hbind.rest
        simp only [uncurry_apply_pair] at h
        cases r with
        | Ok u =>
          simp only [branch_ok, bind_ok] at h
          obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
          exact .answered (r := .Ok u) past zero addl
        | Err u =>
          cases u
          simp only [branch_err, bind_ok, residual_err] at h
          obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
          exact .answered (r := .Err ()) past zero addl
termination_by Usize.max + 1 - i.val
decreasing_by all_goals (have := add_val hi1; have := i1.hBounds; simp at this; scalar_tac)

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len star : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply z at_ len star res s' reply') :
    responder.resolve.Server.wildcard MI s reply z at_ len star = ok (res, s', reply') := by
  match run with
  | .mk (answered := answered) (beside := beside) (walk := walk) .. =>
    unfold responder.resolve.Server.wildcard
    simp only [answered, bind_ok, branch_ok, responder.resolve.Server.wildcard_rows, beside, uncurry_apply_pair]
    exact of_walk walk
  | .unheld (answered := answered) => simp only [responder.resolve.Server.wildcard, answered, bind_ok, branch_err, residual_err]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len star : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.wildcard MI s reply z at_ len star = ok (res, s', reply')) :
    Run MI s reply z at_ len star res s' reply' := by
  unfold responder.resolve.Server.wildcard at h
  obtain ⟨w, answered, h⟩ := bind_inv h
  cases w with
  | Ok w =>
    simp only [branch_ok, bind_ok, responder.resolve.Server.wildcard_rows, uncurry_apply_pair] at h
    obtain ⟨b, beside, h⟩ := bind_inv h
    exact .mk answered beside (to_walk h)
  | Err u =>
    cases u
    simp only [branch_err, bind_ok, residual_err] at h
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .unheld answered

end Wildcard

/-- The effect lemma of `wildcard`. -/
theorem wildcard_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len star : Usize)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.wildcard MI s reply z at_ len star = ok (res, s', reply') ↔
      Wildcard.Run MI s reply z at_ len star res s' reply' :=
  ⟨Wildcard.to_run, Wildcard.of_run⟩

end DnsEffect.Responder.Resolve
