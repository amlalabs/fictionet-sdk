import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::node`, the one place proofs read it

A name that owns data in zone `z` (RFC 1034 4.3.2 step 3a): its CNAME,
added with its own owner, when the QTYPE is neither CNAME nor `*` and the
QTYPE's own RRset beside it does not answer (`beside_answers`), then its
target to follow; otherwise every record there the QTYPE selects, added
(`add`), or, when the answer already holds records (a DNAME's target that is
its own owner's ancestor), added once (`add_once`, RFC 2181 5); with
nothing added, NODATA (`negative`, RFC 2308 2.2); otherwise the additional
addresses (`additional`).

The translation writes the walk over the zone rows twice (`node_loop0`
after a CNAME test that found none, `node_loop1` when no CNAME is wanted),
with the same body; `Walk` is that walk, once. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Whether `node` looks for a CNAME at the name: the QTYPE is neither CNAME
nor `*`, and its own RRset beside a CNAME does not answer (`beside`). -/
def cnameWanted (qtype : Std.U16) (beside : Bool) : Bool :=
  ((qtype != responder.store.CNAME) && (qtype != responder.resolve.ANY)) && (¬ beside)

variable {M Z R B O S X : Type}

namespace Node

/-- Zone row `i` is `row`, and whether it goes to the answer: of zone `z`,
selected by the QTYPE, owned by the name at `at_`. -/
inductive At (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z at_ : Usize)
    (qtype : Std.U16) (i : Usize) : responder.RecordRow → Bool → Prop
  | untaken {row : responder.RecordRow} {sel : Bool} (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row)
      (selects : responder.resolve.selects qtype row.kind = ok sel)
      (untaken : ((row.zone = z) && sel) = false) :
      At MI s z at_ qtype i row false
  | taken {row : responder.RecordRow} {sel : Bool} {o st : Slice U8} {b : Bool}
      (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row)
      (selects : responder.resolve.selects qtype row.kind = ok sel)
      (taken : ((row.zone = z) && sel) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (owner : zones.same_name o row.owner st at_ = ok b) :
      At MI s z at_ qtype i row b

/-- Zone row `i` put in the answer: `add`ed when the answer was empty
(`fresh`), else `add_once`d. -/
inductive Put (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (i : Usize) (fresh : Bool) :
    core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | add {d : Usize} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply} (isFresh : fresh = true)
      (add : responder.resolve.Server.add MI s reply .Answer i .Own = ok (.Ok d, s1, reply1)) :
      Put MI s reply i fresh (.Ok ()) s1 reply1
  | addFull {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply} (isFresh : fresh = true)
      (add : responder.resolve.Server.add MI s reply .Answer i .Own = ok (.Err (), s1, reply1)) :
      Put MI s reply i fresh (.Err ()) s1 reply1
  | once {r : core.result.Result Unit responder.resolve.Full} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply} (notFresh : fresh = false)
      (once : responder.resolve.Server.add_once MI s reply i = ok (r, s1, reply1)) :
      Put MI s reply i fresh r s1 reply1

/-- The walk over the zone rows from `i`, `added` the records put so far. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (z at_ : Usize) (qtype : Std.U16) (fresh : Bool) :
    responder.Server M Z R B O S X → responder.write.Reply → I32 → Usize →
      core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | pass {s s' : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
      {added : I32} {i i1 : Usize} {row : responder.RecordRow}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      (cell : At MI s z at_ qtype i row false) (step : i1.val = i.val + 1)
      (rest : Walk MI z at_ qtype fresh s reply added i1 res s' reply') :
      Walk MI z at_ qtype fresh s reply added i res s' reply'
  | put {s s1 s' : responder.Server M Z R B O S X} {reply reply1 reply' : responder.write.Reply}
      {added added1 : I32} {i i1 : Usize} {row : responder.RecordRow}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      (cell : At MI s z at_ qtype i row true) (put : Put MI s reply i fresh (.Ok ()) s1 reply1)
      (count : added1.val = added.val + 1) (step : i1.val = i.val + 1)
      (rest : Walk MI z at_ qtype fresh s1 reply1 added1 i1 res s' reply') :
      Walk MI z at_ qtype fresh s reply added i res s' reply'
  | full {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {added : I32} {i : Usize} {row : responder.RecordRow}
      (cell : At MI s z at_ qtype i row true) (put : Put MI s reply i fresh (.Err ()) s1 reply1) :
      Walk MI z at_ qtype fresh s reply added i (.Err ()) s1 reply1
  | nodata {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply} {i : Usize}
      {r : core.result.Result Unit responder.resolve.Full} (past : s.records_len.val ≤ i.val)
      (neg : responder.resolve.Server.negative MI s reply z responder.write.NOERROR =
        ok (r, s1, reply1)) :
      Walk MI z at_ qtype fresh s reply 0#i32 i (doneOr r) s1 reply1
  | answered {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {added : I32} {i : Usize} {r : core.result.Result Unit responder.resolve.Full}
      (past : s.records_len.val ≤ i.val) (some : added ≠ 0#i32)
      (addl : responder.resolve.Server.additional MI s reply = ok (r, s1, reply1)) :
      Walk MI z at_ qtype fresh s reply added i (doneOr r) s1 reply1

/-- What a run of `node` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len : Usize) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | cname {b : Bool} {st : Slice U8} {c d : Usize} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply} {row : responder.RecordRow}
      (beside : responder.resolve.Server.beside_answers MI s z at_ reply.qtype = ok b)
      (wanted : cnameWanted reply.qtype b = true)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (first : responder.store.Server.first_at MI s z st at_ (some responder.store.CNAME) = ok (some c))
      (add : responder.resolve.Server.add MI s reply .Answer c .Own = ok (.Ok d, s1, reply1))
      (read : responder.store.Server.record MI s1 c = ok row) :
      Run MI s reply z at_ len (.Ok (.Next d row.data_len)) s1 reply1
  | cnameFull {b : Bool} {st : Slice U8} {c : Usize} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply}
      (beside : responder.resolve.Server.beside_answers MI s z at_ reply.qtype = ok b)
      (wanted : cnameWanted reply.qtype b = true)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (first : responder.store.Server.first_at MI s z st at_ (some responder.store.CNAME) = ok (some c))
      (add : responder.resolve.Server.add MI s reply .Answer c .Own = ok (.Err (), s1, reply1)) :
      Run MI s reply z at_ len (.Err ()) s1 reply1
  | noCname {b : Bool} {st : Slice U8} {w : Std.U16}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (beside : responder.resolve.Server.beside_answers MI s z at_ reply.qtype = ok b)
      (wanted : cnameWanted reply.qtype b = true)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (first : responder.store.Server.first_at MI s z st at_ (some responder.store.CNAME) = ok none)
      (answered : responder.resolve.Server.answered_type MI s reply z at_ = ok w)
      (walk : Walk MI z at_ w (reply.answers = 0#usize) s reply 0#i32 0#usize res s' reply') :
      Run MI s reply z at_ len res s' reply'
  | data {b : Bool} {w : Std.U16}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (beside : responder.resolve.Server.beside_answers MI s z at_ reply.qtype = ok b)
      (notWanted : cnameWanted reply.qtype b = false)
      (answered : responder.resolve.Server.answered_type MI s reply z at_ = ok w)
      (walk : Walk MI z at_ w (reply.answers = 0#usize) s reply 0#i32 0#usize res s' reply') :
      Run MI s reply z at_ len res s' reply'

variable {MI : responder.Memory M Z R B O S X}

theorem of_walk0 {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ : Usize}
    {qtype : Std.U16} {fresh : Bool} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (walk : Walk MI z at_ qtype fresh s reply added i res s' reply') :
    responder.resolve.Server.node_loop0 MI s reply z at_ fresh qtype added i = ok (res, s', reply') := by
  induction walk with
  | @pass s s' reply reply' added i i1 row res cell step rest ih =>
    unfold responder.resolve.Server.node_loop0
    cases cell with
    | untaken lt read selects untaken =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok, untaken, Bool.false_eq_true]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok, taken, octets, view, owner,
        Bool.false_eq_true]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @put s s1 s' reply reply1 reply' added added1 i i1 row res cell put count step rest ih =>
    unfold responder.resolve.Server.node_loop0
    cases cell with
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok, taken, octets, view, owner]
      cases put with
      | add isFresh add =>
        subst isFresh
        simp only [↓reduceIte, add, bind_ok, uncurry_apply_pair, branch_ok]
        rw [i32_add_eq_of_val (by simp; omega), bind_ok, add_eq_of_val (by simp; omega), bind_ok]
        exact ih
      | once notFresh once =>
        subst notFresh
        simp only [Bool.false_eq_true, ↓reduceIte, once, bind_ok, uncurry_apply_pair,
          branch_ok]
        rw [i32_add_eq_of_val (by simp; omega), bind_ok, add_eq_of_val (by simp; omega), bind_ok]
        exact ih
  | @full s s1 reply reply1 added i row cell put =>
    unfold responder.resolve.Server.node_loop0
    cases cell with
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok, taken, octets, view, owner]
      cases put with
      | addFull isFresh add =>
        subst isFresh
        simp only [↓reduceIte, add, bind_ok, uncurry_apply_pair, branch_err, residual_err]
      | once notFresh once =>
        subst notFresh
        simp only [Bool.false_eq_true, ↓reduceIte, once, bind_ok, uncurry_apply_pair,
          branch_err, residual_err]
  | @nodata s s1 reply reply1 i r past neg =>
    unfold responder.resolve.Server.node_loop0
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte, neg, bind_ok, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]
  | @answered s s1 reply reply1 added i r past some addl =>
    unfold responder.resolve.Server.node_loop0
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte, eq_false some, addl, bind_ok, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]

theorem to_walk0 {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ : Usize}
    {qtype : Std.U16} {fresh : Bool} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.node_loop0 MI s reply z at_ fresh qtype added i = ok (res, s', reply')) :
    Walk MI z at_ qtype fresh s reply added i res s' reply' := by
  unfold responder.resolve.Server.node_loop0 at h
  split at h
  · rename_i lt
    have lt' : i.val < s.records_len.val := by scalar_tac
    obtain ⟨row, read, h⟩ := bind_inv h
    obtain ⟨sel, selects, h⟩ := bind_inv h
    cases ht : ((row.zone = z) && sel)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_inv h
      have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
      exact .pass (.untaken lt' read selects ht) step (to_walk0 h)
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨o, octets, h⟩ := bind_inv h
      obtain ⟨st, view, h⟩ := bind_inv h
      obtain ⟨bo, owner, h⟩ := bind_inv h
      cases bo
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_inv h
        have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
        exact .pass (.taken lt' read selects ht octets view owner) step (to_walk0 h)
      · simp only [↓reduceIte] at h
        have cell : At MI s z at_ qtype i row true := .taken lt' read selects ht octets view owner
        cases fresh
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
          have once := hbind.run; have h := hbind.rest
          simp only [uncurry_apply_pair] at h
          cases ra with
          | Ok u =>
            cases u
            simp only [branch_ok, bind_ok] at h
            obtain ⟨added1, ha1, h⟩ := bind_inv h
            obtain ⟨i1, hi1, h⟩ := bind_inv h
            have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
            exact .put cell (.once rfl once) (by have := i32_add_val ha1; simpa using this) step
              (to_walk0 h)
          | Err u =>
            cases u
            simp only [branch_err, bind_ok, residual_err] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .full cell (.once rfl once)
        · simp only [↓reduceIte] at h
          obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
          have add := hbind.run; have h := hbind.rest
          simp only [uncurry_apply_pair] at h
          cases ra with
          | Ok d =>
            simp only [branch_ok, bind_ok] at h
            obtain ⟨added1, ha1, h⟩ := bind_inv h
            obtain ⟨i1, hi1, h⟩ := bind_inv h
            have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
            exact .put cell (.add rfl add) (by have := i32_add_val ha1; simpa using this) step
              (to_walk0 h)
          | Err u =>
            cases u
            simp only [branch_err, bind_ok, residual_err] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .full cell (.addFull rfl add)
  · rename_i ge
    have past : s.records_len.val ≤ i.val := by scalar_tac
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

theorem of_walk1 {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ : Usize}
    {qtype : Std.U16} {fresh : Bool} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (walk : Walk MI z at_ qtype fresh s reply added i res s' reply') :
    responder.resolve.Server.node_loop1 MI s reply z at_ fresh qtype added i = ok (res, s', reply') := by
  induction walk with
  | @pass s s' reply reply' added i i1 row res cell step rest ih =>
    unfold responder.resolve.Server.node_loop1
    cases cell with
    | untaken lt read selects untaken =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok, untaken, Bool.false_eq_true]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok, taken, octets, view, owner,
        Bool.false_eq_true]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @put s s1 s' reply reply1 reply' added added1 i i1 row res cell put count step rest ih =>
    unfold responder.resolve.Server.node_loop1
    cases cell with
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok, taken, octets, view, owner]
      cases put with
      | add isFresh add =>
        subst isFresh
        simp only [↓reduceIte, add, bind_ok, uncurry_apply_pair, branch_ok]
        rw [i32_add_eq_of_val (by simp; omega), bind_ok, add_eq_of_val (by simp; omega), bind_ok]
        exact ih
      | once notFresh once =>
        subst notFresh
        simp only [Bool.false_eq_true, ↓reduceIte, once, bind_ok, uncurry_apply_pair,
          branch_ok]
        rw [i32_add_eq_of_val (by simp; omega), bind_ok, add_eq_of_val (by simp; omega), bind_ok]
        exact ih
  | @full s s1 reply reply1 added i row cell put =>
    unfold responder.resolve.Server.node_loop1
    cases cell with
    | taken lt read selects taken octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, selects, bind_ok, taken, octets, view, owner]
      cases put with
      | addFull isFresh add =>
        subst isFresh
        simp only [↓reduceIte, add, bind_ok, uncurry_apply_pair, branch_err, residual_err]
      | once notFresh once =>
        subst notFresh
        simp only [Bool.false_eq_true, ↓reduceIte, once, bind_ok, uncurry_apply_pair,
          branch_err, residual_err]
  | @nodata s s1 reply reply1 i r past neg =>
    unfold responder.resolve.Server.node_loop1
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte, neg, bind_ok, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]
  | @answered s s1 reply reply1 added i r past some addl =>
    unfold responder.resolve.Server.node_loop1
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte, eq_false some, addl, bind_ok, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]

theorem to_walk1 {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ : Usize}
    {qtype : Std.U16} {fresh : Bool} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.node_loop1 MI s reply z at_ fresh qtype added i = ok (res, s', reply')) :
    Walk MI z at_ qtype fresh s reply added i res s' reply' := by
  unfold responder.resolve.Server.node_loop1 at h
  split at h
  · rename_i lt
    have lt' : i.val < s.records_len.val := by scalar_tac
    obtain ⟨row, read, h⟩ := bind_inv h
    obtain ⟨sel, selects, h⟩ := bind_inv h
    cases ht : ((row.zone = z) && sel)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_inv h
      have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
      exact .pass (.untaken lt' read selects ht) step (to_walk1 h)
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨o, octets, h⟩ := bind_inv h
      obtain ⟨st, view, h⟩ := bind_inv h
      obtain ⟨bo, owner, h⟩ := bind_inv h
      cases bo
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_inv h
        have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
        exact .pass (.taken lt' read selects ht octets view owner) step (to_walk1 h)
      · simp only [↓reduceIte] at h
        have cell : At MI s z at_ qtype i row true := .taken lt' read selects ht octets view owner
        cases fresh
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
          have once := hbind.run; have h := hbind.rest
          simp only [uncurry_apply_pair] at h
          cases ra with
          | Ok u =>
            cases u
            simp only [branch_ok, bind_ok] at h
            obtain ⟨added1, ha1, h⟩ := bind_inv h
            obtain ⟨i1, hi1, h⟩ := bind_inv h
            have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
            exact .put cell (.once rfl once) (by have := i32_add_val ha1; simpa using this) step
              (to_walk1 h)
          | Err u =>
            cases u
            simp only [branch_err, bind_ok, residual_err] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .full cell (.once rfl once)
        · simp only [↓reduceIte] at h
          obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
          have add := hbind.run; have h := hbind.rest
          simp only [uncurry_apply_pair] at h
          cases ra with
          | Ok d =>
            simp only [branch_ok, bind_ok] at h
            obtain ⟨added1, ha1, h⟩ := bind_inv h
            obtain ⟨i1, hi1, h⟩ := bind_inv h
            have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
            exact .put cell (.add rfl add) (by have := i32_add_val ha1; simpa using this) step
              (to_walk1 h)
          | Err u =>
            cases u
            simp only [branch_err, bind_ok, residual_err] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .full cell (.addFull rfl add)
  · rename_i ge
    have past : s.records_len.val ≤ i.val := by scalar_tac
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

private theorem wanted_eq (qtype : Std.U16) (b : Bool) :
    (((qtype != responder.store.CNAME) && (qtype != responder.resolve.ANY)) && (¬ b)) =
      cnameWanted qtype b := rfl

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply z at_ len res s' reply') :
    responder.resolve.Server.node MI s reply z at_ len = ok (res, s', reply') := by
  unfold responder.resolve.Server.node
  match run with
  | .cname (beside := beside) (wanted := wanted) (view := view) (first := first) (add := add) (read := read) .. =>
    rw [beside, bind_ok, wanted_eq, wanted]
    simp only [↓reduceIte, view, first, bind_ok, add, uncurry_apply_pair, branch_ok, read]
  | .cnameFull (beside := beside) (wanted := wanted) (view := view) (first := first) (add := add) .. =>
    rw [beside, bind_ok, wanted_eq, wanted]
    simp only [↓reduceIte, view, first, bind_ok, add, uncurry_apply_pair, branch_err, residual_err]
  | .noCname (beside := beside) (wanted := wanted) (view := view) (first := first)
      (answered := answered) (walk := walk) .. =>
    rw [beside, bind_ok, wanted_eq, wanted]
    simp only [↓reduceIte, view, first, answered, bind_ok]
    exact of_walk0 walk
  | .data (beside := beside) (notWanted := notWanted) (answered := answered) (walk := walk) .. =>
    rw [beside, bind_ok, wanted_eq, notWanted]
    simp only [Bool.false_eq_true, ↓reduceIte, answered, bind_ok]
    exact of_walk1 walk

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.node MI s reply z at_ len = ok (res, s', reply')) :
    Run MI s reply z at_ len res s' reply' := by
  unfold responder.resolve.Server.node at h
  obtain ⟨b, beside, h⟩ := bind_inv h
  rw [wanted_eq] at h
  cases hw : cnameWanted reply.qtype b
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨w, answered, h⟩ := bind_inv h
    exact .data beside hw answered (to_walk1 h)
  · simp only [hw, ↓reduceIte] at h
    obtain ⟨st, view, h⟩ := bind_inv h
    obtain ⟨o, first, h⟩ := bind_inv h
    cases o with
    | none =>
      simp only at h
      obtain ⟨w, answered, h⟩ := bind_inv h
      exact .noCname beside hw view first answered (to_walk0 h)
    | some c =>
      simp only at h
      obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
      have add := hbind.run; have h := hbind.rest
      simp only [uncurry_apply_pair] at h
      cases ra with
      | Ok d =>
        simp only [branch_ok, bind_ok] at h
        obtain ⟨row, read, h⟩ := bind_inv h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .cname beside hw view first add read
      | Err u =>
        cases u
        simp only [branch_err, bind_ok, residual_err] at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .cnameFull beside hw view first add

/-- A zone row the walk reads is a row in use. -/
theorem At.lt {s : responder.Server M Z R B O S X} {z at_ : Usize} {qtype : Std.U16} {i : Usize}
    {row : responder.RecordRow} {b : Bool} (h : At MI s z at_ qtype i row b) : i.val < s.records_len.val := by
  cases h with
  | untaken lt => exact lt
  | taken lt => exact lt

/-- The walk never goes on to another name. -/
theorem Walk.not_next {z at_ : Usize} {qtype : Std.U16} {fresh : Bool} {s : responder.Server M Z R B O S X}
    {reply : responder.write.Reply} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (w : Walk MI z at_ qtype fresh s reply added i res s' reply') :
    ∀ a l, res ≠ .Ok (.Next a l) := by
  induction w with
  | pass cell step rest ih => exact ih
  | put cell put count step rest ih => exact ih
  | full cell put => intro a l h; cases h
  | @nodata s s1 reply reply1 i r past neg =>
    intro a l h; cases r <;> simp [doneOr] at h
  | @answered s s1 reply reply1 added i r past some addl =>
    intro a l h; cases r <;> simp [doneOr] at h

end Node

/-- The effect lemma of `node`. -/
theorem node_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len : Usize)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.node MI s reply z at_ len = ok (res, s', reply') ↔
      Node.Run MI s reply z at_ len res s' reply' :=
  ⟨Node.to_run, Node.of_run⟩

end DnsEffect.Responder.Resolve
