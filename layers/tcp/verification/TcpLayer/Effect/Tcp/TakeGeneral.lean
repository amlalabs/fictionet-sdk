import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock

/-! # `Tcp::take_general`, the one place proofs read it

`take_general` is the general arrival path: it steps the host clock, decodes
the segment, drops a SYN the host ignores, finds the row the segment is for
(ticking that row's timers first, and finding again if the tick closed it),
refuses the segment when the reset ring is full and the row would owe a
reset, then runs the row's arrival and owes the reply it gives.

`take_general_effect` states what a run of it does as `Run`: one constructor
per outcome, each naming the calls the run made and what they answered. It
is the only proof that unfolds `Tcp.take_general`. A proof that needs a
run's result builds the `Run` from the facts it has
(`(take_general_effect mem).mpr (.kept clock decode seg keep found)`); a proof
that starts from a run reads the facts off it
(`cases (take_general_effect mem).mp run`). A change to how the Rust body is
written changes this file; a change to what it does changes the constructor
that says so, and the proofs that build or read that constructor.

The four copies of the row's arrival in the translation (Aeneas inlines the
tail after each way of finding the row) are one `AtRow`/`Arrive` here.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakeGeneral

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The TSval of the segment's TSopt, which a reset it causes echoes (`0`
without one, RFC 7323 §4.2). -/
def stampEcr (sg : arrive.Seg) : U32 :=
  match sg.stamps with
  | none => 0#u32
  | some (v, _) => v

/-- The marks of the reset a row owes after an arrival: none for a row left
`CLOSED` or `LISTEN`, else the row's TOS, hop limit and TSval. -/
inductive ResetFields (row : conn.Conn Bf Rn) : U8 → Option U8 → U32 → Prop
  | quiet (state : row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen) :
      ResetFields row 0#u8 none 0#u32
  | live {tos : U8} {tsVal : U32}
      (closed : row.incarnation.state ≠ .Closed) (listen : row.incarnation.state ≠ .Listen)
      (readTos : conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row 0#u64 0#u64 arrive.RST = ok tos)
      (readTsVal : conn.Conn.reset_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok tsVal) :
      ResetFields row tos row.settings.hop_limit tsVal

/-- A row the arrival took from `SYN-RECEIVED` back to `LISTEN` settles its
port's listeners (`settle_listen`); after any other arrival the host stays. -/
inductive Settle (h : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row row' : conn.Conn Bf Rn) :
    Tcp M Bf Rn Rw Ow → Prop
  | stay (notRelisten : ¬ (row.incarnation.state = .SynReceived ∧
        row'.incarnation.state = .Listen)) :
      Settle h at_ row row' h
  | relisten {closed : Bool} {h' : Tcp M Bf Rn Rw Ow}
      (synReceived : row.incarnation.state = .SynReceived)
      (listen : row'.incarnation.state = .Listen)
      (settle : Tcp.settle_listen mem h at_ = ok (closed, h')) :
      Settle h at_ row row' h'

/-- The reply the row gave is owed: nothing for no reply, else the reset is
pushed with `owe_with_ts`. -/
inductive Owe (h : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (reply : arrive.Reply)
    (tos : U8) (hop : Option U8) (tsVal : U32) : Tcp M Bf Rn Rw Ow → Prop
  | none (noReply : reply = .None) : Owe h network decoded sg reply tos hop tsVal h
  | reset {ends : conn.Ends} {h' : Tcp M Bf Rn Rw Ow} (replied : reply ≠ .None)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (owe : Tcp.owe_with_ts mem h ends reply tos hop sg.stamps.isSome tsVal (stampEcr sg) = ok h') :
      Owe h network decoded sg reply tos hop tsVal h'

/-- The row at `at_` takes the segment: `arrive_row_with` on it, the row
written back, listeners settled, its report flag raised, its reply owed. -/
inductive Arrive (h : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool) (eff : U64) :
    Tcp M Bf Rn Rw Ow → Prop
  | vacant {back : Option (conn.Conn Bf Rn) → Rw}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at_ = ok (none, back)) :
      Arrive h at_ network bytes decoded sg ce eff { h with rows := back none }
  | live {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      {reply : arrive.Reply} {tos : U8} {hop : Option U8} {tsVal : U32}
      {settled owed : Tcp M Bf Rn Rw Ow}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at_ = ok (some row, back))
      (arrived : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row h.key decoded sg bytes network
        decoded.fields.source_port decoded.fields.destination_port ce eff = ok (reply, row'))
      (fields : ResetFields mem row' tos hop tsVal)
      (settle : Settle mem { h with rows := back (some row') } at_ row row' settled)
      (owe : Owe mem (if row'.reports.pending then { settled with reports_owed := true } else settled)
        network decoded sg reply tos hop tsVal owed) :
      Arrive h at_ network bytes decoded sg ce eff owed

/-- The segment at the row `at_` the host found for it: refused while the
reset ring is full and the row (or, for a SYN, its listener) would owe a
reset, else taken by the row. -/
inductive AtRow (h : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool) (eff : U64) :
    Arrived → Tcp M Bf Rn Rw Ow → Prop
  | refused {owed : Slice Owed}
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (full : h.owed_len = Slice.len owed)
      (wouldReset : Tcp.row_would_owe_reset mem h at_ sg = ok true) :
      AtRow h at_ network bytes decoded sg ce eff .Untaken h
  | refusedSyn {owed : Slice Owed}
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (full : h.owed_len = Slice.len owed)
      (noRowReset : Tcp.row_would_owe_reset mem h at_ sg = ok false)
      (wouldReset : Tcp.listen_syn_would_owe_reset mem h at_ sg decoded.options.mss = ok true) :
      AtRow h at_ network bytes decoded sg ce eff .Untaken h
  | taken {owed : Slice Owed} {h' : Tcp M Bf Rn Rw Ow}
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (room : h.owed_len = Slice.len owed →
        Tcp.row_would_owe_reset mem h at_ sg = ok false ∧
        Tcp.listen_syn_would_owe_reset mem h at_ sg decoded.options.mss = ok false)
      (arrive : Arrive mem h at_ network bytes decoded sg ce eff h') :
      AtRow h at_ network bytes decoded sg ce eff (.Row at_) h'

/-- The decoded segment on the host `s1` (clock stepped to `eff`): no row,
so `Untaken` or a reset owed; or the row `find_for` names, after its tick,
or the row found again when the tick closed it. -/
inductive Found (s1 : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (ce : Bool) (eff : U64) : Arrived → Tcp M Bf Rn Rw Ow → Prop
  | untaken {owed : Slice Owed}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s1.owed = ok owed)
      (full : s1.owed_len = Slice.len owed) :
      Found s1 network bytes decoded sg ce eff .Untaken s1
  | closed {owed : Slice Owed} {ends : conn.Ends} {reply : arrive.Reply} {s2 : Tcp M Bf Rn Rw Ow}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s1.owed = ok owed)
      (room : s1.owed_len ≠ Slice.len owed)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (resetFor : arrive.reset_for sg = ok reply)
      (owe : Tcp.owe_with_ts mem s1 ends reply 0#u8 none sg.stamps.isSome 0#u32 (stampEcr sg) =
        ok s2) :
      Found s1 network bytes decoded sg ce eff .Closed s2
  | row {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (false, s2))
      (atRow : AtRow mem s2 at_ network bytes decoded sg ce eff r s') :
      Found s1 network bytes decoded sg ce eff r s'
  | gone {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {owed : Slice Owed} {rst : Bool}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
      (readRst : arrive.has sg.flags arrive.RST = ok rst)
      (full : s2.owed_len = Slice.len owed) (noRst : rst = false) :
      Found s1 network bytes decoded sg ce eff .Untaken s2
  | goneClosed {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {owed : Slice Owed} {rst : Bool}
      {ends : conn.Ends} {reply : arrive.Reply} {s3 : Tcp M Bf Rn Rw Ow}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
      (readRst : arrive.has sg.flags arrive.RST = ok rst)
      (room : ¬ (s2.owed_len = Slice.len owed ∧ rst = false))
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (resetFor : arrive.reset_for sg = ok reply)
      (owe : Tcp.owe_with_ts mem s2 ends reply 0#u8 none sg.stamps.isSome 0#u32 (stampEcr sg) =
        ok s3) :
      Found s1 network bytes decoded sg ce eff .Closed s3
  | moved {at_ at2 : Usize} {s2 : Tcp M Bf Rn Rw Ow} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at2))
      (atRow : AtRow mem s2 at2 network bytes decoded sg ce eff r s') :
      Found s1 network bytes decoded sg ce eff r s'

/-- What a run of `take_general` on the host `s` at `now` answered: the host
clock stepped (`step_clock`), then a segment that does not decode is dropped,
a SYN the host ignores is ignored, and any other segment goes to `Found`. -/
inductive Run (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) : Arrived → Tcp M Bf Rn Rw Ow → Prop
  | dropped {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {err : fictionet_proto_tcp.segment.DecodeError}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Err err)) :
      Run s network bytes syns ce now .Dropped s1
  | ignored {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sg : arrive.Seg}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
      (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
      (ignore : syn_ignored sg.flags syns network = ok true) :
      Run s network bytes syns ce now .Ignored s1
  | kept {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sg : arrive.Seg} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
      (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
      (keep : syn_ignored sg.flags syns network = ok false)
      (found : Found mem s1 network bytes decoded sg ce eff r s') :
      Run s network bytes syns ce now r s'

private theorem ok_inj' {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

private theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-! The translation's matches on a row's state and on a reply, in closed form. -/

private def synReceivedFlag : conn.State → Bool
  | .SynReceived => true
  | _ => false

private def quietFlag : conn.State → Bool
  | .Closed => true
  | .Listen => true
  | _ => false

private def listenFlag : conn.State → Bool
  | .Listen => true
  | _ => false

private def replyNone : arrive.Reply → Bool
  | .None => true
  | _ => false

set_option linter.auxLemma false in
private theorem match_syn (st : conn.State) :
    Tcp.tick_row_for_take.match_3 (fun _ => Result (conn.State × Bool)) st
      (fun _ => ok (.Closed, false)) (fun _ => ok (.Listen, false)) (fun _ => ok (.SynSent, false))
      (fun _ => ok (.SynReceived, true)) (fun _ => ok (.Established, false))
      (fun _ => ok (.FinWait1, false)) (fun _ => ok (.FinWait2, false))
      (fun _ => ok (.CloseWait, false)) (fun _ => ok (.Closing, false))
      (fun _ => ok (.LastAck, false)) (fun _ => ok (.TimeWait, false)) =
    ok (st, synReceivedFlag st) := by
  cases st <;> rfl

set_option linter.auxLemma false in
private theorem match_quiet (st : conn.State) :
    Tcp.tick_row_for_take.match_3 (fun _ => Result (conn.State × Bool)) st
      (fun _ => ok (.Closed, true)) (fun _ => ok (.Listen, true)) (fun _ => ok (.SynSent, false))
      (fun _ => ok (.SynReceived, false)) (fun _ => ok (.Established, false))
      (fun _ => ok (.FinWait1, false)) (fun _ => ok (.FinWait2, false))
      (fun _ => ok (.CloseWait, false)) (fun _ => ok (.Closing, false))
      (fun _ => ok (.LastAck, false)) (fun _ => ok (.TimeWait, false)) =
    ok (st, quietFlag st) := by
  cases st <;> rfl

set_option linter.auxLemma false in
private theorem match_listen (st : conn.State) :
    Tcp.tick_row_for_take.match_3 (fun _ => Result Bool) st
      (fun _ => ok false) (fun _ => ok true) (fun _ => ok false) (fun _ => ok false)
      (fun _ => ok false) (fun _ => ok false) (fun _ => ok false) (fun _ => ok false)
      (fun _ => ok false) (fun _ => ok false) (fun _ => ok false) =
    ok (listenFlag st) := by
  cases st <;> rfl

set_option linter.auxLemma false in
private theorem match_reply (reply : arrive.Reply) :
    Tcp.take_general.match_10 (fun _ => Result Bool) reply
      (fun _ => ok true) (fun _ => ok false) (fun _ => ok false) = ok (replyNone reply) := by
  cases reply <;> rfl

private theorem quietFlag_iff (st : conn.State) :
    quietFlag st = true ↔ (st = .Closed ∨ st = .Listen) := by
  cases st <;> simp [quietFlag]

private theorem relisten_iff (a b : conn.State) :
    (synReceivedFlag a && listenFlag b) = true ↔ (a = .SynReceived ∧ b = .Listen) := by
  cases a <;> cases b <;> simp [synReceivedFlag, listenFlag]

private theorem replyNone_iff (reply : arrive.Reply) : replyNone reply = true ↔ reply = .None := by
  cases reply <;> simp [replyNone]

private theorem row_eta (row : conn.Conn Bf Rn) :
    ({ row with incarnation.state := row.incarnation.state } : conn.Conn Bf Rn) = row := rfl

private theorem row_settings_eta (row : conn.Conn Bf Rn) :
    ({ row with settings := row.settings } : conn.Conn Bf Rn) = row := rfl

private theorem seg_eta (sg : arrive.Seg) : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl

set_option hygiene false in
/-- The end of the row arrival: the reply owed, after the report flag. -/
local macro "owe_mpr" : tactic => `(tactic| (
    cases pending : row'.reports.pending <;>
      simp only [pending, Bool.false_eq_true, ↓reduceIte, bind_ok] at owe ⊢ <;>
      rw [match_reply, bind_ok] <;>
      cases owe with
      | none noReply =>
        subst noReply
        simp only [replyNone, ↓reduceIte]
      | reset replied readEnds owe =>
        have flag : replyNone reply = false := by
          cases h : replyNone reply
          · rfl
          · exact absurd ((replyNone_iff _).1 h) replied
        simp only [flag, Bool.false_eq_true, ↓reduceIte]
        rw [readEnds, bind_ok]
        simp only [stampEcr, Option.isSome_none, Option.isSome_some] at owe
        rw [owe, bind_ok]))

set_option hygiene false in
/-- The row arrival after the reset marks: listeners settled, then `owe_mpr`. -/
local macro "settle_mpr" : tactic => `(tactic| (
    rw [match_listen, bind_ok]
    simp only [bind_ok, uncurry_apply_pair]
    cases settle with
    | stay notRelisten =>
      have flag : (synReceivedFlag row.incarnation.state && listenFlag row'.incarnation.state) = false := by
        cases h : (synReceivedFlag row.incarnation.state && listenFlag row'.incarnation.state)
        · rfl
        · exact absurd ((relisten_iff _ _).1 h) notRelisten
      simp only [flag, Bool.false_eq_true, ↓reduceIte, bind_ok]
      owe_mpr
    | relisten synReceived listen settle =>
      have flag : (synReceivedFlag row.incarnation.state && listenFlag row'.incarnation.state) = true :=
        (relisten_iff _ _).2 ⟨synReceived, listen⟩
      simp only [flag, ↓reduceIte]
      rw [settle, bind_ok]
      simp only [uncurry_apply_pair, bind_ok]
      owe_mpr))

set_option hygiene false in
/-- From an `Arrive`, the translation's row arrival answers its host. -/
local macro "arrive_mpr" : tactic => `(tactic| (
    cases arrive with
    | vacant slot =>
      rw [slot, bind_ok]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      try rw [match_reply, bind_ok]
      try simp only [replyNone, ↓reduceIte]
    | @live row row' back reply tos hop tsVal settled owed slot arrived fields settle owe =>
      rw [slot, bind_ok]
      simp only [uncurry_apply_pair]
      rw [match_syn, bind_ok]
      simp only [uncurry_apply_pair]
      rw [row_eta, arrived, bind_ok]
      simp only [uncurry_apply_pair]
      rw [match_quiet, bind_ok]
      simp only [uncurry_apply_pair]
      cases fields with
      | quiet state =>
        have quiet : quietFlag row'.incarnation.state = true := (quietFlag_iff _).2 state
        simp only [quiet, ↓reduceIte, bind_ok, uncurry_apply_pair]
        settle_mpr
      | live closed listen readTos readTsVal =>
        have quiet : quietFlag row'.incarnation.state = false := by
          cases flag : quietFlag row'.incarnation.state
          · rfl
          · rcases (quietFlag_iff _).1 flag with h | h
            · exact absurd h closed
            · exact absurd h listen
        simp only [quiet, Bool.false_eq_true, ↓reduceIte]
        rw [readTos, bind_ok, readTsVal, bind_ok, bind_ok]
        simp only [uncurry_apply_pair]
        settle_mpr))

set_option hygiene false in
/-- From an `AtRow`, the translation's reset-ring check and row arrival answer. -/
local macro "at_row_mpr" : tactic => `(tactic| (
    cases atRow with
    | refused view full wouldReset =>
      rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]; rw [wouldReset, bind_ok]
      simp only [↓reduceIte]
    | refusedSyn view full noRowReset wouldReset =>
      rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]; rw [noRowReset, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [wouldReset, bind_ok]; simp only [↓reduceIte]
    | @taken owed h' view room arrive =>
      rw [view, bind_ok]
      by_cases full : s2.owed_len = Slice.len owed
      · obtain ⟨noRow, noSyn⟩ := room full
        simp only [eq_true full, ↓reduceIte]; rw [noRow, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [noSyn, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        arrive_mpr
      · simp only [eq_false full, ↓reduceIte]
        arrive_mpr))

set_option hygiene false in
/-- From a `Found`, the translation past the segment's timestamps answers. -/
local macro "found_mpr" : tactic => `(tactic| (
    cases found with
    | untaken find view full =>
      rw [find, bind_ok]; simp only []; rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]
    | closed find view room readEnds resetFor owe =>
      rw [find, bind_ok]; simp only []; rw [view, bind_ok]
      simp only [eq_false room, ↓reduceIte]
      simp only [stampEcr, Option.isSome_none, Option.isSome_some] at owe
      rw [readEnds, bind_ok, resetFor, bind_ok, owe, bind_ok]
    | @row at_ s2 r s' find tick atRow =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      at_row_mpr
    | gone find tick findAgain view readRst full noRst =>
      subst noRst
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [view, bind_ok, readRst, bind_ok]
      simp only [full, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true,
        not_false_eq_true, decide_not, ↓reduceIte]
    | @goneClosed at_ s2 owed rst ends reply s3 find tick findAgain view readRst room readEnds resetFor owe =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [view, bind_ok, readRst, bind_ok]
      have refuse : (decide (s2.owed_len = Slice.len owed) && decide (¬ rst = true)) = false := by
        revert room; cases rst <;> by_cases h : s2.owed_len = Slice.len owed <;> simp [h]
      simp only [refuse, Bool.false_eq_true, ↓reduceIte]
      simp only [stampEcr, Option.isSome_none, Option.isSome_some] at owe
      rw [readEnds, bind_ok, resetFor, bind_ok, owe, bind_ok]
    | @moved at_ at2 s2 r s' find tick findAgain atRow =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []
      at_row_mpr))

/-- A `Run` is a run of `take_general`. -/
theorem of_run {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now : U64} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
    (run : Run mem s network bytes syns ce now r s') :
    Tcp.take_general mem s network bytes syns ce now = ok (r, s') := by
  unfold Tcp.take_general
  cases run with
  | dropped clock decode => simp only [clock, decode, bind_ok]; rfl
  | ignored clock decode seg ignore => simp only [clock, decode, seg, ignore, bind_ok, ↓reduceIte]; rfl
  | @kept eff s1 decoded sg r s' clock decode seg keep found =>
    simp only [clock, decode, seg, keep, bind_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨sq, sa, sf, sw, su, sat, stx, sst⟩ := sg
    cases sst with
    | none =>
      simp only [bind_ok, uncurry_apply_pair]
      found_mpr
    | some p =>
      obtain ⟨v, e⟩ := p
      simp only [bind_ok, uncurry_apply_pair]
      found_mpr

private theorem pair_ok {α β : Type} {a c : α} {b d : β} (h : (ok (a, b) : Result (α × β)) = ok (c, d)) :
    a = c ∧ b = d := Prod.mk.inj (ok_inj' h)

set_option hygiene false in
/-- A run's reply owed, read back into `Owe`, and the row's `Arrive`. -/
local macro "owe_mp" : tactic => `(tactic| (
    cases pending : row'.reports.pending
    all_goals
      try simp only [pending, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      rw [match_reply, bind_ok] at h
      cases noReply : replyNone reply'
      · simp only [noReply, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨ends, readEnds, h⟩ := bind_inv h
        obtain ⟨owed', oweRun, h⟩ := bind_inv h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .taken view (by first | exact fun _ => ⟨wouldRun, synRun⟩ | exact fun hf => absurd hf full) (.live slot arrived fields settle (by
          simp only [pending, Bool.false_eq_true, ↓reduceIte]
          exact .reset (fun e => by rw [e] at noReply; cases noReply) readEnds
            (by simpa [stampEcr] using oweRun)))
      · simp only [noReply, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .taken view (by first | exact fun _ => ⟨wouldRun, synRun⟩ | exact fun hf => absurd hf full) (.live slot arrived fields settle (by
          simp only [pending, Bool.false_eq_true, ↓reduceIte]
          exact .none ((replyNone_iff _).1 noReply)))))

private theorem tuple7 {A B C D E F G : Type} {a a' : A} {b b' : B} {c c' : C} {d d' : D} {e e' : E}
    {f f' : F} {g g' : G} (h : (ok (a, b, c, d, e, f, g) : Result _) = ok (a', b', c', d', e', f', g')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' := by
  have := ok_inj' h
  simp only [Prod.mk.injEq] at this
  exact this

private theorem tuple4 {A B C D : Type} {a a' : A} {b b' : B} {c c' : C} {d d' : D}
    (h : (ok (a, b, c, d) : Result _) = ok (a', b', c', d')) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have := ok_inj' h
  simp only [Prod.mk.injEq] at this
  exact this

set_option hygiene false in
/-- A run's listener settlement, read back into `Settle`, then `owe_mp`. -/
local macro "settle_mp" : tactic => `(tactic| (
    cases relist : (synReceivedFlag row.incarnation.state && listenFlag row'.incarnation.state)
    · try simp only [relist, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      have settle : Settle mem { s2 with rows := back (some row') } at_ row row'
          { s2 with rows := back (some row') } :=
        .stay fun hc => by
          have flag := (relisten_iff _ _).2 hc
          rw [relist] at flag
          cases flag
      owe_mp
    · try simp only [relist, ↓reduceIte] at h
      obtain ⟨settled, settleRun, h⟩ := bind_inv h
      obtain ⟨⟨closed, settled'⟩, settleCall, settleRun⟩ := bind_inv settleRun
      try simp only [uncurry_apply_pair] at settleRun
      obtain rfl := ok_inj' settleRun
      try simp only [uncurry_apply_pair, bind_ok] at h
      obtain ⟨synReceived, listen⟩ := (relisten_iff _ _).1 relist
      have settle := Settle.relisten (mem := mem) (at_ := at_) synReceived listen settleCall
      owe_mp))

set_option hygiene false in
/-- A run's row arrival, read back into `Arrive`; closes `AtRow.taken`. -/
local macro "arrive_mp" : tactic => `(tactic| (
    obtain ⟨⟨o3, back⟩, slot, h⟩ := bind_inv h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨t, reply, reported, tos, hop, tsVal, relisten⟩, inner, h⟩ := bind_inv h
    try simp only [uncurry_apply_pair] at h
    cases o3 with
    | none =>
      try simp only [] at inner
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple7 inner
      try simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      try rw [match_reply, bind_ok] at h
      try simp only [replyNone, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := pair_ok h
      exact .taken view (by first | exact fun _ => ⟨wouldRun, synRun⟩ | exact fun hf => absurd hf full) (.vacant slot)
    | some row =>
      try simp only [] at inner
      rw [match_syn, bind_ok] at inner
      try simp only [uncurry_apply_pair] at inner
      rw [row_eta] at inner
      obtain ⟨⟨reply', row'⟩, arrived, inner⟩ := bind_inv inner
      try simp only [uncurry_apply_pair] at inner
      rw [match_quiet, bind_ok] at inner
      try simp only [uncurry_apply_pair] at inner
      obtain ⟨⟨settings', tos', hop', tsVal'⟩, marks, inner⟩ := bind_inv inner
      simp only [match_listen, bind_ok] at inner
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple7 inner
      cases quiet : quietFlag row'.incarnation.state
      · simp only [quiet, Bool.false_eq_true, ↓reduceIte] at marks
        obtain ⟨i2, readTos, marks⟩ := bind_inv marks
        obtain ⟨i3, readTsVal, marks⟩ := bind_inv marks
        obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 marks
        have fields := ResetFields.live (mem := mem) (row := row') (fun e => by rw [e] at quiet; cases quiet) (fun e => by rw [e] at quiet; cases quiet)
            readTos readTsVal
        settle_mp
      · simp only [quiet, ↓reduceIte] at marks
        obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 marks
        have fields := ResetFields.quiet (mem := mem) (row := row') ((quietFlag_iff _).1 quiet)
        settle_mp))

set_option hygiene false in
/-- A run past the row `find_for` named, read back into `AtRow`. -/
local macro "at_row_mp" : tactic => `(tactic| (
    obtain ⟨owed, view, h⟩ := bind_inv h
    by_cases full : s2.owed_len = Slice.len owed
    · try simp only [eq_true full, ↓reduceIte] at h
      obtain ⟨would, wouldRun, h⟩ := bind_inv h
      cases would with
      | true =>
        try simp only [↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .refused view full wouldRun
      | false =>
        try simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨synWould, synRun, h⟩ := bind_inv h
        cases synWould with
        | true =>
          try simp only [↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := pair_ok h
          exact .refusedSyn view full wouldRun synRun
        | false =>
          try simp only [Bool.false_eq_true, ↓reduceIte] at h
          arrive_mp
    · try simp only [eq_false full, ↓reduceIte] at h
      arrive_mp))

set_option hygiene false in
/-- A run past the segment's timestamps, read back into `Found`. -/
local macro "found_mp" : tactic => `(tactic| (
    obtain ⟨o1, find, h⟩ := bind_inv h
    cases o1 with
    | none =>
      try simp only [] at h
      obtain ⟨owed, view, h⟩ := bind_inv h
      by_cases full : s1.owed_len = Slice.len owed
      · try simp only [eq_true full, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .untaken find view full
      · try simp only [eq_false full, ↓reduceIte] at h
        obtain ⟨ends, readEnds, h⟩ := bind_inv h
        obtain ⟨reply, resetFor, h⟩ := bind_inv h
        obtain ⟨s2, oweRun, h⟩ := bind_inv h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .closed find view full readEnds resetFor (by simpa [stampEcr] using oweRun)
    | some at_ =>
      try simp only [] at h
      obtain ⟨⟨closed, s2⟩, tick, h⟩ := bind_inv h
      try simp only [uncurry_apply_pair] at h
      cases closed with
      | false =>
        try simp only [Bool.false_eq_true, ↓reduceIte] at h
        refine .row find tick ?_
        at_row_mp
      | true =>
        try simp only [↓reduceIte] at h
        obtain ⟨o2, findAgain, h⟩ := bind_inv h
        cases o2 with
        | none =>
          try simp only [] at h
          obtain ⟨owed, view, h⟩ := bind_inv h
          obtain ⟨rst, readRst, h⟩ := bind_inv h
          by_cases refuse : s2.owed_len = Slice.len owed ∧ rst = false
          · obtain ⟨full, noRst⟩ := refuse
            subst noRst
            try simp only [full, decide_true, decide_false, Bool.not_false, Bool.true_and,
              Bool.false_eq_true, not_false_eq_true, decide_not, ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := pair_ok h
            exact .gone find tick findAgain view readRst full rfl
          · have flag : (decide (s2.owed_len = Slice.len owed) && decide (¬ rst = true)) = false := by
              revert refuse; cases rst <;> by_cases e : s2.owed_len = Slice.len owed <;> simp [e]
            try simp only [flag, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨ends, readEnds, h⟩ := bind_inv h
            obtain ⟨reply, resetFor, h⟩ := bind_inv h
            obtain ⟨s3, oweRun, h⟩ := bind_inv h
            obtain ⟨rfl, rfl⟩ := pair_ok h
            exact .goneClosed find tick findAgain view readRst refuse readEnds resetFor
              (by simpa [stampEcr] using oweRun)
        | some at2 =>
          try simp only [] at h
          refine .moved find tick findAgain ?_
          obtain ⟨at_, rfl⟩ : ∃ x, x = at2 := ⟨_, rfl⟩
          at_row_mp))

/-- A run of `take_general` is a `Run`. -/
theorem to_run {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now : U64} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
    (h : Tcp.take_general mem s network bytes syns ce now = ok (r, s')) :
    Run mem s network bytes syns ce now r s' := by
  unfold Tcp.take_general at h
  obtain ⟨⟨eff, s1⟩, clock, h⟩ := bind_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨dec, decode, h⟩ := bind_inv h
  cases dec with
  | Err err =>
    try simp only [] at h
    obtain ⟨rfl, rfl⟩ := pair_ok h
    exact .dropped clock decode
  | Ok decoded =>
    try simp only [] at h
    obtain ⟨sg, seg, h⟩ := bind_inv h
    obtain ⟨ignored, ignore, h⟩ := bind_inv h
    cases ignored with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := pair_ok h
      exact .ignored clock decode seg ignore
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      refine .kept clock decode seg ignore ?_
      obtain ⟨sq, sa, sf, sw, su, sat, stx, sst⟩ := sg
      cases sst with
      | none =>
        simp only [bind_ok, uncurry_apply_pair] at h
        found_mp
      | some p =>
        obtain ⟨v, e⟩ := p
        simp only [bind_ok, uncurry_apply_pair] at h
        found_mp

/-- `take_general`, stated once: a run answers `(r, s')` exactly when `Run` says so. -/
theorem take_general_effect (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) (r : Arrived) (s' : Tcp M Bf Rn Rw Ow) :
    Tcp.take_general mem s network bytes syns ce now = ok (r, s') ↔
      Run mem s network bytes syns ce now r s' :=
  ⟨to_run mem, of_run mem⟩

/-- `take_general` reads `now` only through its first `step_clock`: a call at `now` is the call
at the clock that step answers, on the host that step leaves. -/
theorem take_general_step (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) :
    Tcp.take_general mem s network bytes syns ce now =
      Tcp.take_general mem { s with clock := TcpLayerStepClock.effNow s now } network bytes syns ce (TcpLayerStepClock.effNow s now) := by
  rw [← TcpLayerStepClock.stepped_eq]
  unfold Tcp.take_general
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.step_clock_stepped_eff]

/-- After the found row's tick closes it and the second lookup finds none, a
take of a segment that is not a RST, or with room in the reset ring, is the
take on the ticked host at the clock the first step answered:
both answer the closed port the same way, failures included. -/
theorem take_general_after_tick_no_match_eq
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize) (owed : Slice Owed) (rst : Bool)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (clockTicked : Tcp.step_clock mem ticked eff = ok (eff, ticked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref ticked.owed = ok owed)
    (readRst : arrive.has seg.flags arrive.RST = ok rst)
    (guard : rst = false ∨ ticked.owed_len ≠ Slice.len owed) :
    Tcp.take_general mem s net bytes syns ce now =
      Tcp.take_general mem ticked net bytes syns ce eff := by
  unfold Tcp.take_general
  simp only [clock, clockTicked, bind_ok, uncurry_apply_pair, decode, segment, keep,
    Bool.false_eq_true, ↓reduceIte, selected, tick, noMatch, view, readRst]
  rcases guard with hRst | hSpace
  · simp [hRst]
  · simp [hSpace]

/-- The host after the row's arrival is written back and its report flag raised. -/
def written (s2 : Tcp M Bf Rn Rw Ow) (back : Option (conn.Conn Bf Rn) → Rw) (row' : conn.Conn Bf Rn) :
    Tcp M Bf Rn Rw Ow :=
  if row'.reports.pending then { s2 with rows := back (some row'), reports_owed := true }
  else { s2 with rows := back (some row') }

set_option hygiene false in
/-- The row arrival's tail in `take_general_row_eq`, after the reset-ring check. -/
local macro "row_eq_tail" : tactic => `(tactic| (
    simp only [slot, bind_ok, uncurry_apply_pair, match_syn, row_eta, arrived, match_quiet]
    rw [marks, bind_ok]
    simp only [uncurry_apply_pair, match_listen, bind_ok, flag, Bool.false_eq_true, ↓reduceIte,
      match_reply]
    cases pending : row'.reports.pending <;> cases reply <;>
      simp only [written, pending, replyNone, stampEcr, bind_ok, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_none, Option.isSome_some] <;>
      rfl))

/-- A take whose found row stays after its tick and takes the segment (no
reset refused, no listener settled): the whole result, failures included, is
the row written back, its report flag raised, then its reply owed. -/
theorem take_general_row_eq
    (s s1 s2 : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (at_ : Usize)
    (owed : Slice Owed) (row row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (reply : arrive.Reply) (tos : U8) (hop : Option U8) (tsVal : U32)
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (false, s2))
    (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
    (room : s2.owed_len = Slice.len owed →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false ∧
      Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false)
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ =
      ok (some row, back))
    (arrived : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s2.key decoded sg bytes network
      decoded.fields.source_port decoded.fields.destination_port ce eff = ok (reply, row'))
    (fields : ResetFields mem row' tos hop tsVal)
    (notRelisten : ¬ (row.incarnation.state = .SynReceived ∧ row'.incarnation.state = .Listen)) :
    Tcp.take_general mem s network bytes syns ce now =
      (match reply with
      | .None =>
        ok (.Row at_, written s2 back row')
      | _ => do
        let ends : conn.Ends ← ends_of network decoded.fields.source_port
          decoded.fields.destination_port
        let h5 : Tcp M Bf Rn Rw Ow ← Tcp.owe_with_ts mem (written s2 back row')
          ends reply tos hop sg.stamps.isSome tsVal (stampEcr sg)
        ok (.Row at_, h5)) := by
  have flag : (synReceivedFlag row.incarnation.state && listenFlag row'.incarnation.state) = false := by
    cases h : (synReceivedFlag row.incarnation.state && listenFlag row'.incarnation.state)
    · rfl
    · exact absurd ((relisten_iff _ _).1 h) notRelisten
  have marks : (if quietFlag row'.incarnation.state = true then
        (ok (row'.settings, 0#u8, none, 0#u32) : Result (conn.Settings × U8 × Option U8 × U32))
      else (do
        let i2 : U8 ← conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row' 0#u64 0#u64 arrive.RST
        let i3 : U32 ← conn.Conn.reset_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row'
        ok (row'.settings, i2, row'.settings.hop_limit, i3) :
          Result (conn.Settings × U8 × Option U8 × U32))) =
      ok (row'.settings, tos, hop, tsVal) := by
    cases fields with
    | quiet state => simp only [(quietFlag_iff _).2 state, ↓reduceIte]
    | live closed listen readTos readTsVal =>
      have quiet : quietFlag row'.incarnation.state = false := by
        cases q : quietFlag row'.incarnation.state
        · rfl
        · rcases (quietFlag_iff _).1 q with h | h
          · exact absurd h closed
          · exact absurd h listen
      simp only [quiet, Bool.false_eq_true, ↓reduceIte, readTos, readTsVal, bind_ok]
  unfold Tcp.take_general
  simp only [clock, decode, seg, keep, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
  obtain ⟨sq, sa, sf, sw, su, sat, stx, sst⟩ := sg
  cases sst
  case' some p => obtain ⟨v, e⟩ := p
  all_goals
    simp only [bind_ok, uncurry_apply_pair, find, tick, view, Bool.false_eq_true, ↓reduceIte]
    by_cases full : s2.owed_len = Slice.len owed
    · obtain ⟨noRow, noSyn⟩ := room full
      simp only [eq_true full, ↓reduceIte, noRow, noSyn, bind_ok, Bool.false_eq_true]
      row_eq_tail
    · simp only [eq_false full, ↓reduceIte]
      row_eq_tail

end TcpLayerTakeGeneral
