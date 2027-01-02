import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.RowKept.User.Consume
import TcpLayer.Effect.RowKept.User.SendWrittenUrgent
import TcpLayer.Lemmas.NoHangs.Fixed.HeldTextWaits
import TcpLayer.Lemmas.NoHangs.Fixed.Resolution
import TcpLayer.Lemmas.NoHangs.Fixed.RunTimers
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.Settle.SettleKeeps
import TcpLayer.Top.Calls.Pull
import TcpLayer.Top.Calls.PutOffFirsts
import TcpLayer.Top.Calls.PutOffOnly
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Calls.UnblockedKept
import TcpLayer.Top.Join.Learned
import TcpLayer.Top.Join.SettleRel

/-! # The calls that put nothing off

What holds of all that is put off at `t` (`PutOffOnly`) holds after every call but `deferred` and the setting that offers
ECN. A refusal (`unsent`) can
put the segment off too. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)
open Machines.Storage (RowsAgree)
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs TcpRowKept
open TcpLayerTopJoin (RowsKept)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {t : Nat} {now : U64}
  {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} {s s' : Tcp M Bf Rn Rw Ow}
  {sizes : Option RowPlaces}

namespace PutOffOnly

/-- The device MTU has no part in it. -/
theorem at_mtu {mtu : U32} : PutOffOnly mem t Q { s with device_mtu := mtu } ↔ PutOffOnly mem t Q s :=
  ⟨fun put => put.kept ((HostKept.refl _).of_frame (.refl _)), fun put => put.kept ((HostKept.refl _).of_frame (.refl _))⟩

/-- The microseconds of the host's clock have no part in it. -/
theorem at_micros {micros : U64} (put : PutOffOnly mem t Q s) : PutOffOnly mem t Q { s with micros } :=
  { put with plain := { put.plain with }, reset := fun of_ at_ => ⟨{ (put.reset of_ at_).1 with }, (put.reset of_ at_).2⟩ }

/-- The lesson on a path is taken. -/
theorem learned (put : PutOffOnly mem t Q s) {lesson} (run : (tcpLearns mem).learned s = ok (lesson, s')) :
    PutOffOnly mem t Q s' := by
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((learned_eq mem s).symm.trans run)
  exact put.kept ((HostKept.refl _).of_frame (.refl _))

variable (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s)
include laws put

theorem arrive {below answer} (run : (tcpTakes mem).arrive s now below = ok (answer, s')) : PutOffOnly mem t Q s' :=
  put.kept (arrive_kept laws trivial run (Nat.zero_le _) (.refl _))

theorem pull {report} (run : (tcpTakes mem).pull s now = ok (report, s')) : PutOffOnly mem t Q s' :=
  put.kept (pull_kept laws put.counted.choose_spec (.refl _) run)

/-- A pull leaves nothing put off at a time before it. -/
theorem pulled {report} (run : (tcpTakes mem).pull s now = ok (report, s')) {t' : Nat}
    {Q' : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} (before : t' < Machines.callTime now) :
    PutOffOnly mem t' Q' s' :=
  (put.pull laws run).other fun now_ => (before.trans_le (pull_clock mem run now_.1)).not_ge now_.2.2

/-- Other memory in a row has no part in it. -/
theorem refitted {at_ : Usize} (step : Refitted mem at_ s s') : PutOffOnly mem t Q s' := by
  obtain ⟨⟨rows, rfl⟩, step⟩ := step
  have counted := put.counted.imp fun _ => step.count.trans
  have back {i row} (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row)) :
      ∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some old) ∧
        (row = old ∨ ∃ memory receive send, row = TcpEffect.withMemory old memory receive send) := by
    obtain ⟨old, prior, same⟩ := step.back i row (slotSome_of_read laws counted read)
    exact ⟨old, prior.choose_spec.2.2, same.imp_right And.right⟩
  refine ⟨counted, fun now_ i row read marked => ?_, fun on now_ => (put.reset on now_).kept .of_same,
    fun i row read => ?_, put.plain.owed⟩
  · obtain ⟨old, prior, rfl | ⟨_, _, _, rfl⟩⟩ := back read <;> exact (put.rows now_ prior :) marked
  · obtain ⟨old, prior, rfl | ⟨_, _, _, rfl⟩⟩ := back read
    · exact put.plain.rows i _ prior
    · exact { put.plain.rows i old prior with }

theorem settle {at_ : Usize} {settled : Bool} (run : settleWith mem memoryOf s at_ sizes = ok (settled, s')) :
    PutOffOnly mem t Q s' := by
  rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨-, step⟩⟩ | ⟨-, -, -, step⟩
  · exact put
  · exact put.kept (TcpLayerSettle.settle_kept laws settle (.refl _))
  · exact (put.kept (TcpLayerSettle.settle_kept laws settle (.refl _))).refitted laws step
  · exact put.refitted laws step

theorem prepare {offer} (run : (tcpTakes mem).LayerInst.prepare s now = ok (offer, s')) : PutOffOnly mem t Q s' :=
  put.kept (prepare_kept laws put.counted.choose_spec run (Nat.zero_le _) (.refl _))

theorem emit {before : U64} {who network tos} (offers : Offers mem before who network tos s) {out out' : Slice U8}
    (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out')) : PutOffOnly mem t Q s' :=
  emit_keeps (scope := .any) (fun kept put => put.kept kept) trivial laws (fun reset {_ _ _} => taken offers reset) put run

theorem waiting_for_v6 {hop : U128} (run : (tcpTakes mem).LayerInst.waiting_for_v6 s hop = ok s') :
    PutOffOnly mem t Q s' := put.kept (.of_waiting laws (.refl _) run)

theorem failed_v6 {hop : U128} (run : (tcpTakes mem).LayerInst.failed_v6 s now hop = ok s') : PutOffOnly mem t Q s' :=
  put.kept (.of_failed laws (.refl _) run)

theorem held_text_waits (run : Tcp.held_text_waits mem s now = ok s') : PutOffOnly mem t Q s' :=
  put.kept (held_text_waits_kept laws run (Nat.zero_le _) (.refl _))

/-- TCP put its first segments off, and then was told to go on. So nothing is put off. -/
theorem run_timers {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h} (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : Tcp.run_timers mem s now = ok s') {t' : Nat}
    {Q' : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} : PutOffOnly mem t' Q' s' := by
  obtain ⟨_, _, _, letGo, putOff, told, kept⟩ := run_timers_kept laws run
  have free := rel.unblocked letGo
  refine ((((rel.unblocked letGo).put_off_firsts (P := PutOffOnly mem t (fun _ _ _ => True)) putOff
    (put.unblocked laws letGo) (fun put => { put with plain := { put.plain with }, reset := fun of_ at_ =>
        ⟨{ (put.reset of_ at_).1 with }, (put.reset of_ at_).2⟩ }) (fun _ put => put.prepare laws)
    fun before offered ready chosen deferred => ?_).2).unblocked laws told).kept (kept _)
  obtain ⟨_, _, inv, _⟩ := before
  obtain ⟨_, _, readyInv, _⟩ := ready
  obtain ⟨_, _, _, offers, -⟩ := prepare_offers inv.toRel readyInv.toRel chosen.plain offered
  exact chosen.deferred laws offers (fun _ => trivial) deferred

/-- A refused segment is given up, or is put off where it has no route. A refused reset is always given up. -/
theorem unsent {who network tos} (offers : Offers mem now who network tos s) {why}
    (holds : why = .Arguments ∨ why = .NoRoute → Machines.callTime now ≤ t → who = none → Q who network tos)
    (run : (tcpTakes mem).LayerInst.unsent s now why = ok s') :
    PutOffOnly mem t Q s' :=
  (unsent_keeps (scope := .any) (fun kept put => put.kept kept) trivial laws (fun reset {_ _ _} => taken offers reset) put run).elim id
    fun ⟨none_, row, _, put_, grown⟩ =>
    (TcpLayerLetGo.deferred_chosen_put_off laws put offers
      (fun past => holds none_ past (offers.of_row row)) put_).kept grown

/-- The table with a row written back. -/
private theorem written {row row' : conn.Conn Bf Rn} {i : Usize} {back : Option (conn.Conn Bf Rn) → Rw} {untimed : Bool}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (kept : RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst (callSeat .any s { s with clock := effNow s now }) row' row) :
    PutOffOnly mem t Q { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') } :=
  put.kept ((HostKept.refl s).of_frame (.some laws place kept))

/-- A SEND made on the row itself. -/
theorem send_in_place {row row' : conn.Conn Bf Rn} {i count : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    {untimed urgent : Bool} {answer}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (ran : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row count urgent = ok (answer, row')) :
    PutOffOnly mem t Q { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') } :=
  put.written laws place (TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» ran)

/-- Octets consumed on the row itself. -/
theorem consume_in_place {row row' : conn.Conn Bf Rn} {i count : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (ran : user.Conn.consume
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row') :
    PutOffOnly mem t Q { s with clock := effNow s now, rows := back (some row') } :=
  put.written laws place (untimed := s.text_untimed) (TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» ran)

/-- A write in the free room of the send rings. -/
theorem of_rows_held {rows : Rw} (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows) :
    PutOffOnly mem t Q { s with rows } := put.kept ((HostKept.refl s).of_frame (.of_rowsHeld laws held))

omit laws in
/-- A table that reads the same. -/
theorem of_rows_agree {rows : Rw} (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows) :
    PutOffOnly mem t Q { s with rows } where
  counted := put.counted.imp fun _ => same.count.trans
  rows now_ _ _ read := put.rows now_ ((same.row _).symm.trans read)
  reset on now_ := (put.reset on now_).kept .of_same
  plain := ⟨fun _ _ read => put.plain.rows _ _ ((same.row _).symm.trans read), put.plain.owed⟩

/-- A call of the application that does not offer ECN, a settlement or the pull of a report. -/
theorem call {config key cookieKey deviceMtu l h question answer}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now question = ok (answer, s'))
    (noEcn : ∀ call, question = .inl call → ¬ OffersEcn call.1) : PutOffOnly mem t Q s' := by
  obtain ⟨_, _, base, _⟩ := rel
  rcases question with q | ⟨_, _⟩ | ⟨⟩ <;> obtain ⟨⟨_, _⟩, call, run⟩ := Library.bind_ok_inv run <;>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  · exact put.kept (call_kept base call (noEcn _ rfl) fun _ => trivial)
  · exact put.settle laws call
  · exact put.pull laws call

omit put in
/-- What TCP put off, it put off no later than its clock. -/
theorem past_clock {config key cookieKey deviceMtu l h} (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (put : PutOffOnly mem t Q s) {t' : Nat} {Q' : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}
    (past : s.clock.val < t') : PutOffOnly mem t' Q' s := by
  obtain ⟨_, _, base, _⟩ := rel
  exact put.other fun now_ => ((base.clock_inv.deferred_clock now_.1).trans_lt past).ne now_.2.1

#print axioms arrive
#print axioms pull
#print axioms pulled
#print axioms settle
#print axioms prepare
#print axioms emit
#print axioms waiting_for_v6
#print axioms failed_v6
#print axioms held_text_waits
#print axioms run_timers
#print axioms unsent
#print axioms send_in_place
#print axioms consume_in_place
#print axioms past_clock
#print axioms of_rows_held
#print axioms of_rows_agree
#print axioms call

end PutOffOnly

end TcpTop
