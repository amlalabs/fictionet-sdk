import TcpLayer.Effect.Tcp.CallLesson
import TcpLayer.Effect.Tcp.LowerLesson
import TcpLayer.Top.Wake.TextHostCall
import TcpLayer.Top.Wake.TextQuiet
import TcpLayer.Top.Wake.TextTimed

/-! # After a call of the application the text of every row has its time, or the host marks it -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64}

private theorem TextTimed.of_called (timed : TextTimed mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (kept : RowsRel mem (fun _ => Called s'.text_untimed) s s')
    (mark : s.text_untimed = true → s'.text_untimed = true)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  .of_rows rel' fun off i row slot rests => by
    obtain ⟨old, prior, kept⟩ := kept.back i row slot
    obtain ⟨time, before⟩ := kept (una_ordered rel prior) rests
    refine (before off).symm.imp (fun runs _ _ _ far _ => (runs far).elim) fun before => ?_
    exact (time _ (timed (Bool.eq_false_iff.mpr fun on => nomatch off.symm.trans (mark on)) i old prior before)).later
      (clock_grows rel rel')

/-- A SEND on a row of the table, whose text the host marks when no timer runs for it. -/
theorem TextTimed.of_send_in_place (timed : TextTimed mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ count : Usize} {urgent : Bool}
    {row : conn.Conn Bf Rn} {answer} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (ran : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count urgent = ok answer)
    (written : s'.rows = back (some answer.2)) (mark : s.text_untimed = true → s'.text_untimed = true)
    (marked : count ≠ 0#usize → answer.1 = .Ok () → TcpEffect.textUntimed answer.2 = true → s'.text_untimed = true)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_called rel (.of_write laws place written (fun _ row => (Resting.refl row).called) (send_kept le_rfl ran marked))
    mark rel'

/-- A read on a row of the table. -/
theorem TextTimed.of_consume_in_place (timed : TextTimed mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ count : Usize}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (ran : user.Conn.consume
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row')
    (written : s'.rows = back (some row')) (mark : s.text_untimed = true → s'.text_untimed = true)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_called rel (.of_write laws place written (fun _ row => (Resting.refl row).called)
    (SameSend.of_consume ran).resting.called) mark rel'

/-- The mark stays through a call of the application. -/
theorem call_keeps_mark (laws : TcpStorageLaws mem) {q : TcpSettleCall} {a : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now q = ok (a, s')) (on : s.text_untimed = true) :
    s'.text_untimed = true := by
  match q with
  | .inr (.inl (_, _)) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (settle_keeps_timed laws settle).trans on
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (congrArg Prod.snd (TcpEffect.PathLesson.pull_keeps_aside mem pull)).trans on
  | .inl (call, data) =>
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    unfold TcpProtoSpec.HostCalls.inPlaceCall at inner
    cases call <;> dsimp only at inner
    case SendWritten =>
      obtain ⟨⟨room, back⟩, roomRun, inner⟩ := Library.bind_ok_inv inner
      simp only [uncurry_apply_pair] at inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      have written := TcpEffect.PathLesson.send_room_keeps_aside mem roomRun
      refine (TcpEffect.PathLesson.host_call_keeps_aside mem host).2 ?_
      split <;> exact (congrArg Prod.snd (written _)).trans on
    case ReceiveRead =>
      obtain ⟨_, _, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact (TcpEffect.PathLesson.host_call_keeps_aside mem host).2 on
    all_goals
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact (TcpEffect.PathLesson.host_call_keeps_aside mem host).2 on

/-- A call of the application. -/
theorem TextTimed.of_host_call (timed : TextTimed mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : TcpSettleCall} {a : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now q = ok (a, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_called rel (call_kept laws (rows_counted rel) run) (call_keeps_mark laws run) rel'

#print axioms TextTimed.of_host_call

end TcpTop
