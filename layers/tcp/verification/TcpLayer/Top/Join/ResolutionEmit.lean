import TcpLayer.Top.Join.ResolutionTrace
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sent
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt

/-! A successful emit keeps the waiter on its record. Refusal of the
prepared segment clears that record's waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

theorem WaitersAccounted.of_emit
    {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    {events suffix : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8}
    (accounted : WaitersAccounted (mem := mem) prepared waits)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu prepared (events ++ suffix) history)
    (len : out.length = hd.len.val)
    (run : (tcpTakes mem).LayerInst.emit prepared now out = ok (after, out')) :
    WaitersAccounted (mem := mem) after waits := by
  change Tcp.write_chosen mem prepared now out = ok (after, out') at run
  obtain ⟨_, _, chosen⟩ := prepare_retry_flight_spec now rel prep
  rcases chosen hd rfl with reset | ⟨i, row, selected, present, ready⟩
  · exact accounted.of_same_rows (write_chosen_reset_progress mem prepared after now out out' reset run).rows
  · have keepSlot := present
    obtain ⟨_, _, _, observed⟩ := present
    obtain ⟨_, sentRow, read, _, sent, _, write, _⟩ :=
      write_chosen_row_spec mem laws.rows prepared after now out out' i row selected observed
        (fun written bytes native => write_ok_of_built _ _ _ _ row prepared.built.plan
          prepared.built out bytes written ready.cold_tx_sound ready.tx_ok ready.built_ok
          (by rw [len, ready.len_eq]) native) run
    have flight : RowFlightWf (runsLaw laws) row := by
      obtain ⟨_, _, rows, _⟩ := nextRel.witness
      exact (rows.slot_wf i row keepSlot).planning.bounds
    have generation := (TcpLayerTopTimersRowEmit.prepared_sent_post_of_run now hd rel prep
      nextRel selected keepSlot flight sent).1.generation_eq
    have token := TcpLayerSentFrame.sent_keeps_waiter sent
    have kept : TcpEffect.waiter sentRow = TcpEffect.waiter row := by
      unfold TcpEffect.waiter
      simp only [Prod.mk.injEq]
      exact ⟨congrArg UScalar.val generation, token⟩
    exact accounted.of_row_write (laws := laws) read write (Or.inr kept)

include laws in
theorem WaitersAccounted.of_unsent_chosen
    {before after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat} {now : U64}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row)
    (run : Tcp.unsent_chosen mem before now = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  rcases chosen with reset | ⟨i, row, selected, present⟩
  · exact accounted.of_same_rows (unsent_chosen_reset_progress mem before after now reset run).rows
  · obtain ⟨_, _, _, observed⟩ := present
    obtain ⟨_, sentRow, read, sent, _, write, _⟩ :=
      unsent_chosen_row_spec mem laws.rows before after now i row selected observed run
    have token : sentRow.incarnation.wait_v6 = 0#u64 := TcpLayerSentFrame.sent_keeps_waiter sent
    exact accounted.of_row_write (laws := laws) read write (Or.inl token)

private theorem slot_after_write
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (laws : TcpStorageLaws mem) (present : SlotSome mem before i row)
    (edit : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows i =
      ok (some row, back))
    (write : after.rows = back (some next)) : SlotSome mem after i next := by
  obtain ⟨count, counted, inside, _⟩ := present
  obtain ⟨newCount, readBack⟩ := laws.write_row_mut before.rows i row back edit next
  refine ⟨count, ?_, inside, ?_⟩
  · rw [write]; exact newCount.trans counted
  · rw [write, readBack i, ite_eq_left rfl]

theorem WaitersAccounted.of_unsent
    {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    {events : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (accounted : WaitersAccounted (mem := mem) prepared waits)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (run : (tcpTakes mem).LayerInst.unsent prepared now why = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  obtain ⟨_, _, readChosen⟩ := prepare_retry_flight_spec now rel prep
  have chosen := readChosen hd rfl
  have ready : prepared.prepared = .Reset ∨
      ∃ i row, prepared.prepared = .Row i ∧ SlotSome mem prepared i row := by
    rcases chosen with reset | ⟨i, row, selected, present, _⟩
    · exact Or.inl reset
    · exact Or.inr ⟨i, row, selected, present⟩
  cases why with
  | Arguments | NoRoute | LocalNetwork =>
    exact accounted.of_unsent_chosen (laws := laws) ready run
  | AddressUnreachable6 =>
    rcases ready with reset | ⟨i, row, selected, present⟩
    · have native := (TcpEffect.Tcp.layer_unsent_not_row mem prepared now .AddressUnreachable6
        (fun _ conflict => by rw [reset] at conflict; cases conflict)).symm.trans run
      exact accounted.of_unsent_chosen (laws := laws) (Or.inl reset) native
    · obtain ⟨_, back, read, edit⟩ := laws.read_row_mut prepared.rows i
      have atRow := present
      obtain ⟨_, _, _, observed⟩ := atRow
      obtain rfl := Library.ok_inj (read.symm.trans observed)
      let next := TcpEffect.failedResolutionRow row
      let marked : Tcp M Bf Rn Rw Ow :=
        { prepared with rows := back (some next), reports_owed := prepared.reports_owed || next.reports.pending }
      have marks : WaitersAccounted (mem := mem) marked waits :=
        accounted.of_row_write (laws := laws) edit rfl (Or.inl rfl)
      have slot : SlotSome mem marked i next := slot_after_write laws present edit rfl
      have native : Tcp.unsent_chosen mem marked now = ok after :=
        (TcpEffect.Tcp.layer_unsent_unreachable_row mem prepared now selected edit).symm.trans run
      exact marks.of_unsent_chosen (laws := laws) (Or.inr ⟨i, next, selected, slot⟩) native
  | TooLarge limit =>
    change Tcp.too_large_chosen mem prepared now (.Segment limit) = ok after at run
    rcases ready with reset | ⟨i, row, selected, present⟩
    · rw [TcpEffect.Tcp.too_large_chosen_eq, reset] at run
      exact accounted.of_unsent_chosen (laws := laws) (Or.inl reset) run
    · obtain ⟨_, back, read, edit⟩ := laws.read_row_mut prepared.rows i
      have atRow := present
      obtain ⟨_, _, _, observed⟩ := atRow
      obtain rfl := Library.ok_inj (read.symm.trans observed)
      obtain ⟨checked, limitRun, _, action⟩ := too_large_chosen_row_readback selected edit run
      have kept : TcpEffect.waiter checked = TcpEffect.waiter row := by
        obtain ⟨_, _, _, _, shaped, _⟩ := segment_limit_written limitRun
        rw [shaped]
        rfl
      split at action
      · obtain ⟨⟨_, _⟩, clock, action⟩ := Library.bind_ok_inv action
        simp only [uncurry_apply_pair] at action
        obtain rfl := Library.ok_inj action
        exact (accounted.of_row_write (laws := laws) edit rfl (Or.inr kept)).of_step_clock clock
      · let limited : Tcp M Bf Rn Rw Ow := { prepared with rows := back (some checked) }
        have marks : WaitersAccounted (mem := mem) limited waits :=
          accounted.of_row_write (laws := laws) edit rfl (Or.inr kept)
        have slot : SlotSome mem limited i checked := slot_after_write laws present edit rfl
        exact marks.of_unsent_chosen (laws := laws) (Or.inr ⟨i, checked, selected, slot⟩) action

#print axioms WaitersAccounted.of_emit
#print axioms WaitersAccounted.of_unsent_chosen
#print axioms WaitersAccounted.of_unsent

end TcpLayerTopJoin
