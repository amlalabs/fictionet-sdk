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

#print axioms WaitersAccounted.of_emit
#print axioms WaitersAccounted.of_unsent_chosen

end TcpLayerTopJoin
