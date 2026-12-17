import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.ResolutionHost.WaiterCalls

/-! # A refusal of the prepared segment leaves no waiter that was not there

`RowsKept.of_unsent` says more of the rows and asks for the host's relation after `prepare`.
For the waiters the relation before it is enough. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

include laws in
theorem WaitersAccounted.of_unsent_chosen
    {before after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat} {now : U64}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row)
    (run : Tcp.unsent_chosen mem before now = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  rcases chosen with reset | ⟨i, row, selected, _, _, _, observed⟩
  · exact accounted.of_same_rows (unsent_chosen_reset_progress mem before after now reset run).rows
  · obtain ⟨_, sentRow, read, sent, _, write, _⟩ :=
      unsent_chosen_row_spec mem laws.rows before after now i row selected observed run
    exact accounted.of_row_write laws read write (.inr (TcpLayerSentFrame.sent_keeps_waiter sent))

include laws in
/-- The prepared row is written with the waiter it had, or with none, and then refused. -/
private theorem WaitersAccounted.of_written_unsent
    {before written after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat} {now : U64}
    {i : Usize} {row next : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.unsent_chosen mem written now = ok after)
    (selected : written.prepared = .Row i) (present : SlotSome mem before i row)
    (edit : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows i =
      ok (some row, back))
    (write : written.rows = back (some next))
    (marker : next.generation = row.generation ∧ next.incarnation.wait_v6 = row.incarnation.wait_v6 ∨
      next.incarnation.wait_v6 = 0#u64) :
    WaitersAccounted (mem := mem) after waits :=
  (accounted.of_row_write laws edit write marker).of_unsent_chosen (laws := laws)
    (.inr ⟨i, next, selected, ((slot_write laws edit write).2.2 _ present).2⟩) run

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
  have ready : prepared.prepared = .Reset ∨
      ∃ i row, prepared.prepared = .Row i ∧ SlotSome mem prepared i row :=
    (readChosen hd rfl).imp_right fun ⟨i, row, selected, present, _⟩ => ⟨i, row, selected, present⟩
  cases why with
  | Arguments | NoRoute | LocalNetwork =>
    exact accounted.of_unsent_chosen (laws := laws) ready run
  | AddressUnreachable6 =>
    rcases ready with reset | ⟨i, row, selected, present⟩
    · have native := (TcpEffect.Tcp.layer_unsent_not_row mem prepared now .AddressUnreachable6
        (fun _ conflict => by rw [reset] at conflict; cases conflict)).symm.trans run
      exact accounted.of_unsent_chosen (laws := laws) (Or.inl reset) native
    · obtain ⟨_, _, read, edit⟩ := laws.read_row_mut prepared.rows i
      obtain rfl := Library.ok_inj (read.symm.trans present.choose_spec.2.2)
      have native := (TcpEffect.Tcp.layer_unsent_unreachable_row mem prepared now selected edit).symm.trans run
      exact accounted.of_written_unsent (laws := laws) native selected present edit rfl (.inr rfl)
  | TooLarge limit =>
    change Tcp.too_large_chosen mem prepared now (.Segment limit) = ok after at run
    rcases ready with reset | ⟨i, row, selected, present⟩
    · rw [TcpEffect.Tcp.too_large_chosen_eq, reset] at run
      exact accounted.of_unsent_chosen (laws := laws) (Or.inl reset) run
    · obtain ⟨_, _, read, edit⟩ := laws.read_row_mut prepared.rows i
      obtain rfl := Library.ok_inj (read.symm.trans present.choose_spec.2.2)
      obtain ⟨checked, limitRun, _, action⟩ := too_large_chosen_row_readback selected edit run
      have kept : checked.generation = row.generation ∧
          checked.incarnation.wait_v6 = row.incarnation.wait_v6 := by
        obtain ⟨_, _, _, _, shaped, _⟩ := segment_limit_written limitRun
        rw [shaped]
        exact ⟨rfl, rfl⟩
      split at action
      · obtain ⟨⟨_, _⟩, clock, action⟩ := Library.bind_ok_inv action
        simp only [uncurry_apply_pair] at action
        obtain rfl := Library.ok_inj action
        exact accounted.of_waiterKept ((WaiterKept.of_token laws edit rfl (.inl kept)).trans
          (.of_rowsKept (rowsKept_step_clock clock)))
      · exact accounted.of_written_unsent (laws := laws) action selected present edit rfl (.inl kept)

#print axioms WaitersAccounted.of_unsent

end TcpLayerTopJoin
