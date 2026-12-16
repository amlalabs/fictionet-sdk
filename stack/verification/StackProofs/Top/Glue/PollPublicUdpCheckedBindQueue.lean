import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import UdpLayer.Lemmas.Sim.BindFrame
import UdpLayer.Lemmas.Sim.Small
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows

/-! The selected row and retained datagrams after a successful checked bind. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports UdpQueue UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

local notation "Rows" => mem.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "ReadMeta" => mem.coreconvertAsRefSelf_MetaSliceMetaInst
local notation "WriteMeta" => mem.coreconvertAsMutSelf_MetaSliceMetaInst
local notation "ReadPayload" => mem.coreconvertAsRefSelf_PayloadSliceU8Inst
local notation "WritePayload" => mem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem bind_row_selected_queue
    (metaLaw : Lawful ReadMeta WriteMeta) (rows : RowsOk Rows)
    {before after : Udp X M P R AD} {slot : Usize} {request : BindRequest}
    {port : ReceivePort} {old : Socket M P} {entries : List Meta}
    {metas : Slice Meta} {payload : Slice U8} {addresses : UdpEffect.AddressLists}
    (read : (Rows).row before.rows slot = ok (some old))
    (view : View ReadMeta ReadPayload old.tx entries metas payload)
    (reads : UdpEffect.ReadsAs mem.AddressListInst before.addresses addresses)
    (ran : BindRowRun mem before slot request (.Bound port) after) :
    ∃ (row : Socket M P) (entries' : List Meta) (metas' : Slice Meta),
      (Rows).row after.rows slot = ok (some row) ∧
      port = UdpBuild.receivePort request.port (address := request.address) (remote := request.remote) ∧
      row.port = request.port ∧ row.address = request.address ∧ row.remote = request.remote ∧
      row.rx = old.rx ∧ row.wait_v6 = old.wait_v6 ∧ row.deferred = old.deferred ∧
      row.bootstrap = .Off ∧ row.tx.payload = old.tx.payload ∧
      row.tx.start = old.tx.start ∧ row.tx.len = old.tx.len ∧ row.tx.tail = old.tx.tail ∧
      View ReadMeta ReadPayload row.tx entries' metas' payload ∧
      List.Forall₂ (QueueRechecked before.source4 before.source6 addresses) entries entries' := by
  cases ran with
  | @wrote back native bound checked _ write boundRan checkedRan =>
    have nativeRead : (Rows).row before.rows slot = ok (some native) := by
      obtain ⟨_, _, agrees⟩ := rows.law.agree before.rows slot
      have rowMatch := Prod.mk.inj (Library.ok_inj (agrees.row_mut.symm.trans write))
      simpa only [rowMatch.1] using agrees.row
    have sameOld : old = native :=
      Option.some.inj (Library.ok_inj (read.symm.trans nativeRead))
    subst native
    have nonzero : request.port ≠ 0#u16 := by
      intro zero
      simp [Socket.bind, zero] at boundRan
    have expected := socket_bind_bound ReadMeta WriteMeta ReadPayload WritePayload old request nonzero
    obtain ⟨samePort, sameBound⟩ := Prod.mk.inj (Library.ok_inj (boundRan.symm.trans expected))
    let freshlyBound : Socket M P := { old with
      port := request.port
      address := request.address
      checked4 := .Unchecked
      checked6 := .Unchecked
      remote := request.remote
      bootstrap := .Off }
    subst bound
    obtain ⟨row, _, _, receipt⟩ := check_source_view
      ReadMeta WriteMeta ReadPayload WritePayload mem.AddressListInst metaLaw freshlyBound view
      before.source4 before.source6 before.addresses addresses reads
    have sameRow := Library.ok_inj (checkedRan.symm.trans receipt.call)
    subst checked
    have checked := socketCheckSource_checked (mem := mem) metaLaw reads checkedRan
    obtain ⟨checkedEntries, checkedMetas, checkedView, rechecked⟩ := checked.entries entries metas payload view
    have selected := (rows.law.write before.rows slot old back write row).rows slot
    rw [ite_eq_left (Eq.refl slot)] at selected
    exact ⟨row, checkedEntries, checkedMetas, selected, BindOutcome.Bound.inj samePort,
      receipt.port, receipt.address, receipt.remote, receipt.rx, receipt.wait_v6,
      receipt.deferred, receipt.bootstrap, receipt.tx_payload, receipt.tx_start,
      receipt.tx_len, receipt.tx_tail, checkedView, rechecked⟩

/-- The actual fixed or ephemeral bind rereads the selected row's sources
without changing its queue bytes, order, or active wait marker. -/
theorem udp_bind_at_selected_queue_rechecked
    (metaLaw : Lawful ReadMeta WriteMeta) (rows : RowsOk Rows)
    {before after : Udp X M P R AD} {slot : Usize} {request : BindRequest}
    {port : ReceivePort} {old : Socket M P} {entries : List Meta}
    {metas : Slice Meta} {payload : Slice U8} {addresses : UdpEffect.AddressLists}
    (read : (Rows).row before.rows slot = ok (some old))
    (view : View ReadMeta ReadPayload old.tx entries metas payload)
    (reads : UdpEffect.ReadsAs mem.AddressListInst before.addresses addresses)
    (ran : Udp.bind_at mem before slot request = ok (.Bound port, after)) :
    ∃ (selected : U16) (row : Socket M P) (entries' : List Meta) (metas' : Slice Meta),
      (Rows).row after.rows slot = ok (some row) ∧
      port = UdpBuild.receivePort selected (address := request.address) (remote := request.remote) ∧
      row.port = selected ∧ row.address = request.address ∧ row.remote = request.remote ∧
      row.rx = old.rx ∧ row.wait_v6 = old.wait_v6 ∧ row.deferred = old.deferred ∧
      row.bootstrap = .Off ∧ row.tx.payload = old.tx.payload ∧
      row.tx.start = old.tx.start ∧ row.tx.len = old.tx.len ∧ row.tx.tail = old.tx.tail ∧
      View ReadMeta ReadPayload row.tx entries' metas' payload ∧
      List.Forall₂ (QueueRechecked before.source4 before.source6 addresses) entries entries' := by
  cases (bind_at_effect mem _ _ _ _ _).mp ran with
  | named _ _ _ _ _ write =>
    exact ⟨request.port, bind_row_selected_queue mem metaLaw rows read view reads write⟩
  | @drawn _ _ selected _ _ _ _ _ _ _ _ write =>
    exact ⟨selected, bind_row_selected_queue mem metaLaw rows (before := drewPort before) read view reads write⟩

/-- Projection of the native source recheck to the retained queue frame. -/
theorem udp_bind_at_selected_queue
    (metaLaw : Lawful ReadMeta WriteMeta) (rows : RowsOk Rows)
    {before after : Udp X M P R AD} {slot : Usize} {request : BindRequest}
    {port : ReceivePort} {old : Socket M P} {entries : List Meta}
    {metas : Slice Meta} {payload : Slice U8} {addresses : UdpEffect.AddressLists}
    (read : (Rows).row before.rows slot = ok (some old))
    (view : View ReadMeta ReadPayload old.tx entries metas payload)
    (reads : UdpEffect.ReadsAs mem.AddressListInst before.addresses addresses)
    (ran : Udp.bind_at mem before slot request = ok (.Bound port, after)) :
    ∃ (selected : U16) (row : Socket M P) (entries' : List Meta) (metas' : Slice Meta),
      (Rows).row after.rows slot = ok (some row) ∧
      port = UdpBuild.receivePort selected (address := request.address) (remote := request.remote) ∧
      row.port = selected ∧ row.address = request.address ∧ row.remote = request.remote ∧
      row.rx = old.rx ∧ row.wait_v6 = old.wait_v6 ∧ row.deferred = old.deferred ∧
      row.bootstrap = .Off ∧ row.tx.payload = old.tx.payload ∧
      row.tx.start = old.tx.start ∧ row.tx.len = old.tx.len ∧ row.tx.tail = old.tx.tail ∧
      View ReadMeta ReadPayload row.tx entries' metas' payload ∧
      List.Forall₂ (SameBut before.source4 before.source6 addresses) entries entries' := by
  obtain ⟨selected, row, es, met, at_, portEq, localPort, address, remote, rx, wait, deferred,
    boot, payloadEq, start, length, tail, queue, checked⟩ :=
    udp_bind_at_selected_queue_rechecked mem metaLaw rows read view reads ran
  exact ⟨selected, row, es, met, at_, portEq, localPort, address, remote, rx, wait, deferred,
    boot, payloadEq, start, length, tail, queue, checked.imp (fun _ _ h => h.sameBut)⟩

/-- A successful facade bind is a successful layer bind at the row read
from the supplied handle. -/
theorem PublicUdpCheckedBindRun.bound_at
    {UM UE U Payload Table Addr : Type} {udp : sockets.UdpMemory UM UE U Payload Table Addr}
    {before after : sockets.udp.UdpSockets UM UE U Payload Table Addr}
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    (ran : PublicUdpCheckedBindRun udp before handle endpoint (.Ok ()) after) :
    let memory := udp.fictionet_layer_udpmemoryMemoryInst
    ∃ slot row port,
      sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot) ∧
      memory.fictionet_corelayerRowsSelf_RowsSocketInst.row before.udp.rows slot = ok (some row) ∧
      row.port = 0#u16 ∧
      Udp.bind_at memory before.udp slot
        { address := endpoint.address, port := endpoint.port, remote := none } =
          ok (.Bound port, after.udp) := by
  dsimp only
  generalize outcome : core.result.Result.Ok () = answer at ran
  cases ran with
  | invalidHandle => cases outcome
  | missingRow => cases outcome
  | occupiedRow => cases outcome
  | checked slot row result afterLayer lookup read free run =>
    cases result with
    | Bound port => exact ⟨slot, row, port, lookup, read, free, run⟩
    | Refused why =>
      cases why <;> cases outcome

#print axioms PublicUdpCheckedBindRun.bound_at
#print axioms udp_bind_at_selected_queue
#print axioms udp_bind_at_selected_queue_rechecked

end StackGlue.Poll
