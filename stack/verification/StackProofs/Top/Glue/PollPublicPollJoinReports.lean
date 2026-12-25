import StackProofs.Acceptance.Program
import StackProofs.Effect.Sockets.TcpPullReports
import StackProofs.Top.Glue.PollNetTraceModel

/-! # Socket reports read back after a public poll -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- Each TCP row still in use has its preceding connection and the result of applying its reports
in the order in which the poll handed them up. -/
def PublicPollTcpReports (before after : p.State) (seen : List (PublicObservation p)) : Prop :=
  ∀ (slot : Usize) entries (entry : sockets.TcpEntry),
    p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.sockets.tcp.entries = ok entries →
    entries.val[slot.val]? = some entry → entry.state ≠ .Free →
    ∃ oldEntries old,
      p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok oldEntries ∧
      oldEntries.val[slot.val]? = some old ∧ old.opened = entry.opened ∧
      let reported := match old.opened with
        | none => old
        | some generation =>
          let name : TcpName := ⟨slot, generation⟩
          (StackAccept.reportsOn name (PublicObservation.tcps seen)).foldl
            (fun current report => StackEffect.entryReported current name report) old
      entry.icmp = reported.icmp ∧ entry.abandoned = reported.abandoned

/-- Each bound UDP row still named by its handle has its last logged error, or the error it had
before the poll if the log has none. Its sizes are those of the interface MTU. -/
def PublicPollUdpErrors (before after : p.State) (seen : List (PublicObservation p)) : Prop :=
  let mtu := after.ifaceState.cx.device_ip_mtu.val
  let rows := p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
  ∀ (slot : Usize) entries (entry : sockets.UdpEntry) bound,
    p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.sockets.udp.entries = ok entries →
    entries.val[slot.val]? = some entry → entry.state = .Named →
    rows.row after.sockets.udp.udp.rows slot = ok (some bound) → bound.port ≠ 0#u16 →
    ∃ oldEntries old oldBound,
      p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.sockets.udp.entries = ok oldEntries ∧
      oldEntries.val[slot.val]? = some old ∧ old.tag = entry.tag ∧
      rows.row before.sockets.udp.udp.rows slot = ok (some oldBound) ∧
      oldBound.port = bound.port ∧ oldBound.address = bound.address ∧
      after.sockets.udp.udp.size4_max.val = mtu - 20 ∧
      after.sockets.udp.udp.size6_max.val = (if mtu < 1280 then 0 else mtu - 40) ∧
      entry.error =
        (StackAccept.errorsOn mtu slot (PublicObservation.udps seen).model).getLast?.orElse fun _ => old.error

end StackGlue.Poll
