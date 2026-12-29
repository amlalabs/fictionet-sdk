import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceUdpSaw

/-! # `send_slice` on a reached state

The table may have rows still leaving. The call is the step of the model, also for a
datagram from 0.0.0.0 under the address acquisition permission. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The entries still stand for the rows after `send_slice`, whatever it answers. -/
theorem udpSockets_send_slice_occupied {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    {i : ifaceOn! lm im}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ = ok (answer, after)) :
    UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨set, count, _, rowCount⟩ := udpSockets_send_slice_fields storage entriesLaw ran
  cases udpSockets_send_slice_gives_up storage entriesLaw ran with
  | invalidHandle _ same_ => rw [same_]; exact table
  | named selected entries rows =>
    exact UdpSlotWritten.occupied ⟨entries, rows⟩ table set count rowCount (selected.named table minted) rfl rfl rfl

/-- `udpSendSlice` moves a reached state to a reached state, whatever it queues. -/
theorem PublicCall.udpSendSlice_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {next : p.UdpTable}
    (ran : sockets.calls.UdpCallsMutAUdpSockets.send_slice p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle data to_ = ok
      (answer, next)) :
    (PublicCall.udpSendSlice (p := p) (before := before) handle minted data to_ answer next ran : PublicCall p
      before (before.withUdp next)).StepsSaw model := by
  rw [StackEffect.udp_view_send_slice] at ran
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  have table := udpSockets_send_slice_occupied storage p.storage.udpEntries reached.udp.carrier.table minted ran
  have rooms := udpSockets_send_slice_rooms storage p.storage.udpEntries reached.udp.rooms ran
  cases answer with
  | Err why =>
    obtain ⟨_, same_, _⟩ := udp_send_slice_refused_of_run storage p.storage.udpEntries ran
    exact .udpRan (run := []) (items := []) rfl reached rfl (fun _ here => nomatch here) table rooms
      ⟨by rw [same_.sameFields], by rw [same_.sameFields], by rw [same_.sameFields],
        (udpSockets_send_slice_fields storage p.storage.udpEntries ran).2.2.1⟩ fun q tagged st =>
      ⟨q, by simpa using st.framed laws (same_.sourceFrame _)⟩
  | Ok result =>
    cases result
    exact .udpPushed rfl reached table rooms (.slice handle data to_ ran) (fun {s _ _} native made => ⟨s, native, made⟩)

#print axioms PublicCall.udpSendSlice_steps
#print axioms udpSockets_send_slice_occupied

end StackGlue.Poll
