import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceUdpSaw

/-! # `send_written` on a reached state

It is the step of the model, whatever the host became since `send_room`, and for a datagram
from 0.0.0.0 under the address acquisition permission. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Native

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The entries still stand for the rows after `send_written`, whatever it answers. -/
theorem UdpSendWrittenCall.occupied {before after : UdpSocks} {handle : sockets.UdpHandle}
    {im : IpMemory} {st : stackOn! lm im} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before st handle answer after)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64) :
    UdpSocketOccupiedTable udp after capacity := by
  cases call with
  | invalidHandle => exact table
  | noRoom selected _ entries frame | noRow selected _ _ entries frame =>
    exact UdpSlotWritten.occupied ⟨entries, fun _ _ => by rw [frame]⟩ table (by rw [frame]) (by rw [frame])
      (by rw [frame]) (by rw [frame]) (selected.named table minted) rfl rfl rfl
  | moved selected _ _ _ _ rows entries frame | refused selected _ _ _ _ rows entries frame =>
    exact UdpSlotWritten.occupied ⟨entries, fun j _ => rows.rows j⟩ table (by rw [frame]) (by rw [frame]) (by rw [frame]) rows.count
      (selected.named table minted) rfl rfl rfl
  | queued selected _ _ _ _ rows entries frame =>
    exact UdpSlotWritten.occupied ⟨entries, rows.other⟩ table (by rw [frame]) (by rw [frame]) (by rw [frame]) rows.count
      (selected.named table minted) rfl rfl rfl

/-- A refused `send_written` leaves every row as it read. -/
theorem UdpSendWrittenCall.refusal_rows {before after : UdpSocks} {handle : sockets.UdpHandle} {why : sockets.udp.UdpSendError}
    {im : IpMemory} {st : stackOn! lm im}
    (call : UdpSendWrittenCall udp before st handle (.Err why) after) :
    UdpRowsExtEq (udpMemOf udp) before.udp after.udp := by
  cases call with
  | invalidHandle => exact .refl _ _
  | noRoom _ _ _ frame | noRow _ _ _ _ frame => rw [frame]; exact .refl _ _
  | moved _ _ _ _ _ rows _ frame | refused _ _ _ _ _ rows _ frame => exact ⟨by rw [frame], rows.count, rows.rows⟩

theorem UdpSendWrittenCall.report_slot {before after : UdpSocks} {handle : sockets.UdpHandle}
    {im : IpMemory} {st : stackOn! lm im} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before st handle answer after) :
    UdpCallKept before after := by
  cases call with
  | invalidHandle => exact ⟨rfl, rfl, rfl⟩
  | noRoom _ _ _ frame | noRow _ _ _ _ frame | moved _ _ _ _ _ _ _ frame | refused _ _ _ _ _ _ _ frame
  | queued _ _ _ _ _ _ _ frame =>
    rw [frame]; exact ⟨rfl, rfl, rfl⟩

end Native

/-- `udpSendWritten` moves a reached state to a reached state, whatever it queues. -/
theorem PublicCall.udpSendWritten_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.udp.UdpSendError} {next : p.UdpTable}
      (ran : sockets.calls.UdpCallsMutAUdpSockets.send_written p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle = ok (answer, next)) :
    (PublicCall.udpSendWritten (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withUdp next)).StepsSaw model := by
  rw [StackEffect.udp_view_send_written] at ran
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  have call := udpSockets_send_written_call storage p.storage.udpEntries ran
  have table := call.occupied reached.udp.carrier.table minted
  have rooms := call.rooms_made reached.udp.rooms
  have slot_ := call.report_slot
  cases answer with
  | Err why =>
    have same_ := call.refusal_rows
    exact .udpRan (run := []) (items := []) rfl reached rfl (fun _ here => nomatch here) table rooms
      slot_ fun q tagged st =>
      ⟨q, by simpa using st.framed laws (same_.sourceFrame _)⟩
  | Ok result =>
    cases result
    exact .udpPushed rfl reached table rooms (.written handle ran) (fun {s _ _} native made => ⟨s, native, made⟩)

#print axioms PublicCall.udpSendWritten_steps

end StackGlue.Poll
