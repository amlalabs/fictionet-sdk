import StackProofs.Top.Glue.PollPublicReachedSettings
import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

/-! # The stored TCP timeouts after a recorded sequence of calls

Each call of `NativeMixedDeferredCalls` is a sequence of `SocketSetStep`, so the
stored timeouts fit and `options` answers after any of them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

private theorem permit_tcp {ss after : Socks} {handle answer}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss handle = ok (answer, after)) : after.tcp = ss.tcp := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => rw [← (Library.ok_pair_inj ran).2]
  | Ok slot =>
    obtain ⟨⟨permitted, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases permitted with
    | Err _ => rw [← (Library.ok_pair_inj ran).2]
    | Ok _ =>
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      rw [← (Library.ok_pair_inj ran).2]

private theorem end_tcp {ss after : Socks} {handle answer}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp ss handle = ok (answer, after)) : after.tcp = ss.tcp := by
  unfold sockets.SocketSet.end_ipv4_bootstrap at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨flow, _, ran⟩ := Library.bind_ok_inv ran
  cases flow with
  | Break _ =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]
  | Continue slot =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨entry, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases entry with
    | none => rw [← (Library.ok_pair_inj ran).2]
    | some e =>
      obtain ⟨⟨_, revoked⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      cases revoked <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;> rw [← (Library.ok_pair_inj ran).2]

/-- The recorded call as steps of the socket set. -/
theorem NativeRoutedMixedCall.socketSetSteps {deviceMtu : U32} {before after : State}
    (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after) :
    Relation.ReflTransGen (SocketSetStep tcp udp) before.sockets after.sockets := by
  have one {a b : Socks} (step : SocketSetStep tcp udp a b) : Relation.ReflTransGen (SocketSetStep tcp udp) a b :=
    .single step
  cases call with
  | configure _ _ _ _ sockEq => rw [sockEq]
  | poll _ _ ran => exact one (.poll ran)
  | add_tcp _ ran => exact one (.add_tcp ran)
  | listen _ _ _ _ ran _ _ sockEq => rw [sockEq]; exact one (.tcp (.listen ran))
  | connect _ _ _ _ _ _ _ ran _ _ sockEq => rw [sockEq]; exact one (.tcp (.connect ran))
  | set_options _ _ _ _ ran _ _ sockEq => rw [sockEq]; exact one (.tcp (.set_options ran))
  | send_inplace _ _ _ back _ _ _ _ room written _ _ _ sockEq =>
    rw [sockEq]
    exact .tail (one (.tcp (after := { before.sockets with tcp := back _ }) (.send_room room)))
      (.tcp (.send_written written))
  | consume _ _ _ _ ran _ _ sockEq => rw [sockEq]; exact one (.tcp (.consume ran))
  | send_slice _ _ _ _ _ ran _ _ sockEq => rw [sockEq]; exact one (.tcp (.send_slice ran))
  | recv_slice _ _ _ _ _ _ ran _ _ sockEq => rw [sockEq]; exact one (.tcp (.recv_slice ran))
  | close _ _ _ ran _ _ sockEq => rw [sockEq]; exact one (.tcp (.close ran))
  | abort _ _ _ ran _ _ sockEq => rw [sockEq]; exact one (.tcp (.abort ran))
  | remove_tcp _ _ ran => exact one (.remove_tcp ran)
  | release_tcp _ _ ran => exact one (.release_tcp ran)
  | add_udp _ ran =>
    unfold sockets.SocketSet.add_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]
    exact one (.untouched rfl)
  | udp_facade_stutter _ tcpEq => exact one (.untouched tcpEq)
  | permit_ipv4_bootstrap _ _ ran => exact one (.untouched (permit_tcp ran))
  | end_ipv4_bootstrap _ _ _ ran => exact one (.untouched (end_tcp ran))
  | udp_bind _ _ _ _ _ _ _ _ _ _ tcpEq => exact one (.untouched tcpEq)
  | udp_layer_call _ _ _ _ _ _ tcpEq => exact one (.untouched tcpEq)

theorem NativeMixedDeferredCalls.socketSetSteps {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) :
    Relation.ReflTransGen (SocketSetStep tcp udp) before.sockets after.sockets := by
  induction calls with
  | nil => exact .refl
  | mixed call _ ih => exact call.socketSetSteps.trans ih
  | tcpRead _ _ ih => exact ih
  | setAddressing _ _ _ sockEq _ ih => rw [sockEq] at ih; exact ih

/-- After any recorded sequence of calls on a new socket set, `options` answers
for every handle, with no premise on the stored values. -/
theorem NativeMixedDeferredCalls.tcp_options_return
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {deviceMtu : U32} {before after : State} {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    (constructed : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok before.sockets))
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) (handle : sockets.TcpHandle) :
    ∃ answer, sockets.tcp.TcpSockets.options tcp after.sockets.tcp handle = ok answer ∧
      TcpOptionsObserved tcp after.sockets.tcp handle answer :=
  socketSet_history_tcp_options_return entriesLaw constructed calls.socketSetSteps handle

#print axioms NativeMixedDeferredCalls.socketSetSteps
#print axioms NativeMixedDeferredCalls.tcp_options_return

end StackGlue.Poll
