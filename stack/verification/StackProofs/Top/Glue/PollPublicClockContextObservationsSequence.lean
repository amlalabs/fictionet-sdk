import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpNamed
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollPublicBuilderStartup

/-! # The TCP table stays ready through every public call

`NativeMixedDeferredCalls.keeps_tcp_table` carries `TcpTableReady` through a
recorded sequence of public calls. Each TCP handle has the tag `add_tcp` gave
it: tags are never zero, and the Rust type has no public constructor. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The TCP handle of a call, when it has one, carries a tag. -/
def NativeRoutedMixedCall.TcpHandleTagged {deviceMtu : U32} {before after : State} :
    NativeRoutedMixedCall driver tcp udp deviceMtu before after → Prop
  | .listen h .. => h.tag ≠ 0#u64
  | .connect h .. => h.tag ≠ 0#u64
  | .set_options h .. => h.tag ≠ 0#u64
  | .send_inplace h .. => h.tag ≠ 0#u64
  | .consume h .. => h.tag ≠ 0#u64
  | .send_slice h .. => h.tag ≠ 0#u64
  | .recv_slice h .. => h.tag ≠ 0#u64
  | .close h .. => h.tag ≠ 0#u64
  | .abort h .. => h.tag ≠ 0#u64
  | .remove_tcp h .. => h.tag ≠ 0#u64
  | .release_tcp h .. => h.tag ≠ 0#u64
  | _ => True

/-- Every TCP handle of a sequence carries a tag. -/
def NativeMixedDeferredCalls.TcpHandlesTagged {deviceMtu : U32} {before after : State} :
    NativeMixedDeferredCalls driver tcp udp deviceMtu before after → Prop
  | .nil _ => True
  | .mixed call rest => call.TcpHandleTagged ∧ rest.TcpHandlesTagged
  | .tcpRead _ rest => rest.TcpHandlesTagged
  | .setAddressing _ _ _ _ rest => rest.TcpHandlesTagged

/-- The clock facts of an interface and the soundness of its TCP host, which a
poll needs to keep the TCP table ready. -/
structure TcpPollReady (tcp : sockets.TcpMemory TM TE B G C O) (s : State) : Prop where
  bound : s.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  clock : fictionet_core.clock.micros_to_ms s.ifaceState.now.micros = ok s.ifaceState.stack.last_now
  sound : TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host

/-- `permit_ipv4_bootstrap` leaves the TCP half of the socket set. -/
theorem permit_ipv4_bootstrap_tcp {ss after : Socks} {h : sockets.UdpHandle} {answer}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss h = ok (answer, after)) : after.tcp = ss.tcp := by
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

/-- `end_ipv4_bootstrap` leaves the TCP half of the socket set. -/
theorem end_ipv4_bootstrap_tcp {ss after : Socks} {h : sockets.UdpHandle} {answer}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp ss h = ok (answer, after)) : after.tcp = ss.tcp := by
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

variable (tcpRows : RowsLawful
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpRows tcpEntries

/-- One public call keeps the TCP table ready. -/
theorem NativeRoutedMixedCall.keeps_tcp_table {deviceMtu : U32} {before after : State}
    (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after) (tagged : call.TcpHandleTagged)
    (pollReady : call.IsTcpStartup ∨ TcpPollReady tcp before) (ready : TcpTableReady tcp before.sockets.tcp) :
    TcpTableReady tcp after.sockets.tcp := by
  cases call with
  | configure _ _ _ _ sockEq => rw [sockEq]; exact ready
  | poll _ _ ran =>
    have pollReady := pollReady.resolve_left id
    exact public_poll_keeps_tcp_table tcpRows tcpEntries pollReady.bound pollReady.clock pollReady.sound ready ran
  | add_tcp _ ran => exact ready.add_tcp tcpEntries ran
  | listen _ _ _ _ ran _ _ sockEq => rw [sockEq]; exact ready.call tagged (tcp_listen_kept tcpEntries ran)
  | connect _ _ _ _ _ _ _ ran _ _ sockEq =>
    rw [sockEq]; exact ready.call tagged (tcp_connect_kept tcpEntries ran)
  | set_options _ _ _ _ ran _ _ sockEq =>
    rw [sockEq]; exact ready.call tagged (tcp_set_options_kept tcpEntries ran)
  | send_inplace _ _ _ _ _ _ _ _ room written _ _ _ sockEq =>
    rw [sockEq]
    exact (ready.call tagged (tcp_send_room_kept tcpEntries room _)).call tagged
      (tcp_send_written_kept tcpEntries written)
  | consume _ _ _ _ ran _ _ sockEq => rw [sockEq]; exact ready.call tagged (tcp_consume_kept ran)
  | send_slice _ _ _ _ _ ran _ _ sockEq =>
    rw [sockEq]; exact ready.call tagged (tcp_send_slice_kept tcpEntries ran)
  | recv_slice _ _ _ _ _ _ ran _ _ sockEq =>
    rw [sockEq]; exact ready.call tagged (tcp_recv_slice_kept ran)
  | close _ _ _ ran _ _ sockEq => rw [sockEq]; exact ready.call tagged (tcp_close_kept tcpEntries ran)
  | abort _ _ _ ran _ _ sockEq => rw [sockEq]; exact ready.call tagged (tcp_abort_kept tcpEntries ran)
  | remove_tcp _ _ ran => exact ready.remove_tcp tcpEntries tcpRows tagged ran
  | release_tcp _ _ ran => exact ready.release_tcp tcpEntries tcpRows tagged ran
  | add_udp _ ran =>
    unfold sockets.SocketSet.add_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]; exact ready
  | udp_facade_stutter _ tcpEq => rw [tcpEq]; exact ready
  | permit_ipv4_bootstrap _ _ ran =>
    rw [permit_ipv4_bootstrap_tcp ran]; exact ready
  | end_ipv4_bootstrap _ _ _ ran =>
    rw [end_ipv4_bootstrap_tcp ran]; exact ready
  | udp_bind _ _ _ _ _ _ _ _ _ _ tcpEq => rw [tcpEq]; exact ready
  | udp_layer_call _ _ _ _ _ _ tcpEq => rw [tcpEq]; exact ready

/-- A recorded sequence keeps the TCP table ready, when every state of it is
one that a poll may start from. `Live` is the reached-state invariant. -/
theorem NativeMixedDeferredCalls.keeps_tcp_table {deviceMtu : U32} (Live : State → Prop)
    (step : ∀ {a b : State}, NativeMixedDeferredCalls driver tcp udp deviceMtu a b → Live a → Live b)
    (pollReady : ∀ {a : State}, Live a → TcpPollReady tcp a) {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) (tagged : calls.TcpHandlesTagged)
    (live : Live before) (ready : TcpTableReady tcp before.sockets.tcp) :
    TcpTableReady tcp after.sockets.tcp := by
  induction calls with
  | nil => exact ready
  | mixed call rest ih =>
    exact ih tagged.2 (step (.mixed call (.nil _)) live)
      (call.keeps_tcp_table tcpRows tcpEntries tagged.1 (.inr (pollReady live)) ready)
  | tcpRead _ rest ih => exact ih tagged live ready
  | setAddressing addressing ran devEq sockEq rest ih =>
    exact ih tagged (step (.setAddressing addressing ran devEq sockEq (.nil _)) live) (by rw [sockEq]; exact ready)

/-- The TCP setup before the first poll keeps the TCP table ready. -/
theorem NativeMixedDeferredCalls.startup_keeps_tcp_table {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) (startup : calls.IsTcpStartup)
    (tagged : calls.TcpHandlesTagged) (ready : TcpTableReady tcp before.sockets.tcp) :
    TcpTableReady tcp after.sockets.tcp := by
  induction calls with
  | nil => exact ready
  | mixed call rest ih =>
    exact ih startup.2 tagged.2 (call.keeps_tcp_table tcpRows tcpEntries tagged.1 (.inl startup.1) ready)
  | tcpRead _ rest ih => exact ih startup tagged ready
  | setAddressing _ _ _ sockEq rest ih => exact ih startup tagged (by rw [sockEq]; exact ready)

#print axioms NativeRoutedMixedCall.keeps_tcp_table
#print axioms NativeMixedDeferredCalls.keeps_tcp_table

end StackGlue.Poll
