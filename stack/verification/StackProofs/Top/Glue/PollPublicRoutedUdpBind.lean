import StackProofs.Top.Glue.PollPublicRoutedUdpFacadeStorage

/-! Recording native successful public UDP binding at the layer call boundary. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The native binding and its corresponding layer call on the chosen row. -/
structure NativeUdpBoundCall (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : State) (handle : sockets.UdpHandle) (localEndpoint : sockets.ListenEndpoint)
    (slot : Usize) (now : U64) (scratch : Slice U8)
    (answer : fictionet_interface_datagrams_with_ports.BindOutcome) : Prop where
  native : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp handle localEndpoint =
    ok (.Ok (), after.sockets.udp)
  row : sockets.udp.UdpSockets.row_of udp before.sockets.udp handle = ok (.Ok slot)
  layer : Udp.call (udpMemOf udp) before.sockets.udp.udp now
    (.Bind { address := localEndpoint.address, port := localEndpoint.port, remote := none }) scratch =
      ok (some (.Bound answer (some slot)), after.sockets.udp.udp, scratch)

theorem native_udp_bound_recorded
    {deviceMtu : U32} {before after : State} {handle : sockets.UdpHandle}
    {localEndpoint : sockets.ListenEndpoint} {count slot : Usize} (now : U64) (scratch : Slice U8)
    (rows : RowsLawful (udpRowsOf udp))
    (tag : handle.tag ≠ 0#u64) (quiet : before.sockets.udp.udp.too_big = none)
    (counts : (udpRowsOf udp).count before.sockets.udp.udp.rows = ok count)
    (named : sockets.udp.UdpSockets.row_of udp before.sockets.udp handle = ok (.Ok slot))
    (inside : slot.val < count.val)
    (first : ∀ j row, j.val < slot.val →
      (udpRowsOf udp).row before.sockets.udp.udp.rows j = ok (some row) → row.port ≠ 0#u16)
    (own : ∀ address, localEndpoint.address = some address →
      Udp.own (udpMemOf udp) before.sockets.udp.udp address = ok true)
    (apart : ∀ j row port, j.val < count.val →
      (udpRowsOf udp).row before.sockets.udp.udp.rows j = ok (some row) → row.port ≠ 0#u16 →
      Socket.receive_port (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row = ok port →
      overlaps port { address := localEndpoint.address, port := localEndpoint.port, remote := none } = ok false)
    (native : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp handle localEndpoint =
      ok (.Ok (), after.sockets.udp))
    (tcpEq : after.sockets.tcp = before.sockets.tcp)
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
    ∃ (answer : fictionet_interface_datagrams_with_ports.BindOutcome)
      (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after),
      NativeUdpBoundCall udp before after handle localEndpoint slot now scratch answer ∧
      call.Observation := by
  obtain ⟨answer, run⟩ := udpSockets_bind_eq_udp_call rows now scratch counts named inside first own apart native
  have tableFor : UdpSocketTableInv udp before.sockets.udp → UdpSocketTableInv udp after.sockets.udp :=
    fun table => (udpSockets_bind_preserves_tableInv rows table tag native).1
  have tooBig : after.sockets.udp.udp.too_big = none := by
    unfold sockets.udp_calls.UdpSockets.bind at native
    rw [named, Std.bind_ok] at native
    dsimp only at native
    split at native
    · cases (Prod.mk.inj (Library.ok_inj native)).1
    · obtain ⟨row, back, _, read⟩ := rows.1 before.sockets.udp.udp.rows slot
      rw [read, Std.bind_ok] at native
      cases row with
      | none => cases (Prod.mk.inj (Library.ok_inj native)).1
      | some row =>
        simp only [uncurry_apply_pair] at native
        split at native
        · cases (Prod.mk.inj (Library.ok_inj native)).1
        · obtain ⟨⟨bound, row'⟩, _, native⟩ := Library.bind_ok_inv native
          cases bound with
          | Refused _ => cases (Prod.mk.inj (Library.ok_inj native)).1
          | Bound _ =>
            obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
            have final := (Prod.mk.inj (Library.ok_inj native)).2
            rw [← final]
            exact quiet
  let domain : PublicUdpBindDomain udp before localEndpoint handle count slot :=
    ⟨tag, counts, named, inside, first, own, apart⟩
  let call : NativeRoutedMixedCall driver tcp udp deviceMtu before after :=
    .udp_bind handle localEndpoint count slot now scratch answer domain native run tcpEq tooBig tableFor ifaceEq devEq
  exact ⟨answer, call, ⟨native, named, run⟩, by
    change after.ifaceState.stack = before.ifaceState.stack ∧
      after.ifaceState.cx.addressing = before.ifaceState.cx.addressing ∧
      after.ifaceState.changed = before.ifaceState.changed ∧ after.dev = before.dev
    rw [ifaceEq]
    exact ⟨rfl, rfl, rfl, devEq⟩⟩

theorem native_udp_bound_recorded_of_domain
    {deviceMtu : U32} {before after : State} {handle : sockets.UdpHandle}
    {endpoint : sockets.ListenEndpoint} {count slot : Usize} (now : U64) (scratch : Slice U8)
    (rows : RowsLawful (udpRowsOf udp))
    (domain : PublicUdpBindDomain udp before endpoint handle count slot)
    (quiet : before.sockets.udp.udp.too_big = none)
    (native : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp handle endpoint =
      ok (.Ok (), after.sockets.udp))
    (tcpEq : after.sockets.tcp = before.sockets.tcp)
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
    ∃ (answer : fictionet_interface_datagrams_with_ports.BindOutcome)
      (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after),
      NativeUdpBoundCall udp before after handle endpoint slot now scratch answer ∧
      call.Observation :=
  native_udp_bound_recorded now scratch rows domain.tag quiet domain.countRead domain.row domain.inside
    domain.first domain.own domain.nonoverlap native tcpEq ifaceEq devEq

#print axioms native_udp_bound_recorded
#print axioms native_udp_bound_recorded_of_domain

end StackGlue.Poll
