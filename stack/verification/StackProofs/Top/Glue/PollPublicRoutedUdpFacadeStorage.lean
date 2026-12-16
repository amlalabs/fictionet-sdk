import StackProofs.Top.Glue.PollPublicRoutedUdpFacade
import StackProofs.Top.Glue.PollPublicRoutedUdpFacadeStorageRows
import StackProofs.Top.Glue.PollSocketRefusalMixedBridge

/-! Recorded routed steps built from actual UDP facade returns on owned and
borrowed storage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Native option changes write only the entry table, at every starting state. -/
theorem udpSockets_set_options_udp_eq {before after : UdpSocks} {handle : sockets.UdpHandle}
    {options : sockets.udp.UdpOptions} {answer : core.result.Result Unit sockets.udp.UdpOptionsError}
    (ran : sockets.udp_calls.UdpSockets.set_options udp before handle options = ok (answer, after)) :
    after.udp = before.udp := by
  unfold sockets.udp_calls.UdpSockets.set_options at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => rw [← (Prod.mk.inj (Library.ok_inj ran)).2]
  | Ok _ =>
    dsimp only at ran
    obtain ⟨⟨_, b⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · rw [← (Prod.mk.inj (Library.ok_inj ran)).2]
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      cases o <;> rw [← (Prod.mk.inj (Library.ok_inj ran)).2]

/-- Taking a captured ICMP error writes only the entry table, at every starting state. -/
theorem udpSockets_take_icmp_error_udp_eq {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.take_icmp_error udp before handle = ok (answer, after)) :
    after.udp = before.udp := by
  unfold sockets.udp_calls.UdpSockets.take_icmp_error at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Prod.mk.inj (Library.ok_inj ran)).2]
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    cases o <;> rw [← (Prod.mk.inj (Library.ok_inj ran)).2]

/-- The actual facade return is physically the starting UDP state whenever
the row storage is determined by its reads. No table invariant is assumed. -/
theorem NativeUdpFacadeCall.udp_eq
    (laws : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (injective : RowsReadInjective (udpMemOf udp).fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : State} (call : NativeUdpFacadeCall udp before.sockets.udp after.sockets.udp)
    (tag : call.handle.tag ≠ 0#u64) :
    after.sockets.udp.udp = before.sockets.udp.udp := by
  have same : RowsWriteSameLaw (udpMemOf udp).fictionet_corelayerRowsSelf_RowsSocketInst :=
    fun _ _ _ _ read => injective.writeSame laws.rows read
  let returned : State :=
    { before with sockets := { before.sockets with udp := after.sockets.udp } }
  cases call with
  | setOptions _ _ _ ran => exact udpSockets_set_options_udp_eq ran
  | takeIcmpError _ _ ran => exact udpSockets_take_icmp_error_udp_eq ran
  | bindRefused _ _ _ ran =>
    exact (nativeUdpFacadeRefusal_bind (after := returned) laws.rows same tag ran rfl rfl rfl).udpEq
  | sendSliceRefused _ _ _ _ ran =>
    exact (nativeUdpFacadeRefusal_send_slice (after := returned) laws.rows same entries tag ran
      rfl rfl rfl).udpEq
  | sendWrittenRefused _ _ ran =>
    exact (nativeUdpFacadeRefusal_send_written (after := returned) laws.rows same entries tag ran
      rfl rfl rfl).udpEq

/-- Record the actual facade call as one routed step. UDP equality and the
table invariant come from the native run. -/
def NativeUdpFacadeCall.recorded {deviceMtu : U32}
    (laws : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (injective : RowsReadInjective (udpMemOf udp).fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : State} (call : NativeUdpFacadeCall udp before.sockets.udp after.sockets.udp)
    (tag : call.handle.tag ≠ 0#u64)
    (tcpEq : after.sockets.tcp = before.sockets.tcp)
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
    NativeRoutedMixedCall driver tcp udp deviceMtu before after :=
  .udp_facade_stutter call tcpEq (call.udp_eq laws entries injective tag)
    (fun table => (call.rows_of_run laws entries table tag).1) ifaceEq devEq

/-- Record an actual facade call on owned UDP storage. -/
def NativeUdpFacadeCall.recordedVec {deviceMtu : U32} {boot : Bootstrap}
    {before after : EgressState R MB D TM Unit TE (alloc.vec.Vec sockets.UdpEntry) B G C O
      (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8))) UdpAddresses}
    (call : NativeUdpFacadeCall (vecUdpSocketsMemory boot) before.sockets.udp after.sockets.udp)
    (tag : call.handle.tag ≠ 0#u64)
    (tcpEq : after.sockets.tcp = before.sockets.tcp)
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
    NativeRoutedMixedCall driver tcp (vecUdpSocketsMemory boot) deviceMtu before after :=
  call.recorded (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdp_rowsReadInjective boot) tag tcpEq ifaceEq devEq

/-- Record an actual facade call on borrowed UDP storage. -/
def NativeUdpFacadeCall.recordedBorrow {deviceMtu : U32} {boot : Bootstrap}
    {before after : EgressState R MB D TM Unit TE (Slice sockets.UdpEntry) B G C O
      (Slice Meta) (Slice U8) (Slice (Socket (Slice Meta) (Slice U8))) UdpAddresses}
    (call : NativeUdpFacadeCall (borrowUdpSocketsMemory boot) before.sockets.udp after.sockets.udp)
    (tag : call.handle.tag ≠ 0#u64)
    (tcpEq : after.sockets.tcp = before.sockets.tcp)
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
    NativeRoutedMixedCall driver tcp (borrowUdpSocketsMemory boot) deviceMtu before after :=
  call.recorded (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdp_rowsReadInjective boot) tag tcpEq ifaceEq devEq

#print axioms udpSockets_set_options_udp_eq
#print axioms udpSockets_take_icmp_error_udp_eq
#print axioms NativeUdpFacadeCall.udp_eq
#print axioms NativeUdpFacadeCall.recorded
#print axioms NativeUdpFacadeCall.recordedVec
#print axioms NativeUdpFacadeCall.recordedBorrow

end StackGlue.Poll
