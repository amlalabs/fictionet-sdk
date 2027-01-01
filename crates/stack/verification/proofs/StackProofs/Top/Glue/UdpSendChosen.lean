import StackProofs.Acceptance.OnMemory
import IpLayer.Top.Routes.HeldAddress4
import StackProofs.Top.Glue.UdpEndsNow
import StackProofs.Top.Glue.UdpEndsRefused

/-! # An IPv4 send on a socket bound to every address

A send that names no source goes from the one the host answers for its destination (`UdpSourceFor`).
The host holds that source (`UdpSourceFor.held4`), so the send check passes (`UdpEndsNow.of_chosen4`).
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {st : stackOn! lm im}

/-- The IPv4 source IP answers is an address the host holds, when the count of its addresses fits
their four places. -/
theorem UdpSourceFor.held4 {remote : Array U8 4#usize} {source : addresses.Address}
    (fits : st.ip.host.v4_len.val ≤ 4) (picked : UdpSourceFor st (.V4 remote) (some source)) :
    udpStackHolds st source = true := by
  have nonzero := picked.nonzero
  obtain ⟨answer, run, is_⟩ := picked
  obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp is_.symm
  obtain ⟨_, again, chosen⟩ := IpLayerRoutes.select_source4_rfc (Array.to_slice st.ip.host.v4)
    st.ip.host.v4_len (core.num.U32.from_be_bytes remote)
  obtain rfl := Library.ok_inj (run.symm.trans again)
  obtain ⟨⟨_, member, _, same⟩, _⟩ := chosen
  obtain ⟨cidr, inside, rfl⟩ := List.mem_map.mp member
  have held : fictionet_layer_ip.Host.holds4 (ipMem im) st.ip.host a = ok true := by
    rw [IpLayerRoutes.holds4_local (ipMem im) st.ip.host rfl (by simpa using fits) rfl
      st.ip.host.config ⟨[], [], []⟩ [] [] a]
    exact congrArg ok ((IpLayerV4.local4_hostOf_iff _ _ _ _ _ _).mpr ⟨cidr, inside, congrArg BitVec.toNat same⟩)
  have holds : Stack.holds_source lm.mem im.mem st (.V4 (core.num.U32.to_be_bytes a)) = ok true := by
    simp only [Stack.holds_source, lift, Std.bind_ok, UdpLayerRfc.from_to_u32, held, ↓reduceIte]
  unfold udpStackHolds
  simp [nonzero, holds]

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {table : sockets.udp.UdpSockets UM UE U P Rows Addr}

/-- Such a send may go, from the source the host answers for its destination. The interface's own source
has the check of the socket. Another is checked when the interface next gives UDP its addresses. -/
theorem UdpEndsNow.of_chosen4 {slot len : Usize} {mode : fictionet_interface_datagrams.DfMode}
    {row : Socket U P} {check : SourceCheck} {ip src : Array U8 4#usize} {port : U16} (other : mode ≠ .Do)
    (read : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      table.udp.rows slot = ok (some row))
    (free : row.address = none) (bound : row.port ≠ 0#u16) (to_ : port ≠ 0#u16)
    (remote : remoteGiven (.V4 ip)) (small : len.val ≤ (udpLimits st).1.val)
    (fits : st.ip.host.v4_len.val ≤ 4) (picked : UdpSourceFor st (.V4 ip) (some (.V4 src)))
    (given : (if core.num.U32.from_be_bytes src = table.udp.source4 then row.checked4 else .Unchecked) = check)
    (judged : check ≠ .Unspecified) (reaches : Stack.reaches lm.mem im.mem st (.V4 src) (.V4 ip) = ok true) :
    UdpEndsNow udp table st slot mode ⟨⟨.V4 ip, port⟩, none⟩ len (.Ok (.V4 src, check)) := by
  refine .of_not_do other small read ((udpEndsFrom_chosen (by simp [udpSourceLeft, udpNamed, free]) picked).trans ?_)
    judged (picked.held4 fits) reaches
  have nonzero := explicit_address_nonzero picked.nonzero
  simp only [remoteGiven, UScalar.lt_equiv, UScalar.le_equiv] at remote
  unfold sockets.udp_calls.ends_of
  unfold Socket.source_of
  subst given
  cases row.bootstrap <;> simp [interface_source, lift, bound, to_, free, nonzero] <;>
    refine (ite_eq_right remote).trans ((ite_eq_right (Nat.not_lt.mpr small)).trans ?_) <;> split <;> simp only [Std.bind_ok]

end StackGlue.Poll
