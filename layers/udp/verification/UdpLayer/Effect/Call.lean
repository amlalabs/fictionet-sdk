import FictionetLayerUdp.Groups.Udp_bind_loop0
import UdpLayer.Effect.SocketClose
import Library

/-! # Effect of `Udp::call`

`call` answers each request with what the function it names returned, one lemma
a request, and writes a socket it changed back to its row. Only `Receive`
writes to the caller's buffer. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD}

/-- `Bind` is answered with `bind`'s outcome. -/
theorem call_bind (now : U64) (out : Slice U8)
    {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {x : fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage}
    (run : Udp.bind mem s req = ok (x, s')) :
    Udp.call mem s now (.Bind req) out = ok (some x, s', out) := by
  unfold Udp.call
  simp only [run, bind_ok, uncurry_apply_pair]

/-- `Send` is answered with `send`'s outcome. -/
theorem call_send (now : U64) (out : Slice U8)
    {req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)}
    {x : fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage}
    (run : Udp.send mem s req = ok (x, s')) :
    Udp.call mem s now (.Send req) out = ok (some x, s', out) := by
  unfold Udp.call
  simp only [run, bind_ok, uncurry_apply_pair]

/-- `Query` is answered with `query`'s reply and changes nothing. -/
theorem call_query (now : U64) (out : Slice U8)
    {q : fictionet_interface_datagrams.Query fictionet_core.addresses.Address}
    {r : fictionet_interface_datagrams.Reply fictionet_core.addresses.Address}
    (run : Udp.query mem s q = ok r) :
    Udp.call mem s now (.Query q) out = ok (some (.Reply r), s, out) := by
  unfold Udp.call
  simp only [run, bind_ok]

/-- A `Query` that returns leaves the state as it was. -/
theorem call_query_keeps {now : U64} {out out' : Slice U8}
    {q : fictionet_interface_datagrams.Query fictionet_core.addresses.Address}
    {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    (run : Udp.call mem s now (.Query q) out = ok (x, s', out')) : s' = s := by
  unfold Udp.call at run
  obtain ⟨r, -, run⟩ := Library.bind_ok_inv run
  exact (Prod.mk.inj (Prod.mk.inj (Library.ok_inj run)).2).1.symm

/-- `Close` where no socket is. -/
theorem call_close_none (now : U64) (out : Slice U8) {hd : Usize} {put : Option (Socket M P) → R}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows hd = ok (none, put)) :
    Udp.call mem s now (.Close hd) out =
      ok (some (.Closed hd), { s with rows := put none }, out) := by
  unfold Udp.call
  simp only [row, bind_ok, uncurry_apply_pair]

/-- `Close` writes the socket back closed. -/
theorem call_close_some (now : U64) (out : Slice U8) {hd : Usize} {sock : Socket M P}
    {put : Option (Socket M P) → R}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows hd = ok (some sock, put)) :
    Udp.call mem s now (.Close hd) out =
      ok (some (.Closed hd), { s with rows := put (some (UdpQueue.closed sock)) }, out) := by
  unfold Udp.call
  simp only [row, bind_ok, uncurry_apply_pair, UdpQueue.close_eq]

/-- `Receive` where no socket is. -/
theorem call_receive_none (now : U64) (out : Slice U8) {hd : Usize}
    {put : Option (Socket M P) → R}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows hd = ok (none, put)) :
    Udp.call mem s now (.Receive hd) out =
      ok (some (.Received hd none), { s with rows := put none }, out) := by
  unfold Udp.call
  simp only [row, bind_ok, uncurry_apply_pair]

/-- `Receive` is answered with what the socket's `receive` returned, the socket
written back. -/
theorem call_receive_some (now : U64) {out out' : Slice U8} {hd : Usize} {sock sock' : Socket M P}
    {put : Option (Socket M P) → R}
    {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows hd = ok (some sock, put))
    (run : Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock hd out = ok (x, sock', out')) :
    Udp.call mem s now (.Receive hd) out = ok (x, { s with rows := put (some sock') }, out') := by
  unfold Udp.call
  simp only [row, run, bind_ok, uncurry_apply_pair]

/-- A permission given. -/
theorem call_permitted (now : U64) (out : Slice U8) {hd : Usize}
    (run : Udp.permit_bootstrap mem s hd = ok (.Ok (), s')) :
    Udp.call mem s now (.PermitBootstrap hd) out = ok (some (.Bootstrap hd .Permitted), s', out) := by
  unfold Udp.call
  simp only [run, bind_ok, uncurry_apply_pair]

/-- A permission refused, whatever the reason. -/
theorem call_permit_refused (now : U64) (out : Slice U8) {hd : Usize} {why : BootstrapRefusal}
    (run : Udp.permit_bootstrap mem s hd = ok (.Err why, s')) :
    Udp.call mem s now (.PermitBootstrap hd) out = ok (some (.Bootstrap hd .Refused), s', out) := by
  unfold Udp.call
  simp only [run, bind_ok, uncurry_apply_pair]

/-- A permission ended. -/
theorem call_end (now : U64) (out : Slice U8) {hd : Usize}
    (run : Udp.end_bootstrap mem s hd = ok s') :
    Udp.call mem s now (.EndBootstrap hd) out = ok (some (.Bootstrap hd .Ended), s', out) := by
  unfold Udp.call
  simp only [run, bind_ok]

end UdpEffect
