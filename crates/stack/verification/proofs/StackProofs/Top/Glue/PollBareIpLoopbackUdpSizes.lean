import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollBareIpLoopbackSource
import StackProofs.Top.Glue.PollBareIpLoopbackUdpSource
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.SocketSync
import StackProofs.Top.Glue.TwoUdpRows
import UdpLayer.Lemmas.Send

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- A row of an owned table is the item there. -/
private theorem owned_udp_layer_row (rows : alloc.vec.Vec Row) (at_ : Usize) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows at_ = ok rows.slice.val[at_.val]? := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Row)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice Row) rows at_ = _
  unfold layer.Rows.Blanket.row
  exact thenOk (a := rows.slice) rfl rfl

theorem owned_udp_layer_row_at (u : AppVecUdpState) (at_ : Usize) (row : Row)
    (read : u.rows.slice.val[at_.val]? = some row) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows at_ = ok (some row) :=
  (owned_udp_layer_row u.rows at_).trans (congrArg ok read)

theorem bare_ip_loopback_ipv4_fits (m : Meta) (ip : Array U8 4#usize)
    (remote : m.remote = .V4 ip) (length : m.len.val ≤ 1472) :
    fits_family m.remote m.len 1480#usize 1460#usize = ok true := by
  obtain ⟨b, run, fits⟩ := UdpLayerSend.fits_spec m.len LENGTH4_MAX 1480#usize
    (by rw [UdpLayerTop.length4_max_val]; decide)
  have okFit : b = true := fits.mpr (by rw [UdpLayerTop.length4_max_val]; change _ ∧ m.len.val + 8 ≤ 1480; omega)
  rw [remote]
  exact run.trans (congrArg ok okFit)

/-- A datagram from the host's own address may go once UDP has been told of that address. -/
theorem bare_ip_loopback_sendable (u : AppVecUdpState) (m : Meta) (ip : Array U8 4#usize)
    (loc : m.local = .V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) (remote : m.remote = .V4 ip)
    (source4 : u.source4 = bareIpLoopbackCidr.address)
    (sizes : u.size4_max = 1480#usize ∧ u.size6_max = 1460#usize) (length : m.len.val ≤ 1472) :
    Udp.sendable mem u m = ok true :=
  UdpLayerTop.own_source_sendable mem loc remote (by rw [UdpLayerRfc.from_to_u32, source4]) (by rw [source4]; decide)
    (by rw [source4, UdpEffect.group4_eq]; exact congrArg ok (by decide))
    (by rw [sizes.1, sizes.2]; exact bare_ip_loopback_ipv4_fits m ip remote length)

theorem owned_udp_layer_count (rows : alloc.vec.Vec Row) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok rows.slice.len := thenOk (a := rows.slice) rfl rfl

/-- An owned table of two sockets, read as its list. -/
theorem owned_two_rows {rows : alloc.vec.Vec Row} {a b : Row} :
    TwoUdpRows mem rows a b ↔ rows.slice.val = [a, b] := by
  constructor
  · intro two
    exact two_items (congrArg UScalar.val (Library.ok_inj ((owned_udp_layer_count rows).symm.trans two.count)))
      (Library.ok_inj ((owned_udp_layer_row rows _).symm.trans two.first))
      (Library.ok_inj ((owned_udp_layer_row rows _).symm.trans two.second))
  · intro items
    have length : rows.slice.len = 2#usize := UScalar.eq_of_val_eq (congrArg List.length items)
    exact ⟨(owned_udp_layer_count rows).trans (congrArg ok length), (owned_udp_layer_row rows _).trans (by rw [items]; rfl),
      (owned_udp_layer_row rows _).trans (by rw [items]; rfl)⟩

/-- The loopback's IP sizes send any datagram of up to 1452 octets whole. -/
theorem loopback_send_fits {R MB : Usize} {st : stackOn! lm R MB} (sizes : st.sizes = (1480#usize, 1460#usize))
    {length : Nat} (fits : length ≤ 1452) : length ≤ (udpLimits st).1.val := by
  have most : LENGTH4_MAX.val = 65515 := UdpLayerTop.length4_max_val
  rw [udpLimits, payloadMax_val, sizes, most]
  change length ≤ min 1480 65515 - 8
  omega

end StackGlue.Poll
