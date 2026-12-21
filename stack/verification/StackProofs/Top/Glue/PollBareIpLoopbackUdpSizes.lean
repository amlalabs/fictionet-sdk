import StackProofs.Top.Glue.PollBareIpLoopbackUdpSource
import StackProofs.Top.Glue.PollReceivePrepPull
import UdpLayer.Lemmas.Send

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

theorem owned_udp_layer_row_at (u : AppVecUdpState) (at_ : Usize) (row : Row)
    (read : u.rows.slice.val[at_.val]? = some row) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows at_ = ok (some row) := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Row)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice Row) u.rows at_ = _
  unfold layer.Rows.Blanket.row
  apply thenOk (a := u.rows.slice) rfl
  unfold core.slice.Slice.get
  rw [← read]
  rfl

theorem bare_ip_loopback_ipv4_fits (m : Meta) (ip : Array U8 4#usize)
    (remote : m.remote = .V4 ip) (length : m.len.val ≤ 1472) :
    fits_family m.remote m.len 1480#usize 1460#usize = ok true := by
  obtain ⟨b, run, fits⟩ := UdpLayerSend.fits_spec m.len LENGTH4_MAX 1480#usize
    (by rw [UdpLayerSend.length4_val]; decide)
  have okFit : b = true := fits.mpr (by rw [UdpLayerSend.length4_val]; change _ ∧ m.len.val + 8 ≤ 1480; omega)
  rw [remote]
  exact run.trans (congrArg ok okFit)

theorem owned_udp_layer_two_rows (u : AppVecUdpState) (a b : Row)
    (rows : u.rows.slice.val = [a, b]) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok 2#usize := by
  have len : u.rows.slice.len = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, rows]
  change (do let slice ← ok u.rows.slice; ok slice.len) = _
  exact thenOk (a := u.rows.slice) rfl (congrArg Result.ok len)

private theorem drop_unfit_keeps_both_rows (u : AppVecUdpState) (rowA rowB : Row) (m : Meta)
    (rows : u.rows.slice.val = [rowA, rowB])
    (frontA : Queue.front metaRead metaWrite payloadRead payloadWrite rowA.tx = ok (some m))
    (emptyB : rowB.tx.len = 0#usize)
    (fits : fits_family m.remote m.len u.size4_max u.size6_max = ok true) :
    Udp.drop_unfit mem u = ok u := by
  have count := owned_udp_layer_two_rows u rowA rowB rows
  have first := owned_udp_layer_row_at u 0#usize rowA (by rw [rows]; rfl)
  have second := owned_udp_layer_row_at u 1#usize rowB (by rw [rows]; rfl)
  have frontB : Queue.front metaRead metaWrite payloadRead payloadWrite rowB.tx = ok none := by
    unfold Queue.front
    simp [emptyB]
  let scan := fun at_ => Udp.drop_unfit_loop mem u.rows u.turn u.chosen u.source4 u.source6
    u.addresses u.size4_max u.size6_max u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds
    u.deferred_at u.bootstrap u.too_big 2#usize at_
  have advanceA := StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
  have firstStep : scan 0#usize = scan 1#usize := by
    dsimp only [scan]
    conv_lhs => rw [Udp.drop_unfit_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, first, Std.bind_ok]
    cases rowA.wait_v6 <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, frontA, fits, advanceA]
  have advanceB := StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
  have secondStep : scan 1#usize = scan 2#usize := by
    dsimp only [scan]
    conv_lhs => rw [Udp.drop_unfit_loop]
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, second, Std.bind_ok]
    cases rowB.wait_v6 <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, frontB, advanceB]
  unfold Udp.drop_unfit
  apply thenOk count
  change (do let out ← scan 0#usize; _) = _
  rw [firstStep, secondStep]
  dsimp only [scan]
  rw [Udp.drop_unfit_loop]
  simp

private theorem payload_limits :
    sockets.udp.payload_max 1480#usize LENGTH4_MAX = ok 1472#usize ∧
    sockets.udp.payload_max 1460#usize LENGTH6_MAX = ok 1452#usize := by
  constructor
  · have nonzero : (1480#usize : Usize) ≠ 0#usize := by decide
    have within : (1480#usize : Usize) < LENGTH4_MAX := by unfold LENGTH4_MAX; decide
    simp only [sockets.udp.payload_max, nonzero, within, ↓reduceIte, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.usize_sat_sub_val, UdpLayerSend.header_val]
    rfl
  · have nonzero : (1460#usize : Usize) ≠ 0#usize := by decide
    have within : (1460#usize : Usize) < LENGTH6_MAX := by unfold LENGTH6_MAX; decide
    simp only [sockets.udp.payload_max, nonzero, within, ↓reduceIte, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.usize_sat_sub_val, UdpLayerSend.header_val]
    rfl

/-- The actual owned UDP socket size update preserves a fitting queued IPv4
datagram and both receive queues. It publishes the matching facade limits. -/
theorem bare_ip_loopback_udp_set_sizes (ss : AppVecSockets)
    (rowA rowB : Row) (m : Meta) (ip : Array U8 4#usize) (now : U64)
    (rows : ss.udp.udp.rows.slice.val = [rowA, rowB]) (noError : ss.udp.udp.send_error = none)
    (frontA : Queue.front metaRead metaWrite payloadRead payloadWrite rowA.tx = ok (some m))
    (emptyB : rowB.tx.len = 0#usize) (remote : m.remote = .V4 ip) (length : m.len.val ≤ 1472) :
    sockets.udp.UdpSockets.set_sizes udpMemory ss.udp 1480#usize 1460#usize now =
      ok { ss.udp with
        udp := { ss.udp.udp with size4_max := 1480#usize, size6_max := 1460#usize }
        payload4_max := 1472#usize
        payload6_max := 1452#usize } := by
  let sized : AppVecUdpState := { ss.udp.udp with size4_max := 1480#usize, size6_max := 1460#usize }
  have drop : Udp.drop_unfit mem sized = ok sized :=
    drop_unfit_keeps_both_rows sized rowA rowB m rows frontA emptyB (bare_ip_loopback_ipv4_fits m ip remote length)
  have udpSizes : Udp.set_sizes mem ss.udp.udp 1480#usize 1460#usize = ok sized := by
    unfold Udp.set_sizes
    have noErrorTest : core.option.Option.is_none ss.udp.udp.send_error = true := by
      rw [noError]
      rfl
    simp only [noErrorTest, ↓reduceIte]
    exact drop
  unfold sockets.udp.UdpSockets.set_sizes
  apply thenOk (set_sizes_loop0_none udpMemory ss.udp now noError)
  apply thenOk udpSizes
  apply thenOk payload_limits.1
  apply thenOk payload_limits.2
  exact thenOk (set_sizes_loop1_none udpMemory
    { ss.udp with udp := sized, payload4_max := 1472#usize, payload6_max := 1452#usize } now noError) rfl

#print axioms bare_ip_loopback_udp_set_sizes

end StackGlue.Poll
