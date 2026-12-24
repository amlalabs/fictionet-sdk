import StackProofs.Effect.SocketSetMut
import StackProofs.Top.Glue.PollStandardOwnedUdpPair
import UdpLayer.Effect.Group4
import UdpLayer.Effect.Group6
import StackProofs.Top.Glue.PollPublicUdpCheckedBindOwnedRows
import StackProofs.Top.Glue.PollPublicUdpCheckedBindRefusal

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev OwnedUdp := sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec Meta) (alloc.vec.Vec U8) (alloc.vec.Vec Row) UdpAddresses
private abbrev mem := vecUdpMemory .Off
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem wildcard4 (addresses : UdpAddresses) :
    check mem.AddressListInst 0#u32 0#u128 addresses (.V4 (Array.repeat 4#usize 0#u8)) =
      ok .Unchecked := by
  have zero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide
  unfold check
  simp [zero, lift, UdpEffect.group4_eq]

private theorem wildcard6 (addresses : UdpAddresses) :
    check mem.AddressListInst 0#u32 0#u128 addresses (.V6 (Array.repeat 16#usize 0#u8)) =
      ok .Unchecked := by
  have zero : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u128_from_be_bytes]
    decide
  unfold check
  simp [zero, lift, UdpEffect.group6_eq]

private theorem empty_check_sources (q : Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8))
    (addresses : UdpAddresses) (empty : q.len = 0#usize) :
    Queue.check_sources metaRead metaWrite payloadRead payloadWrite mem.AddressListInst q
      0#u32 0#u128 addresses = ok q := by
  unfold Queue.check_sources
  have read : metaRead.as_ref q.meta = ok q.meta.slice := rfl
  apply thenOk read
  have checked : Queue.check_sources_loop metaRead metaWrite mem.AddressListInst
      q.meta q.start q.len 0#u32 0#u128 addresses q.meta.slice.len 0#usize = ok q.meta := by
    rw [Queue.check_sources_loop, empty]
    simp
  exact thenOk checked rfl

private def boundRow (row : Row) (port : U16) : Row :=
  { row with
    port
    address := none
    checked4 := .Unchecked
    checked6 := .Unchecked
    remote := none
    bootstrap := .Off }

private theorem wildcard_bind (row : Row) (port : U16) (nonzero : port ≠ 0#u16) :
    Socket.bind metaRead metaWrite payloadRead payloadWrite row ⟨none, port, none⟩ =
      ok (.Bound ⟨none, port, none⟩, boundRow row port) := by
  unfold Socket.bind
  simp only [nonzero, ↓reduceIte, UdpEffect.socket_receive_port_eq, Std.bind_ok, boundRow]

private theorem wildcard_check (row : Row) (port : U16) (addresses : UdpAddresses)
    (empty : row.tx.len = 0#usize) :
    Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      (boundRow row port) 0#u32 0#u128 addresses = ok (boundRow row port) := by
  unfold Socket.check_source
  simp only [boundRow, wildcard4, wildcard6, empty_check_sources _ _ empty, Std.bind_ok]
  rfl

private def setRow (s : OwnedUdp) (n : Usize) (row : Row) : OwnedUdp :=
  { s with udp := { s.udp with rows := alloc.vec.Vec.mk (s.udp.rows.slice.set_opt n (some row)) } }

private theorem set_row_values (s : OwnedUdp) (n : Usize) (row : Row) :
    (setRow s n row).udp.rows.slice.val = s.udp.rows.slice.val.set n.val row := by
  unfold setRow
  rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]

private theorem row_mut (s : OwnedUdp) (n : Usize) (row : Row)
    (read : s.udp.rows.slice.val[n.val]? = some row) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.udp.rows n =
      ok (some row, fun item => alloc.vec.Vec.mk (s.udp.rows.slice.set_opt n item)) := by
  change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Row)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice Row) s.udp.rows n = _
  unfold layer.Rows.Blanket.row_mut
  apply thenOk (a := (s.udp.rows.slice, alloc.vec.Vec.mk)) rfl
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Row)
      s.udp.rows.slice n = ok (some row, fun item => s.udp.rows.slice.set_opt n item) := by
    unfold core.slice.Slice.get_mut
    rw [← read]
    rfl
  exact thenOk get rfl

private theorem bind_at (s : OwnedUdp) (h : sockets.UdpHandle) (n : Usize)
    (row : Row) (port : U16)
    (rowOf : sockets.udp.UdpSockets.row_of udpMemory s h = ok (.Ok n))
    (read : s.udp.rows.slice.val[n.val]? = some row)
    (free : row.port = 0#u16) (empty : row.tx.len = 0#usize)
    (source4 : s.udp.source4 = 0#u32) (source6 : s.udp.source6 = 0#u128)
    (nonzero : port ≠ 0#u16)
    (apart : Udp.port_overlaps mem s.udp ⟨none, port, none⟩ = ok false) :
    sockets.udp_calls.UdpSockets.bind udpMemory s h ⟨none, port⟩ =
      ok (.Ok (), setRow s n (boundRow row port)) := by
  have fixed : Udp.bind_at mem s.udp n ⟨none, port, none⟩ =
      ok (.Bound ⟨none, port, none⟩, (setRow s n (boundRow row port)).udp) := by
    have available := owned_udp_read_row s n row read
    have notBound : (row.port != 0#u16) = false := by simp [free]
    simp only [Udp.bind_at, Udp.bind_invalid, Std.bind_ok, available, notBound, Bool.false_eq_true,
      ↓reduceIte, nonzero, apart]
    unfold Udp.bind_row
    apply thenOk (row_mut s n row read)
    apply thenOk (wildcard_bind row port nonzero)
    have checked : Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
        (boundRow row port) s.udp.source4 s.udp.source6 s.udp.addresses = ok (boundRow row port) := by
      rw [source4, source6]
      exact wildcard_check row port s.udp.addresses empty
    exact thenOk checked rfl
  exact udpSockets_checked_bind_of_layer_run (endpoint := ⟨none, port⟩) rowOf (owned_udp_read_row s n row read) free fixed

/-- Use the public UDP mutable view to bind an owned socket to a wildcard
local address and an explicit port, writing the returned view back. -/
def ownedUdpBind (ss : AppVecSockets) (h : sockets.UdpHandle) (port : U16) :
    Result (core.result.Result Unit sockets.udp.BindError × AppVecSockets) := do
  let (udp, put) ← sockets.SocketSet.udp_mut vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss
  let (answer, next) ← sockets.udp_calls.UdpSockets.bind (vecUdpSocketsMemory .Off) udp h ⟨none, port⟩
  ok (answer, put next)

/-- The bind of the UDP table that `ownedUdpBind` ran, and the set with that table. -/
theorem ownedUdpBind_run {s s' : AppVecSockets} {h : sockets.UdpHandle} {port : U16}
    {answer : core.result.Result Unit sockets.udp.BindError} (ran : ownedUdpBind s h port = ok (answer, s')) :
    ∃ next, sockets.udp_calls.UdpSockets.bind udpMemory s.udp h { address := none, port } = ok (answer, next) ∧
      s' = { s with udp := next } := by
  unfold ownedUdpBind at ran
  rw [StackEffect.socket_set_udp_mut_eq, Std.bind_ok] at ran
  obtain ⟨⟨_, next⟩, run, done⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj done
  exact ⟨next, run, rfl⟩

private theorem bind_owned (ss : AppVecSockets) (h : sockets.UdpHandle) (port : U16)
    (next : OwnedUdp)
    {answer : core.result.Result Unit sockets.udp.BindError}
    (call : sockets.udp_calls.UdpSockets.bind udpMemory ss.udp h ⟨none, port⟩ = ok (answer, next)) :
    ownedUdpBind ss h port = ok (answer, { ss with udp := next }) := by
  unfold ownedUdpBind
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk call rfl)

/-- The queues and peer filter of a newly bound owned receive row. -/
structure OwnedUdpReceiveSpace (row : Row) : Prop where
  start : row.rx.start = 0#usize
  empty : row.rx.len = 0#usize
  tail : row.rx.tail = 0#usize
  entries : row.rx.meta.slice.length = 2
  payload : row.rx.payload.slice.length = 1452
  remote : row.remote = none

/-- Both named UDP sockets from the standard owned constructor can bind
distinct nonzero ports. The two row readbacks identify the bound ports and
their empty receive and transmit queues. -/
theorem standard_owned_udp_pair_bind {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB) :
    ∃ (s₃ s₄ : AppVecSockets) (rowA rowB : Row),
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      s₄.udp.udp.rows.slice.val = [rowA, rowB] ∧
      rowA.port = portA ∧ rowB.port = portB ∧ rowA.port ≠ rowB.port ∧
      rowA.rx.len = 0#usize ∧ rowB.rx.len = 0#usize ∧
      rowA.tx.len = 0#usize ∧ rowB.tx.len = 0#usize ∧
      rowA.address = none ∧ rowA.checked4 = .Unchecked ∧
      rowA.tx.start = 0#usize ∧ rowA.tx.tail = 0#usize ∧
      rowA.tx.meta.slice.length = 2 ∧ rowA.tx.payload.slice.length = 1452 ∧
      s₄.udp.entries = s₂.udp.entries ∧ s₄.udp.payload4_max = core.num.Usize.MAX ∧
      sockets.udp.UdpSockets.row_of udpMemory s₄.udp a = ok (.Ok 0#usize) ∧
      rowB.address = none ∧ OwnedSocketIdle s₄ ∧ s₄.udp.count = 2#usize ∧
      rowA.remote = none ∧ OwnedUdpReceiveSpace rowB ∧ rowA.bootstrap = .Off ∧
      ∃ initialRow : Row,
        s₂.udp.udp.rows.slice.val = [initialRow, initialRow] ∧ initialRow.port = 0#u16 ∧
        s₃.udp.udp.rows.slice.val = [rowA, initialRow] ∧
        sockets.udp.UdpSockets.row_of udpMemory s₂.udp a = ok (.Ok 0#usize) ∧
        sockets.udp.UdpSockets.row_of udpMemory s₃.udp b = ok (.Ok 1#usize) := by
  obtain ⟨row, initial, free, rx, tx, txStart, txTail, metaSize, payloadSize, src4, src6, payload4Max, rxIsTx⟩ := standard_owned_udp_initial_rows start
  obtain ⟨_, _, lookupA, lookupB⟩ := standard_owned_udp_pair_lookup pair
  let first := setRow s₂.udp 0#usize (boundRow row portA)
  let second := setRow first 1#usize (boundRow row portB)
  let s₃ : AppVecSockets := { s₂ with udp := first }
  let s₄ : AppVecSockets := { s₃ with udp := second }
  have initial₂ : s₂.udp.udp.rows.slice.val = [row, row] := by rw [pair.native, initial]
  have readA : s₂.udp.udp.rows.slice.val[(0#usize : Usize).val]? = some row := by rw [initial₂]; rfl
  have src4₂ : s₂.udp.udp.source4 = 0#u32 := by rw [pair.native, src4]
  have src6₂ : s₂.udp.udp.source6 = 0#u128 := by rw [pair.native, src6]
  have firstValues : first.udp.rows.slice.val = [boundRow row portA, row] := by
    rw [show first = setRow s₂.udp 0#usize (boundRow row portA) from rfl, set_row_values, initial₂]
    rfl
  have readB : first.udp.rows.slice.val[(1#usize : Usize).val]? = some row := by rw [firstValues]; rfl
  have lookupB' : sockets.udp.UdpSockets.row_of udpMemory first b = ok (.Ok 1#usize) := lookupB
  have secondValues : second.udp.rows.slice.val = [boundRow row portA, boundRow row portB] := by
    rw [show second = setRow first 1#usize (boundRow row portB) from rfl, set_row_values, firstValues]
    rfl
  have apartA : Udp.port_overlaps mem s₂.udp.udp ⟨none, portA, none⟩ = ok false := by
    simpa only [free, ne_eq, not_true_eq_false, false_and, decide_false] using
      owned_udp_two_rows_wildcard_overlap s₂.udp row row portA initial₂ free (.inr free)
  have apartB : Udp.port_overlaps mem first.udp ⟨none, portB, none⟩ = ok false := by
    simpa only [boundRow, differentPorts, and_false, decide_false] using
      owned_udp_two_rows_wildcard_overlap first (boundRow row portA) row portB firstValues free (.inl ⟨rfl, rfl⟩)
  exact ⟨s₃, s₄, boundRow row portA, boundRow row portB,
    bind_owned s₂ a portA first (bind_at _ _ _ _ _ lookupA readA free tx src4₂ src6₂ nonzeroA apartA),
    bind_owned s₃ b portB second (bind_at _ _ _ _ _ lookupB' readB free tx src4₂ src6₂ nonzeroB apartB),
    secondValues, rfl, rfl, differentPorts, rx, rx, tx, tx, rfl, rfl,
    txStart, txTail, metaSize, payloadSize, rfl, pair.payload4Max.trans payload4Max, lookupA, rfl,
    ⟨pair.idle.tcpDeferred, pair.idle.tcpReports, pair.idle.udpDeferred, pair.idle.udpError,
      pair.idle.generation, pair.idle.tcpIdle, pair.idle.tcpFacade⟩,
    pair.count, rfl, ⟨rxIsTx.symm ▸ txStart, rx, rxIsTx.symm ▸ txTail,
      rxIsTx.symm ▸ metaSize, rxIsTx.symm ▸ payloadSize, rfl⟩, rfl,
    row, initial₂, free, firstValues, lookupA, lookupB'⟩

/-- A second named socket cannot bind the first socket's wildcard port.
The same native two-row state remains, with the second row still unbound. -/
theorem standard_owned_udp_pair_same_port_refused {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (port : U16) (nonzero : port ≠ 0#u16) :
    ∃ (s₃ : AppVecSockets) (bound free : Row),
      ownedUdpBind s₂ a port = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b port = ok (.Err .InUse, s₃) ∧
      s₃.udp.udp.rows.slice.val = [bound, free] ∧
      bound.port = port ∧ bound.address = none ∧ free.port = 0#u16 := by
  obtain ⟨row, initial, free, _, tx, _, _, _, _, src4, src6, _, _⟩ := standard_owned_udp_initial_rows start
  obtain ⟨_, _, lookupA, lookupB⟩ := standard_owned_udp_pair_lookup pair
  let first := setRow s₂.udp 0#usize (boundRow row port)
  let s₃ : AppVecSockets := { s₂ with udp := first }
  have initial₂ : s₂.udp.udp.rows.slice.val = [row, row] := by rw [pair.native, initial]
  have readA : s₂.udp.udp.rows.slice.val[(0#usize : Usize).val]? = some row := by rw [initial₂]; rfl
  have src4₂ : s₂.udp.udp.source4 = 0#u32 := by rw [pair.native, src4]
  have src6₂ : s₂.udp.udp.source6 = 0#u128 := by rw [pair.native, src6]
  have firstValues : first.udp.rows.slice.val = [boundRow row port, row] := by
    rw [show first = setRow s₂.udp 0#usize (boundRow row port) from rfl, set_row_values, initial₂]
    rfl
  have readB : first.udp.rows.slice.val[(1#usize : Usize).val]? = some row := by rw [firstValues]; rfl
  have lookupB' : sockets.udp.UdpSockets.row_of udpMemory first b = ok (.Ok 1#usize) := lookupB
  have apart : Udp.port_overlaps mem s₂.udp.udp ⟨none, port, none⟩ = ok false := by
    simpa only [free, ne_eq, not_true_eq_false, false_and, decide_false] using
      owned_udp_two_rows_wildcard_overlap s₂.udp row row port initial₂ free (.inr free)
  have overlap : Udp.port_overlaps mem first.udp ⟨none, port, none⟩ = ok true := by
    simpa only [boundRow, nonzero, ne_eq, not_false_eq_true, true_and, decide_true] using
      owned_udp_two_rows_wildcard_overlap first (boundRow row port) row port firstValues free (.inl ⟨rfl, rfl⟩)
  have refused : sockets.udp_calls.UdpSockets.bind udpMemory first b ⟨none, port⟩ =
      ok (.Err .InUse, first) :=
    udpSockets_checked_bind_in_use (endpoint := ⟨none, port⟩) lookupB' (owned_udp_read_row first 1#usize row readB) free nonzero
      (by intro _ impossible; cases impossible) overlap
  exact ⟨s₃, boundRow row port, row,
    bind_owned s₂ a port first (bind_at _ _ _ _ _ lookupA readA free tx src4₂ src6₂ nonzero apart),
    bind_owned s₃ b port first refused, firstValues, rfl, rfl, free⟩

/-- The second named handle can bind while the first row remains free. -/
theorem standard_owned_udp_bind_second_before_first {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (port : U16) (nonzero : port ≠ 0#u16) :
    ∃ (after : AppVecSockets) (first second : Row),
      ownedUdpBind s₂ b port = ok (.Ok (), after) ∧
      after.udp.udp.rows.slice.val = [first, second] ∧
      first.port = 0#u16 ∧ second.port = port ∧ second.address = none := by
  obtain ⟨row, initial, free, _, tx, _, _, _, _, src4, src6, _, _⟩ := standard_owned_udp_initial_rows start
  obtain ⟨_, _, _, lookupB⟩ := standard_owned_udp_pair_lookup pair
  let next := setRow s₂.udp 1#usize (boundRow row port)
  have initial₂ : s₂.udp.udp.rows.slice.val = [row, row] := by rw [pair.native, initial]
  have read : s₂.udp.udp.rows.slice.val[(1#usize : Usize).val]? = some row := by rw [initial₂]; rfl
  have src4₂ : s₂.udp.udp.source4 = 0#u32 := by rw [pair.native, src4]
  have src6₂ : s₂.udp.udp.source6 = 0#u128 := by rw [pair.native, src6]
  have final : next.udp.rows.slice.val = [row, boundRow row port] := by
    rw [show next = setRow s₂.udp 1#usize (boundRow row port) from rfl, set_row_values, initial₂]
    rfl
  have apart : Udp.port_overlaps mem s₂.udp.udp ⟨none, port, none⟩ = ok false := by
    simpa only [free, ne_eq, not_true_eq_false, false_and, decide_false] using
      owned_udp_two_rows_wildcard_overlap s₂.udp row row port initial₂ free (.inr free)
  exact ⟨{ s₂ with udp := next }, row, boundRow row port,
    bind_owned s₂ b port next (bind_at _ _ _ _ _ lookupB read free tx src4₂ src6₂ nonzero apart),
    final, free, rfl, rfl⟩

#print axioms standard_owned_udp_bind_second_before_first
#print axioms standard_owned_udp_pair_same_port_refused
#print axioms ownedUdpBind
#print axioms standard_owned_udp_pair_bind

end StackGlue.Poll
