import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataHostRow
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeOpenHelpers
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.AddressesOf
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSpec
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Top.Calls.EmitFixed
import TcpLayer.Effect.Tcp.WriteChosen

/-! # Native layer preparation and emission of the selected six-byte data segment -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem bindOneOk {α β : Type} {run : Result α} {a : α} {f : α → Result β}
    {target : Result β} (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem bindPairOk {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]
  exact rest

/-- Exact IPv4 request metadata produced by native TCP for this segment length. -/
theorem loopback_send_of_with_data26 :
    send_of_with (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      26#usize 0#u8 none = ok loopbackData26IpSend := by
  rw [TcpEffect.send_of_with_eq, TcpEffect.addresses_of_eq]
  dsimp only
  have addr : addresses.Address.v4 bareIpLoopbackCidr.address =
      ok (.V4 loopbackIpv4Octets) := by
    unfold addresses.Address.v4
    simp only [lift, Std.bind_ok, ok.injEq, addresses.Address.V4.injEq]
    apply Aeneas.Std.Array.ext
    rw [CodecMeaning.u32_to_be_bytes]
    unfold bareIpLoopbackCidr loopbackIpv4Octets
    decide
  have max32 : core.num.U32.MAX = 4294967295#u32 :=
    UScalar.eq_of_val_eq (by unfold core.num.U32.MAX U32.rMax; decide)
  have len : fictionet_interface_datagrams.length 26#usize = ok 26#u32 := by
    unfold fictionet_interface_datagrams.length
    rw [max32,
      show lift (UScalar.cast .Usize 4294967295#u32) = ok (UScalar.cast .Usize 4294967295#u32) from rfl,
      Std.bind_ok, ite_eq_right (by intro tooLong; scalar_tac)]
    congr 1
    exact UScalar.eq_of_val_eq (by scalar_tac)
  rw [addr, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.uncurry_apply_pair, len, Std.bind_ok]
  unfold loopbackData26IpSend PROTOCOL
  rfl

/-- The native chosen data row supplies the actual lower-layer send request. -/
theorem loopback_echo_host_prepare_request
    (host chosen : AppVecTcpHost) (row : LoopbackTcpRow) (slot len : Usize)
    (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (choose : Tcp.choose_len vecTcpMemory host 0#u64 = ok (some len, chosen))
    (prepared : chosen.prepared = .Row slot)
    (lookup : chosen.rows.slice.val[slot.val]? = some row)
    (masked : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (nativeRequest : send_of_with row.incarnation.ends.network len 0#u8 none = ok request) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
      ok (some { len := len, requested := request, least := 0#usize }, chosen) := by
  rw [Tcp.layer_prepare_eq]
  apply bindPairOk choose
  dsimp only
  rw [prepared]
  dsimp only
  have read : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row chosen.rows slot =
      ok (some row) := (loopback_vec_row chosen.rows slot).trans (congrArg Result.ok lookup)
  rw [read, Std.bind_ok]
  dsimp only
  have maskLift : (lift (row.incarnation.cold_mask &&& conn.COLD_TX) : Result U8) = ok 0#u8 := by
    rw [masked]
    rfl
  rw [maskLift, Std.bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
  rw [nativeRequest, Std.bind_ok]
  cases chosen
  cases prepared
  rfl

/-- The native chosen data row supplies the actual 26-byte send request. -/
theorem loopback_echo_six_bytes_host_prepare
    (host chosen : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (choose : Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 26#usize, chosen))
    (prepared : chosen.prepared = .Row slot)
    (lookup : chosen.rows.slice.val[slot.val]? = some row)
    (masked : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
      ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, chosen) :=
  loopback_echo_host_prepare_request host chosen row slot 26#usize loopbackData26IpSend choose
    prepared lookup masked (by rw [network]; exact loopback_send_of_with_data26)

/-- A successful selected-row write records the same native sent result in
that slot. The row count controls the next native round-robin turn. -/
theorem loopback_echo_six_bytes_host_emit
    (chosen : AppVecTcpHost) (row sent : LoopbackTcpRow) (slot next : Usize)
    (out out' : Slice U8)
    (clock : chosen.clock = 0#u64) (prepared : chosen.prepared = .Row slot)
    (lookup : chosen.rows.slice.val[slot.val]? = some row) (now : row.now = 0#u64)
    (write : output.Conn.write bRef bMut eRef eMut row chosen.built out = ok (true, out'))
    (record : output.Conn.sent bRef bMut eRef eMut row chosen.built 0#u64 = ok sent)
    (increment : slot + 1#usize = ok next)
    (table : chosen.built.plan.text = 0#u64 ∨ FlightCapWf (runsLaw vecTcpStorageLaws) sent.flight) :
    let rows := alloc.vec.Vec.mk (chosen.rows.slice.set_opt slot (some sent))
    let turn := if next < rows.slice.len then next else 0#usize
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
      ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') := by
  let rows := alloc.vec.Vec.mk (chosen.rows.slice.set_opt slot (some sent))
  let turn := if next < rows.slice.len then next else 0#usize
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
    ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out')
  have read : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut chosen.rows slot =
      ok (some row, fun nextRow => alloc.vec.Vec.mk (chosen.rows.slice.set_opt slot nextRow)) :=
    (loopback_vec_row_mut chosen.rows slot).trans
      (congrArg (fun found => ok (found, fun nextRow => alloc.vec.Vec.mk (chosen.rows.slice.set_opt slot nextRow))) lookup)
  have seated : tcpRows.row rows slot = ok (some sent) := by
    simpa using (vecTcpStorageLaws.write_row_mut chosen.rows slot row _ read sent).2 slot
  refine TcpTop.emit_fixed vecTcpStorageLaws (fun _ _ => rfl) ?_ (table.imp id fun fits i found picked here => ?_)
  rotate_left
  · obtain rfl := Prepared.Row.inj (prepared.symm.trans picked)
    obtain rfl := Option.some.inj (Library.ok_inj (seated.symm.trans here))
    exact fits
  rw [Tcp.write_chosen_eq]
  apply bindPairOk (loopback_step_clock_zero chosen clock)
  dsimp only
  rw [prepared]
  dsimp only
  rw [read, Std.bind_ok, Std.uncurry_apply_pair]
  have written : (do
        let (ok_, emitted) ← output.Conn.write bRef bMut eRef eMut row chosen.built out
        if ok_ = true then
          let at_ ← if (0#u64 : U64) > row.now then ok 0#u64 else ok row.now
          let reached ← output.Conn.sent bRef bMut eRef eMut { row with now := at_ } chosen.built 0#u64
          ok (alloc.vec.Vec.mk (chosen.rows.slice.set_opt slot (some reached)), emitted)
        else ok (alloc.vec.Vec.mk (chosen.rows.slice.set_opt slot (some row)), emitted)) = ok (rows, out') := by
    apply bindPairOk write
    rw [ite_eq_left rfl, ite_eq_right (by rw [now]; decide), Std.bind_ok]
    change (do
      let reached ← output.Conn.sent bRef bMut eRef eMut row chosen.built 0#u64
      ok (alloc.vec.Vec.mk (chosen.rows.slice.set_opt slot (some reached)), out')) = _
    exact bindOneOk record rfl
  apply bindPairOk written
  change (do
    let advanced ← slot + 1#usize
    let count ← tcpRows.count rows
    if advanced < count then ok ({ chosen with rows := rows, turn := advanced, prepared := .Nothing }, out')
    else ok ({ chosen with rows := rows, turn := 0#usize, prepared := .Nothing }, out')) = _
  have count : tcpRows.count rows = ok rows.slice.len := by
    change (do
      let view ← (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref rows
      ok view.len) = _
    exact bindOneOk (a := rows.slice) rfl rfl
  apply bindOneOk increment
  apply bindOneOk count
  by_cases within : next < rows.slice.len
  · rw [ite_eq_left within, show turn = next by exact ite_eq_left within]
  · rw [ite_eq_right within, show turn = 0#usize by exact ite_eq_right within]

#print axioms loopback_send_of_with_data26
#print axioms loopback_echo_host_prepare_request
#print axioms loopback_echo_six_bytes_host_prepare
#print axioms loopback_echo_six_bytes_host_emit

end StackGlue.Poll
