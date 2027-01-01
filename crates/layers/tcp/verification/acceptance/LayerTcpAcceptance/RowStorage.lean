import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Top.Calls.Relation

/-! # The storage of an open row is as long as its size says

`arrive_rfc` speaks of one row and `take_dispatch_rfc` of a list of rows, and both take this as a premise. It holds in
every state that calls reach (`row_storage`), and there both stand without it: `arrive_rfc_of_calls`,
`take_dispatch_rfc_of_calls`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A row in neither TIME-WAIT nor CLOSED has its storage, and that is as long as the size. -/
theorem row_storage (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (waits : row.incarnation.state ≠ .TimeWait) (open_ : row.incarnation.state ≠ .Closed) :
    ∃ octets, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.recv_buffer.storage = ok octets ∧
      octets.length = row.recv_buffer.size.val := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  exact ⟨_, (bufLaw laws).as_ref _, ((rows.1.slot_wf i row slot).recv_wf (LetGo.not_of_live waits open_)).stored⟩

/-- `arrive_rfc` without its premise on the storage, for any row of a host that calls reach: when `arrive_open` takes a
segment that `rfc/tcp` decodes, the row answers it as RFC 9293 3.10.7.4 says, with the checks of RFC 7323 and RFC 5961, and
RCV.NXT goes past the text that fits the window and the free room of the storage. The bounds on the sequence numbers stay as
premises. -/
theorem arrive_rfc_of_calls (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    type_of% (TcpLayerArrive.arrive_rfc mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (row_storage rel slot)) :=
  TcpLayerArrive.arrive_rfc _ _ _ _ row (row_storage rel slot)

/-- `row_storage` of the rows of a host as a list. -/
private theorem rows_stored (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {rs : List (Option (conn.Conn Bf Rn))} {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (length : count.val = rs.length)
    (read : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (row : conn.Conn Bf Rn) (inside : some row ∈ rs) (est : row.incarnation.state = .Established) :
    ∃ octets, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.recv_buffer.storage = ok octets ∧
      octets.length = row.recv_buffer.size.val := by
  obtain ⟨at_, before, here⟩ := List.mem_iff_getElem.mp inside
  have bound : at_ < 2 ^ UScalarTy.Usize.numBits := Nat.lt_trans (by omega) count.hBounds
  obtain ⟨i, rfl⟩ : ∃ i : Usize, i.val = at_ := ⟨_, UScalar.ofNatCore_val_eq bound⟩
  have slot : SlotSome mem s i row :=
    ⟨count, counted, length ▸ before, by rw [read i before, List.getElem?_eq_getElem before, here]; rfl⟩
  exact row_storage rel slot (by simp [est]) (by simp [est])

/-- `take_dispatch_rfc` without its premise on the storage, for any host that calls reach: `Tcp::take` drops a datagram that
`rfc/tcp` does not decode, and gives any other segment to the connection, to the listener or to the reset that the lookup of
`rfc/tcp` picks among the rows `rs`, or says that it is not taken. -/
theorem take_dispatch_rfc_of_calls (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst) :
    type_of% fun s' rs count dgram network bytes syns traffic now mtu arrived counted length read write cache =>
      TcpLayerCalls.take_dispatch_rfc lw laws.rows laws.buf s s' rs count dgram network bytes syns traffic now mtu arrived
        counted length read write cache (rows_stored rel counted length read) :=
  fun _ _ _ _ _ _ _ _ _ _ _ counted length read write cache =>
    TcpLayerCalls.take_dispatch_rfc lw laws.rows laws.buf _ _ _ _ _ _ _ _ _ _ _ _ counted length read write cache
      (rows_stored rel counted length read)

end TcpLayerAcceptance
