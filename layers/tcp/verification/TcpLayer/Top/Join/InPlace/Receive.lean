import TcpLayer.Top.Join.InPlace.Step
import TcpLayer.Lemmas.Data.Recv.ReceiveInPlace
import TcpLayer.Top.Join.ResolutionHost.ConnWaiter

/-! # A RECEIVE on a row of the table keeps the open relation -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A RECEIVE of `count` unread octets on the row itself, CLOSED rows included. -/
theorem receive_in_place_open
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} (data : Slice U8)
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row = ok (some row, back))
    (owned : TcpEffect.ownsName row nm.generation)
    (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val)
    (consumed : user.Conn.consume
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row') :
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with rows := back (some row') } (log ++ es)
      (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))),
        .up (.answer (.inl (.Received count, ringBytes (bufLaw laws) row.recv_buffer)))]) := by
  refine related.of_in_place (.inr ⟨_, _, rfl⟩)
    (.of_write laws place rfl (.of_waiter (TcpEffect.consume_keeps_waiter consumed))) fun base names => ?_
  obtain ⟨_, _, rows, _⟩ := base.witness
  have slot : SlotSome mem s nm.row row := by
    obtain ⟨found, _, seen, again⟩ := laws.rows.1 s.rows nm.row
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (again.symm.trans place)
    exact slotSome_of_read laws (rows.1.count_ok.imp fun _ is => is.1) seen
  have id_ : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId tcpNameId; rw [owned.1]
  obtain ⟨es, after, timed, off⟩ := TcpLayerTopDataRecv.receive_in_place_plus base data
    (fun given => id_ ▸ names.named slot given) place owned some_ held consumed
  exact ⟨es, _, after, timed, fun _ _ same => by cases same; exact off⟩

#print axioms receive_in_place_open

end TcpLayerTopJoin
