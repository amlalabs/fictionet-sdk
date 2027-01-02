import TcpLayer.Effect.RowKept.User.Consume
import TcpLayer.Top.Join.InPlace.Step
import TcpLayer.Lemmas.Data.Recv.ReceiveInPlace
import TcpLayer.Top.Join.ResolutionHost.Consumed

/-! # A RECEIVE on a row of the table keeps the open relation -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopRowsInvPlus TcpLayerStepClock

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A read on the row itself, CLOSED rows included, is the RECEIVE of what it gives, at `now`. -/
theorem receive_in_place_open
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now : U64)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    {nm : fictionet_interface_streams.tcp.TcpName} {asked : Usize} (data : Slice U8)
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row = ok (some row, back))
    (owned : TcpEffect.ownsName row nm.generation)
    {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (ran : TcpLayerTopDataRecv.ReadInPlace laws row asked x row') :
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with clock := effNow s now, rows := back (some row') } (log ++ es)
      (h ++ [.above (.call (.inl (.ReceiveRead nm asked, data))), .up (.answer (.inl x))]) ∧
      (openResolutionFormWithSettle config deviceMtu key cookieKey).At
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now) es ∧
      OnTime (openResolutionFormWithSettle config deviceMtu key cookieKey) log es
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now)
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now) ∧
      OnlyAborts (project es) := by
  have kept : RowsTaken mem (takenAt (.ReceiveRead nm asked) x.1) s
      { s with clock := effNow s now, rows := back (some row') } := by
    cases ran with
    | given _ _ consumed => exact .of_write laws place rfl (HeldStill.of_consume consumed)
    | nothing | refused => exact (RowsKept.of_same_back laws place rfl).taken
  have stable : RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6) s
      { s with clock := effNow s now, rows := back (some row') } :=
    .of_write laws place rfl (fun _ _ => rfl) (by
      cases ran with
      | given _ _ consumed => exact TcpEffect.consume_marker consumed
      | nothing | refused => rfl)
  have settled : TcpTop.SettledKept mem s { s with clock := effNow s now, rows := back (some row') } := by
    cases ran with
    | given _ _ consumed => exact .of_write laws place rfl fun _ => TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» consumed
    | nothing | refused => exact .of_rel (.of_write laws place rfl (fun _ _ => id) id)
  refine related.of_in_place now id (.of_same rfl rfl rfl) settled kept stable fun lasting base names => ?_
  obtain ⟨_, _, rows, _⟩ := base.witness
  have slot : SlotSome mem s nm.row row :=
    slotSome_of_read laws (rows.1.count_ok.imp fun _ is => is.1)
      (TcpLayerTopDataUserHelpers.selected_row laws place).1
  have id_ : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId tcpNameId; rw [owned.1]
  obtain ⟨es, is, after, timed, onTime, off⟩ := TcpLayerTopDataRecv.receive_in_place_plus now base data
    (fun given => id_ ▸ names.named slot given) place owned ran
  exact ⟨es, after, timed, onTime, names.of_row_step lasting base.toRel (.inr ⟨_, _, rfl⟩) after.toRel kept timed
    fun _ _ same => by cases same; exact off, is ▸ .receive _ _ _⟩

/-- The next `count` unread octets, read on the row itself at `now`. -/
theorem consume_in_place_open (now : U64)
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
      { s with clock := effNow s now, rows := back (some row') } (log ++ es)
      (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))),
        .up (.answer (.inl (.Received count, ringBytes (bufLaw laws) row.recv_buffer)))]) ∧
      (openResolutionFormWithSettle config deviceMtu key cookieKey).At
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now) es ∧
      OnTime (openResolutionFormWithSettle config deviceMtu key cookieKey) log es
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now)
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now) ∧
      OnlyAborts (project es) :=
  receive_in_place_open now related data place owned (.given some_ (Nat.min_eq_left held).symm consumed rfl)

end TcpLayerTopJoin
