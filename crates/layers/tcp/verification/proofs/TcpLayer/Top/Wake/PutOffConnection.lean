import RfcFormTcpHeldSettings
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.Calls.ActiveLog
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.PutOffOnly
import TcpLayer.Top.Calls.TimedOut
import TcpLayer.Top.Wake.PutOff
import TcpLayer.Effect.Conn.ResetTos

/-! # A connection that is put off, on its record

RFC 9293 3.9.1.9: a segment goes between the ends of its connection, with the Differentiated Services field the
application set last. So what holds of every segment put off at the host's clock holds of the addresses and of the octet
that the record gives a connection, in every reading of it, once the connection is put off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop (localAddrOf remoteAddrOf)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAcceptance TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}

/-- A connection that holds one pair is between its ends. -/
theorem pair_of_tcbs {c : Inc Msg} {pair : Lookup.Pair AddressesRoutes.Address}
    (holds : Uniq.tcbsOf c = [pair]) : c.pair = pair := by
  unfold Uniq.tcbsOf at holds
  grind

private theorem addresses_of_ends (ends : conn.Ends) : (endsToPair ends).localSocket.address = localAddrOf ends.network ∧
    (endsToPair ends).remoteSocket.address = remoteAddrOf ends.network := by
  rcases ends with ⟨_ | _⟩ <;> exact ⟨rfl, rfl⟩

/-- In every reading, the last connection log of the record of a row with a pair holds that pair, and no other. -/
theorem tcbsOf_row (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (paired : HasFourTuple row.state) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} (last : (cs (slotRecordId i row)).getLast? = some c) : Uniq.tcbsOf c = [endsToPair row.ends] := by
  obtain ⟨_, base, -⟩ := rel.2
  obtain ⟨_, own, rows, -⟩ := base.witness
  have named := (active_of_open rows.rows slot fun closed => by rw [closed] at paired; exact paired).choose_spec.1.in_names
  exact (Uniq.recordAt_tcbs (reads.1 _ named) last).symm.trans (congrArg (·.tcbs)
    ((recordAt_same_reading base.toRel own rows.rows reads named).trans
      (recordAt_tcb own rows.rows slot paired)))

/-- The row of a connection that is put off has both its ends. They are those of the connection in every reading of its record, and
the row has the octet that the record has set last. What holds of every segment put off at the host's clock holds of it. -/
theorem PutOffOnly.connection_row (all : PutOffOnly mem s.clock.val Q s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat} (put : PutOff mem s nm)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log)) :
    ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ HasFourTuple row.incarnation.state ∧
      c.pair.localSocket.address = localAddrOf row.incarnation.ends.network ∧
      c.pair.remoteSocket.address = remoteAddrOf row.incarnation.ends.network ∧
      (rowTos row).val = 4 * (servicesOf (subLog nm (toHostLog (project l)))).getLast?.getD 0 ∧
      Q none row.incarnation.ends.network (rowTos row) := by
  obtain ⟨at_, i, row, slot, rfl, open_, marked⟩ := put
  have called : ∀ x ∈ subLog (slotRecordId i row) (toHostLog (project l)), ∀ t call, x.ev ≠ .rebuilt (.user t call) := by
    intro x there t call is
    obtain ⟨n, place⟩ := List.mem_iff_getElem?.mp (Uniq.mem_subLog there)
    rcases reads.2.cookieOpensOk.2 n (slotRecordId i row) x _ place is with ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩, _⟩
  obtain ⟨_, base, -⟩ := rel.2
  obtain ⟨_, own, rows, -⟩ := base.witness
  obtain ⟨connects, holds⟩ := all.row base.toRel at_ slot.choose_spec.2.2 marked
  have paired : HasFourTuple row.incarnation.state := by
    cases state : row.incarnation.state with
    | Closed => exact absurd state open_
    | Listen => exact absurd state connects
    | _ => trivial
  obtain ⟨_, active, -⟩ := active_of_open rows.rows slot open_
  have named := active.in_names
  have pair := pair_of_tcbs (tcbsOf_row rel slot paired reads (last_now reads named now).1)
  have settings := Uniq.settingsNow_of_held (cfg := tcpEndpointConfig) own named (base.toRel.opened.first _) active.latest
    (.inl (recordAt_tcb own rows.rows slot paired ▸ List.cons_ne_nil _ _))
  have octet := active.matched.settings_sync.2.2.2.2.2.2.2.1.symm.trans (congrArg Settings.diffserv settings)
  refine ⟨i, row, slot, rfl, paired, ?_, ?_, ?_, holds⟩
  · rw [pair]; exact (addresses_of_ends row.incarnation.ends).1
  · rw [pair]; exact (addresses_of_ends row.incarnation.ends).2
  · rw [← diffservNow_record called, diffservNow, ← octet, ← TcpLayerTopHandshakeSynRecvArmRstItem.tos_mask_div4]
    unfold rowTos
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (TcpLayerTopHandshakeSynRecvArmRstItem.tos_mask_mod4 _))).symm

/-- What holds of every segment put off at the host's clock holds of a connection that is put off: of its addresses, and
of the Differentiated Services field that its record has set last. -/
theorem PutOffOnly.connection (all : PutOffOnly mem s.clock.val Q s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat} (put : PutOff mem s nm)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log)) :
    ∃ network tos, c.pair.localSocket.address = localAddrOf network ∧ c.pair.remoteSocket.address = remoteAddrOf network ∧
      tos.val = 4 * (servicesOf (subLog nm (toHostLog (project l)))).getLast?.getD 0 ∧
      Q none network tos :=
  have ⟨_, _, _, _, _, local_, remote, octet, holds⟩ := all.connection_row rel put reads now
  ⟨_, _, local_, remote, octet, holds⟩

#print axioms PutOffOnly.connection

end TcpTop
