import TcpLayer.Lemmas.ReceiveGives.Row
import TcpLayer.Top.Calls.Relation

/-! # The connection of a CLOSED row is over

`closed_row_over`: a reading of the log has the connection of the row's name ended: closed, aborted, reset, refused or
timed out (RFC 9293 3.3.2: CLOSED is "no connection state at all"). That is so while the reset it ends with waits to
go (3.10.5, RFC 1122 4.2.2.13), and after an ABORT, which `closed_row_reads` leaves out. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerReceiveGives
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn}

theorem closed_row_over (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (numbered : nm.generation ≠ 0#u64)
    (closed : row.incarnation.state = .Closed) :
    ∃ cs, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) cs (tcpCookieTags cookieKey) ∧
      ∃ c log, current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log) ∧
        ended (proj (entries log)) = true := by
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
  have inNames := names.named slot (named ▸ numbered)
  have over := TcpLayerReceiveGives.ended_of_closed rows slot closed inNames
  rw [is] at inNames over
  have record := own.1 _ inNames
  obtain ⟨c, last⟩ : ∃ c, (cs (tcpNameId nm)).getLast? = some c := by
    obtain ⟨⟨c, rest, is, -⟩, -⟩ := record
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length record.2.2.2.2.2.1
  exact ⟨cs, own, c, c.log, length ▸ Uniq.current_last _ _ last, over c last⟩

end TcpTop
