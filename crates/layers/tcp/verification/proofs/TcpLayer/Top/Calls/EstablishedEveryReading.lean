import TcpLayer.Top.Calls.EstablishedAcked
import TcpLayer.Top.Calls.Handshake

/-! # A connection in ESTABLISHED, in every reading of the log

The layer may read its log in more than one way. Where the row is in ESTABLISHED, the handshake is done, the connection is not over
and it owes no reset that ends it, in all of them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName} {row : conn.Conn Bf Rn}

theorem established_every_reading (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (is : row.incarnation.state = .Established) {ds : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (project l)) ds
      (tcpCookieTags cookieKey)) {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log)) :
    established c.agreed (proj (entries log)) = true ∧ ended (proj (entries log)) = false ∧
      awaitingRstClose (proj (entries log)) = false := by
  have acked := rel.established_acknowledged ((row_state_some read).trans (by rw [is]; rfl))
  have acked := Library.ok_inj ((row_syn_acknowledged_some read).symm.trans acked)
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot fun closed => nomatch is.symm.trans closed
  have record_ : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
  obtain ⟨d, last, -, -, -, -, -, -, proto⟩ := open_every_reading base.toRel own rows.rows reads active
  have going := (Uniq.ended_protoRel proto).symm.trans active.2.2.2.not_ended
  have length := congrArg List.length (reads.1 _ active.in_names).2.2.2.2.2.1
  rw [List.length_map] at length
  rw [← record_, length, Uniq.current_last _ _ last] at now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj now)
  refine ⟨?_, going, (Uniq.lastRxTx_protoRel proto).symm.trans active.2.2.2.not_awaiting_rst⟩
  refine (Uniq.established_eq _ _ proto).symm.trans ((established_of_active own rows.rows active ?_).trans ?_)
  · change HasFourTuple row.incarnation.state
    rw [is]; trivial
  · simpa [is, hasSyn] using acked

end TcpTop
