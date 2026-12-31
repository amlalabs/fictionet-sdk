import TcpLayer.Top.Calls.IoAnswersCore

/-! # The log of an open row, as the invariant reads it

The rows stand for the connections of one reading of the log. What the invariant says of a row that is not CLOSED
(`ActiveRowInc`) is a fact about the current connection of its name. -/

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

theorem active_connectionLog (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed)
    {P : Inc Msg → List (Ev Msg) → Prop}
    (holds : ∀ cs inc, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) cs (tcpCookieTags cookieKey) →
      current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (inc, inc.log) →
      ActiveRowInc deviceMtu mem laws s cs (project l) nm.row row inc → P inc inc.log) :
    ConnectionLog config key cookieKey deviceMtu l nm P := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot open_
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
  have inNames : tcpNameId nm ∈ HostForm.names (toHostLog (project l)) := is ▸ active.in_names
  have last : (cs (tcpNameId nm)).getLast? = some inc := is ▸ active.latest
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length (own.1 _ inNames).2.2.2.2.2.1
  have now := length ▸ Uniq.current_last _ _ last
  exact ⟨cs, inc, inc.log, inNames, own, now,
    takes_first own rows (fun l => l.headD 0) (fun _ _ => rfl) _ inNames inc _ now, holds cs inc own now active⟩

end TcpTop

#print axioms TcpTop.active_connectionLog
