import TcpLayer.Top.Calls.Status
import TcpLayer.Top.Calls.IoAnswersCore

/-! # What STATUS tells of the row of a place -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName TcpStatus)

set_option autoImplicit false

namespace TcpRan

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {host : Tcp M Bf Rn Rw Ow} {nm : TcpName}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {laws : TcpStorageLaws mem} {log : List TcpSettleEv} {events : List LayerEvSettle} {place : Usize} {row : conn.Conn Bf Rn}

/-- A name with a STATUS is that of a row that is not CLOSED. -/
theorem row_of_status (laws : TcpStorageLaws mem) {told : TcpStatus}
    (named : stream.Tcp.status mem host nm = ok (some told)) :
    ∃ row back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows nm.row = ok (some row, back) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows nm.row = ok (some row) ∧
      TcpEffect.ownsName row nm.generation ∧ row.incarnation.state ≠ .Closed := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 host.rows nm.row
  by_contra no
  have none_ := TcpTop.status_none read fun row is owned => by
    subst is
    exact by_contra fun live => no ⟨row, back, select, read, owned, live⟩
  cases Library.ok_inj (named.symm.trans none_)

/-- The name of a row that is not CLOSED and that the program holds has a STATUS. -/
theorem status_of_row (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows place = ok (some row))
    (open_ : row.incarnation.state ≠ .Closed) (owned : row.orphaned = false) :
    ∃ told, stream.Tcp.status mem host ⟨place, row.generation⟩ = ok (some told) :=
  (TcpTop.status_live read ⟨rfl, owned⟩ open_ (TcpTop.row_wf_of_rel live read owned).1.sized.2.1).imp fun _ => And.left

/-- Where no name has a STATUS, the row is CLOSED or the program released it. -/
theorem row_gone (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (none_ : ∀ generation, stream.Tcp.status mem host ⟨place, generation⟩ = ok none)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows place = ok (some row)) :
    row.incarnation.state = .Closed ∨ row.orphaned = true := by
  by_contra no
  obtain ⟨open_, held⟩ := not_or.mp no
  obtain ⟨_, told⟩ := status_of_row live read open_ (Bool.eq_false_of_not_eq_true held)
  cases Library.ok_inj (told.symm.trans (none_ _))

end TcpRan
