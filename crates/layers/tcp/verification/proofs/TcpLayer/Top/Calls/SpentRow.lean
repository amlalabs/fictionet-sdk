import LayerTcpAcceptance.GivenUpRow
import TcpLayer.Lemmas.ReceiveGives.Row
import TcpLayer.Top.Calls.DialledRow
import TcpLayer.Top.Calls.NameOver

/-! # The CLOSED row of an active OPEN that took no octet

`spent_of_nothing`: nothing waits on the row, since nothing came. RFC 9293 3.10.3: a RECEIVE gives what was
received. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerReceiveGives
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec.Received (rest)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}

theorem spent_of_nothing (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) b route))⟩ ∈ toHostLog (project l))
    (acked : Acked (ranIn (toHostLog (project l)) (tcpNameId nm)))
    (nothing : ∀ a, rcvdData a (ranIn (toHostLog (project l)) (tcpNameId nm)) = 0)
    (slot : SlotSome mem s nm.row row) (same : row.generation = nm.generation)
    (closed : row.incarnation.state = .Closed) : Spent row := by
  refine ⟨closed, fun owned => ?_⟩
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have named := mem_names_of_conn_mem opened
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [same]
  have numbered : row.generation ≠ 0#u64 := fun zero => by
    have positive := (rows.rows.gen_mono nm.row nm.generation named).1
    rw [← same, zero] at positive
    exact absurd positive (by decide)
  by_cases gone : RecordGivenUp (subLog (tcpNameId nm) (toHostLog (project l)))
  · exact (TcpLayerAcceptance.row_of_given_up rel slot numbered owned (is ▸ gone)).2.1
  obtain ⟨inc, last, -, -, unread, -⟩ :=
    unread_of_closed own rows base.opened slot closed numbered owned (is ▸ named) (is ▸ gone)
  rw [is] at last
  have none_ : rcvdData inc.agreed inc.proto = 0 := by
    by_cases quiet : NoSegments inc.proto ∧ (entries inc.log).any Entry.openCall = false
    · exact nothing_of_unheard (List.filterMap_eq_nil_iff.mpr fun e inside => by
        cases e with
        | received => exact (quiet.1 _ inside (.inr ⟨_, rfl⟩)).elim
        | _ => rfl)
    · rw [Conn.proto, sole_log own (base.opened.first _) (rows.rows.listen_start_clean _ named)
        (TcpLayerCookie.mem_subLog_of_conn_mem' opened) last quiet acked]
      exact nothing _
  have empty : peerOctets inc.agreed inc.proto = [] :=
    List.eq_nil_of_length_eq_zero ((TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData _ _).trans none_)
  have length := congrArg List.length unread
  rw [rest, show proj (entries inc.log) = inc.proto from rfl, empty, List.drop_nil, List.length_map, unreadOf, tcpOcts,
    List.length_map, TcpLayerTopDataRecv.ringBytes_length (bufLaw laws) _ (rows.rows.slot_wf _ _ slot).recv_ring]
    at length
  exact UScalar.eq_of_val_eq length.symm

end TcpTop
