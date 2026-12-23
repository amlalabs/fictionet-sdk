import TcpLayer.Lemmas.ReceiveGives.Next
import TcpLayer.Lemmas.ReceiveGives.Row
import TcpLayer.Top.Calls.Relation

/-! # What the next RECEIVE gives is fixed by the log

`receive_gives_unread`: after the log of the host, any reading of any longer log gives the next RECEIVE on a name
the first octets of what its row has unread, and no others (RFC 9293 3.10.3). A RECEIVE is the next one when no
other event of the name is between.

The row's connection is past the handshake, or CLOSED and not aborted. Before that the row has nothing to
give; that the rules allow no octet there either is not said. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerReceiveGives
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn}

theorem receive_gives_unread (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation)
    (opened : row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .SynSent ∧
      row.incarnation.state ≠ .SynReceived)
    (kept : row.incarnation.state = .Closed → nm.generation ≠ 0#u64 ∧
      ¬ RecordGivenUp (subLog (tcpNameId nm) (toHostLog (project l))))
    {more : List (HostEv Msg)} {x : Tagged Msg} {after : List (Tagged Msg)} {t : Nat} {d : Bytes}
    (next : subLog (tcpNameId nm) more = x :: after) (receive : x.ev = .entry (.user t (.receive d)))
    {ds : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l) ++ more) ds (tcpCookieTags cookieKey)) :
    d <+: unreadOf laws row := by
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [owned.1]
  suffices last : ∃ inc, (cs (tcpNameId nm)).getLast? = some inc ∧ tcpNameId nm ∈ HostForm.names (toHostLog (project l)) ∧
      Uniq.pevs inc ≠ [] ∧ (ended inc.proto = true → nextStart inc.toConn = .fresh) ∧
      rest inc.agreed (entries inc.log) = (unreadOf laws row).map some by
    obtain ⟨inc, last, inNames, some_, fresh, same⟩ := last
    have two := reads.1 (tcpNameId nm) (by
      rw [Uniq.names_append]; exact List.mem_append_left _ inNames)
    rw [Uniq.subLog_append, next] at two
    refine prefix_of_map_some (same ▸ ?_)
    exact next_in_rest (own.1 _ inNames) two (rows.rows.reopen_no_syn_data _ inNames)
      (rows.rows.listen_start_clean _ inNames) last some_
      (rows.rows.all_syns_ws _ inNames inc (List.mem_of_getLast? last)) fresh receive
  by_cases closed : row.incarnation.state = .Closed
  · obtain ⟨numbered, kept⟩ := kept closed
    have inNames := names.named slot (owned.1 ▸ numbered)
    obtain ⟨inc, last, over, fresh, same, -⟩ := unread_of_closed own rows base.open_first slot closed
      (owned.1 ▸ numbered) owned.2 inNames (is ▸ kept)
    have at_ : (cs (slotRecordId nm.row row))[(cs (slotRecordId nm.row row)).length - 1]? = some inc := by
      rwa [← List.getLast?_eq_getElem?]
    rw [is] at last inNames at_
    exact ⟨inc, last, inNames, Uniq.pevs_ne_nil (own.1 _ inNames) at_ over fun h =>
      Uniq.carried_proj_nil (own.1 _ inNames) (rows.rows.listen_start_clean _ inNames) at_ (.inr h),
      fun _ => fresh, same⟩
  · obtain ⟨inc, active, live, same, -⟩ := unread_of_open own rows.rows base.open_first slot closed
    have last := active.2.2.1
    have inNames := active.in_names
    have at_ : (cs (slotRecordId nm.row row))[(cs (slotRecordId nm.row row)).length - 1]? = some inc := by
      rwa [← List.getLast?_eq_getElem?]
    rw [is] at last inNames at_
    refine ⟨inc, last, inNames, fun none_ => ?_, fun over => (nomatch live.symm.trans over), same⟩
    have stage : phase inc.agreed inc.proto = rowPhase row := active.2.2.2.phase_eq
    have synced : rowPhase row = .synchronized := by
      unfold rowPhase
      change (match row.incarnation.state with
        | .Closed | .Listen => _ | .SynSent => _ | .SynReceived => _ | _ => _) = _
      cases state : row.incarnation.state <;> simp_all
    obtain ⟨first, -⟩ := Uniq.carried_first (own.1 _ inNames) at_ fun h =>
      Uniq.carried_proj_nil (own.1 _ inNames) (rows.rows.listen_start_clean _ inNames) at_ (.inr h)
    rw [Uniq.proto_eq_carried_append_pevs, none_, List.append_nil, synced] at stage
    rcases first with first | ⟨y, first⟩ <;> rw [first] at stage
    · cases stage
    · have none' : established inc.agreed [.received y] = false := Uniq.established_false_of_txs_nil _ _ rfl
      have noFin : ourFinSeq [.received y] = none := rfl
      have noSyn : ourSyns [.received y] = [] := rfl
      unfold phase at stage
      rw [none', noFin, noSyn] at stage
      split at stage <;> (try split at stage) <;> simp_all

end TcpTop
