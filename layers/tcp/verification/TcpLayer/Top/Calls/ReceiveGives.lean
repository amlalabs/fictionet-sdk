import TcpLayer.Lemmas.ReceiveGives.Next
import TcpLayer.Lemmas.ReceiveGives.Row
import TcpLayer.Lemmas.ReceiveGives.Waits
import TcpLayer.Top.Calls.Relation

/-! # What the next RECEIVE gives is fixed by the log

`receive_gives_unread`: after the log of the host, any reading of any longer log gives the next RECEIVE on a name
the first octets of what its row has unread, and no others (RFC 9293 3.10.3). A RECEIVE is the next one when no
other event of the name is between.

It holds in every state of the row; in CLOSED, when the connection was not aborted.

`receive_before_open`: in LISTEN, SYN-SENT and SYN-RECEIVED the next RECEIVE gives no octet (RFC 9293 3.10.3:
"Queue for processing after entering ESTABLISHED state"). -/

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
  obtain ⟨inc, last, inNames, fresh, same, notFresh⟩ : ∃ inc, (cs (slotRecordId nm.row row)).getLast? = some inc ∧
      slotRecordId nm.row row ∈ HostForm.names (toHostLog (project l)) ∧
      (ended inc.proto = true → nextStart inc.toConn = .fresh) ∧
      rest inc.agreed (entries inc.log) = (unreadOf laws row).map some ∧
      ∀ k, (cs (slotRecordId nm.row row))[k + 1]? = some inc → inc.start ≠ .fresh := by
    by_cases closed : row.incarnation.state = .Closed
    · obtain ⟨numbered, kept⟩ := kept closed
      have inNames := names.named slot (owned.1 ▸ numbered)
      obtain ⟨inc, last, -, fresh, same, notFresh⟩ := unread_of_closed own rows base.open_first slot closed
        (owned.1 ▸ numbered) owned.2 inNames (is ▸ kept)
      exact ⟨inc, last, inNames, fun _ => fresh, same, notFresh⟩
    · obtain ⟨inc, active, live, same, notFresh⟩ := unread_of_open own rows.rows base.open_first slot closed
      exact ⟨inc, active.2.2.1, active.in_names, fun over => (nomatch live.symm.trans over), same, notFresh⟩
  rw [is] at last inNames notFresh
  have one := own.1 _ inNames
  have two := reads.1 (tcpNameId nm) (by rw [Uniq.names_append]; exact List.mem_append_left _ inNames)
  rw [Uniq.subLog_append, next] at two
  have cleanReopen := rows.rows.reopen_no_syn_data _ inNames
  have cleanListen := rows.rows.listen_start_clean _ inNames
  have syns := rows.rows.all_syns_ws _ inNames
  by_cases some_ : Uniq.pevs inc = []
  · rw [next_waits one two cleanReopen cleanListen (stays_of_logged own base.only_logged _) syns last some_ notFresh
      receive]
    exact List.nil_prefix
  · refine prefix_of_map_some (same ▸ ?_)
    exact next_in_rest one two cleanReopen cleanListen last some_ (syns inc (List.mem_of_getLast? last)) fresh receive

theorem receive_before_open (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation)
    (waits : row.incarnation.state = .Listen ∨ row.incarnation.state = .SynSent ∨
      row.incarnation.state = .SynReceived)
    {more : List (HostEv Msg)} {x : Tagged Msg} {after : List (Tagged Msg)} {t : Nat} {d : Bytes}
    (next : subLog (tcpNameId nm) more = x :: after) (receive : x.ev = .entry (.user t (.receive d)))
    {ds : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l) ++ more) ds (tcpCookieTags cookieKey)) :
    d = [] := by
  have gives := receive_gives_unread rel read owned
    (fun closed => by rw [closed] at waits; rcases waits with h | h | h <;> cases h) next receive reads
  obtain ⟨-, _, base, -, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨inc, active, -, same, -⟩ := unread_of_open own rows.rows base.open_first slot
    (fun closed => by rw [closed] at waits; rcases waits with h | h | h <;> cases h)
  have stage : phase inc.agreed inc.proto = rowPhase row := active.2.2.2.phase_eq
  have before : phase inc.agreed inc.proto ≠ .synchronized := by
    rw [stage]
    unfold rowPhase
    change (match row.incarnation.state with
      | .Closed | .Listen => _ | .SynSent => _ | .SynReceived => _ | _ => _) ≠ _
    rcases waits with h | h | h <;> rw [h] <;> dsimp only
    · nofun
    · split <;> nofun
    · nofun
  have none_ : (unreadOf laws row).map some = [] := by
    rw [← same]
    unfold rest
    rw [show proj (entries inc.log) = inc.proto from rfl, peerOctets_of_unsynchronized before, List.drop_nil]
  rw [List.map_eq_nil_iff.mp none_] at gives
  exact List.prefix_nil.mp gives

end TcpTop
