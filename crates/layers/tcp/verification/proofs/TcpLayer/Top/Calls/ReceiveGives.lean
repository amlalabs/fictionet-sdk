import LayerTcpAcceptance.GivenUpRow
import TcpLayer.Lemmas.Cookie.OpensFrame
import TcpLayer.Lemmas.ReceiveGives.Aborted
import TcpLayer.Lemmas.ReceiveGives.Row
import TcpLayer.Lemmas.ReceiveGives.Waits
import TcpLayer.Top.Calls.Relation

/-! # What the next RECEIVE gives is fixed by the log

`receive_gives_unread`: after the log of the host, any reading of any longer log gives the next RECEIVE on a name
the first octets of what its row has unread, and no others (RFC 9293 3.10.3). A RECEIVE is the next one when no
arrival and no other call of the name is between (`Quiet`); a timer may have run out.

It holds in every state of the row. After an ABORT, and for a place no OPEN has taken, the row has nothing unread
and no RECEIVE gives octets, not even an empty one (`no_receive_aborted`, `no_receive_first`).

`receive_before_open`: in LISTEN, SYN-SENT and SYN-RECEIVED the next RECEIVE gives no octet (RFC 9293 3.10.3:
"Queue for processing after entering ESTABLISHED state"). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerReceiveGives
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec.Received (prefix_of_map_some rest)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn}

theorem receive_gives_unread (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation)
    {es : List TcpSettleEv} {between after : List (Tagged Msg)} {x : Tagged Msg} {t : Nat} {d : Bytes}
    (next : subLog (tcpNameId nm) (toHostLog (project es)) = between ++ x :: after) (quiet : Quiet (between.map Tagged.ev))
    (receive : x.ev = .entry (.user t (.receive d)))
    {ds : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after (l ++ es)).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l) ++ toHostLog (project es)) ds (tcpCookieTags cookieKey)) :
    d <+: unreadOf laws row := by
  have before := rel
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [owned.1]
  have two := reads.1 (tcpNameId nm) (by
    refine TcpLayerCookie.mem_names_of_subLog_ne_nil' ?_
    rw [Uniq.subLog_append, next]
    simp)
  rw [Uniq.subLog_append, next] at two
  -- A name that no OPEN gave has no event before the RECEIVE.
  by_cases numbered : nm.generation = 0#u64
  · exfalso
    have none_ : subLog (tcpNameId nm) (toHostLog (project l)) = [] := by
      by_contra some_
      have := (rows.rows.gen_mono nm.row nm.generation (TcpLayerCookie.mem_names_of_subLog_ne_nil' some_)).1
      rw [numbered] at this
      exact absurd this (by decide)
    rw [none_, List.nil_append] at two
    exact no_receive_first two quiet.noOpen receive
  have numbered' : row.generation ≠ 0#u64 := owned.1 ▸ numbered
  by_cases gone : RecordGivenUp (subLog (slotRecordId nm.row row) (toHostLog (project l)))
  · exfalso
    obtain ⟨closed, -⟩ := TcpLayerAcceptance.row_of_given_up before slot numbered' owned.2 gone
    have inNames := names.named slot numbered'
    obtain ⟨before, y, since, split, ⟨e, is', discards⟩, noOpen⟩ := gone
    have inside : y ∈ subLog (slotRecordId nm.row row) (toHostLog (project l)) := by rw [split]; simp
    have one := own.1 _ inNames
    have over := TcpLayerReceiveGives.ended_of_closed rows slot closed inNames
    rw [split] at one
    rw [← (sameFor_after config l es deviceMtu).own (is ▸ inNames), ← is, split] at two
    refine no_receive_aborted one two (rows.rows.reopen_no_syn_data _ inNames)
      (rows.rows.listen_start_clean _ inNames) over (t := e.time) ?_ noOpen quiet.noOpen receive
    cases e with
    | user t call =>
      cases call with
      | abort => exact is'
      | release => exact nomatch owned.2.symm.trans ((names.rows nm.row row slot).released.2 ⟨y, inside, t, is'⟩)
      | _ => cases discards
    | reclaimed t => exact nomatch base.only_logged _ _ _ (Uniq.mem_subLog inside) is'
    | _ => cases discards
  obtain ⟨inc, last, inNames, same, notFresh⟩ : ∃ inc, (cs (slotRecordId nm.row row)).getLast? = some inc ∧
      slotRecordId nm.row row ∈ HostForm.names (toHostLog (project l)) ∧
      rest inc.agreed (entries inc.log) = (unreadOf laws row).map some ∧
      ∀ k, (cs (slotRecordId nm.row row))[k + 1]? = some inc → inc.start ≠ .fresh := by
    by_cases closed : row.incarnation.state = .Closed
    · have inNames := names.named slot numbered'
      obtain ⟨inc, last, -, -, same, notFresh⟩ := unread_of_closed own rows base.opened slot closed
        numbered' owned.2 inNames gone
      exact ⟨inc, last, inNames, same, notFresh⟩
    · obtain ⟨inc, active, -, same, notFresh⟩ := unread_of_open own rows.rows base.opened slot closed
        (LetGo.not_of_held owned.2)
      exact ⟨inc, active.2.2.1, active.in_names, same, notFresh⟩
  rw [is] at last inNames notFresh
  rw [← (sameFor_after config l es deviceMtu).own inNames] at two
  have one := own.1 _ inNames
  have cleanReopen := rows.rows.reopen_no_syn_data _ inNames
  have cleanListen := rows.rows.listen_start_clean _ inNames
  have syns := rows.rows.all_syns_ws _ inNames
  by_cases some_ : Uniq.pevs inc = []
  · rw [next_waits one two cleanReopen cleanListen (stays_of_logged own base.only_logged _) syns last some_ notFresh
      quiet receive]
    exact List.nil_prefix
  · refine prefix_of_map_some (same ▸ ?_)
    exact next_in_rest one two cleanReopen cleanListen last some_ (syns inc (List.mem_of_getLast? last)) quiet receive

theorem receive_before_open (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation)
    (waits : row.incarnation.state = .Listen ∨ row.incarnation.state = .SynSent ∨
      row.incarnation.state = .SynReceived)
    {es : List TcpSettleEv} {between after : List (Tagged Msg)} {x : Tagged Msg} {t : Nat} {d : Bytes}
    (next : subLog (tcpNameId nm) (toHostLog (project es)) = between ++ x :: after) (quiet : Quiet (between.map Tagged.ev))
    (receive : x.ev = .entry (.user t (.receive d)))
    {ds : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after (l ++ es)).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l) ++ toHostLog (project es)) ds (tcpCookieTags cookieKey)) :
    d = [] := by
  have gives := receive_gives_unread rel read owned next quiet receive reads
  obtain ⟨-, _, base, -, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨inc, active, -, same, -⟩ := unread_of_open own rows.rows base.opened slot
    (fun closed => by rw [closed] at waits; rcases waits with h | h | h <;> cases h) (LetGo.not_of_held owned.2)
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
