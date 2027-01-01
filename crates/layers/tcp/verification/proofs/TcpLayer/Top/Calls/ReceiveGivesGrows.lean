import LayerTcpAcceptance.GivenUpRow
import TcpLayer.Lemmas.ReceiveGives.Later
import TcpLayer.Lemmas.ReceiveGives.Row
import TcpLayer.Top.Calls.Relation

/-! # What RECEIVE may give grows only at its end, until it is taken

`unread_grows`: between two states of the host, the octets a row had unread are the first of those that RECEIVE
gave on its name since and those it has unread now (RFC 9293 3.10.3). So none is lost, changed or put before
another while the application holds the name.

It holds across a return to LISTEN: only a connection that never reached ESTABLISHED goes back, and that one has
nothing unread. A SYN that may reopen a connection in TIME-WAIT (3.6.1) goes to a listener, so the name keeps its
own connection. An ABORT discards the octets (3.10.5), and so do the calls that give the name up: `kept`. -/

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
  {s' : Tcp M Bf Rn Rw Ow} {es : List TcpSettleEv} {h' : List LayerEvSettle} {row' : conn.Conn Bf Rn}

theorem unread_grows (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row'))
    (owned : TcpEffect.ownsName row nm.generation) (owned' : TcpEffect.ownsName row' nm.generation)
    (kept : ¬ RecordGivenUp (subLog (tcpNameId nm) (toHostLog (project (l ++ es))))) :
    unreadOf laws row <+:
      receivedStream (entries ((subLog (tcpNameId nm) (toHostLog (project es))).map Tagged.ev)) ++
        unreadOf laws row' := by
  have before := rel
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨-, _, base', names', -⟩ := rel'
  obtain ⟨cs, own, rows, -⟩ := base.witness
  obtain ⟨ds, own', rows', -⟩ := base'.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have slot' := slotSome_of_read laws (rows'.rows.count_ok.imp fun _ => And.left) read'
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [owned.1]
  have is' : slotRecordId nm.row row' = tcpNameId nm := by unfold slotRecordId; rw [owned'.1]
  have ring := (rows.rows.slot_wf nm.row row slot).recv_wf (LetGo.not_of_held owned.2)
  -- A row with nothing unread has nothing to compare.
  by_cases some_ : row.recv_buffer.len = 0#usize
  · have empty : unreadOf laws row = [] := by
      have := TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row.recv_buffer ring
      rw [some_] at this
      unfold unreadOf
      rw [List.eq_nil_of_length_eq_zero (this.trans rfl)]
      rfl
    rw [empty]
    exact List.nil_prefix
  obtain ⟨inc, last, inNames, same⟩ : ∃ inc, (cs (slotRecordId nm.row row)).getLast? = some inc ∧
      slotRecordId nm.row row ∈ HostForm.names (toHostLog (project l)) ∧
      rest inc.agreed (entries inc.log) = (unreadOf laws row).map some := by
    by_cases closed : row.incarnation.state = .Closed
    · have numbered : row.generation ≠ 0#u64 := fun zero => some_ ((rows.2.ends nm.row row slot).fresh closed zero).1
      have inNames := names.named slot numbered
      obtain ⟨inc, last, -, -, same, -⟩ := unread_of_closed own rows base.opened slot closed numbered
        owned.2 inNames fun gone => some_ (TcpLayerAcceptance.row_of_given_up before slot numbered owned.2 gone).2.1
      exact ⟨inc, last, inNames, same⟩
    · obtain ⟨inc, active, -, same, -⟩ := unread_of_open own rows.rows base.opened slot closed
        (LetGo.not_of_held owned.2)
      exact ⟨inc, active.2.2.1, active.in_names, same⟩
  have at_ : (cs (slotRecordId nm.row row))[(cs (slotRecordId nm.row row)).length - 1]? = some inc := by
    rwa [← List.getLast?_eq_getElem?]
  rw [is] at last inNames at_
  have joined : toHostLog (project (l ++ es)) = toHostLog (project l) ++ toHostLog (project es) := by
    unfold project
    rw [List.flatMap_append, toHostLog_append]
  have inNames' : tcpNameId nm ∈ HostForm.names (toHostLog (project (l ++ es))) := by
    rw [joined, Uniq.names_append]; exact List.mem_append_left _ inNames
  have positive := (rows.rows.gen_mono nm.row nm.generation inNames).1
  have numbered : nm.generation ≠ 0#u64 := fun zero => by rw [zero] at positive; exact absurd positive (by decide)
  obtain ⟨now, last', same', notFresh⟩ : ∃ now, (ds (tcpNameId nm)).getLast? = some now ∧
      rest now.agreed (entries now.log) = (unreadOf laws row').map some ∧
      ∀ k, (ds (tcpNameId nm))[k + 1]? = some now → now.start ≠ .fresh := by
    by_cases closed : row'.incarnation.state = .Closed
    · obtain ⟨now, last', -, -, same', notFresh⟩ := unread_of_closed own' rows' base'.opened slot' closed
        (owned'.1 ▸ numbered) owned'.2 (is' ▸ inNames') (is' ▸ kept)
      rw [is'] at last' notFresh
      exact ⟨now, last', same', notFresh⟩
    · obtain ⟨now, active', -, same', notFresh⟩ := unread_of_open own' rows'.rows base'.opened slot' closed
        (LetGo.not_of_held owned'.2)
      have last' := active'.2.2.1
      rw [is'] at last' notFresh
      exact ⟨now, last', same', notFresh⟩
  have one := own.1 _ inNames
  have events : Uniq.pevs inc ≠ [] := fun none' => by
    obtain ⟨first, -⟩ := Uniq.carried_first one at_ fun h =>
      Uniq.carried_proj_nil one (rows.rows.listen_start_clean _ inNames) at_ (.inr h)
    have none_ : rcvdData inc.agreed inc.proto = 0 := by
      rw [Uniq.proto_eq_carried_append_pevs, none', List.append_nil]
      exact Uniq.rcvdData_first _ first
    have octets := congrArg List.length same
    rw [List.length_drop, List.length_map] at octets
    have count := TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData inc.agreed inc.proto
    change (peerOctets inc.agreed inc.proto).length - _ = _ at octets
    have length : (unreadOf laws row).length = row.recv_buffer.len.val := by
      unfold unreadOf tcpOcts
      rw [List.length_map, TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row.recv_buffer ring]
    exact some_ (UScalar.eq_of_val_eq (by change _ = 0; omega))
  have two := own'.1 _ inNames'
  have openFirst := base'.opened.first (tcpNameId nm)
  have passiveFirst := Uniq.passiveFirst_of_hostRules own'.2 (tcpNameId nm)
  have stays := stays_of_logged own' base'.only_logged (tcpNameId nm)
  rw [← (sameFor_after config l es deviceMtu).own inNames] at two
  rw [joined, Uniq.subLog_append] at two openFirst passiveFirst stays
  refine prefix_of_map_some ?_
  rw [List.map_append, ← same, ← same']
  exact rest_later one two (rows.rows.reopen_no_syn_data _ inNames) (rows.rows.listen_start_clean _ inNames)
    openFirst passiveFirst stays last events
    (rows.rows.all_syns_ws _ inNames inc (List.mem_of_getLast? last)) last' notFresh

end TcpTop
