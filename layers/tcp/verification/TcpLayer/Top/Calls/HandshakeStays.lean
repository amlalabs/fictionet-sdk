import TcpLayer.Lemmas.HandshakeStays.Ack
import TcpLayer.Lemmas.HandshakeStays.Closed
import TcpLayer.Lemmas.ReceiveGives.LastLog
import TcpLayer.Top.Calls.IoAnswersCore

/-! # A handshake that is done stays done

`handshake_stays`: a connection whose handshake was done, or that its user ended, is so in every longer log, while its
row is held. In between the record goes on with no other connection: one that was ESTABLISHED (RFC 9293 3.10.7.4) or
that its user closed or aborted does not go back to LISTEN, and the last log of a held row has its OPEN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog TcpLayerReceiveGives
open TcpLayerHandshakeStays
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn}

theorem handshake_stays (rel : TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (numbered : nm.generation ≠ 0#u64)
    (before : ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      established c.agreed (proj (entries log)) = true ∨ userEndedLog log = true) :
    ConnectionLog config key cookieKey deviceMtu (l ++ es) nm fun c log =>
      established c.agreed (proj (entries log)) = true ∨ userEndedLog log = true := by
  obtain ⟨cs, c, log, named, reads, now, -, done⟩ := before
  have one := reads.1 _ named
  obtain ⟨inside, rfl⟩ := current_is_last one now
  have named' := row_named rel read owned.1 numbered
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨ds, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [owned.1]
  have two := own.1 _ named'
  have stays := stays_of_logged own base.only_logged (tcpNameId nm)
  have openFirst := base.open_first.first (tcpNameId nm)
  have passiveFirst := Uniq.passiveFirst_of_hostRules own.2 (tcpNameId nm)
  have clean := rows.rows.listen_start_clean _ named'
  -- What did it is in some log of the longer record.
  obtain ⟨z, inZ, doneZ, stuck⟩ : ∃ z ∈ ds (tcpNameId nm),
      (established z.agreed (proj (entries z.log)) = true ∨ userEndedLog z.log = true) ∧
        (ended z.proto = true → nextStart z.toConn ≠ .listen) := by
    have later {e : Entry Msg} (member : e ∈ entries c.log) : ∃ z ∈ ds (tcpNameId nm), e ∈ entries z.log := by
      have two := two
      have stays := stays
      unfold project at two stays
      rw [List.flatMap_append, toHostLog_append, Uniq.subLog_append] at two stays
      exact told_later one two stays.front inside member
    rcases done with done | done
    · obtain ⟨x, member, takes⟩ := ack_of_established done
      obtain ⟨e, member, shows⟩ := List.mem_filterMap.mp member
      obtain ⟨z, inZ, member⟩ := later member
      obtain ⟨_, _, _, trace⟩ := two.2.2.2.2.2.2.2.2 z inZ
      have synced := synchronized_of_ack trace.events_ok (List.mem_filterMap.mpr ⟨e, member, shows⟩) takes
      exact ⟨z, inZ, (established_or_closeCall trace synced).imp_right userEnded_true_of_close,
        fun _ next => unsynchronized_of_listens trace.valid_trace next synced⟩
    · obtain ⟨e, member, ends⟩ := List.any_eq_true.mp done
      obtain ⟨z, inZ, member⟩ := later member
      obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp inZ
      obtain ⟨_, _, _, trace⟩ := two.2.2.2.2.2.2.2.2 z inZ
      refine ⟨z, inZ, .inr (List.any_eq_true.mpr ⟨e, member, ends⟩), fun over => ?_⟩
      cases e with
      | user t call =>
        cases call with
        | close =>
          exact not_listen_of_close own named' clean inZ (log_told two stays _ _ atZ).1
            (List.any_eq_true.mpr ⟨_, member, rfl⟩)
        | abort =>
          have aborts : AbortCallOk (entries z.log) := by
            have ok := trace
            unfold EndpointTraceUntimed at ok
            repeat (first | exact ok.1 | replace ok := ok.2)
          rw [Uniq.nextStart_of_aborted trace.1 trace.user_calls_state aborts member over]
          nofun
        | release =>
          obtain ⟨x, told, event⟩ := user_told two k z atZ member
          have released := (names.rows nm.row row slot).released
          rw [is] at released
          exact nomatch owned.2.symm.trans (released.2 ⟨x, told, t, event⟩)
        | _ => cases ends
      | _ => cases ends
  -- That log is the last one.
  obtain ⟨last, isLast⟩ : ∃ last, (ds (tcpNameId nm)).getLast? = some last :=
    ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem inZ)⟩
  have begun : Begun last := by
    by_cases closed : row.incarnation.state = .Closed
    · exact ((rows.2.ends nm.row row slot).against closed (owned.1 ▸ numbered) last (is ▸ isLast)).begun
    · obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot closed
      obtain rfl := Option.some.inj (active.2.2.1.symm.trans (is ▸ isLast))
      exact begun_of_match active.2.2.2 closed
  obtain rfl := is_last two openFirst passiveFirst stays isLast begun inZ stuck
  have length : (subLog (tcpNameId nm) (toHostLog (project (l ++ es)))).length =
      ((ds (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length two.2.2.2.2.2.1
  have now := length ▸ Uniq.current_last _ _ isLast
  exact ⟨ds, z, z.log, named', own, now, takes_first own rows (fun l => l.headD 0) (fun _ _ => rfl) _ named' z _ now,
    doneZ⟩

#print axioms handshake_stays

end TcpTop
