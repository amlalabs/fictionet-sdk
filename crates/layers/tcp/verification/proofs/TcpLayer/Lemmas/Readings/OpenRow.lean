import RfcFormTcpHeldCalls
import RfcFormTcpUniqAnswers
import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Top.Answers.Reading
import TcpLayer.Top.Join.RecordEveryReading

/-! # The last log of an open row, in every reading of the host's log

Every reading has the same events, SENDs, RECEIVEs, CLOSE and, once the connection has begun, RELEASE in the last log of an open row as the
invariant's (`open_every_reading`), so a row that refuses a CLOSE has the CLOSE in its log under
every reading (`closed_every_reading`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  {cs ds : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The RELEASE of a released row comes after a protocol event. -/
theorem _root_.TcpLayerTopInv.OrphanReleaseRecorded.releasedOpen {Message B E : Type} {row : conn.Conn B E} {tr : List (Entry Message)}
    (release : OrphanReleaseRecorded row tr) : Uniq.ReleasedOpen tr := by
  obtain ⟨j, t, entry, -, begun⟩ := release
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp entry
  exact ⟨tr.take j, t, tr.drop (j + 1), by rw [← is, List.cons_getElem_drop_succ, List.take_append_drop], begun⟩

/-- What the last log of an open row says is the same in every reading. -/
theorem open_every_reading (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (own : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    ∃ d, (ds (slotRecordId i row)).getLast? = some d ∧ d.log ≠ [] ∧
      Uniq.SaysSame inc.agreed d.agreed inc.proto d.proto ∧
      sendStream (entries inc.log) = sendStream (entries d.log) ∧
      receivedStream (entries inc.log) = receivedStream (entries d.log) ∧
      (entries inc.log).any Entry.closeCall = (entries d.log).any Entry.closeCall ∧
      (Uniq.ReleasedOpen (entries inc.log) → releasedIn d.log = true) ∧
      Uniq.ProtoRel inc.proto d.proto := by
  have named := active.in_names
  have first := own.1 _ named
  have second := reads.1 _ named
  have member := List.mem_of_getLast? active.2.2.1
  have holds : (recordAt cs (toHostLog l) (slotRecordId i row)).tcbs ≠ [] ∨
      (recordAt cs (toHostLog l) (slotRecordId i row)).listening ≠ [] := by
    have open_ := active.2.1
    by_cases listens : row.state = .Listen
    · rw [recordAt_listen own rows active.1 listens]
      exact .inr (List.cons_ne_nil _ _)
    · rw [recordAt_tcb own rows active.1 (by cases state : row.state <;> trivial)]
      exact .inl (List.cons_ne_nil _ _)
  obtain ⟨d, lastD⟩ : ∃ d, (ds (slotRecordId i row)).getLast? = some d := by
    obtain ⟨⟨_, _, is, -⟩, -⟩ := second
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  obtain ⟨proto, sends, given, closes, released⟩ := Uniq.calls_every_reading own reads
    (fun nm named => ⟨rows.reopen_no_syn_data nm named, rows.listen_start_clean nm named⟩) rel.opened.first
    (fun _ _ logged _ _ _ _ _ call opens => kept_activeOpen_local rel.kept logged call opens)
    (fun _ named _ last => TcpLayerTopHandshakeIcmpNoMatch.canonical_last own rows named last) named
    active.2.2.1 lastD holds
  have some_ : d.log ≠ [] := by
    intro none_
    obtain ⟨noTcb, noListen⟩ := Uniq.holds_nothing (z := d)
      (show proj (entries d.log) = [] by rw [none_]; rfl)
      fun t call member => by rw [none_] at member; exact (List.not_mem_nil (show _ ∈ [] from member)).elim
    rw [← recordAt_same_reading rel own rows reads named, Uniq.recordAt_tcbs second lastD,
      Uniq.recordAt_listening second lastD, noTcb, noListen] at holds
    exact holds.elim (fun no => no rfl) fun no => no rfl
  obtain ⟨_, _, _, trace⟩ := first.2.2.2.2.2.2.2.2 inc member
  obtain ⟨_, _, _, traceD⟩ := second.2.2.2.2.2.2.2.2 d (List.mem_of_getLast? lastD)
  exact ⟨d, lastD, some_, Uniq.saysSame_of_protoRel trace.valid_trace traceD.valid_trace proto
    (rows.all_syns_ws _ named inc member), sends, given, closes, released, proto⟩

/-- A row that refuses a CLOSE, because its FIN is queued or sent, has the CLOSE of its application
in its log, under every reading. -/
theorem closed_every_reading (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (own : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s i row) (open_ : row.state ≠ .Closed)
    (refuses : row.send.fin ≠ .None ∨ TcpLayerTopCloseSpec.ClosingState row.state)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    {c : Inc Msg} {evs : List (Ev Msg)}
    (now : current (ds (slotRecordId i row)) (subLog (slotRecordId i row) (toHostLog l)).length = some (c, evs)) :
    (entries evs).any Entry.closeCall = true := by
  obtain ⟨inc, active, -⟩ := active_of_open rows present open_
  obtain ⟨d, last, -, -, -, -, closes, -, -⟩ := open_every_reading rel own rows reads active
  have length := congrArg List.length (reads.1 _ active.in_names).2.2.2.2.2.1
  rw [List.length_map] at length
  rw [length, Uniq.current_last _ _ last] at now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj now)
  exact closes ▸ (closeCall_iff rows active).mpr (refuses.elim id (fin_of_closing active))

end TcpLayerAcceptance
