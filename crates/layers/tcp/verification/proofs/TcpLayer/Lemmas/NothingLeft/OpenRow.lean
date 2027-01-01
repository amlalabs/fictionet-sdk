import RfcFormTcpHeldCalls
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.OwedHeadUnsentSyn
import TcpLayer.Lemmas.Timers.Finished.WakeFarFacts
import TcpLayer.Top.Join.RecordEveryReading

/-! # The row of an open connection, whatever the reading of the log

A connection that holds a TCB in some reading is that of a row, and the invariant's reading gives that row
the same events, SENDs and CLOSE. A row whose connection sent no SYN yet owes it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  {own cs : Nat → List (Inc Msg)}

theorem row_of_open (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (holds : Uniq.tcbsOf inc ≠ []) :
    ∃ i row inc₀, ActiveRowInc deviceMtu mem laws s own l i row inc₀ ∧ slotRecordId i row = nm ∧
      HasFourTuple row.state ∧ Uniq.ProtoRel inc₀.proto inc.proto ∧
      sendStream (entries inc₀.log) = sendStream (entries inc.log) ∧
      (entries inc₀.log).any Entry.closeCall = (entries inc.log).any Entry.closeCall := by
  have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 nm named).2.1 member live
  have tcb : (recordAt own (toHostLog l) nm).tcbs ≠ [] := by
    rwa [← recordAt_same_reading rel reads₀ rows reads named, Uniq.recordAt_tcbs (reads.1 nm named) last]
  obtain ⟨inc₀, last₀⟩ : ∃ inc₀, (own nm).getLast? = some inc₀ := by
    obtain ⟨⟨_, _, is, -⟩, -⟩ := reads₀.1 nm named
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have live₀ : ended inc₀.proto = false := by
    rw [Uniq.recordAt_tcbs (reads₀.1 nm named) last₀] at tcb
    by_contra over
    exact tcb (by unfold Uniq.tcbsOf; rw [ite_eq_left (by simpa using over)])
  obtain ⟨i, row, present, open_, rfl, same⟩ : ActiveRowOwns deviceMtu mem laws s l nm inc₀ := by
    by_contra other
    have closed := (rows.closed_inc_ended nm named inc₀ (List.mem_of_getLast? last₀) other).1
    rw [live₀] at closed; cases closed
  have four : HasFourTuple row.state := by
    by_cases listens : row.state = .Listen
    · rw [recordAt_listen reads₀ rows present listens] at tcb; exact absurd rfl tcb
    · cases state : row.state <;> trivial
  obtain ⟨proto, sends, -, closes, -⟩ := Uniq.calls_every_reading reads₀ reads
    (fun nm named => ⟨rows.reopen_no_syn_data nm named, rows.listen_start_clean nm named⟩) rel.opened.first
    (fun _ _ logged _ _ _ _ _ call opens => kept_activeOpen_local rel.kept logged call opens)
    (fun _ named _ last => TcpLayerTopHandshakeIcmpNoMatch.canonical_last reads₀ rows named last) named
    last₀ last (.inl tcb)
  exact ⟨i, row, inc₀, ⟨present, open_, last₀, same⟩, rfl, four, proto, sends, closes⟩

/-- A log whose last OPEN was active does not listen. -/
theorem dialled_not_listens {Message : Type} {log : List (Ev Message)} (dialled : activeOpen log = true) :
    listens log = false := by
  unfold activeOpen lastCall at dialled
  unfold listens lastCall
  generalize (entries log).reverse = calls at dialled ⊢
  induction calls with
  | nil => rfl
  | cons e rest ih =>
    rw [List.filterMap_cons] at dialled ⊢
    cases e with
    | user _ call => cases call <;> first | exact ih dialled | rfl | cases dialled
    | _ => exact ih dialled

/-- A connection past its start, or dialled, holds a TCB. -/
theorem holds_tcb {inc : Inc Msg} (live : ended inc.proto = false)
    (opened : phase inc.agreed inc.proto ≠ .start ∨ activeOpen inc.log = true) : Uniq.tcbsOf inc ≠ [] := by
  unfold Uniq.tcbsOf
  rw [live]
  by_cases start : phase inc.agreed inc.proto = .start
  · have dialled := opened.resolve_left (not_not.mpr start)
    simp [start, dialled_not_listens dialled, dialled]
  · simp [start]

/-- Two readings of a live connection past the start of its log have the same pair. -/
theorem same_pair (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc₀ inc : Inc Msg} (last₀ : (own nm).getLast? = some inc₀)
    (last : (cs nm).getLast? = some inc) (live₀ : ended inc₀.proto = false) (live : ended inc.proto = false)
    (past₀ : phase inc₀.agreed inc₀.proto ≠ .start) (past : phase inc.agreed inc.proto ≠ .start) :
    inc₀.pair = inc.pair := by
  have holds : ∀ {c : Inc Msg}, ended c.proto = false → phase c.agreed c.proto ≠ .start →
      Uniq.tcbsOf c = [c.pair] := fun live past => by unfold Uniq.tcbsOf; simp [live, past]
  have tcbs := congrArg (·.tcbs) (recordAt_same_reading rel reads₀ rows reads named)
  rw [Uniq.recordAt_tcbs (reads.1 nm named) last, Uniq.recordAt_tcbs (reads₀.1 nm named) last₀, holds live past,
    holds live₀ past₀] at tcbs
  exact (List.singleton_inj.mp tcbs).symm

/-- The row of a connection that sent no SYN yet owes it: the SYN of a dial, or the SYN,ACK. SND.NXT is ISS. -/
theorem first_syn_owed
    (reads₀ : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) (due : DueInv deviceMtu mem laws s own l)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (none_ : ourSyns inc.proto = []) : RowReadyOrDeferred row ∧ row.send.next = row.send.iss := by
  have same := active.2.2.2
  have noIss := SendStream.iss_none_of_ourSyns_nil (a := inc.agreed) inc.proto none_
  have wf := (rows.slot_wf i row active.1).connected four
  have unsent : ¬ row.send.iss.val < row.send.max.val := fun sent => by
    have some_ := (same.snd_sync four sent).1
    rw [noIss] at some_; cases some_
  have next : row.send.next = row.send.iss := by
    have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
    exact UScalar.eq_of_val_eq (by omega)
  refine ⟨?_, next⟩
  cases peer : (peerSyn inc.proto).isSome with
  | true =>
    -- The SYN of the peer asks for a SYN,ACK.
    obtain ⟨_, _, _, trace⟩ := (reads₀.1 _ active.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? active.2.2.1)
    have owed := TcpLayerTopOwedHeadUnsentSyn.owedReplies_head_synAck_of_iss_none_le
      (p := inc.proto) trace.valid_trace same.not_ended _ le_rfl (.inr ⟨same.not_awaiting_rst, same.not_pending_abort⟩)
      (by rw [List.take_length]; exact noIss)
    rw [List.take_length] at owed
    rcases owed with ⟨no, -⟩ | ⟨-, rsts, rest, queue, -⟩
    · rw [Option.isNone_iff_eq_none] at no; rw [no] at peer; cases peer
    · exact (due.owed_conn_replies i row inc active (by rw [queue]; simp)).resolve_right
        fun held => unsent held.2.2.2.2.1
  | false =>
    have start : phase inc.agreed inc.proto = .start := by
      unfold phase established; simp [peer, none_]
    have dialled : row.state = .SynSent := by
      have := same.phase_eq.symm.trans start
      unfold rowPhase at this
      cases state : row.state <;> simp [state, HasFourTuple] at this four ⊢
    refine (due.active_open_syn_due i row inc active dialled next).resolve_right fun sent => unsent ?_
    have := wf.iss_le_una
    omega

end TcpLayerNothingLeft
