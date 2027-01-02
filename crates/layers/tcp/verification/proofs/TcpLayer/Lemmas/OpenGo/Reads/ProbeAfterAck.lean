import TcpLayer.Effect.Output.Probing
import TcpLayer.Lemmas.Arrive.AckProbes
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.WindowProbesNonTxRx
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.Row.Reads.EffProbeShut
import TcpLayer.Lemmas.Stream.ProbeRto

/-! # The closed window's probes after an ACK (`TcpLayerTopOpenGoReads`)

`arrive_ack_with` answers `Go` on an open row (RFC 9293 section 3.8.6.1). `TcpEffect.AckProbes` says what that does to
the row's probe fields. Here they are compared with the log that has the arrival and its reactions, for the row the rest
of the arrival leaves (`AckTailKept`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly)
open TcpLayerTopDataGeneralGoProcAlive (effProbeSent)

set_option autoImplicit false

namespace TcpLayerTopOpenGoReads

/-- The reactions to an arrival move no probe observer. -/
theorem windowSilent_of_react {e : Entry Msg} (h : ReactEntry e) : TcpLayerTopFrame.WindowSilent e := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun, fun _ => nofun⟩

/-- The fields of the probes, which the rest of an arrival keeps as the ACK check left them. -/
structure AckTailKept {B E : Type} (c2 c' : conn.Conn B E) : Prop where
  send : c'.send = c2.send
  buffer : c'.send_buffer = c2.send_buffer
  retrans : c'.retrans = c2.retrans
  answered : c'.probe_answered = c2.probe_answered

variable {deviceMtu : Aeneas.Std.U32} {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
  {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc inc' : Inc Msg}
  {rs : ReceiveState} {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}

/-- An open row has its four-tuple and is not in TIME-WAIT. -/
private theorem open_live {a : Agreed} {p : List Event} (env : OpenEnv deviceMtu lwB lwE c a p rs) :
    HasFourTuple c.state ∧ c.state ≠ .TimeWait := by
  rcases env.state with s | s | s | s | s | s <;> rw [s] <;> exact ⟨trivial, conn.State.noConfusion⟩

/-- An accepted ACK moves SND.UNA at most to SND.MAX. -/
private theorem una_le_max_after_ack (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (sent : c.send.iss.val < c.send.max.val)
    (segment : SegRel sg x.seg) (ackFlag : x.seg.header.flags.ack = true) (processed : x.d.action = .process)
    (ack : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    c2.send.una.val ≤ c2.send.max.val := by
  obtain ⟨-, -, -, -, max2, -, _, -, una, -, high, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log lwB lwE env matched sent segment processed ackFlag ack
  rw [una, max2]
  split
  · exact high
  · exact env.una_le_max

/-- With the probes ended none went and none is owed. -/
private theorem not_probes_of_ended (ended : TcpLayerArrive.ackProbe c' = TcpEffect.noProbe) :
    c'.retrans.probe_ms = 0#u64 ∧ ¬ Probes c' := by
  simp only [TcpLayerArrive.ackProbe, Prod.mk.injEq] at ended
  exact ⟨ended.2.1, not_or.mpr ⟨not_not.mpr ended.2.1, (· ended.2.2.1)⟩⟩

/-- An ACK starts no probes. -/
private theorem probes_before_ack (probes : TcpEffect.AckProbes c c') (running : Probes c') : Probes c :=
  probes.step.elim (fun same => running.imp (same.ms ▸ ·) (same.owed ▸ ·))
    fun none_ => absurd running (not_probes_of_ended none_.2).2

/-- The wait for the next probe goes on over an ACK only when it ran before. -/
theorem asked_before_ack (probes : TcpEffect.AckProbes c c') (probed : c'.retrans.probe_ms ≠ 0#u64) :
    c.retrans.probe_ms ≠ 0#u64 :=
  probes.step.elim (·.ms ▸ probed) fun none_ => absurd (not_probes_of_ended none_.2).1 probed

/-- A probe that goes next after an ACK went next before it. -/
private theorem next_before_ack (probes : TcpEffect.AckProbes c c') (next : c'.retrans.probe_owed = .Next) :
    c.retrans.probe_owed = .Next :=
  probes.step.elim (·.owed.symm.trans next) fun none_ => nomatch (congrArg (·.2.2.1) none_.2).symm.trans next

/-- An ACK on a row that does not probe leaves none that asks. -/
theorem asks_after_ack_of_quiet (asks : Asks c) (quiet : TcpEffect.probing c = false)
    (probes : TcpEffect.AckProbes c c') : Asks c' :=
  have none_ (running : Probes c') : False :=
    Bool.false_ne_true (quiet.symm.trans (asks.probing (probes_before_ack probes running)))
  ⟨fun running => (none_ running).elim, fun running => (none_ (.inl running)).elim⟩

/-- A row that still probes after an ACK probed before it: the window stayed closed and SND.UNA stayed. -/
private theorem asks_after_ack (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (asks : Asks c) (ack : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (unaMax : c2.send.una.val ≤ c2.send.max.val) (kept : AckTailKept c2 c') (probes : TcpEffect.AckProbes c c') :
    Asks c' := by
  obtain ⟨handoff, -, fin, max_, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept iR iM eR eM c c2 sg sack sack_len ack
  constructor
  · intro running
    have probing := asks.probing (probes_before_ack probes running)
    obtain ⟨shut, flight, acked, -⟩ := TcpEffect.probing_iff.mp probing
    have una : c2.send.una = c.send.una := by
      apply UScalar.eq_of_val_eq
      have := (ack_keeps lwB lwE env ack).2.2.2.2.2.1
      have flat : c.send.max.val = c.send.una.val := congrArg UScalar.val flight
      rw [show c2.send.max = c.send.max from max_] at unaMax
      omega
    obtain ⟨-, buffer, stays⟩ := ack_buffer_frame lwB lwE env ack
    have at_max : c.send.next = c.send.max := UScalar.eq_of_val_eq
      (Nat.le_antisymm env.next_le_max ((congrArg UScalar.val flight).trans_le env.una_le_next))
    have iss := (TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env ack).2.2.2.2.2.2.1
    refine (TcpEffect.probing_congr ?_ ((congrArg (·.max) kept.send).trans max_)
      ((congrArg (·.una) kept.send).trans una) ((congrArg (·.iss) kept.send).trans iss)
      ((congrArg (·.next) kept.send).trans ((stays at_max).trans at_max.symm)) ((congrArg (·.fin) kept.send).trans fin)
      (kept.buffer.trans (buffer una))).trans probing
    exact (Decidable.byContradiction fun opened => (not_probes_of_ended (probes.opened acked shut opened)).2 running).trans shut.symm
  · intro running
    rw [kept.retrans]
    exact handoff.trans (asks.handoff (asked_before_ack probes running))

/-- **The probes of a closed window after an ACK**, from what it did to the row's probe fields, against the log with the
arrival and its reactions. -/
theorem probe_sync_of_ackProbes (ackFlag : x.seg.header.flags.ack = true) (processed : x.d.action = .process)
    (sent : c'.send.iss.val < c'.send.max.val) (asks : Asks c') (probes : TcpEffect.AckProbes c c')
    (asked : c.retrans.probe_ms ≠ 0#u64 → (windowProbesAnswer inc.agreed (entries inc.log)).isSome = true)
    (next : c.retrans.probe_owed = .Next → AckWent (entries inc.log))
    (after : TcpLayerTopFrame.Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (.received x m :: es)))
    (reactions : ∀ e ∈ es, ReactEntry e) :
    TcpLayerTopFrame.Fld.window_probe_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (.received x m :: es)) := by
  change WindowProbeSync c' inc.agreed (entries (procInc inc (.received x m :: es)).log)
  rw [show entries (procInc inc (.received x m :: es)).log = entries inc.log ++ [.received x m] ++ es by
    rw [procInc_entries]; simp]
  by_cases four' : HasFourTuple c'.state
  swap
  · exact .of_off fun four => absurd four four'
  refine TcpLayerTopFrame.windowProbes_append_silent es (fun e he => windowSilent_of_react (reactions e he)) ?_
  obtain ⟨-, -, -, acked, -, width, -⟩ := after four' sent
  rw [show (procInc inc (.received x m :: es)).agreed = inc.agreed from rfl,
    TcpLayerTopDataGeneralGoAckObs.proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _
      (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj reactions)] at acked width
  have closed (up : c'.state ≠ .TimeWait)
      (syn : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true) :
      adoptedZero inc.agreed (inc.proto ++ [.received x]) = true ↔ c'.send.window = 0#u64 :=
    TcpLayerTopStreamProbeRto.adoptedZero_iff_of_wnd syn fun wl1 wl2 wnd set => (width up wl1 wl2 wnd set).2.2
  refine .acked ackFlag processed (fun _ _ => asks) (fun _ up probed => ?_)
    (fun _ _ => next ∘ next_before_ack probes) ?_
  · obtain ⟨shut, -, past, -⟩ := TcpEffect.probing_iff.mp (asks.probing (.inl probed))
    rw [windowProbesAnswer_acked x m ackFlag processed,
      ite_eq_left (show adoptedZero inc.agreed (proj (entries inc.log) ++ [.received x]) = true from
        (closed up (acked.trans (decide_eq_true past))).mpr shut), Option.isSome_map]
    exact asked (asked_before_ack probes probed)
  · intro up shut
    have regime := shut.1
    rw [TcpLayerTopDataRfcRx.proj_snoc_received] at regime
    obtain ⟨syn, zero⟩ := Bool.and_eq_true_iff.mp regime
    obtain ⟨count, since, advised, -⟩ :=
      probes.shut (of_decide_eq_true (acked.symm.trans syn)) ((closed up syn).mp zero)
    exact ⟨count, since, advised⟩

/-- `probe_sync_of_ackProbes` after `arrive_ack_with` on an open row. -/
theorem probe_fields_after_ack (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (sent : c.send.iss.val < c.send.max.val)
    (segment : SegRel sg x.seg) (ackFlag : x.seg.header.flags.ack = true) (processed : x.d.action = .process)
    (ack : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) (kept : AckTailKept c2 c')
    (after : TcpLayerTopFrame.Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (.received x m :: es)))
    (reactions : ∀ e ∈ es, ReactEntry e) :
    TcpLayerTopFrame.Fld.window_probe_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (.received x m :: es)) := by
  obtain ⟨four, notTw⟩ := open_live env
  have unaMax := una_le_max_after_ack env matched sent segment ackFlag processed ack
  obtain ⟨-, -, -, -, -, -, iss, max_, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env ack
  have probes := (TcpEffect.open_ack_probes env.state ack).congr kept.send kept.retrans kept.answered
  exact probe_sync_of_ackProbes ackFlag processed (by rw [kept.send, iss, max_]; exact sent)
    (asks_after_ack env (matched.window_probe_sync.asks four notTw) ack unaMax kept probes) probes
    (matched.window_probe_sync.asked four notTw) (matched.window_probe_sync.next four notTw) after reactions

/-- **`probe_sync` after an ACK**: with the window closed after it the ACK keeps the probe mark, as the log keeps its
effective probe; with the window open neither is left. Before our SYN is acknowledged no probe was seen. -/
theorem probeSync_after_ack (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (old : TcpLayerTopDataGeneralGoProcProbe.ProbeSync c inc) (unseen : TcpLayerTopRowSynUnacked.SynUnackedUnseen c)
    (ackFlag : x.seg.header.flags.ack = true) (processed : x.d.action = .process) (keeps : GoKeeps c c')
    (window : c.send.iss.val < c.send.una.val →
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) = true ↔ c'.send.window = 0#u64))
    (sameAgreed : inc'.agreed = inc.agreed) {ws : List Event}
    (log : inc'.proto = inc.proto ++ [.received x] ++ ws) (cwnd : CwndOnly ws) :
    TcpLayerTopDataGeneralGoProcProbe.ProbeSync c' inc' := by
  obtain ⟨four, notTw⟩ := open_live env
  by_cases acked : c.send.iss.val < c.send.una.val
  swap
  · exact reads_probeSync_of_unseen keeps four notTw old
      (unseen four (UScalar.eq_of_val_eq (Nat.le_antisymm (Nat.not_lt.mp acked) env.iss_le_una))) sameAgreed log cwnd
  obtain ⟨marked, answered⟩ := old four notTw
  have effective : effProbeSent inc'.agreed inc'.proto =
      (!opensWindow inc.agreed inc.proto (.received x) && effProbeSent inc.agreed inc.proto) := by
    rw [sameAgreed, log]; exact eff_received_cwnd cwnd
  by_cases shut : c'.send.window = 0#u64
  · have same := keeps.probes.step.resolve_right (·.1 shut)
    rw [show opensWindow inc.agreed inc.proto (.received x) = false by simp [opensWindow, (window acked).mpr shut],
      Bool.not_false, Bool.true_and] at effective
    intro _ _
    rw [effective, same.seen]
    exact ⟨marked, fun yes => (keeps.probes.answered yes).elim answered id⟩
  · have quiet : effProbeSent inc'.agreed inc'.proto = false := by
      rw [effective, show opensWindow inc.agreed inc.proto (.received x) = true by
        simp [opensWindow, ackFlag, processed, Bool.eq_false_iff.mpr (shut ∘ (window acked).mp)]]
      rfl
    intro _ _
    rw [quiet]
    refine ⟨iff_of_false (fun went => ?_) Bool.false_ne_true, fun yes => ?_⟩
    · have was : c.retrans.probe_seen = true := keeps.probes.step.elim (·.seen.symm.trans went)
        fun ended => nomatch (congrArg (·.1) ended.2).symm.trans went
      have before := (TcpLayerTopRowEmitRecords.adoptedZero_iff_window matched four notTw acked env.una_le_max).mp
        (TcpLayerTopRowReads.adoptedZero_of_effProbeSent (marked.mp was))
      exact nomatch (congrArg (·.1) (keeps.probes.opened acked before shut)).symm.trans went
    · exact keeps.probes.step.elim (fun same => same.seen.trans ((keeps.probes.answered yes).elim answered id))
        fun ended => nomatch (congrArg (·.2.2.2) ended.2).symm.trans yes

#print axioms probe_fields_after_ack

#print axioms probeSync_after_ack

end TcpLayerTopOpenGoReads
