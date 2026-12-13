import TcpLayer.Lemmas.Advice.SlotInv
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Data.Rfc.Tick.EndpointTraceUntimedSnocTimerOrAdvice
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Step.Data.Rfc.Tick.EndpointTraceUntimedSnocTimerExpired
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # The negative-advice entry through the relation

`rel_snoc_advice`: a live row of a log not yet synchronized, written back with its negative
advice owed (`advised`) and the host's advice flag raised, logs `.negativeAdvice nm pair t` at
the host clock (RFC 9293 section 3.8.3 (b): advice passed to IP; the call layer records it
without a datagram). The relation, `At`, `OnTime` and the invariants of the grown log come from
the one-slot frame (`rel_of_slot_update_log`, the event silent): the record's log gains the
advice entry (`hostReads_snoc_conn_negativeAdvice`), the slot's facts carry over
(`slotInv_snoc_advice`), recoverability is the backoff frame's with no congestion entry
(`onTime_backoff_of_step`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot TcpLayerTopTimersTickFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAdviceEntry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The advice entry through the relation.** -/
theorem rel_snoc_advice {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {t : Nat}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ (advised row))
    (hro : s'.reports_owed = s.reports_owed)
    (hao : s'.advice_owed = true)
    (hft : HasFourTuple row.state)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (started : phase inc.agreed inc.proto ≠ .start)
    (hnest : established inc.agreed inc.proto = false)
    (ht : s.clock.val = t) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .negativeAdvice nm inc.pair t
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) h ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    ∃ cs', (∀ n, cs' n = if n = nm then
        init ++ [{ inc with own := inc.own ++ [.entry (.negativeAdvice t)] }] else cs n) ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) ∧ NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ [ev]) := by
  subst ht
  intro r nm ev
  let t := s.clock.val
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.negativeAdvice t)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have notListen : row.state ≠ .Listen := fun hl => by rw [hl] at hft; exact hft
  have live : row.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have slot := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have latest : (cs nm).getLast? = some inc := by
    show (cs (slotRecordId at_ row)).getLast? = some inc
    rw [hcs]; simp
  have matched := TcpLayerTopTimersTickNow.rmi_last_of_slot (inc := inc) slot live latest
  have named : nm ∈ names (toHostLog l) := matched.in_names
  have member : inc ∈ cs nm := by
    show inc ∈ cs (slotRecordId at_ row)
    rw [hcs]; simp
  have oldTimes := hRel.clock_inv.host_time_le
  have entryTimes : ∀ x ∈ entries inc.log, x.time ≤ t :=
    TcpLayerTopCloseHelpers.entries_time_le_of_host hR named member oldTimes
  have obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.negativeAdvice t]) inc.start.isReopened (inc.own.any Ev.isRebuilt) :=
    TcpLayerTopDataReclaim.noPending_snoc_nonClosed matched.no_pending_obl
      (TcpLayerTopDataRfcTick.isTimerOrAdvice_isReaction_false (isTimerOrAdvice t))
      (fun _ _ h0 => by cases h0) (fun _ _ h0 => by cases h0) (fun _ _ h0 => by cases h0)
      (fun _ _ h0 => by cases h0) (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0)
  have bounds : HasFourTuple row.state → TcpLayerTopFrame.RowBounds row := by
    intro four
    obtain ⟨_, issUna, unaNext, nextMax, _, flight, _⟩ := slot.slot_wf.connected four
    exact ⟨issUna, unaNext.trans nextMax, span_of_room flight⟩
  have matchAfter : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm (advised row) inc' :=
    rmi_snoc_advice (pair := inc.pair) matched bounds notListen started hnest (by exact_flag obligations)
  have hcs'_nm : cs' nm = init ++ [inc'] := by simp [cs']
  have hcs'_other : ∀ n, n ≠ nm → cs' n = cs n := fun n hn => by simp [cs', hn]
  have hostRead : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [show toHostLog (l ++ [ev]) = _ from toHostLog_advice l nm inc.pair t]
    have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) :=
      (hR.1 nm named).2.2.2.2.2.2.2.2 inc member
    have reads := TcpLayerTopDataRfcTick.hostReads_snoc_conn_negativeAdvice (t := t) hR named hcs
      (fun e0 he0 te hte => oldTimes e0 he0 te hte)
      (fun hend => by rw [matched.not_ended] at hend; cases hend)
      hRows.handOffs_complete (fun net hnet => by
        obtain ⟨net0, hnet0, _, htr⟩ := valid
        rw [hnet] at hnet0
        cases hnet0
        exact TcpLayerTopDataRfcTick.endpointTraceUntimed_snoc_timerOrAdvice (isTimerOrAdvice t)
          htr matched.no_pending_obl entryTimes (fun _ h0 => by simp [Entry.ecnHoldExpiry?] at h0))
    exact reads
  have slotAfter : SlotInv laws config key cookieKey deviceMtu cs' (l ++ [ev]) s'.clock s'.reports_owed
      s'.advice_owed at_ (advised row) := by
    rw [hup.clock, hro, hao]
    exact slotInv_snoc_advice (pair := inc.pair) slot notListen hcs hcs'_nm matchAfter
  have hhost : toHostLog [ev] = [(⟨some inc.pair, none, .entry (.negativeAdvice t)⟩ : Tagged Msg)].map
      (HostEv.conn nm) := rfl
  have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
    (xs := [⟨some inc.pair, none, .entry (.negativeAdvice t)⟩]) (es := [ev])
    (recordsFit := fun c => c = cs')
    (stillReopen := fun _ => rfl)
    (ordinary := by
      intro n tg t0 present impossible
      simp only [ev, toHostLog, List.mem_singleton] at present
      obtain ⟨-, rfl⟩ := HostEv.conn.inj present
      cases impossible)
    (hdtw := fun _ dtw _ _ => dtw)
    hRel hslot hup (fun hr => by rw [hro]; exact hr) (fun _ => hao) rfl rfl rfl (Or.inl rfl) live
    (Or.inl rfl) (fun ns bit => ⟨live, bit⟩)
    hhost
    (by rw [hhost]; apply NoWireClose.taggedList
        intro x hx at_; simp only [List.mem_singleton] at hx; subst hx
        intro impossible; cases impossible)
    (by rw [hhost]; apply NoRttClearLog.taggedList
        intro x hx at_; simp only [List.mem_singleton] at hx; subst hx
        intro impossible; cases impossible)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
    (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact ⟨rfl, rfl, rfl, rfl⟩))
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
    (fun _ st x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
    (fun prs read nodup own => ⟨prs, by
        unfold pendingReports at read ⊢
        rw [pendingReportsFrom_append, read]; rfl, nodup, fun n rp => by
        constructor
        · intro hin
          by_cases hn : n = nm
          · subst hn; exact Or.inr ⟨rfl, (own rp).mp hin⟩
          · exact Or.inl ⟨hin, hn⟩
        · rintro (⟨hin, _⟩ | ⟨rfl, hrp⟩)
          · exact hin
          · exact (own rp).mpr hrp⟩)
    (by
      obtain ⟨_, _, _, pendingMatches, _⟩ := hRel.host_queue.pending_reports_match
      exact pendingMatches at_ row hslot)
    hR hRows hNB hDue
    (fun _ => ⟨cs', inc', hostRead, hcs'_other,
      ⟨init, inc, hcs, hcs'_nm, rfl, rfl, rfl, rfl⟩,
      hRows.reopen_no_syn_data nm named inc member,
      (fun listening => by
        have hend := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen inc'.toConn listening
        change ended inc'.proto = true at hend
        rw [proto_snoc_advice, matched.not_ended] at hend
        cases hend),
      (by rw [proto_snoc_advice]; exact hRows.all_syns_ws nm named inc member),
      slotAfter, fun hc => absurd hc live, fun _ => matchAfter, rfl⟩)
  obtain ⟨rel', cs2, reads', rows', nb', due', _, rfl⟩ := framed
  have atNow : r.At s.clock.val [ev] :=
    TcpLayerTopTimersTickShared.at_of_time_list _ (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; rfl)
  have own : ∀ e ∈ [ev], r.Own e := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact ⟨rfl, rfl⟩
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l [ev] s.clock.val at_ row
      (advised row) init inc inc' := {
    slot := hslot, at_row := hup.at_row, count := hup.count, other := hup.other,
    generation_eq := rfl, host_generation := hup.generation,
    cs_nm := hcs, cs'_nm := hcs'_nm, cs'_other := hcs'_other,
    start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
    match0 := matched,
    quiet := by
      intro e0 he0
      simp only [ev, toHostLog, List.mem_singleton] at he0
      subst he0
      exact ⟨_, rfl, rfl, rfl⟩,
    clk_le := by rw [hup.clock],
    reports_owed := fun hr => by rw [hro]; exact hr }
  have onTime := (TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step (reduced := false) hRel hR hRows
    rel' reads' rows' step hup.clock live rfl (proto_snoc_advice inc t) atNow own
    (fun _ hx _ _ same => by simp only [List.mem_singleton] at hx; subst hx; simp [ev] at same)).2.2
  exact ⟨rel', atNow, onTime, cs', fun _ => rfl, reads', rows', nb', due'⟩

#print axioms rel_snoc_advice

end TcpLayerTopAdviceEntry
