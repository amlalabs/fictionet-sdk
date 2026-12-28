import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsSent
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.Timers.SentEmpty

/-! # What waits for the window after a segment that uses no sequence space

A probe of the closed window starts the wait for the next one. Any other such segment leaves the wait as it was, or
starts a persist timer that stood still. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopFrame (Inc.appendOwn appendOwn_agreed appendOwn_entries)
open TcpLayerTopTimersWaits (EmptySent Waits WaitsFlat)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {P Q : Prop} {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {row after : conn.Conn Bf Rn}
  {tx : Tx} {more : SendMore} {at_ now : U64}

/-- In TIME-WAIT nothing waits: the FIN is acknowledged, and all text before it. -/
private theorem live_of_waits (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws P row)
    (went : ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (waits : DataWaits inc.agreed (entries inc.log)) : row.state ≠ .TimeWait := fun over => by
  refine TcpLayerNothingLeft.not_dataWaits_timeWait matched four wf over ?_ waits
  cases fin : row.send.fin with
  | Sent fin_ =>
    exact UScalar.eq_of_val_eq ((wf.fin_sent fin_ fin).2 ((went fin_ fin).trans_eq
      (congrArg UScalar.val (matched.tw_una_max over)).symm))
  | _ => exact absurd over (TcpLayerNothingLeft.not_timeWait matched four ((matched.fin_sent_iff four).2 (by simp [fin])))

/-- Text that waits for more of an open window waits from the same time after such a segment. -/
theorem TextWaitsFrom.of_empty_sent {since : Nat} (from_ : TextWaitsFrom row since) (sent : EmptySent row after at_ now)
    (waits : WaitsFlat row) (window : row.send.window ≠ 0#u64) (owes : after.owes = true)
    (hold : after.ecn.timer_hold = row.ecn.timer_hold) (clock : after.now = row.now) : TextWaitsFrom after since := by
  obtain ⟨-, retry_since, -⟩ := sent.origins
  cases sent with
  | probe _ closed => exact absurd closed.1 window
  | over rests => exact absurd waits rests
  | kept _ _ retrans persist retransmit =>
    refine from_.of_frame (fun _ => .inl owes) (congrArg UScalar.val clock).ge hold (congrArg UScalar.val retransmit).ge ?_
      (congrArg (·.first_handoff) retrans) retry_since
    rcases persist with still | ⟨off, -⟩
    · exact (congrArg UScalar.val still).le
    · exact (le_far _).trans (congrArg UScalar.val off).ge

theorem WindowWaits.of_empty_sent (kept : WindowWaits row inc.agreed (entries inc.log))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws P row)
    (four' : HasFourTuple after.state) (wf' : ConnectedRowWfWith laws Q after)
    (sent : EmptySent row after at_ now) (idle : after.send.max = after.send.una)
    (send : after.send = row.send) (buffer : after.send_buffer = row.send_buffer)
    (counted : after.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at) (rtt : after.rtt = row.rtt)
    (hold : after.ecn.timer_hold = row.ecn.timer_hold)
    (clock : row.now = now) (clock' : after.now = row.now) (time : tx.t = now.val)
    (past : ∀ e ∈ entries inc.log, e.time ≤ now.val)
    (over : row.state = .TimeWait → after.state = .TimeWait) (owes : Waits after → after.owes = true)
    (went : ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (config : row.rtt_config.maximum = some 60000#u64) (asked : at_ < row.send.una → TcpEffect.askDue row = true)
    (probe : isWindowProbe inc.agreed (entries inc.log) tx.seg = true ↔ at_ < row.send.una ∧ TcpEffect.probing row = true)
    (opening : after.state = .SynSent → after.timers.persist = seq.FAR) :
    WindowWaits after inc.agreed (entries inc.log ++ [.sent tx more]) := by
  obtain ⟨una_since, retry_since, handoff⟩ := sent.origins
  have log : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log = entries inc.log ++ [.sent tx more] :=
    appendOwn_entries inc _
  have proto : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = proj (entries inc.log ++ [.sent tx more]) :=
    congrArg proj log
  have bounded := TcpEffect.rtoMs_val_of_bounded row wf.rto_max
  have rto : TcpEffect.rtoMs after = TcpEffect.rtoMs row := by
    unfold TcpEffect.rtoMs; rw [show after.incarnation.rtt = row.incarnation.rtt from rtt]
  have flat : row.send.max = row.send.una := send ▸ idle
  have alike : Waits after ↔ Waits row := by
    unfold Waits TcpEffect.finUnsent
    rw [show after.incarnation.send = row.incarnation.send from send, buffer]
  have waits_ (due : DataWaits inc.agreed (entries inc.log ++ [.sent tx more])) : Waits after :=
    Classical.not_not.mp fun none_ => TcpLayerNothingLeft.not_dataWaits same four' wf' (.inl none_)
      (by rwa [appendOwn_agreed, log])
  have rested (grown : Rested inc.agreed (entries inc.log ++ [.sent tx more])) :
      row.send.iss.val < row.send.una.val ∧ Rested inc.agreed (entries inc.log) := by
    obtain ⟨past, -⟩ := TcpLayerNothingLeft.row_acked same four' wf'
      (proto ▸ (Bool.and_eq_true_iff.mp grown.1).2) (proto ▸ grown.2)
    rw [send] at past
    obtain ⟨-, una, nxt, acked, -⟩ := matched.snd_sync four (flat ▸ past)
    have syn := (Bool.and_eq_true_iff.mp grown.1).1
    refine ⟨past, Bool.and_eq_true_iff.mpr ⟨?_, acked.trans (decide_eq_true past)⟩,
      una.trans ((congrArg (UInt32.ofNat ·.val) flat.symm).trans nxt.symm)⟩
    rwa [SendStream.proj_append, show proj [Entry.sent tx more] = [.sent tx] from rfl,
      peerSyn_snoc_nonRx_keep _ (.sent tx) fun _ => nofun] at syn
  have live (stays : after.state ≠ .TimeWait) : row.state ≠ .TimeWait := stays ∘ over
  have rests {shut : Bool} (stays : after.state ≠ .TimeWait) (grown : RestedWith shut inc.agreed (entries inc.log ++ [.sent tx more])) :
      RestedWith shut inc.agreed (entries inc.log) ∧ decide (row.send.window = 0#u64) = shut := by
    obtain ⟨synced, old⟩ := rested grown.1
    have now_ := regime same four' wf' stays (by rw [send]; exact synced)
    rw [appendOwn_agreed, log, grown.2, send] at now_
    exact ⟨⟨old, (regime matched four wf (live stays) synced).trans now_.symm⟩, now_.symm⟩
  have waited (due : DataWaits inc.agreed (entries inc.log)) : WaitsFlat row :=
    ⟨Classical.not_not.mp fun none_ => TcpLayerNothingLeft.not_dataWaits matched four wf (.inl none_) due, flat⟩
  have waits (rested_ : Rested inc.agreed (entries inc.log)) (due : Waits row) : DataWaits inc.agreed (entries inc.log) :=
    TcpLayerNothingLeft.dataWaits_of_waits matched four wf rested_ went due
  have waits' (grown : Rested inc.agreed (entries inc.log ++ [.sent tx more])) (due : Waits row) :
      DataWaits inc.agreed (entries inc.log ++ [.sent tx more]) := by
    have := TcpLayerNothingLeft.dataWaits_of_waits same four' wf'
      (by rwa [appendOwn_agreed, log]) (by rw [send]; exact went) (alike.mpr due)
    rwa [appendOwn_agreed, log] at this
  have from_ {since : Nat} (due : Waits row) (window : row.send.window ≠ 0#u64) (waits : TextWaitsFrom row since) :
      TextWaitsFrom after since :=
    waits.of_empty_sent sent ⟨due, flat⟩ window (owes (alike.mpr due)) hold clock'
  have retried (stays : after.state ≠ .TimeWait) (grown : Rested inc.agreed (entries inc.log ++ [.sent tx more]))
      (put : after.retrans.first_handoff = .Deferred) : after.retrans.retry_since.val ≤ after.now.val := by
    rw [show after.retrans.retry_since = row.retrans.retry_since from retry_since, clock']
    exact kept.retried (live stays) (rested grown).2 (handoff put)
  have since : after.retrans.una_since.val ≤ now.val :=
    (congrArg UScalar.val una_since).trans_le (clock ▸ wf.una_since)
  refine kept.append (fun stays _ _ _ => ⟨live stays, (congrArg UScalar.val una_since).le⟩)
    (fun stays grown => ?_) (fun stays due => ?_) (fun stays grown => ?_) (fun stays grown none_ => ?_)
    (fun old due _ => ?_) (fun _ i e entry _ => ?_) (fun i x m entry _ => ?_) retried
    (fun stays due put => .of_ready (.inl (owes (waits_ due.1))) put (retried stays ⟨due.1.1, due.1.2.1⟩ put))
    (fun stays grown none_ => ?_) opening
  · rw [counted, show after.retrans.una_since = row.retrans.una_since from una_since]
    exact kept.counted (live stays) (rested grown).2
  · have grown : RestedWith true inc.agreed (entries inc.log ++ [.sent tx more]) := ⟨⟨due.1.1, due.1.2.1⟩, due.2⟩
    obtain ⟨old, shut⟩ := rests stays grown
    have shut := of_decide_eq_true shut
    have waiting := alike.mp (waits_ due.1)
    have timed := kept.closed (live stays) ⟨waits old.1 waiting, old.2⟩
    have went_ := (probes_sent (x := tx) (m := more) fun _ => grown.1.windowWaits.mpr due).1
    cases sent with
    | probe _ closed retrans persist =>
      have probing := TcpEffect.probing_iff_waits.mpr ⟨shut, flat, (rested grown.1).1, waiting⟩
      rw [ite_eq_left (probe.mpr ⟨closed.2, probing⟩), time] at went_
      refine timed.probed went_ (fun t inside => ?_) probing (asked closed.2) clock config
        (bounded ▸ Nat.lt_of_lt_of_le (by decide) wf.rto_min) (bounded.trans_le wf.rto_max) retrans persist rto (clock'.trans clock)
        (same.window_probe_sync.asks four' stays).handoff
      obtain ⟨older, all, -⟩ := kept.asked (live stays) old
      exact probesOf_le past t (all ▸ List.mem_append_left _ inside)
    | kept _ other retrans persist retransmit =>
      rw [ite_eq_right fun went => other ⟨shut, (probe.mp went).1⟩] at went_
      refine timed.rearmed went_ (.inl (owes (waits_ due.1))) retrans (persist.imp_right (.imp_right fun starts => ?_)) clock' rto
        hold retransmit (·.append _)
      have whole : TcpEffect.persistMsOf row (TcpEffect.rtoMs row) = TcpEffect.rtoMs row := by
        unfold TcpEffect.persistMsOf
        simp [show row.incarnation.send.window = 0#u64 from shut]
      rw [show after.timers.persist = _ from starts, whole, rto, clock'.trans clock, core.num.U64.saturating_add_val_eq]
      exact Nat.min_le_right _ _
    | over none_ => exact absurd ⟨waiting, flat⟩ none_
  · refine (kept.asked (live stays)).sent (fun grown => (rests stays grown).1) (fun waits => ?_) una_since grown
    have old := (rests stays grown).1
    exact grown.1.windowWaits.mpr ⟨waits' grown.1 (waited (old.1.windowWaits.mp waits).1).1, grown.2⟩
  · cases sent with
    | probe due | kept due => exact absurd (waits' grown.1 due.1) none_
    | over none_ persist retrans =>
      refine ⟨persist, congrArg (·.probe_owed) retrans, congrArg (·.probe_ms) retrans, fun counts => ?_⟩
      have rested_ := grown
      rw [← log, ← appendOwn_agreed inc [.entry (.sent tx more)]] at rested_
      have probing := (same.window_probe_sync.stall four' stays rested_.shut).waits counts.2.1
      exact none_ ⟨alike.mp (TcpEffect.probing_iff_waits.mp probing).2.2.2, flat⟩
  · have old_ : RestedWith false inc.agreed (entries inc.log) := ⟨⟨old.1.1, old.1.2.1⟩, old.2.2⟩
    exact from_ (waited old.1).1 (old_.window matched four wf (live_of_waits matched four wf went old.1))
  · obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? entry)
    exact since.trans_eq time.symm
  · cases List.mem_singleton.mp (List.mem_of_getElem? entry)
  · obtain ⟨old, open_⟩ := rests stays grown
    have window : row.send.window ≠ 0#u64 := of_decide_eq_false open_
    cases sent with
    | probe _ closed => exact absurd closed.1 window
    | over none_ persist => exact .inl ⟨persist, fun text => absurd ⟨alike.mp (waits_ text.1), flat⟩ none_⟩
    | kept due _ retrans persist =>
      rcases persist with still | ⟨-, starts⟩
      · exact (kept.timed (live stays) old ((congrArg (·.first_handoff) retrans).symm.trans none_)).of_frame
          (fun _ _ => owes (alike.mpr due.1)) (clock' ▸ from_ due.1 window) still
      · refine .inr (.inl ?_)
        have most := TcpEffect.persistMsOf_open window (TcpEffect.rtoMs row)
        have := core.num.U64.saturating_add_val_eq now (TcpEffect.persistMsOf row (TcpEffect.rtoMs row))
        have at_ : after.now.val = now.val := congrArg UScalar.val (clock'.trans clock)
        rw [show after.timers.persist = _ from starts]
        omega

end TcpLayerTopInv
