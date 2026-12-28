import TcpLayer.Effect.Arrive.TimerStep
import TcpLayer.Inv.TopInv.ResendKept
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Late.AnsweredKept

/-! # The timers and the segment due again after an arrival

An arriving segment sends nothing (`TcpEffect.TimerStep`). The timers of a row that was put off run out after the time
it was put off (`TimersPast.of_arrival`), the millisecond counted for Timestamps is over when the retransmission timer
runs out (`StampsBehind.of_arrival`), and an expiry that nothing answered stays so until SND.UNA moves, which answers it
(`ResendKept.of_arrival`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerTopInv
open TcpEffect (TimerStep rtoFromNow rtoMs)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {row next : conn.Conn Bf Rn}

/-- A timer that runs for one RTO from now at least runs out later, unless it never does. -/
private theorem past_of_due {at_ now timer rto : U64} (le : at_.val ≤ now.val) (positive : 0 < rto.val)
    (due : (core.num.U64.saturating_add now rto).val ≤ timer.val)
    (runs : at_.val < seq.FAR.val ∨ timer.val ≠ seq.FAR.val) : at_.val < timer.val := by
  rw [core.num.U64.saturating_add_val_eq, UScalar.max_UScalarTy_U64_eq, U64.max_eq] at due
  have most := le_far timer
  rw [seq.FAR_val] at runs most
  omega

private theorem rto_positive (rto : 1000 ≤ next.rtt.rto.val) : 0 < (rtoMs next).val := by
  rw [TcpEffect.rtoMs_val, seq.FAR_val]
  have : 1000 ≤ next.incarnation.rtt.rto.val := rto
  omega

/-- Behind a window that stays closed the wait for the first probe goes on or starts now; any other starts now. `opening`
is of the row before. -/
theorem ProbePast.of_arrival {at_ : U64} (past : ProbePast at_ row) (step : TimerStep next { row with now := next.now })
    (opening : row.state = .SynSent → row.timers.persist = seq.FAR) (rto : 1000 ≤ next.rtt.rto.val)
    (le : at_.val ≤ next.now.val) (runs : at_.val < seq.FAR.val) : ProbePast at_ next := by
  intro four open_ on
  obtain ⟨shut, flat, acked, waits⟩ := TcpEffect.probing_iff.mp on
  have live : TcpEffect.Live next.state :=
    ⟨fun state => by rw [state] at four; exact four, fun state => by rw [state] at four; exact four, open_⟩
  have iss : next.send.iss = row.send.iss := step.iss
  by_cases new : row.send.una.val < next.send.una.val ∨ row.send.window ≠ 0#u64
  · have closes := step.closes live acked flat shut new fun _ opens => opening opens
    rcases closes.starts with far | starts
    · exact ProbePast.of_far far four open_ on
    · refine .inr ⟨?_, .inl starts.2.1⟩
      rw [TcpEffect.probeAt_of_unprobed starts.2.1, show next.incarnation.retrans.una_since = _ from closes.since]
      exact (congrArg UScalar.val starts.2.2).ge
  · obtain ⟨still, window⟩ := not_or.mp new
    have window : row.send.window = 0#u64 := not_not.mp window
    have stay : next.send.una = row.send.una := UScalar.eq_of_val_eq (Nat.le_antisymm (Nat.not_lt.mp still) step.una)
    have older : row.send.iss.val < row.send.una.val := by rw [← iss, ← stay]; exact acked
    have flat' : row.send.max = row.send.una := (show next.send.max = _ from step.max).symm.trans (flat.trans stay)
    have both : next.send.window = 0#u64 ↔ row.send.window = 0#u64 := ⟨fun _ => window, fun _ => shut⟩
    have kept := step.kept stay older live
    have persists := step.persists stay older live both
    have rto' : rtoMs next = rtoMs row := kept.rto
    rcases persists.starts older shut with same | starts
    · have same : next.timers.persist = row.timers.persist := same
      have due : TcpEffect.probeAt next = TcpEffect.probeAt row :=
        TcpEffect.probeAt_congr persists.probe ((step.origins stay older flat'.symm).1 both) rto' same
      have ms : next.retrans.probe_ms = row.retrans.probe_ms := persists.probe
      rw [same, due, ms]
      exact past (four_of_live kept.live.1 kept.live.2.1) kept.live.2.2
        (TcpEffect.probing_iff.mpr ⟨window, flat', older, kept.waits.mp waits⟩)
    · refine .inl (past_of_due le (rto_positive rto) ?_ (.inl runs))
      rw [rto']
      exact (congrArg UScalar.val starts.2.2).ge

/-- `closing` is the timer of TIME-WAIT, `idle` the clause `DeferredFirst` of the row before, and
`opening` that no persist timer runs there in SYN-SENT. -/
theorem TimersPast.of_arrival {at_ : U64} (past : TimersPast at_ row) (step : TimerStep next { row with now := next.now })
    (closing : TwLive at_ next) (idle : DeferredFirst row.retrans.first_handoff row.send.una row.send.max)
    (opening : row.state = .SynSent → row.timers.persist = seq.FAR) (rto : 1000 ≤ next.rtt.rto.val) (le : at_.val ≤ next.now.val) (runs : at_.val < seq.FAR.val)
    (within : next.send.una.val ≤ next.send.max.val) : TimersPast at_ next := by
  refine ⟨fun waits => ?_, closing, past.probe.of_arrival step opening rto le runs⟩
  have una : row.send.una.val ≤ next.send.una.val := step.una
  have max : next.send.max = row.send.max := step.max
  have first (put : next.retrans.first_handoff = .Deferred) : next.send.una = row.send.una :=
    UScalar.eq_of_val_eq (by have := congrArg UScalar.val (idle (step.handoff put)); have := congrArg UScalar.val max; omega)
  obtain due | ⟨same, -⟩ := step.timer (waits.imp_right first)
  · exact past_of_due le (rto_positive rto) due (.inl runs)
  · refine (past.retransmit ?_).trans_eq (congrArg UScalar.val same).symm
    exact waits.imp (fun flight => una.trans_lt (max ▸ flight)) step.handoff

theorem StampsBehind.of_arrival (behind : StampsBehind row) (step : TimerStep next { row with now := next.now })
    (four : HasFourTuple row.state) (later : row.now.val ≤ next.now.val) (rto : 1000 ≤ next.rtt.rto.val) :
    StampsBehind next := by
  have stamps : next.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := step.stamps
  have come : next.send_cold.ts_bytes_at.val ≤ next.now.val := by rw [stamps]; exact (behind.come four).trans later
  refine ⟨fun _ => come, fun flight runs => ?_⟩
  obtain due | ⟨same, -⟩ := step.timer (.inl flight)
  · by_contra early
    have due : (core.num.U64.saturating_add next.now (rtoMs next)).val ≤ next.timers.retransmit.val := due
    exact early (past_of_due come (rto_positive rto) due (.inr fun far => runs (UScalar.eq_of_val_eq far)))
  · have una : row.send.una.val ≤ next.send.una.val := step.una
    have max : next.send.max = row.send.max := step.max
    have same : next.timers.retransmit = row.timers.retransmit := same
    rw [stamps, same]
    exact behind.over (una.trans_lt (max ▸ flight)) (same ▸ runs)

/-- `acked` is the acknowledgment that moved SND.UNA, read off the log. -/
theorem ResendKept.of_arrival {inc inc' : Inc Msg} {es : List (Entry Msg)} {clock clock' : U64} {net : Network}
    {cfg : LocalConfig} (kept : ResendKept row inc clock) (step : TimerStep next { row with now := next.now })
    (owed : ResendOwed next inc' clock') (four : HasFourTuple row.state)
    (later : row.now.val ≤ next.now.val) (rto : 1000 ≤ next.rtt.rto.val) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ t, .timerExpired t ∉ es) (none_ : ∀ x, .sent x ∉ proj es) (shape : ShapeOk (entries inc'.log))
    (events : ∀ pe ∈ withPrefix inc'.proto, EventOk net cfg inc'.agreed pe)
    (acked : row.send.una.val < next.send.una.val → row.send.una.val < row.send.max.val →
      outstanding (sndState inc'.agreed inc'.proto) (sndState inc.agreed inc.proto).una = false) :
    ResendKept next inc' clock' := by
  refine .of_owed owed ?_ (kept.stamps.of_arrival step four later rto)
  have before (y) (out : outstanding (sndState inc'.agreed (proj (entries inc'.log))) y = true) :
      outstanding (sndState inc'.agreed (proj (entries inc.log))) y = true := by
    have events : ∀ pe ∈ withPrefix (proj (entries inc'.log)), _ := events
    rw [log, SendStream.proj_append] at events out
    exact TcpLayerLetGo.outstanding_before events none_ out
  obtain answered | back := kept.back
  · exact .inl (TcpLayerLetGo.answered_kept log quiet
      (fun y out => (TcpLayerTopDataAgreedIndep.outstanding_agreed _ _ _ y).trans (before y out)) answered)
  have least : row.send.una.val ≤ next.send.una.val := step.una
  by_cases moved : row.send.una.val < next.send.una.val
  · refine .inl ?_
    have acked := acked moved back.out
    have events : ∀ pe ∈ withPrefix (proj (entries inc'.log)), _ := events
    rw [(TcpLayerTopDataAgreedIndep.sndState_core_agreed_indep inc.agreed inc'.agreed inc.proto).2.2.1] at acked
    change outstanding (sndState inc'.agreed (proj (entries inc'.log))) _ = _ at acked
    rw [log] at shape events before acked ⊢
    exact TcpLayerLetGo.answered_of_acked (fun e member => shape e (List.mem_append_left _ member))
      (fun pe member => events pe (by rw [SendStream.proj_append]; exact SendStream.withPrefix_append_mem member))
      quiet before acked
  · refine .inr ?_
    have same : next.send.una = row.send.una := UScalar.eq_of_val_eq (by omega)
    obtain ⟨atUna, out, rxt, probe⟩ := step.back same ⟨back.next, back.out, back.rxt, back.probe⟩
    have stamps : next.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := step.stamps
    exact ⟨atUna, out, rxt, by rw [stamps]; exact back.stamps.trans_le later, probe⟩

/-- An acknowledged position is not outstanding in the log that the row matches. -/
theorem RowMatchesInc.acked {deviceMtu : U32} {bR : core.convert.AsRef Bf (Slice U8)}
    {bM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (HostCalls.CallsEv Msg)} {nm : Nat} {inc : Inc Msg} (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (iss : row.send.iss.val ≤ row.send.max.val) {una : Nat}
    (past : una < row.send.una.val) (within : row.send.una.val ≤ row.send.max.val)
    (span : row.send.max.val - una < 4294967296) :
    outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat una) = false := by
  refine Bool.eq_false_iff.mpr fun out => ?_
  obtain ⟨known, inside⟩ := (TcpLayerTopRowRecoveryKarnOnce.outstanding_iff _ _).mp out
  by_cases sent : row.send.iss.val < row.send.max.val
  · obtain ⟨-, una_, nxt, -⟩ := matched.snd_sync four sent
    rw [una_, nxt] at inside
    simp only [UInt32.toNat_sub, UInt32.toNat_ofNat'] at inside
    omega
  · obtain ⟨none_, -⟩ := matched.unsent_syn_no_syns four (by omega)
    rw [SendStream.iss_none_of_ourSyns_nil _ none_] at known
    cases known

end TcpLayerTopInv
