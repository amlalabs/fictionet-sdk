import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Finished.WakeFarFacts
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.PrepareNoneOnTime
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerTopTimersWake (Hot planOf MinIn NearWork earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing pull_nothing_no_pending)
open TcpLayerTopTimersWakeStep (isDefRow DueIn NonDefLeIn earliest_deferred_spec
  earliest_deferred_loop_spec dwalkEnd)
open TcpLayerHostWalks (walk dwalk)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersQuiet (prepare_none_quiet)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersFinished

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Complete proof of `prepare_step`'s `o = none` `Finished` obligation:
when `prepare s now = ok (none, s')`, `pull s' now = ok (.Nothing, s'')`,
`wake s' = ok w` with `w.val = U64.max`, `TcpTopRel` holds at `(s', l ++ es, h)`,
and `Recoverable (l ++ es) (latest (l ++ es))` holds, the log `l ++ es` is `Finished`! -/
theorem prepare_none_finished_of_rel
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (hpull : (tcpTakes mem).pull s' now = ok (.Nothing, s''))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_max : w.val = U64.max)
    (hrec : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es))) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Finished (l ++ es) := by
  obtain ⟨cs', hR', hRows', hNB', hDue'⟩ := hRel'.witness
  have hw_far : w = seq.FAR :=
    UScalar.eq_of_val_eq (hw_max.trans u64_max_eq_far)
  have hno_def := TcpLayerTopTimersWakeStep.wake_far_no_deferred mem hRows' hRel'.host_queue
    (hw_far ▸ hwake)
  obtain ⟨howed0, hslots⟩ := wake_far_facts mem now w hRel hprep hRows' hNB' hDue' hwake hw_max hno_def
  have hrec_clk : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es) s'.clock.val := by
    rw [hRel'.clock_inv.clock_eq]; exact hrec
  obtain ⟨hack_all, hfin_closed, _⟩ :=
    ackDeadlines_and_live_of_rel_recoverable hRel'.clock_inv hR' hRows' (Nat.le_refl _) hrec_clk
  -- 1. `owedState (l ++ es) = some OwedState.empty`
  have hoved_empty : owedState (l ++ es) = some OwedState.empty := by
    obtain ⟨ost, host, hlen_r, _, _, hab_mem, _⟩ := hRel'.host_queue.owed_match
    have hrep_nil : ost.replies = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_r, howed0]; rfl)
    have hab_nil : ost.aborts = [] := by
      cases hab : ost.aborts with
      | nil => rfl
      | cons p rest =>
        exfalso
        obtain ⟨i, row, ends, sq, tos, hop, ts_p, ts_v, ts_e, hslot, _, hrst, _⟩ :=
          hab_mem p.1 p.2 (by rw [hab]; exact List.mem_cons_self)
        have hnone := (hslots i row hslot).no_reset
        rw [hnone] at hrst; cases hrst
    have host_eq : ost = OwedState.empty := by
      cases ost; simp only [OwedState.empty]; congr 1
    rw [host, host_eq]
  -- 2. `pendingReports (l ++ es) = some []`
  have hpend_empty : pendingReports (l ++ es) = some [] := by
    have hno_pend := pull_nothing_no_pending mem hRel'.host_queue hpull
    obtain ⟨prs, hprs, _, hp_iff, hmem_iff⟩ := hRel'.host_queue.pending_reports_match
    have hprs_nil : prs = [] := by
      cases hpl : prs with
      | nil => rfl
      | cons p rest =>
        exfalso
        obtain ⟨i, row, hslot, _, hrmem⟩ := (hmem_iff p.1 p.2).mp (by rw [hpl]; exact List.mem_cons_self)
        have hne : rowPendingReports row ≠ [] := fun hnil => by rw [hnil] at hrmem; cases hrmem
        have hpt := (hp_iff i row hslot).mpr hne
        rw [hno_pend i row hslot] at hpt; cases hpt
    rw [hprs, hprs_nil]
  -- 3. `IncLive (IncFinishedCalls ...) (cs' nm)` for every `nm ∈ names (toHostLog (l ++ es))`
  refine ⟨⟨cs', hR', hRows'.timers_kept, hack_all, fun nm hnm => incLive_of_forall fun inc hinc => ?_⟩,
    hoved_empty, hpend_empty, hRel'.clock_inv.non_decreasing,
      hRel'.kept.allowed.2.2.2.2.1, hRel'.kept.allowed.2.2.2.2.2⟩
  by_cases hact_owns : ActiveRowOwns deviceMtu mem laws s' (l ++ es) nm inc
  · -- Active row owns `inc`: discharge all 12 conjuncts of `IncFinishedCalls`!
    obtain ⟨i, row, hslot, hlive, hnm_eq, hmatch⟩ := hact_owns
    subst hnm_eq
    have hlast : (cs' (slotRecordId i row)).getLast? = some inc :=
      getLast?_of_not_ended (hR'.1 (slotRecordId i row) hnm).2.1 hinc hmatch.not_ended
    have hact : ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) i row inc := ⟨hslot, hlive, hlast, hmatch⟩
    have hret_far := (hslots i row hslot).retransmit
    have hack_far := (hslots i row hslot).ack
    have htw_far := (hslots i row hslot).time_wait
    have hpers_far := (hslots i row hslot).persist
    have hnot_ready := (hslots i row hslot).not_ready
    have hno_near := (hslots i row hslot).no_near
    have hnr := hnot_ready hlive
    obtain ⟨net, hnet, _, het⟩ := (hR'.1 (slotRecordId i row) hnm).2.2.2.2.2.2.2.2 inc hinc
    -- Helper: `earliestOutstanding inc.agreed inc.proto = none`
    have heo_none : earliestOutstanding inc.agreed inc.proto = none := by
      cases heo : earliestOutstanding inc.agreed inc.proto with
      | none => rfl
      | some t0 =>
        exfalso
        obtain ⟨huna_lt, hdisj⟩ := hDue'.unacked_rto_armed i row inc t0 hact heo
        rcases hdisj with hrd | hne_ret | hsat
        · exact hnr hrd
        · exact hne_ret hret_far
        · have hft : HasFourTuple row.incarnation.state := by
            cases hst : row.incarnation.state with
            | Closed => exact False.elim (hlive hst)
            | Listen =>
              have hlist := (hmatch.listen_sync hst).2.1
              unfold listening at hlist
              simp only [Bool.and_eq_true] at hlist
              have hsnd := sndState_init_of_ourSyns_empty inc.agreed inc.proto hlist.2
              unfold earliestOutstanding at heo; rw [hsnd] at heo; simp [SndState.init] at heo
            | _ => trivial
          have hrto_le : row.rtt.rto.val ≤ 60000 := ((hRows'.connected hslot hft)).rto_max
          have hhalf := hsat.near_max hrto_le
          have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft, Or.inr (Or.inl huna_lt)⟩
          exact hno_near hhalf hnw
    -- Helper: `FinishedAckOkCalls` for active row
    have hfin_ack : FinishedAckOkCalls (l ++ es) (slotRecordId i row) inc.agreed inc.proto := by
      intro idx rx hidx hna
      by_cases hex : ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          acksRx inc.agreed (inc.proto.take idx) rx tx = true
      · obtain ⟨k, tx, hik, hk, hacks⟩ := hex
        by_cases hlt : tx.t < rx.t + ackDelayMs
        · exact Or.inl ⟨k, tx, hik, hk, Or.inl hlt, hacks⟩
        · rcases hack_all (slotRecordId i row) hnm inc hinc idx k rx hik hidx hna
              ⟨.sent tx, hk, by simp [Event.time]; omega⟩ with
            ⟨k', tx', hik', _, hk', hkt', hacks'⟩ | hdef
          · exact Or.inl ⟨k', tx', hik', hk', Or.inl hkt', hacks'⟩
          · exact Or.inl ⟨k, tx, hik, hk, Or.inr hdef, hacks⟩
      · exfalso
        have hunacked : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
            acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
          intro k tx hik hk
          cases ha : acksRx inc.agreed (inc.proto.take idx) rx tx with
          | false => rfl
          | true => exact False.elim (hex ⟨k, tx, hik, hk, ha⟩)
        obtain ⟨_, _, _, hcases⟩ := hDue'.ack_deadline_armed i row inc idx rx hact hidx hna hunacked
        rcases hcases with ⟨_, how⟩ | ⟨_, hdef, _⟩ | ⟨hne_ack, _⟩
        · exact hnr (Or.inl how)
        · exact hnr (Or.inr hdef)
        · exact hne_ack hack_far
    -- Extract needed components of `EndpointTraceUntimed`
    have hshape_et := het.1
    have hvalid_et := het.2.2.2.2.1
    have huser_et := het.user_calls_state
    have hclose_et := het.close_call
    have hproto_eq : inc.proto = proj (entries inc.log) := rfl
    -- Helper: `((lastAck && ourFinAcked) || timeWait) = true → ended = true`
    have htw_la : ((lastAck inc.agreed inc.proto && ourFinAcked inc.agreed inc.proto) ||
        timeWait inc.agreed inc.proto) = true → ended inc.proto = true := by
      intro hcond
      exfalso
      cases hst : row.incarnation.state with
      | Closed => exact hlive hst
      | Listen =>
        have hlist := (hmatch.listen_sync hst).2.1
        unfold listening at hlist
        simp only [Bool.and_eq_true] at hlist
        have hofs : ourFinSeq inc.proto = none := ourFinSeq_none_of_no_syns_valid hvalid_et hlist.1.2 hlist.2
        have hla_f : lastAck inc.agreed inc.proto = false := by unfold lastAck; rw [hofs]; simp
        have htw_f : timeWait inc.agreed inc.proto = false := by
          unfold timeWait ourFinAcked; rw [hofs]; simp
        rw [hla_f, htw_f] at hcond; simp at hcond
      | TimeWait =>
        have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
        have htw_ex := (hNB'.time_wait_exact i row inc hact hst).1
        rw [htw_far] at htw_ex
        have hanch_le : twAnchor inc.agreed inc.proto ≤ s'.clock.val :=
          twAnchor_le_of_all_le inc.agreed inc.proto s'.clock.val (fun e he =>
            Uniq.proto_event_time_le hR' hRel'.clock_inv.host_time_le hnm hinc he)
        have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
        have hhalf : seq.FAR.val / 2 ≤ s'.clock.val := by rw [seq.FAR_val] at htw_ex ⊢; omega
        have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft, Or.inl hst⟩
        exact hno_near hhalf hnw
      | _ =>
        have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
        obtain ⟨htw_eq, _, hla_eq, hfa_eq⟩ := hmatch.state_sync hft
        change row.state = _ at hst
        rw [htw_eq, hla_eq, hfa_eq, hst] at hcond
        simp at hcond
    -- Helper: `closeCall → ourFinSeq.isSome ∨ ended`
    have hclose_fin : (entries inc.log).any Entry.closeCall = true →
        (ourFinSeq inc.proto).isSome = true ∨ ended inc.proto = true := by
      intro hcc
      cases hst : row.incarnation.state with
      | Closed => exact False.elim (hlive hst)
      | Listen =>
        exfalso
        have hno_cc := listen_no_closeCall (hmatch.listen_sync hst).2.1 hmatch.not_ended
          huser_et hclose_et hmatch.no_pending_obl
        rw [hno_cc] at hcc; cases hcc
      | _ =>
        have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
        have hfin_ne := (hmatch.fin_called_iff hft).mpr hcc
        cases hf : row.send.fin with
        | None => exact False.elim (hfin_ne hf)
        | Sent at' =>
          left; rw [(hmatch.fin_sent_iff hft).1 at' hf]; rfl
        | Queued =>
          exfalso
          have hwf := (hRows'.slot_wf i row hslot).connected hft
          rcases hDue'.fin_queued_progress i row inc hact hf with hrd | huna_lt | hne_pers | hsat
          · exact hnr hrd
          · have hiss_lt : row.send.iss.val < row.send.max.val := by have := hwf.iss_le_una; omega
            have hsnd := hmatch.snd_sync hft hiss_lt
            have hne_u : UInt32.ofNat row.send.una.val ≠ UInt32.ofNat row.send.max.val := by
              intro heq
              have hval := congrArg UInt32.toNat heq
              simp only [UInt32.toNat_ofNat'] at hval
              have hdiff := hwf.send_room
              omega
            have hne_b : ((sndState inc.agreed inc.proto).una != (sndState inc.agreed inc.proto).nxt) = true := by
              rw [hsnd.2.1, hsnd.2.2.1]; exact bne_iff_ne.mpr hne_u
            unfold earliestOutstanding at heo_none
            simp [hsnd.1, hne_b] at heo_none
          · rcases hne_pers with hne_p | hheld | ⟨-, armed⟩
            · exact hne_p hpers_far
            · -- Under an ECN hold the stopped retransmission timer needs the clock near its limit.
              have hhalf : seq.FAR.val / 2 ≤ s'.clock.val := by
                by_cases htw : row.state = .TimeWait
                · -- TIME-WAIT has our FIN acknowledged, so no FIN is queued.
                  exfalso
                  have hofa : ourFinAcked inc.agreed inc.proto = true := by
                    have := (hmatch.state_sync hft).2.2.2; rw [htw] at this; exact this
                  have hnone := (hmatch.fin_sent_iff hft).2 (Or.inr hf)
                  unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
                · have hc : TcpLayerTopInv.EcnHoldClock row s'.clock :=
                    hRel'.clock_inv.row_ecn_hold_clock i row hslot
                  have hft' : HasFourTuple row.state := hft
                  have hrf : row.timers.retransmit = seq.FAR := hret_far
                  exact (hc hft' htw hheld).1 hrf
              have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft,
                Or.inr (Or.inr (Or.inr (Or.inl (by rw [hf]; intro hc; cases hc))))⟩
              exact hno_near hhalf hnw
            · exact armed hret_far
          · have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft,
              Or.inr (Or.inr (Or.inr (Or.inl (by rw [hf]; intro hc; cases hc))))⟩
            exact hno_near hsat hnw
    -- Helper: `RetransmittedOnExpiry`
    have hretx_exp : RetransmittedOnExpiry inc.agreed (entries inc.log) := by
      intro idx t y _ _
      right; left
      cases ho : outstanding (sndState inc.agreed inc.proto) y with
      | false => exact ho
      | true =>
        exfalso
        obtain ⟨t0, ht0⟩ := earliestOutstanding_of_outstanding inc.agreed inc.proto y ho
        rw [heo_none] at ht0; cases ht0
    have hno_owed : owedReplies inc.agreed inc.proto = [] := by
      by_contra hne
      rcases hDue'.owed_conn_replies i row inc hact hne with ready | held
      · exact hnr ready
      · rcases held.timer_or_clock with armed | saturated
        · exact armed hret_far
        · -- The deadline lay past the limit of the clock: the row has work near it.
          have received : row.incarnation.state = .SynReceived := held.state_eq
          have hft : HasFourTuple row.incarnation.state := by rw [received]; trivial
          have hrto_le : row.rtt.rto.val ≤ 60000 := ((hRows'.connected hslot hft)).rto_max
          have hhalf : seq.FAR.val / 2 ≤ s'.clock.val := by
            rcases saturated with bound | ⟨_, near⟩
            · rw [seq.FAR_val] at bound ⊢; omega
            · exact near
          have notListen : row.incarnation.state ≠ .Listen := by rw [received]; nofun
          have work : NearWork row := ⟨hlive, notListen, Or.inr (Or.inl held.una_lt_max)⟩
          exact hno_near hhalf work
    -- Helper: `ActiveOpenSentOk`
    have hact_open : ActiveOpenSentOk net inc.agreed (entries inc.log) := by
      intro idx t l_opt r_opt hidx _ hph_i
      by_cases hex : ∃ j x m, idx < j ∧ (entries inc.log)[j]? = some (.sent x m) ∧ x.seg.isSyn = true
      · exact Or.inl hex
      · exfalso
        have hno_syn : ∀ j x m, idx < j → (entries inc.log)[j]? = some (.sent x m) →
            x.seg.isSyn = false := by
          intro j x m hij hj
          cases h1 : x.seg.isSyn with
          | false => rfl
          | true => exact False.elim (hex ⟨j, x, m, hij, hj, h1⟩)
        obtain ⟨hph_all, hlist_f⟩ := activeOpen_no_syn_implies_phase_start hshape_et hvalid_et huser_et
          hmatch.not_ended hmatch.not_awaiting_rst hmatch.not_pending_abort hno_owed hidx hph_i hno_syn
        have hnot_list : row.incarnation.state ≠ .Listen := by
          intro hli
          change row.state = .Listen at hli
          have listens := hmatch.listening_eq
          rw [hli, hlist_f] at listens
          cases listens
        have hft : HasFourTuple row.incarnation.state := by
          cases hst : row.incarnation.state with
          | Closed => exact False.elim (hlive hst)
          | Listen => exact False.elim (hnot_list hst)
          | _ => trivial
        have hrp := hmatch.phase_eq
        rw [hproto_eq, hph_all] at hrp
        unfold rowPhase at hrp
        cases hst : row.state with
        | Closed => exact hlive hst
        | Listen => exact hnot_list hst
        | SynSent =>
          rw [hst] at hrp
          have hnot_lt : ¬ (row.send.iss.val < row.send.max.val) := by
            intro hlt; simp [hlt] at hrp
          have hwf := (hRows'.slot_wf i row hslot).connected hft
          have hnx_eq : row.send.next = row.send.iss :=
            UScalar.eq_of_val_eq (by have := hwf.iss_le_una; have := hwf.una_le_next; have := hwf.next_le_max; omega)
          rcases hDue'.active_open_syn_due i row inc hact hst hnx_eq with hrd | ⟨hlt, hne_ret | _⟩
          · exact hnr hrd
          · exact hne_ret hret_far
          · exact hnot_lt (by have := hwf.iss_le_una; have := hwf.una_le_next; have := hwf.next_le_max; omega)
        | _ => rw [hst] at hrp; cases hrp
    -- Helper: `ProbedOnExpiry`: on this row nothing waits for a closed window, so the log as a whole
    -- has `windowWaits = false`: a FIN waiting means a close the row has not sent, text waiting
    -- means bytes in the send buffer with nothing outstanding, and each leaves a timer or near work.
    have hprobe_exp : ProbedOnExpiry inc.agreed (entries inc.log) := by
      intro idx t hidx
      right; left
      refine ⟨(entries inc.log).length, (List.getElem?_eq_some_iff.mp hidx).1, Nat.le_refl _, ?_⟩
      rw [List.take_of_length_le (Nat.le_refl _)]
      cases hww : windowWaits inc.agreed (entries inc.log) with
      | false => rfl
      | true =>
        exfalso
        simp only [windowWaits, zeroWindowRegime, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hww
        obtain ⟨⟨⟨hsa, -⟩, -⟩, hwait⟩ := hww
        change (sndState inc.agreed inc.proto).synAcked = true at hsa
        rcases hwait with hq | ⟨hcc, hfn⟩
        swap
        · -- The FIN waits: a close with no FIN of ours, which `hclose_fin` rules out.
          change (ourFinSeq inc.proto).isNone = true at hfn
          rcases hclose_fin hcc with hsome | hend
          · rw [Option.isNone_iff_eq_none] at hfn; rw [hfn] at hsome; cases hsome
          · rw [hmatch.not_ended] at hend; cases hend
        -- Text waits.
        cases hst : row.incarnation.state with
        | Closed => exact hlive hst
        | Listen =>
          -- No SYN of ours: our SYN is not acknowledged.
          have hlist := (hmatch.listen_sync hst).2.1
          unfold listening at hlist
          simp only [Bool.and_eq_true] at hlist
          have hsnd := sndState_init_of_ourSyns_empty inc.agreed inc.proto hlist.2
          rw [hsnd] at hsa; simp [SndState.init] at hsa
        | SynSent =>
          -- SND.UNA is the ISS: our SYN is not acknowledged.
          have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
          have hwf := (hRows'.slot_wf i row hslot).connected hft
          have huna_iss : row.send.una = row.send.iss :=
            (hRows'.syn_una_iss_sync i row hslot hft).1 (Or.inl hst)
          by_cases hlt : row.send.iss.val < row.send.max.val
          · have hsnd := hmatch.snd_sync hft hlt
            rw [hsnd.2.2.2.1, huna_iss] at hsa; simp at hsa
          · have hmi : row.send.max.val = row.send.iss.val := by
              have := hwf.iss_le_una; have := hwf.una_le_next; have := hwf.next_le_max; omega
            have hsyns := (hmatch.unsent_syn_no_syns hft hmi).1
            rw [sndState_init_of_ourSyns_empty inc.agreed inc.proto (by rw [hsyns]; rfl)] at hsa
            simp [SndState.init] at hsa
        | TimeWait =>
          -- TIME-WAIT with its timer stopped needs the clock near its limit.
          have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
          have htw_ex := (hNB'.time_wait_exact i row inc hact hst).1
          rw [htw_far] at htw_ex
          have hanch_le : twAnchor inc.agreed inc.proto ≤ s'.clock.val :=
            twAnchor_le_of_all_le inc.agreed inc.proto s'.clock.val (fun e he =>
              Uniq.proto_event_time_le hR' hRel'.clock_inv.host_time_le hnm hinc he)
          have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
          have hhalf : seq.FAR.val / 2 ≤ s'.clock.val := by rw [seq.FAR_val] at htw_ex ⊢; omega
          have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft, Or.inl hst⟩
          exact hno_near hhalf hnw
        | _ =>
          have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
          have hft' : HasFourTuple row.state := hft
          have hne_ss : row.state ≠ .SynSent := by
            change row.incarnation.state ≠ _; rw [hst]; nofun
          have hne_tw : row.state ≠ .TimeWait := by
            change row.incarnation.state ≠ _; rw [hst]; nofun
          have hwf := (hRows'.slot_wf i row hslot).connected hft
          -- Queued text is text in the send buffer (`written_eq`).
          have hlen : 0 < row.send_buffer.len.val := by
            have hwr := hmatch.written_eq hft'
            unfold queued at hq
            omega
          -- Nothing is outstanding: SND.UNA = SND.MAX.
          have huna_eq : row.send.una = row.send.max := by
            have := hwf.iss_le_una; have := hwf.una_le_next; have := hwf.next_le_max
            by_cases hlt : row.send.iss.val < row.send.max.val
            · have hsnd := hmatch.snd_sync hft hlt
              by_contra hne
              have hne_u : UInt32.ofNat row.send.una.val ≠ UInt32.ofNat row.send.max.val := by
                intro heq
                have hval := congrArg UInt32.toNat heq
                simp only [UInt32.toNat_ofNat'] at hval
                have hdiff := hwf.send_room
                exact hne (UScalar.eq_of_val_eq (by omega))
              have hne_b : ((sndState inc.agreed inc.proto).una !=
                  (sndState inc.agreed inc.proto).nxt) = true := by
                rw [hsnd.2.1, hsnd.2.2.1]; exact bne_iff_ne.mpr hne_u
              unfold earliestOutstanding at heo_none
              simp [hsnd.1, hne_b] at heo_none
            · exact UScalar.eq_of_val_eq (by omega)
          have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft,
            Or.inr (Or.inr (Or.inl hlen))⟩
          rcases hDue'.unsent_progress i row inc hact hft' hne_ss hlen huna_eq with
            hrd | (hpers | hheld | ⟨-, armed⟩) | hsat
          · exact hnr hrd
          · exact hpers hpers_far
          · -- Under an ECN hold the stopped retransmission timer needs the clock near its limit.
            have hc : TcpLayerTopInv.EcnHoldClock row s'.clock :=
              hRel'.clock_inv.row_ecn_hold_clock i row hslot
            have hrf : row.timers.retransmit = seq.FAR := hret_far
            exact hno_near ((hc hft' hne_tw hheld).1 hrf) hnw
          · exact armed hret_far
          · exact hno_near hsat hnw
    -- Assemble all 12 conjuncts of `IncFinishedCalls`!
    exact ⟨net, hnet, het, hack_all (slotRecordId i row) hnm inc hinc, hno_owed,
      hmatch.not_pending_abort, hfin_ack, htw_la, hmatch.no_pending_obl, hclose_fin,
      (fun hab => by rw [hmatch.no_abort_call] at hab; cases hab), hretx_exp, hprobe_exp, hact_open⟩
  · -- Closed/superseded incarnation: directly from `RowsInv.closed_inc_ended`!
    obtain ⟨net, hnet, _, het⟩ := (hR'.1 nm hnm).incOk inc hinc
    obtain ⟨hend, ⟨net0, hnet0, how, hpa, htw, hno, hcc, hab, hre, hao⟩, hrec_ack⟩ :=
      hRows'.closed_inc_ended nm hnm inc hinc hact_owns
    have netEq : net0 = net := Option.some.inj (hnet0.symm.trans hnet)
    subst net0
    obtain ⟨hack_c, hfin_c⟩ := hrec_ack hrec
    exact ⟨net, hnet, het, hack_c, how, hpa, hfin_c, htw, hno, hcc, hab, hre,
      fun _ _ _ => Or.inr (Or.inr hend), hao⟩

/-- Once the native row walk returns no header, these are its quiet and
finished continuations from the actual post-prepare relation. -/
theorem prepare_none_continuations
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, after))
    (kept : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) h)
    (timed : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      OnTime r l es (r.clock l now) (r.clock l now)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
      ((∃ next, m.pull after now = ok (.Nothing, next)) →
        (∀ w : U64, m.LayerInst.wake after = ok w → r.clock l now < w.val →
          ¬ r.Due (l ++ es) (r.clock l now)) ∧
        ∀ w : U64, m.LayerInst.wake after = ok w → w.val = U64.max →
          r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)) := by
  refine ⟨TcpLayerTopTimersQuiet.prepare_none_onTime now rel run kept timed, ?_⟩
  rintro ⟨next, pull⟩
  exact ⟨fun _ _ _ => TcpLayerTopTimersQuiet.prepare_none_not_due (cookieKey := cookieKey) (deviceMtu := deviceMtu) l es now,
    fun w wake far recovers => prepare_none_finished_of_rel mem now w rel run kept pull wake far recovers⟩

#print axioms prepare_none_continuations

#print axioms prepare_none_finished_of_rel
end Main
end TcpLayerTopTimersFinished
