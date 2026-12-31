import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpCalls.SackedSkip
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimOrAbort
import TcpLayer.Lemmas.Recoverable.AbortSeg
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.EndpointTraceUntimedAndNoPendingSnocAbortRst
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Host.ReadsFinish
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # TcpLayerTopRecoverable: finishing one live record -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

section FinishRecords
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

variable {settled : Nat → Nat → Prop}

/-- `c'` is the connection log `c` once it is finished: it goes on from `c` with no text sent and has ended, and an end
it adds opens no LISTEN. -/
def Finishes (c c' : Inc Msg) : Prop :=
  ended c'.proto = true ∧
    (∃ more, c' = { c with own := c.own ++ more } ∧ (entries more).any Entry.sendsText = false) ∧
    (c' = c ∨ nextStart c'.toConn ≠ .listen)

theorem Finishes.of_closed {c c' : Inc Msg} {p : List Event} {t : Nat} {cause : CloseCause}
    (proto : c'.proto = p ++ [.closed t cause])
    (own : cause = .finished ∨ cause = .timeWaitDone ∨ cause = .abort) (more : List (Ev Msg))
    (goes_on : c' = { c with own := c.own ++ more })
    (quiet : (entries more).any Entry.sendsText = false := by rfl) : Finishes c c' := by
  refine ⟨by rw [proto]; exact ended_snoc_closed _ _ _, ⟨more, goes_on, quiet⟩, .inr ?_⟩
  have last : c'.toConn.proto.getLast? = some (.closed t cause) := by
    show c'.proto.getLast? = _
    rw [proto]
    simp
  unfold nextStart
  rw [last]
  rcases own with rfl | rfl | rfl <;> nofun

/-- **Single-record finisher:** given a host-calls log `l` with `owedState = empty`,
`pendingReports = []`, `NonDecreasing l`, `HostReads (toHostLog l) cs`, and a live last
incarnation `c` of record `nm` (`cs nm = pre ++ [c]`) with `ended = false`,
`awaitingRstClose = false`, `pendingAbort = false`, `no_owed_rst`, `no_pending_obl`,
`no_abort_call`, `AckDeadlinesOkCalls`, and no missed `needsAck` deadline by `t`,
appends a pure `Own` extension `ext` at time `t` that finishes `c` (`IncFinishedCalls`
+ `AckDeadlinesOkCalls`), preserves `HostReads` / `owedState` / `pendingReports` /
`NonDecreasing`, and leaves every other record `n ≠ nm` and every earlier incarnation
in `pre` untouched! -/
theorem finish_one_live_record {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (how : owedState l = some OwedState.empty)
    (hpr : pendingReports l = some [])
    (hnd : NonDecreasing l)
    {t : Nat}
    (ht_l : (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).latest l ≤ t)
    (ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    {nm : Nat} (hnm : nm ∈ names (toHostLog l))
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    (hne : ended c.proto = false)
    (hnrst : awaitingRstClose c.proto = false)
    (hnpa : pendingAbort c.agreed c.proto = false)
    (hno_rst : ∀ o, Reply.rst o ∉ owedReplies c.agreed c.proto)
    (hno_obl : NoPendingEndpointObligations cfg c.agreed (entries c.log) c.start.isReopened (cookie := c.own.any Ev.isRebuilt))
    (hno_abort : (entries c.log).any Entry.abortCall = false)
    (hack : AckDeadlinesOkCalls l nm c.agreed c.proto)
    (hno_missed : ∀ i r, c.proto[i]? = some (.received r) → needsAck c.agreed (c.proto.take i) r = true →
      (∃ k tx, i < k ∧ c.proto[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) ∧
        acksRx c.agreed (c.proto.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) :
    ∃ (ext : List (CallsEv Msg)) (c' : Inc Msg),
      (∀ e ∈ ext, (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).Own e ∧ e.time = some t) ∧
      HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ ext))
        (fun n => if n = nm then pre ++ [c'] else cs n) cookies ∧
      owedState (l ++ ext) = some OwedState.empty ∧
      pendingReports (l ++ ext) = some [] ∧
      NonDecreasing (l ++ ext) ∧
      (∀ e ∈ toHostLog (l ++ ext), ∀ ta, e.time = some ta → ta ≤ t) ∧
      (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).latest (l ++ ext) ≤ t ∧
      (∀ n, n ∈ names (toHostLog (l ++ ext)) ↔ n ∈ names (toHostLog l)) ∧
      AckDeadlinesOkCalls (l ++ ext) nm c'.agreed c'.proto ∧
      IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg (l ++ ext) nm c'
        (hostStaleOffer (toHostLog (l ++ ext)) (fun n => if n = nm then pre ++ [c'] else cs n) nm c')
        (hostHandedOff (toHostLog (l ++ ext)) (fun n => if n = nm then pre ++ [c'] else cs n) nm c') ∧
      TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ ext)) ∧ Finishes c c' := by
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net, hnet, hown_ok, htr⟩ := hRec.incOk c (by simp)
  have ht_tr : ∀ x ∈ entries c.log, x.time ≤ t :=
    entries_time_le_of_hostReads hR ht_h hnm c (by rw [hcs]; simp)
  -- Helper: prove the common `owedState`, `pendingReports`, `NonDecreasing`, `latest`, `ht_h'`, `names`
  -- facts for `l ++ ext` once we have `HostReads` and `ext` all at time `t`!
  have hlatest_app : ∀ (ext : List (CallsEv Msg)), (∀ e ∈ ext, e.time = some t) →
      (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).latest (l ++ ext) ≤ t := by
    intro ext hext
    have hgo : ∀ (xs : List (CallsEv Msg)),
        (∀ e ∈ xs, ∀ ta, e.time = some ta → ta ≤ t) →
        (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).latest xs ≤ t := by
      intro xs
      induction xs with
      | nil => intro _; exact Nat.zero_le _
      | cons a r ih =>
        intro hall
        simp only [Rfc.latest, HostCalls.form]
        have hr := ih (fun e he => hall e (List.mem_cons_of_mem _ he))
        cases ha : a.time with
        | none => exact Nat.max_le.mpr ⟨Nat.zero_le _, hr⟩
        | some ta => exact Nat.max_le.mpr ⟨hall a List.mem_cons_self ta ha, hr⟩
    apply hgo (l ++ ext)
    intro e he ta hta
    rcases List.mem_append.mp he with h1 | h2
    · exact Nat.le_trans (latest_ge_of_mem (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
        (cfg := cfg) h1 hta) ht_l
    · rw [hext e h2] at hta; cases hta; exact Nat.le_refl _
  -- Helper for `IncFinishedCalls` on any ended `c'`!
  have hmk_fin : ∀ (l' : List (CallsEv Msg)) (c' : Inc Msg),
      HostReads cfgOf secret tolPpm cfg (toHostLog l') (fun n => if n = nm then pre ++ [c'] else cs n) cookies →
      nm ∈ names (toHostLog l') →
      AckDeadlinesOkCalls l' nm c'.agreed c'.proto →
      FinishedAckOkCalls l' nm c'.agreed c'.proto →
      NoPendingEndpointObligations cfg c'.agreed (entries c'.log) c'.start.isReopened
        (c'.own.any Ev.isRebuilt) →
      (∃ t0 cl0, c'.proto = c.proto ++ [.closed t0 cl0] ∨
        ∃ tx0, c'.proto = c.proto ++ [.sent tx0, .closed t0 cl0]) →
      IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg l' nm c'
        (hostStaleOffer (toHostLog l') (fun n => if n = nm then pre ++ [c'] else cs n) nm c')
        (hostHandedOff (toHostLog l') (fun n => if n = nm then pre ++ [c'] else cs n) nm c') := by
    intro l' c' reads named hack' hfinAck' hno' hshape_p
    obtain ⟨net', hnet', _, htr'⟩ := (reads.1 nm named).incOk c' (by simp)
    have hend' : ended c'.proto = true := by
      rcases hshape_p with ⟨t0, cl0, h1 | ⟨tx0, h2⟩⟩
      · rw [h1]; exact ended_snoc_closed _ _ _
      · rw [h2, show c.proto ++ [.sent tx0, .closed t0 cl0] = (c.proto ++ [.sent tx0]) ++ [.closed t0 cl0] by simp]
        exact ended_snoc_closed _ _ _
    have how' : owedReplies c'.agreed c'.proto = [] := by
      rcases hshape_p with ⟨t0, cl0, h1 | ⟨tx0, h2⟩⟩
      · rw [h1]; exact owedReplies_snoc_closed _ _ _ _
      · rw [h2, show c.proto ++ [.sent tx0, .closed t0 cl0] = (c.proto ++ [.sent tx0]) ++ [.closed t0 cl0] by simp]
        exact owedReplies_snoc_closed _ _ _ _
    have hpab' : pendingAbort c'.agreed c'.proto = false := by
      rcases hshape_p with ⟨t0, cl0, h1 | ⟨tx0, h2⟩⟩
      · rw [h1]; exact pendingAbort_snoc_closed _ _ _ _
      · rw [h2, show c.proto ++ [.sent tx0, .closed t0 cl0] = (c.proto ++ [.sent tx0]) ++ [.closed t0 cl0] by simp]
        exact pendingAbort_snoc_closed _ _ _ _
    exact ⟨net', hnet', htr', hack', how', hpab', hfinAck', fun _ => hend', hno',
      fun _ => Or.inr hend', fun _ => hend', fun _ _ _ _ _ => Or.inr (Or.inr hend'),
      fun _ _ _ => Or.inr (Or.inr hend'), fun _ _ _ _ _ _ _ => Or.inr hend'⟩
  -- Helper for Cases 1 & 2 (`cause = .finished` or `cause = .timeWaitDone`)!
  have hcase_normal : ∀ (cause : CloseCause), (cause = .finished ∨ cause = .timeWaitDone) →
      (lastAck c.agreed c.proto = true → ourFinAcked c.agreed c.proto = true → cause = .finished) →
      (timeWait c.agreed c.proto = true → twAnchor c.agreed c.proto + 2 * mslMs ≤ t → cause = .timeWaitDone) →
      CloseOk c.agreed c.proto t cause →
      ∃ (ext : List (CallsEv Msg)) (c' : Inc Msg),
        (∀ e ∈ ext, (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).Own e ∧ e.time = some t) ∧
        HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ ext))
          (fun n => if n = nm then pre ++ [c'] else cs n) cookies ∧
        owedState (l ++ ext) = some OwedState.empty ∧
        pendingReports (l ++ ext) = some [] ∧
        NonDecreasing (l ++ ext) ∧
        (∀ e ∈ toHostLog (l ++ ext), ∀ ta, e.time = some ta → ta ≤ t) ∧
        (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).latest (l ++ ext) ≤ t ∧
        (∀ n, n ∈ names (toHostLog (l ++ ext)) ↔ n ∈ names (toHostLog l)) ∧
        AckDeadlinesOkCalls (l ++ ext) nm c'.agreed c'.proto ∧
        IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg (l ++ ext) nm c'
        (hostStaleOffer (toHostLog (l ++ ext)) (fun n => if n = nm then pre ++ [c'] else cs n) nm c')
        (hostHandedOff (toHostLog (l ++ ext)) (fun n => if n = nm then pre ++ [c'] else cs n) nm c') ∧
      TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ ext)) ∧ Finishes c c' := by
    intro cause hc hla htw hclose_ok
    let ext : List (CallsEv Msg) :=
      [.host (.conn nm (closeTag t cause)), .queueReport nm t .closedNormally, .pullReport t nm .closedNormally]
    let c1 := extendLast c (closeEv t cause)
    let c2 := extendLast c1 (.entry (.report t .closedNormally))
    have hval1 : ValidTraceUntimed (ownConfig cfgOf nm) secret net tolPpm c.agreed (c.proto ++ [.closed t cause]) :=
      validTraceUntimed_snoc_closed net c.agreed c.proto t cause htr.2.2.2.2.1
        (entry_time_le_of_proj ht_tr) hne hnrst (fun h => absurd h (by simp [hnpa])) hla htw hclose_ok
    have hent1 : entries c1.log = entries c.log ++ [.wire (.closed t cause)] := by
      unfold Conn.log c1 extendLast closeEv; simp [← List.append_assoc, entries_append, entries]
    have hproto1 : c1.proto = c.proto ++ [.closed t cause] := proto_extend c t cause
    have htr1 : EndpointTraceUntimed (ownConfig cfgOf nm) secret net tolPpm cfg c1.agreed (entries c1.log) c1.start.isReopened
        (hostStaleOffer (toHostLog l) cs nm c) (hostHandedOff (toHostLog l) cs nm c)
        (c.own.any Ev.isRebuilt) := by
      rw [hent1]
      exact endpointTraceUntimed_snoc_closed_normal net c.agreed (entries c.log) c.start.isReopened
        t cause (hc.elim Or.inl (Or.inr ∘ Or.inl))
        htr hno_obl hno_abort ht_tr (by rw [proj_snoc_closed]; exact hval1)
    have oldRead : c1.Ok (ownConfig cfgOf nm) secret tolPpm cfg
        (hostStaleOffer (toHostLog l) cs nm c) (hostHandedOff (toHostLog l) cs nm c) := by
      refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
      · simp only [c1, extendLast, List.mem_append, List.mem_singleton] at hev
        rcases hev with h1 | rfl; exact hown_ok ev h1; trivial
      · exact htr1.cookie_eq (by simp [c1, extendLast, closeEv, List.any_append, Ev.isRebuilt])
    have hre1 : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [c1]) := by
      apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
      · rw [hproto1]; exact hval1
      · rw [hproto1, sndState_snoc_closed]
      · intro z hz; rw [hproto1] at hz; simp at hz
      · intro t0 ht0; rw [hproto1] at ht0; rcases hc with rfl | rfl <;> simp at ht0
      · intro r hr last hlast ev hev
        simp only [closeEv, proj_entries_closed, List.mem_singleton] at hev; subst hev
        exact Uniq.proto_event_time_le hR ht_h hnm (by rw [hcs]; exact List.mem_append_left _ hr)
          (List.mem_of_getLast? hlast)
    have ordinary : cause ≠ .handOff := by rcases hc with rfl | rfl <;> decide
    have notHandoff : ∀ u, (closeTag (Message := Msg) t cause).ev ≠ .entry (.wire (.closed u .handOff)) :=
      fun _ same => by cases same; exact ordinary rfl
    have hok1 := incOk_snoc_no_receive hR hnm hcs (closeTag t cause)
      (by simp [closeTag, closeEv, entries]) complete oldRead
    have complete1 := TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne
      (nm := nm) complete notHandoff
    have hR1 : HostReads cfgOf secret tolPpm cfg (toHostLog l ++ [HostEv.conn nm (closeTag t cause)])
        (csSnoc cs nm pre c (closeEv t cause)) cookies :=
      hostReads_close hR hnm hcs (by rcases hc with rfl | rfl <;> decide)
        (by intro passive; rcases hc with rfl | rfl <;> simp) ht_h complete ordinary hok1 hre1
    have ht_h1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nm (closeTag t cause)], ∀ ta, e.time = some ta → ta ≤ t := by
      intro e he ta hta
      rcases List.mem_append.mp he with h1 | h2
      · exact ht_h e h1 ta hta
      · simp only [List.mem_singleton] at h2; subst h2
        simp [HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time] at hta; omega
    have hnm1 : nm ∈ names (toHostLog l ++ [HostEv.conn nm (closeTag t cause)]) := by
      rw [names_append]; exact List.mem_append_left _ hnm
    have hcs1 : csSnoc cs nm pre c (closeEv t cause) nm = pre ++ [c1] := by
      unfold csSnoc; simp [c1]
    have ⟨hR2, hno2⟩ := hostReads_snoc_report_closedNormally hR1 hnm1 (hc.elim Or.inl (Or.inr ∘ Or.inl)) hcs1 ht_h1 hno_obl ht_tr complete1
    have hhost_ext : toHostLog (l ++ ext) =
        (toHostLog l ++ [HostEv.conn nm (closeTag t cause)]) ++
          [HostEv.conn nm (reportTag t .closedNormally)] := by
      rw [toHostLog_append]
      simp [ext, toHostLog, reportTag, List.append_assoc]
    have hcs2_eq : csSnoc (csSnoc cs nm pre c (closeEv t cause)) nm pre c1 (.entry (.report t .closedNormally)) =
        fun n => if n = nm then pre ++ [c2] else cs n := by
      funext n; unfold csSnoc; by_cases hn : n = nm <;> simp [hn, c2]
    have hproto2 : c2.proto = c.proto ++ [.closed t cause] := by
      unfold Conn.proto Conn.log c2 c1 extendLast closeEv
      simp [← List.append_assoc, entries_append, entries, proj, List.filterMap_append, Entry.event?]
    have ⟨hack1, hfinAck1⟩ := ackDeadlinesOkCalls_and_finishedAck_snoc_closed (cause := cause) hack hno_missed
    have hR2' : HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ ext))
        (fun n => if n = nm then pre ++ [c2] else cs n) cookies := by
      rw [hhost_ext, ← hcs2_eq]; exact hR2
    refine ⟨ext, c2, ?_, hR2', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, closeTag, closeEv, TcpProtoSpec.Ev.below],
          by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, closeTag, closeEv, TcpProtoSpec.Ev.above]⟩,
          by simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]⟩
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
    · unfold owedState at how ⊢; rw [owedFrom_append, how]; simp [ext, owedFrom, HostCalls.owedStep, noDeferredReply, Option.bind_some]
    · unfold pendingReports at hpr ⊢
      rw [pendingReportsFrom_append, hpr]
      simp [ext, pendingReportsFrom, reportsStep, upsertReport, upsertReport.go, removeReport, Option.bind_some, beq_self_eq_true]
    · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
        hnd ht_l (fun e he => by
          simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]
          · rfl
          · rfl)
    · intro e he ta hta
      rw [hhost_ext] at he
      rcases List.mem_append.mp he with h1 | h2
      · exact ht_h1 e h1 ta hta
      · simp only [List.mem_singleton] at h2; subst h2
        simp [HostEv.time, reportTag, TcpProtoSpec.Ev.time, Entry.time] at hta; omega
    · exact hlatest_app ext (fun e he => by
        simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]
        · rfl
        · rfl)
    · intro n
      rw [hhost_ext, names_append, names_append]
      simp only [List.mem_append, names, List.mem_singleton]
      exact ⟨fun h => by rcases h with (h | rfl) | rfl; exact h; exact hnm; exact hnm,
        fun h => Or.inl (Or.inl h)⟩
    · rw [hproto2]; exact ackDeadlinesOkCalls_append_right hack1
    · constructor
      · exact hmk_fin (l ++ ext) c2 hR2'
          (by rw [hhost_ext, names_append, names_append]; exact List.mem_append_left _ (List.mem_append_left _ hnm))
          (by rw [hproto2]; exact ackDeadlinesOkCalls_append_right hack1)
          (by rw [hproto2]; exact finishedAckOkCalls_append_right hfinAck1) hno2 ⟨t, cause, Or.inl hproto2⟩
      · rw [hhost_ext]
        exact ⟨TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne complete1 (fun _ same => nomatch same),
          .of_closed hproto2 (hc.imp_right .inl) [closeEv t cause, .entry (.report t .closedNormally)]
            (by simp [c2, c1, extendLast])⟩
  -- Now split into the 4 exhaustive cases!
  by_cases hla : lastAck c.agreed c.proto = true ∧ ourFinAcked c.agreed c.proto = true
  · exact hcase_normal .finished (Or.inl rfl) (fun _ _ => rfl)
      (fun htw _ => by
        unfold lastAck at hla; unfold timeWait at htw
        cases h : activeClose c.agreed c.proto <;> simp [h] at hla htw)
      hla
  · by_cases htw : timeWait c.agreed c.proto = true ∧ twAnchor c.agreed c.proto + 2 * mslMs ≤ t
    · exact hcase_normal .timeWaitDone (Or.inr rfl)
        (fun h1 h2 => False.elim (hla ⟨h1, h2⟩)) (fun _ _ => rfl) htw
    · by_cases hab : abortMayRst c.agreed c.proto = true
      · -- Case 4: `abortMayRst = true` -> `[reclaimed t, sent abortTx abortMore, closed t .abort]`!
        have ⟨hR1, hno1⟩ := hostReads_snoc_reclaimed hR hnm hcs ht_h hne hno_obl complete
        have complete1 : TcpLayerTopFrameToListen.HandOffsComplete
            (toHostLog l ++ [.conn nm (reclaimTag t)]) :=
          TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne complete (fun _ same => nomatch same)
        set c1 := extendLast c (.entry (.reclaimed t))
        have hcs1 : csSnoc cs nm pre c (.entry (.reclaimed t)) nm = pre ++ [c1] := by
          unfold csSnoc; simp [c1]
        have hnm1 : nm ∈ names (toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) := by
          rw [names_append]; exact List.mem_append_left _ hnm
        have ht_h1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nm (reclaimTag t)], ∀ ta, e.time = some ta → ta ≤ t := by
          intro e he ta hta
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, reclaimTag, Ev.time, Entry.time] at hta; omega
        have hent1 : entries c1.log = entries c.log ++ [.reclaimed t] := by
          unfold Conn.log c1 extendLast; simp [← List.append_assoc, entries_append, entries]
        have hproto1 : c1.proto = c.proto := by
          unfold Conn.proto; rw [hent1, proj_snoc_reclaimed]
        set tx := abortTx net c1.pair (emptySeq c1.agreed c1.proto) t
        set m := abortMore cfg (entries c1.log) c1.pair
        have ⟨hR2, hno2⟩ := hostReads_snoc_abortRst hR1 hnm1 hcs1 hnet ht_h1
          (by rw [hproto1]; exact hne) (by rw [hproto1]; exact hnrst)
          (by rw [hproto1]; exact hnpa) (by rw [hproto1]; exact hab) hno1
          (entries c.log).length (by rw [hent1]; simp) (by rw [hent1]; simp)
          (fun i t0 ie hgt hi => by
            have := (List.getElem?_eq_some_iff.mp hi).1; rw [hent1] at this; simp at this; omega) complete1
        have complete2 : TcpLayerTopFrameToListen.HandOffsComplete
            ((toHostLog l ++ [.conn nm (reclaimTag t)]) ++ [.conn nm (sentTag c1.pair tx m)]) :=
          TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne complete1 (fun _ same => nomatch same)
        set c2 := extendLast c1 (.entry (.sent tx m))
        set c3 := extendLast c2 (closeEv t .abort)
        have hcs2 : csSnoc (csSnoc cs nm pre c (.entry (.reclaimed t))) nm pre c1 (.entry (.sent tx m)) nm =
            pre ++ [c2] := by
          unfold csSnoc; simp [c2]
        have hnm2 : nm ∈ names ((toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) ++
            [HostEv.conn nm (sentTag c1.pair tx m)]) := by
          rw [names_append]; exact List.mem_append_left _ hnm1
        have ht_h2 : ∀ e ∈ (toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) ++
            [HostEv.conn nm (sentTag c1.pair tx m)], ∀ ta, e.time = some ta → ta ≤ t := by
          intro e he ta hta
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h1 e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, sentTag, TcpProtoSpec.Ev.time, Entry.time, tx, abortTx] at hta; omega
        have hent2 : entries c2.log = entries c.log ++ [.reclaimed t] ++ [.sent tx m] := by
          unfold Conn.log c2 extendLast
          rw [← List.append_assoc, entries_append]
          show entries c1.log ++ entries [.entry (.sent tx m)] = _
          rw [hent1]; rfl
        have hproto2 : c2.proto = c.proto ++ [.sent tx] := by
          unfold Conn.proto; rw [hent2]
          simp [proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Entry.event?]
        have hRec2 := hR2.1 nm hnm2
        rw [hcs2] at hRec2
        obtain ⟨net2, hnet2, hown2, htr2⟩ := hRec2.incOk c2 (by simp)
        have hnet2_eq : net2 = net := Option.some.inj (hnet2.symm.trans hnet)
        subst net2
        have ht_tr2 : ∀ x ∈ entries c2.log, x.time ≤ t :=
          entries_time_le_of_hostReads hR2 ht_h2 hnm2 c2 (by rw [hcs2]; simp)
        have hval3 : ValidTraceUntimed (ownConfig cfgOf nm) secret net tolPpm c2.agreed (c2.proto ++ [.closed t .abort]) :=
          validTraceUntimed_snoc_closed net c2.agreed c2.proto t .abort htr2.2.2.2.2.1
            (entry_time_le_of_proj ht_tr2)
            (by rw [hproto2]; exact abortTx_ended net c.pair c.proto _ t hnrst hne)
            (by rw [hproto2]; exact abortTx_awaitingRstClose net c.pair c.proto _ t)
            (fun _ => rfl)
            (fun h1 h2 => by
              rw [hproto2, abortTx_lastAck, show c2.agreed = c.agreed from rfl] at h1
              unfold abortMayRst at hab; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
              rw [hab.1.2] at h1; cases h1)
            (fun h1 _ => by
              rw [hproto2, abortTx_timeWait, show c2.agreed = c.agreed from rfl] at h1
              unfold abortMayRst at hab; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
              rw [hab.2] at h1; cases h1)
            (fun _ => by rw [hproto2]; exact abortTx_pendingAbort net c.pair c.agreed c.proto _ t hno_rst)
        have hstep3 := endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort (ownConfig cfgOf nm) secret net tolPpm cfg
          c2.agreed (entries c2.log) c2.start.isReopened t (.wire (.closed t .abort)) (Or.inr rfl)
          htr2 hno2 ht_tr2 (by rw [proj_snoc_closed]; exact hval3)
          (fun _ => ⟨(entries c.log).length, by rw [hent2]; simp, by rw [hent2]; simp,
            fun i t0 ie hgt hi => by
              rw [hent2] at hi
              have hlt : i < (entries c.log).length + 2 := by
                have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
              have hieq : i = (entries c.log).length + 1 := by omega
              subst hieq
              simp [List.append_assoc] at hi⟩)
        have hent3 : entries c3.log = entries c2.log ++ [.wire (.closed t .abort)] := by
          unfold Conn.log c3 extendLast closeEv; simp [← List.append_assoc, entries_append, entries]
        have hproto3 : c3.proto = c2.proto ++ [.closed t .abort] := proto_extend c2 t .abort
        have oldRead : c3.Ok (ownConfig cfgOf nm) secret tolPpm cfg
            (hostStaleOffer ((toHostLog l ++ [.conn nm (reclaimTag t)]) ++ [.conn nm (sentTag c1.pair tx m)]) (csSnoc (csSnoc cs nm pre c (.entry (.reclaimed t))) nm pre c1 (.entry (.sent tx m))) nm c2)
            (hostHandedOff ((toHostLog l ++ [.conn nm (reclaimTag t)]) ++ [.conn nm (sentTag c1.pair tx m)]) (csSnoc (csSnoc cs nm pre c (.entry (.reclaimed t))) nm pre c1 (.entry (.sent tx m))) nm c2) := by
          refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
          · simp only [c3, extendLast, List.mem_append, List.mem_singleton] at hev
            rcases hev with h1 | rfl; exact hown2 ev h1; trivial
          · rw [hent3]; exact hstep3.1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry c2.own _).symm
        have hre3 : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [c3]) := by
          apply incReopens_extendLast (show network c2.pair = some net from hnet) hRec2.2.1 hRec2.2.2.1 hRec2.2.2.2.1
          · rw [hproto3]; exact hval3
          · rw [hproto3, sndState_snoc_closed]
          · intro z hz; rw [hproto3] at hz; simp at hz
          · intro t0 ht0; rw [hproto3] at ht0; simp at ht0
          · intro r hr last hlast ev hev
            simp only [closeEv, proj_entries_closed, List.mem_singleton] at hev; subst hev
            exact Uniq.proto_event_time_le hR2 ht_h2 hnm2 (by rw [hcs2]; exact List.mem_append_left _ hr)
              (List.mem_of_getLast? hlast)
        have ordinary : ∀ u, (closeTag (Message := Msg) t .abort).ev ≠
            .entry (.wire (.closed u .handOff)) := fun _ same => nomatch same
        have hok3 := incOk_snoc_no_receive hR2 hnm2 hcs2 (closeTag t .abort)
          (by simp [closeTag, closeEv, entries]) complete2 oldRead
        have hR3 := hostReads_close hR2 hnm2 hcs2 (by decide) (by simp) ht_h2
          complete2 (by decide) hok3 hre3
        let ext : List (CallsEv Msg) :=
          [.host (.conn nm (reclaimTag t)), .host (.conn nm (sentTag c1.pair tx m)),
           .host (.conn nm (closeTag t .abort))]
        have hhost_ext : toHostLog (l ++ ext) =
            ((toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) ++
              [HostEv.conn nm (sentTag c1.pair tx m)]) ++ [HostEv.conn nm (closeTag t .abort)] := by
          rw [toHostLog_append]; simp [ext, toHostLog, List.append_assoc]
        have hcs3_eq : csSnoc (csSnoc (csSnoc cs nm pre c (.entry (.reclaimed t))) nm pre c1 (.entry (.sent tx m)))
            nm pre c2 (closeEv t .abort) = fun n => if n = nm then pre ++ [c3] else cs n := by
          funext n; unfold csSnoc; by_cases hn : n = nm <;> simp [hn, c3]
        have ⟨hack2, hnm2_ok⟩ := ackDeadlinesOkCalls_and_no_missed_snoc_abortTx
          (net := net) (pair := c.pair) (seqNo := emptySeq c.agreed c.proto) hack hno_missed
        have ⟨hack3, hfinAck3⟩ := ackDeadlinesOkCalls_and_finishedAck_snoc_closed (cause := .abort) hack2 hnm2_ok
        have htx_eq : tx = abortTx net c.pair (emptySeq c.agreed c.proto) t := by
          simp only [tx, hproto1]; rfl
        have hproto3' : c3.proto = c.proto ++ [.sent tx, .closed t .abort] := by
          rw [hproto3, hproto2, List.append_assoc]; rfl
        have hproto3_eq : c3.proto = (c.proto ++ [.sent tx]) ++ [.closed t .abort] := by
          rw [hproto3, hproto2]
        refine ⟨ext, c3, ?_, by rw [hhost_ext, ← hcs3_eq]; exact hR3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, reclaimTag, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, reclaimTag, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]⟩
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, sentTag, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, sentTag, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, sentTag, TcpProtoSpec.Ev.time, Entry.time, tx, abortTx]⟩
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, closeTag, closeEv, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, closeTag, closeEv, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]⟩
        · unfold owedState at how ⊢; rw [owedFrom_append, how]; simp [ext, owedFrom, HostCalls.owedStep, noDeferredReply, Option.bind_some]
        · unfold pendingReports at hpr ⊢; rw [pendingReportsFrom_append, hpr]; simp [ext, pendingReportsFrom, reportsStep, Option.bind_some]
        · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
            hnd ht_l (fun e he => by
              simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl
              · simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]
              · simp [CallsEv.time, HostEv.time, sentTag, TcpProtoSpec.Ev.time, Entry.time, tx, abortTx]
              · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time])
        · intro e he ta hta
          rw [hhost_ext] at he
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h2 e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time] at hta; omega
        · exact hlatest_app ext (fun e he => by
            simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl
            · simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]
            · simp [CallsEv.time, HostEv.time, sentTag, TcpProtoSpec.Ev.time, Entry.time, tx, abortTx]
            · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time])
        · intro n
          rw [hhost_ext, names_append, names_append, names_append]
          simp only [List.mem_append, names, List.mem_singleton]
          exact ⟨fun h => by rcases h with ((h | rfl) | rfl) | rfl; exact h; exact hnm; exact hnm; exact hnm,
            fun h => Or.inl (Or.inl (Or.inl h))⟩
        · rw [hproto3_eq, htx_eq]; exact ackDeadlinesOkCalls_append_right hack3
        · constructor
          · exact hmk_fin (l ++ ext) c3 (by rw [hhost_ext, ← hcs3_eq]; exact hR3)
              (by rw [hhost_ext, names_append]; exact List.mem_append_left _ hnm2)
              (by rw [hproto3_eq, htx_eq]; exact ackDeadlinesOkCalls_append_right hack3)
              (by rw [hproto3_eq, htx_eq]; exact finishedAckOkCalls_append_right hfinAck3)
              (by rw [hent3]; exact_flag hstep3.2) ⟨t, .abort, Or.inr ⟨tx, hproto3'⟩⟩
          · rw [hhost_ext]
            exact ⟨TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne complete2 ordinary,
              .of_closed hproto3 (.inr (.inr rfl)) [.entry (.reclaimed t), .entry (.sent tx m), closeEv t .abort]
                (by simp [c3, c2, c1, extendLast])⟩
      · -- Case 3: `abortMayRst = false` -> `[reclaimed t, closed t .abort]`!
        have hno_ab : abortMayRst c.agreed c.proto = false := Bool.eq_false_iff.mpr hab
        have ⟨hR1, hno1⟩ := hostReads_snoc_reclaimed hR hnm hcs ht_h hne hno_obl complete
        have complete1 : TcpLayerTopFrameToListen.HandOffsComplete
            (toHostLog l ++ [.conn nm (reclaimTag t)]) :=
          TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne complete (fun _ same => nomatch same)
        set c1 := extendLast c (.entry (.reclaimed t))
        set c2 := extendLast c1 (closeEv t .abort)
        have hcs1 : csSnoc cs nm pre c (.entry (.reclaimed t)) nm = pre ++ [c1] := by
          unfold csSnoc; simp [c1]
        have hnm1 : nm ∈ names (toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) := by
          rw [names_append]; exact List.mem_append_left _ hnm
        have ht_h1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nm (reclaimTag t)], ∀ ta, e.time = some ta → ta ≤ t := by
          intro e he ta hta
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, reclaimTag, Ev.time, Entry.time] at hta; omega
        have hent1 : entries c1.log = entries c.log ++ [.reclaimed t] := by
          unfold Conn.log c1 extendLast; simp [← List.append_assoc, entries_append, entries]
        have hproto1 : c1.proto = c.proto := by
          unfold Conn.proto; rw [hent1, proj_snoc_reclaimed]
        have hRec1 := hR1.1 nm hnm1
        rw [hcs1] at hRec1
        obtain ⟨net1, hnet1, hown1, htr1⟩ := hRec1.incOk c1 (by simp)
        have hnet1_eq : net1 = net := Option.some.inj (hnet1.symm.trans hnet)
        subst net1
        have ht_tr1 : ∀ x ∈ entries c1.log, x.time ≤ t :=
          entries_time_le_of_hostReads hR1 ht_h1 hnm1 c1 (by rw [hcs1]; simp)
        have hval2 : ValidTraceUntimed (ownConfig cfgOf nm) secret net tolPpm c1.agreed (c1.proto ++ [.closed t .abort]) :=
          validTraceUntimed_snoc_closed net c1.agreed c1.proto t .abort htr1.2.2.2.2.1
            (entry_time_le_of_proj ht_tr1) (by rw [hproto1]; exact hne)
            (by rw [hproto1]; exact hnrst) (fun _ => rfl)
            (fun h1 h2 => False.elim (hla ⟨by rwa [hproto1] at h1, by rwa [hproto1] at h2⟩))
            (fun h1 h2 => False.elim (htw ⟨by rwa [hproto1] at h1, by rwa [hproto1] at h2⟩))
            (fun h => by rw [hproto1, show c1.agreed = c.agreed from rfl, hno_ab] at h; cases h)
        have hstep2 := endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort (ownConfig cfgOf nm) secret net tolPpm cfg
          c1.agreed (entries c1.log) c1.start.isReopened t (.wire (.closed t .abort)) (Or.inr rfl)
          htr1 hno1 ht_tr1 (by rw [proj_snoc_closed]; exact hval2)
          (fun _ => ⟨(entries c.log).length, by rw [hent1]; simp, by rw [hent1]; simp,
            fun i t0 ie hgt hi => by
              have := (List.getElem?_eq_some_iff.mp hi).1; rw [hent1] at this; simp at this; omega⟩)
        have hent2 : entries c2.log = entries c1.log ++ [.wire (.closed t .abort)] := by
          unfold Conn.log c2 extendLast closeEv; simp [← List.append_assoc, entries_append, entries]
        have hproto2 : c2.proto = c.proto ++ [.closed t .abort] := by
          rw [proto_extend c1 t .abort, hproto1]
        have oldRead : c2.Ok (ownConfig cfgOf nm) secret tolPpm cfg
            (hostStaleOffer (toHostLog l ++ [.conn nm (reclaimTag t)]) (csSnoc cs nm pre c (.entry (.reclaimed t))) nm c1)
            (hostHandedOff (toHostLog l ++ [.conn nm (reclaimTag t)]) (csSnoc cs nm pre c (.entry (.reclaimed t))) nm c1) := by
          refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
          · simp only [c2, extendLast, List.mem_append, List.mem_singleton] at hev
            rcases hev with h1 | rfl; exact hown1 ev h1; trivial
          · rw [hent2]; exact hstep2.1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry c1.own _).symm
        have hre2 : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [c2]) := by
          apply incReopens_extendLast (show network c1.pair = some net from hnet) hRec1.2.1 hRec1.2.2.1 hRec1.2.2.2.1
          · rw [hproto2, ← hproto1]; exact hval2
          · rw [hproto2, hproto1, sndState_snoc_closed]
          · intro z hz; rw [hproto2] at hz; simp at hz
          · intro t0 ht0; rw [hproto2] at ht0; simp at ht0
          · intro r hr last hlast ev hev
            simp only [closeEv, proj_entries_closed, List.mem_singleton] at hev; subst hev
            exact Uniq.proto_event_time_le hR1 ht_h1 hnm1 (by rw [hcs1]; exact List.mem_append_left _ hr)
              (List.mem_of_getLast? hlast)
        have ordinary : ∀ u, (closeTag (Message := Msg) t .abort).ev ≠
            .entry (.wire (.closed u .handOff)) := fun _ same => nomatch same
        have hok2 := incOk_snoc_no_receive hR1 hnm1 hcs1 (closeTag t .abort)
          (by simp [closeTag, closeEv, entries]) complete1 oldRead
        have hR2 := hostReads_close hR1 hnm1 hcs1 (by decide) (by simp) ht_h1
          complete1 (by decide) hok2 hre2
        let ext : List (CallsEv Msg) :=
          [.host (.conn nm (reclaimTag t)), .host (.conn nm (closeTag t .abort))]
        have hhost_ext : toHostLog (l ++ ext) =
            (toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) ++ [HostEv.conn nm (closeTag t .abort)] := by
          rw [toHostLog_append]; simp [ext, toHostLog, List.append_assoc]
        have hcs2_eq : csSnoc (csSnoc cs nm pre c (.entry (.reclaimed t))) nm pre c1 (closeEv t .abort) =
            fun n => if n = nm then pre ++ [c2] else cs n := by
          funext n; unfold csSnoc; by_cases hn : n = nm <;> simp [hn, c2]
        have ⟨hack2, hfinAck2⟩ := ackDeadlinesOkCalls_and_finishedAck_snoc_closed (cause := .abort) hack hno_missed
        refine ⟨ext, c2, ?_, by rw [hhost_ext, ← hcs2_eq]; exact hR2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, reclaimTag, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, reclaimTag, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]⟩
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, closeTag, closeEv, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, closeTag, closeEv, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]⟩
        · unfold owedState at how ⊢; rw [owedFrom_append, how]; simp [ext, owedFrom, HostCalls.owedStep, noDeferredReply, Option.bind_some]
        · unfold pendingReports at hpr ⊢; rw [pendingReportsFrom_append, hpr]; simp [ext, pendingReportsFrom, reportsStep, Option.bind_some]
        · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
            hnd ht_l (fun e he => by
              simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]
              · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time])
        · intro e he ta hta
          rw [hhost_ext] at he
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h1 e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time] at hta; omega
        · exact hlatest_app ext (fun e he => by
            simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]
            · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time])
        · intro n
          rw [hhost_ext, names_append, names_append]
          simp only [List.mem_append, names, List.mem_singleton]
          exact ⟨fun h => by rcases h with (h | rfl) | rfl; exact h; exact hnm; exact hnm,
            fun h => Or.inl (Or.inl h)⟩
        · rw [hproto2]; exact ackDeadlinesOkCalls_append_right hack2
        · constructor
          · exact hmk_fin (l ++ ext) c2 (by rw [hhost_ext, ← hcs2_eq]; exact hR2)
              (by rw [hhost_ext, names_append]; exact List.mem_append_left _ hnm1)
              (by rw [hproto2]; exact ackDeadlinesOkCalls_append_right hack2)
              (by rw [hproto2]; exact finishedAckOkCalls_append_right hfinAck2)
              (by rw [hent2]; exact_flag hstep2.2) ⟨t, .abort, Or.inl hproto2⟩
          · rw [hhost_ext]
            exact ⟨TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne complete1 ordinary,
              .of_closed hproto2 (.inr (.inr rfl)) [.entry (.reclaimed t), closeEv t .abort]
                (by simp [c2, c1, extendLast])⟩

end FinishRecords

end TcpLayerTopRecoverable
