import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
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
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimed
import TcpLayer.Lemmas.Recoverable.AbortSeg
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.EndpointTraceUntimedAndNoPendingSnocAbortRst
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # TcpLayerTopRecoverable: HostReads after a reclaimed, abort RST or closed-normally report entry -/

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

/-- Helper: `HostReads` preserved when appending `.reclaimed t` to record `nm`'s last live incarnation. -/
theorem hostReads_snoc_reclaimed {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hne : ended c.proto = false)
    (hno : NoPendingEndpointObligations cfg c.agreed (entries c.log) c.start.isReopened (cookie := c.own.any Ev.isRebuilt))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (reclaimTag t)])
      (csSnoc cs nm pre c (.entry (.reclaimed t))) cookies ∧
    NoPendingEndpointObligations cfg c.agreed
      (entries (extendLast c (.entry (.reclaimed t))).log) c.start.isReopened
        (cookie := (extendLast c (.entry (.reclaimed t))).own.any Ev.isRebuilt) := by
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net, hnet, hown_ok, htr⟩ := hRec.incOk c (by simp)
  have ht_tr : ∀ x ∈ entries c.log, x.time ≤ t :=
    entries_time_le_of_hostReads hR ht hnm c (by rw [hcs]; simp)
  have hstep := endpointTraceUntimed_and_noPending_snoc_reclaimed (ownConfig cfgOf nm) secret net tolPpm cfg
    c.agreed (entries c.log) c.start.isReopened t htr hno ht_tr
  have hent_eq : entries (extendLast c (.entry (.reclaimed t))).log =
      entries c.log ++ [.reclaimed t] := by
    unfold Conn.log extendLast; simp [← List.append_assoc, entries_append, entries]
  have hproto_eq : (extendLast c (.entry (.reclaimed t))).proto = c.proto := by
    unfold Conn.proto; rw [hent_eq, proj_snoc_reclaimed]
  have oldRead : (extendLast c (.entry (.reclaimed t))).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c) := by
    refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
    · simp only [extendLast, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl; exact hown_ok ev h1; trivial
    · rw [hent_eq]; exact hstep.1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry c.own _).symm
  have hre' : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [extendLast c (.entry (.reclaimed t))]) := by
    apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
    · rw [hproto_eq]; exact htr.2.2.2.2.1
    · rw [hproto_eq]
    · intro z hz htl
      rw [hproto_eq] at hz
      have hend : ended c.proto = true := by
        have hne_p : c.proto ≠ [] := by intro h0; rw [h0] at hz; cases hz
        obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c.proto).resolve_left hne_p
        rw [List.concat_eq_append] at hsp
        have : c.proto.getLast? = some last := by rw [hsp]; simp
        rw [hz] at this; cases this
        rw [hsp, Uniq.ended_snoc]; simp [htl]
      rw [hne] at hend; cases hend
    · intro t0 ht0
      rw [hproto_eq] at ht0
      have hend : ended c.proto = true := by
        have hne_p : c.proto ≠ [] := by intro h0; rw [h0] at ht0; cases ht0
        obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c.proto).resolve_left hne_p
        rw [List.concat_eq_append] at hsp
        have : c.proto.getLast? = some last := by rw [hsp]; simp
        rw [ht0] at this; cases this
        rw [hsp, Uniq.ended_snoc]; simp
      rw [hne] at hend; cases hend
    · intro _ _ _ _ ev hev; simp [proj_entries_reclaimed] at hev
  have ordinary : ∀ u, (reclaimTag t).ev ≠ .entry (.wire (.closed u .handOff)) :=
    fun _ same => nomatch same
  have hok' := incOk_snoc_no_receive hR hnm hcs (reclaimTag t)
    (by simp [reclaimTag, entries]) complete oldRead
  have issChange : HandoffIssChange L cs nm c (extendLast c (.entry (.reclaimed t))) :=
    HandoffIssChange.of_eq (congrArg (fun p => (sndState c.agreed p).iss) hproto_eq)
  refine ⟨hostReads_snoc hR hnm hcs (reclaimTag t) ht rfl (tagOk_reclaim _ t) rfl rfl
    (fun _ _ => by simp [EvOk, reclaimTag]) ?_ ?_ complete ordinary issChange hok' hre', ?_⟩
  · intro hend
    dsimp only [reclaimTag] at hend
    rw [show (extendLast c _).toConn.proto = c.proto from hproto_eq, hne] at hend; cases hend
  · intro p hp
    dsimp only [reclaimTag] at hp
    have hk : total pre + c.own.length + 1 = total pre + (extendLast c (.entry (.reclaimed t))).own.length := by
      simp [extendLast]; omega
    have hlast1 := current_last c pre
    have hlast2 := current_last (extendLast c (.entry (.reclaimed t))) pre
    rw [← hk] at hlast2
    unfold stateOf at hp ⊢
    rw [hlast2] at hp; rw [hlast1]
    dsimp only at hp ⊢
    have hpe : proj (entries ((extendLast c (.entry (.reclaimed t))).carried ++
        (extendLast c (.entry (.reclaimed t))).own)) = proj (entries (c.carried ++ c.own)) := hproto_eq
    rw [hpe] at hp
    rw [show ended (proj (entries (c.carried ++ c.own))) = false from hne] at hp ⊢
    by_cases hph : (phase c.agreed (proj (entries (c.carried ++ c.own))) == Phase.start) = true
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (extendLast c (.entry (.reclaimed t))).agreed = c.agreed from rfl, hph] at hp ⊢
      have hlist_eq : listens ((extendLast c (.entry (.reclaimed t))).carried ++
          (extendLast c (.entry (.reclaimed t))).own) = listens (c.carried ++ c.own) := by
        unfold listens extendLast lastCall
        simp [← List.append_assoc, entries_append, entries]
      have hao_eq : activeOpen ((extendLast c (.entry (.reclaimed t))).carried ++
          (extendLast c (.entry (.reclaimed t))).own) = activeOpen (c.carried ++ c.own) := by
        unfold activeOpen extendLast lastCall
        simp [← List.append_assoc, entries_append, entries]
      rw [hlist_eq, hao_eq] at hp
      exact hp
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (extendLast c (.entry (.reclaimed t))).agreed = c.agreed from rfl, hph,
        show (extendLast c (.entry (.reclaimed t))).pair = c.pair from rfl] at hp ⊢
      exact hp
  · rw [hent_eq]; exact hstep.2.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry c.own _).symm

/-- Helper: `HostReads` preserved when appending `.sent (abortTx ...) (abortMore ...)` to record `nm`'s last live incarnation (right after `.reclaimed t`). -/
theorem hostReads_snoc_abortRst {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    {net : Network} (hnet : network c.pair = some net)
    {t : Nat} (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hne : ended c.proto = false) (hnrst : awaitingRstClose c.proto = false)
    (hnpa : pendingAbort c.agreed c.proto = false) (hab : abortMayRst c.agreed c.proto = true)
    (hno : NoPendingEndpointObligations cfg c.agreed (entries c.log) c.start.isReopened (cookie := c.own.any Ev.isRebuilt))
    (j_recl : Nat) (hrecl_lt : j_recl < (entries c.log).length)
    (hrecl_at : (entries c.log)[j_recl]? = some (.reclaimed t))
    (hno_icmp_after : ∀ i t0 ie, j_recl < i → (entries c.log)[i]? ≠ some (.icmp t0 ie))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    let tx := abortTx net c.pair (emptySeq c.agreed c.proto) t
    let m := abortMore cfg (entries c.log) c.pair
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (sentTag c.pair tx m)])
      (csSnoc cs nm pre c (.entry (.sent tx m))) cookies ∧
    NoPendingEndpointObligations cfg c.agreed
      (entries (extendLast c (.entry (.sent tx m))).log) c.start.isReopened
        (cookie := (extendLast c (.entry (.sent tx m))).own.any Ev.isRebuilt) := by
  set tx := abortTx net c.pair (emptySeq c.agreed c.proto) t
  set m := abortMore cfg (entries c.log) c.pair
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net0, hnet0, hown_ok, htr⟩ := hRec.incOk c (by simp)
  have hnet_eq : net0 = net := Option.some.inj (hnet0.symm.trans hnet)
  subst net0
  have ht_tr : ∀ x ∈ entries c.log, x.time ≤ t :=
    entries_time_le_of_hostReads hR ht hnm c (by rw [hcs]; simp)
  have hpl := hostReads_entries_ports_localAddr hR hnm c (by rw [hcs]; simp)
  have hports_proto : (∀ x, Event.sent x ∈ c.proto →
        x.seg.header.srcPort = c.pair.localSocket.port ∧ x.seg.header.dstPort = c.pair.remoteSocket.port) ∧
      (∀ x, Event.received x ∈ c.proto →
        x.seg.header.dstPort = c.pair.localSocket.port ∧ x.seg.header.srcPort = c.pair.remoteSocket.port) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp hx
      cases ent with
      | sent y n =>
        simp only [Entry.event?, Option.some.injEq, Event.sent.injEq] at hev; subst y
        exact ⟨(hpl.1 x n hent).1, (hpl.1 x n hent).2.1⟩
      | wire w =>
        simp only [Entry.event?, Option.some.injEq] at hev; subst hev
        exact False.elim (htr.1 _ hent)
      | user _ u => cases u <;> simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    · obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp hx
      cases ent with
      | received y n =>
        simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hev; subst y
        exact ⟨(hpl.2 x n hent).1, (hpl.2 x n hent).2.1⟩
      | wire w =>
        simp only [Entry.event?, Option.some.injEq] at hev; subst hev
        exact False.elim (htr.1 _ hent)
      | user _ u => cases u <;> simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
  have hval' : ValidTraceUntimed (ownConfig cfgOf nm) secret net tolPpm c.agreed (c.proto ++ [.sent tx]) :=
    validTraceUntimed_snoc_abortTx net c.pair c.agreed c.proto t
      htr.2.2.2.2.1 (entry_time_le_of_proj ht_tr) hne hnrst hnpa hab hports_proto
  have hent_eq : entries (extendLast c (.entry (.sent tx m))).log =
      entries c.log ++ [.sent tx m] := by
    unfold Conn.log extendLast; simp [← List.append_assoc, entries_append, entries]
  have hproto_eq : (extendLast c (.entry (.sent tx m))).proto = c.proto ++ [.sent tx] := by
    unfold Conn.proto; rw [hent_eq]; simp [proj, List.filterMap_append, Entry.event?]
  have hstep := endpointTraceUntimed_and_noPending_snoc_abortRst net c.pair hnet c.agreed
    (entries c.log) c.start.isReopened t j_recl htr hno ht_tr hrecl_lt hrecl_at hno_icmp_after
    (by simp [proj, List.filterMap_append, Entry.event?]; exact hval')
    ⟨fun y n hm => (hpl.1 y n hm).2.2, fun y n hm => (hpl.2 y n hm).2.2⟩
  have oldRead : (extendLast c (.entry (.sent tx m))).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c) := by
    refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
    · simp only [extendLast, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl; exact hown_ok ev h1; trivial
    · rw [hent_eq]; exact hstep.1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry c.own _).symm
  have hre' : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [extendLast c (.entry (.sent tx m))]) := by
    apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
    · rw [hproto_eq]; exact hval'
    · rw [hproto_eq, abortTx_sndState]
    · intro z hz; rw [hproto_eq] at hz; simp at hz
    · intro t0 ht0; rw [hproto_eq] at ht0; simp at ht0
    · intro r hr last hlast ev hev
      simp only [proj_entries_sent, List.mem_singleton] at hev; subst hev
      exact Uniq.proto_event_time_le hR ht hnm (by rw [hcs]; exact List.mem_append_left _ hr)
        (List.mem_of_getLast? hlast)
  have hne' : ended (extendLast c (.entry (.sent tx m))).toConn.proto = false := by
    rw [show (extendLast c _).toConn.proto = c.proto ++ [.sent tx] from hproto_eq]
    exact abortTx_ended net c.pair c.proto _ t hnrst hne
  have ordinary : ∀ u, (sentTag c.pair tx m).ev ≠ .entry (.wire (.closed u .handOff)) :=
    fun _ same => nomatch same
  have hok' := incOk_snoc_no_receive hR hnm hcs (sentTag c.pair tx m)
    (by simp [sentTag, entries]) complete oldRead
  have issChange : HandoffIssChange L cs nm c (extendLast c (.entry (.sent tx m))) :=
    HandoffIssChange.of_eq (by
      change (sndState c.agreed (extendLast c (.entry (.sent tx m))).proto).iss = _
      rw [hproto_eq, abortTx_sndState])
  refine ⟨hostReads_snoc hR hnm hcs (sentTag c.pair tx m) ht rfl
    (tagOk_abortRst net cfg (entries c.log) c.pair _ t) rfl rfl
    (fun _ _ => by simp [EvOk, sentTag]) ?_ ?_ complete ordinary issChange hok' hre', ?_⟩
  · intro hend; dsimp only [sentTag] at hend; rw [hne'] at hend; cases hend
  · intro p hp
    dsimp only [sentTag] at hp
    have hk : total pre + c.own.length + 1 = total pre + (extendLast c (.entry (.sent tx m))).own.length := by
      simp [extendLast]; omega
    have hlast1 := current_last c pre
    have hlast2 := current_last (extendLast c (.entry (.sent tx m))) pre
    rw [← hk] at hlast2
    unfold stateOf at hp ⊢
    rw [hlast2] at hp; rw [hlast1]
    dsimp only at hp ⊢
    have hpe : proj (entries ((extendLast c (.entry (.sent tx m))).carried ++
        (extendLast c (.entry (.sent tx m))).own)) = c.proto ++ [.sent tx] := hproto_eq
    have hpe0 : proj (entries (c.carried ++ c.own)) = c.proto := rfl
    rw [hpe] at hp; rw [hpe0]
    rw [show ended (c.proto ++ [.sent tx]) = false from by rwa [← hproto_eq]] at hp
    rw [hne] at ⊢
    rw [abortTx_phase] at hp
    by_cases hph : (phase c.agreed c.proto == Phase.start) = true
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (extendLast c (.entry (.sent tx m))).agreed = c.agreed from rfl, hph] at hp ⊢
      have hlist_eq : listens ((extendLast c (.entry (.sent tx m))).carried ++
          (extendLast c (.entry (.sent tx m))).own) = listens (c.carried ++ c.own) := by
        unfold listens extendLast lastCall
        simp [← List.append_assoc, entries_append, entries]
      have hao_eq : activeOpen ((extendLast c (.entry (.sent tx m))).carried ++
          (extendLast c (.entry (.sent tx m))).own) = activeOpen (c.carried ++ c.own) := by
        unfold activeOpen extendLast lastCall
        simp [← List.append_assoc, entries_append, entries]
      rw [hlist_eq, hao_eq] at hp
      exact hp
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (extendLast c (.entry (.sent tx m))).agreed = c.agreed from rfl, hph,
        show (extendLast c (.entry (.sent tx m))).pair = c.pair from rfl] at hp ⊢
      exact hp
  · rw [hent_eq]; exact hstep.2.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry c.own _).symm

/-- Helper: `HostReads` preserved when appending `.report t .closedNormally` right after `.wire (.closed t cause)`. -/
theorem hostReads_snoc_report_closedNormally {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c0 : Inc Msg} {t : Nat} {cause : CloseCause}
    (hc : cause = .finished ∨ cause = .timeWaitDone ∨ cause = .handOff)
    (hcs : cs nm = pre ++ [extendLast c0 (closeEv t cause)])
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hno0 : NoPendingEndpointObligations cfg c0.agreed (entries c0.log) c0.start.isReopened (cookie := c0.own.any Ev.isRebuilt))
    (ht0 : ∀ x ∈ entries c0.log, x.time ≤ t)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    let c1 := extendLast c0 (closeEv t cause)
    let c2 := extendLast c1 (.entry (.report t .closedNormally))
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (reportTag t .closedNormally)])
      (csSnoc cs nm pre c1 (.entry (.report t .closedNormally))) cookies ∧
    NoPendingEndpointObligations cfg c2.agreed (entries c2.log) c2.start.isReopened
      (cookie := (extendLast (extendLast c0 (closeEv t cause)) (.entry (.report t .closedNormally))).own.any Ev.isRebuilt) := by
  set c1 := extendLast c0 (closeEv t cause)
  set c2 := extendLast c1 (.entry (.report t .closedNormally))
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net, hnet, hown_ok, htr1⟩ := hRec.incOk c1 (by simp)
  have hent1 : entries c1.log = entries c0.log ++ [.wire (.closed t cause)] := by
    unfold Conn.log c1 extendLast closeEv; simp [← List.append_assoc, entries_append, entries]
  have hent2 : entries c2.log = entries c0.log ++ [.wire (.closed t cause)] ++ [.report t .closedNormally] := by
    unfold Conn.log c2 extendLast
    rw [← List.append_assoc, entries_append]
    show entries c1.log ++ entries [.entry (.report t .closedNormally)] = _
    rw [hent1]; rfl
  have hproto2 : c2.proto = c1.proto := by
    unfold Conn.proto; rw [hent2, hent1]; simp [proj, List.filterMap_append, Entry.event?]
  have htr1' : EndpointTraceUntimed (ownConfig cfgOf nm) secret net tolPpm cfg c0.agreed
      (entries c0.log ++ [.wire (.closed t cause)]) c0.start.isReopened
      (hostStaleOffer L cs nm c1) (hostHandedOff L cs nm c1) (cookie := c1.own.any Ev.isRebuilt) := by
    rw [← hent1]; exact htr1
  have hstep := endpointTraceUntimed_and_noPending_snoc_report_closedNormally
    (cfgOf := ownConfig cfgOf nm) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
    net c0.agreed (entries c0.log) c0.start.isReopened t cause hc htr1'
    (hno0.cookie_eq (by simp [c1, extendLast, closeEv, List.any_append, Ev.isRebuilt])) ht0
  have oldRead : c2.Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c1) (hostHandedOff L cs nm c1) := by
    refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
    · simp only [c2, extendLast, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl; exact hown_ok ev h1; trivial
    · rw [hent2]; exact hstep.1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry c1.own _).symm
  have hre2 : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [c2]) := by
    apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
    · rw [hproto2]; exact htr1.2.2.2.2.1
    · rw [hproto2]
    · intro z hz
      rw [hproto2, show c1.proto = c0.proto ++ [.closed t cause] from proto_extend c0 t cause] at hz
      simp at hz
    · intro t0 ht0
      rw [hproto2, show c1.proto = c0.proto ++ [.closed t cause] from proto_extend c0 t cause] at ht0
      rcases hc with rfl | rfl | rfl <;> simp at ht0
    · intro _ _ _ _ ev hev; simp [proj_entries_report] at hev
  have hnext2 : nextStart c2.toConn = .fresh := by
    unfold nextStart
    rw [show c2.toConn.proto = c0.proto ++ [.closed t cause] from hproto2.trans (proto_extend c0 t cause)]
    rcases hc with rfl | rfl | rfl <;> simp
  have ordinary : ∀ u, (reportTag t .closedNormally).ev ≠
      .entry (.wire (.closed u .handOff)) := fun _ same => nomatch same
  have hok2 := incOk_snoc_no_receive hR hnm hcs (reportTag t .closedNormally)
    (by simp [reportTag, entries]) complete oldRead
  have issChange : HandoffIssChange L cs nm c1 c2 :=
    HandoffIssChange.of_eq (congrArg (fun p => (sndState c1.agreed p).iss) hproto2)
  refine ⟨hostReads_snoc hR hnm hcs (reportTag t .closedNormally) ht rfl (tagOk_report _ t _) rfl rfl
    (fun _ _ => by simp [EvOk, reportTag]) (fun _ => hnext2) ?_ complete ordinary issChange hok2 hre2, ?_⟩
  · intro p hp
    dsimp only [reportTag] at hp
    have hk : total pre + c1.own.length + 1 = total pre + c2.own.length := by
      simp [c2, extendLast]; omega
    have hlast := current_last c2 pre
    rw [← hk] at hlast
    unfold stateOf at hp
    rw [show extendLast c1 (.entry (.report t .closedNormally)) = c2 from rfl] at hp
    rw [hlast] at hp
    have hend : ended (proj (entries (c2.carried ++ c2.own))) = true := by
      change ended c2.proto = true
      rw [hproto2]; exact ended_extend c0 t cause
    simp [hend] at hp
  · rw [hent2]; exact hstep.2.cookie_eq (by simp [c2, c1, extendLast, List.any_append, Ev.isRebuilt])

end FinishRecords

end TcpLayerTopRecoverable
