import TcpLayerTopCloseHelpers
import TcpLayerTopRowsInvPlusKit
import TcpProtoSpec.Progress

/-! # Phase 3 (close): full `call_close` (`HostQ.Close` in all states)

Combines `TcpLayerTopCloseStale.call_close_stale` (stale name or `Closed` row)
with live-row `CLOSE` (RFC 9293 §3.10.4):
* Refusals (`r.send.fin ≠ .None` or `ClosingState r.state`): refused with
  `ConnectionClosing` via `TcpLayerTopCloseStale.callObl_refused`.
* `Listen` (`r.send.fin = .None`): closes the row (`queued = 0` via
  `queued_zero_of_listen`), logs `[.user t .close, .wire (.closed t .userClose)]`.
* `SynSent` (`r.send.fin = .None`, `r.send_buffer.len = 0`): closes the row
  (`queued = 0` via `RowMatchesInc.written_eq`), logs
  `[.user t .close, .wire (.closed t .userClose)]`.
* `SynSent` (`r.send.fin = .None`, `0 < r.send_buffer.len`): closes the row,
  flushes send buffer, queues `CloseReport::Closing` (`0 < queued` via
  `written_eq` + `send.max ≤ send.iss + 1`), logs
  `[.user t .close, .wire (.closed t .userClose), .queueReport nm t .closing]`.
* `SynReceived`, `Established` (with `arm_idle` on `Established → FinWait1`),
  and `CloseWait` (`r.send.fin = .None`): queues `Fin::Queued`, logs
  `[.user t .close]`, keeping the row live and preserving `TcpTopRel`.

Works for ALL valid configs, arenas, memory, and keys.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

private theorem prefixesAux_mem_of_getElem? {α : Type} :
    ∀ (acc xs : List α) (k : Nat) (x : α),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ prefixesAux acc xs
  | acc, [], k, x, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [prefixesAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [prefixesAux, List.mem_cons]
    right
    have h := prefixesAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

private theorem mem_prefixes_of_getElem? {α : Type} {xs : List α} {k : Nat} {x : α}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ prefixes xs :=
  prefixesAux_mem_of_getElem? [] xs k x hk

private theorem withPrefixAux_mem_of_getElem? :
    ∀ (acc xs : List Event) (k : Nat) (x : Event),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ withPrefixAux acc xs
  | _, [], _, _, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [withPrefixAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [withPrefixAux, List.mem_cons]
    right
    have h := withPrefixAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

private theorem mem_withPrefix_of_getElem? {xs : List Event} {k : Nat} {x : Event}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ withPrefix xs :=
  withPrefixAux_mem_of_getElem? [] xs k x hk

private theorem peerSyns_snoc_nonrx (p : List Event) (e : Event) (h : ∀ r, e ≠ .received r) :
    peerSyns (p ++ [e]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [e]) = rxs p := by
    unfold rxs; rw [List.filterMap_append]
    cases e with
    | received r => exact absurd rfl (h r)
    | _ => simp [Event.rx?]
  dsimp only
  rw [hrxs, withPrefix_snoc, List.findSome?_append]
  cases e with
  | received r => exact absurd rfl (h r)
  | _ => simp [List.findSome?]

private theorem mem_of_head?_eq_some {α : Type} {xs : List α} {a : α}
    (h : xs.head? = some a) : a ∈ xs := by
  cases xs with
  | nil => cases h
  | cons x _ => simp at h; subst h; exact List.mem_cons_self ..

private theorem connectionLive_of_listening {M : Type} (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (hls : listening tr = true) : connectionLive a tr reopened = true := by
  unfold listening at hls
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hls
  have hopen : tr.any Entry.openCall = true := by
    have hlc := hls.1.1.1
    unfold lastCall at hlc
    have hmem := mem_of_head?_eq_some hlc
    obtain ⟨e, he, hmap⟩ := List.mem_filterMap.mp hmem
    apply List.any_eq_true.mpr
    refine ⟨e, List.mem_reverse.mp he, ?_⟩
    cases e with
    | user _ c => cases c <;> simp [Entry.openCall] at hmap ⊢
    | _ => simp at hmap
  unfold connectionLive
  rw [hopen, hls.1.1.2]; rfl

private theorem timers_none_wake_eq :
    conn.Timers.NONE.wake.val =
      min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val
          (min conn.Timers.NONE.time_wait.val
            (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val))) := by
  simp [conn.Timers.NONE]

/-! ## Pure `Entry` invariance lemmas across `.user t .close` -/

private theorem sendStream_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    sendStream (tr ++ [Entry.user t .close]) = sendStream tr := by
  unfold sendStream
  simp [List.filterMap_append]

private theorem receivedStream_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    receivedStream (tr ++ [Entry.user t .close]) = receivedStream tr := by
  unfold receivedStream
  simp [List.filterMap_append]

private theorem prefixesAux_snoc {α : Type} (acc xs : List α) (x : α) :
    prefixesAux acc (xs ++ [x]) = prefixesAux acc xs ++ [(acc ++ xs, x)] := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux]
  | cons a rest ih =>
    simp only [List.cons_append, prefixesAux, List.cons_append]
    rw [ih (acc ++ [a]), List.append_assoc]
    rfl

private theorem sentNew_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    sentNew a (tr ++ [Entry.user t .close]) = sentNew a tr := by
  unfold sentNew prefixes
  rw [prefixesAux_snoc, List.map_append, List.sum_append]
  simp

private theorem lastCall_snoc_close {M α : Type} (tr : List (Entry M)) (t : Nat)
    (f : UserCall → Option α) (hf : f .close = none) :
    lastCall (tr ++ [Entry.user t .close]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  simp [hf]

private theorem settings_read_snoc_close {M : Type} (d : Settings) (tr : List (Entry M)) (t : Nat) :
    d.read (tr ++ [Entry.user t .close]) = d.read tr := by
  rw [Settings.read_append]; rfl

private theorem settingsNow_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    settingsNow cfg (tr ++ [Entry.user t .close]) = settingsNow cfg tr :=
  settings_read_snoc_close _ tr t

private theorem nagleOn_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    nagleOn cfg (tr ++ [Entry.user t .close]) = nagleOn cfg tr := by
  unfold nagleOn; rw [settingsNow_snoc_close]

private theorem cubicOn_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    cubicOn (tr ++ [Entry.user t .close]) = cubicOn tr := by
  unfold cubicOn; rw [settings_read_snoc_close]

private theorem r2Now_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    r2Now cfg (tr ++ [Entry.user t .close]) = r2Now cfg tr := by
  unfold r2Now; rw [settingsNow_snoc_close]

private theorem userTimeoutNow_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    userTimeoutNow (tr ++ [Entry.user t .close]) = userTimeoutNow tr := by
  unfold userTimeoutNow; rw [settings_read_snoc_close]

private theorem keepAliveNow_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    keepAliveNow cfg (tr ++ [Entry.user t .close]) = keepAliveNow cfg tr := by
  unfold keepAliveNow; rw [settingsNow_snoc_close]

private theorem congestionNow_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    congestionNow (tr ++ [Entry.user t .close]) = congestionNow tr := by
  unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; rfl

private theorem dupAcks_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    dupAcks a (tr ++ [Entry.user t .close]) = dupAcks a tr := by
  unfold dupAcks prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem inRecovery_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    inRecovery a (tr ++ [Entry.user t .close]) = inRecovery a tr := by
  unfold inRecovery prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem lossEpisode_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    lossEpisode a (tr ++ [Entry.user t .close]) = lossEpisode a tr := by
  unfold lossEpisode prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem lastReductionOffset_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    lastReductionOffset a (tr ++ [Entry.user t .close]) = lastReductionOffset a tr := by
  unfold lastReductionOffset prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem ended_snoc_closeRequested (p : List Event) (t : Nat) :
    ended (p ++ [Event.closeRequested t]) = ended p := by
  unfold ended; rw [withPrefix_snoc, List.any_append]; simp

private theorem awaitingRstClose_snoc_closeRequested (p : List Event) (t : Nat) :
    awaitingRstClose (p ++ [Event.closeRequested t]) = awaitingRstClose p := by
  unfold awaitingRstClose lastRxTx; rw [List.filter_append]; simp

private theorem pendingAbort_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    pendingAbort a (p ++ [Event.closeRequested t]) = false := by
  unfold pendingAbort; rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

private theorem owedReplies_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    owedReplies a (p ++ [Event.closeRequested t]) = owedReplies a p := by
  unfold owedReplies; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem peerSyn_snoc_closeRequested (p : List Event) (t : Nat) :
    peerSyn (p ++ [Event.closeRequested t]) = peerSyn p := by
  unfold peerSyn; rw [rxs_snoc_closeRequested]

private theorem peerSyns_snoc_closeRequested (p : List Event) (t : Nat) :
    peerSyns (p ++ [Event.closeRequested t]) = peerSyns p :=
  peerSyns_snoc_nonrx p (.closeRequested t) (fun _ h => by cases h)

private theorem established_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    established a (p ++ [Event.closeRequested t]) = established a p := by
  unfold established; rw [peerSyn_snoc_closeRequested, sndState_snoc_closeRequested]

private theorem ourFinSeq_snoc_closeRequested (p : List Event) (t : Nat) :
    ourFinSeq (p ++ [Event.closeRequested t]) = ourFinSeq p := by
  unfold ourFinSeq; rw [txs_snoc_closeRequested]

private theorem ourFinAcked_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    ourFinAcked a (p ++ [Event.closeRequested t]) = ourFinAcked a p := by
  unfold ourFinAcked; rw [ourFinSeq_snoc_closeRequested, sndState_snoc_closeRequested]

private theorem receiveState_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    receiveState a (p ++ [Event.closeRequested t]) = receiveState a p := by
  unfold receiveState; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem peerFinSeq_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    peerFinSeq a (p ++ [Event.closeRequested t]) = peerFinSeq a p := by
  unfold peerFinSeq; rw [receiveState_snoc_closeRequested]

private theorem timeWait_snoc_closeRequested_of_not_ourFinAcked (a : Agreed) (p : List Event) (t : Nat)
    (hnfa : ourFinAcked a p = false) :
    timeWait a (p ++ [Event.closeRequested t]) = false := by
  unfold timeWait; rw [ourFinAcked_snoc_closeRequested, hnfa]; simp

private theorem phase_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    phase a (p ++ [Event.closeRequested t]) = phase a p := by
  unfold phase
  rw [established_snoc_closeRequested, peerSyn_snoc_closeRequested,
    ourSyns_snoc_closeRequested, ourFinSeq_snoc_closeRequested]

private theorem sentAcks_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    sentAcks a (p ++ [Event.closeRequested t]) = sentAcks a p := by
  unfold sentAcks; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem tsState_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    tsState a (p ++ [Event.closeRequested t]) = tsState a p := by
  unfold tsState; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem crossingSyns_snoc_closeRequested (p : List Event) (t : Nat) :
    crossingSyns (p ++ [Event.closeRequested t]) = crossingSyns p := by
  unfold crossingSyns; rw [ourSyns_snoc_closeRequested, rxs_snoc_closeRequested]

private theorem crossingOptionsSettled_snoc_closeRequested (p : List Event) (t : Nat) :
    crossingOptionsSettled (p ++ [Event.closeRequested t]) = crossingOptionsSettled p := by
  unfold crossingOptionsSettled
  rw [TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl, ourSyns_snoc_closeRequested,
    peerSyns_snoc_closeRequested]

private theorem passiveOpen_snoc_closeRequested (p : List Event) (t : Nat) :
    passiveOpen (p ++ [Event.closeRequested t]) = passiveOpen p := by
  unfold passiveOpen; rw [peerSyn_snoc_closeRequested]

private theorem rcvUpOffset_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    rcvUpOffset a (p ++ [Event.closeRequested t]) = rcvUpOffset a p := by
  unfold rcvUpOffset; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem ackedStreamOffset_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    ackedStreamOffset a (p ++ [Event.closeRequested t]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  have hstep : sndStep a (sndState a p) (p, Event.closeRequested t) = sndState a p := rfl
  rw [hstep]
  have hltf : lt32 (sndState a p).una (sndState a p).una = false := by
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]; simp [TcpProtoSpec.Before.lt32, UInt32.sub_self]
  simp [hltf]

private theorem keepAlivesUnanswered_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    keepAlivesUnanswered a (p ++ [Event.closeRequested t]) = keepAlivesUnanswered a p := by
  unfold keepAlivesUnanswered; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem lastKeepAliveTime_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    lastKeepAliveTime a (p ++ [Event.closeRequested t]) = lastKeepAliveTime a p := by
  unfold lastKeepAliveTime; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem peerAckWindow_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    peerAckWindow a (p ++ [Event.closeRequested t]) = peerAckWindow a p := by
  unfold peerAckWindow; rw [sndState_snoc_closeRequested]

private theorem probesAnswered_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    probesAnswered a (p ++ [Event.closeRequested t]) = probesAnswered a p :=
  TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx a p _ (fun _ h => by cases h)
    (fun _ h => by cases h)

private theorem ackAllowance_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    ackAllowance a (p ++ [Event.closeRequested t]) = ackAllowance a p := by
  unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem eceOn_snoc_closeRequested (p : List Event) (t : Nat) :
    eceOn (p ++ [Event.closeRequested t]) = eceOn p := by
  unfold eceOn; rw [rxs_snoc_closeRequested]

private theorem cwrPending_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    cwrPending a (p ++ [Event.closeRequested t]) = cwrPending a p := by
  unfold cwrPending; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem ectEver_snoc_closeRequested (p : List Event) (t : Nat) :
    ectEver (p ++ [Event.closeRequested t]) = ectEver p := by
  unfold ectEver; rw [txs_snoc_closeRequested]

private theorem ecnMayMark_snoc_closeRequested (p : List Event) (t : Nat) :
    ecnMayMark (p ++ [Event.closeRequested t]) = ecnMayMark p := by
  unfold ecnMayMark; rw [txs_snoc_closeRequested, peerSyns_snoc_closeRequested]

private theorem ecnRequired_snoc_closeRequested (p : List Event) (t : Nat) :
    ecnRequired (p ++ [Event.closeRequested t]) = ecnRequired p := by
  unfold ecnRequired; rw [txs_snoc_closeRequested, peerSyns_snoc_closeRequested]

private theorem sentBefore_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) (y : UInt32) :
    sentBefore a (p ++ [Event.closeRequested t]) y = sentBefore a p y := by
  unfold sentBefore sentOctets; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem rcvdData_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    rcvdData a (p ++ [Event.closeRequested t]) = rcvdData a p := by
  unfold rcvdData; rw [withPrefix_snoc, List.map_append, List.sum_append]; simp

private theorem recvOctets_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    recvOctets a (p ++ [Event.closeRequested t]) = recvOctets a p := by
  unfold recvOctets; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem acceptedBytes_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    acceptedBytes a (p ++ [Event.closeRequested t]) = acceptedBytes a p := by
  unfold acceptedBytes; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem earliestOutstanding_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    earliestOutstanding a (p ++ [Event.closeRequested t]) = earliestOutstanding a p := by
  unfold earliestOutstanding; rw [sndState_snoc_closeRequested]

private theorem closing_snoc_closeRequested_of_not_closing (a : Agreed) (p : List Event) (t : Nat)
    (hcl : closing a p = false) (hnfa : ourFinAcked a p = false) :
    closing a (p ++ [Event.closeRequested t]) = false := by
  unfold closing
  rw [peerFinSeq_snoc_closeRequested, ourFinAcked_snoc_closeRequested, hnfa]
  cases hpfs : peerFinSeq a p with
  | none => simp
  | some _ =>
    have hac0 : activeClose a p = false := by
      unfold closing at hcl; rw [hpfs, hnfa] at hcl; simpa using hcl
    unfold activeClose at hac0 ⊢
    rw [withPrefix_snoc, List.find?_append]
    cases hf : (withPrefix p).find? _ with
    | some pe => rw [hf] at hac0; simpa using hac0
    | none => simp [hpfs]

private theorem rtoRecoveryPoint_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    rtoRecoveryPoint a (tr ++ [Entry.user t .close]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem urgentEndOffset_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    urgentEndOffset (tr ++ [Entry.user t .close]) = urgentEndOffset tr := by
  unfold urgentEndOffset prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem rtoAfter_snoc_close {M : Type} (prof : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) :
    rtoAfter prof a (tr ++ [Entry.user t .close]) = rtoAfter prof a tr := by
  unfold rtoAfter prefixes
  rw [prefixesAux_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  rw [List.nil_append, proj_snoc_close_user, established_snoc_closeRequested]
  cases established a (proj tr) <;> simp

private theorem lastSend_snoc_close {M : Type} (prof : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    lastSend prof a (tr ++ [Entry.user t .close]) y = lastSend prof a tr y := by
  unfold lastSend prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem stalledSince_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (y : UInt32) (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [Entry.user t .close]) y = stalledSince a tr y := by
  unfold stalledSince prefixes
  rw [prefixesAux_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [List.nil_append, proj_snoc_close_user, sndState_snoc_closeRequested, hout]; rfl

private theorem probeTransmissions_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (y : UInt32) (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [Entry.user t .close]) y = probeTransmissions a tr y := by
  unfold probeTransmissions prefixes
  rw [prefixesAux_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [List.nil_append, proj_snoc_close_user, sndState_snoc_closeRequested, hout]; rfl

private theorem sameStall_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (y : UInt32) (k : Nat) (h : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [Entry.user t .close]) y k (tr ++ [Entry.user t .close]).length := by
  obtain ⟨hkl, hmid, hzw⟩ := h
  have hlen : (tr ++ [Entry.user t .close]).length = tr.length + 1 := by simp
  have hst_end : sndState a (proj ((tr ++ [Entry.user t .close]).take (tr.length + 1))) =
      sndState a (proj (tr.take tr.length)) := by
    rw [← hlen, List.take_length, List.take_length, proj_snoc_close_user, sndState_snoc_closeRequested]
  refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r m hl1 hl2 hget hack hproc => ?_⟩
  · rw [hlen] at hl2 ⊢
    by_cases hle : l ≤ tr.length
    · rw [List.take_append_of_le_length hle, hst_end]
      exact hmid l hl1 hle
    · have hleq : l = tr.length + 1 := by omega
      subst hleq
      rw [hst_end]
      exact hmid tr.length (by omega) (Nat.le_refl _)
  · rw [hlen] at hl2
    by_cases hlt : l < tr.length
    · rw [List.getElem?_append_left hlt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
        List.take_append_of_le_length (by omega)]
      exact hzw l r m hl1 hlt hget hack hproc
    · have hleq : l = tr.length := by omega
      subst hleq; simp at hget

private theorem outstanding_una_of_lt {a : Agreed} {p : List Event} {una max : Nat}
    (hiss : (sndState a p).iss.isSome = true)
    (huna : (sndState a p).una = UInt32.ofNat una)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max)
    (hlt : una < max) (hspan : max - una ≤ 1073741826) :
    outstanding (sndState a p) (UInt32.ofNat una) = true := by
  have hsub : (UInt32.ofNat max - UInt32.ofNat una).toNat = max - una := by
    have h1 : UInt32.ofNat max - UInt32.ofNat una = UInt32.ofNat (max - una) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      have hsz : UInt32.size = 4294967296 := rfl
      omega
    rw [h1, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hne : UInt32.ofNat una ≠ UInt32.ofNat max := by
    intro heq
    have h0 : (UInt32.ofNat max - UInt32.ofNat una).toNat = 0 := by rw [← heq]; simp
    omega
  unfold outstanding
  rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq]
  unfold TcpProtoSpec.Before.inRange32
  rw [hiss, huna, hnxt, hsub]
  simp
  omega

private theorem reducedThisWindow_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    reducedThisWindow a (tr ++ [Entry.user t .close]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_close, proj_snoc_close_user, ackedStreamOffset_snoc_closeRequested,
    sentNew_snoc_close]

private theorem sentOnce_snoc_close_iff {M : Type} (a : Agreed) (tr : List (Entry M)) (t i : Nat)
    (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [Entry.user t .close]) i s ↔ sentOnce a tr i s := by
  constructor
  · intro h j hj hji z m hzj hss y hocc hout
    apply h j (by simp; omega) hji z m (by rwa [List.getElem?_append_left hj])
      (by rwa [List.take_append_of_le_length (Nat.le_of_lt hj)]) y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    rw [List.take_append_of_le_length hle]
    exact hout l hl1 hl2
  · intro h j hj hji z m hzj hss y hocc hout
    have hjlt : j < tr.length := by
      simp only [List.length_append, List.length_singleton] at hj
      by_contra hge
      have hjeq : j = tr.length := by omega
      subst hjeq; simp at hzj
    rw [List.getElem?_append_left hjlt] at hzj
    rw [List.take_append_of_le_length (Nat.le_of_lt hjlt)] at hss
    apply h j hjlt hji z m hzj hss y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    have h0 := hout l hl1 hl2
    rwa [List.take_append_of_le_length hle] at h0

private theorem reportsOn_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    reportsOn cfg (tr ++ [Entry.user t .close]) = reportsOn cfg tr := by
  unfold reportsOn; rw [settingsNow_snoc_close]

private theorem diffservNow_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    diffservNow cfg (tr ++ [Entry.user t .close]) = diffservNow cfg tr := by
  unfold diffservNow; rw [settingsNow_snoc_close]

private theorem ttlNow_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    ttlNow cfg (tr ++ [Entry.user t .close]) = ttlNow cfg tr := by
  unfold ttlNow; rw [settingsNow_snoc_close]

/-- A CLOSE call changes no setting the saved TIME-WAIT body reads from the live trace. -/
private theorem reopenBody_snoc_close {config : memory.Config} {key : Std.Array U8 32#usize}
    {inc inc' prev : Inc Msg} {sv : conn.Incarnation} {settings : conn.Settings}
    {prevMax : U64} {ends : conn.Ends} {stored now t : Nat}
    (body : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev sv settings prevMax ends
      stored now)
    (pair : inc'.pair = inc.pair) (ent : entries inc'.log = entries inc.log ++ [.user t .close]) :
    TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev sv settings prevMax ends
      stored now := by
  unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
  dsimp only at body ⊢
  rw [pair, ent, nagleOn_snoc_close, cubicOn_snoc_close, r2Now_snoc_close,
    userTimeoutNow_snoc_close, keepAliveNow_snoc_close, reportsOn_snoc_close,
    diffservNow_snoc_close, ttlNow_snoc_close]
  exact body

private theorem openedPassively_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    openedPassively (tr ++ [Entry.user t .close]) = openedPassively tr := by
  unfold openedPassively; rw [lastCall_snoc_close _ _ _ rfl]

private theorem listening_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    listening (tr ++ [Entry.user t .close]) = listening tr := by
  unfold listening
  rw [lastCall_snoc_close _ _ _ rfl, proj_snoc_close_user, ended_snoc_closeRequested,
    peerSyn_snoc_closeRequested, ourSyns_snoc_closeRequested]

private theorem connectionLive_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) :
    connectionLive a (tr ++ [Entry.user t .close]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [List.any_append, proj_snoc_close_user, ended_snoc_closeRequested, phase_snoc_closeRequested]
  simp [Entry.openCall]

private theorem listens_extendLast_close {M : Type} (inc : Inc M) (t : Nat) :
    listens (TcpLayerTopRecoverable.extendLast inc (.entry (.user t .close))).log =
      listens inc.log := by
  unfold listens
  rw [entries_extendLast_entry, lastCall_snoc_close _ _ _ rfl]

private theorem userCallsStateOk_of_endpoint {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry M)} {reopened : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened) :
    UserCallsStateOk a tr reopened :=
  htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## The row records over a live CLOSE

CLOSE in SYN-RECEIVED, ESTABLISHED or CLOSE-WAIT (RFC 9293 section 3.10.4) queues
the FIN and moves ESTABLISHED to FIN-WAIT-1; the log gains the call, which projects
to `closeRequested`. Every fold the row records read steps through the call
unchanged, so the records carry over to the queued row. -/

private theorem newRenoRecoveryEnd_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    newRenoRecoveryEnd a (tr ++ [Entry.user t .close]) = newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem limitedSent_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    limitedSent a (tr ++ [Entry.user t .close]) = limitedSent a tr := by
  unfold limitedSent prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem deferredRtoOrigin_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    deferredRtoOrigin a (tr ++ [Entry.user t .close]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem earliestOutstanding_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    earliestOutstanding a (proj (tr ++ [Entry.user t .close])) = earliestOutstanding a (proj tr) := by
  unfold earliestOutstanding
  rw [proj_snoc_close_user, sndState_snoc_closeRequested]

private theorem earliestRtoPosition_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    earliestRtoPosition a (tr ++ [Entry.user t .close]) = earliestRtoPosition a tr := by
  simp only [earliestRtoPosition, earliestOutstanding_snoc_close, deferredRtoOrigin_snoc_close]

private theorem ordinaryRtoStallSince_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [Entry.user t .close]) y = ordinaryRtoStallSince a tr y := by
  cases hout : earliestOutstanding a (proj tr) with
  | some z =>
    have hz : z = y := by
      simp only [earliestRtoPosition, hout, Option.some_or] at hpos
      exact Option.some.inj hpos
    subst hz
    unfold ordinaryRtoStallSince
    rw [deferredRtoOrigin_snoc_close, stalledSince_snoc_close a tr t z
      (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)]
  | none =>
    simp only [earliestRtoPosition, hout, Option.none_or] at hpos
    obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
    unfold ordinaryRtoStallSince
    rw [deferredRtoOrigin_snoc_close, ho]
    simp [Option.filter, hseq]

private theorem retransmissionTimeouts_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    retransmissionTimeouts a (tr ++ [Entry.user t .close]) y = retransmissionTimeouts a tr y := by
  rw [retransmissionTimeouts_snoc_other a tr y (.user t .close) (fun _ h => by cases h)
    (fun _ _ h => by cases h), earliestRtoPosition_snoc_close, hpos]
  simp

private theorem lastTextSendAt_snoc_close (tr : List (Entry Msg)) (t : Nat) :
    TcpLayerTopRowRecovery.lastTextSendAt (tr ++ [Entry.user t .close]) =
      TcpLayerTopRowRecovery.lastTextSendAt tr := by
  unfold TcpLayerTopRowRecovery.lastTextSendAt
  rw [proj_snoc_close_user, txs_snoc_closeRequested]

private theorem crossingAckSeen_snoc_closeRequested (p : List Event) (t : Nat) :
    crossingAckSeen (p ++ [Event.closeRequested t]) = crossingAckSeen p :=
  TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl

private theorem effProbeAny_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    TcpLayerTopRowReads.effProbeAny a (p ++ [Event.closeRequested t]) =
      TcpLayerTopRowReads.effProbeAny a p := by
  unfold TcpLayerTopRowReads.effProbeAny; rw [withPrefix_snoc, List.any_append]; simp

/-- What the state change of a live CLOSE keeps: the queued state is SYN-RECEIVED,
FIN-WAIT-1 or CLOSE-WAIT, with a four-tuple, and SYN-RECEIVED only from SYN-RECEIVED. -/
private theorem finQueued_facts {st st' : conn.State}
    (sync : st = .SynReceived ∨ st = .Established ∨ st = .CloseWait)
    (state : st' = TcpLayerTopCloseSpec.finQueuedState st) :
    HasFourTuple st ∧ st ≠ .SynSent ∧ st ≠ .TimeWait ∧ st' ≠ .SynSent ∧ st' ≠ .TimeWait ∧
      (st' = .SynReceived → st = .SynReceived) := by
  subst state
  rcases sync with h | h | h <;> subst h <;>
    exact ⟨trivial, nofun, nofun, nofun, nofun, by simp [TcpLayerTopCloseSpec.finQueuedState]⟩

section
variable {Bf Rn : Type}

/-- **The deferred first-handoff record over a live CLOSE.** The call moves no
send position, hand-off mark, probe clock or timer, and the log gains a call that
moves neither the deferred origin nor `synAcked`. -/
private theorem deferredOrigin_snoc_close {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} (h : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max) (window : row'.send.window = row.send.window)
    (retrans : row'.retrans = row.retrans)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close]) :
    TcpLayerTopRowRecovery.DeferredOriginRowInv row' inc' := by
  obtain ⟨four0, _, _, _, _, _⟩ := finQueued_facts sync state
  have live : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .TimeWait := by
    rcases sync with hs | hs | hs <;> rw [hs] <;> exact ⟨nofun, nofun, nofun⟩
  refine
    { unheld_deferred := fun _ _ _ idle armed hold0 => ?_
      flight_no_handoff := fun hfl => ?_
      non_live_no_handoff := fun hnl => ?_
      fin_acked_no_handoff := fun hfw => ?_
      syn_prefix_sync := ?_
      idle_probe_sync := fun _ idle held o ho => ?_ }
  · rw [una, smax] at idle
    rw [retransmit] at armed
    rw [hold] at hold0
    rw [retrans]
    exact h.unheld_deferred live.1 live.2.1 live.2.2 idle armed hold0
  · rw [una, smax] at hfl
    rw [retrans]
    exact h.flight_no_handoff hfl
  · exfalso
    rw [state] at hnl
    rcases sync with hs | hs | hs <;> rw [hs] at hnl <;>
      simp [TcpLayerTopCloseSpec.finQueuedState] at hnl
  · exfalso
    rw [state] at hfw
    rcases sync with hs | hs | hs <;> rw [hs] at hfw <;>
      simp [TcpLayerTopCloseSpec.finQueuedState] at hfw
  · rw [agreed, log]
    intro pre hpre o ho
    rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
    · exact h.syn_prefix_sync pre hp o ho
    · rw [deferredRtoOrigin_snoc_close] at ho
      rw [proj_snoc_close_user, sndState_snoc_closeRequested]
      exact h.syn_prefix_sync _ (List.prefix_refl _) o ho
  · rw [agreed, log, deferredRtoOrigin_snoc_close] at ho
    rw [una, smax] at idle
    rw [retrans] at held
    rw [una, iss, window, retrans, retransmit]
    exact h.idle_probe_sync four0 idle held o ho

/-- **The recovery records over a live CLOSE.** -/
private theorem rowRecovery_snoc_close {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat}
    (h : TcpLayerTopRowRecovery.RowRecovery row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max)
    (congestion : row'.congestion = row.congestion) (retrans : row'.retrans = row.retrans)
    (limited : row'.send_cold.limited_sent = row.send_cold.limited_sent)
    (agreedRow : row'.agreed = row.agreed) (karn : row'.karn = row.karn) (rtt : row'.rtt = row.rtt)
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (window : row'.send.window = row.send.window)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close])
    (finNone : row.send.fin = conn.Fin.None)
    (largest : row'.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end) :
    TcpLayerTopRowRecovery.RowRecovery row' inc' := by
  obtain ⟨four0, _, _, ss', _, _⟩ := finQueued_facts sync state
  have four : HasFourTuple row'.state → HasFourTuple row.state := fun _ => four0
  have hproto : inc'.proto = inc.proto ++ [.closeRequested t] := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.closeRequested t]
    rw [log, proj_snoc_close_user]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    TcpLayerTopRowRecovery.flightCover_of h.flight_cover four iss (Nat.le_of_eq (by rw [una]))
      (Nat.le_of_eq (by rw [smax])) (fun p hp => by rw [finNone] at hp; cases hp)
      (Nat.le_of_eq (by rw [largest])) agreed ⟨_, log⟩,
    h.resent_sync.of_same four iss una smax resentEnd (by rw [congestion]) (fun y => by
      rw [agreed, log, TcpLayerTopRowRecovery.timerResentPosition_snoc_other _ _ _ _
        (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)])
      (fun _ => by rw [hproto, agreed, sndState_snoc_closeRequested])⟩
  · intro hf hsyn
    rw [agreed, log, newRenoRecoveryEnd_snoc_close, una, smax, congestion]
    rw [iss, smax] at hsyn
    exact h.newreno_sync (four hf) hsyn
  · intro hf hest hep hdup
    rw [hproto, agreed, established_snoc_closeRequested] at hest
    rw [agreed, log, lossEpisode_snoc_close] at hep
    rw [agreed, log, dupAcks_snoc_close] at hdup
    rw [agreed, log, limitedSent_snoc_close, limited]
    exact h.limited_sync (four hf) hest hep hdup
  · intro hf hflight
    rw [una, smax] at hflight
    obtain ⟨hpos, hsince, hcount⟩ := h.retrans_origin_sync (four hf) hflight
    rw [agreed, log, una, retrans, earliestRtoPosition_snoc_close,
      ordinaryRtoStallSince_snoc_close _ _ _ _ hpos, retransmissionTimeouts_snoc_close _ _ _ _ hpos]
    exact ⟨hpos, hsince, hcount⟩
  · intro hf hsyn rp hrp
    rw [agreed, log, rtoRecoveryPoint_snoc_close] at hrp
    rw [una, smax, congestion]
    rw [iss, smax] at hsyn
    exact h.rto_sync (four hf) hsyn rp hrp
  · intro hf hidle
    rw [una, smax] at hidle
    obtain ⟨hdef, hnone⟩ := h.handoff_sync (four hf) hidle
    rw [retrans, agreed, log, deferredRtoOrigin_snoc_close, una]
    refine ⟨fun held => ?_, hnone⟩
    obtain ⟨o, ho, hseq, htime, hpos, hcount⟩ := hdef held
    rw [earliestRtoPosition_snoc_close, retransmissionTimeouts_snoc_close _ _ _ _ hpos]
    exact ⟨o, ho, hseq, htime, hpos, hcount⟩
  · intro hst
    exact absurd hst ss'
  · exact TcpLayerTopRowRecovery.karnBefore_snoc h.karn_before four (by rw [agreedRow]) karn
      una smax agreed log (fun _ _ hs => by cases hs)
  · exact TcpLayerTopRowRecovery.rtoEst_of_same h.rto_est_sync four rtt
      (by rw [agreed, log, rtoAfter_snoc_close])
  · exact TcpLayerTopRowRecovery.lastSendLe_of_same h.last_send_sync four lastSend
      (by rw [log, lastTextSendAt_snoc_close])
  · exact TcpLayerTopRowRecovery.karnAfter_snoc h.karn_after four (by rw [agreedRow]) karn
      una smax agreed log (fun _ _ hs => by cases hs)
  · exact fun _ => deferredOrigin_snoc_close (h.deferred_origin four0) sync state iss una smax
      window retrans retransmit hold agreed log
  · exact h.una_since_far.of_same four una smax (by rw [retrans]) (by rw [retrans]) retransmit

/-- **The row reads over a live CLOSE.** ESTABLISHED becomes FIN-WAIT-1; every read is
gated on a four-tuple, TIME-WAIT, SYN-SENT or SYN-RECEIVED, and the queued state stays
in the same class. -/
private theorem rowReads_snoc_close {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat}
    (old : TcpLayerTopRowReads.RowReads row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (agreedRow : row'.agreed = row.agreed) (ecn : row'.ecn = row.ecn)
    (retrans : row'.retrans = row.retrans)
    (clock : row.now.val ≤ row'.now.val) (challenge : row'.challenge = row.challenge)
    (answered : row'.probe_answered = row.probe_answered)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close])
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max)
    (next : row'.recv.next = row.recv.next) (edge : row'.recv.edge = row.recv.edge)
    (recvIrs : row'.recv.irs = row.recv.irs) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (recvFin : row'.recv.fin = row.recv.fin) (ackTimer : row'.timers.ack = row.timers.ack)
    (ackOwed : row'.ack_owed = row.ack_owed)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (estUna : row.state = .Established → row.send.una ≠ row.send.iss)
    (isnEq : row'.isn = row.isn)
    (rtTimer : row'.timers.retransmit = row.timers.retransmit)
    (rto : row'.rtt.rto = row.rtt.rto)
    (congestion : row'.congestion = row.congestion)
    (sendCold : row'.send_cold = row.send_cold)
    (sendNext : row'.send.next = row.send.next)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (estFin : row.state = .Established → row.recv.fin = false)
    (finNone : row.send.fin = conn.Fin.None)
    (finQ : row'.send.fin = conn.Fin.Queued)
    (openedEq : row'.opened = row.opened) :
    TcpLayerTopRowReads.RowReads row' inc' := by
  obtain ⟨four0, ss0, tw0, ss', tw', sr'⟩ := finQueued_facts sync state
  have hproto : inc'.proto = inc.proto ++ [.closeRequested t] := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.closeRequested t]
    rw [log, proj_snoc_close_user]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ off
    rw [ka] at off
    rw [probes]
    exact old.ka_off_probes four0 off
  · intro tw; exact absurd tw tw'
  · intro _ off
    rw [agreedRow] at off
    rw [ecn]
    exact old.ecn_off_quiet four0 off
  · intro _ _ ready on
    rw [agreedRow] at on
    rw [hproto, ecnMayMark_snoc_closeRequested]
    refine old.ecn_may_mark four0 ss0 (fun syn => ?_) on
    have after : row'.state = .SynReceived := by rw [state, syn]; rfl
    have sent := ready after
    rw [iss, smax] at sent
    exact sent
  · intro tw; exact absurd tw tw'
  · intro _
    obtain ⟨window, count⟩ := old.challenge_sync four0
    rw [challenge, agreed, log]
    exact ⟨Nat.le_trans window clock, fun rb key =>
      Nat.le_trans (count rb key)
        (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ [.user t .close] _)⟩
  · intro st; exact absurd st ss'
  · intro _
    have hp : (row.retrans.probe_seen = true ↔
        TcpLayerTopRowReads.effProbeAny inc.agreed inc.proto = true) ∧
        (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true) :=
      old.probe_sync four0
    show (row'.retrans.probe_seen = true ↔
        TcpLayerTopRowReads.effProbeAny inc'.agreed inc'.proto = true) ∧
      (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true)
    rw [retrans, answered, hproto, agreed, effProbeAny_snoc_closeRequested]
    exact hp
  · intro st sent ne
    rw [hproto, ourSyns_snoc_closeRequested] at sent
    rw [hproto, peerSyns_snoc_closeRequested]
    exact old.crossing_taken (sr' st) sent (marker ▸ ne)
  · intro st act aw
    rw [hproto, passiveOpen_snoc_closeRequested] at act
    rw [hproto, peerSyns_snoc_closeRequested, crossingAckSeen_snoc_closeRequested]
    exact old.crossing_awaited (sr' st) act (marker ▸ aw)
  · intro st hmax
    rw [iss, smax] at hmax
    rw [next, edge]
    exact old.unsent_wnd (sr' st) hmax
  · intro st hmax
    rw [iss, smax] at hmax
    rw [marker]
    exact old.unsent_crossing (sr' st) hmax
  · intro st act aw
    rw [hproto, passiveOpen_snoc_closeRequested] at act
    obtain ⟨peer, ours⟩ := old.awaited_syns (sr' st) act (marker ▸ aw)
    rw [hproto]
    exact ⟨TcpLayerTopRowReads.peerSynIrs_of_same peer recvIrs (rxs_snoc_closeRequested _ _),
      TcpLayerTopRowReads.ourSynIss_of_same ours iss smax (txs_snoc_closeRequested _ _)⟩
  · intro st ftw
    rw [marker]
    exact old.reopened_settled (sr' st) (fromTw ▸ ftw)
  · exact TcpLayerTopRowReads.finAckOwed_of_mono old.fin_ack_owed four0 tw0 recvFin ackTimer
      (fun h => by rw [ackOwed]; exact h)
  · intro st act aw off on
    rw [hproto, passiveOpen_snoc_closeRequested] at act
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := old.awaited_fresh (sr' st) act (marker ▸ aw)
      (by rw [← agreedRow]; exact off) (by rw [← offer]; exact on)
    rw [hproto]
    refine ⟨by rw [lastAck, next]; exact h1, by rw [next, recvIrs]; exact h2,
      fun t0 => by unfold bytesSent; rw [txs_snoc_closeRequested]; exact h3 t0,
      by rw [tsBytes]; exact h4, by rw [tsBytesAt]; omega,
      by rw [agreed, tsState_snoc_closeRequested]; exact h6,
      by rw [ourSyns_snoc_closeRequested]; exact h7⟩
  · intro st
    rw [iss, smax]
    exact old.synrecv_max (sr' st)
  · intro st aw
    obtain ⟨hlog, hsh⟩ := old.awaited_open (sr' st) (marker ▸ aw)
    rw [hproto]
    refine ⟨TcpLayerTopRowReads.awaitedLogOk_of_eq (rxs_snoc_closeRequested _ _)
      (txs_snoc_closeRequested _ _) hlog, fun off => ?_⟩
    rw [agreedRow] at off ⊢
    exact hsh off
  · intro st
    exact TcpLayerTopRowReads.awaitedQuiet_of_same old.awaited_quiet
      (st.trans (sr' st).symm) marker (by rw [hproto, passiveOpen_snoc_closeRequested])
      (congrArg (·.ece_owed) ecn) (by rw [hproto, ectEver_snoc_closeRequested]) st
  · intro _ _ huna
    rw [una, iss] at huna
    rw [retrans]
    exact old.syn_unseen tw0 four0 huna
  · intro _ _
    unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
    rw [agreed, hproto]
    exact TcpLayerTopRowSynUnacked.head_append_noRx inc.proto [.closeRequested t]
      (by simp [Event.rx?]) (old.synack_head four0 tw0)
  · intro _ _ off
    rw [agreedRow] at off ⊢
    exact old.shift_off four0 ss0 off
  · intro st
    exfalso
    rw [state] at st
    rcases sync with h | h | h <;> rw [h] at st <;> simp [TcpLayerTopCloseSpec.finQueuedState] at st
  · intro st hu hm
    rw [agreed, hproto] at hm
    have hm0 := TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.closeRequested t) rfl hm
    rw [una, iss] at hu
    rw [smax, iss, ackOwed]
    rcases sync with h | h | h
    · exact old.synack_ack (Or.inl h) hu hm0
    · exact absurd hu (estUna h)
    · exfalso
      rw [state, h] at st
      rcases st with e | e | e <;> simp [TcpLayerTopCloseSpec.finQueuedState] at e
  · intro st hmax due
    rw [ecn, retrans]
    rw [smax, iss] at hmax
    rcases sync with h | h | h
    · obtain ⟨s1, s2, s3, s4, s5⟩ := old.seat_reads (Or.inr h) hmax (by rwa [isnEq] at due)
      exact ⟨s1, s2, s3, by rw [agreed, log, lastReductionOffset_snoc_close]; exact s4,
        by rw [congestion]; exact s5⟩
    · exfalso
      rw [state, h] at st
      rcases st with e | e <;> simp [TcpLayerTopCloseSpec.finQueuedState] at e
    · exfalso
      rw [state, h] at st
      rcases st with e | e <;> simp [TcpLayerTopCloseSpec.finQueuedState] at e
  · intro st
    exact TcpLayerTopRowReads.synRecvFresh_of_kept old.syn_recv_fresh (st.trans (sr' st).symm)
      congestion agreedRow (by rw [sendCold]) earlyFin st
  · intro _ hold lt
    rw [ecn] at hold
    rw [una, smax] at lt
    exact TcpLayerTopRowReads.rtoDisj_of_same rtTimer rto clock (old.rto_armed four0 hold lt)
  · intro st
    exact TcpLayerTopRowReads.synRecvLost_of_log old.syn_recv_lost (st.trans (sr' st).symm)
      (by rw [congestion]) (by rw [congestion]) sendNext iss smax
      (by rw [hproto, ourSyns_snoc_closeRequested]) (by rw [hproto, rxs_snoc_closeRequested]) st
  · -- CLOSE in SYN-RECEIVED keeps the congestion state: the FIN-WAIT-1 row reads
    -- `syn_recv_fresh` and `syn_recv_lost` of the SYN-RECEIVED row
    intro st hu
    rcases sync with h | h | h
    · exact TcpLayerTopRowReads.fw1SynCong_of_synRecv old.syn_recv_fresh old.syn_recv_lost h
        congestion (by rw [agreedRow]) (by rw [sendCold]) sendNext iss
        (by rw [hproto, ourSyns_snoc_closeRequested]) (by rw [hproto, rxs_snoc_closeRequested]) st hu
    · exact absurd (show row.send.una = row.send.iss by rw [← una, ← iss]; exact hu) (estUna h)
    · exfalso
      rw [state, h] at st
      simp [TcpLayerTopCloseSpec.finQueuedState] at st
  · -- CLOSE keeps CLOSE-WAIT with the peer's FIN taken; it moves ESTABLISHED, which has
    -- not taken it, to FIN-WAIT-1
    constructor
    · intro st
      rw [recvFin]
      rw [state] at st
      rcases sync with h | h | h
      · rw [h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
      · rw [h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
      · exact old.recv_fin_state.1 h
    · intro st
      rw [recvFin]
      rw [state] at st
      rcases sync with h | h | h
      · rw [h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
      · exact estFin h
      · rw [h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
  · -- CLOSE queues the FIN: none is sent
    exact TcpLayerTopRowReads.finPastIss_of_not_sent (fun at' h => by rw [finQ] at h; cases h)
  · -- CLOSE keeps the congestion state and SND.UNA
    intro _ fast
    rw [congestion] at fast
    rw [una, congestion]
    exact old.fast_una_le four0 fast
  · -- CLOSE keeps the congestion state
    intro _
    rw [congestion]
    exact old.cwnd_le_largest four0
  · -- CLOSE keeps SND.UNA, ISS, SND.MAX, the congestion and ECN state; the queued FIN keeps
    -- the data end at SND.MAX, as the unsent FIN before it
    intro st hu
    rw [una, iss] at hu
    have st0 : row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing := by
      rcases sync with h | h | h
      · exact Or.inr (Or.inl h)
      · exact absurd hu (estUna h)
      · rw [state, h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
    obtain ⟨h1, h2⟩ := old.iss_guard st0 hu
    refine ⟨by rw [ecn]; exact h1, fun hc => ?_⟩
    rw [congestion] at hc
    have h3 := h2 hc
    rw [TcpLayerTier1.eceDataEnd_of_fin_none finNone] at h3
    rw [ecn, TcpLayerTier1.eceDataEnd_of_fin_queued finQ, smax]
    exact h3
  · -- CLOSE keeps ISS, SND.MAX, the ISS choice and how the row was opened
    intro st hmax due
    rw [smax, iss] at hmax
    rw [isnEq] at due
    rw [openedEq, fromTw]
    exact old.isn_due_passive (sr' st) hmax due
  · -- CLOSE queues the FIN in SYN-RECEIVED, ESTABLISHED or CLOSE-WAIT: never SYN-SENT
    intro st
    rw [state] at st
    rcases sync with h | h | h <;> rw [h] at st <;>
      simp [TcpLayerTopCloseSpec.finQueuedState] at st
  · -- CLOSE keeps the state's four-tuple and the congestion state
    intro four
    rw [congestion]
    exact old.mss_pos four0
  · -- CLOSE keeps the agreement, the congestion state and the ECN state
    intro _ on fast
    rw [agreedRow] at on
    rw [congestion] at fast
    rw [congestion, ecn]
    exact old.fast_recover_lt_ru four0 on fast

/-- **The row records over a live CLOSE** (`call_close` in SYN-RECEIVED, ESTABLISHED or
CLOSE-WAIT): the row queues its FIN, keeps every field the records read, and its log
gains the call. -/
private theorem rowRecords_snoc_close
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat}
    (h : TcpLayerTopRowsInvPlus.RowRecords lwE row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max)
    (congestion : row'.congestion = row.congestion) (retrans : row'.retrans = row.retrans)
    (sendCold : row'.send_cold = row.send_cold)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (agreedRow : row'.agreed = row.agreed) (ends : row'.ends = row.ends)
    (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (ecn : row'.ecn = row.ecn) (clock : row.now.val ≤ row'.now.val)
    (challenge : row'.challenge = row.challenge)
    (answered : row'.probe_answered = row.probe_answered)
    (karn : row'.karn = row.karn) (rtt : row'.rtt = row.rtt)
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (sacked : row'.sacked = row.sacked)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close])
    (next : row'.recv.next = row.recv.next) (edge : row'.recv.edge = row.recv.edge)
    (recvIrs : row'.recv.irs = row.recv.irs) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (recvFin : row'.recv.fin = row.recv.fin) (ackTimer : row'.timers.ack = row.timers.ack)
    (ackOwed : row'.ack_owed = row.ack_owed)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (window : row'.send.window = row.send.window)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (estUna : row.state = .Established → row.send.una ≠ row.send.iss)
    (isnEq : row'.isn = row.isn)
    (rtTimer : row'.timers.retransmit = row.timers.retransmit)
    (finNone : row.send.fin = conn.Fin.None)
    (sendNext : row'.send.next = row.send.next)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (estFin : row.state = .Established → row.recv.fin = false)
    (finQ : row'.send.fin = conn.Fin.Queued)
    (openedEq : row'.opened = row.opened) :
    TcpLayerTopRowsInvPlus.RowRecords lwE row' inc' := by
  obtain ⟨recovery, reads, path, sack⟩ := h
  obtain ⟨four0, _, tw0, _, _, _⟩ := finQueued_facts sync state
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rowRecovery_snoc_close recovery sync state iss una smax congestion retrans
      (by rw [sendCold]) agreedRow karn rtt lastSend window retransmit (by rw [ecn]) agreed log finNone (by rw [sendCold])
      (by rw [sendCold])
  · exact rowReads_snoc_close reads sync state ka probes agreedRow ecn retrans clock challenge
      answered marker agreed log iss una smax next edge recvIrs fromTw recvFin ackTimer ackOwed
      lastAck offer tsBytes tsBytesAt estUna isnEq rtTimer (by rw [rtt]) congestion sendCold sendNext earlyFin
      estFin finNone finQ openedEq
  · exact path.of_append (fun _ _ => ⟨four0, tw0⟩) (by rw [ends]) (by rw [sendCold])
      (by rw [congestion]) (by rw [agreedRow]) log
      (fun e he _ _ => by
        rw [List.mem_singleton] at he
        subst he
        exact ⟨nofun, nofun⟩)
  · exact sack.of_append (fun _ => four0) (by rw [sacked]) agreed log
      (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      una (by rw [smax]) (by rw [sacked])

end

/-! ## Main theorem: `call_close` (Phase 3, Field 2) -/

section main

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem call_close_sync
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (r : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r))
    (hgen : r.generation = nm.generation)
    (hfin_none : r.send.fin = conn.Fin.None)
    (hsync_st : r.state = conn.State.SynReceived ∨ r.state = conn.State.Established ∨
      r.state = conn.State.CloseWait) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key s cs l h now (.Close nm, data, out) := by
  have hne_cl : r.state ≠ conn.State.Closed := by
    rcases hsync_st with hst | hst | hst <;> simp [hst]
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
  have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by
    unfold slotRecordId; rw [hgen]
  set nmId := slotRecordId nm.row r
  have hwfI := hrows.slot_wf nm.row r hslI
  have hft_r0 : HasFourTuple r.state := by
    rcases hsync_st with hst | hst | hst <;> simp [HasFourTuple, hst]
  obtain ⟨_, b2_iss_le, _, _, _, b6_span, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hm, _⟩ :=
    hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_r0
  obtain ⟨pre, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hinc_mem : inc ∈ cs nmId := List.mem_of_getLast? hlast
  obtain ⟨now1, hsc, hnow1⟩ := step_clock_ex mem s now
  have hle : s.clock.val ≤ now1.val := by omega
  obtain ⟨ans, t_rows, b, hcl_host, o, hrow', -, -, hmat⟩ :=
    TcpLayerTopCloseSpec.host_close_spec mem laws.rows { s with clock := now1 } now1 nm
  have hcall := api_close s now nm data out hsc hcl_host
  rw [hrow] at hrow'
  obtain rfl : o = some r := Result.ok_injective hrow'.symm
  obtain ⟨res, r1, hc_cl, hset, hb, hok_ans, -⟩ := hmat r rfl hgen
  obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
  rw [← hXdef] at hc_cl
  obtain ⟨res', r1', hc_cl', -, -, -, -, -, hsr_cw_sp, hest_sp⟩ :=
    TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
  rw [hc_cl] at hc_cl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc_cl')
  have hX := now_bump r now1
  rw [← hXdef] at hX
  have hXle : X.val ≤ now1.val := hX.2 (Nat.le_trans (hc.row_now_le _ r hslI) hle)
  set s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := b }
  set t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have ht_eq : t = now1.val := by
    show max now.val ((tcpHostForm config.receive_bytes key).latest l) = now1.val
    rw [← hc.clock_eq, hnow1]; omega
  have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ t := Nat.le_max_right _ _
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta =>
    Nat.le_trans (hc.host_time_le e he ta hta) (by omega)
  have htr_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    entries_time_le_of_host hreads hm.in_names hinc_mem hhost_le
  obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
      (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
      ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
    intro c0 e0 h0 he0 x hx
    simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h0 x hx
    · exact he0
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r') := by
    rintro j r' ⟨n, hn, hj, hrj⟩
    rw [show s'.rows = t_rows from rfl, hset.2 j] at hrj
    by_cases hji : j = nm.row
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inl ⟨hji, Option.some.inj (Result.ok_injective hrj.symm)⟩
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inr ⟨hji, ⟨n, by rw [← hset.1]; exact hn, hj, hrj⟩⟩
  have hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 → SlotSome mem s' j r0 := by
    rintro j r0 hne ⟨n, hn, hj, hrj⟩
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hj,
      by rw [show s'.rows = t_rows from rfl, hset.2 j]; simp only [hne, ↓reduceIte]; exact hrj⟩
  have hslotI' : SlotSome mem s' nm.row r1 := by
    obtain ⟨n, hn, hi, _⟩ := hslI
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hi,
      by rw [show s'.rows = t_rows from rfl, hset.2 nm.row]; simp⟩
  have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
  have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
    intro j r0 hji hid
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid))
  have hnoclose : (entries inc.log).any Entry.closeCall = false := by
    cases h0 : (entries inc.log).any Entry.closeCall with
    | false => rfl
    | true => exact absurd hfin_none ((hm.fin_called_iff hft_r0).mpr h0)
  have hft_r : HasFourTuple r.state := by
    rcases hsync_st with hst | hst | hst <;> simp [HasFourTuple, hst]
  have hph_ns : phase inc.agreed inc.proto ≠ .start ∧ phase inc.agreed inc.proto ≠ .synSent := by
    rw [hm.phase_eq]
    rcases hsync_st with hst | hst | hst <;> simp [rowPhase, hst]
  -- Extract `r1` characterization uniformly across `SynReceived` / `Established` (`Off`/`On`) / `CloseWait`
  have hres_ok : res = .Ok () := by
    rcases hsync_st with hst | hst | hst
    · exact (hsr_cw_sp hfin_none (Or.inl hst)).1
    · exact (hest_sp hfin_none hst).1
    · exact (hsr_cw_sp hfin_none (Or.inr hst)).1
  have hans_taken : ans = .Taken := hok_ans hres_ok
  subst hans_taken
  have hr1_shape :
      ∃ (tm1 : conn.Timers) (ka1 ut1 : U64),
        r1 = { r with
          now := X,
          owes := true,
          changed := true,
          incarnation := { r.incarnation with
            cold_mask := TcpLayerTopCloseSpec.closeIwMask r,
            state := TcpLayerTopCloseSpec.finQueuedState r.state,
            send := { r.send with fin := conn.Fin.Queued },
            timers := tm1,
            keep_alive_at := ka1,
            user_timeout_at := ut1 } } ∧
        tm1.retransmit = r.timers.retransmit ∧
        tm1.ack = r.timers.ack ∧
        tm1.time_wait = r.timers.time_wait ∧
        tm1.persist = r.timers.persist ∧
        tm1.wake.val = min tm1.retransmit.val
          (min tm1.ack.val (min tm1.time_wait.val (min tm1.persist.val tm1.idle.val))) ∧
        (tm1.idle ≠ seq.FAR →
          IdleEligibleOrUserTimeoutActive r1 ∧
          ∃ t_arm, t_arm ≤ X.val ∧ t_arm < tm1.idle.val) := by
    rcases hsync_st with hst | hst | hst
    · obtain ⟨_, hr1_eq⟩ := hsr_cw_sp hfin_none (Or.inl hst)
      refine ⟨r.timers, r.keep_alive_at, r.user_timeout_at,
        by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = r.state by rw [hst]; rfl]; exact hr1_eq,
        rfl, rfl, rfl, rfl, hnb.timers_wake_eq nm.row r hslI, fun hne0 => ?_⟩
      obtain ⟨hel, t_arm, ht_le, ht_lt⟩ := hnb.idle_positive_and_eligible nm.row r hslI hne0
      refine ⟨?_, t_arm, Nat.le_trans ht_le hX.1, ht_lt⟩
      rw [hr1_eq]; exact hel
    · obtain ⟨_, hoff, hon⟩ := hest_sp hfin_none hst
      cases hi : r.idle with
      | Off =>
        have hr1_eq := hoff hi
        refine ⟨r.timers, r.keep_alive_at, r.user_timeout_at,
          by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = conn.State.FinWait1 by rw [hst]; rfl]; exact hr1_eq,
          rfl, rfl, rfl, rfl, hnb.timers_wake_eq nm.row r hslI, fun hne0 => ?_⟩
        obtain ⟨hel, _⟩ := hnb.idle_positive_and_eligible nm.row r hslI hne0
        have := hel.1; rw [hi] at this; cases this
      | On =>
        obtain ⟨w, hwv, hr1_eq⟩ := hon hi
        have hfut_eq : TcpLayerTopCloseSpec.finWait1UserTimeout { r with now := X } =
            TcpLayerTopCloseSpec.finWait1UserTimeout r := rfl
        rw [hfut_eq] at hwv hr1_eq
        refine ⟨{ r.timers with idle := TcpLayerTopCloseSpec.finWait1UserTimeout r, wake := w },
          seq.FAR, TcpLayerTopCloseSpec.finWait1UserTimeout r,
          by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = conn.State.FinWait1 by rw [hst]; rfl]; exact hr1_eq,
          rfl, rfl, rfl, rfl, hwv, fun hne0 => ?_⟩
        have hft_wf := hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_r
        have hout_le : r.outstanding_since.val ≤ X.val :=
          Nat.le_trans hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hX.1
        have hlh_le : r.last_heard.val ≤ X.val :=
          Nat.le_trans hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hX.1
        have hnb_fw := arm_idle_finWait1_notBefore (c := r) (now1 := X) hi
          hwfI.2.2.2.2.2.2.2.2.2.2.2.1 hout_le hlh_le b2_iss_le hne0
        refine ⟨?_, hnb_fw.2⟩
        rw [hr1_eq]; exact hnb_fw.1
    · obtain ⟨_, hr1_eq⟩ := hsr_cw_sp hfin_none (Or.inr hst)
      refine ⟨r.timers, r.keep_alive_at, r.user_timeout_at,
        by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = r.state by rw [hst]; rfl]; exact hr1_eq,
        rfl, rfl, rfl, rfl, hnb.timers_wake_eq nm.row r hslI, fun hne0 => ?_⟩
      obtain ⟨hel, t_arm, ht_le, ht_lt⟩ := hnb.idle_positive_and_eligible nm.row r hslI hne0
      refine ⟨?_, t_arm, Nat.le_trans ht_le hX.1, ht_lt⟩
      rw [hr1_eq]; exact hel
  obtain ⟨tm1, ka1, ut1, hr1_eq', htm_rto, htm_ack, htm_tw, htm_per, htm_wake, htm_idle⟩ := hr1_shape
  have hst1_cases : r1.state = .SynReceived ∨ r1.state = .FinWait1 ∨ r1.state = .CloseWait := by
    rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst]
  have hst1_ne_cl : r1.state ≠ .Closed := by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0]
  have hft_r1 : HasFourTuple r1.state := by rcases hst1_cases with h0 | h0 | h0 <;> simp [HasFourTuple, h0]
  have hgen1 : r1.generation = r.generation := by rw [hr1_eq']
  have hrep_eq : r1.reports = r.reports := by rw [hr1_eq']
  have hb_eq : b = s.reports_owed := by rw [hb, hrep_eq]; exact reports_owed_keep hrel hrow
  -- 1-step RFC extension `[.user t .close]`
  have htr_ev_le : ∀ ev ∈ inc.proto, ev.time ≤ t := by
    intro ev hev
    obtain ⟨en, hen, heq⟩ := List.mem_filterMap.mp hev
    have hteq : ev.time = en.time := by
      cases en with
      | sent tx m => simp [Entry.event?] at heq; subst heq; rfl
      | received rx m => simp [Entry.event?] at heq; subst heq; rfl
      | wire w => simp [Entry.event?] at heq; subst heq; rfl
      | user t0 uc => cases uc <;> simp [Entry.event?] at heq; subst heq; rfl
      | _ => simp [Entry.event?] at heq
    rw [hteq]; exact htr_le en hen
  have hstate_r := hm.state_sync hft_r
  have hvalid1 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log) ++ [.closeRequested t]) :=
    validTraceUntimed_snoc_closeRequested (tcpLocalConfigOf config.receive_bytes) key net 0
      inc.agreed inc.proto t htr_inc.2.2.2.2.1 htr_ev_le hm.not_ended hm.not_awaiting_rst
      hm.not_pending_abort
      (fun ⟨hla, _⟩ => by
        have h0 := hstate_r.2.2.1
        rcases hsync_st with hst | hst | hst <;> (rw [hst] at h0; rw [hla] at h0; cases h0))
      (fun ⟨htw, _⟩ => by
        have h0 := hstate_r.1
        rcases hsync_st with hst | hst | hst <;> (rw [hst] at h0; rw [htw] at h0; cases h0))
  obtain ⟨htr1, hno1⟩ :=
    endpoint_snoc_close_sync (tcpLocalConfigOf config.receive_bytes) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t
      htr_inc hm.no_pending_obl htr_le hvalid1 (hm.live_sync hft_r).1 hnoclose hph_ns.1 hph_ns.2
  set e1 : Ev Msg := .entry (.user t .close)
  set x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
  set inc1 := TcpLayerTopRecoverable.extendLast inc e1
  set cs' := TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1
  set es : List (CallsEv Msg) := [.host (.conn nmId x1)]
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1].map (HostEv.conn nmId) := by
    rw [toHostLog_append]; rfl
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.user t .close] :=
    entries_extendLast_entry inc (.user t .close)
  have hinc1_proto : inc1.proto = inc.proto ++ [.closeRequested t] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.closeRequested t]
    rw [hinc1_ent, proj_snoc_close_user]
  have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, hev1, by rw [hinc1_ent]; exact htr1⟩
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
      (fun _ _ h => by dsimp [e1] at h; cases h)
      (fun _ h => by dsimp [e1] at h; cases h)
      (by rw [hinc1_proto, sndState_snoc_closeRequested]) hinc1_ok
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [hhost_eq]
    exact TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
      (tagOk_none inc.pair (.user t .close) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun h => by rw [show inc1.toConn.proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
        ended_snoc_closeRequested, hm.not_ended] at h; cases h)
      (stateOf_same_phase_tcbs pre inc e1 _
        (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
          phase_snoc_closeRequested])
        (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
          ended_snoc_closeRequested]; exact hm.not_ended)
        hm.not_ended
        (fun _ _ _ _ h => by dsimp [e1] at h; cases h)
        (fun _ _ h => by dsimp [e1] at h; cases h))
      hinc1_ok hre1
  -- `owedState`, `pendingReports`, `NonDecreasing`, `Kept`
  obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
  have host' : owedState (l ++ es) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ es) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hnd_es : NonDecreasing (l ++ es) := by
    have := nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := t)
      (by simpa using hc.non_decreasing) rfl
      (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
      (fun _ h => by cases h)
    simpa [es] using this
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es)
      (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) := by
    obtain ⟨⟨_, _, _, _, hicmp, _⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR1⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
      unmatchedIcmpOk_append hicmp (by simp [es]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, e1, TcpProtoSpec.Ev.below]
    · rw [List.flatMap_append, hab_k, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, e1, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
    · have hups : ups (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) =
          ups h ++ [.answer (.Taken, out)] := by simp only [ups, List.filterMap_append]; rfl
      have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeUp l ++ [.user nmId .taken] := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, e1, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
      rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
    · have hdowns : downs (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) = downs h := by
        simp only [downs, List.filterMap_append]; simp [Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1]
      rw [hdowns, hmade]; exact hd
  have hlat' : (tcpHostForm config.receive_bytes key).latest (l ++ es) = t := by
    rw [TcpLayerTopCloseLog.latest_append, latest_single]
    exact Nat.max_eq_right hlt
  have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
    rw [← ht_eq, hhost_eq]
    intro e he ta hta
    rw [List.mem_append, List.map_singleton, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le e h0 ta hta
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hcs'_nm : cs' nmId = pre ++ [inc1] := by
    simp [cs', TcpLayerTopRecoverable.csSnoc, inc1]
  have hrmi_r1 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId nm.row r1) r1 inc1 := by
    have hid1 : slotRecordId nm.row r1 = nmId := by
      show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
    rw [hid1]
    have hph1 : rowPhase r1 = rowPhase r := by
      rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;> simp [rowPhase, TcpLayerTopCloseSpec.finQueuedState, hst]
    have hst1_ne_ss : r1.state ≠ .SynSent := by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0]
    have hr_ne_ss : r.state ≠ .SynSent := by rcases hsync_st with h0 | h0 | h0 <;> simp [h0]
    exact {
      in_names := by rw [hhost_eq, TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names
      not_ended := by rw [hinc1_proto, ended_snoc_closeRequested]; exact hm.not_ended
      not_awaiting_rst := by rw [hinc1_proto, awaitingRstClose_snoc_closeRequested]; exact hm.not_awaiting_rst
      not_pending_abort := by rw [hinc1_proto]; exact pendingAbort_snoc_closeRequested inc.agreed inc.proto t
      no_abort_call := by rw [hinc1_ent, List.any_append]; simp [hm.no_abort_call, Entry.abortCall]
      no_owed_rst := by rw [hinc1_proto, owedReplies_snoc_closeRequested]; exact hm.no_owed_rst
      no_pending_obl := by rw [hinc1_ent]; exact hno1
      sent_le_now := fun t0 ht0 => by
        rw [hinc1_proto, bytesSent_snoc_closeRequested, bytesSent_snoc_closeRequested]
        rw [hr1_eq'] at ht0 ⊢
        rw [hm.sent_le_now t0 (Nat.le_trans hX.1 ht0), hm.sent_le_now X.val hX.1]
      pair_eq := fun _ => by rw [hr1_eq']; exact hm.pair_eq hft_r
      phase_eq := by rw [hinc1_proto, phase_snoc_closeRequested, hph1]; exact hm.phase_eq
      listening_eq := by
        rw [hinc1_ent, listening_snoc_close, hm.listening_eq]
        rcases hsync_st with hst | hst | hst <;>
          simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst]
      listen_sync := fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0)
      syn_sent_syns := fun h0 => absurd h0 hst1_ne_ss
      syn_recv_passive := fun hsr1 => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hinc1_proto, passiveOpen_snoc_closeRequested, hr1_eq']
        exact hm.syn_recv_passive hsr0
      syn_recv_reopened := fun hsr1 hre => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hr1_eq']; exact hm.syn_recv_reopened hsr0 hre
      syn_recv_listen_carried := fun hsr1 hop hftw => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hr1_eq'] at hop hftw ⊢
        have hinc1_log : inc1.log = inc.log ++ [.entry (.user t .close)] := by
          show inc.carried ++ (inc.own ++ [e1]) = (inc.carried ++ inc.own) ++ [.entry (.user t .close)]
          rw [List.append_assoc]
        have hsp_eq : startPrefix inc1.agreed inc1.log = startPrefix inc.agreed inc.log := by
          have hag1 : inc1.agreed = inc.agreed := rfl
          unfold startPrefix
          rw [hag1, hinc1_log]
          have hlen_eq : (inc.log ++ [Ev.entry (.user t .close)]).length = inc.log.length + 1 := by simp
          rw [hlen_eq, List.range_succ, List.filter_append]
          have hlast_false : (phase inc.agreed (proj (entries ((inc.log ++ [Ev.entry (.user t .close)]).take
              (inc.log.length + 1)))) == Phase.start) = false := by
            have htk : (inc.log ++ [Ev.entry (.user t .close)]).take (inc.log.length + 1) =
                inc.log ++ [Ev.entry (.user t .close)] := List.take_of_length_le (by simp)
            rw [htk, ← hinc1_log]
            change (phase inc.agreed inc1.proto == Phase.start) = false
            rw [hinc1_proto, phase_snoc_closeRequested, hm.phase_eq]
            unfold rowPhase; rw [hsr0]; rfl
          have hfil_last : ([inc.log.length + 1].filter fun n =>
              phase inc.agreed (proj (entries ((inc.log ++ [Ev.entry (.user t .close)]).take n))) == Phase.start) = [] := by
            simp [hlast_false]
          rw [hfil_last, List.append_nil]
          have hfil_eq : (List.range (inc.log.length + 1)).filter (fun n =>
                phase inc.agreed (proj (entries ((inc.log ++ [Ev.entry (.user t .close)]).take n))) == Phase.start) =
              (List.range (inc.log.length + 1)).filter (fun n =>
                phase inc.agreed (proj (entries (inc.log.take n))) == Phase.start) := by
            apply List.filter_congr; intro n hn
            have hnle : n ≤ inc.log.length := by have := List.mem_range.mp hn; omega
            rw [List.take_append_of_le_length hnle]
          rw [hfil_eq]
          have hget_le : (((List.range (inc.log.length + 1)).filter fun n =>
              phase inc.agreed (proj (entries (inc.log.take n))) == Phase.start).getLast?.getD 0) ≤ inc.log.length := by
            cases hgl : ((List.range (inc.log.length + 1)).filter fun n =>
                phase inc.agreed (proj (entries (inc.log.take n))) == Phase.start).getLast? with
            | none => simp
            | some n0 =>
              have := List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1; simp; omega
          exact List.take_append_of_le_length hget_le
        have hlc_eq : listenCarried inc1.agreed inc1.log = listenCarried inc.agreed inc.log := by
          unfold listenCarried
          rw [hsp_eq, hinc1_log]
          have hle : (startPrefix inc.agreed inc.log).length ≤ inc.log.length := by
            unfold startPrefix; simp [List.length_take]
          dsimp only
          rw [List.drop_append_of_le_length hle, List.filter_append]
          simp [isListenerSetting, UserCall.isSetting]
        rw [hlc_eq]
        have hawl : awaitsAt nmId (toHostLog (l ++ es)) = awaitsAt nmId (toHostLog l) := by
          rw [hhost_eq]; exact TcpLayerTopRecoverable.awaitsAt_snoc nmId nmId x1 (toHostLog l) rfl
        rw [hawl]
        exact hm.syn_recv_listen_carried hsr0 hop hftw
      agreed_scaling_sync := fun _ _ => by
        rw [hinc1_proto, peerSyns_snoc_closeRequested, hr1_eq']
        exact hm.agreed_scaling_sync hft_r hr_ne_ss
      agreed_sack_sync := fun _ _ _ => by
        rw [hinc1_proto, TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h),
          TcpLayerTopInv.ourSyns_snoc_nonSent_keep _ _ (fun _ h => by cases h), hr1_eq']
        exact hm.agreed_sack_sync hft_r hr_ne_ss
          (by rcases hsync_st with h | h | h <;> rw [h] <;> intro h' <;> cases h')
      repair_sack_sync := fun _ => by rw [hr1_eq']; exact hm.repair_sack_sync hft_r
      live_sync := fun _ => ⟨by rw [hinc1_ent, connectionLive_snoc_close]; exact (hm.live_sync hft_r).1,
        fun hss1 => by
          exfalso; rcases hsync_st with hst | hst | hst <;> simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst] at hss1⟩
      state_sync := fun _ => by
        rw [hinc1_proto, ourFinAcked_snoc_closeRequested]
        obtain ⟨htw, hcl0, hla, hofa⟩ := hm.state_sync hft_r
        have hnfa0 : ourFinAcked inc.agreed inc.proto = false := by
          rcases hsync_st with hst | hst | hst <;> (rw [hst] at hofa; exact hofa)
        have htw1 : timeWait inc.agreed (inc.proto ++ [.closeRequested t]) = false :=
          timeWait_snoc_closeRequested_of_not_ourFinAcked inc.agreed inc.proto t hnfa0
        have hcl1 : closing inc.agreed (inc.proto ++ [.closeRequested t]) = false :=
          closing_snoc_closeRequested_of_not_closing inc.agreed inc.proto t
            (by rcases hsync_st with hst | hst | hst <;> (rw [hst] at hcl0; exact hcl0))
            hnfa0
        have hla1 : lastAck inc.agreed (inc.proto ++ [.closeRequested t]) = false := by
          unfold lastAck
          rw [ourFinSeq_snoc_closeRequested, (hm.fin_sent_iff hft_r).2 (Or.inl hfin_none)]
          simp
        rcases hsync_st with hst | hst | hst <;>
          simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst] at htw hcl0 hla hofa ⊢ <;>
          exact ⟨htw1, hcl1, hla1, hofa⟩
      fin_called_iff := fun _ => by
        rw [hinc1_ent, List.any_append, hr1_eq']; simp [Entry.closeCall]
      fin_in_closing := fun _ => by rw [hr1_eq']; simp
      fin_sent_iff := fun _ => by
        rw [hinc1_proto, ourFinSeq_snoc_closeRequested]
        refine ⟨(fun at' h0 => by rw [hr1_eq'] at h0; cases h0),
          fun _ => (hm.fin_sent_iff hft_r).2 (Or.inl hfin_none)⟩
      snd_sync := fun _ hlt0 => by
        rw [hinc1_proto, sndState_snoc_closeRequested,
          TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]; rw [hr1_eq'] at hlt0 ⊢
        have h0 := hm.snd_sync hft_r hlt0
        have hntw : r.state ≠ .TimeWait := by rcases hsync_st with hst | hst | hst <;> simp [hst]
        exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1,
          fun _ => h0.2.2.2.2.2.1 hntw, fun _ => h0.2.2.2.2.2.2 hntw⟩
      unsent_syn_no_syns := fun _ heq0 => by
        rw [hinc1_proto, ourSyns_snoc_closeRequested,
          TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]; rw [hr1_eq'] at heq0 ⊢
        exact hm.unsent_syn_no_syns hft_r heq0
      rcv_sync := fun _ _ => by
        rw [hinc1_proto, receiveState_snoc_closeRequested, peerFinSeq_snoc_closeRequested,
          sentAcks_snoc_closeRequested, hr1_eq']
        exact hm.rcv_sync hft_r hr_ne_ss
      rx_ack_window_sync := fun _ => by
        rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact hm.rx_ack_window_sync hft_r
      rx_urgent_sync := fun _ _ hnf => by
        rw [hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvUpOffset_snoc_closeRequested, hr1_eq']
        rw [hr1_eq'] at hnf
        exact hm.rx_urgent_sync hft_r hr_ne_ss hnf
      early_above_next := fun _ => by
        rw [hr1_eq']; exact hm.early_above_next hft_r
      kept_fin_backed := fun _ => by
        rw [hr1_eq']; exact hm.kept_fin_backed hft_r
      rx_urgent_floor := fun _ _ hnf => by
        rw [hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvUpOffset_snoc_closeRequested, hr1_eq']
        rw [hr1_eq'] at hnf
        exact hm.rx_urgent_floor hft_r hr_ne_ss hnf
      agreed_sync := fun _ _ => by
        rw [hinc1_proto, established_snoc_closeRequested, crossingSyns_snoc_closeRequested,
          crossingOptionsSettled_snoc_closeRequested, hr1_eq']
        exact hm.agreed_sync hft_r hr_ne_ss
      our_syns_ws := by
        rw [hinc1_proto, crossingSyns_snoc_closeRequested, ourSyns_snoc_closeRequested]
        exact hm.our_syns_ws
      crossing_offers := fun _ he hcr hst => by
        rw [hinc1_proto, established_snoc_closeRequested] at he
        rw [hinc1_proto, crossingSyns_snoc_closeRequested] at hcr
        rw [hinc1_proto, crossingOptionsSettled_snoc_closeRequested] at hst
        rw [hinc1_proto, ourSyns_snoc_closeRequested, peerSyns_snoc_closeRequested, hr1_eq']
        exact hm.crossing_offers hft_r he hcr hst
      ts_sync := fun _ hts0 => by
        rw [hinc1_proto, tsState_snoc_closeRequested]
        have hbs : ∀ t0, bytesSent (inc.proto ++ [.closeRequested t]) t0 = bytesSent inc.proto t0 :=
          fun t0 => bytesSent_snoc_closeRequested inc.proto t t0
        rw [hr1_eq'] at hts0 ⊢
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hm.ts_sync hft_r hts0
        refine ⟨fun _ => t1 hr_ne_ss, t2, Nat.le_trans t3 hX.1,
          fun t0 => by rw [hbs]; split_ifs with hz
                       · simpa [hz] using t4 t0
                       · rw [hbs]; simpa [hz] using t4 t0,
          by rw [hbs]; split_ifs with hz
             · simpa [hz] using t5
             · rw [hbs]; simpa [hz] using t5,
          fun t0 ht0 => by rw [hbs]; split_ifs with hz
                           · simpa [hz] using t6 t0 ht0
                           · rw [hbs]; simpa [hz] using t6 t0 ht0,
          fun tc htc => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t7 tc htc
        exact ⟨h1, h2, h3, fun hinv => by
          have h4' := h4 hinv; have := hX.1
          dsimp only [conn.Conn.recv_cold] at h4' ⊢; omega, h5, h6⟩
      settings_sync := by
        rw [hinc1_ent, nagleOn_snoc_close, cubicOn_snoc_close, r2Now_snoc_close,
          userTimeoutNow_snoc_close, keepAliveNow_snoc_close, reportsOn_snoc_close,
          diffservNow_snoc_close, ttlNow_snoc_close, openedPassively_snoc_close, hr1_eq']
        exact hm.settings_sync
      cubic_sync := by
        unfold rowCubicSync
        intro _ _ active
        rw [hr1_eq'] at active ⊢
        rw [hinc1_proto, established_snoc_closeRequested, hinc1_ent,
          cubicCaBounds_snoc_quiet _ _ (.user t .close)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)]
        have notTimeWait : r.state ≠ .TimeWait := by
          rcases hsync_st with state | state | state <;> simp [state]
        exact hm.cubic_sync hft_r notTimeWait active
      cong_sync := fun _ hest => by
        rw [hinc1_proto, established_snoc_closeRequested] at hest
        have previous := hm.cong_sync hft_r hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := previous
        have hrep : rowRepairHistory r1 inc1 :=
          rowRepairHistory_append [Entry.user t .close] h14 hinc1_ent rfl
            (le_of_eq (by rw [hr1_eq'])) (le_of_eq (by rw [hr1_eq'])) (Or.inl (by rw [hr1_eq']))
            (by rw [hr1_eq']) (by rw [hr1_eq'])
            (fun _ => by rcases hsync_st with hst | hst | hst <;> rw [hst] <;> intro h <;> cases h)
            (fun j x m hj => by cases j <;> simp at hj)
            (fun j t' cv pc hj => by cases j <;> simp at hj)
        refine ⟨by rw [hinc1_ent, congestionNow_snoc_close, hr1_eq']; exact h1,
          by rw [hr1_eq']; exact h2, by rw [hr1_eq']; exact h3,
          by rw [hinc1_ent, dupAcks_snoc_close, hr1_eq']; exact h4,
          by rw [hinc1_ent, dupAcks_snoc_close, hr1_eq']; exact h5,
          by rw [hinc1_ent, inRecovery_snoc_close, lossEpisode_snoc_close, hr1_eq']; exact h6,
          by rw [hinc1_ent, inRecovery_snoc_close, lossEpisode_snoc_close]; exact h7,
          fun ep hep => ?_,
          by rw [hinc1_ent, rtoRecoveryPoint_snoc_close, hr1_eq']; exact h9,
          by rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact h10,
          by rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact h11,
          by rw [hinc1_ent, lossEpisode_snoc_close, hr1_eq']; exact h12,
          fun i s0 n hi hget hss y hy1 hy2 hocc => ?_, hrep⟩
        · rw [hinc1_ent, lossEpisode_snoc_close] at hep
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h8 ep hep
          rw [hr1_eq', hinc1_ent]
          exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.user t .close])
            (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
            e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
        · rw [hr1_eq'] at hy1 hy2
          rw [hinc1_ent] at hi hget hss ⊢
          have hilt : i < (entries inc.log).length := by
            simp only [List.length_append, List.length_singleton] at hi
            by_contra hge
            have hieq : i = (entries inc.log).length := by omega
            subst hieq; simp at hget
          rw [List.getElem?_append_left hilt] at hget
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
          have hbase := h13 i s0 n hilt hget hss y hy1 hy2 hocc
          have hlen_sub : (entries inc.log ++ [Entry.user t .close]).length - 1 = (entries inc.log).length := by simp
          have hlen_succ : (entries inc.log ++ [Entry.user t .close]).length = (entries inc.log).length + 1 := by simp
          have hsum_gen : ∀ (n : Nat) (f g : Nat → Nat) (p1 p2 : Nat → Bool),
              f n = 0 → (∀ k < n, f k = g k) → (∀ k < n, p1 k = p2 k) →
              (((List.range (n + 1)).filter p1).map f).sum = (((List.range n).filter p2).map g).sum := by
            intro n f g p1 p2 hlast hfg hp
            rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
            have htail : (([n].filter p1).map f).sum = 0 := by
              cases hp1 : p1 n <;> simp [hp1, hlast]
            rw [htail, Nat.add_zero]
            congr 1
            have hfil : (List.range n).filter p1 = (List.range n).filter p2 :=
              List.filter_congr fun k hk => hp k (List.mem_range.mp hk)
            rw [hfil]
            exact List.map_congr_left fun k hk => hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
          have hfm_gen : ∀ (n : Nat) (f g : Nat → Option Nat) (p1 p2 : Nat → Bool),
              f n = none → (∀ k < n, f k = g k) → (∀ k < n, p1 k = p2 k) →
              ((List.range (n + 1)).filter p1).filterMap f = ((List.range n).filter p2).filterMap g := by
            intro n f g p1 p2 hlast hfg hp
            rw [List.range_succ, List.filter_append, List.filterMap_append]
            have htail : ([n].filter p1).filterMap f = [] := by
              cases hp1 : p1 n <;> simp [hp1, hlast]
            rw [htail, List.append_nil]
            have hfil : (List.range n).filter p1 = (List.range n).filter p2 :=
              List.filter_congr fun k hk => hp k (List.mem_range.mp hk)
            rw [hfil]
            have hcongr : ∀ (xs : List Nat), (∀ k ∈ xs, f k = g k) → xs.filterMap f = xs.filterMap g := by
              intro xs; induction xs with
              | nil => intro _; rfl
              | cons a rest ih =>
                intro h; simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]
                cases g a <;> simp [ih fun k hk => h k (List.mem_cons_of_mem _ hk)]
            exact hcongr _ fun k hk => hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
          have hmax_eq : maxSmssInRange (entries inc.log ++ [Entry.user t .close]) i
                ((entries inc.log ++ [Entry.user t .close]).length - 1) =
              maxSmssInRange (entries inc.log) i ((entries inc.log).length - 1) := by
            unfold maxSmssInRange
            rw [hlen_sub, hlen_succ]
            congr 1
            exact hfm_gen (entries inc.log).length _ _ _ _
              (by simp)
              (fun k hk => by rw [List.getElem?_append_left hk])
              (fun k hk => by simp only [decide_eq_decide]; omega)
          dsimp only
          rw [hmax_eq, hlen_sub, hlen_succ, hr1_eq']
          have hca_eq := hsum_gen (entries inc.log).length
            (fun k => match (entries inc.log ++ [Entry.user t .close])[k]?,
                congestionNow ((entries inc.log ++ [Entry.user t .close]).take k) with
              | some (Entry.congestion _ c), some pc =>
                if cubicOn ((entries inc.log ++ [Entry.user t .close]).take k) = false ∧
                   pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth inc1.agreed ((entries inc.log ++ [Entry.user t .close]).take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0)
            (fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
              | some (Entry.congestion _ c), some pc =>
                if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth inc.agreed ((entries inc.log).take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0)
            (fun k => decide (i < k ∧ k ≤ (entries inc.log).length))
            (fun k => decide (i < k ∧ k ≤ (entries inc.log).length - 1))
            (by simp)
            (fun k hk => by
              rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]; rfl)
            (fun k hk => by simp only [decide_eq_decide]; omega)
          exact ⟨fun hy => hca_eq.trans (hbase.1 hy), fun hy => hca_eq.symm ▸ hbase.2 hy⟩
      ecn_sync := fun _ => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hm.ecn_sync hft_r
        have hr_ne_tw : r.state ≠ .TimeWait := by rcases hsync_st with hst | hst | hst <;> simp [hst]
        -- CLOSE queues the FIN (`Fin::Queued`): no FIN is sent, the data end stays SND.MAX.
        have hde1 : TcpLayerTier1.eceDataEnd r1.send = TcpLayerTier1.eceDataEnd r.send := by
          rw [hr1_eq']
          unfold TcpLayerTier1.eceDataEnd
          rw [hfin_none]
        refine ⟨by rw [hinc1_proto, ectEver_snoc_closeRequested, hr1_eq']; exact e1,
          by rw [hinc1_proto, ecnMayMark_snoc_closeRequested, hr1_eq']; exact e2,
          by rw [hinc1_proto, ecnRequired_snoc_closeRequested, peerSyn_snoc_closeRequested, hr1_eq']; exact e3,
          by rw [hinc1_proto, eceOn_snoc_closeRequested, hr1_eq']; exact e4,
          by rw [hinc1_proto, cwrPending_snoc_closeRequested, hr1_eq']; exact e5,
          by rw [hinc1_proto, ectEver_snoc_closeRequested, cwrPending_snoc_closeRequested, hr1_eq']; exact e6,
          fun hlt0 => by
            rw [hinc1_ent, reducedThisWindow_snoc_close]; rw [hde1] at hlt0; rw [hr1_eq'] at hlt0
            exact e7 hlt0,
          fun _ i x m hi hact hece hmay hred c hc hcwnd hno_tim => ?_,
          by
            rw [hinc1_ent, hinc1_proto, lastReductionOffset_snoc_close, sentNew_snoc_close,
              ackedStreamOffset_snoc_closeRequested, hde1, hr1_eq']
            obtain ⟨e10a, e10b, e10c⟩ := e10
            -- CLOSE keeps the agreed ECN and moves the state to SYN-RECEIVED, FIN-WAIT-1 or
            -- CLOSE-WAIT, never SYN-SENT: the old guard covers the new one.
            refine ⟨e10a, e10b, fun g off hoff => ?_⟩
            have hg : r.agreed.ecn = .On ∨ r.state = .SynSent := g.imp_right (fun h => by
              exfalso
              rcases hsync_st with hst | hst | hst <;>
                simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h)
            rw [lastReductionOffset_snoc_close] at hoff
            rw [sentNew_snoc_close]
            exact e10c hg off hoff⟩
        rw [hinc1_ent] at hi hmay hred hc hno_tim ⊢
        have hilt : i < (entries inc.log).length := by
          have hlt' := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlt'
          by_contra hge
          have hieq : i = (entries inc.log).length := by omega
          subst hieq; simp at hi
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hred hc
        have hno_tim0 : ∀ j, i < j → j < (entries inc.log).length → ∀ e',
            (entries inc.log)[j]? = some e' → e'.ecnHoldExpiry? = none :=
          fun j hij hjlt e' hj => hno_tim j hij (by simp; omega) e' (by rwa [List.getElem?_append_left hjlt])
        have hbase := e9 hr_ne_tw i x m hi hact hece hmay hred c hc hcwnd hno_tim0
        have hrto_eq : rtoAtReaction tcpEndpointConfig.rto inc1.agreed
            (entries inc.log ++ [Entry.user t .close]) i =
            rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i := by
          unfold rtoAtReaction
          have hre := reactionEnd_snoc_nonReaction (entries inc.log) (Entry.user t .close) rfl hilt
          have hle := TcpLayerTopHandshakeUserTrace.reactionEnd_le_length (entries inc.log) hilt
          rw [hre, List.take_append_of_le_length hle]; rfl
        rw [hrto_eq, hr1_eq', htm_rto]
        exact hbase
      owed_sync := fun _ r0 hr0 => by
        rw [hinc1_proto, owedReplies_snoc_closeRequested] at hr0
        rw [hr1_eq']; exact hm.owed_sync hft_r r0 hr0
      syn_recv_not_resumed := fun hsr1 => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        exact hm.syn_recv_not_resumed hsr0
      syn_recv_crossing_offer := fun hsr1 hcr1 => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hr1_eq'] at hcr1
        intro hpo
        rw [hinc1_proto, ourSyns_snoc_closeRequested] at hpo
        rw [hinc1_proto, ourSyns_snoc_closeRequested, hr1_eq']
        exact hm.syn_recv_crossing_offer hsr0 hcr1 hpo
      path_room := fun e he t0 n0 hpm => by
        rw [hinc1_proto, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hm.path_room e he t0 n0 hpm
        · rcases hpm with h0 | h0 <;> cases h0
      syn_unacked_no_text := fun _ huna hfw => by
        rw [hr1_eq'] at huna hfw
        exfalso
        have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 hfw
      receive_mss_ok := fun _ => by rw [hr1_eq']; exact hm.receive_mss_ok hft_r
      syn_ack_peer_sync := fun _ hst_or huna => by
        rw [hr1_eq'] at huna ⊢
        have hsr : r.state = .SynReceived := by
          have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
          rcases hsync_st with hst | hst | hst <;> simp [hst] at h0 ⊢
        have hps_eq : peerSyn inc1.proto = peerSyn inc.proto := by
          rw [hinc1_proto]; unfold peerSyn; rw [rxs_snoc_closeRequested]
        rw [hps_eq]
        exact hm.syn_ack_peer_sync hft_r (Or.inl hsr) huna
      ecn_setup_syn_ack := fun _ hecn huna => by
        rw [hr1_eq'] at hecn huna
        rw [hinc1_proto, peerSyns_snoc_closeRequested]
        exact hm.ecn_setup_syn_ack hft_r hecn huna
      urgent_sync := fun _ => by
        rw [hinc1_ent, urgentEndOffset_snoc_close, hinc1_proto, ackedStreamOffset_snoc_closeRequested, hr1_eq']
        exact hm.urgent_sync hft_r
      alive_sync := fun _ => by
        rw [hinc1_proto, keepAlivesUnanswered_snoc_closeRequested, rxs_snoc_closeRequested,
          lastKeepAliveTime_snoc_closeRequested, probesAnswered_snoc_closeRequested, hr1_eq']
        obtain ⟨count, clocks, answered⟩ := hm.alive_sync hft_r
        have live : r.state ≠ .TimeWait := by rcases hsync_st with h | h | h <;> simp [h]
        exact ⟨count, clocks, fun _ => answered live⟩
      ack_allowance_sync := fun _ _ => by
        rw [hinc1_proto, ackAllowance_snoc_closeRequested, owedReplies_snoc_closeRequested, hr1_eq']
        exact hm.ack_allowance_sync hft_r hr_ne_ss
      ack_timer_unacked := fun _ _ hack => by
        have hack1 : r1.timers.ack = r.timers.ack := by rw [hr1_eq']; exact htm_ack
        have hrecv1 : r1.recv = r.recv := by rw [hr1_eq']
        rw [hrecv1]
        exact hm.ack_timer_unacked hft_r hr_ne_ss (by rwa [hack1] at hack)
      syn_probe_unanswered := fun _ huna => by
        rw [hr1_eq'] at huna ⊢
        exact hm.syn_probe_unanswered hft_r huna
      tw_una_max := fun htw => by
        exfalso
        rw [hr1_eq'] at htw
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at htw
      tw_probe_clear := fun htw => by
        exfalso
        rw [hr1_eq'] at htw
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at htw
      tw_retransmit_clear := fun htw => by
        exfalso
        rw [hr1_eq'] at htw
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at htw
      settings_reads := by
        obtain ⟨o1, o2, o3⟩ := hm.settings_reads
        obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings inc.agreed inc1.agreed
          inc.start.isReopened inc1.start.isReopened (entries inc.log) [.user t .close]
          (by simp [Entry.setting, UserCall.isSetting])
        rw [hinc1_ent, e1, e2, e3, hr1_eq']
        exact ⟨o1, o2, o3⟩
      retrans_sync := fun _ hlt0 => by
        rw [hr1_eq'] at hlt0
        have hiss_lt : r.send.iss.val < r.send.max.val := Nat.lt_of_le_of_lt b2_iss_le hlt0
        have hsnd0 := hm.snd_sync hft_r hiss_lt
        have hout0 : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat r.send.una.val) = true :=
          outstanding_una_of_lt (by rw [hsnd0.1]; rfl) hsnd0.2.1 hsnd0.2.2.1 hlt0 b6_span
        obtain ⟨r1s, r2s, r3s, r4s⟩ := hm.retrans_sync hft_r hlt0
        have huna1 : r1.send.una = r.send.una := by rw [hr1_eq']
        have hag1 : inc1.agreed = inc.agreed := rfl
        refine ⟨by rw [hag1, hinc1_ent, huna1, stalledSince_snoc_close _ _ _ _ hout0, hr1_eq']; exact r1s,
          by rw [hr1_eq']; exact r2s,
          by rw [hag1, hinc1_ent, huna1, TcpLayerTopInv.rtoProbeSince_congr
              (deferredRtoOrigin_snoc_close _ _ _) (probeTransmissions_snoc_close _ _ _ _ hout0),
              hr1_eq']; exact r3s,
          fun hrad hrep => ?_⟩
        rw [hinc1_ent, reportsOn_snoc_close] at hrep
        rw [hr1_eq'] at hrad ⊢
        obtain ⟨k, tk, hss, hreach, hgetk⟩ := r4s hrad hrep
        have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hgetk).1
        exact ⟨k, tk, by rw [hinc1_ent]; exact sameStall_snoc_close inc.agreed (entries inc.log) t _ k hss,
          by rw [hinc1_ent, List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hreach,
          by rw [hinc1_ent, List.getElem?_append_left hklt]; exact hgetk⟩
      rto_sync := fun _ => by
        rw [hinc1_ent, rtoAfter_snoc_close, hr1_eq']; exact hm.rto_sync hft_r
      retrans_timer_ge_lastSend := fun _ hrt_ne hlt0 t0 r0 hls => by
        rw [hinc1_ent, lastSend_snoc_close] at hls
        rw [hr1_eq', htm_rto] at hrt_ne ⊢
        rw [hr1_eq'] at hlt0 hls
        exact hm.retrans_timer_ge_lastSend hft_r hrt_ne hlt0 t0 r0 hls
      last_send_rto := fun _ he y t0 r0 hout hls => by
        rw [hinc1_ent, lastSend_snoc_close] at hls
        rw [hinc1_ent, rtoAfter_snoc_close]
        rw [hinc1_proto, established_snoc_closeRequested] at he
        rw [hinc1_proto, sndState_snoc_closeRequested] at hout
        exact hm.last_send_rto hft_r he y t0 r0 hout hls
      karn_sync := fun _ => by
        obtain ⟨k1, k2⟩ := hm.karn_sync hft_r
        refine ⟨fun hact => ?_, fun hst0 hact i s0 n hi hget hss honce y hy1 hy2 hocc => ?_⟩
        · rw [hr1_eq'] at hact ⊢
          obtain ⟨ha, hb0, i, s0, n, hi, hget, hst_at, hss, honce, hocc⟩ := k1 hact
          refine ⟨ha, hb0, i, s0, n, by rw [hinc1_ent]; simp; omega,
            by rw [hinc1_ent, List.getElem?_append_left hi]; exact hget, hst_at,
            by rw [hinc1_ent, List.take_append_of_le_length (Nat.le_of_lt hi)]; exact hss,
            by rw [hinc1_ent]; exact (sentOnce_snoc_close_iff inc.agreed (entries inc.log) t i hi s0).mpr honce,
            hocc⟩
        · rw [hr1_eq'] at hst0 hact hy1 hy2
          rw [hinc1_ent] at hi hget hss honce ⊢
          have hilt : i < (entries inc.log).length := by
            simp only [List.length_append, List.length_singleton] at hi
            by_contra hge
            have hieq : i = (entries inc.log).length := by omega
            subst hieq; simp at hget
          rw [List.getElem?_append_left hilt] at hget
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
          have honce0 := (sentOnce_snoc_close_iff inc.agreed (entries inc.log) t i hilt s0).mp honce
          rcases k2 hst0 hact i s0 n hilt hget hss honce0 y hy1 hy2 hocc with
            ⟨k, tk, rtt, hik, hklt, hgetk⟩ | ⟨k, evk, hik, hklt, hgetk, hmk⟩
          · exact Or.inl ⟨k, tk, rtt, hik, by simp; omega, by rw [List.getElem?_append_left hklt]; exact hgetk⟩
          · refine Or.inr ⟨k, evk, hik, by simp; omega, by rw [List.getElem?_append_left hklt]; exact hgetk, ?_⟩
            cases evk with
            | lossDetected _ _ | timerExpired _ => exact hmk
            | sent z m =>
              rw [List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hmk
            | _ => exact hmk
      sent_before := fun _ => by rw [hinc1_proto, hr1_eq']; intro y hy1 hy2; rw [sentBefore_snoc_closeRequested]; exact hm.sent_before hft_r y hy1 hy2
      written_eq := fun _ => by
        rw [hinc1_ent, show written (entries inc.log ++ [.user t .close]) = written (entries inc.log) from
          by unfold written; rw [sendStream_snoc_close], sentNew_snoc_close, hr1_eq']
        exact hm.written_eq hft_r
      send_buf_bytes := fun _ => by
        have h0 := hm.send_buf_bytes hft_r
        dsimp only at h0 ⊢
        rw [hfin_none] at h0
        rw [hinc1_ent, sendStream_snoc_close]
        have hts : textStart r1 = textStart r := by unfold textStart; rw [hr1_eq']
        have hbuf : r1.send_buffer = r.send_buffer := by rw [hr1_eq']
        have huna : r1.send.una = r.send.una := by rw [hr1_eq']
        have hiss : r1.send.iss = r.send.iss := by rw [hr1_eq']
        have hfin1 : r1.send.fin = conn.Fin.Queued := by rw [hr1_eq']
        rw [hts, hbuf, huna, hiss, hfin1]; exact h0
      recv_buf_bytes := fun _ _ => by
        have h0 := hm.recv_buf_bytes hft_r hr_ne_ss
        dsimp only at h0 ⊢
        have hag1 : inc1.agreed = inc.agreed := rfl
        unfold peerOctets at h0 ⊢
        rw [hag1, hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvdData_snoc_closeRequested,
          recvOctets_snoc_closeRequested, acceptedBytes_snoc_closeRequested, hr1_eq']
        exact h0
      recv_early_bytes := fun _ _ => by
        rw [hinc1_proto, recvOctets_snoc_closeRequested, acceptedBytes_snoc_closeRequested, hr1_eq']
        exact hm.recv_early_bytes hft_r hr_ne_ss }
  have hwf_r1 : SlotWf laws config cs' (l ++ es) nm.row r1 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _, _, a16⟩ := hwfI
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, _, b26, b27, _, _, _, hgen_pos⟩ := a16 hft_r
    refine ⟨by rw [hr1_eq']; exact a1, by rw [hr1_eq']; exact a2, by rw [hr1_eq']; exact a3,
      by rw [hr1_eq']; exact a4, by rw [hr1_eq']; exact a5, by rw [hr1_eq']; exact a6,
      by rw [hr1_eq']; exact a7, by rw [hr1_eq']; exact a8, by rw [hr1_eq']; exact a9,
      by rw [hr1_eq']; exact a10, by rw [hr1_eq']; exact a11, by rw [hr1_eq']; exact a12,
      by rw [hr1_eq']; exact a13, fun hcl => absurd hcl hst1_ne_cl,
      (fun hlis => by rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0] at hlis; cases hlis)),
      fun _ => ⟨by rw [hr1_eq']; exact b1, by rw [hr1_eq']; exact b2, by rw [hr1_eq']; exact b3,
        by rw [hr1_eq']; exact b4, by rw [hr1_eq']; exact b5, by rw [hr1_eq']; exact b6,
        by rw [hr1_eq']; exact b7, by rw [hr1_eq']; exact b8, by rw [hr1_eq']; exact b9,
        by rw [hr1_eq']; exact b10, by rw [hr1_eq']; exact b11, by rw [hr1_eq']; exact b12,
        by rw [hr1_eq']; exact b13, by rw [hr1_eq']; exact b14, by rw [hr1_eq']; exact b14b,
        by rw [hr1_eq']; exact b15, by rw [hr1_eq']; exact b16, by rw [hr1_eq']; exact b17,
        by rw [hr1_eq']; exact b18, by rw [hr1_eq']; exact b19,
        by rw [hr1_eq']; exact Nat.le_trans b20 hX.1,
        by rw [hr1_eq']; exact Nat.le_trans b20b hX.1,
        by rw [hr1_eq']; exact Nat.le_trans b21 hX.1,
        by rw [hr1_eq']; exact Nat.le_trans b22 hX.1,
        by rw [hr1_eq']; exact b23, by rw [hr1_eq']; exact b24,
        (fun at' h0 => by rw [hr1_eq'] at h0; cases h0),
        by rw [hr1_eq']; exact b26,
        by rw [hr1_eq']; exact b27.imp id (fun h0 => Nat.le_trans h0 hX.1),
        inc1, by rw [show slotRecordId nm.row r1 = nmId from by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1], hcs'_nm]; simp,
        hrmi_r1, by rw [hgen1]; exact hgen_pos⟩⟩
  have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      TcpProtoSpec.crossingSyns c.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro n hn c hc' hnc
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · rw [hinc1_proto, crossingSyns_snoc_closeRequested] at hnc
        rw [hinc1_proto, ourSyns_snoc_closeRequested, peerSyns_snoc_closeRequested]
        exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
    · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
  have hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
      (j = nm.row ∧ r' = r1 ∧ c = inc1 ∧ ActiveRowInc mem laws s cs l nm.row r inc) ∨
      (j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j r' c) := by
    rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
    rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · have hid1 : slotRecordId nm.row r' = nmId := by
        show slotRecordId nm.row r' = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
      rw [hid1, hcs'_nm, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast'
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast'
      exact Or.inl ⟨rfl, rfl, hlast'.symm, ⟨hslI, hne_cl, hlast, hm⟩⟩
    · have hnid := hne_nmId j r' hji
      rw [hcs'_ne _ hnid] at hlast'
      exact Or.inr ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
  have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      ∀ y m, (c.start = .reopened ∧
        c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c hc' y m hcar
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
      · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
    · rw [hcs'_ne n hnn] at hc'; exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) := {
    key_eq := hc.key_eq, non_decreasing := hnd_es, clock_eq := by rw [hlat', ht_eq]
    host_time_le := hhost_le', owed_cap_pos := hc.owed_cap_pos, owed_cap_ok := hc.owed_cap_ok,
    owed_len_le := hc.owed_len_le, owed_start_lt := hc.owed_start_lt,
    turn_bound := fun n hn => hc.turn_bound n (by rwa [show s'.rows = t_rows from rfl, hset.1] at hn),
    deferred_clock := fun hm0 => Nat.le_trans (hc.deferred_clock hm0) hle,
    row_now_le := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq']; exact hXle
      · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle
    row_ecn_hold_clock := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
      · subst j; subst r'
        intro _ _ held far
        rw [hr1_eq'] at held
        rw [hr1_eq', htm_rto] at far
        have live : r.state ≠ .TimeWait := by
          rcases hsync_st with state | state | state <;> rw [state] <;> exact nofun
        exact Nat.le_trans (hc.row_ecn_hold_clock nm.row r hslI hft_r0 live held far) hle
      · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hle }
  have hq' : HostQueueInv mem laws s' (l ++ es) := {
    owed_match := ⟨ost, host', hlen, hk1, hnd_ab,
      fun n en hm0 => by
        obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hmatj⟩ := hab1 n en hm0
        by_cases hji : j = nm.row
        · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
          rw [hlive_nr] at hrstj; cases hrstj
        · exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hmatj⟩,
      fun j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst' => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hr1_eq', hlive_nr] at hrst'; cases hrst'
        · exact hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'⟩
    deferred_rows_sync := fun ⟨j, r', hsl, hst', hcd'⟩ => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq'] at hcd'; dsimp only at hcd'
        rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inr (Or.inr rfl))] at hcd'
        exact hq.deferred_rows_sync ⟨nm.row, r, hslI, hne_cl, hcd'⟩
      · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst', hcd'⟩
    deferred_row_logged := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq'] at hcd'; dsimp only at hcd'
        rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inr (Or.inr rfl))] at hcd'
        show CallsEv.deferred s.deferred_at.val (slotRecordId nm.row r') ∈ l ++ es
        rw [show slotRecordId nm.row r' = slotRecordId nm.row r from by unfold slotRecordId; rw [hgen1]]
        exact List.mem_append_left _ (hq.deferred_row_logged nm.row r hslI hne_cl hcd')
      · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst' hcd')
    deferred_owed_imp := hq.deferred_owed_imp
    deferred_mask_bits := hq.deferred_mask_bits
    deferred_at_far := hq.deferred_at_far
    reports_owed_sound := fun hb0 j r' hsl => by
      rw [show s'.reports_owed = b from rfl, hb_eq] at hb0
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hrep_eq]; exact hq.reports_owed_sound hb0 nm.row r hslI
      · exact hq.reports_owed_sound hb0 j r' hsl0
    advice_owed_sound := fun hao j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq']; exact hq.advice_owed_sound hao nm.row r hslI
      · exact hq.advice_owed_sound hao j r' hsl0
    pending_reports_match := ⟨prs, hprs', hpnd,
      fun j r' hsl => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · unfold rowPendingReports; rw [hrep_eq]; exact hp1 nm.row r hslI
        · exact hp1 j r' hsl0,
      fun n rep => by
        rw [hp2]
        constructor
        · rintro ⟨j, rj, hslj, hidj, hrj⟩
          by_cases hji : j = nm.row
          · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
            rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
            exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
              by unfold rowPendingReports; rw [hrep_eq]; exact hrj⟩
          · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
        · rintro ⟨j, r', hsl', hid', hr'⟩
          rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨nm.row, r, hslI, by unfold slotRecordId at hid'; rw [hgen1] at hid'; exact hid',
              by unfold rowPendingReports at hr'; rw [hrep_eq] at hr'; exact hr'⟩
          · exact ⟨j, r', hsl0, hid', hr'⟩⟩ }
  have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c hc' hns
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.listen_start_clean nmId hm.in_names c
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
      · exfalso
        have hfr : nextStart inc1.toConn = .fresh := by
          have hp : inc1.toConn.proto = inc.proto ++ [.closeRequested t] := hinc1_proto
          unfold nextStart
          rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        rw [hfr] at hns; cases hns
    · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
  have hrows' : RowsInv mem laws config key s' cs' (l ++ es) := {
    count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hle0⟩
    gen_mono := fun j r' g hsl hnm' => by
      have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
        rcases List.mem_append.mp hnm' with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hgen1]; exact hrows.gen_mono nm.row r g hslI hnm0
      · exact hrows.gen_mono j r' g hsl0 hnm0
    cold_mask_sound := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · have htx : coldTx r' = coldTx r := by
          rcases hsync_st with hst | hst | hst <;> simp [coldTx, hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst]
        have hrx : coldRx r' = coldRx r := by unfold coldRx; rw [hr1_eq']
        have h0 := hrows.cold_mask_sound nm.row r hslI
        exact ⟨(fun h => by
            rw [hr1_eq']; dsimp only
            rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inl rfl)]
            exact h0.1 (by rwa [htx] at h)),
          (fun h => by
            rw [hr1_eq']; dsimp only
            rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inr (Or.inl rfl))]
            exact h0.2 (by rwa [hrx] at h))⟩
      · exact hrows.cold_mask_sound j r' hsl0
    live_no_reset := fun j r' hsl hst => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq']; exact hlive_nr
      · exact hrows.live_no_reset j r' hsl0 hst
    live_no_close_report := fun j r' hsl hst => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hrep_eq]; exact hrows.live_no_close_report nm.row r hslI hne_cl
      · exact hrows.live_no_close_report j r' hsl0 hst
    est_fin_none := fun j r' hsl established => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rcases hst1_cases with state | state | state <;> rw [state] at established <;> cases established
      · exact hrows.est_fin_none j r' hsl0 established
    est_recv_fin := fun j r' hsl established => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rcases hst1_cases with state | state | state <;> rw [state] at established <;> cases established
      · exact hrows.est_recv_fin j r' hsl0 established
    rx_shift_eq := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq']; exact hrows.rx_shift_eq nm.row r hslI
      · exact hrows.rx_shift_eq j r' hsl0
    retrans_limits_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq']; exact hrows.retrans_limits_wf nm.row r hslI
      · exact hrows.retrans_limits_wf j r' hsl0
    syn_una_iss_sync := fun j r' hsl hft => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · refine ⟨fun h0 => by
            rw [hr1_eq'] at h0 ⊢
            have hsr0 : r.state = .SynReceived := by
              rcases h0 with h0 | h0 <;> rcases hsync_st with hst | hst | hst <;>
                simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 ⊢
            exact (hrows.syn_una_iss_sync nm.row r hslI hft_r).1 (Or.inr hsr0),
          fun huna => by
            rw [hr1_eq'] at huna ⊢
            have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
            rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 ⊢⟩
      · exact hrows.syn_una_iss_sync j r' hsl0 hft
    ts_offset_sync := fun j r' hsl hft => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq']; exact hrows.ts_offset_sync nm.row r hslI hft_r
      · exact hrows.ts_offset_sync j r' hsl0 hft
    receive_shift_sync := fun j r' hsl hft => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · have h0 := hrows.receive_shift_sync nm.row r hslI hft_r
        rw [hr1_eq']
        rcases hsync_st with hst | hst | hst <;>
          (rw [hst] at h0; cases hsc : r.agreed.scaling <;>
            simpa [TcpLayerTopCloseSpec.finQueuedState, hst, hsc] using h0)
      · exact hrows.receive_shift_sync j r' hsl0 hft
    pre_sync_clean := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact ⟨(fun h0 => absurd h0 hst1_ne_cl),
          (fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0)),
          (fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0))⟩
      · exact hrows.pre_sync_clean j r' hsl0
    send_max_le_buf := fun j r' hsl hft => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · have h0 := hrows.send_max_le_buf nm.row r hslI hft_r
        rw [hfin_none] at h0
        have h1 : r'.send.max = r.send.max ∧ textStart r' = textStart r ∧
            r'.send_buffer = r.send_buffer ∧ r'.send.fin = conn.Fin.Queued := by
          rw [hr1_eq']; exact ⟨rfl, by unfold textStart; rfl, rfl, rfl⟩
        rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; exact h0
      · exact hrows.send_max_le_buf j r' hsl0 hft
    reopen_no_syn_data := hreop'
    all_syns_ws := hall_syns'
    listen_start_clean := hls'
    slot_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
      · exact hwf_r1
      · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
          (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
    closed_inc_ended := fun n hn c hc' hnot => by
      have hn0 : n ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      have hnot_self : ¬ (n = nmId ∧ c = inc1) := by
        rintro ⟨rfl, rfl⟩
        have hid1 : slotRecordId nm.row r1 = nmId := by
          show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
        exact hnot ⟨nm.row, r1, hslotI', hst1_ne_cl, hid1, by rw [← hid1]; exact hrmi_r1⟩
      have hc0 : c ∈ cs n := by
        by_cases hnn : n = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hpre | rfl
          · rw [hcs_eq]; exact List.mem_append_left _ hpre
          · exact absurd ⟨rfl, rfl⟩ hnot_self
        · rwa [hcs'_ne n hnn] at hc'
      have hnot0 : ¬ ActiveRowOwns mem laws s l n c := by
        rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
        by_cases hji : j = nm.row
        · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
          subst hidj; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hpre | rfl
          · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
            rw [hrmij.not_ended] at he; cases he
          · exact hnot_self ⟨rfl, rfl⟩
        · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
            rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
      obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
      exact ⟨hend0, hpack, fun hrec' =>
        closed_inc_ack_of_recoverable hR1 (hreop' n hn) (hls' n hn)
          (hall_syns' n hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend0⟩
    unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · exact absurd rfl hj12
        · rw [hr1_eq']; exact hrows.unique_tcb nm.row j2 r r2' hj12 hslI hs20 hft_r hf2
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hr1_eq']; exact hrows.unique_tcb j1 nm.row r1' r hj12 hs10 hslI hf1 hft_r
        · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
    unique_listen := fun j1 j2 r1' r2' hj12 hs1 hs2 hl1 hl2 hp => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0] at hl1; cases hl1)
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0] at hl2; cases hl2)
        · exact hrows.unique_listen j1 j2 r1' r2' hj12 hs10 hs20 hl1 hl2 hp
    reopen_saved_sync := fun j r' c hact hftw => by
      rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨hji, ha0⟩
      · rw [hr1_eq'] at hftw
        obtain ⟨hst_sr, hact_sv, sv, pre0, prev, hsaved, hcs_prev, body, bodySeat⟩ :=
          hrows.reopen_saved_sync nm.row r inc ha0 hftw
        have hpre_eq : pre = pre0 ++ [prev] := by
          have h1 : pre ++ [inc] = (pre0 ++ [prev]) ++ [inc] := by
            rw [← hcs_eq, hcs_prev]; simp [List.append_assoc]
          exact List.append_inj_left' h1 rfl
        have hrid1 : slotRecordId nm.row r' = nmId := by
          show slotRecordId nm.row r' = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
        rw [hrid1, hcs'_nm, hpre_eq, hr1_eq']
        refine ⟨by simp [TcpLayerTopCloseSpec.finQueuedState, hst_sr],
          hact_sv, sv, pre0, prev, hsaved, by simp [List.append_assoc], ?_, by reopen_seat bodySeat⟩
        exact reopenBody_snoc_close
          (TcpLayerTopTimersTickSlot.reopenBody_now_mono body hX.1) rfl hinc1_ent
      · have hnid := hne_nmId j r' hji
        obtain ⟨h1, h2, sv, pre0, prev, hsv, hcs_prev, hrest, hrestSeat⟩ := hrows.reopen_saved_sync j r' c ha0 hftw
        exact ⟨h1, h2, sv, pre0, prev, hsv, by rw [hcs'_ne _ hnid]; exact hcs_prev, hrest, hrestSeat⟩ }
  have hnbdue : NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) := by
    constructor
    · exact {
        rto_floor := fun j r' c hact hne0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hr1_eq', htm_rto] at hne0 ⊢
            obtain ⟨ta, hta, hle0⟩ := hnb.rto_floor nm.row r inc ha0 hne0
            exact ⟨ta, Nat.le_trans hta hX.1, hle0⟩
          · exact hnb.rto_floor j r' c ha0 hne0
        persist_floor := fun j r' c hact hne0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hr1_eq', htm_per] at hne0 ⊢
            obtain ⟨ta, hta, hle0⟩ := hnb.persist_floor nm.row r inc ha0 hne0
            exact ⟨ta, Nat.le_trans hta hX.1, hle0⟩
          · exact hnb.persist_floor j r' c ha0 hne0
        persist_at_una := fun j r' c hact => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · have wake := (hnb.persist_at_una nm.row r inc ha0).clock_mono (after := now1) hle
            simpa only [PersistWake, hr1_eq', conn.Conn.timers, conn.Conn.send, conn.Conn.agreed, htm_per] using wake
          · exact (hnb.persist_at_una j r' c ha0).clock_mono hle
        time_wait_exact := fun j r' c hact htw => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0] at htw; cases htw)
          · exact hnb.time_wait_exact j r' c ha0 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · have hr_ntw : r.state ≠ .TimeWait := by
              rcases hsync_st with h0 | h0 | h0 <;> simp [h0]
            obtain ⟨htw_far, htw_fl⟩ := hnb.time_wait_only nm.row r hslI hr_ntw
            exact ⟨by rw [hr1_eq', htm_tw]; exact htw_far, by rw [hr1_eq']; exact htw_fl⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · have hft1 : HasFourTuple r'.state := by
              rcases hst1_cases with h0 | h0 | h0 <;> simp [HasFourTuple, h0]
            rcases hsync_st with hst | hst | hst
            · have hut_eq : r'.user_timeout_at = r.user_timeout_at := by
                have h0 := (hsr_cw_sp hfin_none (Or.inl hst)).2; rw [h0]
              rw [hut_eq] at hut_ne
              obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
              exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
            · cases hi : r.idle with
              | Off =>
                have hut_eq : r'.user_timeout_at = r.user_timeout_at := by
                  have h0 := (hest_sp hfin_none hst).2.1 hi; rw [h0]
                rw [hut_eq] at hut_ne
                obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
                exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
              | On =>
                obtain ⟨_, _, hr1_on⟩ := (hest_sp hfin_none hst).2.2 hi
                have hut_eq : r'.user_timeout_at = TcpLayerTopCloseSpec.finWait1UserTimeout r := by
                  rw [hr1_on]; rfl
                have hne_fut : TcpLayerTopCloseSpec.finWait1UserTimeout r ≠ seq.FAR := by rwa [← hut_eq]
                have hwf4 := hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_r
                have hnb_fw := arm_idle_finWait1_notBefore hi hwfI.2.2.2.2.2.2.2.2.2.2.2.1
                  (Nat.le_trans hwf4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hX.1)
                  (Nat.le_trans hwf4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hX.1) b2_iss_le hne_fut
                rcases hnb_fw.1.2 with ⟨hka_ne, _⟩ | ⟨_, hms_ne, _, _, hdisj⟩
                · exact absurd rfl hka_ne
                · exact ⟨by rw [hr1_eq']; exact hms_ne, hft1, by rw [hr1_eq']; exact hdisj⟩
            · have hut_eq : r'.user_timeout_at = r.user_timeout_at := by
                have h0 := (hsr_cw_sp hfin_none (Or.inr hst)).2; rw [h0]
              rw [hut_eq] at hut_ne
              obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
              exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq'] at hne0
            obtain ⟨hel, ta, hta, hlt0⟩ := htm_idle hne0
            exact ⟨hel, ta, by rw [hr1_eq']; exact hta, by rw [hr1_eq']; exact hlt0⟩
          · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · obtain ⟨hmin0, hka_far0, hoff0, hon0⟩ := hnb.idle_deadlines_exact nm.row r hslI
            rcases hsync_st with hst | hst | hst
            · have hr1_s := (hsr_cw_sp hfin_none (Or.inl hst)).2
              rw [hr1_s]
              exact ⟨hmin0, hka_far0, hoff0, fun hi => by
                obtain ⟨hka0, hut0⟩ := hon0 hi
                exact ⟨by rw [hka0]; rfl, by rw [hut0]; rfl⟩⟩
            · cases hi : r.idle with
              | Off =>
                have hr1_s := (hest_sp hfin_none hst).2.1 hi
                rw [hr1_s]
                exact ⟨hmin0, hka_far0, fun _ => hoff0 hi, fun h => by rw [hi] at h; cases h⟩
              | On =>
                obtain ⟨w, _, hr1_s⟩ := (hest_sp hfin_none hst).2.2 hi
                have hfut_eq : TcpLayerTopCloseSpec.finWait1UserTimeout { r with now := X } =
                    TcpLayerTopCloseSpec.finWait1UserTimeout r := rfl
                rw [hfut_eq] at hr1_s
                rw [hr1_s]
                have hfar : seq.FAR.val = 18446744073709551615 := by
                  simp [seq.FAR, core.num.U64.MAX, U64.rMax]
                have hfut_le : (TcpLayerTopCloseSpec.finWait1UserTimeout r).val ≤ seq.FAR.val := by
                  have hb := (TcpLayerTopCloseSpec.finWait1UserTimeout r).hBounds
                  change _ < 2 ^ 64 at hb; omega
                refine ⟨by dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at]; omega,
                  hka_far0, (fun h => by rw [hi] at h; cases h), fun _ => ⟨?_, ?_⟩⟩
                · unfold keepAliveDeadline; simp
                · exact finWait1UserTimeout_val_eq_userTimeoutDeadline r _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_iss_le
            · have hr1_s := (hsr_cw_sp hfin_none (Or.inr hst)).2
              rw [hr1_s]
              exact ⟨hmin0, hka_far0, hoff0, fun hi => by
                obtain ⟨hka0, hut0⟩ := hon0 hi
                exact ⟨by rw [hka0]; rfl, by rw [hut0]; rfl⟩⟩
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq']; exact hnb.rtt_min_floor nm.row r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq']; exact htm_wake
          · exact hnb.timers_wake_eq j r' hsl0 }
    · exact {
        owed_conn_replies := fun j r' c hact ho => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (by rw [hr1_eq'])
          · exact hdue.owed_conn_replies j r' c ha0 ho
        active_open_syn_due := fun j r' c hact hst hni => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · exact (hdue.active_open_syn_due j r' c ha0 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
        ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hinc1_proto] at hrx hna hno
            have hidx_lt : idx < inc.proto.length := by
              by_contra hge
              rw [List.getElem?_append_right (by omega)] at hrx
              have := List.mem_of_getElem? hrx; simp at this
            rw [List.getElem?_append_left hidx_lt] at hrx
            rw [List.take_append_of_le_length (Nat.le_of_lt hidx_lt)] at hna
            have hno0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
                TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
              intro k tx hik hk
              have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
              have h0 := hno k tx hik (by rw [List.getElem?_append_left hklt]; exact hk)
              rwa [List.take_append_of_le_length (Nat.le_of_lt hidx_lt)] at h0
            obtain ⟨_, _, _, hdisj⟩ := hdue.ack_deadline_armed nm.row r inc idx rx ha0 hrx hna hno0
            refine ⟨hst1_ne_cl, by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0],
              by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0], ?_⟩
            rcases hdisj with ⟨ha_o, _⟩ | ⟨ha_o, hcd, hd⟩ | ⟨ht_ne, ht_lt⟩
            · exact Or.inl ⟨by rw [hr1_eq']; exact ha_o, by rw [hr1_eq']⟩
            · exact Or.inl ⟨by rw [hr1_eq']; exact ha_o, by rw [hr1_eq']⟩
            · exact Or.inr (Or.inr ⟨by rw [hr1_eq', htm_ack]; exact ht_ne, by rw [hr1_eq', htm_ack]; exact ht_lt⟩)
          · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx ha0 hrx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with h | ⟨a, b0, hd⟩ | h
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
            · exact Or.inr (Or.inr h)
        unacked_rto_armed := fun j r' c t0 hact heo => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hinc1_proto, earliestOutstanding_snoc_closeRequested] at heo
            obtain ⟨h1, _⟩ := hdue.unacked_rto_armed nm.row r inc t0 ha0 heo
            exact ⟨by rw [hr1_eq']; exact h1, Or.inl (Or.inl (by rw [hr1_eq']))⟩
          · obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 ha0 heo
            refine ⟨h1, ?_⟩
            rcases hdisj with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h.clock_mono hle))
        unacked_retransmit_armed := fun j r' c hact hlt => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · -- CLOSE keeps SND.UNA, SND.MAX, the timer, the estimator and the hold.
            have hlt0 : r.send.una.val < r.send.max.val := by rw [hr1_eq'] at hlt; exact hlt
            rcases hdue.unacked_retransmit_armed nm.row r inc ha0 hlt0 with h | h | h
            · exact Or.inl (by rw [hr1_eq']; show tm1.retransmit ≠ seq.FAR; rw [htm_rto]; exact h)
            · exact Or.inr (Or.inl (by rw [hr1_eq']; exact h.clock_mono hle))
            · exfalso; rcases hsync_st with hst | hst | hst <;> rw [hst] at h <;> cases h
          · rcases hdue.unacked_retransmit_armed j r' c ha0 hlt with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (h.clock_mono hle))
            · exact Or.inr (Or.inr h)
        zwp_armed := fun j r' c b0 hact hpw hlen0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact ⟨fun _ => Or.inl (Or.inl (by rw [hr1_eq'])), fun _ => Or.inl (Or.inl (by rw [hr1_eq']))⟩
          · obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 ha0 hpw hlen0
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases h1 h with h0 | h0 | hrt_zwp | h0
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (h0.clock_mono hle)))
            · rcases h2 h with h0 | h0 | h0
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0)
              · exact Or.inr (Or.inr (h0.clock_mono hle))
        fin_queued_ready := fun j r' c hact h1 h2 h3 hfree => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (by rw [hr1_eq'])
          · exact hdue.fin_queued_ready j r' c ha0 h1 h2 h3 hfree
        fin_queued_progress := fun j r' c hact hfq => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · rcases hdue.fin_queued_progress j r' c ha0 hfq with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
        unsent_progress := fun j r' c hact hft hne hbuf huna => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · rcases hdue.unsent_progress j r' c ha0 hft hne hbuf huna with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        pending_reset_tracked := fun j r' hsl hrst' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq', hlive_nr] at hrst'; exact absurd rfl hrst'
          · exact hdue.pending_reset_tracked j r' hsl0 hrst'
        pending_report_pullable := fun j r' c hact hnp => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact absurd (by rw [hinc1_ent]; exact hno1) hnp
          · obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c ha0 hnp
            exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_eq]; exact h2⟩ }
  have hrel' : TcpTopRel mem laws config key s' (l ++ es)
      (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR1, hrows', hnbdue.1, hnbdue.2⟩
        no_wire_close := by
          rw [hhost_eq]
          apply hrel.no_wire_close.append
          apply NoWireClose.taggedList
          intro tag member _
          obtain rfl := List.mem_singleton.mp member
          all_goals (intro equal; cases equal)
        open_first := by
          rw [hhost_eq]
          apply hrel.open_first.append
          apply NoActiveOpen.taggedList
          intro tag member _ _ _ _
          obtain rfl := List.mem_singleton.mp member
          all_goals (intro equal; cases equal) }
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv laws s' cs' := by
    intro hrec
    have hid1 : slotRecordId nm.row r1 = nmId := by
      show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
    obtain ⟨-, -, -, -, -, hsr1⟩ := finQueued_facts (st' := r1.state) hsync_st (by rw [hr1_eq'])
    refine TcpLayerTopRowsInvPlus.recordsInv_step (row := r) (row' := r1) hrec hset.1
      (fun j hj => (hset.2 j).trans (ite_eq_right hj)) hcs'_ne hslI
      ((hset.2 nm.row).trans (ite_eq_left rfl)) (fun old => ?_)
    change TcpLayerTopRowsInvPlus.LastRecords (runsLaw laws) r (cs nmId) at old
    rw [hcs_eq] at old
    rw [hid1, hcs'_nm]
    refine old.of_snoc
      (fun st ftw => ⟨hsr1 st, by rw [hr1_eq'] at ftw; exact ftw, by rw [hr1_eq'],
        by rw [hr1_eq']; exact hX.1⟩)
      (fun rr => rowRecords_snoc_close (openedEq := by rw [hr1_eq']) rr hsync_st (by rw [hr1_eq']) (by rw [hr1_eq'])
        (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
        (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
        (by rw [hr1_eq']) (by rw [hr1_eq']; exact hX.1) (by rw [hr1_eq']) (by rw [hr1_eq'])
        (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) rfl hinc1_ent
        (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
        (by rw [hr1_eq']) (by rw [hr1_eq']; exact htm_ack) (by rw [hr1_eq'])
        (by rw [hr1_eq']) (by rw [hr1_eq']; rfl) (by rw [hr1_eq']) (by rw [hr1_eq'])
        (by rw [hr1_eq']) (by rw [hr1_eq']; exact htm_rto)
        (fun hest hui => by
          rcases (hrows.syn_una_iss_sync nm.row r hslI (by rw [hest]; trivial)).2 hui with
            e | e | e | e <;> rw [hest] at e <;> cases e)
        (by rw [hr1_eq']) (by rw [hr1_eq']; exact htm_rto) hfin_none (by rw [hr1_eq']) (by rw [hr1_eq'])
        (hrows.est_recv_fin nm.row r hslI) (by rw [hr1_eq']))
  refine ⟨(.Taken, out), s', es, hcall, hrel', ?_, ?_, cs', hR1, hrows', hnbdue.1, hnbdue.2, hrecs⟩
  · intro e he t0 ht0
    rw [List.mem_singleton] at he; subst he; cases ht0; rfl
  · apply onTime_of_close_abort_step hc hreads hrows hclk' hq' hR1 hrows'
      (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
      (by change s'.clock.val ≤ t; rw [ht_eq])
      ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
      (fun n hn => by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names)
      rfl
      (fun j r' c hact => by
        rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨hji, ha0⟩
        · exact Or.inl ⟨rfl, rfl,
            ⟨[.closeRequested t], hinc1_proto, fun e he rx h => by rw [List.mem_singleton] at he; subst he; cases h⟩,
            by show slotRecordId nm.row r' = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]⟩
        · exact Or.inr ⟨hji, hne_nmId j r' hji, ha0⟩)
      (Or.inl ⟨⟨[.closeRequested t], hinc1_proto,
          (fun e he rx h => by rw [List.mem_singleton] at he; subst he; cases h),
          (fun e he => by rw [List.mem_singleton] at he; subst he; rfl)⟩,
        ⟨nm.row, r1, hslotI', hst1_ne_cl,
          by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1],
          by rw [← show slotRecordId nm.row r1 = slotRecordId nm.row r from by unfold slotRecordId; rw [hgen1]]; exact hrmi_r1⟩⟩)
    simp [es]

/-- **Phase 3, Field 2 (`call_close`)**: complete `HostQ.Close` proof in every
state (stale, `Closed`, refusals, `Listen`, `SynSent` empty/non-empty,
`SynReceived`, `Established` with `arm_idle`, `CloseWait`), over all valid
configs, arenas, memory, and keys. -/
theorem call_close_records
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key s cs l h now (.Close nm, data, out) := by
  by_cases hlive : ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) ∧
      r.generation = nm.generation ∧ r.state ≠ conn.State.Closed
  · obtain ⟨r, hrow, hgen, hne_cl⟩ := hlive
    -- Unpack `TcpTopRel`
    have hc := hrel.clock_inv
    have hq := hrel.host_queue
    have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
    have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by
      unfold slotRecordId; rw [hgen]
    set nmId := slotRecordId nm.row r
    have hwfI := hrows.slot_wf nm.row r hslI
    have hinc_ex : ∃ inc, (cs nmId).getLast? = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l nmId r inc := by
      cases hst : r.state with
      | Closed => exact absurd hst hne_cl
      | Listen =>
        obtain ⟨_, inc, hlast, hrmi, _⟩ := hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
        exact ⟨inc, hlast, hrmi⟩
      | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        have hft : HasFourTuple r.state := by simp [HasFourTuple, hst]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hrmi, _⟩ :=
          hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        exact ⟨inc, hlast, hrmi⟩
    obtain ⟨inc, hlast, hm⟩ := hinc_ex
    obtain ⟨pre, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
    have hinc_mem : inc ∈ cs nmId := List.mem_of_getLast? hlast
    -- Run `step_clock` + `host_close` + `Conn::close`
    obtain ⟨now1, hsc, hnow1⟩ := step_clock_ex mem s now
    have hle : s.clock.val ≤ now1.val := by omega
    obtain ⟨ans, t_rows, b, hcl_host, o, hrow', -, -, hmat⟩ :=
      TcpLayerTopCloseSpec.host_close_spec mem laws.rows { s with clock := now1 } now1 nm
    have hcall := api_close s now nm data out hsc hcl_host
    rw [hrow] at hrow'
    obtain rfl : o = some r := Result.ok_injective hrow'.symm
    obtain ⟨res, r1, hc_cl, hset, hb, hok_ans, herr_ans⟩ := hmat r rfl hgen
    obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
    rw [← hXdef] at hc_cl
    obtain ⟨res', r1', hc_cl', hfin_ne, -, hcl_st, hlisten_sp, hsynsent_sp, hsr_cw_sp, hest_sp⟩ :=
      TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
    rw [hc_cl] at hc_cl'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc_cl')
    have hX := now_bump r now1
    rw [← hXdef] at hX
    have hXle : X.val ≤ now1.val := hX.2 (Nat.le_trans (hc.row_now_le _ r hslI) hle)
    -- **Branch 1: Refusals (`r.send.fin ≠ .None` OR `ClosingState r.state`)**
    by_cases href : r.send.fin ≠ conn.Fin.None ∨ TcpLayerTopCloseSpec.ClosingState r.state
    · have hres_r1 : res = .Err user.CallError.ConnectionClosing ∧ r1 = { r with now := X } := by
        rcases href with hf | hcs
        · exact hfin_ne hf
        · by_cases hf : r.send.fin = conn.Fin.None
          · exact hcl_st hf hcs
          · exact hfin_ne hf
      obtain ⟨hres_err, hr1_eq⟩ := hres_r1
      have hb' : b = s.reports_owed := by
        rw [hb, show r1.reports = r.reports by rw [hr1_eq]]; exact reports_owed_keep hrel hrow
      have hstep := step_rowset hrel hle hrow hset hr1_eq hX.1 hXle hb'
      obtain ⟨te, hte, hans⟩ := herr_ans _ hres_err
      simp only [tcp_error_of, Result.ok.injEq] at hte
      subst hte hans
      exact callObl_refused_records hrel hreads hrows hnb hdue hcall hstep hnow1 (tcpNameId nm) .close
        .connectionClosing (fun _ => rfl) (Or.inr ⟨_, .connectionClosing, trivial, rfl⟩)
    · -- Non-refusal: `r.send.fin = .None` and `r.state ∈ {Listen, SynSent, SynReceived, Established, CloseWait}`
      push Not at href
      obtain ⟨hfin_none, hnot_cl⟩ := href
      set s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := b }
      set t : Nat := (tcpHostForm config.receive_bytes key).clock l now
      have ht_eq : t = now1.val := by
        show max now.val ((tcpHostForm config.receive_bytes key).latest l) = now1.val
        rw [← hc.clock_eq, hnow1]; omega
      have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ t := Nat.le_max_right _ _
      have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta =>
        Nat.le_trans (hc.host_time_le e he ta hta) (by omega)
      have htr_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
        entries_time_le_of_host hreads hm.in_names hinc_mem hhost_le
      obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
      have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
          (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
          ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
        intro c0 e0 h0 he0 x hx
        simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h0 x hx
        · exact he0
      have hslotBack : ∀ j r', SlotSome mem s' j r' →
          (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r') := by
        rintro j r' ⟨n, hn, hj, hrj⟩
        rw [show s'.rows = t_rows from rfl, hset.2 j] at hrj
        by_cases hji : j = nm.row
        · simp only [hji, ↓reduceIte] at hrj
          exact Or.inl ⟨hji, Option.some.inj (Result.ok_injective hrj.symm)⟩
        · simp only [hji, ↓reduceIte] at hrj
          exact Or.inr ⟨hji, ⟨n, by rw [← hset.1]; exact hn, hj, hrj⟩⟩
      have hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 → SlotSome mem s' j r0 := by
        rintro j r0 hne ⟨n, hn, hj, hrj⟩
        exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hj,
          by rw [show s'.rows = t_rows from rfl, hset.2 j]; simp only [hne, ↓reduceIte]; exact hrj⟩
      have hslotI' : SlotSome mem s' nm.row r1 := by
        obtain ⟨n, hn, hi, _⟩ := hslI
        exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hi,
          by rw [show s'.rows = t_rows from rfl, hset.2 nm.row]; simp⟩
      have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
      have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
        intro j r0 hji hid
        exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid))
      -- Helper: `entries inc.log` has no `closeCall` yet
      have hnoclose : (entries inc.log).any Entry.closeCall = false := by
        cases hst : r.state with
        | Closed => exact absurd hst hne_cl
        | Listen =>
          -- In `Listen`, `listening = true`; any `closeCall` would have caused `.closed .userClose`
          -- via `CloseCallOk` + `NoPendingEndpointObligations`, contradicting `hm.not_ended`!
          by_contra hcl_any
          have hcl_t : (entries inc.log).any Entry.closeCall = true := by
            cases h0 : (entries inc.log).any Entry.closeCall <;> simp [h0] at hcl_any ⊢
          obtain ⟨e, he_mem, he_cl⟩ := List.any_eq_true.mp hcl_t
          cases e with
          | user t0 u0 =>
            cases u0 with
            | close =>
              obtain ⟨i, hi_at⟩ := List.mem_iff_getElem?.mp he_mem
              have hpre_i : ((entries inc.log).take i, Entry.user t0 .close) ∈ prefixes (entries inc.log) :=
                mem_prefixes_of_getElem? hi_at
              have hucs := userCallsStateOk_of_endpoint htr_inc
              have hlive_i : connectionLive inc.agreed ((entries inc.log).take i) inc.start.isReopened = true :=
                (hucs _ hpre_i).1
              have hph_i : phase inc.agreed (proj ((entries inc.log).take i)) = .start := by
                have hls := (hm.listen_sync hst).2.1
                simp only [listening, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hls
                have hproj_sub : ∃ suf, inc.proto = proj ((entries inc.log).take i) ++ suf := by
                  have hsp : entries inc.log = (entries inc.log).take i ++ (entries inc.log).drop i :=
                    (List.take_append_drop i (entries inc.log)).symm
                  exact ⟨proj ((entries inc.log).drop i), by
                    change proj (entries inc.log) = proj ((entries inc.log).take i) ++ proj ((entries inc.log).drop i)
                    conv_lhs => rw [hsp]
                    unfold proj
                    exact List.filterMap_append ..⟩
                obtain ⟨suf, hsuf⟩ := hproj_sub
                have hps : (peerSyn (proj ((entries inc.log).take i))).isSome = false := by
                  cases h1 : peerSyn (proj ((entries inc.log).take i)) with
                  | none => rfl
                  | some ps =>
                    have hmem : ps ∈ rxs (proj ((entries inc.log).take i)) := List.mem_of_find?_eq_some h1
                    have hpr := List.find?_some h1
                    have hmem' : ps ∈ rxs inc.proto := by
                      rw [hsuf]; unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hmem
                    have hne_n : (peerSyn inc.proto).isNone = false := by
                      unfold peerSyn
                      cases hf : (rxs inc.proto).find? _ with
                      | some _ => rfl
                      | none => exact absurd hpr (by have := List.find?_eq_none.mp hf ps hmem'; simp [this])
                    have := hls.1.2
                    rw [show proj (entries inc.log) = inc.proto from rfl, hne_n] at this; cases this
                have hos : (ourSyns (proj ((entries inc.log).take i))).isEmpty = true := by
                  cases h1 : ourSyns (proj ((entries inc.log).take i)) with
                  | nil => rfl
                  | cons s0 _ =>
                    have hmem' : s0 ∈ ourSyns inc.proto := by
                      rw [hsuf]; unfold ourSyns txs
                      simp only [List.filterMap_append, List.map_append, List.filter_append]
                      exact List.mem_append_left _ (by
                        change s0 ∈ ourSyns (proj ((entries inc.log).take i))
                        rw [h1]; exact List.mem_cons_self ..)
                    have hne_e : (ourSyns inc.proto).isEmpty = false := by
                      cases h2 : ourSyns inc.proto with
                      | nil => rw [h2] at hmem'; cases hmem'
                      | cons _ _ => rfl
                    have := hls.2
                    rw [show proj (entries inc.log) = inc.proto from rfl, hne_e] at this; cases this
                unfold phase established; simp [hps, hos]
              have hlen_lt : i + 1 < (entries inc.log).length :=
                (hm.no_pending_obl.2.2.2.2.1 i t0 hi_at hlive_i (Or.inl hph_i)).1
              have hcco : CloseCallOk inc.agreed (entries inc.log) inc.start.isReopened :=
                htr_inc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              obtain ⟨k, t', _, hk_at⟩ := (hcco.2 i t0 hi_at hlive_i (Or.inl hph_i)).1 hlen_lt
              have hmem_cl : Event.closed t' .userClose ∈ inc.proto :=
                List.mem_filterMap.mpr ⟨.wire (.closed t' .userClose), List.mem_of_getElem? hk_at, rfl⟩
              have hend_tr : ended inc.proto = true := by
                obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem_cl
                unfold ended
                exact List.any_eq_true.mpr ⟨(inc.proto.take idx, .closed t' .userClose),
                  mem_withPrefix_of_getElem? hidx, rfl⟩
              rw [hm.not_ended] at hend_tr; cases hend_tr
            | _ => simp [Entry.closeCall] at he_cl
          | _ => simp [Entry.closeCall] at he_cl
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hft : HasFourTuple r.state := by simp [HasFourTuple, hst]
          cases h0 : (entries inc.log).any Entry.closeCall with
          | false => rfl
          | true => exact absurd hfin_none ((hm.fin_called_iff hft).mpr h0)
      -- Split on early CLOSE (`Listen` / `SynSent`) vs synchronized CLOSE (`SynReceived` / `Established` / `CloseWait`)
      by_cases hearly : r.state = conn.State.Listen ∨ r.state = conn.State.SynSent
      · -- **Branch 2: Early CLOSE (`Listen` or `SynSent`) → row becomes `Closed`!**
        have hph_early : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent := by
          rw [hm.phase_eq]
          unfold rowPhase
          rcases hearly with hst | hst
          · rw [hst]; exact Or.inl rfl
          · rw [hst]; dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]
        have hnl_early : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false := by
          rcases hearly with hst | hst
          · -- Prove `ourFinSeq inc.proto = none` directly from `FinAfterCloseOk` + `hnoclose`!
            have hof : ourFinSeq inc.proto = none := by
              unfold ourFinSeq
              cases hf : (txs inc.proto).find? (fun tx => tx.seg.header.flags.fin && !tx.seg.header.flags.rst) with
              | none => rfl
              | some tx =>
                have hmem := List.mem_of_find?_eq_some hf
                have hpr := List.find?_some hf
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpr
                have htx_ev : Event.sent tx ∈ inc.proto := by
                  obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem
                  cases ev with
                  | sent t0 => cases heq; exact hev
                  | _ => cases heq
                obtain ⟨en, hen_mem, hen_ev⟩ := List.mem_filterMap.mp htx_ev
                cases en with
                | sent tx0 m0 =>
                  simp [Entry.event?] at hen_ev; subst hen_ev
                  obtain ⟨i, hi_at⟩ := List.mem_iff_getElem?.mp hen_mem
                  have hfac : FinAfterCloseOk inc.agreed (entries inc.log) :=
                    htr_inc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have hcl_pre := (hfac _ (mem_prefixes_of_getElem? hi_at) hpr.1 hpr.2).1
                  have hcl_all : (entries inc.log).any Entry.closeCall = true := by
                    have hsp : entries inc.log = (entries inc.log).take i ++ (entries inc.log).drop i :=
                      (List.take_append_drop i (entries inc.log)).symm
                    rw [hsp, List.any_append, hcl_pre]; rfl
                  rw [hnoclose] at hcl_all; cases hcl_all
                | wire w =>
                  simp [Entry.event?] at hen_ev; subst hen_ev
                  exact absurd hen_mem (fun hm0 => htr_inc.1 (.wire (.sent tx)) hm0)
                | user t0 uc => cases uc <;> simp [Entry.event?] at hen_ev
                | _ => simp [Entry.event?] at hen_ev
            exact ⟨by unfold lastAck; simp [hof], by unfold timeWait ourFinAcked; simp [hof]⟩
          · have hft : HasFourTuple r.state := by simp [HasFourTuple, hst]
            obtain ⟨htw, -, hla, -⟩ := hm.state_sync hft
            simp [hst] at htw hla; exact ⟨hla, htw⟩
        have hlive_inc : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
          rcases hearly with hst | hst
          · exact connectionLive_of_listening inc.agreed (entries inc.log) inc.start.isReopened (hm.listen_sync hst).2.1
          · exact (hm.live_sync (by simp [HasFourTuple, hst])).1
        obtain ⟨htr1, htr2, hno2_zero, h3_pos⟩ :=
          endpoint_close_early_steps (tcpLocalConfigOf config.receive_bytes) key net 0
            tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t
            htr_inc hm.no_pending_obl htr_le hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
            hph_early hnl_early.1 hnl_early.2 hlive_inc hnoclose hm.no_abort_call
        set e1 : Ev Msg := .entry (.user t .close)
        set e2 : Ev Msg := .entry (.wire (.closed t .userClose))
        set x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
        set x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
        set inc1 := TcpLayerTopRecoverable.extendLast inc e1
        set inc2 := TcpLayerTopRecoverable.extendLast inc1 e2
        have hinc1_ent : entries inc1.log = entries inc.log ++ [.user t .close] :=
          entries_extendLast_entry inc (.user t .close)
        have hinc1_proto : inc1.proto = inc.proto ++ [.closeRequested t] := by
          show proj (entries inc1.log) = proj (entries inc.log) ++ [.closeRequested t]
          rw [hinc1_ent, proj_snoc_close_user]
        have hinc2_ent : entries inc2.log = (entries inc.log ++ [.user t .close]) ++ [.wire (.closed t .userClose)] := by
          rw [entries_extendLast_entry, hinc1_ent]
        have hinc2_proto : inc2.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := by
          show proj (entries inc2.log) = (proj (entries inc.log) ++ [.closeRequested t]) ++ [.closed t .userClose]
          rw [hinc2_ent, proj_snoc_closed, proj_snoc_close_user]
        have hend2 : ended inc2.proto = true := by
          rw [hinc2_proto]; exact ended_snoc_closed _ t .userClose
        have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
        have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
        have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
          ⟨net, hnet, hev1, by rw [hinc1_ent]; exact htr1⟩
        have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
          ⟨net, hnet, hev2, by rw [hinc2_ent]; exact htr2⟩
        have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
          incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
            (fun _ _ h => by dsimp [e1] at h; cases h)
            (fun _ h => by dsimp [e1] at h; cases h)
            (by rw [hinc1_proto, sndState_snoc_closeRequested]) hinc1_ok
        have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) :=
          TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
            (tagOk_none inc.pair (.user t .close) rfl rfl rfl)
            rfl rfl (fun _ _ => trivial)
            (fun h => by rw [show inc1.toConn.proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
              ended_snoc_closeRequested, hm.not_ended] at h; cases h)
            (stateOf_same_phase_tcbs pre inc e1 _
              (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
                phase_snoc_closeRequested])
              (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
                ended_snoc_closeRequested]; exact hm.not_ended)
              hm.not_ended
              (fun _ _ _ _ h => by dsimp [e1] at h; cases h)
              (fun _ _ h => by dsimp [e1] at h; cases h))
            hinc1_ok hre1
        have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ t := by
          intro e he ta hta
          rw [List.mem_append, List.mem_singleton] at he
          rcases he with h0 | rfl
          · exact hhost_le e h0 ta hta
          · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
        have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc2]) :=
          incReopens_extendLast_closeAbort hR1
            (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
            (by simp [TcpLayerTopRecoverable.csSnoc, inc1]) hhost_le1 rfl
            (fun _ _ h => by dsimp [e2] at h; cases h)
            (fun _ h => by dsimp [e2] at h; cases h)
            (by rw [hinc2_proto, hinc1_proto, sndState_snoc_closed]) hinc2_ok
        have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2])
            (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2) :=
          TcpLayerTopRecoverable.hostReads_snoc hR1
            (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
            (by simp [TcpLayerTopRecoverable.csSnoc, inc1]) x2 hhost_le1 rfl
            (tagOk_none inc1.pair (.wire (.closed t .userClose)) rfl rfl rfl)
            rfl rfl (fun _ _ => trivial)
            (fun _ => nextStart_of_closed inc1 t .userClose (by decide))
            (fun p hp => by rw [stateOf_end_tcbs_empty pre inc1 e2 _ hend2] at hp; cases hp)
            hinc2_ok hre2
        -- Now split on whether a `.closing` report is queued (`SynSent` with `0 < r.send_buffer.len.val`)
        by_cases hrep_cl : r.state = conn.State.SynSent ∧ 0 < r.send_buffer.len.val
        · -- **Subcase 2a: `SynSent` with `0 < r.send_buffer.len.val` (3-step + `queueReport .closing`)**
          obtain ⟨hst_ss, hlen_pos⟩ := hrep_cl
          obtain ⟨hres_ok, hr1_eq⟩ := hsynsent_sp hfin_none hst_ss
          have hans_taken : ans = .Taken := hok_ans hres_ok
          subst hans_taken
          have hft_ss : HasFourTuple r.state := by simp [HasFourTuple, hst_ss]
          have hq_pos : 0 < queued inc.agreed (entries inc.log) := by
            have hw := hm.written_eq hft_ss
            have hsm := ((hrows.pre_sync_clean nm.row r hslI).2.2 hst_ss).2.2.1
            have hts : r.send.iss.val + 1 ≤ textStart r := Nat.le_max_right _ _
            have hmax_eq : max r.send.max.val (textStart r) = textStart r :=
              Nat.max_eq_right (Nat.le_trans hsm hts)
            unfold queued; rw [hw, hmax_eq]; omega
          obtain ⟨htr3, hno3⟩ := h3_pos hq_pos
          set e3 : Ev Msg := .entry (.report t .closing)
          set x3 : Tagged Msg := { pair := none, opens := none, ev := e3 }
          set inc3 := TcpLayerTopRecoverable.extendLast inc2 e3
          set cs' := TcpLayerTopRecoverable.csSnoc
            (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2)
            nmId pre inc2 e3
          set es : List (CallsEv Msg) := [.host (.conn nmId x1), .host (.conn nmId x2), .queueReport nmId t .closing]
          have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2, x3].map (HostEv.conn nmId) := by
            rw [toHostLog_append]; rfl
          have hinc3_ent : entries inc3.log =
              ((entries inc.log ++ [.user t .close]) ++ [.wire (.closed t .userClose)]) ++ [.report t .closing] := by
            rw [entries_extendLast_entry, hinc2_ent]
          have hinc3_proto : inc3.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := by
            show proj (entries inc3.log) = (proj (entries inc.log) ++ [.closeRequested t]) ++ [.closed t .userClose]
            rw [hinc3_ent, TcpLayerTopCloseUserRfc.proj_snoc_report, proj_snoc_closed,
              proj_snoc_close_user]
          have hend3 : ended inc3.proto = true := by
            rw [hinc3_proto]; exact ended_snoc_closed _ t .userClose
          have hev3 : ∀ x ∈ inc3.own, x.Ok net := hev_snoc hev2 trivial
          have hinc3_ok : inc3.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
            ⟨net, hnet, hev3, by rw [hinc3_ent]; exact htr3⟩
          have hhost_le2 : ∀ e ∈ (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2],
              ∀ ta, e.time = some ta → ta ≤ t := by
            intro e he ta hta
            rw [List.mem_append, List.mem_singleton] at he
            rcases he with h0 | rfl
            · exact hhost_le1 e h0 ta hta
            · simp [x2, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
          have hre3 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc3]) :=
            incReopens_extendLast_closeAbort hR2
              (by rw [TcpLayerTopRecoverable.names_append, TcpLayerTopRecoverable.names_append]
                  exact List.mem_append_left _ (List.mem_append_left _ hm.in_names))
              (by simp [TcpLayerTopRecoverable.csSnoc, inc2]) hhost_le2 rfl
              (fun _ _ h => by dsimp [e3] at h; cases h)
              (fun _ h => by dsimp [e3] at h; cases h)
              (by rw [hinc3_proto, hinc2_proto]) hinc3_ok
          have hR3_raw : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
              (((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) ++ [HostEv.conn nmId x3]) cs' :=
            TcpLayerTopRecoverable.hostReads_snoc hR2
              (by rw [TcpLayerTopRecoverable.names_append, TcpLayerTopRecoverable.names_append]
                  exact List.mem_append_left _ (List.mem_append_left _ hm.in_names))
              (by simp [TcpLayerTopRecoverable.csSnoc, inc2]) x3 hhost_le2 rfl
              (tagOk_none inc2.pair (.report t .closing) rfl rfl rfl)
              rfl rfl (fun _ _ => trivial)
              (fun _ => by
                unfold nextStart
                rw [show inc3.toConn.proto = inc3.proto from rfl, hinc3_proto,
                  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
              (fun p hp => by rw [stateOf_end_tcbs_empty pre inc2 e3 _ hend3] at hp; cases hp)
              hinc3_ok hre3
          have hR3 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
              (toHostLog (l ++ es)) cs' := by
            rwa [hhost_eq, show toHostLog l ++ [x1, x2, x3].map (HostEv.conn nmId) =
              ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) ++ [HostEv.conn nmId x3] by simp]
          -- `r1` field facts
          have hr1_eq' : r1 = { r with
              now := X,
              owes := false,
              changed := true,
              reopen := TcpLayerTopCloseSpec.reopenStateNoneVal,
              reports := { r.reports with close := conn.CloseReport.Closing, pending := true },
              send_buffer := { r.send_buffer with start := 0#usize, len := 0#usize },
              incarnation := { r.incarnation with
                state := conn.State.Closed,
                ack_owed := false,
                cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
                timers := conn.Timers.NONE,
                send := { r.send with fin := conn.Fin.None },
                retrans := { r.retrans with first_handoff := .None },
                keep_alive_at := seq.FAR,
                user_timeout_at := seq.FAR,
                keep_alive_owed := conn.KeepAlive.No,
                tw_at_far := false } } := by
            simpa [hlen_pos, hlive_nr, TcpLayerTopCloseSpec.resetOwes, TcpLayerTopCloseSpec.closedRow, conn.Conn.cold_mask] using hr1_eq
          have hb_true : b = true := by rw [hb, hr1_eq']; rfl
          have hgen1 : r1.generation = r.generation := by rw [hr1_eq']
          have hst1 : r1.state = .Closed := by rw [hr1_eq']
          have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq']
          have hcm1 : r1.cold_mask = r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := by rw [hr1_eq']
          -- `owedState`, `pendingReports`, `NonDecreasing`, `Kept`
          obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
          obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
          have host' : owedState (l ++ es) = some ost := by
            unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
          have hprs' : pendingReports (l ++ es) = some (prs ++ [(nmId, .closing)]) := by
            unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]
            simp [es, pendingReportsFrom, reportsStep, upsertReport_closing]
          have hcl_none : r.reports.close = conn.CloseReport.None := hrows.live_no_close_report nm.row r hslI hne_cl
          have hrpr1 : rowPendingReports r1 = .closing :: rowPendingReports r := by
            unfold rowPendingReports; rw [hr1_eq']; simp [hcl_none]
          have hnot_mem_r : Report.closing ∉ rowPendingReports r := by
            unfold rowPendingReports; simp [hcl_none]
          have hnot_mem_prs : (nmId, Report.closing) ∉ prs := by
            intro hmem
            obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .closing).mp hmem
            by_cases hji : j = nm.row
            · subst hji
              obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              exact hnot_mem_r hrj
            · exact hne_nmId j rj hji hidj
          have hpnd' : (prs ++ [(nmId, Report.closing)]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hpnd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
            rw [List.mem_singleton] at hy; subst hy; subst hxy
            exact hnot_mem_prs hx
          have hnd_es : NonDecreasing (l ++ es) := by
            have h1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
              have := nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := t)
                (by simpa using hc.non_decreasing) rfl
                (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
                (fun _ h => by cases h)
              simpa using this
            have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.host (.conn nmId x2)]) := by
              have := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
                (e := .host (.conn nmId x2)) (t := t) (by simpa using h1) rfl
                (fun x hx tx' htx' => by
                  rw [List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
                  · simp [x1, e1, CallsEv.time, HostEv.time, Ev.time, Entry.time] at htx'; omega)
                (fun _ h => by cases h)
              simpa using this
            have h3 : NonDecreasing (((l ++ [.host (.conn nmId x1)]) ++ [.host (.conn nmId x2)]) ++
                [.queueReport nmId t .closing]) := by
              have := nonDecreasing_insert (l := (l ++ [.host (.conn nmId x1)]) ++ [.host (.conn nmId x2)]) (m := [])
                (e := .queueReport nmId t .closing) (t := t) (by simpa using h2) rfl
                (fun x hx tx' htx' => by
                  rw [List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · rw [List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx | rfl
                    · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
                    · simp [x1, e1, CallsEv.time, HostEv.time, Ev.time, Entry.time] at htx'; omega
                  · simp [x2, e2, CallsEv.time, HostEv.time, Ev.time, Entry.time, Event.time] at htx'; omega)
                (fun _ h => by cases h)
              simpa using this
            simpa [es, List.append_assoc] using h3
          have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es)
              (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) := by
            obtain ⟨⟨_, _, _, _, hicmp, _⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
            refine ⟨⟨⟨cs', hR3⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
              unmatchedIcmpOk_append hicmp (by simp [es]),
              TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
            · rw [List.flatMap_append, hbe, tookBelow_append]
              simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, x2, e1, e2, TcpProtoSpec.Ev.below]
            · rw [List.flatMap_append, hab_k, tookAbove_append]
              simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, x2, e1, e2, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
            · have hups : ups (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) =
                  ups h ++ [.answer (.Taken, out)] := by simp only [ups, List.filterMap_append]; rfl
              have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es) =
                  (tcpHostForm config.receive_bytes key).madeUp l ++ [.user nmId .taken] := by
                unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
                simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, x2, e1, e2, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
              rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
            · have hdowns : downs (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) = downs h := by
                simp only [downs, List.filterMap_append]; simp [Ev.asDown]
              have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es) =
                  (tcpHostForm config.receive_bytes key).madeDown l := by
                unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
                simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, x2]
              rw [hdowns, hmade]; exact hd
          have hlat' : (tcpHostForm config.receive_bytes key).latest (l ++ es) = t := by
            have hlat_es : (tcpHostForm config.receive_bytes key).latest es = t := by
              change (tcpHostForm config.receive_bytes key).latest
                (([.host (.conn nmId x1)] ++ [.host (.conn nmId x2)]) ++ [.queueReport nmId t .closing]) = t
              rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_append,
                latest_single, latest_single, latest_single]
              change max (max t t) t = t; omega
            rw [TcpLayerTopCloseLog.latest_append, hlat_es]; exact Nat.max_eq_right hlt
          have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
            rw [← ht_eq, hhost_eq]
            intro e he ta hta
            rw [List.mem_append] at he
            rcases he with h0 | h1
            · exact hhost_le e h0 ta hta
            · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl | rfl
              · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
              · simp [x2, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
              · simp [x3, e3, HostEv.time, Ev.time, Entry.time] at hta; omega
          have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
            simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
          have hcs'_nm : cs' nmId = pre ++ [inc3] := by
            simp [cs', TcpLayerTopRecoverable.csSnoc, inc3]
          have hcm_r1 : ColdMaskSound r1 := by
            have h0 := hrows.cold_mask_sound nm.row r hslI
            have hcd := coldMask_clear_deferred_iw r.cold_mask
            have htx_eq : coldTx r1 = coldTx r := by unfold coldTx; rw [hr1_eq']; simp [hst_ss]
            have hrx_imp : coldRx r1 = true → coldRx r = true := by
              intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq'] at hrx
              simp only [TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_false, Bool.or_eq_true] at hrx ⊢
              rcases hrx with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            exact ⟨(fun htx => by rw [hcm1]; exact hcd.2.1 (h0.1 (by rwa [htx_eq] at htx))),
              (fun hrx => by rw [hcm1]; exact hcd.2.2 (h0.2 (hrx_imp hrx)))⟩
          have hwf_r1 : SlotWf laws config cs' (l ++ es) nm.row r1 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hr1_eq']; exact hwfI.1
            · rw [hr1_eq']; exact ringWf_clear hwfI.2.1
            · rw [hr1_eq']; exact hwfI.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.2.2.2.2.1
            · intro _; refine ⟨by rw [hr1_eq']; simp [hlive_nr], by rw [htim1]; simp [conn.Timers.NONE],
                by rw [hcm1]; exact (coldMask_clear_deferred_iw r.cold_mask).1⟩
            · intro hlis; rw [hst1] at hlis; cases hlis
            · intro hft; rw [hst1] at hft; exact False.elim hft
          have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
              TcpProtoSpec.crossingSyns c.proto = false →
              (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
                s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
              (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
                s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
            intro n hn c hc' hnc
            have hn0 : n ∈ names (toHostLog l) := by
              rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
              rcases List.mem_append.mp hn with h0 | h0
              · exact h0
              · simp [names] at h0; rw [h0]; exact hm.in_names
            by_cases hnn : n = nmId
            · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hpre | rfl
              · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
              · have hos : ourSyns inc3.proto = ourSyns inc.proto := by
                  rw [hinc3_proto, ourSyns_snoc_closed, ourSyns_snoc_closeRequested]
                have hps : peerSyns inc3.proto = peerSyns inc.proto := by
                  rw [hinc3_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h), peerSyns_snoc_closeRequested]
                have hrxs3 : rxs inc3.proto = rxs inc.proto := by
                  rw [hinc3_proto]; simp [rxs, List.filterMap_append, Event.rx?]
                have hcr : crossingSyns inc3.proto = crossingSyns inc.proto := by
                  unfold crossingSyns; rw [hos, hrxs3]
                rw [hcr] at hnc; rw [hos, hps]
                exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
            · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
          have hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
              j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j r' c := by
            rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
            rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
            · exact absurd hst1 hst'
            · have hnid := hne_nmId j r' hji
              rw [hcs'_ne _ hnid] at hlast'
              exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
          have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
              ∀ y m, (c.start = .reopened ∧
                c.carried.getLast? = some (.entry (.received y m))) →
                y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
            intro n hn c hc' y m hcar
            have hn0 : n ∈ names (toHostLog l) := by
              rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
              rcases List.mem_append.mp hn with h0 | h0
              · exact h0
              · simp [names] at h0; rw [h0]; exact hm.in_names
            by_cases hnn : n = nmId
            · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hpre | rfl
              · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
              · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
            · rw [hcs'_ne n hnn] at hc'; exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
          have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) := {
            key_eq := hc.key_eq, non_decreasing := hnd_es, clock_eq := by rw [hlat', ht_eq]
            host_time_le := hhost_le', owed_cap_pos := hc.owed_cap_pos, owed_cap_ok := hc.owed_cap_ok,
            owed_len_le := hc.owed_len_le, owed_start_lt := hc.owed_start_lt,
            turn_bound := fun n hn => hc.turn_bound n (by rwa [show s'.rows = t_rows from rfl, hset.1] at hn),
            deferred_clock := fun hm0 => Nat.le_trans (hc.deferred_clock hm0) hle,
            row_now_le := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hXle
              · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle
            row_ecn_hold_clock := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
              · subst j; subst r'
                exact EcnHoldClock.of_closed hst1
              · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hle }
          have hq' : HostQueueInv mem laws s' (l ++ es) := {
            owed_match := ⟨ost, host', hlen, hk1, hnd_ab,
              fun n en hm0 => by
                obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hmatj⟩ := hab1 n en hm0
                by_cases hji : j = nm.row
                · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                  rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                  rw [hlive_nr] at hrstj; cases hrstj
                · exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hmatj⟩,
              fun j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst' => by
                rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                · rw [hr1_eq', hlive_nr] at hrst'; cases hrst'
                · exact hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'⟩
            deferred_rows_sync := fun ⟨j, r', hsl, hst', hcd'⟩ => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact absurd hst1 hst'
              · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst', hcd'⟩
            deferred_row_logged := fun j r' hsl hst' hcd' => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact absurd hst1 hst'
              · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst' hcd')
            deferred_owed_imp := hq.deferred_owed_imp
            deferred_mask_bits := hq.deferred_mask_bits
            deferred_at_far := hq.deferred_at_far
            reports_owed_sound := fun hb0 => by rw [show s'.reports_owed = b from rfl, hb_true] at hb0; cases hb0
            advice_owed_sound := fun hao j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hq.advice_owed_sound hao nm.row r hslI
              · exact hq.advice_owed_sound hao j r' hsl0
            pending_reports_match := ⟨prs ++ [(nmId, .closing)], hprs', hpnd',
              fun j r' hsl => by
                rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                · rw [hrpr1, hr1_eq']; simp
                · exact hp1 j r' hsl0,
              fun n rep => by
                rw [List.mem_append, List.mem_singleton]
                constructor
                · rintro (h0 | h1)
                  · obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 n rep).mp h0
                    by_cases hji : j = nm.row
                    · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                      rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                      exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
                        by rw [hrpr1]; exact List.mem_cons_of_mem _ hrj⟩
                    · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
                  · cases h1
                    exact ⟨nm.row, r1, hslotI', by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1],
                      by rw [hrpr1]; exact List.mem_cons_self ..⟩
                · rintro ⟨j, r', hsl', hid', hr'⟩
                  rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hrpr1, List.mem_cons] at hr'
                    have hid0 : nmId = n := by unfold slotRecordId at hid'; rw [hgen1] at hid'; exact hid'
                    rcases hr' with rfl | hr0
                    · exact Or.inr (Prod.ext hid0.symm rfl)
                    · exact Or.inl ((hp2 n rep).mpr ⟨nm.row, r, hslI, hid0, hr0⟩)
                  · exact Or.inl ((hp2 n rep).mpr ⟨j, r', hsl0, hid', hr'⟩)⟩ }
          have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
              nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
            intro n hn c hc' hns
            have hn0 : n ∈ names (toHostLog l) := by
              rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
              rcases List.mem_append.mp hn with h0 | h0
              · exact h0
              · simp [names] at h0; rw [h0]; exact hm.in_names
            by_cases hnn : n = nmId
            · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hpre | rfl
              · exact hrows.listen_start_clean nmId hm.in_names c
                  (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
              · exfalso
                have hfr : nextStart inc3.toConn = .fresh := by
                  have hp : inc3.toConn.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := hinc3_proto
                  unfold nextStart
                  rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  rfl
                rw [hfr] at hns; cases hns
            · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
          have hrows' : RowsInv mem laws config key s' cs' (l ++ es) := {
            count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hle0⟩
            gen_mono := fun j r' g hsl hnm' => by
              have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
                rcases List.mem_append.mp hnm' with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hgen1]; exact hrows.gen_mono nm.row r g hslI hnm0
              · exact hrows.gen_mono j r' g hsl0 hnm0
            cold_mask_sound := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact hcm_r1
              · exact hrows.cold_mask_sound j r' hsl0
            live_no_reset := fun j r' hsl hst => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact absurd hst1 hst
              · exact hrows.live_no_reset j r' hsl0 hst
            live_no_close_report := fun j r' hsl hst => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact absurd hst1 hst
              · exact hrows.live_no_close_report j r' hsl0 hst
            est_fin_none := fun j r' hsl established => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at established; cases established
              · exact hrows.est_fin_none j r' hsl0 established
            est_recv_fin := fun j r' hsl established => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at established; cases established
              · exact hrows.est_recv_fin j r' hsl0 established
            rx_shift_eq := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hrows.rx_shift_eq nm.row r hslI
              · exact hrows.rx_shift_eq j r' hsl0
            retrans_limits_wf := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hrows.retrans_limits_wf nm.row r hslI
              · exact hrows.retrans_limits_wf j r' hsl0
            syn_una_iss_sync := fun j r' hsl hft => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at hft; exact False.elim hft
              · exact hrows.syn_una_iss_sync j r' hsl0 hft
            ts_offset_sync := fun j r' hsl hft => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at hft; exact False.elim hft
              · exact hrows.ts_offset_sync j r' hsl0 hft
            receive_shift_sync := fun j r' hsl hft => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at hft; exact False.elim hft
              · exact hrows.receive_shift_sync j r' hsl0 hft
            pre_sync_clean := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
                rw [hr1_eq']
                rcases hearly with hst | hst
                · exact ((hrows.pre_sync_clean nm.row r hslI).2.1 hst).2.2.2
                · exact (hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst])).2.2.2.2.2.2.2.2.2.2.2.2.2.1
              · exact hrows.pre_sync_clean j r' hsl0
            send_max_le_buf := fun j r' hsl hft => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at hft; exact False.elim hft
              · exact hrows.send_max_le_buf j r' hsl0 hft
            reopen_no_syn_data := hreop'
            all_syns_ws := hall_syns'
            listen_start_clean := hls'
            slot_wf := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
              · exact hwf_r1
              · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
                  (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
            closed_inc_ended := fun n hn c hc' hnot => by
              have hn0 : n ∈ names (toHostLog l) := by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
                rcases List.mem_append.mp hn with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names
              by_cases hself : n = nmId ∧ c = inc3
              · obtain ⟨rfl, rfl⟩ := hself
                refine ⟨hend3, ⟨net, hnet, by rw [hinc3_ent]; exact htr3,
                  by rw [hinc3_proto]; exact owedReplies_snoc_closed _ _ t .userClose,
                  by rw [hinc3_proto]; exact pendingAbort_snoc_closed _ _ t .userClose,
                  fun _ => hend3, by rw [hinc3_ent]; exact hno3,
                  fun _ => Or.inr hend3, fun _ => hend3,
                  fun _ _ _ _ _ => Or.inr (Or.inr hend3),
                  fun _ _ _ _ _ _ _ => Or.inr hend3⟩, fun hrec' =>
                  closed_inc_ack_of_recoverable hR3 (hreop' nmId hn) (hls' nmId hn)
                    (hall_syns' nmId hn inc3 hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend3⟩
              · have hc0 : c ∈ cs n := by
                  by_cases hnn : n = nmId
                  · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
                    rcases hc' with hpre | rfl
                    · rw [hcs_eq]; exact List.mem_append_left _ hpre
                    · exact absurd ⟨rfl, rfl⟩ hself
                  · rwa [hcs'_ne n hnn] at hc'
                have hnot0 : ¬ ActiveRowOwns mem laws s l n c := by
                  rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
                  by_cases hji : j = nm.row
                  · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                    rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                    subst hidj; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
                    rcases hc' with hpre | rfl
                    · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
                      rw [hrmij.not_ended] at he; cases he
                    · exact hself ⟨rfl, rfl⟩
                  · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
                      rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
                obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
                exact ⟨hend0, hpack, fun hrec' =>
                  closed_inc_ack_of_recoverable hR3 (hreop' n hn) (hls' n hn)
                    (hall_syns' n hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend0⟩
            unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
              rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
              · rw [hst1] at hf1; cases hf1
              · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
                · rw [hst1] at hf2; cases hf2
                · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
            unique_listen := fun j1 j2 r1' r2' hj12 hs1 hs2 hl1 hl2 hp => by
              rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
              · rw [hst1] at hl1; cases hl1
              · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
                · rw [hst1] at hl2; cases hl2
                · exact hrows.unique_listen j1 j2 r1' r2' hj12 hs10 hs20 hl1 hl2 hp
            reopen_saved_sync := fun j r' c hact hftw => by
              obtain ⟨hji, ha0⟩ := hactBack j r' c hact
              have hnid := hne_nmId j r' hji
              obtain ⟨h1, h2, sv, pre0, prev, hsv, hcs_prev, hrest, hrestSeat⟩ := hrows.reopen_saved_sync j r' c ha0 hftw
              exact ⟨h1, h2, sv, pre0, prev, hsv, by rw [hcs'_ne _ hnid]; exact hcs_prev, hrest, hrestSeat⟩ }
          have hnbdue : NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) := by
            constructor
            · exact {
                rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
                persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
                persist_at_una := fun j r' c hact =>
                  (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
                time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
                time_wait_only := fun j r' hsl hntw => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · exact ⟨by rw [htim1]; simp [conn.Timers.NONE], by rw [hr1_eq']⟩
                  · exact hnb.time_wait_only j r' hsl0 hntw
                user_timeout_valid := fun j r' hsl hut_ne => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq'] at hut_ne; exact absurd rfl hut_ne
                  · exact hnb.user_timeout_valid j r' hsl0 hut_ne
                idle_positive_and_eligible := fun j r' hsl hne0 => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE]) hne0
                  · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
                idle_deadlines_exact := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
                  · exact hnb.idle_deadlines_exact j r' hsl0
                rtt_min_floor := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq']; exact hnb.rtt_min_floor nm.row r hslI
                  · exact hnb.rtt_min_floor j r' hsl0
                timers_wake_eq := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [htim1]; exact timers_none_wake_eq
                  · exact hnb.timers_wake_eq j r' hsl0 }
            · exact {
                owed_conn_replies := fun j r' c hact ho => hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho
                active_open_syn_due := fun j r' c hact hst hni =>
                  (hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
                fin_queued_ready := fun j r' c hact h1 h2 h3 hfree =>
                  hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3 hfree
                ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
                  obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
                  refine ⟨h1, h2, h3, ?_⟩
                  rcases hdisj with h | ⟨a, b0, hd⟩ | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
                  · exact Or.inr (Or.inr h)
                unacked_rto_armed := fun j r' c t0 hact heo => by
                  obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 (hactBack j r' c hact).2 heo
                  refine ⟨h1, ?_⟩
                  rcases hdisj with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (h.clock_mono hle))
                unacked_retransmit_armed := fun j r' c hact hlt => by
                  rcases hdue.unacked_retransmit_armed j r' c (hactBack j r' c hact).2 hlt with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (h.clock_mono hle))
                  · exact Or.inr (Or.inr h)
                zwp_armed := fun j r' c b0 hact hpw hlen0 => by
                  obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
                  refine ⟨fun h => ?_, fun h => ?_⟩
                  · rcases h1 h with h0 | h0 | hrt_zwp | h0
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                    · exact Or.inr (Or.inr (Or.inr (h0.clock_mono hle)))
                  · rcases h2 h with h0 | h0 | h0
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (h0.clock_mono hle))
                fin_queued_progress := fun j r' c hact hfq => by
                  rcases hdue.fin_queued_progress j r' c (hactBack j r' c hact).2 hfq with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
                unsent_progress := fun j r' c hact hft hne hbuf huna => by
                  rcases hdue.unsent_progress j r' c (hactBack j r' c hact).2 hft hne hbuf huna with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
                pending_reset_tracked := fun j r' hsl hrst' => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq', hlive_nr] at hrst'; exact absurd rfl hrst'
                  · exact hdue.pending_reset_tracked j r' hsl0 hrst'
                pending_report_pullable := fun j r' c hact hnp => by
                  obtain ⟨h1, _⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
                  exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_true]⟩ }
          have hrel' : TcpTopRel mem laws config key s' (l ++ es)
              (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) := by
            refine
              { kept := hkept'
                clock_inv := hclk'
                host_queue := hq'
                witness := ⟨cs', hR3, hrows', hnbdue.1, hnbdue.2⟩
                no_wire_close := by
                  rw [hhost_eq]
                  apply hrel.no_wire_close.append
                  apply NoWireClose.taggedList
                  intro tag member _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl
                  all_goals (intro equal; cases equal)
                open_first := by
                  rw [hhost_eq]
                  apply hrel.open_first.append
                  apply NoActiveOpen.taggedList
                  intro tag member _ _ _ _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl
                  all_goals (intro equal; cases equal) }
          have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
              TcpLayerTopRowsInvPlus.RecordsInv laws s' cs' := fun hrec =>
            TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hset.1
              (fun j hj => (hset.2 j).trans (ite_eq_right hj)) hslI
              ((hset.2 nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
          refine ⟨(.Taken, out), s', es, hcall, hrel', ?_, ?_, cs', hR3, hrows', hnbdue.1, hnbdue.2, hrecs⟩
          · intro e he t0 ht0
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl <;> (cases ht0; rfl)
          · apply onTime_of_close_abort_step hc hreads hrows hclk' hq' hR3 hrows'
              (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
              (by change s'.clock.val ≤ t; rw [ht_eq])
              ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
              (fun n hn => by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
                rcases List.mem_append.mp hn with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names)
              rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
              (Or.inr ⟨[.closeRequested t, .closed t .userClose],
                by rw [hinc3_proto, List.append_assoc]; rfl,
                (fun e he rx h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> cases h),
                (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl),
                List.cons_ne_nil _ _, hend3⟩)
            simp [es]
        · -- **Subcase 2b: `Listen` OR `SynSent` with `r.send_buffer.len.val = 0` (2-step, no report)**
          have hq_zero : queued inc.agreed (entries inc.log) = 0 := by
            rcases hearly with hst | hst
            · exact queued_zero_of_listen inc.agreed (entries inc.log) inc.start.isReopened
                (userCallsStateOk_of_endpoint htr_inc) (hm.listen_sync hst).2.1
            · have hlen0 : r.send_buffer.len.val = 0 := by
                by_contra hpos; exact hrep_cl ⟨hst, Nat.pos_of_ne_zero hpos⟩
              have hw := hm.written_eq (by simp [HasFourTuple, hst])
              unfold queued; rw [hw, hlen0]; omega
          have hno2 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
              (entries inc2.log) inc.start.isReopened := by
            rw [hinc2_ent]; exact hno2_zero hq_zero
          have hres_r1 : res = .Ok () ∧
              r1 = { r with
                now := X,
                owes := false,
                changed := true,
                reopen := TcpLayerTopCloseSpec.reopenStateNoneVal,
                send_buffer := match r.state with
                  | conn.State.SynSent => { r.send_buffer with start := 0#usize, len := 0#usize }
                  | _ => r.send_buffer,
                incarnation := { r.incarnation with
                  state := conn.State.Closed,
                  ack_owed := false,
                  cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
                  timers := conn.Timers.NONE,
                  send := { r.send with fin := conn.Fin.None },
                  retrans := { r.retrans with first_handoff := .None },
                  keep_alive_at := seq.FAR,
                  user_timeout_at := seq.FAR,
                  keep_alive_owed := conn.KeepAlive.No,
                  tw_at_far := false } } := by
            rcases hearly with hst | hst
            · obtain ⟨hres_ok, hr1_eq⟩ := hlisten_sp hfin_none hst
              exact ⟨hres_ok, by rw [hst]; simpa [hlive_nr, TcpLayerTopCloseSpec.resetOwes, TcpLayerTopCloseSpec.closedRow, conn.Conn.cold_mask] using hr1_eq⟩
            · have hlen0 : ¬ (r.send_buffer.len.val > 0) := fun h => hrep_cl ⟨hst, h⟩
              obtain ⟨hres_ok, hr1_eq⟩ := hsynsent_sp hfin_none hst
              exact ⟨hres_ok, by rw [hst]; simpa [hlen0, hlive_nr, TcpLayerTopCloseSpec.resetOwes, TcpLayerTopCloseSpec.closedRow, conn.Conn.cold_mask] using hr1_eq⟩
          obtain ⟨hres_ok, hr1_eq'⟩ := hres_r1
          have hans_taken : ans = .Taken := hok_ans hres_ok
          subst hans_taken
          have hrep_eq : r1.reports = r.reports := by rw [hr1_eq']
          have hb_eq : b = s.reports_owed := by rw [hb, hrep_eq]; exact reports_owed_keep hrel hrow
          have hgen1 : r1.generation = r.generation := by rw [hr1_eq']
          have hst1 : r1.state = .Closed := by rw [hr1_eq']
          have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq']
          have hcm1 : r1.cold_mask = r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := by rw [hr1_eq']
          set cs' := TcpLayerTopRecoverable.csSnoc
            (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2
          set es : List (CallsEv Msg) := [.host (.conn nmId x1), .host (.conn nmId x2)]
          have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
            rw [toHostLog_append]; rfl
          have hR2' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
              (toHostLog (l ++ es)) cs' := by
            rwa [hhost_eq, show toHostLog l ++ [x1, x2].map (HostEv.conn nmId) =
              (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2] by simp]
          obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
          obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
          have host' : owedState (l ++ es) = some ost := by
            unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
          have hprs' : pendingReports (l ++ es) = some prs := by
            unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
          have hnd_es : NonDecreasing (l ++ es) := by
            have h1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
              have := nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := t)
                (by simpa using hc.non_decreasing) rfl
                (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
                (fun _ h => by cases h)
              simpa using this
            have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.host (.conn nmId x2)]) := by
              have := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
                (e := .host (.conn nmId x2)) (t := t) (by simpa using h1) rfl
                (fun x hx tx' htx' => by
                  rw [List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
                  · simp [x1, e1, CallsEv.time, HostEv.time, Ev.time, Entry.time] at htx'; omega)
                (fun _ h => by cases h)
              simpa using this
            simpa [es, List.append_assoc] using h2
          have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es)
              (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) := by
            obtain ⟨⟨_, _, _, _, hicmp, _⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
            refine ⟨⟨⟨cs', hR2'⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
              unmatchedIcmpOk_append hicmp (by simp [es]),
              TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
            · rw [List.flatMap_append, hbe, tookBelow_append]
              simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, x2, e1, e2, TcpProtoSpec.Ev.below]
            · rw [List.flatMap_append, hab_k, tookAbove_append]
              simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, x2, e1, e2, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
            · have hups : ups (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) =
                  ups h ++ [.answer (.Taken, out)] := by simp only [ups, List.filterMap_append]; rfl
              have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es) =
                  (tcpHostForm config.receive_bytes key).madeUp l ++ [.user nmId .taken] := by
                unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
                simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, x2, e1, e2, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
              rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
            · have hdowns : downs (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) = downs h := by
                simp only [downs, List.filterMap_append]; simp [Ev.asDown]
              have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es) =
                  (tcpHostForm config.receive_bytes key).madeDown l := by
                unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
                simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, x2]
              rw [hdowns, hmade]; exact hd
          have hlat' : (tcpHostForm config.receive_bytes key).latest (l ++ es) = t := by
            have hlat_es : (tcpHostForm config.receive_bytes key).latest es = t := by
              change (tcpHostForm config.receive_bytes key).latest ([.host (.conn nmId x1)] ++ [.host (.conn nmId x2)]) = t
              rw [TcpLayerTopCloseLog.latest_append, latest_single, latest_single]
              change max t t = t; omega
            rw [TcpLayerTopCloseLog.latest_append, hlat_es]; exact Nat.max_eq_right hlt
          have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
            rw [← ht_eq, hhost_eq]
            intro e he ta hta
            rw [List.mem_append] at he
            rcases he with h0 | h1
            · exact hhost_le e h0 ta hta
            · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl
              · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
              · simp [x2, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
          have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
            simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
          have hcs'_nm : cs' nmId = pre ++ [inc2] := by
            simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
          have hcm_r1 : ColdMaskSound r1 := by
            have h0 := hrows.cold_mask_sound nm.row r hslI
            have hcd := coldMask_clear_deferred_iw r.cold_mask
            have htx_eq : coldTx r1 = coldTx r := by
              unfold coldTx; rw [hr1_eq']; rcases hearly with hst | hst <;> simp [hst]
            have hrx_imp : coldRx r1 = true → coldRx r = true := by
              intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq'] at hrx
              simp only [TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_false, Bool.or_eq_true] at hrx ⊢
              rcases hrx with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            exact ⟨(fun htx => by rw [hcm1]; exact hcd.2.1 (h0.1 (by rwa [htx_eq] at htx))),
              (fun hrx => by rw [hcm1]; exact hcd.2.2 (h0.2 (hrx_imp hrx)))⟩
          have hwf_r1 : SlotWf laws config cs' (l ++ es) nm.row r1 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hr1_eq']; exact hwfI.1
            · rw [hr1_eq']; rcases hearly with hst | hst
              · rw [hst]; exact hwfI.2.1
              · rw [hst]; exact ringWf_clear hwfI.2.1
            · rw [hr1_eq']; exact hwfI.2.2.1
            · rw [hr1_eq']; rcases hearly with hst | hst <;> (rw [hst]; exact hwfI.2.2.2.1)
            · rw [hr1_eq']; exact hwfI.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.2.2.2.1
            · rw [hr1_eq']; exact hwfI.2.2.2.2.2.2.2.2.2.2.2.2.1
            · intro _; refine ⟨by rw [hr1_eq']; simp [hlive_nr], by rw [htim1]; simp [conn.Timers.NONE],
                by rw [hcm1]; exact (coldMask_clear_deferred_iw r.cold_mask).1⟩
            · intro hlis; rw [hst1] at hlis; cases hlis
            · intro hft; rw [hst1] at hft; exact False.elim hft
          have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
              TcpProtoSpec.crossingSyns c.proto = false →
              (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
                s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
              (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
                s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
            intro n hn c hc' hnc
            have hn0 : n ∈ names (toHostLog l) := by
              rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
              rcases List.mem_append.mp hn with h0 | h0
              · exact h0
              · simp [names] at h0; rw [h0]; exact hm.in_names
            by_cases hnn : n = nmId
            · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hpre | rfl
              · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
              · have hos : ourSyns inc2.proto = ourSyns inc.proto := by
                  rw [hinc2_proto, ourSyns_snoc_closed, ourSyns_snoc_closeRequested]
                have hps : peerSyns inc2.proto = peerSyns inc.proto := by
                  rw [hinc2_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h), peerSyns_snoc_closeRequested]
                have hrxs2 : rxs inc2.proto = rxs inc.proto := by
                  rw [hinc2_proto]; simp [rxs, List.filterMap_append, Event.rx?]
                have hcr : crossingSyns inc2.proto = crossingSyns inc.proto := by
                  unfold crossingSyns; rw [hos, hrxs2]
                rw [hcr] at hnc; rw [hos, hps]
                exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
            · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
          have hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
              j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j r' c := by
            rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
            rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
            · exact absurd hst1 hst'
            · have hnid := hne_nmId j r' hji
              rw [hcs'_ne _ hnid] at hlast'
              exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
          have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
              ∀ y m, (c.start = .reopened ∧
                c.carried.getLast? = some (.entry (.received y m))) →
                y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
            intro n hn c hc' y m hcar
            have hn0 : n ∈ names (toHostLog l) := by
              rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
              rcases List.mem_append.mp hn with h0 | h0
              · exact h0
              · simp [names] at h0; rw [h0]; exact hm.in_names
            by_cases hnn : n = nmId
            · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hpre | rfl
              · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
              · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
            · rw [hcs'_ne n hnn] at hc'; exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
          have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) := {
            key_eq := hc.key_eq, non_decreasing := hnd_es, clock_eq := by rw [hlat', ht_eq]
            host_time_le := hhost_le', owed_cap_pos := hc.owed_cap_pos, owed_cap_ok := hc.owed_cap_ok,
            owed_len_le := hc.owed_len_le, owed_start_lt := hc.owed_start_lt,
            turn_bound := fun n hn => hc.turn_bound n (by rwa [show s'.rows = t_rows from rfl, hset.1] at hn),
            deferred_clock := fun hm0 => Nat.le_trans (hc.deferred_clock hm0) hle,
            row_now_le := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hXle
              · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle
            row_ecn_hold_clock := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
              · subst j; subst r'
                exact EcnHoldClock.of_closed hst1
              · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hle }
          have hq' : HostQueueInv mem laws s' (l ++ es) := {
            owed_match := ⟨ost, host', hlen, hk1, hnd_ab,
              fun n en hm0 => by
                obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hmatj⟩ := hab1 n en hm0
                by_cases hji : j = nm.row
                · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                  rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                  rw [hlive_nr] at hrstj; cases hrstj
                · exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hmatj⟩,
              fun j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst' => by
                rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                · rw [hr1_eq', hlive_nr] at hrst'; cases hrst'
                · exact hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'⟩
            deferred_rows_sync := fun ⟨j, r', hsl, hst', hcd'⟩ => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact absurd hst1 hst'
              · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst', hcd'⟩
            deferred_row_logged := fun j r' hsl hst' hcd' => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact absurd hst1 hst'
              · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst' hcd')
            deferred_owed_imp := hq.deferred_owed_imp
            deferred_mask_bits := hq.deferred_mask_bits
            deferred_at_far := hq.deferred_at_far
            reports_owed_sound := fun hb0 j r' hsl => by
              rw [show s'.reports_owed = b from rfl, hb_eq] at hb0
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hrep_eq]; exact hq.reports_owed_sound hb0 nm.row r hslI
              · exact hq.reports_owed_sound hb0 j r' hsl0
            advice_owed_sound := fun hao j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hq.advice_owed_sound hao nm.row r hslI
              · exact hq.advice_owed_sound hao j r' hsl0
            pending_reports_match := ⟨prs, hprs', hpnd,
              fun j r' hsl => by
                rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                · unfold rowPendingReports; rw [hrep_eq]; exact hp1 nm.row r hslI
                · exact hp1 j r' hsl0,
              fun n rep => by
                rw [hp2]
                constructor
                · rintro ⟨j, rj, hslj, hidj, hrj⟩
                  by_cases hji : j = nm.row
                  · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                    rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                    exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
                      by unfold rowPendingReports; rw [hrep_eq]; exact hrj⟩
                  · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
                · rintro ⟨j, r', hsl', hid', hr'⟩
                  rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · exact ⟨nm.row, r, hslI, by unfold slotRecordId at hid'; rw [hgen1] at hid'; exact hid',
                      by unfold rowPendingReports at hr'; rw [hrep_eq] at hr'; exact hr'⟩
                  · exact ⟨j, r', hsl0, hid', hr'⟩⟩ }
          have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
              nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
            intro n hn c hc' hns
            have hn0 : n ∈ names (toHostLog l) := by
              rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
              rcases List.mem_append.mp hn with h0 | h0
              · exact h0
              · simp [names] at h0; rw [h0]; exact hm.in_names
            by_cases hnn : n = nmId
            · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hpre | rfl
              · exact hrows.listen_start_clean nmId hm.in_names c
                  (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
              · exfalso
                have hfr : nextStart inc2.toConn = .fresh := by
                  have hp : inc2.toConn.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := hinc2_proto
                  unfold nextStart
                  rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  rfl
                rw [hfr] at hns; cases hns
            · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
          have hrows' : RowsInv mem laws config key s' cs' (l ++ es) := {
            count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hle0⟩
            gen_mono := fun j r' g hsl hnm' => by
              have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
                rcases List.mem_append.mp hnm' with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hgen1]; exact hrows.gen_mono nm.row r g hslI hnm0
              · exact hrows.gen_mono j r' g hsl0 hnm0
            cold_mask_sound := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact hcm_r1
              · exact hrows.cold_mask_sound j r' hsl0
            live_no_reset := fun j r' hsl hst => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact absurd hst1 hst
              · exact hrows.live_no_reset j r' hsl0 hst
            live_no_close_report := fun j r' hsl hst => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact absurd hst1 hst
              · exact hrows.live_no_close_report j r' hsl0 hst
            est_fin_none := fun j r' hsl established => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at established; cases established
              · exact hrows.est_fin_none j r' hsl0 established
            est_recv_fin := fun j r' hsl established => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at established; cases established
              · exact hrows.est_recv_fin j r' hsl0 established
            rx_shift_eq := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hrows.rx_shift_eq nm.row r hslI
              · exact hrows.rx_shift_eq j r' hsl0
            retrans_limits_wf := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hrows.retrans_limits_wf nm.row r hslI
              · exact hrows.retrans_limits_wf j r' hsl0
            syn_una_iss_sync := fun j r' hsl hft => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at hft; exact False.elim hft
              · exact hrows.syn_una_iss_sync j r' hsl0 hft
            ts_offset_sync := fun j r' hsl hft => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at hft; exact False.elim hft
              · exact hrows.ts_offset_sync j r' hsl0 hft
            receive_shift_sync := fun j r' hsl hft => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at hft; exact False.elim hft
              · exact hrows.receive_shift_sync j r' hsl0 hft
            pre_sync_clean := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
                rw [hr1_eq']
                rcases hearly with hst | hst
                · exact ((hrows.pre_sync_clean nm.row r hslI).2.1 hst).2.2.2
                · exact (hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst])).2.2.2.2.2.2.2.2.2.2.2.2.2.1
              · exact hrows.pre_sync_clean j r' hsl0
            send_max_le_buf := fun j r' hsl hft => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hst1] at hft; exact False.elim hft
              · exact hrows.send_max_le_buf j r' hsl0 hft
            reopen_no_syn_data := hreop'
            all_syns_ws := hall_syns'
            listen_start_clean := hls'
            slot_wf := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
              · exact hwf_r1
              · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
                  (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
            closed_inc_ended := fun n hn c hc' hnot => by
              have hn0 : n ∈ names (toHostLog l) := by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
                rcases List.mem_append.mp hn with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names
              by_cases hself : n = nmId ∧ c = inc2
              · obtain ⟨rfl, rfl⟩ := hself
                refine ⟨hend2, ⟨net, hnet, by rw [hinc2_ent]; exact htr2,
                  by rw [hinc2_proto]; exact owedReplies_snoc_closed _ _ t .userClose,
                  by rw [hinc2_proto]; exact pendingAbort_snoc_closed _ _ t .userClose,
                  fun _ => hend2, hno2,
                  fun _ => Or.inr hend2, fun _ => hend2,
                  fun _ _ _ _ _ => Or.inr (Or.inr hend2),
                  fun _ _ _ _ _ _ _ => Or.inr hend2⟩, fun hrec' =>
                  closed_inc_ack_of_recoverable hR2' (hreop' nmId hn) (hls' nmId hn)
                    (hall_syns' nmId hn inc2 hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend2⟩
              · have hc0 : c ∈ cs n := by
                  by_cases hnn : n = nmId
                  · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
                    rcases hc' with hpre | rfl
                    · rw [hcs_eq]; exact List.mem_append_left _ hpre
                    · exact absurd ⟨rfl, rfl⟩ hself
                  · rwa [hcs'_ne n hnn] at hc'
                have hnot0 : ¬ ActiveRowOwns mem laws s l n c := by
                  rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
                  by_cases hji : j = nm.row
                  · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                    rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                    subst hidj; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
                    rcases hc' with hpre | rfl
                    · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
                      rw [hrmij.not_ended] at he; cases he
                    · exact hself ⟨rfl, rfl⟩
                  · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
                      rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
                obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
                exact ⟨hend0, hpack, fun hrec' =>
                  closed_inc_ack_of_recoverable hR2' (hreop' n hn) (hls' n hn)
                    (hall_syns' n hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend0⟩
            unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
              rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
              · rw [hst1] at hf1; cases hf1
              · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
                · rw [hst1] at hf2; cases hf2
                · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
            unique_listen := fun j1 j2 r1' r2' hj12 hs1 hs2 hl1 hl2 hp => by
              rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
              · rw [hst1] at hl1; cases hl1
              · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
                · rw [hst1] at hl2; cases hl2
                · exact hrows.unique_listen j1 j2 r1' r2' hj12 hs10 hs20 hl1 hl2 hp
            reopen_saved_sync := fun j r' c hact hftw => by
              obtain ⟨hji, ha0⟩ := hactBack j r' c hact
              have hnid := hne_nmId j r' hji
              obtain ⟨h1, h2, sv, pre0, prev, hsv, hcs_prev, hrest, hrestSeat⟩ := hrows.reopen_saved_sync j r' c ha0 hftw
              exact ⟨h1, h2, sv, pre0, prev, hsv, by rw [hcs'_ne _ hnid]; exact hcs_prev, hrest, hrestSeat⟩ }
          have hnbdue : NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) := by
            constructor
            · exact {
                rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
                persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
                persist_at_una := fun j r' c hact =>
                  (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
                time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
                time_wait_only := fun j r' hsl hntw => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · exact ⟨by rw [htim1]; simp [conn.Timers.NONE], by rw [hr1_eq']⟩
                  · exact hnb.time_wait_only j r' hsl0 hntw
                user_timeout_valid := fun j r' hsl hut_ne => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq'] at hut_ne; exact absurd rfl hut_ne
                  · exact hnb.user_timeout_valid j r' hsl0 hut_ne
                idle_positive_and_eligible := fun j r' hsl hne0 => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE]) hne0
                  · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
                idle_deadlines_exact := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
                  · exact hnb.idle_deadlines_exact j r' hsl0
                rtt_min_floor := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq']; exact hnb.rtt_min_floor nm.row r hslI
                  · exact hnb.rtt_min_floor j r' hsl0
                timers_wake_eq := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [htim1]; exact timers_none_wake_eq
                  · exact hnb.timers_wake_eq j r' hsl0 }
            · exact {
                owed_conn_replies := fun j r' c hact ho => hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho
                active_open_syn_due := fun j r' c hact hst hni =>
                  (hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
                fin_queued_ready := fun j r' c hact h1 h2 h3 hfree =>
                  hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3 hfree
                ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
                  obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
                  refine ⟨h1, h2, h3, ?_⟩
                  rcases hdisj with h | ⟨a, b0, hd⟩ | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
                  · exact Or.inr (Or.inr h)
                unacked_rto_armed := fun j r' c t0 hact heo => by
                  obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 (hactBack j r' c hact).2 heo
                  refine ⟨h1, ?_⟩
                  rcases hdisj with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (h.clock_mono hle))
                unacked_retransmit_armed := fun j r' c hact hlt => by
                  rcases hdue.unacked_retransmit_armed j r' c (hactBack j r' c hact).2 hlt with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (h.clock_mono hle))
                  · exact Or.inr (Or.inr h)
                zwp_armed := fun j r' c b0 hact hpw hlen0 => by
                  obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
                  refine ⟨fun h => ?_, fun h => ?_⟩
                  · rcases h1 h with h0 | h0 | hrt_zwp | h0
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                    · exact Or.inr (Or.inr (Or.inr (h0.clock_mono hle)))
                  · rcases h2 h with h0 | h0 | h0
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (h0.clock_mono hle))
                fin_queued_progress := fun j r' c hact hfq => by
                  rcases hdue.fin_queued_progress j r' c (hactBack j r' c hact).2 hfq with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
                unsent_progress := fun j r' c hact hft hne hbuf huna => by
                  rcases hdue.unsent_progress j r' c (hactBack j r' c hact).2 hft hne hbuf huna with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
                pending_reset_tracked := fun j r' hsl hrst' => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq', hlive_nr] at hrst'; exact absurd rfl hrst'
                  · exact hdue.pending_reset_tracked j r' hsl0 hrst'
                pending_report_pullable := fun j r' c hact hnp => by
                  obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
                  exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_eq]; exact h2⟩ }
          have hrel' : TcpTopRel mem laws config key s' (l ++ es)
              (h ++ [.above (.call (.Close nm, data, out)), .up (.answer (.Taken, out))]) := by
            refine
              { kept := hkept'
                clock_inv := hclk'
                host_queue := hq'
                witness := ⟨cs', hR2', hrows', hnbdue.1, hnbdue.2⟩
                no_wire_close := by
                  rw [hhost_eq]
                  apply hrel.no_wire_close.append
                  apply NoWireClose.taggedList
                  intro tag member _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl
                  all_goals (intro equal; cases equal)
                open_first := by
                  rw [hhost_eq]
                  apply hrel.open_first.append
                  apply NoActiveOpen.taggedList
                  intro tag member _ _ _ _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl
                  all_goals (intro equal; cases equal) }
          have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
              TcpLayerTopRowsInvPlus.RecordsInv laws s' cs' := fun hrec =>
            TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hset.1
              (fun j hj => (hset.2 j).trans (ite_eq_right hj)) hslI
              ((hset.2 nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
          refine ⟨(.Taken, out), s', es, hcall, hrel', ?_, ?_, cs', hR2', hrows', hnbdue.1, hnbdue.2, hrecs⟩
          · intro e he t0 ht0
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> (cases ht0; rfl)
          · apply onTime_of_close_abort_step hc hreads hrows hclk' hq' hR2' hrows'
              (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
              (by change s'.clock.val ≤ t; rw [ht_eq])
              ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
              (fun n hn => by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
                rcases List.mem_append.mp hn with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names)
              rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
              (Or.inr ⟨[.closeRequested t, .closed t .userClose],
                by rw [hinc2_proto, List.append_assoc]; rfl,
                (fun e he rx h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> cases h),
                (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl),
                List.cons_ne_nil _ _, hend2⟩)
            simp [es]
      · -- **Branch 3: Synchronized CLOSE (`SynReceived`, `Established`, `CloseWait`) → stays LIVE!**
        have hsync_st : r.state = conn.State.SynReceived ∨ r.state = conn.State.Established ∨
            r.state = conn.State.CloseWait := by
          cases hst : r.state with
          | Closed => exact absurd hst hne_cl
          | Listen => exact absurd (Or.inl hst) hearly
          | SynSent => exact absurd (Or.inr hst) hearly
          | SynReceived => exact Or.inl rfl
          | Established => exact Or.inr (Or.inl rfl)
          | CloseWait => exact Or.inr (Or.inr rfl)
          | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
            exact absurd (by simp [TcpLayerTopCloseSpec.ClosingState, hst]) hnot_cl
        exact call_close_sync now nm data out hrel hreads hrows hnb hdue r hrow hgen hfin_none hsync_st
  · -- Stale name or `Closed` row
    exact call_close_stale_records now nm data out hrel hreads hrows hnb hdue (fun r hrow hgen => by
      by_contra hne; exact hlive ⟨r, hrow, hgen, hne⟩)

/-- **Phase 3, Field 2 (`call_close`).** -/
theorem call_close
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h) :
    CallObl mem laws config key s l h now (.Close nm, data, out) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (call_close_records now nm data out hrel hreads hrows hnb hdue).toCallObl

/-- **`call_close`, carried** over `TcpTopInvPlus`. -/
theorem call_close_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h) :
    TcpLayerTopRowsInvPlus.CallOblPlus mem laws config key s l h now (.Close nm, data, out) :=
  TcpLayerTopRowsInvPlus.callOblPlus_of_records H (fun _ reads rows notBefore due =>
    call_close_records now nm data out H.toRel reads rows notBefore due)

end main

end TcpLayerTopCloseCall

#print axioms TcpLayerTopCloseCall.call_close
#print axioms TcpLayerTopCloseCall.call_close_records
#print axioms TcpLayerTopCloseCall.call_close_plus
