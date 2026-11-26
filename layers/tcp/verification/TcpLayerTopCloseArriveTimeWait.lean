import TcpLayerTopCloseArriveTwClassify

/-! # Phase 3 (close): non-reopen `TIME-WAIT` arrival (`arrive_phase3_timeWait`)

Proves `ArriveObl mem laws config key s l h now b` for any Phase 3 arrival on a
live `TimeWait` row (`isTimeWaitDue = false`, `user_timeout_at` not due) with
`canReopenTw row seg = false`:
1. `rmi_tw_stay` & `slotWf_tw_stay`: proves `RowMatchesInc` and `SlotWf` for a
   `TimeWait` row staying in `TimeWait` (`TwStayRel`).
2. `finish_tw_stay`: unified `ArriveObl` finisher for all 9 non-reset branches
   (`x.d.action ∈ { .dropSilent, .replyAck, .process }`), using
   `endpoint_snoc_tw_stay`, `hostReads_snoc_conn_received`, and
   `ack_and_fin_snoc_tw_stay`.
3. `finish_tw_reset`: unified `ArriveObl` finisher for exact-seq `<RST>`
   (`x.d.action = .reset`), emitting the 2-event burst
   `[.host (.conn nmId xTag), .queueReport nmId now1.val .aborted]` via
   `endpoint_snoc_tw_reset`, `hostReads_snoc_conn_received`,
   `TcpLayerTopRecoverable.hostReads_snoc`, and `ack_and_fin_snoc_tw_reset`.
4. `arrive_phase3_timeWait`: top-level assembly.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTimeWait

/-! ## Section 1: Pure `entries` / `proto` preservation helpers for `.received x m` -/

private theorem lastCall_snoc_received {M α : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (f : UserCall → Option α) :
    lastCall (tr ++ [.received x m]) f = lastCall tr f := by
  unfold lastCall; simp [List.reverse_append]

private theorem settings_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    nagleOn tcpEndpointConfig (tr ++ [.received x m]) = nagleOn tcpEndpointConfig tr ∧
    cubicOn (tr ++ [.received x m]) = cubicOn tr ∧
    r2Now tcpEndpointConfig (tr ++ [.received x m]) = r2Now tcpEndpointConfig tr ∧
    userTimeoutNow (tr ++ [.received x m]) = userTimeoutNow tr ∧
    keepAliveNow tcpEndpointConfig (tr ++ [.received x m]) = keepAliveNow tcpEndpointConfig tr ∧
    reportsOn tcpEndpointConfig (tr ++ [.received x m]) = reportsOn tcpEndpointConfig tr ∧
    diffservNow tcpEndpointConfig (tr ++ [.received x m]) = diffservNow tcpEndpointConfig tr ∧
    ttlNow tcpEndpointConfig (tr ++ [.received x m]) = ttlNow tcpEndpointConfig tr ∧
    openedPassively (tr ++ [.received x m]) = openedPassively tr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn; rw [lastCall_snoc_received]
  · unfold cubicOn; rw [lastCall_snoc_received]
  · unfold r2Now; rw [lastCall_snoc_received]
  · unfold userTimeoutNow; rw [lastCall_snoc_received]
  · unfold keepAliveNow; rw [lastCall_snoc_received]
  · unfold reportsOn; rw [lastCall_snoc_received]
  · unfold diffservNow; rw [lastCall_snoc_received]
  · unfold ttlNow; rw [lastCall_snoc_received]
  · unfold openedPassively; rw [lastCall_snoc_received]

private theorem streams_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    sendStream (tr ++ [Entry.received x m]) = sendStream tr ∧
    receivedStream (tr ++ [Entry.received x m]) = receivedStream tr ∧
    written (tr ++ [Entry.received x m]) = written tr ∧
    (tr ++ [Entry.received x m]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.received x m]).any Entry.abortCall = tr.any Entry.abortCall := by
  have hss : sendStream (tr ++ [Entry.received x m]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append]; simp
  refine ⟨hss, ?_, ?_, ?_, ?_⟩
  · unfold receivedStream; rw [List.filterMap_append]; simp
  · unfold written; rw [hss]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]

private theorem listening_snoc_received_false {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (hps : (peerSyn (proj tr)).isSome = true) :
    listening (tr ++ [Entry.received x m]) = false := by
  unfold listening
  have hps' : (peerSyn (proj (tr ++ [Entry.received x m]))).isNone = false := by
    have hproj : proj (tr ++ [Entry.received x m]) = proj tr ++ [.received x] := by
      simp [proj, List.filterMap_append, Entry.event?]
    rw [hproj]
    unfold peerSyn rxs at hps ⊢
    rw [List.filterMap_append]
    cases h0 : (proj tr).filterMap Event.rx? with
    | nil => rw [h0] at hps; cases hps
    | cons a rest =>
      rw [h0] at hps
      cases h1 : (a :: rest).find? (fun r => r.seg.isSyn && r.d.action == .process) with
      | none => rw [h1] at hps; cases hps
      | some s =>
        rw [List.find?_append, h1]; rfl
  rw [hps']; simp

private theorem sentBefore_snoc_tw {a : Agreed} {p : List Event} {x : Rx} (y : UInt32)
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    sentBefore a (p ++ [.received x]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  have hwp : withPrefix (p ++ [.received x]) = withPrefix p ++ [(p, .received x)] := by
    have haux : ∀ acc xs, withPrefixAux acc (xs ++ [.received x]) = withPrefixAux acc xs ++ [(acc ++ xs, .received x)] := by
      intro acc xs; induction xs generalizing acc with
      | nil => simp [withPrefixAux]
      | cons u v ihv =>
        simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
          List.singleton_append, List.nil_append]
    simpa [withPrefix] using haux [] p
  rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  have hst := sndState_snoc_tw hiss huna_nxt hnsyn_i
  have hlt : lt32 (sndState a p).una (sndState a (p ++ [.received x])).una = false := by
    rw [hst.2.1]
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    simp [UInt32.sub_self]
  rw [hlt]; rfl

private theorem listens_extendLast_received (inc : Inc Msg) (x : Rx) (m : RecvMore) :
    listens (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))).log = listens inc.log := by
  unfold listens
  rw [entries_extendLast_entry inc (.received x m), lastCall_snoc_received]

private theorem rst_false_of_action_process {net : TcpProtoSpec.Network} {cfg : LocalConfig}
    {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synchronized)
    (hrec : RecvOk net cfg a p x)
    (hproc : x.d.action = .process) :
    x.seg.header.flags.rst = false := by
  have hact := hrec.2.2.2.2.2.2.2.1
  by_cases hdisc : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = true
  · simp only [hdisc, ↓reduceIte, hproc] at hact; cases hact
  · simp only [hdisc, Bool.false_eq_true, ↓reduceIte] at hact
    unfold ActionOk at hact
    cases hr : x.seg.header.flags.rst
    · rfl
    · exfalso
      have hsync_f : SyncedActionOk cfg a p x x.d.action → False := by
        intro hs; unfold SyncedActionOk ChallengeOk at hs; dsimp only at hs
        rw [hph, hr, hproc] at hs
        simp only [↓reduceIte] at hs
        split_ifs at hs; rcases hs with h1 | ⟨_, h1⟩ <;> cases h1
      dsimp only at hact
      rw [hph, hr] at hact
      by_cases hre : (Phase.synchronized != Phase.start && true && !rstEchoAccepted cfg a p x) = true
      · simp only [hre, ↓reduceIte, hproc] at hact; cases hact
      · simp only [hre, Bool.false_eq_true, ↓reduceIte] at hact
        rcases hact with ⟨_, _, hf, _⟩ | hact2
        · cases hf
        · by_cases hv1 : x.d.verdict = PawsVerdict.rejectSendAck
          · simp only [hv1, ↓reduceIte, hproc] at hact2; cases hact2
          · simp only [hv1, ↓reduceIte] at hact2
            by_cases hv2 : x.d.verdict = PawsVerdict.dropMissingTs
            · simp only [hv2, ↓reduceIte, hproc] at hact2; cases hact2
            · simp only [hv2, true_and, true_or, and_true, ↓reduceIte] at hact2
              by_cases h5961 : cfg.rfc5961Rst = true
              · simp only [h5961, ↓reduceIte] at hact2; exact hsync_f hact2
              · simp only [h5961, Bool.false_eq_true, ↓reduceIte] at hact2
                by_cases hiw : x.d.inWindow = true
                · simp only [hiw, ↓reduceIte] at hact2; exact hsync_f hact2
                · simp only [hiw, Bool.false_eq_true, ↓reduceIte] at hact2
                  split_ifs at hact2
                  · exact hsync_f hact2
                  · rcases hact2 with h1 | ⟨_, hf, _⟩ | ⟨_, _, _, hs⟩
                    · rw [hproc] at h1; cases h1
                    · cases hf
                    · exact hsync_f hs

private theorem connectionLive_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (x : Rx) (m : RecvMore)
    (hlive : connectionLive a tr reopened = true)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hph_eq : phase a (proj tr ++ [.received x]) = phase a (proj tr)) :
    connectionLive a (tr ++ [.received x m]) reopened = true := by
  unfold connectionLive at hlive ⊢
  have hproj : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
    simp [proj, List.filterMap_append, Entry.event?]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hlive ⊢
  rw [hproj, ended_snoc_tw_stay hlive.2 hact_stay, hph_eq]
  refine ⟨?_, rfl⟩
  rw [List.any_append, Bool.or_eq_true]
  exact hlive.1.imp Or.inl id

private theorem recvOctets_held_lookup_mem_queued {a : Agreed} {p : List Event} {rs : ReceiveState}
    {y : UInt32} {v : UInt8}
    (hrs : receiveState a p = some rs)
    (hlk : (recvOctets a p).held.lookup y = some v) :
    rs.queued.contains y = true := by
  have hmem_of_lookup : ∀ (xs : List (UInt32 × UInt8)), xs.lookup y = some v → (y, v) ∈ xs := by
    intro xs; induction xs with
    | nil => intro h; cases h
    | cons hd tl ih =>
      rcases hd with ⟨k, u⟩
      intro h; simp only [List.lookup_cons] at h
      cases hky : (y == k)
      · rw [hky] at h; exact List.mem_cons_of_mem _ (ih h)
      · rw [hky] at h; obtain rfl := Option.some.inj h; obtain rfl := beq_iff_eq.mp hky
        exact List.mem_cons_self ..
  have hsub : ∀ (q : List Event) (pair : UInt32 × UInt8),
      pair ∈ (recvOctets a q).held →
      match receiveState a q with
      | some c => c.queued.contains pair.1 = true
      | none => False := by
    intro q
    induction q using List.reverseRecOn with
    | nil => intro _ h; cases h
    | append_singleton pre e ih =>
      intro pair hmem
      have hwp : withPrefix (pre ++ [e]) = withPrefix pre ++ [(pre, e)] := by
        have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
          intro acc xs; induction xs generalizing acc with
          | nil => simp [withPrefixAux]
          | cons u v ihv =>
            simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
              List.singleton_append, List.nil_append]
        simpa [withPrefix] using haux [] pre
      unfold recvOctets at hmem
      rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil] at hmem
      change pair ∈ (recvOctetStep a (recvOctets a pre) (pre, e)).held at hmem
      cases e with
      | received r =>
        unfold recvOctetStep at hmem
        cases hc : receiveState a (pre ++ [.received r]) with
        | none =>
          rw [hc] at hmem
          have hpre := ih pair hmem
          cases hp : receiveState a pre with
          | none => rw [hp] at hpre; exact hpre
          | some c0 =>
            unfold receiveState at hc
            rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
            change receiveStep a (receiveState a pre) (pre, .received r) = none at hc
            rw [hp] at hc; unfold receiveStep receiveArrival at hc; dsimp only [Option.getD] at hc
            cases ht : r.taken
            · simp only [ht, Bool.not_false, ↓reduceIte] at hc; cases hc
            · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
              cases hf : c0.finDone
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
              · simp only [hf, ↓reduceIte] at hc; cases hc
        | some c =>
          rw [hc] at hmem
          exact (List.mem_filter.mp hmem).2
      | sent t =>
        unfold recvOctetStep at hmem
        cases hc : receiveState a (pre ++ [.sent t]) with
        | none =>
          rw [hc] at hmem
          have hpre := ih pair hmem
          cases hp : receiveState a pre with
          | none => rw [hp] at hpre; exact hpre
          | some c0 =>
            unfold receiveState at hc
            rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
            change receiveStep a (receiveState a pre) (pre, .sent t) = none at hc
            rw [hp] at hc; simp [receiveStep] at hc
        | some c =>
          rw [hc] at hmem
          exact (List.mem_filter.mp hmem).2
      | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ | closed _ =>
        unfold recvOctetStep at hmem
        unfold receiveState; rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ih pair hmem
  have h0 := hsub p (y, v) (hmem_of_lookup _ hlk)
  rw [hrs] at h0; exact h0

private theorem peerFinSeq_snoc_tw {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  unfold peerFinSeq
  rw [hrs, receiveState_snoc_tw hrs hdone hq]

/-! ## Section 2: `RowMatchesInc` and `SlotWf` for `TIME-WAIT` Stay -/

private theorem rmi_tw_stay {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64}
    {x : Rx} {m : RecvMore} {rs : ReceiveState}
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hiss_lt : row.send.iss.val < row.send.max.val)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hrs : receiveState inc.agreed inc.proto = some rs)
    (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued)
    (hps_some : (peerSyn inc.proto).isSome = true)
    (hstay : TwStayRel row c' now1 inc x)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m]) (inc.start == .reopened))
    (hnm_in' : slotRecordId i c' ∈ names (toHostLog l'))
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true)
    (hproc_nrst : x.d.action = .process → x.seg.header.flags.rst = false)
    (hwnd_stay : x.d.action = .process → x.seg.header.flags.ack = true →
      x.seg.header.flags.syn = false → x.seg.header.flags.rst = false →
      ∀ wl1 wl2 wnd, (sndState inc.agreed (inc.proto ++ [.received x])).wnd = some (wl1, wl2, wnd) →
        wl1 = UInt32.ofNat row.send.wl1.val ∧
        wl2 = UInt32.ofNat row.send.wl2.val ∧
        wnd = row.send.window.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c'
      (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  set inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have hag' : inc'.agreed = inc.agreed := rfl
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have h4t' : HasFourTuple c'.state := by rw [hstay.state]; trivial
  have hent' : entries inc'.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hproto' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = _
    rw [hent']; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, hsnd_mw, hsnd_wnd⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isInitialSyn; unfold Segment.isSyn at h; simp [h]) id
  have hst_tw := state_snoc_tw htw_proto hph_sync (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn
  have hsnd' := sndState_snoc_tw (x := x) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i
  have hset' := settings_snoc_received (entries inc.log) x m
  have hstr' := streams_snoc_received (entries inc.log) x m
  have hne_rc : x.d.action ≠ .rstClose := by
    rcases hact_stay with h | h | h <;> rw [h] <;> decide
  have htext_eq : textStart c' = textStart row := by
    unfold textStart; rw [hstay.send_una, hstay.send_iss]
  have hiss_some : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
    show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl
  refine
    { in_names := hnm_in'
      not_ended := by rw [hproto']; exact ended_snoc_tw_stay hrmi.not_ended hact_stay
      not_awaiting_rst := by rw [hproto']; exact awaitingRstClose_snoc_tw hne_rc
      not_pending_abort := by rw [hag', hproto']; exact pendingAbort_snoc_tw inc.agreed inc.proto x
      no_abort_call := by rw [hent', hstr'.2.2.2.2]; exact hrmi.no_abort_call
      no_owed_rst := fun o rest heq => by
        rw [hag', hproto', owedReplies_snoc_tw hph_sync] at heq
        rcases hact_stay with ha | ha | ha <;> rw [ha] at heq
        · exact hrmi.no_owed_rst o rest heq
        · cases ho : owedReplies inc.agreed inc.proto with
          | nil => rw [ho] at heq; simp at heq
          | cons r0 rs0 =>
            rw [ho] at heq; simp only [List.cons_append, List.cons.injEq] at heq
            exact hrmi.no_owed_rst o rs0 (by rw [ho, heq.1])
        · dsimp only at heq
          by_cases hov : (x.d.verdict == .outsideWindow) = true
          · simp only [hov, ↓reduceIte] at heq
            cases ho : owedReplies inc.agreed inc.proto with
            | nil => rw [ho] at heq; simp at heq
            | cons r0 rs0 =>
              rw [ho] at heq; simp only [List.cons_append, List.cons.injEq] at heq
              exact hrmi.no_owed_rst o rs0 (by rw [ho, heq.1])
          · simp only [hov, Bool.false_eq_true, ↓reduceIte] at heq
            exact hrmi.no_owed_rst o rest heq
      no_pending_obl := by rw [hag', hent']; exact hno'
      pair_eq := fun _ => by rw [hstay.ends]; exact hrmi.pair_eq h4t
      phase_eq := by rw [hag', hproto', hst_tw.2.2.2.2.2]; unfold rowPhase; rw [hstay.state]
      listening_eq := by rw [hent', listening_snoc_received_false _ x m hps_some, hstay.state]
      listen_sync := fun h => by rw [hstay.state] at h; cases h
      live_sync := fun _ =>
        ⟨by rw [hag', hent']; exact connectionLive_snoc_received inc.agreed (entries inc.log) (inc.start == .reopened) x m
              (hrmi.live_sync h4t).1 hact_stay (hst_tw.2.2.2.2.2.trans hph_sync.symm),
         by rw [listens_extendLast_received]; exact (hrmi.live_sync h4t).2⟩
      state_sync := fun _ => by
        rw [hag', hproto', hstay.state]
        exact ⟨hst_tw.1, hst_tw.2.1, hst_tw.2.2.1, hst_tw.2.2.2.1⟩
      fin_called_iff := fun _ => by
        rw [hstay.send_fin, hent', hstr'.2.2.2.1]; exact hrmi.fin_called_iff h4t
      fin_in_closing := fun _ => by
        rw [hstay.send_fin]; exact hrmi.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw))))
      fin_sent_iff := fun _ => by
        rw [hstay.send_fin, hproto', ourFinSeq_snoc_received]; exact hrmi.fin_sent_iff h4t
      snd_sync := fun _ _ => by
        rw [hag', hproto', hstay.send_iss, hstay.send_una, hstay.send_max, hstay.send_wl1, hstay.send_wl2, hstay.send_window]
        refine ⟨by rw [hsnd'.1]; exact hsnd_iss, by rw [hsnd'.2.1]; exact hsnd_una,
          by rw [hsnd'.2.2.1]; exact hsnd_nxt, hstay.send_max_window_eq.symm, fun wl1 wl2 wnd hw => ?_⟩
        by_cases hproc : x.d.action = .process ∧ x.seg.header.flags.ack = true
        · have hsyn_f : x.seg.header.flags.syn = false := by
            rcases hnsyn with hs | hnp
            · exact hs
            · exact absurd hproc.1 hnp
          exact hwnd_stay hproc.1 hproc.2 hsyn_f (hproc_nrst hproc.1) wl1 wl2 wnd hw
        · have hw_eq : (sndState inc.agreed (inc.proto ++ [.received x])).wnd = (sndState inc.agreed inc.proto).wnd := by
            unfold sndState at hw ⊢
            rw [withPrefix_snoc_local_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
            unfold sndStep
            have hcond : (x.d.action == .process && x.seg.header.flags.ack) = false := by
              cases ha : x.d.action <;> cases hk : x.seg.header.flags.ack <;> simp [ha, hk]
              exact absurd ⟨ha, hk⟩ hproc
            have hcond2 : (x.d.action == .process && x.seg.isInitialSyn) = false := by
              rcases hnsyn_i with h0 | h0
              · simp [h0]
              · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h0
                simp [hbf]
            simp only [hcond, hcond2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hw_eq] at hw; exact hsnd_wnd wl1 wl2 wnd hw
      unsent_syn_no_syns := fun _ heq => by
        rw [hstay.send_max, hstay.send_iss] at heq; omega
      rcv_sync := fun _ _ => by
        obtain ⟨rs0, hrs0, hnxt0, hfd0, hfin_f0, hpf0⟩ := hrmi.rcv_sync h4t (by rw [htw]; intro h; cases h)
        rw [hrs] at hrs0; obtain rfl := Option.some.inj hrs0
        rw [hag', hproto', hstay.recv]
        exact ⟨rs, receiveState_snoc_tw hrs hdone hq, hnxt0, hfd0, hfin_f0,
          by rw [peerFinSeq_snoc_tw hrs hdone hq]; exact hpf0⟩
      agreed_sync := fun _ _ => by
        rw [hag', hstay.agreed, hstay.ends]; exact hrmi.agreed_sync h4t (by rw [htw]; intro h; cases h)
      our_syns_ws := fun hnc => by
        rw [hproto', ourSyns_snoc_received_tw]
        rw [hproto', crossingSyns_snoc_tw hnsyn] at hnc
        exact hrmi.our_syns_ws hnc
      ts_sync := fun _ hst tc htc => by
        rw [hag', hproto'] at htc
        obtain ⟨h1, h2, h3, h4⟩ := hstay.ts_sync' hst tc htc
        have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [← hstay.agreed]; exact hst
        have hts0_some : ∃ tc0, tsState inc.agreed inc.proto = some tc0 := by
          cases h0 : tsState inc.agreed inc.proto with
          | some tc0 => exact ⟨tc0, rfl⟩
          | none =>
            exfalso
            unfold tsState at htc
            rw [withPrefix_snoc_local_tw, List.foldl_append, List.foldl_cons, List.foldl_nil] at htc
            change (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto x).2 = some tc at htc
            rw [h0] at htc
            unfold rxEffect at htc
            have hps_n : (peerSyn inc.proto).isNone = false := by
              cases hp : peerSyn inc.proto <;> simp [hp] at hps_some ⊢
            rw [hps_n] at htc
            have hnh := (peerSyns_snoc_tw_settled hnsyn hsettled).2
            simp [hnh] at htc
        obtain ⟨tc0, htc0⟩ := hts0_some
        obtain ⟨-, -, -, -, h5, h6⟩ := hrmi.ts_sync h4t hst0 tc0 htc0
        exact ⟨h1, h2, h3, h4, by rw [hstay.last_ack_sent, hstay.recv]; exact h5,
          by rw [hstay.recv, hstay.last_ack_sent]; exact h6⟩
      settings_sync := by
        rw [hent', hset'.1, hset'.2.1, hset'.2.2.1, hset'.2.2.2.1, hset'.2.2.2.2.1,
          hset'.2.2.2.2.2.1, hset'.2.2.2.2.2.2.1, hset'.2.2.2.2.2.2.2.1, hset'.2.2.2.2.2.2.2.2,
          hstay.nagle, hstay.cc, hstay.retrans, hstay.user_timeout_ms, hstay.keep_alive_ms,
          hstay.reports, hstay.tos, hstay.hop_limit, hstay.opened]
        exact hrmi.settings_sync
      cong_sync := fun _ hest' => by
        have hest : established inc.agreed inc.proto = true := by
          rw [hag', hproto', hst_tw.2.2.2.2.1] at hest'; exact hest'
        have hcg0 := hrmi.cong_sync h4t hest
        rw [hag', hent', hstay.congestion, hstay.agreed, hstay.ends, hstay.send_una, hstay.send_max]
        refine ⟨by rw [congestionNow_snoc_received]; exact hcg0.1, hcg0.2.1, hcg0.2.2.1,
          by rw [dupAcks_snoc_tw hiss_some huna_nxt_p hnsyn_i]; exact hcg0.2.2.2.1,
          by rw [dupAcks_snoc_tw hiss_some huna_nxt_p hnsyn_i]; exact hcg0.2.2.2.2.1,
          by rw [inRecovery_snoc_tw hiss_some huna_nxt_p hnsyn_i,
                 lossEpisode_snoc_tw hiss_some huna_nxt_p hnsyn_i]; exact hcg0.2.2.2.2.2.1,
          by rw [lossEpisode_snoc_tw hiss_some huna_nxt_p hnsyn_i]; exact hcg0.2.2.2.2.2.2.1,
          fun _ _ _ _ _ _ y hge hlt => by rw [huna_max] at hge; omega⟩
      ecn_sync := fun _ => by
        have he0 := hrmi.ecn_sync h4t
        rw [hag', hproto', hent', hstay.agreed, hstay.ecn_cwr, hstay.ecn_red, hstay.send_una]
        refine ⟨by rw [ectEver_snoc_received]; exact he0.1,
          by rw [ecnMayMark_snoc_tw_settled hnsyn hsettled]; exact he0.2.1,
          hstay.ecn_ece_imp,
          by rw [cwrPending_snoc_received]; exact he0.2.2.2.1,
          fun hlt => by rw [reducedThisWindow_snoc_tw hiss_some huna_nxt_p hnsyn_i]; exact he0.2.2.2.2.1 hlt,
          hstay.ecn_hold_imp⟩
      karn_sync := fun _ => by
        have hk0 := hrmi.karn_sync h4t
        rw [hstay.karn, hstay.send_una, hstay.send_max]
        refine ⟨fun ha => by have h1 := (hk0.1 ha).1; have h2 := (hk0.1 ha).2.1; rw [huna_max] at h1; omega,
          fun _ _ _ _ _ _ _ _ _ y hge hlt => by rw [huna_max] at hge; omega⟩
      sent_before := fun _ y h1 h2 => by
        rw [htext_eq] at h1 h2
        rw [hstay.send_buf, hstay.send_una] at h2
        rw [hag', hproto', hstay.send_max, sentBefore_snoc_tw (UInt32.ofNat y) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i]
        exact hrmi.sent_before h4t y h1 h2
      written_eq := fun _ => by
        rw [hag', hent', hstr'.2.2.1, sentNew_snoc_received, htext_eq, hstay.send_buf, hstay.send_max]
        exact hrmi.written_eq h4t
      send_buf_bytes := fun _ => by
        rw [hent', hstr'.1, htext_eq, hstay.send_fin, hstay.send_una, hstay.send_iss, hstay.send_buf]
        exact hrmi.send_buf_bytes h4t
      recv_buf_bytes := fun _ _ => by
        have hrb0 := hrmi.recv_buf_bytes h4t (by rw [htw]; intro h; cases h)
        rw [hag', hent', hproto', hstr'.2.1, hstay.recv, hstay.recv_cold_urg, hstay.recv_cold_cons,
          rcvdData_snoc_tw hrs hdone hq]
        refine ⟨hrb0.1, hrb0.2.1, hrb0.2.2.1, fun k hk => ?_⟩
        obtain ⟨hp0, ha0⟩ := hrb0.2.2.2 k hk
        refine ⟨?_, acceptedBytes_snoc_sub ha0⟩
        unfold peerOctets at hp0 ⊢
        rw [recvOctets_snoc_tw_stream hrs hdone hq]; exact hp0
      recv_early_bytes := fun _ _ r hr p hp1 hp2 => by
        have hre0 := hrmi.recv_early_bytes h4t (by rw [htw]; intro h; cases h)
        rw [hstay.recv] at hr ⊢
        obtain ⟨hlk, hab⟩ := hre0 r hr p hp1 hp2
        have hmem_q : rs.queued.contains (UInt32.ofNat p) = true :=
          recvOctets_held_lookup_mem_queued hrs hlk
        rw [hag', hproto']
        exact ⟨by rw [recvOctets_snoc_tw_held_lookup hrs hdone hq hmem_q]; exact hlk, acceptedBytes_snoc_sub hab⟩ }
where
  withPrefix_snoc_local_tw (p : List Event) (e : Event) :
      withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
    have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
      intro acc xs; induction xs generalizing acc with
      | nil => simp [withPrefixAux]
      | cons u v ihv =>
        simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
          List.singleton_append, List.nil_append]
    simpa [withPrefix] using haux [] p

private theorem slotWf_tw_stay {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64} {x : Rx} {m : RecvMore}
    (hRows : RowsInv mem laws config key s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (hnow_le : row.now.val ≤ now1.val)
    (hstay : TwStayRel row c' now1 inc x)
    (hlast' : (cs' (slotRecordId i c')).getLast? =
      some (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))))
    (hrmi' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c'
      (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m)))) :
    SlotWf laws config cs' l' i c' := by
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hact.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11, h12, h13, -, -, h16⟩ := hwf0
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
    -, f21, -, -, f24, f25, f26, -, -, -, f30⟩ := h16 h4t
  have hsb_inv' : TcpLayerSackInv.SackBoardInv (runsLaw laws) c' := by
    unfold TcpLayerSackInv.SackBoardInv at h7 ⊢
    rw [hstay.sacked, hstay.send_una, hstay.send_max]; exact h7
  have htx_ok' : TxChecksumAndMtuOk c' := by
    unfold TxChecksumAndMtuOk at f24 ⊢
    rw [hstay.ends, hstay.tx_base_sum, hstay.tx_max_len]; exact f24
  refine ⟨by rw [hstay.recv]; exact h1, by rw [hstay.send_buf]; exact h2,
    by rw [hstay.recv]; exact h3, by rw [hstay.send_buf]; exact h4,
    by rw [hstay.recv]; exact h5, by rw [hstay.sacked]; exact h6,
    hsb_inv', by rw [hstay.recv]; exact h8, by rw [hstay.ack_delay_ms]; exact h9,
    hstay.challenge_le, by rw [hstay.keep_alive_ms]; exact h11,
    by rw [hstay.user_timeout_ms]; exact h12,
    by rw [hstay.idle, hstay.keep_alive_ms, hstay.user_timeout_ms]; exact h13,
    (fun h => by rw [hstay.state] at h; cases h),
    (fun h => by rw [hstay.state] at h; cases h),
    fun _ => ⟨by rw [hstay.send_iss]; exact f1, by rw [hstay.send_iss, hstay.send_una]; exact f2,
      by rw [hstay.send_una, hstay.send_next]; exact f3, by rw [hstay.send_next, hstay.send_max]; exact f4,
      by rw [hstay.send_max]; exact f5, by rw [hstay.send_max, hstay.send_una]; exact f6,
      by rw [hstay.send_window]; exact f7, hstay.send_max_window_le,
      by rw [hstay.agreed]; exact f9, by rw [hstay.agreed]; exact f10,
      by rw [hstay.recv]; exact f11, by rw [hstay.recv]; exact f12,
      by rw [hstay.recv]; exact f13, by rw [hstay.recv]; exact f14,
      by rw [hstay.recv]; exact f15, by rw [hstay.rtt_config]; exact f16,
      by rw [hstay.rtt]; exact f17, by rw [hstay.rtt]; exact f18, by rw [hstay.rtt]; exact f19,
      by rw [hstay.now]; exact hstay.times_le.1,
      by rw [hstay.retrans, hstay.now]; exact Nat.le_trans f21 hnow_le,
      by rw [hstay.now]; exact hstay.times_le.2.1,
      by rw [hstay.now]; exact hstay.times_le.2.2,
      htx_ok', by rw [hstay.congestion, hstay.cc]; exact f25,
      fun at' hfin => by
        rw [hstay.send_fin] at hfin; unfold textStart
        rw [hstay.send_una, hstay.send_iss, hstay.send_buf]; exact f26 at' hfin,
      _, hlast', hrmi', by rw [hstay.generation]; exact f30⟩⟩

/-! ## Section 3: Unified Stay finisher (`finish_tw_stay`) -/

private theorem finish_tw_stay {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn} {rows_final : Rw}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState} {now1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hiss_lt : row.send.iss.val < row.send.max.val)
    (hclk_le : s.clock.val ≤ now1.val)
    (hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final }))
    (hcnt_f : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hget_fi : mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c'))
    (hget_fne : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hxt : x.t = now1.val) (hxb : x.bytes = tcpOcts bytes.val) (hxarr : x.arrival = dgArrival dg net segSpec)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hrecv_ok : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto x)
    (hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hq : x.d.queued = rs.queued) (hdone : rs.finDone = true)
    (hstay : TwStayRel row c' now1 inc x)
    (hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true)
    (hwnd_stay : x.d.action = .process → x.seg.header.flags.ack = true →
      x.seg.header.flags.syn = false → x.seg.header.flags.rst = false →
      ∀ wl1 wl2 wnd, (sndState inc.agreed (inc.proto ++ [.received x])).wnd = some (wl1, wl2, wnd) →
        wl1 = UInt32.ofNat row.send.wl1.val ∧
        wl2 = UInt32.ofNat row.send.wl2.val ∧
        wnd = row.send.window.val) :
    ArriveObl mem laws config key s l h now b := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let xTag : Tagged Msg := { pair := some inc.pair, opens := none, ev := .entry (.received x m) }
  let es : List (CallsEv Msg) := [.host (.conn nmId xTag)]
  let l' : List (CallsEv Msg) := l ++ es
  let inc' : Inc Msg := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  let cs' : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs nmId pre inc (.entry (.received x m))
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have h4t' : HasFourTuple c'.state := by rw [hstay.state]; trivial
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, het_inc⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hhost_eq : toHostLog l' = toHostLog l ++ [HostEv.conn nmId xTag] := by
    dsimp only [l', es]; rw [toHostLog_append]; rfl
  have hcs'_nm : cs' nmId = pre ++ [inc'] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc']
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hinc'_proto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = _
    rw [hinc'_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x.t := fun e he ta hta =>
    by rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have htr_le : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_le hrmi.in_names inc hinc_mem
  have hm_loc : m.localAddress = net'.localAddress := by
    show toAddr dst = net'.localAddress
    rw [hloc_a]
    have hnp : network inc.pair = some net' := hnet_pair
    cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
      simp [network, h1, h2] at hnp
    · rw [← hnp]; rfl
    · rw [← hnp]; rfl
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, -, -⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  obtain ⟨het', hno'⟩ := endpoint_snoc_tw_stay
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) (inc.start == .reopened) x m het_inc hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt hnsyn hact_stay
    (fun _ hc => by simp [tcpLocalConfigOf] at hc) hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl)
  -- `HostReads` on `l'`, `cs'`
  have hok' : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hinc'_ent]; exact het'⟩
    intro ev hev
    simp only [inc', TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h0 | rfl
    · exact hev_inc ev h0
    · trivial
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have htag_ok : TagOk inc.pair xTag :=
    tagOk_some_nonopen inc.pair (.received x m)
      (fun lp rp la h0 => by
        simp [Ev.ends] at h0; obtain ⟨rfl, rfl, rfl⟩ := h0
        exact ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a⟩) rfl
  have hrec_nm := hR.1 nmId hrmi.in_names
  have hlen_sub : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
    have hflat := hrec_nm.2.2.2.2.2.1; rw [hcs_eq] at hflat
    have := congrArg List.length hflat; simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur_nm : current (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length) = some (inc, inc.log) :=
    TcpLayerTopRecoverable.current_last inc pre
  have hph_ne_start : (phase inc.agreed inc.proto == .start) = false := by rw [hph_sync]; rfl
  have hrecAt_nm : recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩ := by
    unfold recordAt stateOf; rw [hcs_eq, hlen_sub, hcur_nm]; dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hrmi.not_ended, hph_ne_start]; rfl
  have hevok : EvOk cs (toHostLog l) (HostEv.conn nmId xTag) := by
    unfold EvOk; dsimp only [xTag]
    refine ⟨.tcb inc.pair, ?_, ?_, fun _ h0 => by cases h0⟩
    · have hp_of : pairOf inc.pair x = inc.pair := by unfold pairOf; rw [hxs, hloc_port, hrem_port]
      rw [hp_of]; refine ⟨rfl, List.mem_flatMap.mpr ⟨nmId, hrmi.in_names, by rw [hrecAt_nm]; simp⟩⟩
    · unfold Holds; rw [hrecAt_nm]
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h0 => by unfold Segment.isInitialSyn; unfold Segment.isSyn at h0; simp [h0]) id
  have hiss_eq : (sndState inc.agreed inc'.proto).iss = (sndState inc.agreed inc.proto).iss := by
    rw [hinc'_proto]; exact (sndState_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i).1
  have hre' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc']) :=
    incReopens_extendLast_nonToListen hR hrmi.in_names hcs_eq hhost_le rfl
      (fun r m0 he => by
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Ev.entry.inj he)
        rcases hact_stay with ha | ha | ha <;> rw [ha] <;> decide)
      hiss_eq hok'
  have hend'_f : ended inc'.proto = false := by rw [hinc'_proto]; exact ended_snoc_tw_stay hrmi.not_ended hact_stay
  have htcb_sub : ∀ p, p ∈ (stateOf (pre ++ [inc'])
      (TcpLayerTopRecoverable.total pre + inc.own.length + 1) (awaitsAt nmId (toHostLog l))).tcbs →
      p ∈ (stateOf (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length)
        (awaitsAt nmId (toHostLog l))).tcbs := by
    intro p hp
    have h1 : stateOf (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length)
        (awaitsAt nmId (toHostLog l)) = recordAt cs (toHostLog l) nmId := by
      unfold recordAt; rw [hcs_eq, hlen_sub]
    rw [h1, hrecAt_nm]
    have hcur' : current (pre ++ [inc']) (TcpLayerTopRecoverable.total pre + inc.own.length + 1) =
        some (inc', inc'.log) := by
      have hlen' : inc'.own.length = inc.own.length + 1 := by simp [inc', TcpLayerTopRecoverable.extendLast]
      rw [Nat.add_assoc, ← hlen']; exact TcpLayerTopRecoverable.current_last inc' pre
    unfold stateOf at hp; rw [hcur'] at hp; dsimp only at hp
    have hph' : phase inc'.agreed (proj (entries inc'.log)) = .synchronized := by
      show phase inc.agreed inc'.proto = .synchronized
      rw [hinc'_proto]
      exact (state_snoc_tw htw_proto hph_sync (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn).2.2.2.2.2
    rw [show proj (entries inc'.log) = inc'.proto from rfl, hend'_f] at hp
    rw [show proj (entries inc'.log) = inc'.proto from rfl] at hph'
    rw [hph'] at hp
    simpa [inc', TcpLayerTopRecoverable.extendLast] using hp
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' := by
    rw [hhost_eq]
    exact hostReads_snoc_conn_received hR hrmi.in_names hcs_eq xTag hhost_le (by simp [xTag, Ev.time, Entry.time])
      htag_ok rfl rfl hevok (fun h0 => by rw [hend'_f] at h0; cases h0) htcb_sub hok' hre'
  -- Slot / record helpers
  have hnames' : names (toHostLog l') = names (toHostLog l) ++ [nmId] := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append]; rfl
  have hnm_in' : nmId ∈ names (toHostLog l') := by rw [hnames']; simp
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn; rw [hnames', List.mem_append, List.mem_singleton] at hn
    rcases hn with h0 | rfl; exact h0; exact hrmi.in_names
  have hslot_back : ∀ j r', SlotSome mem s' j r' → (j = i ∧ r' = c') ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    intro j r' ⟨n, hn, hjlt, hrj⟩
    rw [hcnt_f] at hn
    by_cases hji : j = i
    · subst hji; rw [hget_fi] at hrj; exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective hrj)).symm⟩
    · rw [hget_fne j hji] at hrj; exact Or.inr ⟨hji, n, hn, hjlt, hrj⟩
  have hslot_i' : SlotSome mem s' i c' := by
    obtain ⟨n, hn, hilt, -⟩ := hslot; exact ⟨n, by rw [hcnt_f]; exact hn, hilt, hget_fi⟩
  have hslot_other_fwd : ∀ j r, j ≠ i → SlotSome mem s j r → SlotSome mem s' j r := by
    intro j r hji ⟨n, hn, hjlt, hrj⟩
    exact ⟨n, by rw [hcnt_f]; exact hn, hjlt, by rw [hget_fne j hji]; exact hrj⟩
  have hid_c' : slotRecordId i c' = nmId := by
    dsimp only [nmId]; unfold slotRecordId; rw [hstay.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq; unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hlast_c' : (cs' (slotRecordId i c')).getLast? = some inc' := by rw [hid_c', hcs'_nm]; simp
  have hps_some : (peerSyn inc.proto).isSome = true := by
    have hvu0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net' 0 inc.agreed inc.proto :=
      het_inc.2.2.2.2.1
    have h := receiveState_isSome_iff_peerSyn_of_valid hvu0.2.2.2.2.2.2.2.2.2.2
    rw [hrs] at h; exact h.symm
  have hrmi' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c' inc' :=
    rmi_tw_stay hact htw huna_max hiss_lt hnsyn hact_stay hrs hdone hq hps_some hstay hno'
      (by rw [hid_c']; exact hnm_in') hsettled (rst_false_of_action_process hph_sync hrecv_ok) hwnd_stay
  have hslotWf' : SlotWf laws config cs' l' i c' :=
    slotWf_tw_stay hRows hact htw (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le) hstay hlast_c' hrmi'
  have hact_new : ActiveRowInc mem laws s' cs' l' i c' inc' :=
    ⟨hslot_i', (by rw [hstay.state]; intro h0; cases h0), hlast_c', hrmi'⟩
  have hact_back : ∀ j r' c0, ActiveRowInc mem laws s' cs' l' j r' c0 →
      (j = i ∧ r' = c' ∧ c0 = inc' ∧ slotRecordId j r' = nmId) ∨
      (j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc mem laws s cs l j r' c0) := by
    intro j r' c0 ⟨hsl', hne_cl', hlast', _⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · rw [hlast_c'] at hlast'; obtain rfl := Option.some.inj hlast'
      exact Or.inl ⟨rfl, rfl, rfl, hid_c'⟩
    · have hne_n := hne_nm_other j r' hji
      rw [hcs'_ne _ hne_n] at hlast'
      have hwfj := hRows.slot_wf j r' hsl0
      by_cases hlis : r'.state = .Listen
      · obtain ⟨-, c1, hlast1, hrmi1, -⟩ := hwfj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact Or.inr ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
      · have hftj : HasFourTuple r'.state := by
          cases h0 : r'.state <;> first | exact absurd h0 hne_cl' | exact absurd h0 hlis | trivial
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          c1, hlast1, hrmi1, -⟩ := hwfj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hftj
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact Or.inr ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
  -- `ClockInv`
  have hlat_l' : (tcpHostForm config.receive_bytes key).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes key).latest es = now1.val := by
      simp [es, Machines.Rfc.latest, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
        xTag, Ev.time, Entry.time, hxt]
    rw [hlat_es, ← hClk.clock_eq]; omega
  have hClk' : ClockInv mem laws config.receive_bytes key s' l' :=
    { key_eq := hClk.key_eq
      non_decreasing := by
        simpa [l', es] using nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId xTag)) (t := now1.val)
          (by simpa using hClk.non_decreasing) (by simp [CallsEv.time, HostEv.time, xTag, Ev.time, Entry.time, hxt])
          (fun a ha ta hta => Nat.le_trans (time_le_latest config.receive_bytes key l a ha ta hta)
            (by rw [← hClk.clock_eq]; exact hclk_le))
          (fun _ hb => by cases hb)
      clock_eq := hlat_l'.symm
      host_time_le := fun e he ta hta => by
        rw [hhost_eq, List.mem_append, List.mem_singleton] at he
        rcases he with h0 | rfl
        · exact Nat.le_trans (hClk.host_time_le e h0 ta hta) hclk_le
        · simp [HostEv.time, xTag, Ev.time, Entry.time, hxt] at hta; show ta ≤ now1.val; omega
      owed_cap_pos := hClk.owed_cap_pos, owed_cap_ok := hClk.owed_cap_ok,
      owed_len_le := hClk.owed_len_le, owed_start_lt := hClk.owed_start_lt,
      turn_bound := fun n hn => hClk.turn_bound n (by rw [← hcnt_f]; exact hn),
      deferred_clock := fun hm => Nat.le_trans (hClk.deferred_clock hm) hclk_le,
      row_now_le := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.now]
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le }
  -- `HostQueueInv`
  have howed_l' : owedState l' = owedState l := by
    unfold owedState; rw [show l' = l ++ es from rfl, owedFrom_append]
    obtain ⟨ost, host, -⟩ := hQ.owed_match; unfold owedState at host; rw [host]
    simp [es, owedFrom, HostCalls.owedStep, noDeferredReply, xTag]
  have hrep_l' : pendingReports l' = pendingReports l := by
    unfold pendingReports; rw [show l' = l ++ es from rfl, pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hQ.pending_reports_match; unfold pendingReports at hprs; rw [hprs]
    simp [es, pendingReportsFrom, reportsStep, xTag]
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    refine
      { owed_match := ⟨ost, by rw [howed_l']; exact host, hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_, deferred_row_logged := ?_,
        deferred_owed_imp := hQ.deferred_owed_imp, deferred_mask_bits := hQ.deferred_mask_bits,
        deferred_at_far := hQ.deferred_at_far, reports_owed_sound := ?_,
        pending_reports_match := ⟨prs, by rw [hrep_l']; exact hprs, hpnd, ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨j, r, ends0, seqNo, tos, hop, hsl0, hid0, hre0, hm0⟩ := hab1 nm entry hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        have hnr := hRows.live_no_reset j row hslot (by rw [htw]; intro h0; cases h0)
        rw [hnr] at hre0; cases hre0
      · exact ⟨j, r, ends0, seqNo, tos, hop, hslot_other_fwd j r hji hsl0, hid0, hre0, hm0⟩
    · intro j r' ends0 seqNo tos hop hsl' hre'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hstay.reset] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact hQ.deferred_rows_sync ⟨j, row, hslot, (by rw [htw]; intro h0; cases h0), by rwa [← hstay.cold_def_eq]⟩
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hid_c']
        exact List.mem_append_left _ (hQ.deferred_row_logged j row hslot (by rw [htw]; intro h0; cases h0)
          (by rwa [← hstay.cold_def_eq]))
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro hro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hstay.reports]; exact hQ.reports_owed_sound hro j row hslot
      · exact hQ.reports_owed_sound hro j r' hsl0
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · unfold rowPendingReports; rw [hstay.reports]; exact hp1 j row hslot
      · exact hp1 j r' hsl0
    · intro nm rr; rw [hp2]; constructor
      · rintro ⟨j, r, hsl0, hid0, hin⟩
        by_cases hji : j = i
        · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
          rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
          exact ⟨j, c', hslot_i', hid_c'.trans hid0, by unfold rowPendingReports; rw [hstay.reports]; exact hin⟩
        · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · unfold rowPendingReports at hin; rw [hstay.reports] at hin
          exact ⟨j, row, hslot, hid_c'.symm.trans hid', hin⟩
        · exact ⟨j, r', hsl0, hid', hin⟩
  -- `RowsInv`
  have hreop_no_data' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      ∀ y0 m0, inc0.carried = [.entry (.received y0 m0)] → y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro nm hnm inc0 hinc0 y0 m0 hcar
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y0 m0 hcar
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc hinc_mem y0 m0 hcar
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.reopen_no_syn_data nm (hnames_sub nm hnm) inc0 hinc0 y0 m0 hcar
  have hall_ws' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      crossingSyns inc0.proto = false →
      (∀ s1 ∈ ourSyns inc0.proto, ∀ s2 ∈ ourSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc0.proto, ∀ s2 ∈ peerSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro nm hnm inc0 hinc0 hnc
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.all_syns_ws nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · rw [hinc'_proto, ourSyns_snoc_received_tw, (peerSyns_snoc_tw_settled hnsyn hsettled).1]
        rw [hinc'_proto, crossingSyns_snoc_tw hnsyn] at hnc
        exact hRows.all_syns_ws nmId hrmi.in_names inc hinc_mem hnc
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.all_syns_ws nm (hnames_sub nm hnm) inc0 hinc0 hnc
  have hRows' : RowsInv mem laws config key s' cs' l' :=
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hcnt_f]; exact hn, hle⟩
      gen_mono := fun j r' g hsl' hg => by
        have hg0 := hnames_sub _ hg
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.generation]; exact hRows.gen_mono j row g hslot hg0
        · exact hRows.gen_mono j r' g hsl0 hg0
      cold_mask_sound := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hstay.cold_sound
        · exact hRows.cold_mask_sound j r' hsl0
      live_no_reset := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hstay.reset
        · exact hRows.live_no_reset j r' hsl0 hst
      live_no_close_report := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.reports]; exact hRows.live_no_close_report j row hslot (by rw [htw]; intro h0; cases h0)
        · exact hRows.live_no_close_report j r' hsl0 hst
      est_fin_unsent := fun j r' hsl' established => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.state] at established; cases established
        · exact hRows.est_fin_unsent j r' hsl0 established
      rx_shift_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.recv]; exact hRows.rx_shift_eq j row hslot
        · exact hRows.rx_shift_eq j r' hsl0
      pre_sync_clean := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.state]; exact ⟨(fun h0 => by cases h0), (fun h0 => by cases h0), (fun h0 => by cases h0)⟩
        · exact hRows.pre_sync_clean j r' hsl0
      send_max_le_buf := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · unfold textStart; rw [hstay.send_max, hstay.send_una, hstay.send_iss, hstay.send_buf, hstay.send_fin]
          exact hRows.send_max_le_buf j row hslot h4t
        · exact hRows.send_max_le_buf j r' hsl0 hft
      reopen_no_syn_data := hreop_no_data'
      all_syns_ws := hall_ws'
      slot_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
        · exact hslotWf'
        · exact slotWf_other_slot (xs := [xTag]) hji (fun _ _ => hne_nm_other j r' hji)
            hcs'_ne hhost_eq (hne_nm_other j r' hji) (hRows.slot_wf j r' hsl0)
      closed_inc_ended := fun nm hnm c0 hc0 hna' => by
        have hack_of_end : ended c0.proto = true →
            (tcpHostForm config.receive_bytes key).Recoverable l'
                ((tcpHostForm config.receive_bytes key).latest l') →
              AckDeadlinesOkCalls l' nm c0.agreed c0.proto ∧
              FinishedAckOkCalls l' nm c0.agreed c0.proto := fun hend hrec' =>
          closed_inc_ack_of_recoverable hR' (fun y0 m0 c1 hc1 hcar => hreop_no_data' nm hnm c1 hc1 y0 m0 hcar)
            (hall_ws' nm hnm c0 hc0)
            (fun e he ta hta => by rw [hlat_l']; exact hClk'.host_time_le e he ta hta)
            hrec' hnm hc0 hend
        by_cases hnn : nm = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hpre | rfl
          · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
            have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
              rintro ⟨_, _, _, _, _, hrmi0⟩
              have hlink := (hR.1 nmId hrmi.in_names).2.1; rw [hcs_eq] at hlink
              have hend0 := ended_pre_of_linked none pre inc hlink c0 hpre
              rw [hrmi0.not_ended] at hend0; cases hend0
            have hold := hRows.closed_inc_ended nmId hrmi.in_names c0 hc0_old hna0
            exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
          · exfalso; exact hna' ⟨i, c', hslot_i', (by rw [hstay.state]; intro h0; cases h0), hid_c',
              (by rw [hid_c'] at hrmi'; exact hrmi')⟩
        · have hc0_old : c0 ∈ cs nm := by rw [hcs'_ne nm hnn] at hc0; exact hc0
          have hna0 : ¬ ActiveRowOwns mem laws s l nm c0 := by
            rintro ⟨j, r, hsl0, hst0, hid0, hrmi0⟩
            have hji : j ≠ i := by
              intro heq; subst heq; obtain ⟨_, _, _, hr0⟩ := hsl0
              rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
              exact hnn hid0.symm
            exact hna' ⟨j, r, hslot_other_fwd j r hji hsl0, hst0, hid0, rmi_other_slot (xs := [xTag]) hnn hhost_eq hrmi0⟩
          have hold := hRows.closed_inc_ended nm (hnames_sub nm hnm) c0 hc0_old hna0
          exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
      unique_tcb := fun j1 j2 r1 r2 hne hsl1 hsl2 hft1 hft2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hstay.ends]; exact hRows.unique_tcb j1 j2 row r2 hne hslot hsl20 h4t hft2
        · rw [hstay.ends]; exact hRows.unique_tcb j1 j2 r1 row hne hsl10 hslot hft1 h4t
        · exact hRows.unique_tcb j1 j2 r1 r2 hne hsl10 hsl20 hft1 hft2
      unique_listen := fun j1 j2 r1 r2 hne hsl1 hsl2 hl1 hl2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hstay.state] at hl1; cases hl1
        · rw [hstay.state] at hl2; cases hl2
        · exact hRows.unique_listen j1 j2 r1 r2 hne hsl10 hsl20 hl1 hl2
      reopen_saved_sync := fun j r' c0 hact' hftw' => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, hne_n, hact0⟩
        · rw [hstay.reopen_from_tw] at hftw'
          have := (hRows.reopen_saved_sync j row inc hact hftw').1
          rw [htw] at this; cases this
        · rw [hcs'_ne _ hne_n]; exact hRows.reopen_saved_sync j r' c0 hact0 hftw' }
  -- `NotBeforeInv`
  have hNb' : NotBeforeInv mem laws s' cs' l' :=
    { rto_floor := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rcases hstay.retx_eq_or_far with hrt | hrt
          · obtain ⟨ta, hta1, hta2⟩ := hNb.rto_floor j row inc hact (by rwa [← hrt])
            exact ⟨ta, by rw [hstay.now]; exact Nat.le_trans hta1 (Nat.le_trans (hClk.row_now_le j row hslot) hclk_le),
              by rw [hrt, hstay.rtt]; exact hta2⟩
          · exact absurd hrt hne
        · exact hNb.rto_floor j r' c0 hact0 hne
      persist_floor := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rcases hstay.persist_eq_or_far with hp | hp
          · obtain ⟨ta, hta1, hta2⟩ := hNb.persist_floor j row inc hact (by rwa [← hp])
            exact ⟨ta, by rw [hstay.now]; exact Nat.le_trans hta1 (Nat.le_trans (hClk.row_now_le j row hslot) hclk_le),
              by rw [hp]; exact hta2⟩
          · exact absurd hp hne
        · exact hNb.persist_floor j r' c0 hact0 hne
      time_wait_exact := fun j r' c0 hact' htw' => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_proto]; exact hstay.tw_exact
        · exact hNb.time_wait_exact j r' c0 hact0 htw'
      time_wait_only := fun j r' hsl' hne_tw => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hstay.state hne_tw
        · exact hNb.time_wait_only j r' hsl0 hne_tw
      user_timeout_valid := fun j r' hsl' hne_ut => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hstay.idle_far.2.2.1 hne_ut
        · exact hNb.user_timeout_valid j r' hsl0 hne_ut
      idle_positive_and_eligible := fun j r' hsl' hne_id => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hstay.idle_far.1 hne_id
        · exact hNb.idle_positive_and_eligible j r' hsl0 hne_id
      idle_deadlines_exact := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · refine ⟨by rw [hstay.idle_far.1, hstay.idle_far.2.1, hstay.idle_far.2.2.1, Nat.min_self],
            fun _ => ⟨hstay.idle_far.2.1, hstay.idle_far.2.2.1, hstay.idle_far.2.2.2⟩,
            fun hon => ?_⟩
          have hpr0 := hstay.idle_on_probes0 hon
          have hkd : keepAliveDeadline r' = seq.FAR.val := by unfold keepAliveDeadline; simp [hstay.state]
          have hut : userTimeoutDeadline r' = seq.FAR.val := by
            unfold userTimeoutDeadline
            have hnot_lt : ¬ (r'.send.una.val < r'.send.max.val) := by rw [hstay.send_una, hstay.send_max, huna_max]; omega
            simp [hstay.state, hnot_lt, hpr0]
          rw [hstay.idle_far.2.1, hstay.idle_far.2.2.1, hkd, hut]; exact ⟨rfl, rfl⟩
        · exact hNb.idle_deadlines_exact j r' hsl0
      rtt_min_floor := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hstay.rtt_config]; exact hNb.rtt_min_floor j row hslot
        · exact hNb.rtt_min_floor j r' hsl0
      timers_wake_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact hstay.wake_eq
        · exact hNb.timers_wake_eq j r' hsl0 }
  -- `DueInv`
  have hDue' : DueInv mem laws s' cs' l' :=
    { owed_conn_replies := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_proto] at hne
          exact hstay.owed_ready hne (hDue.owed_conn_replies j row inc hact)
        · exact hDue.owed_conn_replies j r' c0 hact0 hne
      active_open_syn_due := fun j r' c0 hact' hss hnxt => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.state] at hss; cases hss
        · exact hDue.active_open_syn_due j r' c0 hact0 hss hnxt
      ack_deadline_armed := fun j r' c0 idx rx hact' hidx hna hnoack => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_proto] at hidx hna hnoack
          have hilt : idx < inc.proto.length := by
            have hi_le : idx < inc.proto.length + 1 := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            by_cases hieq : idx = inc.proto.length
            · subst hieq
              simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq, Event.received.injEq] at hidx
              subst hidx
              rw [List.take_append_of_le_length (le_refl _), List.take_length] at hna
              have hna_f : needsAck inc'.agreed inc.proto x = false := needsAck_tw_false hrs hdone
              rw [hna_f] at hna
              cases hna
            · omega
          rw [List.getElem?_append_left hilt] at hidx
          rw [List.take_append_of_le_length (le_of_lt hilt)] at hna
          have hnoack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
              acksRx inc.agreed (inc.proto.take idx) rx tx = false := fun k tx hik hk => by
            have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            have := hnoack k tx hik (by rwa [List.getElem?_append_left hklt])
            rwa [List.take_append_of_le_length (le_of_lt hilt)] at this
          obtain ⟨_, _, _, hdisj⟩ := hDue.ack_deadline_armed j row inc idx rx hact hidx hna hnoack0
          refine ⟨(by rw [hstay.state]; intro h0; cases h0), (by rw [hstay.state]; intro h0; cases h0),
            (by rw [hstay.state]; intro h0; cases h0), ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hd, hdb⟩ | ⟨ht_ne, ht_lt⟩
          · exact Or.inl ⟨hstay.ack_owed_mono ha, hstay.owes_mono ho⟩
          · exact Or.inr (Or.inl ⟨hstay.ack_owed_mono ha, by rw [hstay.cold_def_eq]; exact hd,
              hdb.imp (fun h0 => by rw [hid_c']; exact TcpLayerTopRecoverable.ackDeferredBelow_append_right h0)
                (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
          · rcases hstay.ack_eq_or_owed with hak_eq | ⟨_, hao, how⟩
            · exact Or.inr (Or.inr ⟨by rw [hak_eq]; exact ht_ne, by rw [hak_eq]; exact ht_lt⟩)
            · exact Or.inl ⟨hao, how⟩
        · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed j r' c0 idx rx hact0 hidx hna hnoack
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ha | ⟨ha, hb, hd⟩ | hc
          · exact Or.inl ha
          · exact Or.inr (Or.inl ⟨ha, hb, hd.imp TcpLayerTopRecoverable.ackDeferredBelow_append_right
              (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
          · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun j r' c0 t0 hact' heo => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_proto] at heo
          unfold earliestOutstanding at heo
          have hst' := sndState_snoc_tw (x := x) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i
          have hun : (sndState inc'.agreed (inc.proto ++ [.received x])).una =
              (sndState inc'.agreed (inc.proto ++ [.received x])).nxt := by
            show (sndState inc.agreed (inc.proto ++ [.received x])).una =
              (sndState inc.agreed (inc.proto ++ [.received x])).nxt
            rw [hst'.2.1, hst'.2.2.1, huna_nxt_p]
          dsimp only at heo; rw [hun] at heo; simp at heo
        · obtain ⟨h1, hdisj⟩ := hDue.unacked_rto_armed j r' c0 t0 hact0 heo
          exact ⟨h1, hdisj.imp id (fun h2 => h2.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega))⟩
      zwp_armed := fun j r' c0 b0 hact' hpw hbuf => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.send_buf] at hbuf
          have hbuf0 := (timeWait_send_clean hR hRows hNb hact htw).2.2.1
          rw [hbuf0] at hbuf; cases hbuf
        · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' c0 b0 hact0 hpw hbuf
          exact ⟨fun h0 => (h1 h0).imp id (fun h' => h'.imp id (fun h'' => by show seq.FAR.val ≤ now1.val + _; omega)),
            fun h0 => (h2 h0).imp id (fun h' => h'.imp id (fun h'' => by show seq.FAR.val ≤ now1.val + _; omega))⟩
      fin_queued_progress := fun j r' c0 hact' hfq => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.send_fin] at hfq
          have hofa : ourFinAcked inc.agreed inc.proto = true := by
            have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
          have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hfq)
          unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
        · exact hDue.fin_queued_progress j r' c0 hact0 hfq
      pending_reset_tracked := fun j r' hsl' hne => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hstay.reset hne
        · exact hDue.pending_reset_tracked j r' hsl0 hne
      pending_report_pullable := fun j r' c0 hact' hnot => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_ent] at hnot; exact absurd hno' hnot
        · exact hDue.pending_report_pullable j r' c0 hact0 hnot }
  -- `Kept`
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading l' (h ++ [.below b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR'⟩, ⟨_, hQ'.owed_match.choose_spec.1⟩,
        ⟨_, hQ'.pending_reports_match.choose_spec.1⟩, hClk'.non_decreasing⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]; congr 1
      rw [hb_eq]
      have hbl := below_transport_exact h proto dg haddr hnet hbytes
      simp only [tookBelow, List.filterMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.map_cons, List.map_nil, hbl]
      simp only [es, tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls,
        HostEv.below, Tagged.below, xTag, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
        hrem_a, hloc_a, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
    · rw [List.flatMap_append, hab, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, xTag,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes key).madeUp l' =
          (tcpHostForm config.receive_bytes key).madeUp l := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, xTag,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown l' =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, xTag,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key s' l' (h ++ [.below b]) :=
    { kept := hkept', clock_inv := hClk', host_queue := hQ', witness := ⟨cs', hR', hRows', hNb', hDue'⟩ }
  -- `OnTime`
  have honTime : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have haf_inc' := ack_and_fin_snoc_tw_stay (es := es)
      (hack_l nmId hrmi.in_names inc hinc_mem) (hlive_l i row inc hact) hrs hdone hxt
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l nmId hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hinc'_proto]; exact haf_inc'.1
      · rw [hcs'_ne n hnn] at hc0
        exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_l n (hnames_sub n hn) c0 hc0)
    · intro n hn c0 hc0 hna'
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hend0 : ended c0.proto = true :=
            (hRows'.closed_inc_ended nmId hn c0 (by rw [hcs'_nm]; exact List.mem_append_left _ hpre) hna').1
          have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
            rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
          exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l nmId hrmi.in_names c0 hc0_old hna0)
        · exfalso; exact hna' ⟨i, c', hslot_i', (by rw [hstay.state]; intro h0; cases h0), hid_c',
            (by rw [hid_c'] at hrmi'; exact hrmi')⟩
      · have hc0_old : c0 ∈ cs n := by rw [hcs'_ne n hnn] at hc0; exact hc0
        have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
        have hna0 : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
        exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l n (hnames_sub n hn) c0 hc0_old hna0)
    · intro j r' c0 hact' idx rx hri hna
      rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
      · rw [hinc'_proto] at hri hna ⊢; rw [hid_c']; exact haf_inc'.2 idx rx hri hna
      · rcases hlive_l j r' c0 hact0 idx rx hri hna with
          ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
        · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt_t)
        · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
  refine ⟨.Done, s', harr, trivial, Or.inl ⟨es, hrel', ?_, honTime, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩
  intro y hy t' ht'
  rw [List.mem_singleton] at hy; subst hy
  simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, xTag,
    TcpProtoSpec.Ev.time, Entry.time, hxt, Option.some.injEq] at ht'
  show t' = (tcpHostForm config.receive_bytes key).clock l now
  rw [← hnow1_clk]; exact ht'.symm

/-! ## Section 4: Unified Reset finisher (`finish_tw_reset`) -/

private theorem finish_tw_reset {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn} {rows_final : Rw}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState} {now1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hiss_lt : row.send.iss.val < row.send.max.val)
    (hclk_le : s.clock.val ≤ now1.val)
    (hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }))
    (hcnt_f : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hget_fi : mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c'))
    (hget_fne : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hxt : x.t = now1.val) (hxb : x.bytes = tcpOcts bytes.val) (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_rst : x.d.action = .reset)
    (hrecv_ok : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto x)
    (hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (hrst : TwResetRel row c' now1)
    (hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) :
    ArriveObl mem laws config key s l h now b := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final, reports_owed := true }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let e1 : Ev Msg := .entry (.received x m)
  let e2 : Ev Msg := .entry (.report now1.val .aborted)
  let x1 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e1 }
  let x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
  let es : List (CallsEv Msg) := [.host (.conn nmId x1), .queueReport nmId now1.val .aborted]
  let l' : List (CallsEv Msg) := l ++ es
  let inc1 : Inc Msg := TcpLayerTopRecoverable.extendLast inc e1
  let inc2 : Inc Msg := TcpLayerTopRecoverable.extendLast inc1 e2
  let cs1 : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1
  let cs' : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs1 nmId pre inc1 e2
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, het_inc⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hhost_eq : toHostLog l' = (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2] := by
    dsimp only [l', es]; rw [toHostLog_append]; simp [toHostLog, x1, x2, e1, e2]
  have hcs1_nm : cs1 nmId = pre ++ [inc1] := by simp [cs1, TcpLayerTopRecoverable.csSnoc, inc1]
  have hcs'_nm : cs' nmId = pre ++ [inc2] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', cs1, TcpLayerTopRecoverable.csSnoc, hn]
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hinc2_ent : entries inc2.log = entries inc.log ++ [.received x m, .report x.t .aborted] := by
    rw [entries_extendLast_entry, hinc1_ent, hxt]; simp
  have hinc1_proto : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = _
    rw [hinc1_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hinc2_proto : inc2.proto = inc.proto ++ [.received x] := by
    show proj (entries inc2.log) = _
    rw [hinc2_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x.t := fun e he ta hta =>
    by rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have htr_le : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_le hrmi.in_names inc hinc_mem
  have hm_loc : m.localAddress = net'.localAddress := by
    show toAddr dst = net'.localAddress
    rw [hloc_a]
    have hnp : network inc.pair = some net' := hnet_pair
    cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
      simp [network, h1, h2] at hnp
    · rw [← hnp]; rfl
    · rw [← hnp]; rfl
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, -, -⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hnp_rst : x.d.action ≠ .process := by rw [hact_rst]; decide
  have het1 := endpoint_snoc_tw_core (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) (inc.start == .reopened) x m het_inc hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt (Or.inr hnp_rst)
    (fun _ hc => by simp [tcpLocalConfigOf] at hc) hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl)
  obtain ⟨het2, hno2, howed2, hpab2, hend2, hret2, hact2⟩ := endpoint_snoc_tw_reset
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) (inc.start == .reopened) x m het_inc hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt hact_rst hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl)
  -- `HostReads` step 1 (`cs1`) and step 2 (`cs'`)
  have hok1 : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hinc1_ent]; exact het1⟩
    intro ev hev; simp only [inc1, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h0 | rfl; exact hev_inc ev h0; trivial
  have hok2 : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hinc2_ent]; exact het2⟩
    intro ev hev; simp only [inc2, inc1, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with (h0 | rfl) | rfl; exact hev_inc ev h0; trivial; trivial
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have htag1 : TagOk inc.pair x1 :=
    tagOk_some_nonopen inc.pair (.received x m)
      (fun lp rp la h0 => by
        simp [Ev.ends] at h0; obtain ⟨rfl, rfl, rfl⟩ := h0
        exact ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a⟩) rfl
  have hrec_nm := hR.1 nmId hrmi.in_names
  have hlen_sub : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
    have hflat := hrec_nm.2.2.2.2.2.1; rw [hcs_eq] at hflat
    have := congrArg List.length hflat; simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur_nm : current (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length) = some (inc, inc.log) :=
    TcpLayerTopRecoverable.current_last inc pre
  have hph_ne_start : (phase inc.agreed inc.proto == .start) = false := by rw [hph_sync]; rfl
  have hrecAt_nm : recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩ := by
    unfold recordAt stateOf; rw [hcs_eq, hlen_sub, hcur_nm]; dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hrmi.not_ended, hph_ne_start]; rfl
  have hevok1 : EvOk cs (toHostLog l) (HostEv.conn nmId x1) := by
    unfold EvOk; dsimp only [x1]
    refine ⟨.tcb inc.pair, ?_, ?_, fun _ h0 => by cases h0⟩
    · have hp_of : pairOf inc.pair x = inc.pair := by unfold pairOf; rw [hxs, hloc_port, hrem_port]
      rw [hp_of]; refine ⟨rfl, List.mem_flatMap.mpr ⟨nmId, hrmi.in_names, by rw [hrecAt_nm]; simp⟩⟩
    · unfold Holds; rw [hrecAt_nm]
  have hend1 : ended inc1.proto = true := by rw [hinc1_proto]; exact ended_snoc_tw_reset hact_rst
  have hend2_p : ended inc2.proto = true := by rw [hinc2_proto]; exact ended_snoc_tw_reset hact_rst
  have hiss1 : (sndState inc.agreed inc1.proto).iss = (sndState inc.agreed inc.proto).iss := by
    rw [hinc1_proto]; exact (sndState_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p (Or.inr hnp_rst)).1
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_nonToListen hR hrmi.in_names hcs_eq hhost_le rfl
      (fun r m0 he => by
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Ev.entry.inj he)
        rw [hact_rst]; decide) hiss1 hok1
  have hnext1 : ended inc1.toConn.proto = true → nextStart inc1.toConn = Start.fresh := fun _ => by
    unfold nextStart; change (match inc1.proto.getLast? with | some (.received r) => _ | _ => _) = Start.fresh
    rw [hinc1_proto, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hact_rst]
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [HostEv.conn nmId x1]) cs1 :=
    hostReads_snoc_conn_received hR hrmi.in_names hcs_eq x1 hhost_le (by simp [x1, e1, Ev.time, Entry.time])
      htag1 rfl rfl hevok1 hnext1
      (fun p hp => by rw [stateOf_end_tcbs_empty pre inc e1 _ hend1] at hp; cases hp) hok1 hre1
  have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ now1.val := by
    intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact Nat.le_trans (hClk.host_time_le e h0 ta hta) hclk_le
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time, hxt] at hta; omega
  have hnm1 : nmId ∈ names (toHostLog l ++ [HostEv.conn nmId x1]) := by
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hrmi.in_names
  have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc2]) :=
    incReopens_extendLast_closeAbort hR1 hnm1 hcs1_nm hhost_le1 rfl
      (fun _ _ h0 => by dsimp only [e2] at h0; cases h0)
      (by rw [hinc2_proto, hinc1_proto]) hok2
  have hnext2 : ended inc2.toConn.proto = true → nextStart inc2.toConn = Start.fresh := fun _ => by
    unfold nextStart; change (match inc2.proto.getLast? with | some (.received r) => _ | _ => _) = Start.fresh
    rw [hinc2_proto, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hact_rst]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' := by
    rw [hhost_eq]
    exact TcpLayerTopRecoverable.hostReads_snoc hR1 hnm1 hcs1_nm x2 hhost_le1 rfl
      (tagOk_none inc1.pair (.report now1.val .aborted) rfl rfl rfl) rfl rfl (fun _ _ => trivial)
      hnext2 (fun p hp => by rw [stateOf_end_tcbs_empty pre inc1 e2 _ hend2_p] at hp; cases hp) hok2 hre2
  -- Slot / record helpers
  have hnames' : names (toHostLog l') = names (toHostLog l) ++ [nmId, nmId] := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append, TcpLayerTopRecoverable.names_append]; simp [names]
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn; rw [hnames', List.mem_append] at hn
    rcases hn with h0 | h0; exact h0
    simp at h0; subst h0; exact hrmi.in_names
  have hslot_back : ∀ j r', SlotSome mem s' j r' → (j = i ∧ r' = c') ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    intro j r' ⟨n, hn, hjlt, hrj⟩
    rw [hcnt_f] at hn
    by_cases hji : j = i
    · subst hji; rw [hget_fi] at hrj; exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective hrj)).symm⟩
    · rw [hget_fne j hji] at hrj; exact Or.inr ⟨hji, n, hn, hjlt, hrj⟩
  have hslot_i' : SlotSome mem s' i c' := by
    obtain ⟨n, hn, hilt, -⟩ := hslot; exact ⟨n, by rw [hcnt_f]; exact hn, hilt, hget_fi⟩
  have hslot_other_fwd : ∀ j r, j ≠ i → SlotSome mem s j r → SlotSome mem s' j r := by
    intro j r hji ⟨n, hn, hjlt, hrj⟩
    exact ⟨n, by rw [hcnt_f]; exact hn, hjlt, by rw [hget_fne j hji]; exact hrj⟩
  have hid_c' : slotRecordId i c' = nmId := by
    dsimp only [nmId]; unfold slotRecordId; rw [hrst.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq; unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hact_back : ∀ j r' c0, ActiveRowInc mem laws s' cs' l' j r' c0 →
      j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc mem laws s cs l j r' c0 := by
    intro j r' c0 ⟨hsl', hne_cl', hlast', _⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hrst.state hne_cl'
    · have hne_n := hne_nm_other j r' hji
      rw [hcs'_ne _ hne_n] at hlast'
      have hwfj := hRows.slot_wf j r' hsl0
      by_cases hlis : r'.state = .Listen
      · obtain ⟨-, c1, hlast1, hrmi1, -⟩ := hwfj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
      · have hftj : HasFourTuple r'.state := by
          cases h0 : r'.state <;> first | exact absurd h0 hne_cl' | exact absurd h0 hlis | trivial
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          c1, hlast1, hrmi1, -⟩ := hwfj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hftj
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
  -- `ClockInv`
  have hlat_l' : (tcpHostForm config.receive_bytes key).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes key).latest es = now1.val := by
      simp [es, Machines.Rfc.latest, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
        x1, e1, Ev.time, Entry.time, hxt]
    rw [hlat_es, ← hClk.clock_eq]; omega
  have hnd1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
    simpa using nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := now1.val)
      (by simpa using hClk.non_decreasing) (by simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, hxt])
      (fun a ha ta hta => Nat.le_trans (time_le_latest config.receive_bytes key l a ha ta hta)
        (by rw [← hClk.clock_eq]; exact hclk_le))
      (fun _ hb => by cases hb)
  have hnd2 : NonDecreasing l' := by
    have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId now1.val .aborted]) := by
      have h := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
        (e := .queueReport nmId now1.val .aborted) (t := now1.val)
        (by simpa using hnd1) rfl
        (fun a ha ta hta => by
          rw [List.mem_append, List.mem_singleton] at ha
          rcases ha with h0 | rfl
          · exact Nat.le_trans (time_le_latest config.receive_bytes key l a h0 ta hta)
              (by rw [← hClk.clock_eq]; exact hclk_le)
          · simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, hxt] at hta; omega)
        (fun _ hb => by cases hb)
      simpa only [List.append_nil] using h
    simpa [l', es, List.append_assoc] using h2
  have hClk' : ClockInv mem laws config.receive_bytes key s' l' :=
    { key_eq := hClk.key_eq, non_decreasing := hnd2, clock_eq := hlat_l'.symm,
      host_time_le := fun e he ta hta => by
        rw [hhost_eq, List.mem_append, List.mem_singleton] at he
        rcases he with h0 | rfl
        · exact hhost_le1 e h0 ta hta
        · simp [HostEv.time, x2, e2, Ev.time, Entry.time] at hta; show ta ≤ now1.val; omega
      owed_cap_pos := hClk.owed_cap_pos, owed_cap_ok := hClk.owed_cap_ok,
      owed_len_le := hClk.owed_len_le, owed_start_lt := hClk.owed_start_lt,
      turn_bound := fun n hn => hClk.turn_bound n (by rw [← hcnt_f]; exact hn),
      deferred_clock := fun hm => Nat.le_trans (hClk.deferred_clock hm) hclk_le,
      row_now_le := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.now]
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le }
  -- `HostQueueInv`
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    have howed_l' : owedState l' = some ost := by
      unfold owedState at host ⊢; rw [show l' = l ++ es from rfl, owedFrom_append, host]
      simp [es, owedFrom, HostCalls.owedStep, noDeferredReply, x1]
    have hprs' : pendingReports l' = some (prs ++ [(nmId, .aborted)]) := by
      unfold pendingReports at hprs ⊢; rw [show l' = l ++ es from rfl, pendingReportsFrom_append, hprs]
      simp [es, pendingReportsFrom, reportsStep, upsertReport_aborted]
    have hcl_none : row.reports.close = conn.CloseReport.None :=
      hRows.live_no_close_report i row hslot (by rw [htw]; intro h0; cases h0)
    have hrpr_c' : rowPendingReports c' = .aborted :: rowPendingReports row := by
      unfold rowPendingReports; rw [hrst.reports]; simp [hcl_none]
    have hnot_mem_prs : (nmId, Report.aborted) ∉ prs := by
      intro hmem
      obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .aborted).mp hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hslj
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        unfold rowPendingReports at hrj; simp [hcl_none] at hrj
      · exact hne_nm_other j rj hji hidj
    refine
      { owed_match := ⟨ost, howed_l', hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_, deferred_row_logged := ?_,
        deferred_owed_imp := hQ.deferred_owed_imp, deferred_mask_bits := hQ.deferred_mask_bits,
        deferred_at_far := hQ.deferred_at_far,
        reports_owed_sound := (fun h0 => by cases h0),
        pending_reports_match := ⟨prs ++ [(nmId, .aborted)], hprs',
          List.nodup_append.mpr ⟨hpnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot_mem_prs ha⟩,
          ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨j, r, ends0, seqNo, tos, hop, hsl0, hid0, hre0, hm0⟩ := hab1 nm entry hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        have hnr := hRows.live_no_reset j row hslot (by rw [htw]; intro h0; cases h0)
        rw [hnr] at hre0; cases hre0
      · exact ⟨j, r, ends0, seqNo, tos, hop, hslot_other_fwd j r hji hsl0, hid0, hre0, hm0⟩
    · intro j r' ends0 seqNo tos hop hsl' hre'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hrst.reset] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrst.state hst'
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrst.state hst'
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hrst.reports, hrpr_c']; simp
      · exact hp1 j r' hsl0
    · intro nm rr; rw [List.mem_append, List.mem_singleton, hp2]; constructor
      · rintro (⟨j, r, hsl0, hid0, hin⟩ | heq)
        · by_cases hji : j = i
          · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
            rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
            exact ⟨j, c', hslot_i', hid_c'.trans hid0, by rw [hrpr_c']; exact List.mem_cons_of_mem _ hin⟩
          · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨i, c', hslot_i', hid_c', by rw [hrpr_c']; exact List.mem_cons_self ..⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrpr_c', List.mem_cons] at hin
          rcases hin with rfl | hin0
          · exact Or.inr (Prod.ext (hid'.symm.trans hid_c') rfl)
          · exact Or.inl ⟨j, row, hslot, hid_c'.symm.trans hid', hin0⟩
        · exact Or.inl ⟨j, r', hsl0, hid', hin⟩
  -- `SlotWf` for closed `c'`
  have hwf0 := hRows.slot_wf i row hslot
  have hslotWf_cl : SlotWf laws config cs' l' i c' := by
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9, h10, h11, h12, h13, -, -, -⟩ := hwf0
    refine ⟨by rw [hrst.recv_buf]; exact ringWf_clear h1,
      by rw [hrst.send_buf]; exact ringWf_clear h2,
      by rw [hrst.recv_buf]; exact h3, by rw [hrst.send_buf]; exact h4,
      by rw [hrst.recv_early]; exact h5, by rw [hrst.sacked]; exact h6,
      by unfold TcpLayerSackInv.SackBoardInv; rw [hrst.sacked]; exact runsInv_clear (runsLaw laws) row.sacked _ _,
      by rw [hrst.recv_early]; exact runsInv_clear (runsLaw laws) row.recv.early _ _,
      by rw [hrst.ack_delay_ms]; exact h9, by rw [hrst.challenge]; exact h10,
      by rw [hrst.keep_alive_ms]; exact h11, by rw [hrst.user_timeout_ms]; exact h12,
      by rw [hrst.idle, hrst.keep_alive_ms, hrst.user_timeout_ms]; exact h13,
      fun _ => ⟨by rw [hrst.owes, hrst.reset], by rw [hrst.timers]; unfold conn.Timers.NONE; rfl, hrst.cold_def0⟩,
      (fun h0 => by rw [hrst.state] at h0; cases h0),
      (fun h0 => by rw [hrst.state] at h0; cases h0)⟩
  -- `RowsInv`
  have hreop_no_data' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      ∀ y0 m0, inc0.carried = [.entry (.received y0 m0)] → y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro nm hnm inc0 hinc0 y0 m0 hcar
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y0 m0 hcar
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc hinc_mem y0 m0 hcar
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.reopen_no_syn_data nm (hnames_sub nm hnm) inc0 hinc0 y0 m0 hcar
  have hall_ws' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      crossingSyns inc0.proto = false →
      (∀ s1 ∈ ourSyns inc0.proto, ∀ s2 ∈ ourSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc0.proto, ∀ s2 ∈ peerSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro nm hnm inc0 hinc0 hnc
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.all_syns_ws nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · rw [hinc2_proto, ourSyns_snoc_received_tw, (peerSyns_snoc_tw_settled (Or.inr hnp_rst) hsettled).1]
        rw [hinc2_proto, crossingSyns_snoc_tw (Or.inr hnp_rst)] at hnc
        exact hRows.all_syns_ws nmId hrmi.in_names inc hinc_mem hnc
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.all_syns_ws nm (hnames_sub nm hnm) inc0 hinc0 hnc
  have hhost_eq_list : toHostLog l' = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
    rw [hhost_eq]; simp
  have hRows' : RowsInv mem laws config key s' cs' l' :=
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hcnt_f]; exact hn, hle⟩
      gen_mono := fun j r' g hsl' hg => by
        have hg0 := hnames_sub _ hg
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.generation]; exact hRows.gen_mono j row g hslot hg0
        · exact hRows.gen_mono j r' g hsl0 hg0
      cold_mask_sound := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hrst.cold_sound
        · exact hRows.cold_mask_sound j r' hsl0
      live_no_reset := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact absurd hrst.state hst
        · exact hRows.live_no_reset j r' hsl0 hst
      live_no_close_report := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact absurd hrst.state hst
        · exact hRows.live_no_close_report j r' hsl0 hst
      est_fin_unsent := fun j r' hsl' established => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.state] at established; cases established
        · exact hRows.est_fin_unsent j r' hsl0 established
      rx_shift_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.recv_buf]; exact hRows.rx_shift_eq j row hslot
        · exact hRows.rx_shift_eq j r' hsl0
      pre_sync_clean := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · refine ⟨fun _ => ?_, (fun h0 => by rw [hrst.state] at h0; cases h0), (fun h0 => by rw [hrst.state] at h0; cases h0)⟩
          rw [hrst.recv_edge, hrst.recv_next]
          exact (hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact hRows.pre_sync_clean j r' hsl0
      send_max_le_buf := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.state] at hft; cases hft
        · exact hRows.send_max_le_buf j r' hsl0 hft
      reopen_no_syn_data := hreop_no_data'
      all_syns_ws := hall_ws'
      slot_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
        · exact hslotWf_cl
        · exact slotWf_other_slot (xs := [x1, x2]) hji (fun _ _ => hne_nm_other j r' hji)
            hcs'_ne hhost_eq_list (hne_nm_other j r' hji) (hRows.slot_wf j r' hsl0)
      closed_inc_ended := fun nm hnm c0 hc0 hna' => by
        have hack_of_end : ended c0.proto = true →
            (tcpHostForm config.receive_bytes key).Recoverable l'
                ((tcpHostForm config.receive_bytes key).latest l') →
              AckDeadlinesOkCalls l' nm c0.agreed c0.proto ∧
              FinishedAckOkCalls l' nm c0.agreed c0.proto := fun hend hrec' =>
          closed_inc_ack_of_recoverable hR' (fun y0 m0 c1 hc1 hcar => hreop_no_data' nm hnm c1 hc1 y0 m0 hcar)
            (hall_ws' nm hnm c0 hc0)
            (fun e he ta hta => by rw [hlat_l']; exact hClk'.host_time_le e he ta hta)
            hrec' hnm hc0 hend
        by_cases hnn : nm = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hpre | rfl
          · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
            have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
              rintro ⟨_, _, _, _, _, hrmi0⟩
              have hlink := (hR.1 nmId hrmi.in_names).2.1; rw [hcs_eq] at hlink
              have hend0 := ended_pre_of_linked none pre inc hlink c0 hpre
              rw [hrmi0.not_ended] at hend0; cases hend0
            have hold := hRows.closed_inc_ended nmId hrmi.in_names c0 hc0_old hna0
            exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
          · have hinc2_proj : proj (entries inc.log ++ [.received x m, .report x.t .aborted]) = inc2.proto := by
              rw [← hinc2_ent]; rfl
            refine ⟨hend2_p, ⟨net', hnet_pair, ?_, ?_, ?_, fun _ => hend2_p, ?_, fun _ => Or.inr hend2_p,
              fun _ => hend2_p, ?_, ?_⟩, hack_of_end hend2_p⟩
            · rw [hinc2_ent]; exact het2
            · rw [← hinc2_proj]; exact howed2
            · rw [← hinc2_proj]; exact hpab2
            · rw [hinc2_ent]; exact hno2
            · rw [hinc2_ent]; exact hret2
            · rw [hinc2_ent]; exact hact2
        · have hc0_old : c0 ∈ cs nm := by rw [hcs'_ne nm hnn] at hc0; exact hc0
          have hna0 : ¬ ActiveRowOwns mem laws s l nm c0 := by
            rintro ⟨j, r, hsl0, hst0, hid0, hrmi0⟩
            have hji : j ≠ i := by
              intro heq; subst heq; obtain ⟨_, _, _, hr0⟩ := hsl0
              rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
              exact hnn hid0.symm
            exact hna' ⟨j, r, hslot_other_fwd j r hji hsl0, hst0, hid0,
              rmi_other_slot (xs := [x1, x2]) hnn hhost_eq_list hrmi0⟩
          have hold := hRows.closed_inc_ended nm (hnames_sub nm hnm) c0 hc0_old hna0
          exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
      unique_tcb := fun j1 j2 r1 r2 hne hsl1 hsl2 hft1 hft2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hrst.state] at hft1; cases hft1
        · rw [hrst.state] at hft2; cases hft2
        · exact hRows.unique_tcb j1 j2 r1 r2 hne hsl10 hsl20 hft1 hft2
      unique_listen := fun j1 j2 r1 r2 hne hsl1 hsl2 hl1 hl2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hrst.state] at hl1; cases hl1
        · rw [hrst.state] at hl2; cases hl2
        · exact hRows.unique_listen j1 j2 r1 r2 hne hsl10 hsl20 hl1 hl2
      reopen_saved_sync := fun j r' c0 hact' hftw' => by
        obtain ⟨_, hne_n, hact0⟩ := hact_back j r' c0 hact'
        rw [hcs'_ne _ hne_n]; exact hRows.reopen_saved_sync j r' c0 hact0 hftw' }
  -- `NotBeforeInv`
  have hNb' : NotBeforeInv mem laws s' cs' l' :=
    { rto_floor := fun j r' c0 hact' hne => hNb.rto_floor j r' c0 (hact_back j r' c0 hact').2.2 hne
      persist_floor := fun j r' c0 hact' hne => hNb.persist_floor j r' c0 (hact_back j r' c0 hact').2.2 hne
      time_wait_exact := fun j r' c0 hact' htw' => hNb.time_wait_exact j r' c0 (hact_back j r' c0 hact').2.2 htw'
      time_wait_only := fun j r' hsl' hne_tw => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact ⟨by rw [hrst.timers]; unfold conn.Timers.NONE; rfl, hrst.reopen_tw_far⟩
        · exact hNb.time_wait_only j r' hsl0 hne_tw
      user_timeout_valid := fun j r' hsl' hne_ut => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hrst.user_timeout_at hne_ut
        · exact hNb.user_timeout_valid j r' hsl0 hne_ut
      idle_positive_and_eligible := fun j r' hsl' hne_id => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrst.timers] at hne_id; simp [conn.Timers.NONE] at hne_id
        · exact hNb.idle_positive_and_eligible j r' hsl0 hne_id
      idle_deadlines_exact := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact closed_idle_deadlines_exact hrst.state hrst.timers
            hrst.keep_alive_at hrst.user_timeout_at hrst.keep_alive_owed
        · exact hNb.idle_deadlines_exact j r' hsl0
      rtt_min_floor := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrst.rtt_config]; exact hNb.rtt_min_floor j row hslot
        · exact hNb.rtt_min_floor j r' hsl0
      timers_wake_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrst.timers]; simp [conn.Timers.NONE]
        · exact hNb.timers_wake_eq j r' hsl0 }
  -- `DueInv`
  have hDue' : DueInv mem laws s' cs' l' :=
    { owed_conn_replies := fun j r' c0 hact' hne => hDue.owed_conn_replies j r' c0 (hact_back j r' c0 hact').2.2 hne
      active_open_syn_due := fun j r' c0 hact' hss hnxt => hDue.active_open_syn_due j r' c0 (hact_back j r' c0 hact').2.2 hss hnxt
      ack_deadline_armed := fun j r' c0 idx rx hact' hidx hna hnoack => by
        obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed j r' c0 idx rx (hact_back j r' c0 hact').2.2 hidx hna hnoack
        refine ⟨h1, h2, h3, ?_⟩
        rcases hdisj with ha | ⟨ha, hb, hd⟩ | hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl ⟨ha, hb, hd.imp TcpLayerTopRecoverable.ackDeferredBelow_append_right
            (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
        · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun j r' c0 t0 hact' heo => by
        obtain ⟨h1, hdisj⟩ := hDue.unacked_rto_armed j r' c0 t0 (hact_back j r' c0 hact').2.2 heo
        exact ⟨h1, hdisj.imp id (fun h2 => h2.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega))⟩
      zwp_armed := fun j r' c0 b0 hact' hpw hbuf => by
        obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' c0 b0 (hact_back j r' c0 hact').2.2 hpw hbuf
        exact ⟨fun h0 => (h1 h0).imp id (fun h' => h'.imp id (fun h'' => by show seq.FAR.val ≤ now1.val + _; omega)),
          fun h0 => (h2 h0).imp id (fun h' => h'.imp id (fun h'' => by show seq.FAR.val ≤ now1.val + _; omega))⟩
      fin_queued_progress := fun j r' c0 hact' hfq => hDue.fin_queued_progress j r' c0 (hact_back j r' c0 hact').2.2 hfq
      pending_reset_tracked := fun j r' hsl' hne => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hrst.reset hne
        · exact hDue.pending_reset_tracked j r' hsl0 hne
      pending_report_pullable := fun j r' c0 hact' hnot =>
        ⟨(hDue.pending_report_pullable j r' c0 (hact_back j r' c0 hact').2.2 hnot).1, rfl⟩ }
  -- `Kept`
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading l' (h ++ [.below b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR'⟩, ⟨_, hQ'.owed_match.choose_spec.1⟩,
        ⟨_, hQ'.pending_reports_match.choose_spec.1⟩, hClk'.non_decreasing⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]; congr 1
      rw [hb_eq]
      have hbl := below_transport_exact h proto dg haddr hnet hbytes
      simp only [tookBelow, List.filterMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.map_cons, List.map_nil, hbl]
      simp only [es, tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls,
        HostEv.below, Tagged.below, x1, e1, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
        hrem_a, hloc_a, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
    · rw [List.flatMap_append, hab, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, e1,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes key).madeUp l' =
          (tcpHostForm config.receive_bytes key).madeUp l := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, e1,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown l' =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, e1,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key s' l' (h ++ [.below b]) :=
    { kept := hkept', clock_inv := hClk', host_queue := hQ', witness := ⟨cs', hR', hRows', hNb', hDue'⟩ }
  -- `OnTime`
  have honTime : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have haf_inc2 := ack_and_fin_snoc_tw_reset (es := es)
      (hack_l nmId hrmi.in_names inc hinc_mem) (hlive_l i row inc hact) hrs hdone hxt
      (ended_snoc_tw_reset hact_rst)
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l nmId hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hinc2_proto]; exact haf_inc2.1
      · rw [hcs'_ne n hnn] at hc0
        exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_l n (hnames_sub n hn) c0 hc0)
    · intro n hn c0 hc0 hna'
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hend0 : ended c0.proto = true :=
            (hRows'.closed_inc_ended nmId hn c0 (by rw [hcs'_nm]; exact List.mem_append_left _ hpre) hna').1
          have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
            rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
          exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l nmId hrmi.in_names c0 hc0_old hna0)
        · rw [hinc2_proto]; exact haf_inc2.2
      · have hc0_old : c0 ∈ cs n := by rw [hcs'_ne n hnn] at hc0; exact hc0
        have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
        have hna0 : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
        exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l n (hnames_sub n hn) c0 hc0_old hna0)
    · intro j r' c0 hact' idx rx hri hna
      rcases hlive_l j r' c0 (hact_back j r' c0 hact').2.2 idx rx hri hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt_t)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
  refine ⟨.Done, s', harr, trivial, Or.inl ⟨es, hrel', ?_, honTime, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩
  intro y hy t' ht'
  simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, x1, e1,
      TcpProtoSpec.Ev.time, Entry.time, hxt, Option.some.injEq] at ht'
    show t' = (tcpHostForm config.receive_bytes key).clock l now
    rw [← hnow1_clk]; exact ht'.symm
  · simp only [tcpHostForm, HostCalls.form, CallsEv.time, Option.some.injEq] at ht'
    show t' = (tcpHostForm config.receive_bytes key).clock l now
    rw [← hnow1_clk]; exact ht'.symm

/-! ## Section 5: Top-level theorem `arrive_phase3_timeWait` -/

/-- **Phase 3 (`arrive_close_fin`), non-reopen `TIME-WAIT` case:**
When a decoded, non-ignored `Transport` segment targets a live `TimeWait` row
(`isTimeWaitDue = false`, `user_timeout_at` not due) and satisfies
`canReopenTw row seg = false`, proves `ArriveObl` (modulo `TwPre2GHyp`, which
disappears completely once Micro-Bundle 2G + `ecn_sync:486` land). -/
theorem arrive_phase3_timeWait {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if now > s.clock then now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if now > s.clock then now else s.clock).val))
    (hno_reop_all : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      canReopenTw row seg = false)
    (h2g_all : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      ∀ inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ decoded seg segSpec,
        (∃ proto dg src dst net bytes sy,
          b = .Upward (.Transport proto dg) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
          network_of src dst = ok (some net) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
          fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded) ∧
          arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
          TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) = .ok segSpec ∧
          syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
          Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
        TwPre2GHyp row inc seg segSpec) :
    ArriveObl mem laws config key s l h now b := by
  let now1 : U64 := if now > s.clock then now else s.clock
  have hnot_tw1 : isTimeWaitDue row now1 = false := hnot_tw
  have hnot_ut1 : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val) := hnot_ut
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    unfold Machines.Rfc.clock; rw [← hrel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign, hfind, hslot, hfin_eq⟩ := htarg
  obtain ⟨_, _, _, h4do, _⟩ := decode_ok_hdr_facts hdec
  obtain ⟨seg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have hno_reop : canReopenTw row seg = false :=
    hno_reop_all decoded seg ⟨proto, dg, src, dst, net, bytes, sy, hb_eq, haddr, hnet, hbytes, hdec, hseg, hsy, hign, hfind⟩
  obtain ⟨segSpec, hdec_spec, hrec_net, _, hrep, hdata_s, _, _, _, _, htxt_s, hstmp_s,
    hfl_s, hseq_s, hack_s, hwin_s, hsrcp_s, hdstp_s⟩ := decode_ok_spec_facts hdec hseg
  have htext_le : seg.text.val ≤ 65535 := seg_text_le_65535 hrec_net hdata_s htxt_s
  have hign_seg : syn_ignored seg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, hloc_f⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := hrel.witness
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hslot
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, -, -, -, hsh_snd, -,
    hirs_lo, hirs_nxt, hnxt_edge, hW_le, hedge_lim, -, -, -, -, -, -, -, -, -, -, -,
    inc, hinc_last, hrmi, _⟩ := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hact : ActiveRowInc mem laws s cs l i row inc :=
    ⟨hslot, (by rw [htw]; intro h0; cases h0), hinc_last, hrmi⟩
  have h2g : TwPre2GHyp row inc seg segSpec :=
    h2g_all cs hR hRows inc hact decoded seg segSpec
      ⟨proto, dg, src, dst, net, bytes, sy, hb_eq, haddr, hnet, hbytes, hdec, hseg, hdec_spec, hsy, hign, hfind⟩
  obtain ⟨huna_max, -, -, hka_far, hidle_eq, hrecv_fin, -⟩ := timeWait_send_clean hR hRows hNb hact htw
  have hfin_sent : ∃ at', row.send.fin = conn.Fin.Sent at' := by
    have hne : row.send.fin ≠ conn.Fin.None := hrmi.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw))))
    have hofa : ourFinAcked inc.agreed inc.proto = true := by
      have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
    cases hf : row.send.fin with
    | None => exact absurd hf hne
    | Queued =>
      have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hf)
      unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
    | Sent at' => exact ⟨at', rfl⟩
  have hB : 4294967296 ≤ row.recv.next.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    omega
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [htw]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general mem laws s net bytes sy (dgCeBit dg) now
    hdec hfind hslot hfin_eq hp3
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  have hends_ok : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends :=
    ends_of_eq_row_ends hnet_m_sym hsp_eq.symm hdp_eq.symm
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrep_sound_i : row.reports.pending = true → s.reports_owed = true := fun hp => by
    cases hro : s.reports_owed
    · have := hQ.reports_owed_sound hro i row hslot; rw [hp] at this; cases this
    · rfl
  obtain ⟨row2, c', rows_final, hst02, hidle2, haow, htg, hcnt_f, hget_fi, hget_fne⟩ :=
    take_general_tw_spec mem laws s rows' net bytes sy (dgCeBit dg) now1 hsame hdec hseg hign_seg
      hfind hrow_get htw hrecv_fin hfin_sent hB (by omega) hW_le (by omega) hsh_snd htext_le
      (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le) hnot_tw1 hnot_ut1 huna_max hka_far hidle_eq
      (hNb.timers_wake_eq i row hslot) hrep_sound_i hends_ok hno_reop
  -- Connect addresses, ports, `network inc.pair`, `cs nmId = pre ++ [inc]`
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases h0 : cs (slotRecordId i row) with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hinc_mem : inc ∈ cs (slotRecordId i row) := by rw [hcs_eq]; simp
  obtain ⟨_, _, -, het_inc⟩ := (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hiss_lt : row.send.iss.val < row.send.max.val := by
    by_contra hge
    have heq : row.send.max.val = row.send.iss.val := by omega
    have hns := hrmi.unsent_syn_no_syns h4t heq
    have hofa : ourFinAcked inc.agreed inc.proto = true := by
      have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
    exact ourFinAcked_implies_ourSyns_ne_nil het_inc.2.2.2.2.1 hofa hns
  -- Run `tw_branch_classify`
  obtain ⟨x, hxt, hxb, hxarr, hnsyn, hrecv_ok, hag_ok, ⟨rs, hrs, hq, hdone⟩, hstay_or_rst⟩ :=
    tw_branch_classify mem laws config key hR hRows hNb hact htw huna_max hrecv_fin
      (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le) hst02 hidle2 hno_reop
      hrec_net hrep hfl_s hseq_s hack_s hwin_s htxt_s hstmp_s htext_le hdis_f hloc_f hnet_pair haow h2g
  -- Common `hports` and `htw_lt` for both Stay and Reset
  have hends_inc := (hostReads_ends_match_pair hR hrmi.in_names inc hinc_mem).1
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort) := by
    intro y hy
    obtain ⟨ev, hev, hmap⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hmem_log : Ev.entry en ∈ inc.log := by
      suffices ∀ ys : List (Ev Msg), en ∈ entries ys → en.event? = some ev → Ev.entry en ∈ ys from
        this inc.log hen hpr
      intro ys; induction ys with
      | nil => intro h0 _; cases h0
      | cons z rest ih =>
        intro h0 hpr0; cases z with
        | entry e0 =>
          simp only [entries, List.mem_cons] at h0
          rcases h0 with rfl | hr; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (ih hr hpr0)
        | dropped _ _ _ => exact List.mem_cons_of_mem _ (ih h0 hpr0)
        | reset _ _ _ =>
          simp only [entries, List.mem_cons] at h0
          rcases h0 with rfl | hr; simp [Entry.event?] at hpr0; exact List.mem_cons_of_mem _ (ih hr hpr0)
    rw [hxs, hloc_port, hrem_port]
    cases en with
    | sent sx sm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends_inc _ hmem_log sx.seg.header.srcPort sx.seg.header.dstPort sm.localAddress rfl
      exact Prod.ext this.1 this.2.1
    | received rx rm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends_inc _ hmem_log rx.seg.header.dstPort rx.seg.header.srcPort rm.localAddress rfl
      exact Prod.ext this.1 this.2.1
    | wire w =>
      simp [Entry.event?] at hpr; subst hpr
      cases w with
      | sent sx => exfalso; exact het_inc.1 (.wire (.sent sx)) hen
      | received rx => exfalso; exact het_inc.1 (.wire (.received rx)) hen
      | _ => simp at hmap
    | _ => simp [Entry.event?] at hpr
  have htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    rw [hxt]
    obtain ⟨htw_ex, hfar_ex⟩ := hNb.time_wait_exact i row inc hact htw
    have hntw := hnot_tw1; unfold isTimeWaitDue at hntw; rw [htw] at hntw
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hntw
    have hnow_le : now1.val ≤ seq.FAR.val := by
      have hfar_v : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
      have hb := now1.hBounds; change now1.val < 2 ^ 64 at hb; omega
    by_cases hlt : twAnchor inc.agreed inc.proto + 2 * mslMs < seq.FAR.val
    · have h1 : row.timers.time_wait.val = twAnchor inc.agreed inc.proto + 2 * mslMs := by
        rw [htw_ex, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rcases hntw.1 with hge | hgt
      · rw [h1] at hge; exact absurd hlt hge
      · rw [h1] at hgt; exact Nat.lt_of_not_ge hgt
    · by_cases heq : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val
      · have htf : row.reopen.tw_at_far = true := by rw [hfar_ex, heq]; simp
        rcases hntw.2 with hne | hff
        · exact heq ▸ Nat.lt_of_le_of_ne hnow_le (fun e => hne (UScalar.eq_of_val_eq e))
        · rw [htf] at hff; cases hff
      · exact Nat.lt_of_le_of_lt hnow_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
  -- Dispatch to unified Stay or Reset finisher!
  rcases hstay_or_rst with ⟨hact_stay, hstay⟩ | ⟨hact_rst, hrst⟩
  · have hrep_stay : (if c'.reports.pending = true then true else s.reports_owed) = s.reports_owed := by
      rw [hstay.reports]
      cases hp : row.reports.pending
      · rfl
      · exact (hrep_sound_i hp).symm
    have harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final }) := by
      rw [hb_eq]
      have htg' : Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes sy (dgCeBit dg) now1 =
          ok (.Row i, { s with clock := now1, rows := rows_final }) := by
        simpa [hrep_stay] using htg
      exact takes_arrive_of_take_with_ce mem s { s with clock := now1, rows := rows_final } now proto dg
        haddr hnet hbytes hsy hce (htwc.trans htg')
    exact finish_tw_stay mem laws config key now b hrel hR hRows hNb hDue hact hcs_eq htw
      huna_max hiss_lt hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port hrem_port
      hnet_pair harr hcnt_f hget_fi hget_fne hxt hxb hxarr hnsyn hact_stay hrecv_ok hag_ok hrs hq
      hdone hstay hports htw_lt h2g.crossing_settled (fun ha hb hc hd => h2g.wnd_stay x ha hb hc hd)
  · have hrep_rst : (if c'.reports.pending = true then true else s.reports_owed) = true := by
      rw [hrst.reports]; rfl
    have harr : (tcpTakes mem).arrive s now b =
        ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
      rw [hb_eq]
      have htg' : Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes sy (dgCeBit dg) now1 =
          ok (.Row i, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
        simpa [hrep_rst] using htg
      exact takes_arrive_of_take_with_ce mem s
        { s with clock := now1, rows := rows_final, reports_owed := true } now proto dg
        haddr hnet hbytes hsy hce (htwc.trans htg')
    exact finish_tw_reset mem laws config key now b hrel hR hRows hNb hDue hact hcs_eq htw
      huna_max hiss_lt hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port hrem_port
      hnet_pair harr hcnt_f hget_fi hget_fne hxt hxb hxarr hact_rst hrecv_ok hag_ok hrs hdone hrst
      hports htw_lt h2g.crossing_settled

#print axioms TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait

end TcpLayerTopCloseArriveTimeWait
