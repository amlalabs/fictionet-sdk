import StackProofs.Top.Glue.PollUdpRetainedSourceRefresh
import StackProofs.Top.Glue.PollUdpRetainedSourceReplay

/-! Exact observable completion rules after a retained source refresh on
`RetainedCheckSourcesReceipt` + `RetainedSelectedHead`, tied to the same FIFO
occurrence, recorded native source, actual packet, and exact native dequeue
result:
1. Fitting retained implicit (or current) send whose committed ordinary source
   still belongs to the host: retains the source and exact previously accepted
   packet via `retainedSendAllowed_keeps_accepted_packet` without rerunning
   default selection, aligns with native `prepare`/`emit` wire bytes, and
   projects to existing `Ev.send` when the default matches.
2. Fitting send whose committed ordinary source was withdrawn: emits
   `SourceNotLocal`, never transmits from the withdrawn address (or any
   reselected address), and gives the exact native `prepare` and `pull`
   outcomes with `udpPullReading.up` for the recorded withdrawal.
3. True size failure across all five `RetainedSendStatus` cases: remains
   `DoesNotFit` in both `retainedUdpForm`, projected `udpConfiguredForm`, and
   current native `pull`.
4. Unified refresh-then-selected-head completion headline tying
   `RetainedRefreshPreservation` directly into all three cases. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section PacketAndReadingHelpers

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem ipAddrs_eq_of_sameIp {l r : fictionet_core.addresses.Address}
    {A : Udp.IpAddrs} (hA : SameIp l r A) :
    Udp.Host.ipAddrs (toAddress l) (toAddress r) = some A := by
  cases l with
  | V4 x =>
    cases r with
    | V4 y =>
      cases A with
      | v4 a b _ _ =>
        obtain ⟨h1, h2⟩ := hA
        dsimp only [Udp.Host.ipAddrs, toAddress]
        congr 1; cases h1; cases h2; rfl
      | v6 _ _ _ _ => exact False.elim hA
    | V6 _ => cases A <;> exact False.elim hA
  | V6 x =>
    cases r with
    | V6 y =>
      cases A with
      | v6 a b _ _ =>
        obtain ⟨h1, h2⟩ := hA
        dsimp only [Udp.Host.ipAddrs, toAddress]
        congr 1; cases h1; cases h2; rfl
      | v4 _ _ _ _ => exact False.elim hA
    | V4 _ => cases A <;> exact False.elim hA

private theorem accepted_payload_eq_computed
    {fAccept fNow : Udp.Host.SendFacts} {req : Udp.Host.SendRequest}
    {l r : fictionet_core.addresses.Address} {A : Udp.IpAddrs} {out : Udp.Host.IpSend}
    (hAcc : Udp.Host.SendAllowed fAccept req (.sent out (some (toAddress l))))
    (hWire : SameWireSendFacts fAccept fNow)
    (hRoute : fNow.route = []) (hSeg : fNow.routeSegmentsLeft = 0)
    (hRecvTun : fNow.receiverTunnelPorts = Udp.noTunnelPorts)
    (hDst : toAddress r = req.destination) (hA : SameIp l r A)
    (hNoOff : req.checksumOff = false) :
    out.payload = Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
      (Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) := by
  obtain ⟨s, _, _, _, _, _, _, _, _, _, hRepEq, _, _, _, addrs, hIp, hEnc⟩ := hAcc
  obtain rfl : toAddress l = s := hRepEq (toAddress l) rfl
  have hIpA : Udp.Host.ipAddrs (toAddress l) req.destination = some A := by
    rw [← hDst]; exact ipAddrs_eq_of_sameIp hA
  have hAddrsEq : addrs = A := Option.some.inj (hIp.symm.trans hIpA)
  rw [hAddrsEq] at hEnc
  obtain ⟨_, _, _, x, hOutEq, hX⟩ := hEnc
  have hCtxAddrs : (Udp.Host.sendCtx fAccept req A).checksumAddrs = A := by
    simp only [Udp.Host.sendCtx, Udp.SendCtx.checksumAddrs, Udp.routingAddrs,
      ← hWire.route, hRoute, ← hWire.routeSegmentsLeft, hSeg]
    cases A <;> rfl
  rcases hX with rfl | ⟨_, hOmit⟩
  · rw [hOutEq, hCtxAddrs]
  · exfalso
    obtain ⟨_, hCase⟩ := hOmit
    rcases hCase with ⟨_, hOff⟩ | ⟨_, mSend, mRecv, _, hRecvMode, _⟩
    · simp only [Udp.Host.sendCtx, hNoOff] at hOff; cases hOff
    · simp only [Udp.Host.sendCtx, ← hWire.receiverTunnelPorts, hRecvTun,
        Udp.noTunnelPorts, Udp.TunnelPorts.modeAt] at hRecvMode
      cases hRecvMode

/-- Exact `udpPullReading.up` alignment for a `SourceNotLocal` pull refusal
with `.retainedRefuse ... .sourceNotLocal`. -/
theorem udpPullReading_up_sourceNotLocal :
    udpPullReading.up (.answer (.inr (.Up (.Sent (.Refused .SourceNotLocal)))))
      (.inl (.result (.send (.refused .sourceNotLocal)))) :=
  rfl

/-- Exact `udpPullReading.up` alignment for a `DoesNotFit` pull refusal with
`.retainedRefuse ... .doesNotFit`. -/
theorem udpPullReading_up_doesNotFit :
    udpPullReading.up (.answer (.inr (.Up (.Sent (.Refused .DoesNotFit)))))
      (.inl (.result (.send (.refused .doesNotFit)))) :=
  rfl

private theorem split_tagged_unique {at_ : Usize} {ps : Udp.Host.PendingSend}
    {pre pre' post post' : List (Usize × Udp.Host.PendingSend)}
    (hEq : pre' ++ (at_, ps) :: post' = pre ++ (at_, ps) :: post)
    (hEar : pendingAtRow at_ pre = []) (hEar' : pendingAtRow at_ pre' = []) :
    pre' = pre ∧ post' = post := by
  have hNoPre : ∀ e ∈ pre, e.1 ≠ at_ := fun e he heq => by
    have : e.2 ∈ pendingAtRow at_ pre := List.mem_filterMap.mpr ⟨e, he, by simp [heq]⟩
    rw [hEar] at this; cases this
  have hNoPre' : ∀ e ∈ pre', e.1 ≠ at_ := fun e he heq => by
    have : e.2 ∈ pendingAtRow at_ pre' := List.mem_filterMap.mpr ⟨e, he, by simp [heq]⟩
    rw [hEar'] at this; cases this
  have hLen : pre'.length = pre.length := by
    by_contra hNe
    rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
    · have hIdx := congrArg (fun xs => xs[pre'.length]?) hEq
      simp [List.getElem?_append_left hLt] at hIdx
      exact hNoPre (at_, ps) (List.mem_of_getElem? hIdx.symm) rfl
    · have hIdx := congrArg (fun xs => xs[pre.length]?) hEq
      simp [List.getElem?_append_left hGt] at hIdx
      exact hNoPre' (at_, ps) (List.mem_of_getElem? hIdx) rfl
  have hPreEq : pre' = pre := List.append_inj_left hEq hLen
  subst hPreEq
  exact ⟨rfl, List.cons.inj (List.append_cancel_left hEq) |>.2⟩

end PacketAndReadingHelpers

section CompletionRules

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- **Completion Rule 1 (fitting still-local retained implicit/current send):**
Over a `RetainedCheckSourcesReceipt` and `RetainedSelectedHead` whose committed
ordinary source `src = toAddress m'.local` still belongs to `hostAddressesOf cNew`
(covering BOTH `ordinaryHeldImplicitDrift` and `ordinaryHeldCurrent`, with NO
same-default premise), proves:
1. `RetainedSendAllowed fNow ps.taken (.sent out (some src))` for the EXACT
   previously accepted packet `out` (via `retainedSendAllowed_keeps_accepted_packet`,
   without rerunning default selection);
2. Exact `RetainedUdpEvent.step` for `.retainedSend fNow ps.request src out`
   removing only `(at_, ps)` at its FIFO head while preserving every other
   socket's `pendingAtRow` order;
3. Exact native `pull = .Nothing`, `prepare` keeping historical `m'.local`,
   `emit` wire bytes (matching `out.payload` when `ps.request.checksumOff = false`),
   `unsent`, and `deferred`;
4. Unchanged-default / explicit-source projection back to existing `Ev.send`. -/
theorem retained_completion_still_local_send
    (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem))
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lvNew : UdpLiveCfg}
    {before s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew)) before s0 q ups n tagged)
    (h : RetainedSelectedHead mem cOld (cfgWithLive c₀ (some lvNew)) s0 s n at_ now sock m' rest met pay ps)
    (hHead : (pendingAtRow at_ tagged).head? = some ps)
    (hNotFailed : ps.resolution.isFailed = false)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
    (hFam : same_family m'.local m'.remote = ok true)
    (hNz : (toAddress m'.local).zero = false)
    (hMem : toAddress m'.local ∈ hostAddressesOf (cfgWithLive c₀ (some lvNew)))
    (hChecked : CheckedSource (cfgWithLive c₀ (some lvNew)) m' .Held)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true)
    {fAccept : Udp.Host.SendFacts} {out : Udp.Host.IpSend}
    (hAcc : Udp.Host.SendAllowed fAccept ps.request (.sent out (some (toAddress m'.local))))
    (hWire : SameWireSendFacts fAccept
      (sendFactsOf (cfgWithLive c₀ (some lvNew)) q.udp.host.ports q.udp.host.bootstrap ps.request)) :
    let cNew := cfgWithLive c₀ (some lvNew)
    let src := toAddress m'.local
    let fNow := sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request
    let qCfg : RunWithConfig := { res := q, live := some lvNew }
    ∃ pre post,
      tagged = pre ++ (at_, ps) :: post ∧
      pendingAtRow at_ pre = [] ∧
      (∀ j, pendingAtRow j (pre ++ post) =
        if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged) ∧
      let qAfter : RunWithConfig :=
        { res :=
            { udp :=
                { q.udp with
                  host := { q.udp.host with sent := q.udp.host.sent + 1 }
                  sending := (pre ++ post).map (fun e => e.2.taken) }
              pending := (pre ++ post).map Prod.snd }
          live := some lvNew }
      RetainedSendAllowed fNow ps.taken (.sent out (some src)) ∧
      RetainedUdpEvent.step facts₀ c₀ qCfg (.retainedSend fNow ps.request src out) qAfter ∧
      (retainedUdpForm facts₀ c₀).down (.retainedSend fNow ps.request src out) = [.send out] ∧
      (retainedUdpForm facts₀ c₀).up (.retainedSend fNow ps.request src out) = [] ∧
      udpPull mem s0 now = ok (.Nothing, s) ∧
      (∃ hd, udpPrepare mem s0 now = ok (some hd, { s with chosen := at_ }) ∧
        hd.len.val = 8 + m'.len.val ∧ hd.len.val ≤ 65535 ∧
        hd.requested.source = m'.local ∧ hd.requested.destination = m'.remote ∧
        hd.requested.initializing = false ∧
        hd.requested.tos = o.tos ∧ hd.requested.hop_limit = o.ttl ∧ hd.requested.df_mode = o.df) ∧
      (∀ (outBuf : Slice U8), outBuf.length = 8 + m'.len.val →
        ∃ (sEmit : UdpState) (out' : Slice U8) (A : Udp.IpAddrs),
          udpEmit mem { s with chosen := at_ } now outBuf = ok (sEmit, out') ∧
          SameIp m'.local m'.remote A ∧
          out'.length = 8 + m'.len.val ∧
          octs out'.val = Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩
            (Udp.transmittedChecksum (Udp.computedChecksum A
              (Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩ 0))) ∧
          (ps.request.checksumOff = false → octs out'.val = out.payload) ∧
          sEmit.chosen = core.num.Usize.MAX ∧ sEmit.send_error = s.send_error) ∧
      (∀ (why : Nr), ∃ sUnsent : UdpState,
        udpUnsent mem { s with chosen := at_ } now why = ok sUnsent ∧
        sUnsent.chosen = core.num.Usize.MAX ∧
        sUnsent.send_error = some why ∧ sUnsent.send_error_at = at_) ∧
      (now.val < U64.max → ∃ sDef : UdpState,
        udpDeferred mem { s with chosen := at_ } now = ok sDef ∧
        sDef.chosen = core.num.Usize.MAX ∧ sDef.deferred_at = now ∧
        (uRowsCont mem).row sDef.rows at_ = ok (some { sock with deferred := true }) ∧
        (∀ i, i ≠ at_ → (uRowsCont mem).row sDef.rows i = (uRowsCont mem).row s.rows i)) ∧
      ((ps.request.source = some src ∨ (ps.request.source = none ∧ fNow.chosenSource = some src)) →
        RetainedEventProjects (.retainedSend fNow ps.request src out) ∧
        UdpConfiguredEvent.step facts₀ c₀ qCfg
          (.pull (.base (.ordinary (.send fNow ps.request (some src) out)))) qAfter) := by
  intro cNew src fNow qCfg
  obtain ⟨_, ent⟩ := h.entry
  have hGrp : src.groupAddress = false := by
    have hAccCopy := hAcc
    obtain ⟨s', _, _, _, _, _, _, _, _, _, hRepEq, hSrcOk, _, _, _⟩ := hAccCopy
    obtain rfl : src = s' := hRepEq src rfl
    rcases hSrcOk with ⟨_, hG, _⟩ | hInit
    · exact hG
    · simp [Udp.Host.InitializationSend, src, hNz] at hInit
  have hNotEnded : ps.taken.ended = false := by
    rw [ent.ended, revokedEntry, hEnt]
  have hModelFits : Udp.Host.SendFits fNow ps.request :=
    (retained_selectedHead_fits_rfc h q.udp.host.ports q.udp.host.bootstrap).mp hFits
  have hAllow : RetainedSendAllowed fNow ps.taken (.sent out (some src)) :=
    retainedSendAllowed_keeps_accepted_packet (t := ps.taken) ent.reported hAcc hWire
      hNz hGrp hNotEnded hMem rfl hModelFits
  obtain ⟨pre, post, hTagged, hEarlier, _⟩ := pendingAtRow_head_position hHead
  have hPending : q.pending = pre.map Prod.snd ++ ps :: post.map Prod.snd := by
    rw [← rec.queueMap, hTagged, List.map_append, List.map_cons]
  have hAfterAgrees :
      ({ udp :=
            { q.udp with
              host := { q.udp.host with sent := q.udp.host.sent + 1 }
              sending := (pre ++ post).map (fun e => e.2.taken) }
         pending := (pre ++ post).map Prod.snd } : Udp.Host.RunWithResolution).agrees := by
    simp only [Udp.Host.RunWithResolution.agrees, List.map_map, Function.comp_def]
  have hStep : RetainedUdpEvent.step facts₀ c₀ qCfg (.retainedSend fNow ps.request src out)
      { res :=
          { udp :=
              { q.udp with
                host := { q.udp.host with sent := q.udp.host.sent + 1 }
                sending := (pre ++ post).map (fun e => e.2.taken) }
            pending := (pre ++ post).map Prod.snd }
        live := some lvNew } := by
    refine ⟨rfl, rec.agrees, hAfterAgrees, rfl, pre.map Prod.snd, ps, post.map Prod.snd,
      hPending, ?_, hNotEnded, hNotFailed, hAllow, by simp [List.map_append], ?_⟩
    · exact Prod.ext rfl ent.reported
    · simp only [qCfg, List.map_append, List.map_map, Function.comp_def]
  have hNat := retained_ordinaryHeld_fit_outcomes mem hRows h hEnt hFam hChecked hFits
  refine ⟨pre, post, hTagged, hEarlier, fun _ => pendingAtRow_drop_head hTagged hEarlier,
    hAllow, hStep, rfl, rfl, hNat.1, hNat.2.1, ?_, hNat.2.2.2.1, hNat.2.2.2.2, ?_⟩
  · intro outBuf hLen
    obtain ⟨sEmit, out', A, hEmit, hSameIp, hOutLen, hOcts, hCh, hSe⟩ := hNat.2.2.1 outBuf hLen
    refine ⟨sEmit, out', A, hEmit, hSameIp, hOutLen, hOcts, fun hNoOff => ?_, hCh, hSe⟩
    have hPayEq := accepted_payload_eq_computed hAcc hWire rfl rfl rfl ent.destination hSameIp hNoOff
    exact hOcts.trans hPayEq.symm
  · intro hCompat
    have hProj := retainedSend_projects_of_compatible ent.reported hNotEnded hAllow hCompat
    exact ⟨hProj, retainedUdpEvent_step_toConfigured hStep hProj⟩

/-- Convenience specialization of `retained_completion_still_local_send`
directly from `RetainedSendStatus.ordinaryHeldImplicitDrift`. -/
theorem retained_completion_implicit_drift_send
    (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem))
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lvNew : UdpLiveCfg}
    {before s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew)) before s0 q ups n tagged)
    (h : RetainedSelectedHead mem cOld (cfgWithLive c₀ (some lvNew)) s0 s n at_ now sock m' rest met pay ps)
    (hHead : (pendingAtRow at_ tagged).head? = some ps)
    (hNotFailed : ps.resolution.isFailed = false)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
    (hFam : same_family m'.local m'.remote = ok true)
    (hNz : (toAddress m'.local).zero = false)
    (_hImplicit : ps.request.source = none)
    (hMem : toAddress m'.local ∈ hostAddressesOf (cfgWithLive c₀ (some lvNew)))
    (_hDrift : (sendFactsOf (cfgWithLive c₀ (some lvNew)) [] [] ps.request).chosenSource ≠
      some (toAddress m'.local))
    (hChecked : CheckedSource (cfgWithLive c₀ (some lvNew)) m' .Held)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true)
    {fAccept : Udp.Host.SendFacts} {out : Udp.Host.IpSend}
    (hAcc : Udp.Host.SendAllowed fAccept ps.request (.sent out (some (toAddress m'.local))))
    (hWire : SameWireSendFacts fAccept
      (sendFactsOf (cfgWithLive c₀ (some lvNew)) q.udp.host.ports q.udp.host.bootstrap ps.request)) :
    let cNew := cfgWithLive c₀ (some lvNew)
    let src := toAddress m'.local
    let fNow := sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request
    let qCfg : RunWithConfig := { res := q, live := some lvNew }
    ∃ pre post,
      tagged = pre ++ (at_, ps) :: post ∧
      pendingAtRow at_ pre = [] ∧
      (∀ j, pendingAtRow j (pre ++ post) =
        if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged) ∧
      let qAfter : RunWithConfig :=
        { res :=
            { udp :=
                { q.udp with
                  host := { q.udp.host with sent := q.udp.host.sent + 1 }
                  sending := (pre ++ post).map (fun e => e.2.taken) }
              pending := (pre ++ post).map Prod.snd }
          live := some lvNew }
      RetainedSendAllowed fNow ps.taken (.sent out (some src)) ∧
      RetainedUdpEvent.step facts₀ c₀ qCfg (.retainedSend fNow ps.request src out) qAfter ∧
      udpPull mem s0 now = ok (.Nothing, s) ∧
      (∃ hd, udpPrepare mem s0 now = ok (some hd, { s with chosen := at_ }) ∧
        hd.requested.source = m'.local ∧ hd.requested.destination = m'.remote) := by
  obtain ⟨pre, post, hTag, hEar, hDrop, hAllow, hStep, _, _, hPull, ⟨hd, hPrep, _, _, hSrc, hDst, _⟩, _⟩ :=
    retained_completion_still_local_send mem hRows rec h hHead hNotFailed
      hEnt hFam hNz hMem hChecked hFits hAcc hWire
  exact ⟨pre, post, hTag, hEar, hDrop, hAllow, hStep, hPull, ⟨hd, hPrep, hSrc, hDst⟩⟩

/-- **Completion Rule 2 (fitting send whose committed ordinary source was withdrawn):**
Over `RetainedCheckSourcesReceipt` and `RetainedSelectedHead` (`ordinaryLost`,
`fits = true`, covering BOTH implicit and explicit `ps.request.source`), tied
to the same FIFO occurrence `(at_, ps)`:
1. Semantic rule emits `SourceNotLocal` via `RetainedSendAllowed` and
   `RetainedUdpEvent.retainedRefuse`, preserving every other socket's FIFO queue;
2. Never transmits from the withdrawn address (or any reselected address) in
   `RetainedSendAllowed`, `RetainedUdpEvent.step`, or native `udpPrepare`;
3. Proves the native `udpPull` dequeue and recheck with the precise refusal.
   The withdrawal tag gives `SourceNotLocal` and its `udpPullReading.up` alignment;
4. Explicit-source sends project directly to existing `Ev.failSend .sourceNotLocal`. -/
theorem retained_completion_withdrawn_source
    (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lvNew : UdpLiveCfg}
    {before s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew)) before s0 q ups n tagged)
    (h : RetainedSelectedHead mem cOld (cfgWithLive c₀ (some lvNew)) s0 s n at_ now sock m' rest met pay ps)
    (hHead : (pendingAtRow at_ tagged).head? = some ps)
    (hNotFailed : ps.resolution.isFailed = false)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df)
    (hTag : o.check = .Unchecked ∨ o.check = .Withdrawn)
    (hNz : (toAddress m'.local).zero = false)
    (hAbsent : toAddress m'.local ∉ hostAddressesOf (cfgWithLive c₀ (some lvNew)))
    (hCheck : UdpEffect.checkOf (cfgWithLive c₀ (some lvNew)).s4 (cfgWithLive c₀ (some lvNew)).s6
      (cfgWithLive c₀ (some lvNew)).addrs m'.local = .Unchecked)
    (hSrcOk : source_ok m'.local m'.remote (cfgWithLive c₀ (some lvNew)).s4
      (cfgWithLive c₀ (some lvNew)).s6 = ok false)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) :
    let cNew := cfgWithLive c₀ (some lvNew)
    let src := toAddress m'.local
    let fNow := sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request
    let qCfg : RunWithConfig := { res := q, live := some lvNew }
    ∃ pre post,
      tagged = pre ++ (at_, ps) :: post ∧
      pendingAtRow at_ pre = [] ∧
      (∀ j, pendingAtRow j (pre ++ post) =
        if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged) ∧
      let qAfter : RunWithConfig :=
        { res :=
            { udp := { q.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
              pending := (pre ++ post).map Prod.snd }
          live := some lvNew }
      RetainedSendAllowed fNow ps.taken (.refused .sourceNotLocal) ∧
      RetainedUdpEvent.step facts₀ c₀ qCfg
        (.retainedRefuse fNow ps.request (some src) false .sourceNotLocal) qAfter ∧
      (retainedUdpForm facts₀ c₀).up
        (.retainedRefuse fNow ps.request (some src) false .sourceNotLocal) =
        [.inl (.result (.send (.refused .sourceNotLocal)))] ∧
      (retainedUdpForm facts₀ c₀).down
        (.retainedRefuse fNow ps.request (some src) false .sourceNotLocal) = [] ∧
      (∀ out rep, ¬ RetainedSendAllowed fNow ps.taken (.sent out rep)) ∧
      (∀ out q', ¬ RetainedUdpEvent.step facts₀ c₀ qCfg (.retainedSend fNow ps.request src out) q') ∧
      ¬ RetainedSendAllowed fNow ps.taken (.refused .doesNotFit) ∧
      udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
      (∃ sPull sPop t',
        udpPull mem s0 now = ok (answerOf false (withdrawnOf m'.entry), sPull) ∧
        Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧
        sPull = { sPop with rows := t' }) ∧
      (o.check = .Withdrawn →
        udpPullReading.up (.answer (.inr (answerOf false (withdrawnOf m'.entry))))
          (.inl (.result (.send (.refused .sourceNotLocal))))) ∧
      (ps.request.source = some src →
        RetainedEventProjects (.retainedRefuse fNow ps.request (some src) false .sourceNotLocal) ∧
        UdpConfiguredEvent.step facts₀ c₀ qCfg
          (.pull (.base (.ordinary (.failSend fNow ps.request (some src) .sourceNotLocal)))) qAfter) := by
  intro cNew src fNow qCfg
  obtain ⟨_, ent⟩ := h.entry
  have hNotEnded : ps.taken.ended = false := by
    rcases hTag with hUnchecked | hWithdrawn
    · rw [ent.ended, revokedEntry, hEnt, hUnchecked]
    · rw [ent.ended, revokedEntry, hEnt, hWithdrawn]
  have hLost : src ∉ fNow.hostAddresses := hAbsent
  have hAllow : RetainedSendAllowed fNow ps.taken (.refused .sourceNotLocal) :=
    retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal (t := ps.taken) ent.reported hNz hLost
  have hModelFits : Udp.Host.SendFits fNow ps.request :=
    (retained_selectedHead_fits_rfc h q.udp.host.ports q.udp.host.bootstrap).mp hFits
  obtain ⟨pre, post, hTagged, hEarlier, _⟩ := pendingAtRow_head_position hHead
  have hPending : q.pending = pre.map Prod.snd ++ ps :: post.map Prod.snd := by
    rw [← rec.queueMap, hTagged, List.map_append, List.map_cons]
  have hAfterAgrees :
      ({ udp := { q.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
         pending := (pre ++ post).map Prod.snd } : Udp.Host.RunWithResolution).agrees := by
    simp only [Udp.Host.RunWithResolution.agrees, List.map_map, Function.comp_def]
  have hStep : RetainedUdpEvent.step facts₀ c₀ qCfg
      (.retainedRefuse fNow ps.request (some src) false .sourceNotLocal)
      { res :=
          { udp := { q.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
            pending := (pre ++ post).map Prod.snd }
        live := some lvNew } := by
    refine ⟨rfl, rec.agrees, hAfterAgrees, rfl, pre.map Prod.snd, ps, post.map Prod.snd,
      hPending, Prod.ext rfl ent.reported, hNotEnded, hNotFailed, hAllow,
      by simp [List.map_append], ?_⟩
    simp only [qCfg, List.map_append, List.map_map, Function.comp_def]
  obtain ⟨hPrepNone, sPull, hPull, sPop, t', hDrop, hRecheck, hPullEq⟩ :=
    retained_unavailable_named_outcomes mem hM hRows h hEnt hTag hNz hCheck hSrcOk hFits
  refine ⟨pre, post, hTagged, hEarlier, fun _ => pendingAtRow_drop_head hTagged hEarlier,
    hAllow, hStep, rfl, rfl,
    retainedSendAllowed_never_sends_withdrawn_any ent.reported hNz hLost,
    fun out q' => retainedUdpEvent_step_forbids_withdrawn_send hNz hLost,
    retainedSendAllowed_forbids_doesNotFit_when_fits hModelFits,
    hPrepNone, ⟨sPull, sPop, t', by simpa using hPull, hDrop, hRecheck, hPullEq⟩,
    (fun hWithdrawn => by simpa [hEnt, hWithdrawn, withdrawnOf, answerOf] using
      udpPullReading_up_sourceNotLocal), fun hExp => ?_⟩
  have hProj : RetainedEventProjects (.retainedRefuse fNow ps.request (some src) false .sourceNotLocal) := by
    have hp := retainedRefuse_explicit_projects ent.reported hExp hAllow
    rw [hNotEnded] at hp; exact hp
  exact ⟨hProj, retainedUdpEvent_step_toConfigured hStep hProj⟩

/-- **Completion Rule 3 (true size failure across all five statuses):**
Whenever `fits_family = ok false`, regardless of `RetainedSendStatus`, proves
that refusal remains `DoesNotFit` in `RetainedSendAllowed`, `retainedUdpForm`,
projected `udpConfiguredForm`, and current native `udpPull`, tied to the same
FIFO occurrence `(at_, ps)`. -/
theorem retained_completion_size_failure
    (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lvNew : UdpLiveCfg}
    {before s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew)) before s0 q ups n tagged)
    (h : RetainedSelectedHead mem cOld (cfgWithLive c₀ (some lvNew)) s0 s n at_ now sock m' rest met pay ps)
    (hHead : (pendingAtRow at_ tagged).head? = some ps)
    (hNotFailed : ps.resolution.isFailed = false)
    (hUnfit : fits_family m'.remote m'.len s.size4_max s.size6_max = ok false) :
    let cNew := cfgWithLive c₀ (some lvNew)
    let fNow := sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request
    let qCfg : RunWithConfig := { res := q, live := some lvNew }
    ∃ pre post,
      tagged = pre ++ (at_, ps) :: post ∧
      pendingAtRow at_ pre = [] ∧
      (∀ j, pendingAtRow j (pre ++ post) =
        if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged) ∧
      let qAfter : RunWithConfig :=
        { res :=
            { udp := { q.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
              pending := (pre ++ post).map Prod.snd }
          live := some lvNew }
      RetainedSendAllowed fNow ps.taken (.refused .doesNotFit) ∧
      RetainedUdpEvent.step facts₀ c₀ qCfg
        (.retainedRefuse fNow ps.request ps.taken.source ps.taken.ended .doesNotFit) qAfter ∧
      RetainedEventProjects
        (.retainedRefuse fNow ps.request ps.taken.source ps.taken.ended .doesNotFit) ∧
      UdpConfiguredEvent.step facts₀ c₀ qCfg
        (.pull (.base (.ordinary (refuseEv fNow ps.request ps.taken.source ps.taken.ended .doesNotFit)))) qAfter ∧
      udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
      (∃ sPull sPop t',
        udpPull mem s0 now = ok (.Up (.Sent (.Refused .DoesNotFit)), sPull) ∧
        Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧
        sPull = { sPop with rows := t' }) ∧
      udpPullReading.up (.answer (.inr (.Up (.Sent (.Refused .DoesNotFit)))))
        (.inl (.result (.send (.refused .doesNotFit)))) := by
  intro cNew fNow qCfg
  obtain ⟨_, ent⟩ := h.entry
  have hModelUnfit : ¬ Udp.Host.SendFits fNow ps.request := by
    intro hFit
    have hNatFit := (retained_selectedHead_fits_rfc h q.udp.host.ports q.udp.host.bootstrap).mpr hFit
    rw [hUnfit] at hNatFit; cases Library.ok_inj hNatFit
  have hRefExisting : Udp.Host.RefusalAllowed (heldFacts fNow ps.taken.ended) ps.request .doesNotFit :=
    (current_rfc_replay_unfit_doesNotFit (t := ps.taken) hModelUnfit).1
  have hAllow : RetainedSendAllowed fNow ps.taken (.refused .doesNotFit) :=
    ((retainedSendAllowed_agrees_with_existing_on_compatible (fNow := fNow) ent.reported).1).mpr hRefExisting
  obtain ⟨pre, post, hTagged, hEarlier, _⟩ := pendingAtRow_head_position hHead
  have hPending : q.pending = pre.map Prod.snd ++ ps :: post.map Prod.snd := by
    rw [← rec.queueMap, hTagged, List.map_append, List.map_cons]
  have hSending : q.udp.sending = pre.map (fun e => e.2.taken) ++
      ps.taken :: post.map (fun e => e.2.taken) := by
    rw [← rec.agrees, hPending]; simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def]
  have hAfterAgrees :
      ({ udp := { q.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
         pending := (pre ++ post).map Prod.snd } : Udp.Host.RunWithResolution).agrees := by
    simp only [Udp.Host.RunWithResolution.agrees, List.map_map, Function.comp_def]
  have hStep : RetainedUdpEvent.step facts₀ c₀ qCfg
      (.retainedRefuse fNow ps.request ps.taken.source ps.taken.ended .doesNotFit)
      { res :=
          { udp := { q.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
            pending := (pre ++ post).map Prod.snd }
        live := some lvNew } := by
    refine ⟨rfl, rec.agrees, hAfterAgrees, rfl, pre.map Prod.snd, ps, post.map Prod.snd,
      hPending, rfl, rfl, hNotFailed, hAllow, by simp [List.map_append], ?_⟩
    simp only [qCfg, List.map_append, List.map_map, Function.comp_def]
  have hProj : RetainedEventProjects
      (.retainedRefuse fNow ps.request ps.taken.source ps.taken.ended .doesNotFit) := hRefExisting
  have hCfgStep := retainedUdpEvent_step_toConfigured hStep hProj
  obtain ⟨⟨hPrepNone, sPull, hPull, sPop, t', hDrop, hRecheck, hPullEq⟩, _⟩ :=
    retained_selectedHead_unfit_refusal_replay h hM hRows hUnfit hSending
  exact ⟨pre, post, hTagged, hEarlier, fun _ => pendingAtRow_drop_head hTagged hEarlier,
    hAllow, hStep, hProj, hCfgStep, hPrepNone,
    ⟨sPull, sPop, t', hPull, hDrop, hRecheck, hPullEq⟩, udpPullReading_up_doesNotFit⟩

/-- **Unified Refresh-Then-Selected-Head Completion Theorem:**
Starts directly from `RetainedRefreshPreservation` (`s'.send_error = none`),
selects the native head at `now` via `retainedCheckSourcesReceipt_select_head_position`,
and ties the exact refreshed FIFO occurrence `(at_, ps)` to:
- either no sendable head (all rows empty or deferred at `now`),
- or `RetainedSelectedHead` + `fits_family` + the exact completion witness for
  fitting still-local ordinary sends (using the supplied historical accepted
  packet), fitting withdrawn ordinary sends (`SourceNotLocal` + non-transmission
  + current native `DoesNotFit` receipt), true size failure (`DoesNotFit`), or
  the existing bootstrap completion outcomes. -/
theorem retained_refresh_select_and_complete
    (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lvNew : UdpLiveCfg}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (pres : RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew s s' l h q n tagged)
    (hErr : s'.send_error = none) (now : U64) :
    ∃ (s1 : UdpState) (r : Option Usize),
      (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'
          ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now
          ok (u2, at1)) = ok (s1, r) ∧
      match r with
      | none =>
          ∀ i sock, i.val < n.val → (uRowsCont mem).row s1.rows i = ok (some sock) →
            sock.tx.len = 0#usize ∨
              (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
      | some at_ =>
          ∃ sock m' rest met pay ps pre post fits,
            RetainedSelectedHead mem cOld (cfgWithLive c₀ (some lvNew)) s' s1 n at_ now sock m' rest met pay ps ∧
            (pendingAtRow at_ tagged).head? = some ps ∧
            tagged = pre ++ (at_, ps) :: post ∧
            pendingAtRow at_ pre = [] ∧
            fits_family m'.remote m'.len s1.size4_max s1.size6_max = ok fits ∧
            (fits = false → ps.resolution.isFailed = false →
              let fNow := sendFactsOf (cfgWithLive c₀ (some lvNew)) q.res.udp.host.ports q.res.udp.host.bootstrap ps.request
              let qAfter : RunWithConfig :=
                { res :=
                    { udp := { q.res.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
                      pending := (pre ++ post).map Prod.snd }
                  live := some lvNew }
              RetainedSendAllowed fNow ps.taken (.refused .doesNotFit) ∧
              RetainedUdpEvent.step facts₀ c₀ { res := q.res, live := some lvNew }
                (.retainedRefuse fNow ps.request ps.taken.source ps.taken.ended .doesNotFit) qAfter ∧
              udpPrepare mem s' now = ok (none, { s1 with chosen := core.num.Usize.MAX }) ∧
              ∃ sPull, udpPull mem s' now = ok (.Up (.Sent (.Refused .DoesNotFit)), sPull)) ∧
            (fits = true → ps.resolution.isFailed = false →
              toAddress m'.local ∉ hostAddressesOf (cfgWithLive c₀ (some lvNew)) →
              (toAddress m'.local).zero = false →
              let fNow := sendFactsOf (cfgWithLive c₀ (some lvNew)) q.res.udp.host.ports q.res.udp.host.bootstrap ps.request
              let qAfter : RunWithConfig :=
                { res :=
                    { udp := { q.res.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
                      pending := (pre ++ post).map Prod.snd }
                  live := some lvNew }
              RetainedSendAllowed fNow ps.taken (.refused .sourceNotLocal) ∧
              RetainedUdpEvent.step facts₀ c₀ { res := q.res, live := some lvNew }
                (.retainedRefuse fNow ps.request (some (toAddress m'.local)) false .sourceNotLocal) qAfter ∧
              (∀ out rep, ¬ RetainedSendAllowed fNow ps.taken (.sent out rep)) ∧
              udpPrepare mem s' now = ok (none, { s1 with chosen := core.num.Usize.MAX }) ∧
              (∃ sPull, udpPull mem s' now = ok (answerOf false (withdrawnOf m'.entry), sPull)) ∧
              (withdrawnOf m'.entry = true →
                udpPullReading.up (.answer (.inr (answerOf false (withdrawnOf m'.entry))))
                  (.inl (.result (.send (.refused .sourceNotLocal)))))) ∧
            (fits = true → ps.resolution.isFailed = false →
              toAddress m'.local ∈ hostAddressesOf (cfgWithLive c₀ (some lvNew)) →
              (toAddress m'.local).zero = false →
              ∀ {fAccept : Udp.Host.SendFacts} {out : Udp.Host.IpSend},
                Udp.Host.SendAllowed fAccept ps.request (.sent out (some (toAddress m'.local))) →
                SameWireSendFacts fAccept
                  (sendFactsOf (cfgWithLive c₀ (some lvNew)) q.res.udp.host.ports q.res.udp.host.bootstrap ps.request) →
                let fNow := sendFactsOf (cfgWithLive c₀ (some lvNew)) q.res.udp.host.ports q.res.udp.host.bootstrap ps.request
                let qAfter : RunWithConfig :=
                  { res :=
                      { udp :=
                          { q.res.udp with
                            host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
                            sending := (pre ++ post).map (fun e => e.2.taken) }
                        pending := (pre ++ post).map Prod.snd }
                    live := some lvNew }
                RetainedSendAllowed fNow ps.taken (.sent out (some (toAddress m'.local))) ∧
                RetainedUdpEvent.step facts₀ c₀ { res := q.res, live := some lvNew }
                  (.retainedSend fNow ps.request (toAddress m'.local) out) qAfter ∧
                udpPull mem s' now = ok (.Nothing, s1) ∧
                ∃ hd, udpPrepare mem s' now = ok (some hd, { s1 with chosen := at_ }) ∧
                  hd.requested.source = m'.local ∧ hd.requested.destination = m'.remote) := by
  obtain ⟨s1, r, hSel, hRes⟩ :=
    retainedCheckSourcesReceipt_select_head_position mem hRows pres.receipt hErr now
  refine ⟨s1, r, hSel, ?_⟩
  cases r with
  | none => exact hRes
  | some at_ =>
    obtain ⟨sock, m', rest, met, pay, ps, hHead, hFirst, pre, post, hTag, hEar, _⟩ := hRes
    obtain ⟨fits, hFits, _⟩ := fits_family_ok m'.remote m'.len s1.size4_max s1.size6_max
    refine ⟨sock, m', rest, met, pay, ps, pre, post, fits, hHead, hFirst, hTag, hEar, hFits, ?_, ?_, ?_⟩
    · intro hF hNotFail
      subst hF
      obtain ⟨pre', post', hTag', hEar', _, hAllow, hStep, _, _, hPrep, ⟨sPull, _, _, hPull, _⟩, _⟩ :=
        retained_completion_size_failure mem hM hRows pres.receipt hHead hFirst hNotFail hFits
      rcases split_tagged_unique (hTag'.symm.trans hTag) hEar hEar' with ⟨rfl, rfl⟩
      exact ⟨hAllow, hStep, hPrep, sPull, hPull⟩
    · intro hT hNotFail hAbs hNz
      subst hT
      obtain ⟨_, ent⟩ := hHead.entry
      rcases ent.status with
        ⟨_, _, hB, _⟩ | ⟨_, _, hR, _⟩ | ⟨_, _, _, _, hMem, _, _, _⟩ |
        ⟨_, _, _, _, _, _, hMem, _, _, _, _⟩ | ⟨o, hEnt, _, _, _, hChk, hSrcOk, _⟩
      · rw [hB.zero] at hNz; cases hNz
      · rw [hR.boot.zero] at hNz; cases hNz
      · exact (hAbs hMem).elim
      · exact (hAbs hMem).elim
      · obtain ⟨pre', post', hTag', hEar', _, hAllow, hStep, _, _, hNoSend, _, _, hPrep, ⟨sPull, _, _, hPull, _⟩, hRead, _⟩ :=
          retained_completion_withdrawn_source mem hM hRows pres.receipt hHead hFirst hNotFail
            hEnt hChk.2 hNz hAbs hChk.1 hSrcOk hFits
        rcases split_tagged_unique (hTag'.symm.trans hTag) hEar hEar' with ⟨rfl, rfl⟩
        refine ⟨hAllow, hStep, hNoSend, hPrep, ⟨sPull, hPull⟩, fun hWithdrawal => ?_⟩
        rcases hChk.2 with hUnchecked | hWithdrawn
        · simp [hEnt, hUnchecked, withdrawnOf] at hWithdrawal
        · exact hRead hWithdrawn
    · intro hT hNotFail hMem hNz fAccept out hAcc hWire
      subst hT
      obtain ⟨_, ent⟩ := hHead.entry
      have hHeld : ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df ∧
          same_family m'.local m'.remote = ok true ∧
          CheckedSource (cfgWithLive c₀ (some lvNew)) m' .Held := by
        rcases ent.status with
          ⟨_, _, hB, _⟩ | ⟨_, _, hR, _⟩ | ⟨o, hEnt, _, hFam, _, hChk, _, _⟩ |
          ⟨o, hEnt, _, hFam, _, _, _, _, hChk, _, _⟩ | ⟨_, _, _, _, hAbs, _, _, _⟩
        · rw [hB.zero] at hNz; cases hNz
        · rw [hR.boot.zero] at hNz; cases hNz
        · exact ⟨o, hEnt, hFam, hChk⟩
        · exact ⟨o, hEnt, hFam, hChk⟩
        · exact (hAbs hMem).elim
      obtain ⟨o, hEnt, hFam, hChk⟩ := hHeld
      obtain ⟨pre', post', hTag', hEar', _, hAllow, hStep, _, _, hPull, ⟨hd, hPrep, _, _, hSrc, hDst, _⟩, _⟩ :=
        retained_completion_still_local_send mem hRows pres.receipt hHead hFirst hNotFail
          hEnt hFam hNz hMem hChk hFits hAcc hWire
      rcases split_tagged_unique (hTag'.symm.trans hTag) hEar hEar' with ⟨rfl, rfl⟩
      exact ⟨hAllow, hStep, hPull, hd, hPrep, hSrc, hDst⟩

end CompletionRules

#print axioms udpPullReading_up_sourceNotLocal
#print axioms udpPullReading_up_doesNotFit
#print axioms retained_completion_still_local_send
#print axioms retained_completion_implicit_drift_send
#print axioms retained_completion_withdrawn_source
#print axioms retained_completion_size_failure
#print axioms retained_refresh_select_and_complete

end StackGlue.Poll
