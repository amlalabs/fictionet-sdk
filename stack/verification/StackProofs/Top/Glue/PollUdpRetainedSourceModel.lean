import StackProofs.Top.Glue.PollUdpConfiguredSyncSpec
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Lemmas.Rfc.Sources

/-! Historical accepted-source classification, current-RFC continuation replay,
exact incompatibility boundaries, and an explicitly separated additive
proposed permission (`RetainedSendAllowed`) for queued UDP sends whose source
configuration changes between acceptance and a later native poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section HistoricalClassification

/-- Origin of a previously accepted queued UDP send: IPv4 acquiring-mode
bootstrap from `0.0.0.0`, or an ordinary host-source send. -/
inductive AcceptedSourceOrigin where | bootstrap | ordinary
  deriving DecidableEq

/-- Proof-level witness for a queued send `t = ⟨req, some src, ended⟩` accepted
under historical `SendFacts` `fAccept`, preserving its original request,
reported source, acceptance-time packet, and explicit bootstrap-vs-ordinary
origin. -/
structure AcceptedSendWitness (fAccept : Udp.Host.SendFacts)
    (t : Udp.Host.Taken) (src : Udp.Host.Address) : Prop where
  reported : t.source = some src
  accepted : ∃ o, Udp.Host.SendAllowed fAccept t.req (.sent o (some src))
  noOptions : t.req.options = [] ∧ t.req.receiverLimit = none
  originSpec :
    (t.req.source = some src ∧ src.isV4 = true ∧ src.zero = true ∧
      t.req.destination.limitedBroadcast = true) ∨
    (src.zero = false ∧ src.groupAddress = false ∧ t.ended = false)

/-- Construct `AcceptedSendWitness` from acceptance-time `SendAllowed`. -/
theorem AcceptedSendWitness.of_sendAllowed {fAccept : Udp.Host.SendFacts}
    {t : Udp.Host.Taken} {src : Udp.Host.Address} {o : Udp.Host.IpSend}
    (hRep : t.source = some src)
    (hAcc : Udp.Host.SendAllowed fAccept t.req (.sent o (some src)))
    (hNoOpt : t.req.options = [] ∧ t.req.receiverLimit = none)
    (hOrdinaryNotEnded : src.zero = false → t.ended = false)
    (hBootExplicit : src.isV4 = true → src.zero = true → t.req.source = some src) :
    AcceptedSendWitness fAccept t src := by
  have hAccCopy := hAcc
  obtain ⟨s, _, _, _, _, _, _, _, _, _, hRepEq, hSrcOk, _, _, _⟩ := hAccCopy
  obtain rfl : src = s := hRepEq src rfl
  rcases hSrcOk with ⟨_, hGrp, hZero⟩ | hInit
  · exact ⟨hRep, ⟨o, hAcc⟩, hNoOpt, Or.inr ⟨hZero, hGrp, hOrdinaryNotEnded hZero⟩⟩
  · simp only [Udp.Host.InitializationSend, Bool.and_eq_true] at hInit
    obtain ⟨⟨⟨_, hv4⟩, hz⟩, hlb⟩ := hInit
    exact ⟨hRep, ⟨o, hAcc⟩, hNoOpt, Or.inl ⟨hBootExplicit hv4 hz, hv4, hz, hlb⟩⟩

/-- Exhaustive five-way classification of a previously accepted send's source
status at a later native poll under live `SendFacts` `fNow`. -/
inductive CurrentSourceStatus (fNow : Udp.Host.SendFacts)
    (t : Udp.Host.Taken) (src : Udp.Host.Address) : Prop where
  | bootstrapActive (hReq : t.req.source = some src) (hv4 : src.isV4 = true)
      (hZero : src.zero = true) (hLb : t.req.destination.limitedBroadcast = true)
      (hNotEnded : t.ended = false) (hBoot : fNow.bootstrap = true)
  | bootstrapRevoked (hReq : t.req.source = some src) (hv4 : src.isV4 = true)
      (hZero : src.zero = true) (hLb : t.req.destination.limitedBroadcast = true)
      (hRevoked : t.ended = true ∨ fNow.bootstrap = false)
  | ordinaryCurrent (hZero : src.zero = false) (hGrp : src.groupAddress = false)
      (hNotEnded : t.ended = false) (hHeld : src ∈ fNow.hostAddresses)
      (hMatches : Udp.Host.sendSource fNow t.req = some src)
  | ordinaryRetainedDrift (hZero : src.zero = false) (hGrp : src.groupAddress = false)
      (hNotEnded : t.ended = false) (hImplicit : t.req.source = none)
      (hHeld : src ∈ fNow.hostAddresses) (hDrift : fNow.chosenSource ≠ some src)
  | ordinaryLost (hZero : src.zero = false) (hGrp : src.groupAddress = false)
      (hNotEnded : t.ended = false) (hLost : src ∉ fNow.hostAddresses)

/-- Every accepted queued send falls into one of the five current-source statuses. -/
theorem classify_accepted_send {fAccept fNow : Udp.Host.SendFacts}
    {t : Udp.Host.Taken} {src : Udp.Host.Address} (w : AcceptedSendWitness fAccept t src) :
    CurrentSourceStatus fNow t src := by
  rcases w.originSpec with ⟨hReq, hv4, hZero, hLb⟩ | ⟨hZero, hGrp, hNotEnded⟩
  · cases hEnd : t.ended with
    | true => exact .bootstrapRevoked hReq hv4 hZero hLb (Or.inl hEnd)
    | false =>
      cases hBoot : fNow.bootstrap with
      | true => exact .bootstrapActive hReq hv4 hZero hLb hEnd hBoot
      | false => exact .bootstrapRevoked hReq hv4 hZero hLb (Or.inr hBoot)
  · by_cases hHeld : src ∈ fNow.hostAddresses
    · cases hReq : t.req.source with
      | some a =>
        obtain ⟨o, hAcc⟩ := w.accepted
        obtain ⟨s, _, _, _, _, _, _, _, _, hSrc, hRepEq, _, _, _, _⟩ := hAcc
        obtain rfl : src = s := hRepEq src rfl
        simp only [Udp.Host.sendSource, hReq, Option.some.injEq] at hSrc; subst hSrc
        exact .ordinaryCurrent hZero hGrp hNotEnded hHeld (by simp only [Udp.Host.sendSource, hReq])
      | none =>
        by_cases hCh : fNow.chosenSource = some src
        · exact .ordinaryCurrent hZero hGrp hNotEnded hHeld (by simp only [Udp.Host.sendSource, hReq, hCh])
        · exact .ordinaryRetainedDrift hZero hGrp hNotEnded hReq hHeld hCh
    · exact .ordinaryLost hZero hGrp hNotEnded hHeld

/-- Additive proof-level relation preserving the original accepted request,
reported source, acceptance witness, and explicit current source status without
reselecting the historical source or conflating bootstrap revocation with
ordinary source loss. -/
structure RetainedSendRel (fAccept fNow : Udp.Host.SendFacts)
    (t : Udp.Host.Taken) (src : Udp.Host.Address) : Prop where
  witness : AcceptedSendWitness fAccept t src
  status : CurrentSourceStatus fNow t src

theorem RetainedSendRel.of_witness {fAccept fNow : Udp.Host.SendFacts}
    {t : Udp.Host.Taken} {src : Udp.Host.Address} (w : AcceptedSendWitness fAccept t src) :
    RetainedSendRel fAccept fNow t src :=
  ⟨w, classify_accepted_send w⟩

/-- Bootstrap revocation (`heldFacts f true`) leaves `SourceOk` unchanged for
every nonzero ordinary address `src`. -/
theorem ended_does_not_change_ordinary_sourceOk (f : Udp.Host.SendFacts)
    (src dst : Udp.Host.Address) (hZero : src.zero = false) :
    Udp.Host.SourceOk (heldFacts f true) src dst ↔ Udp.Host.SourceOk f src dst := by
  simp only [Udp.Host.SourceOk, heldFacts, Udp.Host.InitializationSend, hZero,
    Bool.and_false, Bool.false_and]

/-- Bootstrap revocation (`heldFacts f true`) leaves `RefusalAllowed` unchanged
for any request whose explicit source (if present) is nonzero. -/
theorem ended_does_not_change_ordinary_refusal (f : Udp.Host.SendFacts)
    (req : Udp.Host.SendRequest) (hNonZero : ∀ a, req.source = some a → a.zero = false)
    (r : Udp.Host.SendRefusal) :
    Udp.Host.RefusalAllowed (heldFacts f true) req r ↔ Udp.Host.RefusalAllowed f req r := by
  cases r with
  | sourceNotLocal =>
    constructor
    · rintro ⟨a, ha, hNotOk⟩
      exact ⟨a, ha, fun hOk => hNotOk ((ended_does_not_change_ordinary_sourceOk f a req.destination (hNonZero a ha)).mpr hOk)⟩
    · rintro ⟨a, ha, hNotOk⟩
      exact ⟨a, ha, fun hOk => hNotOk ((ended_does_not_change_ordinary_sourceOk f a req.destination (hNonZero a ha)).mp hOk)⟩
  | doesNotFit | noSourceAddress | familyMismatch | portNotSenders | bufferFull | optionsUnsupported => rfl

/-- Native `Udp.awaits_source` is unconditionally `false` for every accepted
ordinary send (whose stored source `m.local` is nonzero). -/
theorem accepted_ordinary_never_awaits_source {UM U P Rows Addr : Type}
    (mem : memory.Memory UM U P Rows Addr) (s : Udp UM U P Rows Addr)
    (m : Meta) (hZero : (toAddress m.local).zero = false) :
    Udp.awaits_source mem s m = ok false := by
  unfold Udp.awaits_source
  cases hl : m.local with
  | V4 a =>
    have hNe : core.num.U32.from_be_bytes a ≠ 0#u32 := by
      intro hEq
      have h0 : (toAddress (.V4 a)).zero = true := by
        have hv : (core.num.U32.from_be_bytes a).val = 0 := by rw [hEq]; rfl
        rw [CodecMeaning.u32_from_be_bytes, beNat_zero_iff] at hv
        simpa [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets] using hv
      rw [hl] at hZero; rw [h0] at hZero; cases hZero
    cases hr : m.remote with
    | V4 r => obtain ⟨fb, hfb, _⟩ := fits_family_ok (.V4 r) m.len s.size4_max s.size6_max; simp [lift, hNe, hfb]
    | V6 r => obtain ⟨fb, hfb, _⟩ := fits_family_ok (.V6 r) m.len s.size4_max s.size6_max; simp [hfb]
  | V6 a =>
    have hNe : core.num.U128.from_be_bytes a ≠ 0#u128 := by
      intro hEq
      have h0 : (toAddress (.V6 a)).zero = true := by
        have hv : (core.num.U128.from_be_bytes a).val = 0 := by rw [hEq]; rfl
        rw [CodecMeaning.u128_from_be_bytes, beNat_zero_iff] at hv
        simpa [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets] using hv
      rw [hl] at hZero; rw [h0] at hZero; cases hZero
    cases hr : m.remote with
    | V4 r => obtain ⟨fb, hfb, _⟩ := fits_family_ok (.V4 r) m.len s.size4_max s.size6_max; simp [hfb]
    | V6 r => obtain ⟨fb, hfb, _⟩ := fits_family_ok (.V6 r) m.len s.size4_max s.size6_max; simp [lift, hNe, hfb]

end HistoricalClassification

section ExistingRfcContinuations

/-- Immutable wire-encoding fields shared between acceptance-time and live `SendFacts`. -/
structure SameWireSendFacts (fAccept fNow : Udp.Host.SendFacts) : Prop where
  route : fNow.route = fAccept.route
  routeSegmentsLeft : fNow.routeSegmentsLeft = fAccept.routeSegmentsLeft
  tunnelPorts : fNow.tunnelPorts = fAccept.tunnelPorts
  receiverTunnelPorts : fNow.receiverTunnelPorts = fAccept.receiverTunnelPorts

theorem sameWireSendFacts_of_sendFactsOf (c₁ c₂ : Cfg)
    (p₁ b₁ p₂ b₂ : List Udp.Host.ReceivePort) (req : Udp.Host.SendRequest) :
    SameWireSendFacts (sendFactsOf c₁ p₁ b₁ req) (sendFactsOf c₂ p₂ b₂ req) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Non-source readiness facts for a send under live `SendFacts` `fNow`:
size fit, port ownership, idle send queue, buffer capacity, and option limit. -/
structure SendFactReady (fNow : Udp.Host.SendFacts) (req : Udp.Host.SendRequest) : Prop where
  fits : Udp.Host.SendFits fNow req
  ownsPort : fNow.ownsSourcePort = true
  queueIdle : fNow.sendQueueBusy = false
  bufferFits : ∀ cap, fNow.sendBuffer = some cap → req.data.length ≤ cap
  optionsFit : ∀ m, fNow.maxOptions = some m → req.options.length ≤ m

theorem sendFactReady_of_sendFactsOf {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {req : Udp.Host.SendRequest}
    (hFits : Udp.Host.SendFits (sendFactsOf c ports boots req) req)
    (hBuf : req.data.length ≤ c.cap) (hNoOpt : req.options = []) :
    SendFactReady (sendFactsOf c ports boots req) req :=
  ⟨hFits, rfl, rfl,
    fun cap hcap => by simp only [sendFactsOf, Option.some.injEq] at hcap; omega,
    fun m hm => by simp only [sendFactsOf, Option.some.injEq] at hm; rw [hNoOpt]; simp⟩

private theorem sendAllowed_transfer_same_source {fAccept fNow : Udp.Host.SendFacts}
    {req req' : Udp.Host.SendRequest} {src : Udp.Host.Address} {o : Udp.Host.IpSend}
    (hWire : SameWireSendFacts fAccept fNow)
    (hAcc : Udp.Host.SendAllowed fAccept req (.sent o (some src)))
    (hSame : req'.destination = req.destination ∧ req'.srcPort = req.srcPort ∧
      req'.dstPort = req.dstPort ∧ req'.data = req.data ∧ req'.options = req.options ∧
      req'.ttl = req.ttl ∧ req'.tos = req.tos ∧ req'.dfMode = req.dfMode ∧
      req'.receiverLimit = req.receiverLimit ∧ req'.checksumOff = req.checksumOff ∧
      req'.requireChecksum = req.requireChecksum)
    (hInitEq : Udp.Host.InitializationSend fNow src req'.destination =
      Udp.Host.InitializationSend fAccept src req.destination)
    (hSrcNow : Udp.Host.sendSource fNow req' = some src)
    (hSrcOkNow : Udp.Host.SourceOk fNow src req'.destination)
    (hOwns : fNow.ownsSourcePort = true) (hFits : Udp.Host.SendFits fNow req') :
    Udp.Host.SendAllowed fNow req' (.sent o (some src)) := by
  obtain ⟨s, hAddr, hProto, hOpts, hHop, hTos, hDf, hInit, hRl, _, hRepEq, _, _, _, addrs, hIp, hEnc⟩ := hAcc
  obtain rfl : src = s := hRepEq src rfl
  obtain ⟨hDst, hSp, hDp, hDat, hOptEq, hTtl, hTosEq, hDfEq, hRlEq, hChkOff, hReqChk⟩ := hSame
  refine ⟨src, hDst ▸ hAddr, hProto, hOptEq ▸ hOpts, hTtl ▸ hHop, hTosEq ▸ hTos, hDfEq ▸ hDf,
    hInit.trans hInitEq.symm, hRlEq ▸ hRl, hSrcNow, fun a ha => (Option.some.inj ha).symm,
    hSrcOkNow, hOwns, hFits, addrs, hDst ▸ hIp, ?_⟩
  have hCtx : Udp.Host.sendCtx fNow req' addrs = Udp.Host.sendCtx fAccept req addrs := by
    simp only [Udp.Host.sendCtx, hChkOff, hWire.route, hWire.routeSegmentsLeft,
      hWire.tunnelPorts, hWire.receiverTunnelPorts, hReqChk]
  rw [hCtx, hSp, hDp, hDat]; exact hEnc

/-- Any `Ev.send` step in `Udp.Host.RunStep` composes directly with `Ev.takeError`
for IP-rejected `unsent` whenever `q.errors.length ≤ q.host.sent`. -/
theorem current_rfc_replay_unsent_of_send
    {fNow : Udp.Host.SendFacts} {q : Udp.Host.Run} {pre post : List Udp.Host.Taken}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {o : Udp.Host.IpSend}
    (reason : StackBoundary.SendRefusal) (hBound : q.errors.length ≤ q.host.sent)
    (hSend : Udp.Host.RunStep (Message := Msg) q (.send fNow req rep o)
      { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post }) :
    ∃ qMid, Udp.Host.RunStep (Message := Msg) q (.send fNow req rep o) qMid ∧
      Udp.Host.RunStep (Message := Msg) qMid (.takeError reason)
        { qMid with errors := qMid.errors ++ [reason] } :=
  ⟨_, hSend, Udp.Host.runStep_takeError_iff.mpr ⟨by dsimp only; omega, rfl, rfl, rfl, rfl⟩⟩

/-- Current RFC replay for an active bootstrap send (`bootstrapActive`) when
`SendFits` holds (`emit`, `unsent`, and `defer`). -/
theorem current_rfc_replay_bootstrapActive_send
    {fAccept fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (w : AcceptedSendWitness fAccept t src) (hWire : SameWireSendFacts fAccept fNow)
    (hReq : t.req.source = some src) (hv4 : src.isV4 = true)
    (hZero : src.zero = true) (hLb : t.req.destination.limitedBroadcast = true)
    (hNotEnded : t.ended = false) (hBoot : fNow.bootstrap = true)
    (hOwns : fNow.ownsSourcePort = true) (hFits : Udp.Host.SendFits fNow t.req) :
    ∃ o, Udp.Host.SendAllowed fNow t.req (.sent o (some src)) ∧
      ∀ (q : Udp.Host.Run) (pre post : List Udp.Host.Taken),
        q.sending = pre ++ t :: post →
        Udp.Host.RunStep (Message := Msg) q (.send fNow t.req (some src) o)
          { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post } := by
  obtain ⟨o, hAcc⟩ := w.accepted
  have hAccCopy := hAcc
  obtain ⟨s, _, _, _, _, _, _, _, _, _, hRepEq, hSrcOkAcc, _, _, _⟩ := hAccCopy
  obtain rfl : src = s := hRepEq src rfl
  have hInitAcc : Udp.Host.InitializationSend fAccept src t.req.destination = true := by
    rcases hSrcOkAcc with ⟨_, _, hz⟩ | hi
    · rw [hZero] at hz; cases hz
    · exact hi
  have hInitNow : Udp.Host.InitializationSend fNow src t.req.destination = true := by
    simp [Udp.Host.InitializationSend, hBoot, hv4, hZero, hLb]
  have hAllowed : Udp.Host.SendAllowed fNow t.req (.sent o (some src)) :=
    sendAllowed_transfer_same_source hWire hAcc
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (hInitNow.trans hInitAcc.symm) (by simp [Udp.Host.sendSource, hReq])
      (Or.inr hInitNow) hOwns hFits
  refine ⟨o, hAllowed, fun q pre post hSplit => ?_⟩
  have htEq : t = ⟨t.req, some src, false⟩ := by
    have hRep := w.reported; cases t; dsimp only at hRep hNotEnded; rw [hRep, hNotEnded]
  rw [htEq] at hSplit
  exact Udp.Host.runStep_send_iff.mpr ⟨⟨pre, post, hSplit, rfl⟩, ⟨hAllowed, rfl⟩, rfl, rfl⟩

/-- Current RFC replay for a revoked/ended bootstrap send (`bootstrapRevoked`):
fitting sends replay via `refuseEv ... .sourceNotLocal` (`failEnded` when
`t.ended = true`, `failSend` when `t.ended = false ∧ fNow.bootstrap = false`),
and non-fitting sends replay via `refuseEv ... .doesNotFit`. -/
theorem current_rfc_replay_bootstrapRevoked_refuse
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src) (hReq : t.req.source = some src)
    (hZero : src.zero = true) (hRevoked : t.ended = true ∨ fNow.bootstrap = false) :
    Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .sourceNotLocal ∧
    (∀ (q : Udp.Host.Run) (pre post : List Udp.Host.Taken), q.sending = pre ++ t :: post →
      Udp.Host.RunStep (Message := Msg) q (refuseEv fNow t.req (some src) t.ended .sourceNotLocal)
        { q with sending := pre ++ post }) ∧
    (¬ Udp.Host.SendFits fNow t.req →
      Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .doesNotFit ∧
      ∀ (q : Udp.Host.Run) (pre post : List Udp.Host.Taken), q.sending = pre ++ t :: post →
        Udp.Host.RunStep (Message := Msg) q (refuseEv fNow t.req (some src) t.ended .doesNotFit)
          { q with sending := pre ++ post }) := by
  have hBootOff : (heldFacts fNow t.ended).bootstrap = false := by
    rcases hRevoked with hE | hB
    · simp [heldFacts, hE]
    · cases hE : t.ended <;> simp [heldFacts, hB]
  have hRef : Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .sourceNotLocal := by
    refine ⟨src, hReq, ?_⟩
    rintro (⟨_, _, hz⟩ | hi)
    · rw [hZero] at hz; cases hz
    · simp [Udp.Host.InitializationSend, hBootOff] at hi
  have htEq : t = ⟨t.req, some src, t.ended⟩ := by cases t; dsimp only at hRep; rw [hRep]
  refine ⟨hRef, fun q pre post hSplit => ?_, fun hUnfit => ⟨?_, fun q pre post hSplit => ?_⟩⟩
  · rw [htEq] at hSplit; exact refuseEv_step hSplit hRef
  · cases t.ended <;> exact hUnfit
  · rw [htEq] at hSplit; exact refuseEv_step hSplit (by cases t.ended <;> exact hUnfit)

/-- Current RFC replay for an ordinary send whose historical source is still
held and matches `sendSource fNow t.req` (`ordinaryCurrent`). -/
theorem current_rfc_replay_ordinaryCurrent_send
    {fAccept fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (w : AcceptedSendWitness fAccept t src) (hWire : SameWireSendFacts fAccept fNow)
    (hZero : src.zero = false) (hGrp : src.groupAddress = false)
    (hNotEnded : t.ended = false) (hHeld : src ∈ fNow.hostAddresses)
    (hMatches : Udp.Host.sendSource fNow t.req = some src)
    (hOwns : fNow.ownsSourcePort = true) (hFits : Udp.Host.SendFits fNow t.req) :
    ∃ o, Udp.Host.SendAllowed fNow t.req (.sent o (some src)) ∧
      ∀ (q : Udp.Host.Run) (pre post : List Udp.Host.Taken),
        q.sending = pre ++ t :: post →
        Udp.Host.RunStep (Message := Msg) q (.send fNow t.req (some src) o)
          { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post } := by
  obtain ⟨o, hAcc⟩ := w.accepted
  have hInitEq : Udp.Host.InitializationSend fNow src t.req.destination =
      Udp.Host.InitializationSend fAccept src t.req.destination := by
    simp [Udp.Host.InitializationSend, hZero]
  have hAllowed : Udp.Host.SendAllowed fNow t.req (.sent o (some src)) :=
    sendAllowed_transfer_same_source hWire hAcc
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hInitEq hMatches (Or.inl ⟨hHeld, hGrp, hZero⟩) hOwns hFits
  refine ⟨o, hAllowed, fun q pre post hSplit => ?_⟩
  have htEq : t = ⟨t.req, some src, false⟩ := by
    have hRep := w.reported; cases t; dsimp only at hRep hNotEnded; rw [hRep, hNotEnded]
  rw [htEq] at hSplit
  exact Udp.Host.runStep_send_iff.mpr ⟨⟨pre, post, hSplit, rfl⟩, ⟨hAllowed, rfl⟩, rfl, rfl⟩

/-- Across every source status, a genuine size failure `¬ SendFits fNow t.req`
replays as `.doesNotFit` in current `RfcFormUdp` without inferring size failure
from loss of source ownership. -/
theorem current_rfc_replay_unfit_doesNotFit {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken}
    (hUnfit : ¬ Udp.Host.SendFits fNow t.req) :
    Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .doesNotFit ∧
    ∀ (q : Udp.Host.Run) (pre post : List Udp.Host.Taken), q.sending = pre ++ t :: post →
      Udp.Host.RunStep (Message := Msg) q (refuseEv fNow t.req t.source t.ended .doesNotFit)
        { q with sending := pre ++ post } := by
  have hRef : Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .doesNotFit := by
    cases t.ended <;> exact hUnfit
  exact ⟨hRef, fun q pre post hSplit => refuseEv_step hSplit hRef⟩

/-- For an explicit-source ordinary send whose source was removed, current
`RfcFormUdp` already authorizes `.sourceNotLocal` (so updating native
`Udp::unsendable`'s refusal tag alone closes this sub-case). -/
theorem current_rfc_ordinaryLost_explicit_sourceNotLocal
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hReq : t.req.source = some src) (hZero : src.zero = false)
    (hLost : src ∉ fNow.hostAddresses) :
    Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .sourceNotLocal ∧
    ∀ (q : Udp.Host.Run) (pre post : List Udp.Host.Taken), q.sending = pre ++ t :: post →
      Udp.Host.RunStep (Message := Msg) q (refuseEv fNow t.req t.source t.ended .sourceNotLocal)
        { q with sending := pre ++ post } := by
  have hRef : Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .sourceNotLocal := by
    refine ⟨src, hReq, ?_⟩
    rintro (⟨hMem, _, _⟩ | hInit)
    · cases hE : t.ended <;> simp only [hE, heldFacts] at hMem <;> exact hLost hMem
    · simp [Udp.Host.InitializationSend, hZero] at hInit
  exact ⟨hRef, fun q pre post hSplit => refuseEv_step hSplit hRef⟩

/-- For an implicit-source ordinary send when no default address of that family
exists (`fNow.chosenSource = none`), current `RfcFormUdp` authorizes
`.noSourceAddress` (not `.sourceNotLocal` or `.doesNotFit`). -/
theorem current_rfc_ordinaryLost_implicit_noSourceAddress
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken}
    (hImplicit : t.req.source = none) (hNoDefault : fNow.chosenSource = none) :
    Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .noSourceAddress := by
  cases t.ended <;> exact ⟨hImplicit, hNoDefault⟩

/-- `QueueSourcesCompatible` characterizes precisely the queue subset whose
entries are in `bootstrapActive`, `bootstrapRevoked`, or `ordinaryCurrent`. -/
theorem queueSourcesCompatible_of_compatible_statuses {c' : Cfg} {q : Udp.Host.Run}
    (hAll : ∀ t ∈ q.sending, ∃ src, t.source = some src ∧
      ((t.req.source = some src ∧ src.isV4 = true ∧ src.zero = true) ∨
       (src ∈ hostAddressesOf c' ∧ Udp.Host.sendSource (sendFactsOf c' [] [] t.req) t.req = some src))) :
    QueueSourcesCompatible c' q :=
  hAll

end ExistingRfcContinuations

section ExistingRfcBoundaries

/-- Abstract native outcome receipt at a later poll (clean seam with native
`prepare`/`pull`/`emit`/`unsent`/`deferred` proofs). -/
inductive NativeObservedOutcome where
  | emitFrom (src : Udp.Host.Address)
  | unsentFrom (src : Udp.Host.Address) (why : Nr)
  | deferPrepared
  | refusePull (reason : Udp.Host.SendRefusal)

/-- A removed nonzero ordinary source is never `SourceOk` and never allowed to
be transmitted by `SendAllowed` under any request `req'`. -/
theorem removed_ordinary_source_forbids_send_in_rfc
    {fNow : Udp.Host.SendFacts} {req' : Udp.Host.SendRequest}
    {src : Udp.Host.Address} {ended : Bool} {o : Udp.Host.IpSend}
    (hZero : src.zero = false) (hLost : src ∉ fNow.hostAddresses) :
    ¬ Udp.Host.SendAllowed (heldFacts fNow ended) req' (.sent o (some src)) := by
  rintro ⟨s, _, _, _, _, _, _, _, _, _, hRepEq, hSrcOk, _, _, _⟩
  obtain rfl : src = s := hRepEq src rfl
  rcases hSrcOk with ⟨hMem, _, _⟩ | hInit
  · cases ended <;> exact hLost hMem
  · simp [Udp.Host.InitializationSend, hZero] at hInit

/-- Exact refusal-tag boundary for a fitting send whose ordinary source was
removed: `SendFits` strictly forbids `.doesNotFit` in `RefusalAllowed` and in
every `RunStep` refusal event. -/
theorem fitting_send_forbids_doesNotFit_in_rfc {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken}
    (hFits : Udp.Host.SendFits fNow t.req) :
    ¬ Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .doesNotFit ∧
    ∀ (q q' : Udp.Host.Run),
      ¬ Udp.Host.RunStep (Message := Msg) q (refuseEv fNow t.req t.source t.ended .doesNotFit) q' := by
  have hNoRef : ¬ Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .doesNotFit := by
    cases t.ended <;> exact fun h => h hFits
  refine ⟨hNoRef, fun q q' hStep => ?_⟩
  cases hE : t.ended with
  | false => rw [hE] at hNoRef hStep; exact hNoRef (Udp.Host.runStep_failSend_iff.mp hStep).step.1
  | true => rw [hE] at hNoRef hStep; exact hNoRef (Udp.Host.runStep_failEnded_iff.mp hStep).step.1

/-- Exact send boundary for implicit-source drift (`ordinaryRetainedDrift`):
even when historical `src` is still held and `SendFits` holds, current
`RfcFormUdp` cannot emit `Ev.send` with `reportedSource = some src` once
`fNow.chosenSource ≠ some src`. -/
theorem implicit_held_drift_forbids_current_rfc_send
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hImplicit : t.req.source = none) (hDrift : fNow.chosenSource ≠ some src) :
    (∀ o, ¬ Udp.Host.SendAllowed fNow t.req (.sent o (some src))) ∧
    (∀ (q q' : Udp.Host.Run) (o : Udp.Host.IpSend),
      ¬ Udp.Host.RunStep (Message := Msg) q (.send fNow t.req (some src) o) q') := by
  have hNoSend : ∀ o, ¬ Udp.Host.SendAllowed fNow t.req (.sent o (some src)) := by
    intro o hAll
    obtain ⟨s, _, _, _, _, _, _, _, _, hSrc, hRepEq, _, _, _, _⟩ := hAll
    obtain rfl : src = s := hRepEq src rfl
    simp only [Udp.Host.sendSource, hImplicit] at hSrc; exact hDrift hSrc
  exact ⟨hNoSend, fun q q' o hStep => hNoSend o (Udp.Host.runStep_send_iff.mp hStep).step.1⟩

/-- Exact `sourceNotLocal` boundary for an implicit-source send whose historical
source was removed: `t.req.source = none` prevents `RefusalAllowed .sourceNotLocal`
in current `RfcFormUdp` even after updating native `Udp::unsendable`. -/
theorem implicit_lost_source_forbids_sourceNotLocal_in_current_rfc
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} (hImplicit : t.req.source = none) :
    ¬ Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .sourceNotLocal := by
  rintro ⟨a, ha, _⟩; rw [hImplicit] at ha; cases ha

/-- Complete 7-constructor `SendRefusal` exclusion for an implicit-source send
when another same-family default `fNow.chosenSource = some b` exists and all
non-source send facts are ready (`SendFactReady`). Applies to both
`ordinaryRetainedDrift` and `ordinaryLost` with `t.req.source = none`. -/
theorem implicit_source_with_other_default_forbids_all_current_rfc_refusals
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {b : Udp.Host.Address}
    (hReady : SendFactReady fNow t.req) (hImplicit : t.req.source = none)
    (hDefault : fNow.chosenSource = some b) (hFam : b.sameFamily t.req.destination = true)
    (r : Udp.Host.SendRefusal) :
    ¬ Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req r := by
  rcases t with ⟨req, rep, ended⟩
  dsimp only at hReady hImplicit ⊢
  cases ended <;> cases r with
  | doesNotFit => exact fun h => h hReady.fits
  | sourceNotLocal => rintro ⟨_, ha, _⟩; rw [hImplicit] at ha; cases ha
  | noSourceAddress => rintro ⟨_, hNone⟩; simp [heldFacts, hDefault] at hNone
  | familyMismatch =>
    rintro ⟨a, ha, hBad⟩
    simp only [heldFacts, Udp.Host.sendSource, hImplicit, hDefault, Option.some.injEq] at ha
    subst ha; rw [hFam] at hBad; cases hBad
  | portNotSenders =>
    intro hF
    change fNow.ownsSourcePort = false at hF
    rw [hReady.ownsPort] at hF; cases hF
  | bufferFull =>
    rintro (hBusy | ⟨cap, hCap, hLt⟩)
    · simp [heldFacts, hReady.queueIdle] at hBusy
    · have hLe := hReady.bufferFits cap hCap; omega
  | optionsUnsupported =>
    rintro ⟨m, hMax, hLt⟩; have hLe := hReady.optionsFit m hMax; omega

/-- Combined dequeue exclusion: when an implicit-source send (`t.req.source = none`,
`t.source = some src`) faces another same-family default `fNow.chosenSource = some b`
with `b ≠ src` and `SendFactReady fNow t.req`, no current `RfcFormUdp` dequeue
event (`.send`, `.failSend`, or `.failEnded`) can complete `t`. -/
theorem implicit_source_with_other_default_forbids_all_current_rfc_dequeues
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src b : Udp.Host.Address}
    (hReady : SendFactReady fNow t.req) (hImplicit : t.req.source = none)
    (hDefault : fNow.chosenSource = some b) (hNe : b ≠ src)
    (hFam : b.sameFamily t.req.destination = true) (q q' : Udp.Host.Run) :
    (∀ o, ¬ Udp.Host.RunStep (Message := Msg) q (.send fNow t.req (some src) o) q') ∧
    (∀ r, ¬ Udp.Host.RunStep (Message := Msg) q (.failSend fNow t.req (some src) r) q') ∧
    (∀ r, ¬ Udp.Host.RunStep (Message := Msg) q (.failEnded fNow t.req (some src) r) q') := by
  have hDrift : fNow.chosenSource ≠ some src := by rw [hDefault]; intro h; exact hNe (Option.some.inj h)
  refine ⟨(implicit_held_drift_forbids_current_rfc_send hImplicit hDrift).2 q q',
    fun r hStep => ?_, fun r hStep => ?_⟩
  · exact implicit_source_with_other_default_forbids_all_current_rfc_refusals
      (t := ⟨t.req, some src, false⟩) hReady hImplicit hDefault hFam r
      (Udp.Host.runStep_failSend_iff.mp hStep).step.1
  · exact implicit_source_with_other_default_forbids_all_current_rfc_refusals
      (t := ⟨t.req, some src, true⟩) hReady hImplicit hDefault hFam r
      (Udp.Host.runStep_failEnded_iff.mp hStep).step.1

/-- When an implicit-source send (`t.req.source = none`) faces no default
address (`fNow.chosenSource = none`) and `SendFactReady fNow t.req` holds,
`.noSourceAddress` is the unique `SendRefusal` permitted by current
`RefusalAllowed` (excluding both `.doesNotFit` and `.sourceNotLocal`). -/
theorem implicit_source_no_default_unique_current_rfc_refusal
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken}
    (hReady : SendFactReady fNow t.req) (hImplicit : t.req.source = none)
    (hNoDefault : fNow.chosenSource = none) (r : Udp.Host.SendRefusal) :
    Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req r ↔ r = .noSourceAddress := by
  rcases t with ⟨req, rep, ended⟩
  dsimp only at hReady hImplicit ⊢
  constructor
  · intro hAllow
    cases ended <;> cases r with
    | noSourceAddress => rfl
    | doesNotFit => exact (hAllow hReady.fits).elim
    | sourceNotLocal => obtain ⟨_, ha, _⟩ := hAllow; rw [hImplicit] at ha; cases ha
    | familyMismatch =>
      obtain ⟨_, ha, _⟩ := hAllow
      simp [heldFacts, Udp.Host.sendSource, hImplicit, hNoDefault] at ha
    | portNotSenders =>
      change fNow.ownsSourcePort = false at hAllow
      rw [hReady.ownsPort] at hAllow; cases hAllow
    | bufferFull =>
      rcases hAllow with hBusy | ⟨cap, hCap, hLt⟩
      · simp [heldFacts, hReady.queueIdle] at hBusy
      · have hLe := hReady.bufferFits cap hCap; omega
    | optionsUnsupported =>
      obtain ⟨m, hMax, hLt⟩ := hAllow; have hLe := hReady.optionsFit m hMax; omega
  · rintro rfl; cases ended <;> exact ⟨hImplicit, hNoDefault⟩

end ExistingRfcBoundaries

section ProposedRetainedPermission

/-! ### Explicitly separated additive proposed permission

These definitions do **not** modify `RfcFormUdp`, `Udp.Host.SendAllowed`,
`udpConfiguredForm`, or native Rust. They specify and verify the defensive
model correction required to retain a previously accepted source
`t.source = some src` without reselecting it: evaluating deferred sends and
refusals at `committedReq t.req t.source` while still checking `SourceOk`
against current `fNow.hostAddresses`. -/

/-- Bind a previously accepted request's source field to its committed reported
source while leaving `t.req` and `t.source` in `Taken` unchanged. -/
def committedReq (req : Udp.Host.SendRequest) (rep : Option Udp.Host.Address) :
    Udp.Host.SendRequest :=
  match rep with
  | some a => { req with source := some a }
  | none => req

/-- Additive proposed permission for completing a previously accepted send `t`
under live `SendFacts` `fNow` without re-running `GET_SRCADDR`. -/
def RetainedSendAllowed (fNow : Udp.Host.SendFacts) (t : Udp.Host.Taken) :
    Udp.Host.SendOutcome → Prop :=
  Udp.Host.SendAllowed (heldFacts fNow t.ended) (committedReq t.req t.source)

theorem sendFits_committedReq (fNow : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (rep : Option Udp.Host.Address) :
    Udp.Host.SendFits fNow (committedReq req rep) ↔ Udp.Host.SendFits fNow req := by
  cases rep <;> rfl

/-- On every send already covered by the existing model (`t.req.source = some src`,
or `t.req.source = none` with `fNow.chosenSource = some src`) and on
`.refused .doesNotFit` in all cases, `RetainedSendAllowed` agrees identically
with existing `SendAllowed`. -/
theorem retainedSendAllowed_agrees_with_existing_on_compatible
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src) :
    (RetainedSendAllowed fNow t (.refused .doesNotFit) ↔
      Udp.Host.SendAllowed (heldFacts fNow t.ended) t.req (.refused .doesNotFit)) ∧
    (t.req.source = some src →
      ∀ out, RetainedSendAllowed fNow t out ↔ Udp.Host.SendAllowed (heldFacts fNow t.ended) t.req out) ∧
    (t.req.source = none → fNow.chosenSource = some src →
      ∀ o, RetainedSendAllowed fNow t (.sent o (some src)) ↔
        Udp.Host.SendAllowed (heldFacts fNow t.ended) t.req (.sent o (some src))) := by
  rcases t with ⟨req, rep, ended⟩
  dsimp only at hRep ⊢; subst hRep
  refine ⟨by simp only [RetainedSendAllowed, Udp.Host.SendAllowed, Udp.Host.RefusalAllowed, sendFits_committedReq],
    fun hReq out => ?_, fun hNone hCh o => ?_⟩
  · have hEq : committedReq req (some src) = req := by cases req; dsimp only [committedReq] at hReq ⊢; rw [hReq]
    simp only [RetainedSendAllowed, hEq]
  · have hSrcEq : Udp.Host.sendSource (heldFacts fNow ended) (committedReq req (some src)) =
        Udp.Host.sendSource (heldFacts fNow ended) req := by
      cases ended <;> simp [committedReq, Udp.Host.sendSource, heldFacts, hNone, hCh]
    simp only [RetainedSendAllowed, Udp.Host.SendAllowed, hSrcEq, sendFits_committedReq, Udp.Host.sendCtx]
    rfl

/-- `RetainedSendAllowed` never permits sending from a removed ordinary source. -/
theorem retainedSendAllowed_never_sends_removed_ordinary_source
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address} {o : Udp.Host.IpSend}
    (hZero : src.zero = false) (hLost : src ∉ fNow.hostAddresses) :
    ¬ RetainedSendAllowed fNow t (.sent o (some src)) :=
  removed_ordinary_source_forbids_send_in_rfc hZero hLost

/-- An accepted ordinary packet remains the same permitted packet after a
source refresh that retains its committed source. The current default is
irrelevant once the packet's source has been selected. -/
theorem retainedSendAllowed_keeps_accepted_packet
    {fAccept fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    {out : Udp.Host.IpSend}
    (reported : t.source = some src)
    (accepted : Udp.Host.SendAllowed fAccept t.req (.sent out (some src)))
    (hWire : SameWireSendFacts fAccept fNow)
    (hZero : src.zero = false) (hGrp : src.groupAddress = false)
    (hNotEnded : t.ended = false) (hHeld : src ∈ fNow.hostAddresses)
    (hOwns : fNow.ownsSourcePort = true) (hFits : Udp.Host.SendFits fNow t.req) :
    RetainedSendAllowed fNow t (.sent out (some src)) := by
  have hInitEq : Udp.Host.InitializationSend fNow src (committedReq t.req t.source).destination =
      Udp.Host.InitializationSend fAccept src t.req.destination := by
    rw [reported]; simp [committedReq, Udp.Host.InitializationSend, hZero]
  unfold RetainedSendAllowed; rw [hNotEnded]
  exact sendAllowed_transfer_same_source hWire accepted
    (by rw [reported]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    hInitEq (by rw [reported]; rfl) (by rw [reported]; exact Or.inl ⟨hHeld, hGrp, hZero⟩)
    hOwns ((sendFits_committedReq fNow t.req t.source).mpr hFits)

/-- A queued ordinary send can complete from its retained historical address
after the primary source changes. -/
theorem retainedSendAllowed_allows_implicit_held_drift
    {fAccept fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (w : AcceptedSendWitness fAccept t src) (hWire : SameWireSendFacts fAccept fNow)
    (hZero : src.zero = false) (hGrp : src.groupAddress = false)
    (hNotEnded : t.ended = false) (hHeld : src ∈ fNow.hostAddresses)
    (hOwns : fNow.ownsSourcePort = true) (hFits : Udp.Host.SendFits fNow t.req) :
    ∃ o, RetainedSendAllowed fNow t (.sent o (some src)) := by
  obtain ⟨out, accepted⟩ := w.accepted
  exact ⟨out, retainedSendAllowed_keeps_accepted_packet w.reported accepted
    hWire hZero hGrp hNotEnded hHeld hOwns hFits⟩

/-- Under the proposed `RetainedSendAllowed`, every fitting ordinary send whose
historical source was removed (both explicit and implicit `t.req.source`) is
refused with `.sourceNotLocal` (matching a corrected `Udp::unsendable`). -/
theorem retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src) (hZero : src.zero = false)
    (hLost : src ∉ fNow.hostAddresses) :
    RetainedSendAllowed fNow t (.refused .sourceNotLocal) := by
  refine ⟨src, by rw [hRep]; rfl, ?_⟩
  rintro (⟨hMem, _, _⟩ | hInit)
  · cases hE : t.ended <;> simp only [hE, heldFacts] at hMem <;> exact hLost hMem
  · simp [Udp.Host.InitializationSend, hZero] at hInit

/-- Exhaustive completion theorem under `RetainedSendAllowed`: every
`RetainedSendRel` case has a concrete permitted outcome without reselecting its
historical source or inferring size failure from source loss. -/
theorem retainedSendRel_every_case_has_proposed_completion
    {fAccept fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (rel : RetainedSendRel fAccept fNow t src) (hWire : SameWireSendFacts fAccept fNow)
    (hOwns : fNow.ownsSourcePort = true) :
    (Udp.Host.SendFits fNow t.req →
      (∃ o, RetainedSendAllowed fNow t (.sent o (some src))) ∨
      RetainedSendAllowed fNow t (.refused .sourceNotLocal)) ∧
    (¬ Udp.Host.SendFits fNow t.req →
      RetainedSendAllowed fNow t (.refused .doesNotFit)) := by
  refine ⟨fun hFits => ?_, fun hUnfit => ?_⟩
  · cases rel.status with
    | bootstrapActive hReq hv4 hZero hLb hNotEnded hBoot =>
      obtain ⟨o, hAll, _⟩ :=
        current_rfc_replay_bootstrapActive_send rel.witness hWire hReq hv4 hZero hLb hNotEnded hBoot hOwns hFits
      exact Or.inl ⟨o, ((retainedSendAllowed_agrees_with_existing_on_compatible rel.witness.reported).2.1 hReq _).mpr
        (by rw [hNotEnded]; exact hAll)⟩
    | bootstrapRevoked hReq _ hZero _ hRevoked =>
      have hRef := (current_rfc_replay_bootstrapRevoked_refuse rel.witness.reported hReq hZero hRevoked).1
      exact Or.inr (((retainedSendAllowed_agrees_with_existing_on_compatible rel.witness.reported).2.1 hReq _).mpr hRef)
    | ordinaryCurrent hZero hGrp hNotEnded hHeld _ =>
      exact Or.inl (retainedSendAllowed_allows_implicit_held_drift rel.witness hWire hZero hGrp hNotEnded hHeld hOwns hFits)
    | ordinaryRetainedDrift hZero hGrp hNotEnded _ hHeld _ =>
      exact Or.inl (retainedSendAllowed_allows_implicit_held_drift rel.witness hWire hZero hGrp hNotEnded hHeld hOwns hFits)
    | ordinaryLost hZero _ _ hLost =>
      exact Or.inr (retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal rel.witness.reported hZero hLost)
  · exact ((retainedSendAllowed_agrees_with_existing_on_compatible rel.witness.reported).1).mpr
      (current_rfc_replay_unfit_doesNotFit hUnfit).1

end ProposedRetainedPermission

#print axioms AcceptedSendWitness.of_sendAllowed
#print axioms classify_accepted_send
#print axioms RetainedSendRel.of_witness
#print axioms ended_does_not_change_ordinary_sourceOk
#print axioms ended_does_not_change_ordinary_refusal
#print axioms accepted_ordinary_never_awaits_source
#print axioms sameWireSendFacts_of_sendFactsOf
#print axioms sendFactReady_of_sendFactsOf
#print axioms current_rfc_replay_unsent_of_send
#print axioms current_rfc_replay_bootstrapActive_send
#print axioms current_rfc_replay_bootstrapRevoked_refuse
#print axioms current_rfc_replay_ordinaryCurrent_send
#print axioms current_rfc_replay_unfit_doesNotFit
#print axioms current_rfc_ordinaryLost_explicit_sourceNotLocal
#print axioms current_rfc_ordinaryLost_implicit_noSourceAddress
#print axioms queueSourcesCompatible_of_compatible_statuses
#print axioms removed_ordinary_source_forbids_send_in_rfc
#print axioms fitting_send_forbids_doesNotFit_in_rfc
#print axioms implicit_held_drift_forbids_current_rfc_send
#print axioms implicit_lost_source_forbids_sourceNotLocal_in_current_rfc
#print axioms implicit_source_with_other_default_forbids_all_current_rfc_refusals
#print axioms implicit_source_with_other_default_forbids_all_current_rfc_dequeues
#print axioms implicit_source_no_default_unique_current_rfc_refusal
#print axioms sendFits_committedReq
#print axioms retainedSendAllowed_agrees_with_existing_on_compatible
#print axioms retainedSendAllowed_never_sends_removed_ordinary_source
#print axioms retainedSendAllowed_keeps_accepted_packet
#print axioms retainedSendAllowed_allows_implicit_held_drift
#print axioms retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal
#print axioms retainedSendRel_every_case_has_proposed_completion

end StackGlue.Poll
