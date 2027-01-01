import StackProofs.Top.Glue.PollEntryUdpSizeReplay
import UdpLayer.Top.Form.Configured
import UdpLayer.Top.Form.PullProjection
import UdpLayer.Top.Form.RetainedProjects
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Top.Form.CommittedSource

/-! What was accepted for a queued UDP send, and the steps of `rfc/udp` that finish it at a later poll, when the
host's addresses may have changed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section HistoricalClassification

/-- Proof-level witness for a queued send `t = ⟨req, some src, ended⟩` accepted
under historical `SendFacts` `fAccept`, preserving its original request,
reported source, acceptance-time packet, and explicit bootstrap-vs-ordinary
origin. -/
structure AcceptedSendWitness (fAccept : Udp.Host.SendFacts)
    (t : Udp.Host.Taken) (src : Udp.Host.Address) : Prop where
  reported : t.source = some src
  accepted : ∃ o, Udp.Host.SendAllowed fAccept t.req (.sent o (some src))
  noLimit : t.req.receiverLimit = none
  originSpec :
    (t.req.source = some src ∧ src.isV4 = true ∧ src.zero = true ∧
      t.req.destination.limitedBroadcast = true) ∨
    (src.zero = false ∧ src.groupAddress = false ∧ t.ended = false)

/-- Construct `AcceptedSendWitness` from acceptance-time `SendAllowed`. -/
theorem AcceptedSendWitness.of_sendAllowed {fAccept : Udp.Host.SendFacts}
    {t : Udp.Host.Taken} {src : Udp.Host.Address} {o : Udp.Host.IpSend}
    (hRep : t.source = some src)
    (hAcc : Udp.Host.SendAllowed fAccept t.req (.sent o (some src)))
    (noLimit : t.req.receiverLimit = none)
    (hOrdinaryNotEnded : src.zero = false → t.ended = false)
    (hBootExplicit : src.isV4 = true → src.zero = true → t.req.source = some src) :
    AcceptedSendWitness fAccept t src := by
  have hAccCopy := hAcc
  obtain ⟨s, _, _, _, _, _, _, _, _, _, hRepEq, hSrcOk, _, _, _⟩ := hAccCopy
  obtain rfl : src = s := hRepEq src rfl
  rcases hSrcOk with ⟨_, hGrp, hZero⟩ | hInit
  · exact ⟨hRep, ⟨o, hAcc⟩, noLimit, Or.inr ⟨hZero, hGrp, hOrdinaryNotEnded hZero⟩⟩
  · simp only [Udp.Host.InitializationSend, Bool.and_eq_true] at hInit
    obtain ⟨⟨⟨_, hv4⟩, hz⟩, hlb⟩ := hInit
    exact ⟨hRep, ⟨o, hAcc⟩, noLimit, Or.inl ⟨hBootExplicit hv4 hz, hv4, hz, hlb⟩⟩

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
  refine ⟨src, hDst ▸ hAddr, hProto, by rw [hOpts, Udp.Host.optionOctets, Udp.Host.optionOctets, hDst, hOptEq], hTtl ▸ hHop, hTosEq ▸ hTos, hDfEq ▸ hDf,
    hInit.trans hInitEq.symm, hRlEq ▸ hRl, hSrcNow, fun a ha => (Option.some.inj ha).symm,
    hSrcOkNow, hOwns, hFits, addrs, hDst ▸ hIp, ?_⟩
  have hCtx : Udp.Host.sendCtx fNow req' addrs = Udp.Host.sendCtx fAccept req addrs := by
    simp only [Udp.Host.sendCtx, Udp.Host.optionOctets, hDst, hOptEq, hChkOff, hWire.route, hWire.routeSegmentsLeft,
      hWire.tunnelPorts, hWire.receiverTunnelPorts, hReqChk]
  rw [hCtx, hSp, hDp, hDat]; exact hEnc

/-- Current RFC replay for a revoked/ended bootstrap send (`bootstrapRevoked`):
it replays via `refuseEv ... .sourceNotLocal` (`failEnded` when
`t.ended = true`, `failSend` when `t.ended = false ∧ fNow.bootstrap = false`). -/
theorem current_rfc_replay_bootstrapRevoked_refuse
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src) (hReq : t.req.source = some src)
    (hZero : src.zero = true) (hRevoked : t.ended = true ∨ fNow.bootstrap = false) :
    Udp.Host.RefusalAllowed (heldFacts fNow t.ended) t.req .sourceNotLocal ∧
    (∀ (q : Udp.Host.Run) (pre post : List Udp.Host.Taken), q.sending = pre ++ t :: post →
      Udp.Host.RunStep (Message := Msg) q (refuseEv fNow t.req (some src) t.ended .sourceNotLocal)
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
  have htEq : t = ⟨t.req, some src, t.slot, t.ended⟩ := by cases t; dsimp only at hRep; rw [hRep]
  exact ⟨hRef, fun q pre post hSplit => by rw [htEq] at hSplit; exact refuseEv_step hSplit hRef⟩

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
  have htEq : t = ⟨t.req, some src, t.slot, false⟩ := by
    have hRep := w.reported; cases t; dsimp only at hRep hNotEnded; rw [hRep, hNotEnded]
  rw [htEq] at hSplit
  exact Udp.Host.runStep_send_iff.mpr ⟨⟨pre, t.slot, post, hSplit, rfl⟩, ⟨hAllowed, rfl⟩, rfl, rfl, rfl⟩

end ExistingRfcContinuations

#print axioms AcceptedSendWitness.of_sendAllowed
#print axioms sameWireSendFacts_of_sendFactsOf
#print axioms current_rfc_replay_bootstrapRevoked_refuse
#print axioms current_rfc_replay_ordinaryCurrent_send

end StackGlue.Poll
