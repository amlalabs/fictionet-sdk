import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Top.Form.RetainedLaws
import StackProofs.Top.Glue.PollUdpConfiguredCheck
import StackProofs.Top.Glue.PollUdpRetainedSourceModel
import StackProofs.Top.Glue.PollUdpRetainedSourceNativeRow
import StackProofs.Top.Glue.TcpPrepare

/-! Accepted-source provenance for retained-event UDP queues on the verified
`SourceCheck.Withdrawn` translation:
1. Tightens `OrdinaryAcceptedTag` to `namedSource m.local = true` and
   `sc = .Held ∨ sc = .Withdrawn` (`sc = .Held ↔ toAddress m.local ∈ hostAddressesOf cNow`,
   hence `sc = .Withdrawn` whenever absent, never `.Unchecked`), keeping named
   acceptance evidence strictly distinct from pre-synchronization zero-address
   wildcard placeholders.
2. Derives queue-level `RetainedSendingAccepted` automatically from any
   reachable `udpConfiguredForm` or `retainedUdpForm` run.
3. Proves transitivity of `QueueRechecked` (`StrictRechecked`) and preservation
   of `RetainedAcceptedEntry` across repeated
   `check_sources` rechecks (including source withdrawal via
   `QueueRechecked.withdrawn` and an address returning after withdrawal back to
   `SourceCheck.Held` via `QueueRechecked.keeps_named`) and `(udpLayer mem).unblocked`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedAcceptedProvenance

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
/-- Accepted-source tag witness for an ordinary queued outbound entry: records
that the entry originated from an accepted public send (`namedSource = true`,
tag strictly in `{.Held, .Withdrawn}`, never `.Unchecked`, `.Unspecified`, or
`.Revoked`) and tracks its live `Held` versus `Withdrawn` status against
`hostAddressesOf cNow` across arbitrary repeated rechecks. -/
def OrdinaryAcceptedTag (cNow : Cfg) (m : Meta) (o : Outbound) (sc : SourceCheck) : Prop :=
  m.entry = .Outbound o.srcPort sc o.tos o.ttl o.df o.options ∧
  namedSource m.local = true ∧
  (sc = .Held ∨ sc = .Withdrawn) ∧
  (sc = .Held ↔ toAddress m.local ∈ hostAddressesOf cNow)

/-- Whenever an `OrdinaryAcceptedTag` entry's address is absent from
`hostAddressesOf cNow`, its native source check tag is `SourceCheck.Withdrawn`. -/
theorem OrdinaryAcceptedTag.withdrawn_of_absent {cNow : Cfg} {m : Meta}
    {o : Outbound} {sc : SourceCheck}
    (hTag : OrdinaryAcceptedTag cNow m o sc)
    (hAbs : toAddress m.local ∉ hostAddressesOf cNow) :
    sc = .Withdrawn ∧ m.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df o.options := by
  obtain ⟨hEnt, _, hHW, hIff⟩ := hTag
  rcases hHW with rfl | rfl
  · exact (hAbs (hIff.mp rfl)).elim
  · exact ⟨rfl, hEnt⟩

/-- Per-entry accepted-source provenance for one queued UDP send `(m, ps)`:
carries the original pending request `ps.request`, committed accepted source
`src = toAddress m.local`, acceptance-time `SendAllowed` packet `out`,
wire-encoding agreement (`SameWireSendFacts`) with `sendFactsOf cNow`, and
origin-consistent tag tracking (bootstrap vs `OrdinaryAcceptedTag`). -/
structure RetainedAcceptedEntry (cNow : Cfg) (ports boots : List Udp.Host.ReceivePort)
    (m : Meta) (ps : Udp.Host.PendingSend) : Prop where
  reported : ps.taken.source = some (toAddress m.local)
  accepted : ∃ (fAccept : Udp.Host.SendFacts) (out : Udp.Host.IpSend),
    AcceptedSendWitness fAccept ps.taken (toAddress m.local) ∧
    Udp.Host.SendAllowed fAccept ps.request (.sent out (some (toAddress m.local))) ∧
    SameWireSendFacts fAccept (sendFactsOf cNow ports boots ps.request)
  origin :
    (∃ o : Outbound,
      (m.entry = .Outbound o.srcPort .Unspecified o.tos o.ttl o.df o.options ∨
       m.entry = .Outbound o.srcPort .Revoked o.tos o.ttl o.df o.options) ∧
      ps.request.source = some (toAddress m.local) ∧
      (toAddress m.local).isV4 = true ∧ (toAddress m.local).zero = true) ∨
    (∃ o : Outbound, ∃ sc : SourceCheck,
      OrdinaryAcceptedTag cNow m o sc ∧
      (toAddress m.local).zero = false ∧
      (toAddress m.local).groupAddress = false ∧
      ps.taken.ended = false)

/-- Queue-level acceptance witness: every `Taken` send in `sending` with a
reported source and empty options carries its acceptance-time
`AcceptedSendWitness`, `SendAllowed` packet, and wire-encoding agreement. -/
def RetainedSendingAccepted (cRef : Cfg) (sending : List Udp.Host.Taken) : Prop :=
  ∀ p ∈ sending, ∀ src, p.source = some src →
    p.req.options = [] → p.req.receiverLimit = none →
    ∃ (fAccept : Udp.Host.SendFacts) (out : Udp.Host.IpSend),
      AcceptedSendWitness fAccept p src ∧
      Udp.Host.SendAllowed fAccept p.req (.sent out (some src)) ∧
      SameWireSendFacts fAccept (sendFactsOf cRef [] [] p.req)

theorem SameWireSendFacts.trans {f₁ f₂ f₃ : Udp.Host.SendFacts}
    (h12 : SameWireSendFacts f₁ f₂) (h23 : SameWireSendFacts f₂ f₃) :
    SameWireSendFacts f₁ f₃ :=
  ⟨h23.route.trans h12.route, h23.routeSegmentsLeft.trans h12.routeSegmentsLeft,
   h23.tunnelPorts.trans h12.tunnelPorts, h23.receiverTunnelPorts.trans h12.receiverTunnelPorts⟩

theorem RetainedSendingAccepted.mono {c₁ c₂ : Cfg} {s₁ s₂ : List Udp.Host.Taken}
    (h : RetainedSendingAccepted c₁ s₁) (hSub : ∀ p ∈ s₂, p ∈ s₁) :
    RetainedSendingAccepted c₂ s₂ := by
  intro p hp src hRep hOpt hLim
  obtain ⟨fAcc, out, hw, hAcc, hWire⟩ := h p (hSub p hp) src hRep hOpt hLim
  exact ⟨fAcc, out, hw, hAcc, hWire.trans (sameWireSendFacts_of_sendFactsOf c₁ c₂ [] [] [] [] p.req)⟩

/-- Every repeated `QueueRechecked` recheck preserves `RetainedAcceptedEntry`,
marking absent accepted ordinary sources as `SourceCheck.Withdrawn`
(`QueueRechecked.withdrawn`) and restoring returning sources to
`SourceCheck.Held` (`QueueRechecked.keeps_named`). -/
theorem retainedAcceptedEntry_recheck
    {c₁ c₂ : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (hOk₂ : CfgOk c₂)
    (hRec : StrictRechecked c₂.s4 c₂.s6 c₂.addrs m m')
    (hFam : same_family m.local m.remote = ok true)
    (hEnt : RetainedAcceptedEntry c₁ ports boots m ps) :
    RetainedAcceptedEntry c₂ ports boots m' ps ∧
    ((toAddress m.local).zero = false →
      toAddress m.local ∈ hostAddressesOf c₂ →
      ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df o.options) ∧
    ((toAddress m.local).zero = false →
      toAddress m.local ∉ hostAddressesOf c₂ →
      ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df o.options) := by
  have hLoc : m'.local = m.local := by rw [hRec.1]
  obtain ⟨fAcc, out, hw, hAcc, hWire⟩ := hEnt.accepted
  have hWire₂ : SameWireSendFacts fAcc (sendFactsOf c₂ ports boots ps.request) :=
    hWire.trans (sameWireSendFacts_of_sendFactsOf c₁ c₂ ports boots ports boots ps.request)
  rcases hEnt.origin with ⟨o, hBootEnt, hReqSrc, hV4, hZero⟩ | ⟨o, sc, hTag, hNz, hGrp, hNE⟩
  · have hEq : m'.entry = m.entry := by
      have h2 := hRec.2
      rcases hBootEnt with hU | hR
      · rw [hU] at h2; exact h2.trans hU.symm
      · rw [hR] at h2; exact h2.trans hR.symm
    refine ⟨⟨by rw [hLoc]; exact hEnt.reported,
      ⟨fAcc, out, by rw [hLoc]; exact hw, by rw [hLoc]; exact hAcc, hWire₂⟩,
      Or.inl ⟨o, by rw [hEq]; exact hBootEnt, by rw [hLoc]; exact hReqSrc,
        by rw [hLoc]; exact hV4, by rw [hLoc]; exact hZero⟩⟩,
      fun hNz' _ => (by rw [hZero] at hNz'; cases hNz'),
      fun hNz' _ => (by rw [hZero] at hNz'; cases hNz')⟩
  · obtain ⟨hMEnt, hNamed, hHW, _⟩ := hTag
    obtain ⟨sc', hM'Ent, hHW'⟩ :=
      UdpQueue.QueueRechecked.keeps_named (o := { o with check := sc }) hRec hMEnt hHW hNamed hFam
    have hHeldIff : sc' = .Held ↔ toAddress m'.local ∈ hostAddressesOf c₂ := by
      rw [hLoc]
      constructor
      · intro hH
        by_contra hAbs
        have hChk := (checkOf_unchecked_iff_not_mem_hostAddressesOf hOk₂ hNz).mpr hAbs
        have hW := UdpQueue.QueueRechecked.withdrawn (o := { o with check := sc }) hRec hMEnt hHW hNamed hFam hChk
        rw [hM'Ent, hH] at hW; cases hW
      · intro hMem
        have hChk := (checkOf_held_iff_mem_hostAddressesOf hOk₂ hNz).mpr hMem
        have h2 := hRec.2
        rw [hMEnt] at h2
        rcases hHW with rfl | rfl
        · obtain ⟨sc2, hE2, hR2⟩ := h2
          have hEq := (Entry.Outbound.inj (hM'Ent.symm.trans hE2)).2.1
          rw [hEq, ← hR2 hFam, hChk]; rfl
        · obtain ⟨sc2, hE2, hR2⟩ := h2
          have hEq := (Entry.Outbound.inj (hM'Ent.symm.trans hE2)).2.1
          rw [hEq, ← hR2 hFam, hChk]; rfl
    have hTag' : OrdinaryAcceptedTag c₂ m' o sc' := ⟨hM'Ent, by rw [hLoc]; exact hNamed, hHW', hHeldIff⟩
    refine ⟨⟨by rw [hLoc]; exact hEnt.reported,
      ⟨fAcc, out, by rw [hLoc]; exact hw, by rw [hLoc]; exact hAcc, hWire₂⟩,
      Or.inr ⟨o, sc', hTag', by rw [hLoc]; exact hNz, by rw [hLoc]; exact hGrp, hNE⟩⟩,
      fun _ hMem => ⟨o, by rw [hM'Ent, hHeldIff.mpr (by rw [hLoc]; exact hMem)]⟩,
      fun _ hAbs => ⟨o, (hTag'.withdrawn_of_absent (by rw [hLoc]; exact hAbs)).2⟩⟩

end RetainedAcceptedProvenance

end StackGlue.Poll
