import StackProofs.Top.Glue.PollUdpExplicitSourceUnchecked

/-! # Rechecking one UDP entry queued from a source its caller named

A native source check marks the entry held when the host has the address, and
otherwise leaves it unchecked, or withdrawn when an earlier check held it. Its
addresses, ports, options and octets stay. When the source is held and the
datagram fits, the entry satisfies `RetainedSendOf` for the request it was
queued for: the host facts come from the check itself. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The model's pending send `ps` is the request for `occ`. -/
structure ExplicitUdpRequest (occ : ExplicitUdpOccurrence) (ps : Udp.Host.PendingSend) : Prop where
  source : ps.request.source = some (toAddress occ.source)
  destination : toAddress occ.remote = ps.request.destination
  srcPort : occ.srcPort.val = ps.request.srcPort
  dstPort : occ.dstPort.val = ps.request.dstPort
  data : octs occ.payload = ps.request.data
  tos : Udp.Host.sendTos ps.request.tos = 0
  ttl : occ.hop.map (fun t => (⟨t.bv⟩ : UInt8)) = ps.request.ttl
  df : Udp.Host.udpDfMode occ.df = ps.request.dfMode
  options : ps.request.options = [] ∧ ps.request.receiverLimit = none
  reported : ps.reportedSource = some (toAddress occ.source)
  notEnded : ps.ended = false

/-- The source checks an entry with a named nonzero source carries. -/
def NamedCheck (sc : SourceCheck) : Prop := sc = .Unchecked ∨ sc = .Held ∨ sc = .Withdrawn

/-- A source check of `occ` at `c` moves its check from `sc` to `sc'`. -/
def ExplicitChecked (c : Cfg) (occ : ExplicitUdpOccurrence) (sc sc' : SourceCheck) : Prop :=
  (toAddress occ.source ∈ hostAddressesOf c ∧ sc' = .Held) ∨
  (toAddress occ.source ∉ hostAddressesOf c ∧ sc' = recheckOf occ.source sc .Unchecked)

/-- A native recheck keeps every part of the entry but its source check. -/
theorem ExplicitUdpEntry.recheck {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {pay : List U8}
    {m m' : Meta} {c : Cfg} (hOk : CfgOk c) (hSc : NamedCheck sc)
    (e : ExplicitUdpEntry occ sc pay m) (h : QueueRechecked c.s4 c.s6 c.addrs m m') :
    ∃ sc', ExplicitChecked c occ sc sc' ∧ ExplicitUdpEntry occ sc' pay m' := by
  obtain ⟨hRest, hEntry⟩ := h
  have hFamily : same_family m.local m.remote = ok true := by
    rw [e.localEq, e.remoteEq]; exact occ.sameFamily
  obtain ⟨sc', hNew, hCheck⟩ : ∃ sc', m'.entry = .Outbound occ.srcPort sc' 0#u8 occ.hop occ.df ∧
      recheckOf occ.source sc (UdpEffect.checkOf c.s4 c.s6 c.addrs occ.source) = sc' := by
    rw [e.entryEq] at hEntry
    rcases hSc with rfl | rfl | rfl <;>
      (obtain ⟨sc', hNew, hCheck⟩ := hEntry
       exact ⟨sc', hNew, by rw [← e.localEq]; exact hCheck hFamily⟩)
  refine ⟨sc', ?_, ?_⟩
  · by_cases hHost : toAddress occ.source ∈ hostAddressesOf c
    · rw [(checkOf_held_iff_mem_hostAddressesOf hOk occ.nonzero).mpr hHost, recheckOf_held] at hCheck
      exact Or.inl ⟨hHost, hCheck.symm⟩
    · rw [(checkOf_unchecked_iff_not_mem_hostAddressesOf hOk occ.nonzero).mpr hHost] at hCheck
      exact Or.inr ⟨hHost, hCheck.symm⟩
  · rw [hRest]
    exact ⟨e.localEq, e.remoteEq, e.portEq, hNew, e.octetsEq, e.lenEq⟩

/-- The native size check of the entry is the model's, for the request it was
queued for. -/
theorem ExplicitUdpEntry.fits_iff {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {pay : List U8}
    {m : Meta} {c : Cfg} {ps : Udp.Host.PendingSend} (ports boots : List Udp.Host.ReceivePort)
    (e : ExplicitUdpEntry occ sc pay m) (req : ExplicitUdpRequest occ ps) :
    fits_family m.remote m.len c.z4 c.z6 = ok true ↔
      Udp.Host.SendFits (sendFactsOf c ports boots ps.request) ps.request := by
  have hFam : ps.request.destination.isV4 =
      (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← req.destination, e.remoteEq]; cases occ.remote <;> rfl
  have hMms : (sendFactsOf c ports boots ps.request).mmsS =
      (match m.remote with | .V4 _ => c.z4.val | .V6 _ => c.z6.val) := by
    change (if ps.request.destination.isV4 then c.z4.val else c.z6.val) = _
    rw [hFam]; cases m.remote <;> rfl
  obtain ⟨b, hb, hbFit⟩ := UdpLayerSend.fits_family_rfc m.remote m.len c.z4 c.z6
    (sendFactsOf c ports boots ps.request) ps.request hFam
    (by rw [← req.data, octs_length, e.lenEq]) req.options.1 rfl
    (by rw [← req.srcPort]; exact occ.srcPort.hBounds)
    (by rw [← req.dstPort]; exact occ.dstPort.hBounds) rfl (by
      revert hFam
      generalize m.remote = remote at hMms ⊢
      cases remote <;> exact fun _ => hMms)
  rw [hb, Result.ok.injEq]
  exact hbFit

/-- One of the host's addresses, named as the source, is what `sendable`
accepts once it is checked, and is never replaced. -/
theorem explicit_host_source {occ : ExplicitUdpOccurrence} {c : Cfg}
    (hHost : toAddress occ.source ∈ hostAddressesOf c) (hOk : CfgOk c) :
    resolved occ.source c.s4 c.s6 = ok occ.source ∧
      (source_ok occ.source occ.remote c.s4 c.s6 = ok true ∨
        OtherAddr c.addrs occ.source occ.remote) := by
  have hNz := explicit_address_nonzero occ.nonzero
  have hFam := occ.sameFamily
  revert hHost hNz hFam
  cases occ.source with
  | V4 a =>
    intro hHost hNz hFam
    refine ⟨by unfold resolved; simp [lift, hNz], ?_⟩
    cases hRem : occ.remote with
    | V6 _ => rw [hRem] at hFam; simp [same_family] at hFam
    | V4 r =>
      rcases (mem_hostAddressesOf_v4 c a).mp hHost with ⟨hs, hEq⟩ | hOther
      · have hGroup := hOk.s4_not_group hs
        exact Or.inl (by unfold source_ok; simp [lift, hs, hEq, hGroup])
      · exact Or.inr hOther
  | V6 a =>
    intro hHost hNz hFam
    refine ⟨by unfold resolved; simp [lift, hNz], ?_⟩
    cases hRem : occ.remote with
    | V4 _ => rw [hRem] at hFam; simp [same_family] at hFam
    | V6 r =>
      rcases (mem_hostAddressesOf_v6 c a).mp hHost with ⟨hs, hEq⟩ | hOther
      · have hGroup := hOk.s6_not_group hs
        exact Or.inl (by unfold source_ok; simp [lift, hs, hEq, hGroup])
      · exact Or.inr hOther

/-- An entry the native check holds, that fits, stands for its request: the
request's source is a host address at `c`, where the check was made. -/
theorem ExplicitUdpEntry.retainedSendOf {occ : ExplicitUdpOccurrence} {pay : List U8} {m : Meta}
    {c : Cfg} {ps : Udp.Host.PendingSend} (ports boots : List Udp.Host.ReceivePort)
    (hOk : CfgOk c) (e : ExplicitUdpEntry occ .Held pay m)
    (hHost : toAddress occ.source ∈ hostAddressesOf c) (req : ExplicitUdpRequest occ ps)
    (hFits : fits_family m.remote m.len c.z4 c.z6 = ok true) :
    RetainedSendOf c ports boots pay m ps := by
  obtain ⟨hResolved, hAccepts⟩ := explicit_host_source hHost hOk
  obtain ⟨A, facts⟩ := src_facts hOk hAccepts hResolved
  obtain ⟨hNamed, _⟩ := accepted_named_source_check hOk facts
  have hLen : m.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b, hb, hbLen⟩ := fits_family_ok m.remote m.len c.z4 c.z6
    exact hbLen (Library.ok_inj (hb.symm.trans hFits))
  have hSend : SendOf c pay m ps.taken :=
    { outbound := ⟨⟨occ.srcPort, .Held, 0#u8, occ.hop, occ.df⟩,
        { entry := e.entryEq
          src_port := req.srcPort
          tos := req.tos.symm
          ttl := req.ttl
          df := req.df
          source := Or.inl
            { specified := by intro h; cases h
              not_revoked := by intro h; cases h
              resolved := by rw [e.localEq]; exact hResolved
              held := by
                rw [e.localEq, e.remoteEq]
                exact hAccepts.imp id fun h => ⟨h, rfl⟩ } }⟩
      destination := by rw [e.remoteEq]; exact req.destination
      dst_port := by rw [e.portEq]; exact req.dstPort
      data := by rw [e.octetsEq]; exact req.data
      no_options := req.options
      reported := by rw [e.localEq]; exact req.reported
      source := by
        change Udp.Host.sendSource _ ps.request = _
        simp only [Udp.Host.sendSource, req.source, e.localEq]
      fits := hLen
      ended := by
        change ps.ended = _
        rw [req.notEnded]; simp [revokedEntry, e.entryEq] }
  have hAllowed := sendOf_allowed ports boots (A := A) hSend
    (by rw [e.localEq, e.remoteEq]; exact facts.same_ip)
    (by rw [e.localEq]; exact Or.inl ⟨hHost, facts.not_group, occ.nonzero⟩)
    ((e.fits_iff ports boots req).mp hFits)
  have hReported : ps.taken.source = some (toAddress m.local) := by
    rw [e.localEq]; exact req.reported
  have hAllowed' := hAllowed
  rw [req.reported, ← e.localEq] at hAllowed'
  refine RetainedSendOf.of_sendOf hOk hSend ⟨hReported, ⟨_, _, ?_, hAllowed', ⟨rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  · exact AcceptedSendWitness.of_sendAllowed hReported hAllowed' req.options (fun _ => req.notEnded)
      (fun _ _ => by rw [e.localEq]; exact req.source)
  · refine Or.inr ⟨⟨occ.srcPort, .Held, 0#u8, occ.hop, occ.df⟩, .Held,
      ⟨e.entryEq, by rw [e.localEq]; exact hNamed, Or.inl rfl, ?_⟩, ?_, ?_, req.notEnded⟩
    · rw [e.localEq]; exact ⟨fun _ => hHost, fun _ => rfl⟩
    · rw [e.localEq]; exact occ.nonzero
    · rw [e.localEq]; exact facts.not_group

#print axioms ExplicitUdpEntry.recheck
#print axioms ExplicitUdpEntry.fits_iff
#print axioms explicit_host_source
#print axioms ExplicitUdpEntry.retainedSendOf

end StackGlue.Poll
