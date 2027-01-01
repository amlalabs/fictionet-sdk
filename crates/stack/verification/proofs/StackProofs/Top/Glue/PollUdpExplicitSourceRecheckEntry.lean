import StackProofs.Top.Glue.PollUdpExplicitSourceUnchecked
import UdpLayer.Lemmas.Sim.HostAddress

/-! # Rechecking one UDP entry queued from a source its caller named

A native source check marks the entry held when the host has the address, and
otherwise leaves it unchecked, or withdrawn when an earlier check held it. Its
addresses, ports, options and octets stay. When the source is held, the entry satisfies `RetainedSendOf` for the request it was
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
  data : octs (occ.payload.drop occ.options.len.val) = ps.request.data
  tos : Udp.Host.sendTos ps.request.tos = 0
  ttl : occ.hop.map (fun t => (⟨t.bv⟩ : UInt8)) = ps.request.ttl
  df : Udp.Host.udpDfMode occ.df = ps.request.dfMode
  options : ps.request.options = octs (occ.payload.take occ.options.len.val)
  no_limit : ps.request.receiverLimit = none
  reported : ps.reportedSource = some (toAddress occ.source)
  notEnded : ps.ended = false

theorem ExplicitUdpRequest.octets {occ : ExplicitUdpOccurrence} {ps : Udp.Host.PendingSend} (req : ExplicitUdpRequest occ ps) :
    Udp.Host.optionOctets ps.request ++ ps.request.data = octs occ.payload := occ.fit.unit req.options req.data

/-- An IPv4 header has room for its options. -/
theorem ExplicitUdpRequest.short {occ : ExplicitUdpOccurrence} {ps : Udp.Host.PendingSend} (req : ExplicitUdpRequest occ ps) :
    ps.request.options.length ≤ 40 := (occ.fit.optionOctets req.options).2.trans_le occ.fit.short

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
  obtain ⟨sc', hNew, hCheck⟩ : ∃ sc', m'.entry = .Outbound occ.srcPort sc' 0#u8 occ.hop occ.df occ.options ∧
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
    exact ⟨e.localEq, e.remoteEq, e.portEq, hNew, e.octetsEq, e.lenEq, e.allowed⟩

/-- One of the host's addresses, named as the source, is what `sendable`
accepts once it is checked, and is never replaced. -/
theorem explicit_host_source {occ : ExplicitUdpOccurrence} {c : Cfg}
    (hHost : toAddress occ.source ∈ hostAddressesOf c) (hOk : CfgOk c) :
    resolved occ.source c.s4 c.s6 = ok occ.source ∧
      (source_ok occ.source occ.remote c.s4 c.s6 = ok true ∨
        OtherAddr c.addrs occ.source occ.remote) := by
  obtain ⟨resolves, _, accepted⟩ := hostAddress_source hOk occ.sameFamily hHost
  exact ⟨resolves, accepted⟩

/-- An entry the native check holds stands for its request: the
request's source is a host address at `c`, where the check was made. -/
theorem ExplicitUdpEntry.retainedSendOf {occ : ExplicitUdpOccurrence} {pay : List U8} {m : Meta}
    {c : Cfg} {ps : Udp.Host.PendingSend} (ports boots : List Udp.Host.ReceivePort)
    (hOk : CfgOk c) (e : ExplicitUdpEntry occ .Held pay m)
    (hHost : toAddress occ.source ∈ hostAddressesOf c) (req : ExplicitUdpRequest occ ps)
    (waits : EntryResolution m.wait_v6 ps.resolution) : RetainedSendOf c ports boots pay m ps := by
  obtain ⟨hResolved, hAccepts⟩ := explicit_host_source hHost hOk
  obtain ⟨A, facts⟩ := src_facts hAccepts hResolved
  obtain ⟨hNamed, _⟩ := accepted_named_source_check hOk facts
  have hSend : SendOf c pay m ps.taken :=
    { outbound := ⟨⟨occ.srcPort, .Held, 0#u8, occ.hop, occ.df, occ.options⟩,
        { entry := e.entryEq
          src_port := req.srcPort
          tos := req.tos.symm
          ttl := req.ttl
          options := by
            obtain ⟨same_, length⟩ := occ.fit.optionOctets req.options
            exact ((congrArg List.length same_).trans length).symm
          df := req.df
          source := .named nofun nofun (by rw [e.localEq]; exact hNamed) (fun _ => by rw [e.localEq]; exact hHost)
            (.inr (by rw [e.localEq]; exact req.source))
            (by rw [e.localEq]; exact req.reported) }⟩
      sameFamily := by rw [e.localEq, e.remoteEq]; exact occ.sameFamily
      destination := by rw [e.remoteEq]; exact req.destination
      dst_port := by rw [e.portEq]; exact req.dstPort
      data := by rw [e.octetsEq]; exact req.octets.symm
      options_fit := req.short
      no_limit := req.no_limit
      fits := e.allowed
      ended := by
        change ps.ended = _
        rw [req.notEnded]; simp [revokedEntry, e.entryEq] }
  have hReported : ps.taken.source = some (toAddress m.local) := by
    rw [e.localEq]; exact req.reported
  have hSource : Udp.Host.sendSource (sendFactsOf c [] [] ps.request) ps.request = some (toAddress m.local) := by
    simp only [Udp.Host.sendSource, req.source, e.localEq]
  have hAllowed := sendOf_allowed ports boots (A := A) hSend
    { reported := hReported, source := hSource, own := .inr ⟨by rw [e.localEq]; exact hHost, .inl (by rw [e.entryEq]; rfl)⟩ }
    (by rw [e.localEq, e.remoteEq]; exact facts.same_ip)
    (by rw [e.localEq]; exact Or.inl ⟨hHost, facts.not_group, occ.nonzero⟩)
  have hAllowed' := hAllowed
  rw [req.reported, ← e.localEq] at hAllowed'
  refine RetainedSendOf.of_sendOf hOk hSend ⟨hReported, ⟨_, _, ?_, hAllowed', ⟨rfl, rfl, rfl, rfl⟩⟩, ?_⟩ waits
  · exact AcceptedSendWitness.of_sendAllowed hReported hAllowed' req.no_limit (fun _ => req.notEnded)
      (fun _ _ => by rw [e.localEq]; exact req.source)
  · refine Or.inr ⟨⟨occ.srcPort, .Held, 0#u8, occ.hop, occ.df, occ.options⟩, .Held,
      ⟨e.entryEq, by rw [e.localEq]; exact hNamed, Or.inl rfl, ?_⟩, ?_, ?_, req.notEnded⟩
    · rw [e.localEq]; exact ⟨fun _ => hHost, fun _ => rfl⟩
    · rw [e.localEq]; exact occ.nonzero
    · rw [e.localEq]; exact facts.not_group

#print axioms ExplicitUdpEntry.recheck
#print axioms explicit_host_source
#print axioms ExplicitUdpEntry.retainedSendOf

end StackGlue.Poll
