import HttpTcp

namespace EndToEnd.Http.Transport
open FictionetSpec.Ip

def linkCfg (ep : Side) : LinkEngineSpec.Config :=
  { LinkEngineSpec.Examples.config with
    mac := Link.Eth.macAt (mac ep) 0, ipv4 := [addrBytes ep]
    interfaceId := Link.Nd.interfaceIdentifier (Link.Eth.macAt (mac ep) 0) }

def linkStart (ep : Side) := LinkEngineSpec.initial (linkCfg ep) LinkEngineSpec.Examples.choices

theorem link_initial (ep : Side) : LinkEngineSpec.Initial (linkStart ep) := by
  refine ⟨linkCfg ep, _, ?_, fun _ => rfl, rfl⟩
  cases ep <;> simp [LinkEngineSpec.Config.Valid, linkCfg, LinkEngineSpec.Examples.config, mac, addrBytes, addr, Link.Eth.macAt, TcpProtoSpec.beBytes]

theorem ip_initial (ep : Side) : IpSpec.Initial (ipCfg ep) IpSpec.RfcExamples.start := by
  refine ⟨{ IpSpec.RfcExamples.config_valid with local4 := ?_ }, by cases ep <;> decide⟩
  intro a ha
  have eq : a = addrBytes ep := by simpa [ipCfg] using ha
  subst a
  cases ep <;> decide +kernel

def request (ep : Side) (bytes : Bytes) : StackBoundary.IpSend :=
  { ipv6 := false, source := addrBytes ep, destination := addrBytes (peer ep),
    protocol := 6, tos := 0, hopLimit := some 64, dontFragment := true, options := [], payload := bytes }

def sent (ep : Side) (s : IpSpec.Machine) (bytes packet : Bytes) : IpSpec.Machine :=
  { s with
    transmitted := s.transmitted ++ [⟨addrBytes (peer ep), packet⟩],
    recent := IpSpec.remember (ipCfg ep) s (request ep bytes) packet
    sent := s.record (ipCfg ep) false [packet] }

def FitsSend (ep : Side) (s : IpSpec.Machine) (bytes : Bytes) : Prop :=
  20 + bytes.length ≤ min (IpSpec.emtuS4 (ipCfg ep) s (addrBytes ep) (addrBytes (peer ep)) 0) 65535 ∧
  20 + bytes.length ≤ 576

instance (ep : Side) (s : IpSpec.Machine) (bs : Bytes) : Decidable (FitsSend ep s bs) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem sendable (fits : FitsSend ep s bytes) : IpSpec.Sendable4 (ipCfg ep) s (request ep bytes) := by
  unfold FitsSend at fits
  have emptyOpts : IpSpec.wireOptions4 s (request ep bytes) = [] := by
    simp [IpSpec.wireOptions4, IpSpec.originOptions4, IpSpec.Send.options, request,
      IpSpec.stampArea]
  have opts : IpSpec.SendOptions4 s (request ep bytes) := by
    unfold IpSpec.SendOptions4
    rw [emptyOpts]
    refine ⟨?_, ?_, ?_⟩
    · simp [request, IpSpec.Send.options]
    · intro e
      simp [FictionetSpec.Ip.Ipv4OptionsError, FictionetSpec.Ip.frameIpv4Options]
    · intro o mem
      simp [FictionetSpec.Ip.frameIpv4Options] at mem
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, opts, ?_, ?_, ?_, ?_, .inl ?_⟩
  all_goals dsimp only [request, IpSpec.Send.source, IpSpec.Send.destination, IpSpec.Send.options,
    IpSpec.Send.protocol, IpSpec.Send.hopLimit, IpSpec.Send.tos, IpSpec.Send.payload, IpSpec.Send.receiverLimit,
    IpSpec.Send.initializing]
  all_goals try exact fits.1
  all_goals try exact fun _ => fits.2
  all_goals try (intro v hv; cases hv; decide)
  all_goals try (cases ep <;> decide +kernel)
  all_goals simp only [request] at *
  all_goals intro h; contradiction

instance (s : IpSpec.Machine) (r : IpSpec.Send) (p : Bytes) : Decidable (IpSpec.Emits4 s r p) := by
  unfold IpSpec.Emits4 ChecksumVerifies
  infer_instance

theorem ip_send (fits : FitsSend ep s bytes) (emits : IpSpec.Emits4 s (request ep bytes) p) :
    IpSpec.Transition (ipCfg ep) s (.send (request ep bytes)) (sent ep s bytes p) :=
  .send4 _ _ _ _ _ (sendable fits) emits (.inl emits.2.2.2.2.2.1)
    (.direct (by change IpSpec.direct (ipCfg ep) false (addrBytes ep) (addrBytes (peer ep)) = true; cases ep <;> decide +kernel))

instance (ep : Side) (p : Bytes) : Decidable (ListenerPacket ep p) := by
  letI : Decidable (IpSpec.WellFormed4 p) := by unfold IpSpec.WellFormed4 ChecksumVerifies; infer_instance
  letI : Decidable (IpSpec.Addressed4 (ipCfg ep) p .unicast) := by unfold IpSpec.Addressed4; infer_instance
  apply decidable_of_iff (IpSpec.WellFormed4 p ∧ IpSpec.Addressed4 (ipCfg ep) p .unicast ∧
    v4Ihl p = 5 ∧ (v4MF p = false ∧ v4FragmentOffset p = 0) ∧
    v4Protocol (IpSpec.header4 p) = 6 ∧ IpSpec.destination4 (IpSpec.header4 p) = addrBytes ep)
  · constructor
    · rintro ⟨a,b,c,d,e,f⟩; exact ⟨a,b,c,d,e,f⟩
    · intro h; exact ⟨h.valid,h.addressed,h.ihl,h.whole,h.protocol,h.localAddress⟩

abbrev IpLabel := IpSpec.Message × List IpSpec.Output × List IpSpec.Frame

def IpMove (ep : Side) (s : IpSpec.Machine) (e : IpLabel) (t : IpSpec.Machine) :=
  IpSpec.Transition (ipCfg ep) s e.1 t ∧
    e.2 = (t.received.drop s.received.length, t.transmitted.drop s.transmitted.length)

deriving instance DecidableEq for StackBoundary.IpSend

/-- Validate each observed call with its own before-state, including released
deliveries and both newly appended output lists. -/
def checkIp (ep : Side) (s : IpSpec.Machine) :
    (e : IpLabel) → Option { t // IpMove ep s e t }
  | (.packet4 p .unicast, [.deliver observed], []) =>
    if ok : ListenerPacket ep p ∧ s.controls.isEmpty ∧ s.errors.isEmpty ∧ observed = delivery ep p then
      some ⟨s.deliver observed, by
        rw [ok.2.2.2]
        exact listener_handoff s ok.1 (by simpa using ok.2.1) (by simpa using ok.2.2.1),
        by simp [IpSpec.Machine.deliver]⟩
    else none
  | (.releaseDelivery d, [], []) =>
    if ok : s.delivered[s.delivered.idxOf d]? = some d then
      some ⟨s.forgetDelivery (s.delivered.idxOf d), .releaseDelivery s d _ ok,
        by simp [IpSpec.Machine.forgetDelivery]⟩
    else none
  | (.send req, [], [⟨hop,p⟩]) =>
    let bs := req.payload
    if ok : req = request ep bs ∧ FitsSend ep s bs ∧ IpSpec.Emits4 s (request ep bs) p ∧
        hop = addrBytes (peer ep) then
      some ⟨sent ep s bs p, by simpa only [← ok.1] using ip_send ok.2.1 ok.2.2.1,
        by simp [sent, ok.2.2.2]⟩
    else none
  | _ => none

def linkPacket (ep : Side) (p : Bytes) : StackBoundary.Packet4 :=
  ⟨addrBytes ep, addrBytes (peer ep), p⟩

def arp (ep : Side) : LinkEngineSpec.ArpPacket :=
  ⟨1,2048,2,mac (peer ep),addrBytes (peer ep),mac ep,addrBytes ep⟩

end EndToEnd.Http.Transport
