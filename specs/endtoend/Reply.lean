import Ingress

namespace EndToEnd.Reply
open DnsEngine DnsEngine.Interface DnsEngine.Satisfiable
open Ingress UdpClosed Aeneas Aeneas.Std

/-- Select the proved uncompressed encoding for this authoritative answer.
Other outputs use the existing specification witness's writer. -/
noncomputable def host : DnsEngine.Interface.Host := by
  classical
  exact { modelHost with write := fun o =>
    if o = serverResponse then some (serverRoute, wwwAnswerBytes)
    else if o = formErrOut then some (serverRoute, formErrBytes) else modelHost.write o }

theorem host_laws : Obligations modelEngine host := by
  classical
  refine { model_obligations with writeSound := ?_, writeComplete := ?_ }
  · intro o w
    by_cases eq : o = serverResponse
    · subst o
      simp only [host, ite_true, Option.some.injEq]
      rintro rfl
      exact ⟨rfl, serverResponse_writes⟩
    · by_cases bad : o = formErrOut
      · subst o
        simp only [host, eq, ite_false, ite_true, Option.some.injEq]
        rintro rfl
        exact ⟨rfl, formErrOut_writes⟩
      · simpa [host, eq, bad] using model_obligations.writeSound o w
  · intro o possible
    by_cases eq : o = serverResponse
    · simp [host, eq]
    · by_cases bad : o = formErrOut
      · subst o
        simp [host, eq]
      · simpa [host, eq, bad] using model_obligations.writeComplete o possible

def commandFor (bytes : Bytes) : UdpSpec.Send :=
  { binding := socket, destination := agentAddress, destinationPort := 50000
    payload := DnsLayers.octets bytes }

def command := commandFor wwwAnswerBytes

def outgoing := UdpSpec.outgoing command serverAddress

def requestFor (bytes : Bytes) : StackBoundary.IpSend :=
  { ipv6 := false, source := listener.addr, destination := peer.addr, protocol := 17, tos := 0
    hopLimit := none, dontFragment := false, options := [], payload := (UdpSpec.outgoing (commandFor bytes) serverAddress).bytes.map UdpSpec.toU }

def request := requestFor wwwAnswerBytes

theorem dns_writes :
    (modelEngine.run (modelEngine.start modelConfig) serverInputs).1 =
      [none, none, none, some serverResponse] ∧
    host.write serverResponse = some (serverRoute, wwwAnswerBytes) ∧
    DnsLayers.destination serverResponse wwwAnswerBytes = some (.udp command) := by
  classical
  exact ⟨serverRun host_laws, by simp [host], rfl⟩

theorem ip_below : UdpSpec.IpBelow [serverAddress] services := by
  constructor
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    decide
  · intro remote tos a picked
    cases remote <;> simp [services, UdpSpec.Address.isV4] at picked
    subst a
    exact ⟨by simp, rfl⟩

theorem profile_lookups :
    IpSpec.SourceChoice ipConfig false (some listener.addr) ∧
    IpSpec.maxSizes ipConfig IpSpec.RfcExamples.start listener.addr peer.addr 0 false =
      .sizes (services.maxSizes serverAddress agentAddress 0).1
        (services.maxSizes serverAddress agentAddress 0).2 := by
  refine ⟨?_, rfl⟩
  unfold IpSpec.SourceChoice IpSpec.Assignable
  decide +kernel

/-- Set the ID before the checksum. The reply has the bytes from the translated
UDP send as its payload. -/
def packetFor (bytes : Bytes) (id : UInt8) : Bytes :=
  let request := requestFor bytes
  FictionetSpec.Ip.withChecksum
    [69,0,0,(20 + request.payload.length).toUInt8,0,id,0,0,64,17,0,0,192,0,2,53,192,0,2,7] 10 ++
    request.payload

def packet := packetFor wwwAnswerBytes

set_option maxRecDepth 8192 in
theorem agent_answer (id : UInt8) (used : id = 1 ∨ id = 3) : AnswerPacket (packet id) := by
  rcases used with rfl | rfl <;>
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, _, (⟨53, 50000, 54, 32958⟩ : Udp.Header),
      wwwAnswer, rfl, ?_, rfl, rfl, ?_, wwwAnswer_responseTo, ?_, wwwAddress, ?_,
      DnsEngine.Satisfiable.sameRR_refl _⟩
  all_goals first
    | rfl
    | (unfold IpSpec.WellFormed4 FictionetSpec.Ip.ChecksumVerifies; decide +kernel)
    | (rw [wwwAnswer_eq]; decide +kernel)

#print axioms profile_lookups
#print axioms agent_answer
end EndToEnd.Reply
