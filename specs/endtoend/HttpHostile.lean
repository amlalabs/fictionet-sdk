import HttpPhysical
import HttpTranslated
import HttpWiring
import Http1ByteStreamFacts

namespace EndToEnd.Http
open Transport

/-- The generalized inbound IPv4 profile accepts unicast Ethernet frames at
this MAC. IP's total length removes type-frame padding. -/
abbrev framePacket := ipv4Envelope

theorem frame_addressed (h : framePacket ep wire = some p) :
    ∃ f body, Link.Eth.decode wire = .ok f ∧
      LinkEngineSpec.Interface.Addressed (linkStart ep) f ∧
      f.payload = .typed 2048 body ∧ IpSpec.datagram4 body = p := by
  cases decoded : Link.Eth.decode wire with
  | error err => simp [framePacket,ipv4Envelope,decoded] at h
  | ok f =>
    by_cases dest : f.dst.toList = mac ep
    · cases payload : f.payload with
      | llc data => simp [framePacket,ipv4Envelope,decoded,dest,payload] at h
      | typed k data =>
        by_cases ipv4 : k = 2048
        · subst k
          refine ⟨f,data,rfl, .inl ?_, payload, ?_⟩
          · apply Vector.toList_inj.mp
            exact dest.trans (by cases ep <;> rfl)
          · simpa [framePacket,ipv4Envelope,decoded,dest,payload] using h
        · simp [framePacket,ipv4Envelope,decoded,dest,payload,ipv4] at h
    · simp [framePacket,ipv4Envelope,decoded,dest] at h

theorem from_agent (wire : Bytes) (ip : IpSpec.Machine) (tcp : TcpSpec.Host)
    (src : TcpSpec.IssSource) (controls : ip.controls = []) (errors : ip.errors = []) :
    capture ⟨0,.ingress [wire]⟩ = [.attempt 0 wire] ∧
    ((∀ p, framePacket .server wire = some p → ¬ ListenerPacket .server p) ∨
      ∃ p, framePacket .server wire = some p ∧
        IpSpec.Transition (ipCfg .server) ip (.packet4 p .unicast) (ip.deliver (delivery .server p)) ∧
        let d := delivery .server p
        ((∃ err, TcpProtoSpec.decode (network d) d.payload = .error err ∧ receiveTcp src tcp d = tcp) ∨
          ∃ seg, TcpProtoSpec.decode (network d) d.payload = .ok seg ∧
            TcpProtoSpec.Received (network d) d.payload (.accept seg) ∧
            TcpCalled src tcp (.receive (incoming d seg) {}) (receiveTcp src tcp d))) := by
  refine ⟨rfl,?_⟩
  cases h : framePacket .server wire with
  | none => exact .inl (by simp)
  | some p =>
    by_cases accepted : ListenerPacket .server p
    · exact .inr ⟨p,rfl,listener_handoff ip accepted controls errors,listener_receive tcp src .server p⟩
    · exact .inl (by simpa using accepted)

namespace Listener
open Aeneas Aeneas.Std Result
open Control.Engine fictionet_engine_http1

/-- The pull transfers the service's next range only if the real HTTP slot
has room and this copy fits both translated size limits. The caller retains
the provider state on every deferred pull. -/
def pollOwned (c : ByteStream.Service.Config) (lower : ByteStream.Service.State) (s : Runtime) :
    Result (ByteStream.Service.State × Runtime) :=
  Aeneas.Std.bind (rules.Http1.room_below refBuf mutBuf cloneBuf fields knowledge clock s) fun room =>
    if room then
      match ByteStream.Service.call c lower .pull with
      | (.event (some (.data r)),next) =>
        if fits : r.bytes.length ≤ Usize.max then
          let span := range (Control.sliceOf r.bytes fits)
          if (OctetsProofs.length span).val ≤ s.config.stream_segment.val ∧
              OctetsProofs.backing id span ≤ s.config.stream_backing.val then
            Aeneas.Std.bind (rules.Http1.take_below refBuf mutBuf cloneBuf fields knowledge clock s (.Data span))
              fun t => ok (next,t)
          else ok (lower,s)
        else ok (lower,s)
      | _ => ok (lower,s)
    else ok (lower,s)

theorem full_preserves (c : ByteStream.Service.Config) (lower : ByteStream.Service.State) (s : Runtime)
    (full : rules.Http1.room_below refBuf mutBuf cloneBuf fields knowledge clock s = ok false) :
    pollOwned c lower s = ok (lower,s) := by simp [pollOwned,full]

theorem receives_owned (c : ByteStream.Service.Config) (lower next : ByteStream.Service.State)
    (s : Runtime) (r : HttpSpec.ByteStream.Range)
    (room : rules.Http1.room_below refBuf mutBuf cloneBuf fields knowledge clock s = ok true)
    (pulled : ByteStream.Service.call c lower .pull = (.event (some (.data r)),next))
    (fits : r.bytes.length ≤ Usize.max) :
    let span := range (Control.sliceOf r.bytes fits)
    (OctetsProofs.length span).val ≤ s.config.stream_segment.val →
    OctetsProofs.backing id span ≤ s.config.stream_backing.val →
    pollOwned c lower s = ok (next,{ s with segment := some ⟨span,0#usize⟩ }) := by
  intro span visible backing
  have accepted := Http1EngineProofs.room_accepts_data refBuf mutBuf cloneBuf fields knowledge clock
    id (fun _ => rfl) s span room visible backing
  dsimp only [span] at visible backing accepted ⊢
  simp [pollOwned,room,pulled,fits,visible,backing,accepted]

#print axioms receives_owned
end Listener
#print axioms from_agent
end EndToEnd.Http
