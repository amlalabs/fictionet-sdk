import IpLayer.Lemmas.Id4.IdsOwe
import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.V4.Echo.EchoAnswer
import IpLayer.Top.Routed.PathRoom4
import IpLayer.Top.Runs.TakenState
import IpLayer.Lemmas.Host.SendsFrom4

/-! # IP layer proofs: V4 Echo

`v4_echo_spec`: what `v4::echo` leaves on a host without static routes, read off `v4_echo_answer`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The result of an Echo reply path for `w`, including the host frame and the frames owed. -/
structure V4EchoPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (w : List UInt8) (link : StackBoundary.LinkCast) (t : Nat)
    (r : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : r = ok h'
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  outcome : (s.host.icmp.len.val = s.host.icmp.count.val ∧
         IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) [] (IpLayerId4.hostIds h') ∧
         IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ act owe,
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths q.pmtu4 (emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 - 20) w link act owe q.paths ∧
          IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h') ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })

/-- IPv4 Echo replies directly to an admitted request, discards forbidden targets,
or leaves an unrouteable reply unqueued. The learned estimates are `aged` to the host's clock. -/
theorem v4_echo_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (aged : q.aged = s.host.now.val) {h : fictionet_proto_ip.ipv4.Header}
    {req : fictionet_proto_ip.icmp.Echo}
    {p : Slice U8} {link : StackBoundary.LinkCast}
    (asked : EchoAsked (hostOf c e4 e6 g4 g6) e4 (wire p.val) link h req) (t : Nat) :
    ∃ h', V4EchoPost mem c e4 e6 g4 g6 s q (wire p.val) link t (v4.echo mem s.host h req p) h' := by
  have table := hinv.addr4
  obtain ⟨_, read, fits, same⟩ := hinv.addr4
  have routed := RoutedInv.of_ipInv hinv
  obtain ⟨_, path, least, limited⟩ := routed.path_limit4 aged h.source
  have plain (cfg : HostConfig) : hostConfigTaking (hostConfigWithStatic cfg none none) {} = cfg :=
    hostConfigTaking_none cfg
  obtain ⟨h', run, outcome⟩ := v4_echo_answer (sel := none) (address := {}) (paths := q.paths) hinv.memLaws hinv.cfgEq
    hinv.cfgOk.hop_limit_pos hinv.owed hinv.icmpSizeMtu routed.holds_longest4 hinv.icmpSizeMax hinv.icmpCountHalf table
    (by rw [hostConfigTaking_none]; exact asked)
    (IpLayerSendsFrom.sends_from4_local mem s.host read fits same ((local4_hostOf_iff c e4 e6 g4 g6 _).mp asked.own))
    path least limited (next_hop4_of_inv hinv _ _) (fun none_ => by
      have first := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths h.destination h.source 0#u8
      rw [none_] at first
      rw [plain]; exact first) t
  rw [plain] at outcome
  rcases outcome with ⟨rfl, answer⟩ | ⟨_, owe, sent, outcome⟩
  · exact ⟨_, run, rfl, rfl, .inr ⟨_, _, answer, .undrawn (.refl _) (by simp), by simpa using hinv⟩⟩
  · have inv := sent.ip_inv hinv
    have ids := sent.ids hinv.owed hinv.ident4Key hinv.nowBelowMax
    refine ⟨h', run, by rw [sent.kept], by rw [sent.kept], outcome.imp (fun ⟨none_, full⟩ => ⟨full, none_ ▸ ids, ?_⟩)
      fun ⟨act, answer⟩ => ⟨act, owe, answer, ids, inv⟩⟩
    simpa [none_] using inv

end IpLayerV4
