import IpLayer.Lemmas.V6.Icmp.EchoPathRead
import IpLayer.Top.Inside.Accept6
import IpLayer.Top.Routed.Deliver6
import IpLayer.Top.Routed.Ticks4
import IpLayer.Top.Routed.Transport6
import FictionetLayerIp.Groups.v6_arrive_local

/-! # An IPv6 packet of the host arrives inside

`v6.arrive_local` takes a packet that the host sent to an address of its own. What becomes of it is a step of
the rules inside the host. The messages owed to the host itself include neither
an Echo Request nor a Packet Too Big, so only the clock moves. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {offset : Usize}

/-- An ICMPv6 message hands no datagram to a transport. -/
private theorem icmp6_no_transport {cfg : HostConfig} {q' : Whole.State} {t : Nat} {w : List UInt8} {group : Bool}
    {out : Host.Upward} {act : Icmp6Action} {owe : List StackBoundary.Frame} {n : U8}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    (step : Whole.Step cfg ipChoices q (.icmp6 t w group out act owe) q')
    (read : ReadUp6 (.Upward (.Transport n d)) (.upward out)) : False := by
  cases out with
  | transport =>
    obtain ⟨_, _, _, facts⟩ := step_icmp6_facts step
    have recv := facts.upward
    cases act <;> first | exact recv | cases recv
  | _ => exact read

/-- **A whole packet with an upper layer, no Echo Request or Packet Too Big.** -/
theorem RoutedInv.arrive_local6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper protocol offset) (short : header.end.val ≤ U32.max)
    (quiet : protocol = 58#u8 → byteAt (wire p.val) offset.val ≠ 128 ∧ byteAt (wire p.val) offset.val ≠ 2) :
    let t := max (callNow now).val s.host.now.val
    let cfg := insideHost (hostConfigTaking (hostOf c e4 e6 g4 g6) ((hostView c e4 e6 r4 r6 s.host).taken header.destination))
    ∃ a host ev out, v6.arrive_local mem s.host now p = ok (a, host) ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q ∧ redirOf host = redirOf s.host ∧ host.ident4 = s.host.ident4 ∧
      Whole.Step cfg ipChoices q ev q ∧
      (ev = .recv6 (wire p.val) false out ∧ host = s.host ∨
        host.now.val = t ∧ ∃ act, ev = .icmp6 t (wire p.val) false out act []) ∧
      (a = .Done ∧ out = .none ∨ ∃ u, a = .Up u ∧ ReadUp6 u (.upward out) ∧
        ∀ {n d}, u = .Upward (.Transport n d) → n = protocol ∧ protocol ≠ 58#u8 ∧ (d.link = .Unicast ∧
          wire d.packet.val = (wire p.val).take (limit6 (wire p.val))) ∧ destination6 (wire d.packet.val) = destination6 (wire p.val) ∧
          ∃ position, Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) ((hostView c e4 e6 r4 r6 s.host).taken
            header.destination)) (wire d.packet.val) protocol.val position) ∧
      (ev = .recv6 (wire p.val) false .none ∧ Silent6 cfg q (wire p.val) ∨
        ev ≠ .recv6 (wire p.val) false .none ∧ ¬ Dropped6 cfg q.loopback (wire p.val) ∧ ¬ EchoRequest6 cfg (wire p.val)) := by
  intro t cfg
  obtain ⟨whole, ends, -, from_, to_, -, -⟩ := decode6_readback p header decode
  obtain ⟨good, ours, source, mine, meant⟩ := inv.ends6 whole.1 from_ to_
  have run : v6.arrive_local mem s.host now p =
      if good = true ∧ ours = true then v6.deliver mem s.host now header .Unicast false p else ok (.Done, s.host) := by
    unfold v6.arrive_local
    have same : { header with tail := .Upper protocol offset } = header := by rw [← upper]
    cases good <;> cases ours <;> simp [decode, source, mine, upper, same]
  rw [run]
  split
  swap
  · rename_i foreign
    exact ⟨_, _, _, .none, rfl, inv, rfl, rfl, recv6_silent (fun _ _ is => foreign (meant.mp is.2.1))
      fun _ input => (foreign (meant.mp input.2.1)).elim, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩,
      .inl ⟨rfl, .inl (.inr (.inr (.inl (.inl fun here => foreign (meant.mp here)))))⟩⟩
  rename_i both
  have accepted := accepted6_taking.mpr ⟨whole, meant.mpr both, walked_of_decode decode upper⟩
  have within := accepted6_inside.mpr accepted
  have kept : ¬ Dropped6 cfg q.loopback (wire p.val) := by
    rw [inv.loopback]
    refine within.not_dropped ?_
    have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    omega
  by_cases icmp : protocol = 58#u8
  · subst icmp
    obtain ⟨asks, asked, means⟩ := asks_echo6 decode upper
    have silent : asks = false := Bool.eq_false_iff.mpr fun is => (quiet rfl).1 (means.mp is).1
    have message : Message6 p header offset := .of_decode decode upper short
    obtain ⟨_, -, delivers⟩ := inv.deliver_icmp6 now .Unicast message.toPlaced6 upper asked
    obtain ⟨time, host, tick⟩ := host_tick_val mem s.host now
    have below := inv.nowBelowMax
    have value := tick.eff_val
    have none_ : Reports mem host cfg q time header offset p (fun after paths => after = host ∧ paths = q.paths) := by
      intro mtu _ read
      have type := (packet_too_big_type read).1
      simp only [icmpType, byteAt, slice, List.getElem?_take, List.getElem?_drop, Nat.add_zero] at type
      split at type
      · exact absurd type (quiet rfl).2
      · cases type
    obtain ⟨a, out, act, _, _, told, ⟨rfl, rfl⟩, step, up⟩ := v6_icmp_told mem (cfg := cfg) (fun _ => rfl) host q
      time false message within (.inl (quiet rfl).1) ⟨rfl, rfl⟩ none_
    obtain rfl := tick.host_eq
    have late : time.val = t := by rw [value]; show _ = max _ _; rw [callNow_val, max_comm]
    rw [late] at step
    dsimp only at delivers
    rw [delivers, silent, ite_eq_right (by simp)]
    refine ⟨a, _, _, out, by simpa [tick.run] using told, inv.withNow (now := time) (by omega) (by omega), rfl, rfl, step, .inr ⟨late, act, rfl⟩, ?_,
      .inr ⟨nofun, kept, within.not_echo (quiet rfl).1⟩⟩
    cases a with
    | Done => exact .inl ⟨rfl, up⟩
    | Up above => exact .inr ⟨above, rfl, up, fun is => by subst is; exact (icmp6_no_transport step up).elim⟩
    | Held | Refused _ => exact up.elim
  · rw [deliver_transport6 upper icmp, ite_eq_right (by omega)]
    obtain ⟨d, record, up, received, read, packet⟩ := transport_taking (link := .Unicast) inv.cfgOk
      (fun _ named => by obtain ⟨same, takes, -⟩ := IpAdmissionView.taken_v6 named; exact same ▸ takes6_unicast takes)
      decode upper icmp short accepted
    simp only [bne_self_eq_false] at received
    rw [up, bind_ok]
    refine ⟨_, _, .recv6 (wire p.val) false _, _, rfl, inv, rfl, rfl, ⟨.inl ⟨recv6_inside.mpr received, fun ⟨_, is⟩ => ?_,
      fun position kept => (Whole.Accepted6.not_fragment within position kept).elim⟩, rfl⟩, .inl ⟨rfl, rfl⟩, .inr ⟨_, rfl, read, fun is => by cases is; exact ⟨rfl, icmp, packet⟩⟩,
      .inr ⟨nofun, kept, fun ⟨_, here, _⟩ => icmp (UScalar.eq_of_val_eq (Walk.upper.inj (within.2.2.symm.trans here)).1)⟩⟩
    exact icmp (UScalar.eq_of_val_eq (Walk.upper.inj (accepted.2.2.symm.trans (accepted6_inside.mp is).2.2)).1)

end IpLayerTop
