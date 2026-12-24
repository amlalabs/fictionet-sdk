import IpLayer.Lemmas.V6.Icmp.V6AsksEcho
import IpLayer.Lemmas.V6.Icmp.V6Told
import IpLayer.Top.Routed.Arrival6
import IpLayer.Top.Routed.Room6

/-! # An ICMPv6 message is delivered (`v6::deliver`)

An Echo Request asks for a place in the ring of owed messages. When the ring is full, the messages at its head that no
longer fit their paths go first; when it is full still, the packet goes unanswered. Any other message goes on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerFrontFitting IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {p : Slice U8} {link : fictionet_interface_packets.LinkCast}
  {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}

/-- The message at `offset` is an Echo Request with no error in it. -/
def AsksEcho6 (p : List UInt8) (offset : Nat) : Prop :=
  byteAt p offset = 128 ∧ ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p))
    (slice p offset (limit6 p - offset)) e

/-- `v6::deliver` of an ICMPv6 message. -/
theorem deliver_icmp6
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper 58#u8 offset) :
    ∃ asks : Bool, (asks = true ↔ AsksEcho6 (wire p.val) offset.val) ∧
      v6.deliver mem host now header link false p =
        if U32.max < header.end.val then ok (.Done, host)
        else if asks = true ∧ host.icmp.count.val ≤ host.icmp.len.val then (do
          let host1 ← Host.settle_owed mem host now
          if host1.icmp.count.val ≤ host1.icmp.len.val then ok (.Done, host1)
          else do
            let (now1, host2) ← Host.tick mem host1 now
            v6.icmp mem host2 now1 false p)
        else (do
          let (now1, host1) ← Host.tick mem host now
          v6.icmp mem host1 now1 false p) := by
  have most : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
    rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
  obtain ⟨whole, limit, inside, source, destination, -, -⟩ := decode6_readback p header decode
  obtain ⟨asks, run, means⟩ := v6_asks_echo_spec header offset p (by simpa [wire_length] using whole.1)
    (decode6_upper_inside decode upper).2 inside source destination limit
  refine ⟨asks, means, ?_⟩
  unfold v6.deliver
  rw [upper]
  simp only [lift, bind_ok, gt_iff_lt, ge_iff_le, UScalar.lt_equiv, UScalar.le_equiv, most]
  split
  · rfl
  rw [ite_eq_left (show (58#u8 : U8) = v6.ICMP6 by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl), run]
  by_cases full : host.icmp.count.val ≤ host.icmp.len.val <;>
    simp only [full, and_true, and_false, ↓reduceIte, bind_ok, Bool.false_eq_true]

variable {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- **An ICMPv6 message is delivered**, with room for an answer to an Echo Request, or the ring is full and nothing is
left to drop from it. -/
theorem RoutedAt.deliver6 (at_ : RoutedAt mem c₀ h s st)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper 58#u8 offset)
    (short : ¬ U32.max < header.end.val) (again : callNow now = now) (reached : s.host.now.val ≤ now.val) :
    (∃ host q, Quiet6 mem c₀ h now s st host q ∧ host.now = now ∧ q.aged = now.val ∧
        (AsksEcho6 (wire p.val) offset.val → q.owed.length < q.ring) ∧
        v6.deliver mem s.host now header link false p = v6.icmp mem host now false p) ∨
      ∃ host, Quiet6 mem c₀ h now s st host st.q ∧ AsksEcho6 (wire p.val) offset.val ∧
        st.q.ring ≤ st.q.owed.length ∧ LeftOwed mem s.host now ∧
        v6.deliver mem s.host now header link false p = ok (.Done, host) := by
  obtain ⟨asks, means, run⟩ := deliver_icmp6 (mem := mem) (host := s.host) (now := now) (link := link) decode upper
  rw [run, ite_eq_right short, ← means]
  exact at_.makes_room again reached _ _ _

/-- **The event of an accepted ICMPv6 message** after them. Its messages go by the static router `router`, if there is
one. -/
theorem Quiet6.answered {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {s0 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (quiet : Quiet6 mem c₀ h now s st host q) (at_ : RoutedAt mem c₀ h s st)
    (redirect : redirOf s.host = redirOf s0.host) (message : Message6 p header offset)
    (accepted : Accepted6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val) 58 offset.val)
    {group : Bool} {out : Host.Upward} {act : Icmp6Action} {owe : List StackBoundary.Frame} {router : Option U128}
    (selected : ∀ gw, router = some gw →
      ∃ dst, LongestPrefixRoute6 (h.routes6.map toSpecRoute6) dst now.val (some gw.bv))
    (step : Whole.Step (hostConfigTaking (hostConfigWithStatic h.host none router) (st.takenFor6 c₀ now (wire p.val)))
      ipChoices q (.icmp6 now.val (wire p.val) group out act owe) { q with owed := q.owed ++ owe })
    (told : let cfg := hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))
      let answer : PathKey := ⟨true, destination6 (wire p.val), source6 (wire p.val), 0⟩
      EchoRequest6 cfg (wire p.val) →
        (owe = [] ↔ EchoDrop6 cfg q (∃ hop, OrderedFirstHopWithStatic cfg h.routes4 h.routes6 q.paths q.aged answer hop)
          (min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) answer)) (wire p.val)))
    (goes : ∀ f ∈ owe, OrderedFirstHopWithStatic (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) h.routes4
      h.routes6 q.paths q.aged (if byteAt f.bytes 0 / 16 = 6 then key6 f.bytes else key4 f.bytes) f.nextHop)
    (left : RoutedAt mem c₀ h { s with host := host' } { st with q := { q with owed := q.owed ++ owe } })
    (kept : redirOf host' = redirOf host) :
    Answered6 mem c₀ h now s0 st (.icmp6 now.val (wire p.val) group out act owe) (st.takenFor6 c₀ now (wire p.val)) router
      { st with q } { s with host := host' } { st with q := { q with owed := q.owed ++ owe } } := by
  have taken := quiet.taken at_ now (wire p.val)
  have there : destination6 (wire p.val) = natBytes 16 header.destination.val := by
    rw [destination6_eq _ (by simpa [wire_length] using message.long), message.destination]
  have moved := routedEv_step (c₀ := c₀) (st := { st with q }) (now := now) (router := router)
    (ev := .icmp6 now.val (wire p.val) group out act owe) there (by not_sets_host) id rfl (fun _ => .inr rfl)
    (by dsimp only; rw [at_.routes6]; exact selected) (by rw [taken, quiet.left.host]; exact step)
  refine ⟨quiet.first, ⟨by rw [taken] at moved; exact moved, ?_, ?_⟩, left, ⟨rfl, quiet.same⟩,
    kept.trans (quiet.redirect.trans redirect)⟩
  · unfold Reasoned6
    rw [← taken, routedEv_rule, taken, quiet.left.host]
    dsimp only
    rw [at_.routes4, at_.routes6]
    refine ⟨?_, told⟩
    rw [quiet.left.inv.loopback]
    exact accepted.not_dropped (by
      have := message.bound
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      rw [← message.limit]
      omega)
  · intro ev address rule more owed f member
    rw [← taken, routedEv_rule, taken] at rule
    cases rule
    cases List.append_cancel_left owed
    refine ⟨q.aged, .inl rfl, ?_⟩
    rw [quiet.left.host]
    dsimp only
    rw [at_.routes4, at_.routes6]
    exact goes f member

/-- **A whole IPv6 packet with an ICMPv6 message arrives.** It is dropped, or `v6::icmp` reads the message at the time
of the call, or the ring is full. -/
theorem RoutedAt.arrive_message6 (at_ : RoutedAt mem c₀ h s st) (now : U64)
    (forward : s.host.now.val ≤ (callNow now).val) (group : Bool)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper 58#u8 offset) :
    let arrives := (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group))
    let taken := st.takenFor6 c₀ (callNow now) (wire p.val)
    (∃ s' st0, arrives = ok (.Done, s') ∧
        Answered6 mem c₀ h (callNow now) s st (.recv6 (wire p.val) group .none) taken none st0 s' st0) ∨
      ∃ s1 host q, RoutedAt mem c₀ h s1 st ∧ redirOf s1.host = redirOf s.host ∧
        Message6 p header offset ∧ Accepted6 (hostConfigTaking h.host taken) (wire p.val) 58 offset.val ∧
        (∀ d, taken.v6 = some d → d = header.destination ∧ unicastSource6 d = true) ∧
        Quiet6 mem c₀ h (callNow now) s1 st host q ∧
        ((host.now = callNow now ∧ q.aged = (callNow now).val ∧
            (AsksEcho6 (wire p.val) offset.val → q.owed.length < q.ring) ∧
            arrives = do
              let (a, host) ← v6.icmp mem host (callNow now) false p
              ok (a, { s1 with host })) ∨
          (q = st.q ∧ AsksEcho6 (wire p.val) offset.val ∧ st.q.ring ≤ st.q.owed.length ∧
            LeftOwed mem s.host (callNow now) ∧ arrives = ok (.Done, { s1 with host }))) := by
  intro arrives taken
  obtain ⟨whole, limit, -, from_, to_, -, -⟩ := decode6_readback p header decode
  have walk := walked_of_decode (c := h.config) (e4 := h.addresses4) (e6 := h.addresses6) (g4 := h.groups4)
    (g6 := h.groups6) decode upper
  have there : destination6 (wire p.val) = natBytes 16 header.destination.val := by
    rw [destination6_eq _ whole.1, to_]
  obtain ⟨s1, at1, clock, reached, redirect, waits, called⟩ := at_.arrive6 forward p group
  obtain ⟨good, ours, source, mine, meant⟩ := at1.inv.ends6 whole.1 from_ to_
  rw [← at1.taken6 clock there] at meant
  have silent := at1.silent6 (now := callNow now) clock redirect (p := wire p.val) group there
  by_cases both : good = true ∧ ours = true
  case neg =>
    have foreign := mt meant.mp both
    obtain ⟨st0, answered⟩ := silent
      (fun _ => recv6_silent (fun _ _ accepted => foreign accepted.2.1) fun _ input => (foreign input.2.1).elim)
      (.inl (.inr (.inr (.inl (.inl foreign)))))
    refine .inl ⟨s1, st0, called.trans (v6_arrive_not_ours decode source fun sends => ?_), answered⟩
    rw [mine, Bool.eq_false_iff.mpr fun is => both ⟨sends, is⟩]
  obtain ⟨rfl, rfl⟩ := both
  have called := called.trans (v6_arrive_delivers decode source mine (by rw [upper]; nofun))
  rw [upper] at called
  dsimp only at called
  by_cases long : U32.max < header.end.val
  · obtain ⟨_, -, run⟩ := deliver_icmp6 (mem := mem) (host := s1.host) (now := callNow now)
      (link := if group then .Multicast else .Unicast) decode upper
    rw [run, ite_eq_left long, bind_ok] at called
    have long : 2 ^ 32 ≤ limit6 (wire p.val) := by
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      omega
    obtain ⟨st0, answered⟩ := silent (fun _ => ⟨.inr ⟨rfl, rfl, long⟩, rfl⟩)
      (.inl (.inr (.inr (.inr (.inr (.inr ⟨long, not_stops6_of_decode decode upper⟩))))))
    exact .inl ⟨s1, st0, called, answered⟩
  have again : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
  have names : ∀ d, taken.v6 = some d → d = header.destination ∧ unicastSource6 d = true := by
    intro d named
    rw [show taken = _ from at1.taken6 clock there] at named
    obtain ⟨same, takes, -⟩ := IpAdmissionView.taken_v6 named
    exact ⟨same, same ▸ takes6_unicast takes⟩
  have accepted := accepted6_taking.mpr ⟨whole, meant.mpr ⟨rfl, rfl⟩, walk⟩
  have message : Message6 p header offset := .of_decode decode upper (by omega)
  rcases at1.deliver6 (p := p) (link := if group then .Multicast else .Unicast) decode upper long again reached with
    ⟨host, q, quiet, time, aged, room, run⟩ | ⟨host, quiet, asks, full, left, run⟩
  · exact .inr ⟨s1, host, q, at1, redirect, message, accepted, names, quiet, .inl ⟨time, aged, room, called.trans (by rw [run])⟩⟩
  · exact .inr ⟨s1, host, st.q, at1, redirect, message, accepted, names, quiet,
      .inr ⟨rfl, asks, full, waits left, called.trans (by rw [run, bind_ok]; rfl)⟩⟩

end IpLayerTop
