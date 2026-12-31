import IpLayer.Top.Routed.Longest6
import IpLayer.Lemmas.V6.Icmp.V6Told
import IpLayer.Top.AsksEcho6
import IpLayer.Top.Routed.Arrival6
import IpLayer.Top.Routed.Room6

/-! # An ICMPv6 message is delivered (`v6::deliver`)

An Echo Request asks for a place in the ring of owed messages. When the ring is full, the messages at its head that no
longer fit their paths go first; when it is full still, the packet goes unanswered. Any other message goes on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerFrontFitting IpLayerAcceptance.Runs IpLayerId4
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
        if U32.max < header.end.val then ok (fictionet_core.layer.Arrival.Done, host)
        else
          let reads := fun host => do
            let (now1, host1) ← Host.tick mem host now
            v6.icmp mem host1 now1 false p
          if asks then do
            let (room, host1) ← Host.room_for_answer mem host now
            if room then reads host1 else ok (fictionet_core.layer.Arrival.Done, host1)
          else reads host := by
  have most : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
    rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
  obtain ⟨asks, run, means⟩ := asks_echo6 decode upper
  refine ⟨asks, means, ?_⟩
  split
  · rename_i long
    unfold v6.deliver
    rw [upper]
    simp only [lift, bind_ok, gt_iff_lt, UScalar.lt_equiv, most, long, ↓reduceIte]
  · rename_i short
    exact v6_deliver_icmp mem host now link upper (by rwa [gt_iff_lt, UScalar.lt_equiv, most]) run

variable {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- **An ICMPv6 message is delivered**, with room for an answer to an Echo Request, or the ring is full
though every frame at its head that is too long for its path has gone. -/
theorem RoutedAt.deliver6 (at_ : RoutedAt mem c₀ h s st)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper 58#u8 offset)
    (short : ¬ U32.max < header.end.val) (again : callNow now = now) (reached : s.host.now.val ≤ now.val) :
    (∃ host q, Quiet6 mem c₀ h now s st host q ∧ host.now = now ∧ q.aged = now.val ∧
        (AsksEcho6 (wire p.val) offset.val → q.messages < q.ring) ∧
        v6.deliver mem s.host now header link false p = v6.icmp mem host now false p) ∨
      ∃ host q, Quiet6 mem c₀ h now s st host q ∧ AsksEcho6 (wire p.val) offset.val ∧
        q.ring ≤ q.messages ∧ LeftOwed mem s.host now ∧ (host.now = s.host.now ∨ host.now = now) ∧
        v6.deliver mem s.host now header link false p = ok (.Done, host) := by
  obtain ⟨asks, means, run⟩ := deliver_icmp6 (mem := mem) (host := s.host) (now := now) (link := link) decode upper
  rw [run, ite_eq_right short, ← means]
  exact at_.makes_room again reached (asks = true) (fun host => ok (.Done, host)) fun now host => v6.icmp mem host now false p

/-- **The event of an accepted ICMPv6 message** after them. Its messages go by the static router `router`, if there is
one. -/
theorem Quiet6.answered {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {s0 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (quiet : Quiet6 mem c₀ h now s st host q) (at_ : RoutedAt mem c₀ h s st)
    (redirect : redirOf s.host = redirOf s0.host) (idle : (hostIds s0.host).Idle (hostIds s.host))
    (message : Message6 p header offset)
    (accepted : Accepted6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val) 58 offset.val)
    {group : Bool} {out : Host.Upward} {act : Icmp6Action} {owe : List StackBoundary.Frame} {router : Option U128}
    {estimates : List PathEntry} {fragmented : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    (selected : ∀ gw, router = some gw →
      ∃ dst, LongestPrefixRoute6 (h.routes6.map toSpecRoute6) dst now.val (some gw.bv))
    (step : Whole.Step (hostConfigTaking (hostConfigWithStatic h.host none router) (st.takenFor6 c₀ now (wire p.val)))
      ipChoices q (.icmp6 now.val (wire p.val) group out act owe)
          { q with owed := q.owed ++ owe, sent6Frag := fragmented, paths := { q.paths with paths := estimates } })
    (told : let cfg := hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))
      let answer : PathKey := ⟨true, destination6 (wire p.val), source6 (wire p.val), 0⟩
      EchoRequest6 cfg (wire p.val) →
        (owe = [] ↔ EchoDrop6 cfg q (∃ hop, OrderedFirstHopWithStatic cfg h.routes4 h.routes6 q.paths q.aged answer hop)
          (wire p.val)))
    (goes : ∀ f ∈ owe, OrderedFirstHopWithStatic (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) h.routes4
      h.routes6 q.paths q.aged (if byteAt f.bytes 0 / 16 = 6 then key6 f.bytes else key4 f.bytes) f.nextHop)
    (left : RoutedAt mem c₀ h { s with host := host' } { st with q := { q with owed := q.owed ++ owe, sent6Frag := fragmented, paths := { q.paths with paths := estimates } } })
    (kept : redirOf host' = redirOf host) (ids : hostIds host' = hostIds host) (late : host'.now = now) :
    Answered6 mem c₀ h now s0 st (.icmp6 now.val (wire p.val) group out act owe) (st.takenFor6 c₀ now (wire p.val)) router
      { st with q } { s with host := host' }
          { st with q := { q with owed := q.owed ++ owe, sent6Frag := fragmented, paths := { q.paths with paths := estimates } } } := by
  have taken := quiet.taken at_ now (wire p.val)
  have there : destination6 (wire p.val) = natBytes 16 header.destination.val := by
    rw [destination6_eq _ (by simpa [wire_length] using message.long), message.destination]
  have moved := routedEv_step (c₀ := c₀) (st := { st with q }) (now := now) (router := router)
    (ev := .icmp6 now.val (wire p.val) group out act owe) there (by not_sets_host) id rfl (fun _ => .inr rfl)
    (at_.longest6 selected) (by rw [taken, quiet.left.host]; exact step)
  obtain ⟨before, run, between, -⟩ := quiet.first
  refine ⟨⟨before, by rw [ids]; exact run.after idle, between, .inr late⟩,
    ⟨by rw [taken] at moved; exact moved, ?_, ?_⟩, left, ⟨rfl, quiet.same⟩,
    kept.trans (quiet.redirect.trans redirect)⟩
  · unfold Reasoned6
    rw [← taken, routedEv_rule, taken, quiet.left.host]
    simp only [routedEv_seen]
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
    refine ⟨q.aged, .inl ⟨rfl, rfl⟩, ?_⟩
    rw [quiet.left.host]
    simp only [routedEv_seen]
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
      ∃ s1 host q, RoutedAt mem c₀ h s1 st ∧ redirOf s1.host = redirOf s.host ∧ (hostIds s.host).Idle (hostIds s1.host) ∧
        Message6 p header offset ∧ Accepted6 (hostConfigTaking h.host taken) (wire p.val) 58 offset.val ∧
        Quiet6 mem c₀ h (callNow now) s1 st host q ∧
        ((host.now = callNow now ∧ q.aged = (callNow now).val ∧
            (AsksEcho6 (wire p.val) offset.val → q.messages < q.ring) ∧
            arrives = do
              let (a, host) ← v6.icmp mem host (callNow now) false p
              ok (a, { s1 with host })) ∨
          (AsksEcho6 (wire p.val) offset.val ∧ q.ring ≤ q.messages ∧
            LeftOwed mem s.host (callNow now) ∧ (h.routes6 = [] ∧ host.now = s.host.now ∨ host.now = callNow now) ∧
            arrives = ok (.Done, { s1 with host }))) := by
  intro arrives taken
  rcases at_.arrive_decoded6 now forward group decode (by rw [upper]; nofun) with dropped |
    ⟨s1, at1, clock, reached, redirect, idle, waits, addressed, -, called⟩
  · exact .inl dropped
  rw [upper] at called
  dsimp only at called
  by_cases long : U32.max < header.end.val
  · obtain ⟨_, -, run⟩ := deliver_icmp6 (mem := mem) (host := s1.host) (now := callNow now)
      (link := if group then .Multicast else .Unicast) decode upper
    rw [run, ite_eq_left long, bind_ok] at called
    obtain ⟨st0, answered⟩ := at1.long6 clock redirect idle group decode upper long
    exact .inl ⟨s1, st0, called, answered⟩
  have again : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
  have accepted := accepted6_taking.mpr ⟨(decode6_readback p header decode).1, addressed, walked_of_decode decode upper⟩
  have message : Message6 p header offset := .of_decode decode upper (by omega)
  rcases at1.deliver6 (p := p) (link := if group then .Multicast else .Unicast) decode upper long again reached with
    ⟨host, q, quiet, time, aged, room, run⟩ | ⟨host, q, quiet, asks, full, left, late, run⟩
  · exact .inr ⟨s1, host, q, at1, redirect, idle, message, accepted, quiet,
      .inl ⟨time, aged, room, called.trans (by rw [run])⟩⟩
  · exact .inr ⟨s1, host, q, at1, redirect, idle, message, accepted, quiet,
      .inr ⟨asks, full, waits left,
        late.elim (fun same => clock.imp (fun stays => ⟨stays.1, same.trans stays.2⟩) same.trans) .inr,
        called.trans (by rw [run, bind_ok]; rfl)⟩⟩

end IpLayerTop
