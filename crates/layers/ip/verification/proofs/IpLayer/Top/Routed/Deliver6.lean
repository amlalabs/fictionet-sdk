import IpLayer.Lemmas.V6.Icmp.V6DeliverIcmp
import IpLayer.Top.Routed.AnswerLost6
import IpLayer.Top.Routed.EchoTold6
import IpLayer.Top.Routed.Longest6
import IpLayer.Lemmas.V6.Icmp.V6Told
import IpLayer.Top.AsksEcho6
import IpLayer.Top.Routed.Arrival6
import IpLayer.Top.Routed.Room6

/-! # An ICMPv6 message is delivered (`v6::deliver`)

An Echo Request asks for a place in the ring of owed messages, and for the octets of the reply. When the ring is full, the messages
at its head that no longer fit their paths go first; when it is full still, the packet goes unanswered. When the memory refuses the
octets, the reply is lost. Any other message goes on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerFrontFitting IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {now : U64} {p : Slice U8} {link : fictionet_interface_packets.LinkCast}
  {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}

/-- The message at `offset` is an Echo Request with no error in it. -/
def AsksEcho6 (p : List UInt8) (offset : Nat) : Prop :=
  byteAt p offset = 128 ∧ ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p))
    (slice p offset (limit6 p - offset)) e

/-- What `v6::message_of` reads of a message with the type octet of an Echo Request. -/
theorem request_reads {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    (message : Message6 p header offset) (request : byteAt (wire p.val) offset.val = 128) :
    let m := slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)
    let error := Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val))) m
    (v6.message_of header offset p = ok none ∧ ∃ e, error e) ∨
      ∃ code echo, v6.message_of header offset p = ok (some (.V6EchoRequest code echo)) ∧ (∀ e, ¬ error e) ∧
        icmp6Meaning m = some (.echoRequest (BitVec.ofNat 8 code.val) (BitVec.ofNat 16 echo.identifier.val)
          (BitVec.ofNat 16 echo.sequence.val) (m.drop 8)) := by
  intro m error
  obtain ⟨read, reads, facts⟩ := v6_message_of_spec header offset p message.long message.fits message.inside
    message.source message.destination message.limit
  cases read with
  | none => exact .inl ⟨reads, facts⟩
  | some read =>
    obtain ⟨clean, -, means⟩ := facts
    have type : ∀ {x}, icmp6Meaning m = some x → icmpType m = 128 := by
      intro x means
      have some_ : 0 < limit6 (wire p.val) - offset.val := by
        by_contra none_
        have : m = [] := by simp [m, slice, Nat.eq_zero_of_not_pos none_]
        rw [this] at means
        simp [icmp6Meaning, icmp6IsKnown, icmpType, byteAt] at means
      simpa [m, icmpType, byteAt, slice, List.getElem?_take, List.getElem?_drop, some_] using request
    dsimp only [m] at type
    cases read with
    | V6EchoRequest code echo => exact .inr ⟨code, echo, reads, clean, means⟩
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ | V6PacketTooBig _ | V6EchoReply _ =>
      have is := type means
      have not_ := type_of_meaning means
      dsimp only at not_
      omega
    | V6Unknown kind _ =>
      have is := type means
      dsimp only at means
      split at means <;>
        (have not_ := type_of_meaning means
         dsimp only at not_
         omega)
    | _ => exact absurd means (icmp6Meaning_ne_none_of_no_error _ _ _ clean)

/-- Such a message in a packet to the host is what the rules call an Echo Request. -/
theorem _root_.IpLayerV6.Message6.asks {cfg : HostConfig} (message : Message6 p header offset) (accepted : Accepted6 cfg (wire p.val) 58 offset.val)
    (asks : AsksEcho6 (wire p.val) offset.val) : Asks6 cfg (wire p.val) := by
  rcases request_reads message asks.1 with ⟨_, e, error⟩ | ⟨_, _, _, clean, means⟩
  · exact absurd error (asks.2 e)
  · exact .inl ⟨accepted.2.1, offset.val, accepted.2.2, accepted.1, clean, _, _, _, _, means⟩

variable {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- **An ICMPv6 message is delivered**, with room for an answer to an Echo Request, or the ring is full though every frame at its
head that is too long for its path has gone, or the memory refused the octets of the answer. -/
theorem RoutedAt.deliver6 (at_ : RoutedAt mem c₀ h s st) (message : Message6 p header offset) (again : callNow now = now)
    (clock : h.routes6 = [] ∨ s.host.now = now) (reached : s.host.now.val ≤ now.val) :
    let run := v6.deliver mem s.host now header link false p
    (∃ host q, Quiet6 mem c₀ h now s st host q ∧ host.now = now ∧ q.aged = now.val ∧
        (AsksEcho6 (wire p.val) offset.val → ReplyRoom6 mem { s with host } q (wire p.val) offset.val) ∧
        run = v6.icmp mem host now false p) ∨
      AsksEcho6 (wire p.val) offset.val ∧ ∃ host q, Quiet6 mem c₀ h now s st host q ∧ (host.now = s.host.now ∨ host.now = now) ∧
        ((q.ring ≤ q.messages ∧ LeftOwed mem s.host now ∧ run = ok (.Done, host)) ∨
          ((st.takenFor6 c₀ now (wire p.val)).v6.isSome = true → now.val = q.aged) ∧ ∃ host' no, ∃ len ≤ (wire p.val).length + 48,
            MessageLost mem h.host host q now now.val false len host' no host.icmp q [] ∧ run = ok (.Done, host')) := by
  obtain ⟨asks, asked, means⟩ := asks_echo6 message.decode message.upper
  obtain ⟨reply, is, run⟩ := at_.inv.deliver_icmp6 now link message.toPlaced6 message.upper asked
  dsimp only
  rw [run]
  dsimp only
  by_cases wanted : asks = true ∧ reply.val ≤ min s.reasm.data_max.val 65535 + 40
  swap
  · obtain ⟨q, tick, quiet, -, aged⟩ := at_.quiet.ticks again reached
    rw [ite_eq_right wanted, tick, bind_ok]
    exact .inl ⟨_, q, quiet, rfl, aged, fun asks short => absurd ⟨means.mpr asks, by dsimp only at short; omega⟩ wanted, rfl⟩
  have asks_ := means.mp wanted.1
  have to_ : destination6 (wire p.val) = natBytes 16 header.destination.val := by
    rw [destination6_eq _ (by simpa [wire_length] using message.long), message.destination]
  obtain ⟨place, host, q, places, quiet, decided, -, waits, late⟩ := at_.makes_place again reached
  obtain ⟨q, quiet, same, aged⟩ := quiet.ages_for at_ (late.elim (fun stays => clock.imp_right stays.trans) .inr) to_
  replace decided : place = decide (q.messages < q.ring) := by rw [decided, same]; rfl
  rw [ite_eq_left wanted]
  rcases quiet.asks_room places decided (len := reply) (by omega) with
    ⟨full, room⟩ | ⟨ring, quiet, free, has, room⟩ | ⟨host', no, lost, room⟩ <;> rw [room, bind_ok]
  · exact .inr ⟨asks_, host, q, quiet, late, .inl ⟨full, waits (decided.trans (decide_eq_false (Nat.not_lt.mpr full))), rfl⟩⟩
  · obtain ⟨q', tick, quiet, same', aged⟩ := quiet.ticks again (late.elim (· ▸ reached) (·.le))
    refine .inl ⟨_, q', quiet, rfl, aged, fun _ _ => by rw [same', ← is]; exact ⟨free, has⟩, ?_⟩
    simp only [Std.uncurry_apply_pair, ↓reduceIte, tick, bind_ok]
  · refine .inr ⟨asks_, host, q, quiet, late, .inr ⟨aged, host', no, reply.val, ?_, lost, rfl⟩⟩
    have := message.limit
    have := message.inside
    have := message.after
    rw [is, show (wire p.val).length = p.length from wire_length _]
    omega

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

/-- **A whole IPv6 packet with an ICMPv6 message arrives.** It is dropped, or its answer is lost, or `v6::icmp` reads the message at
the time of the call, or the ring is full. -/
theorem RoutedAt.arrive_message6 (at_ : RoutedAt mem c₀ h s st) (now : U64)
    (forward : s.host.now.val ≤ (callNow now).val) (group : Bool)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper 58#u8 offset) :
    let arrives := (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group))
    let taken := st.takenFor6 c₀ (callNow now) (wire p.val)
    (∃ s' ev st0 st', arrives = ok (.Done, s') ∧ Answered6 mem c₀ h (callNow now) s st ev taken none st0 s' st' ∧
        ((ev = .recv6 (wire p.val) group .none ∧ st' = st0) ∨
          AsksEcho6 (wire p.val) offset.val ∧ ∃ no, ev = .refused (.answer (.input (.ipv6 (wire p.val) group))) no)) ∨
      ∃ s1 host q, RoutedAt mem c₀ h s1 st ∧ redirOf s1.host = redirOf s.host ∧ (hostIds s.host).Idle (hostIds s1.host) ∧
        Message6 p header offset ∧ Accepted6 (hostConfigTaking h.host taken) (wire p.val) 58 offset.val ∧
        Quiet6 mem c₀ h (callNow now) s1 st host q ∧
        ((host.now = callNow now ∧ q.aged = (callNow now).val ∧
            (AsksEcho6 (wire p.val) offset.val → ReplyRoom6 mem { s1 with host } q (wire p.val) offset.val) ∧
            arrives = do
              let (a, host) ← v6.icmp mem host (callNow now) false p
              ok (a, { s1 with host })) ∨
          (AsksEcho6 (wire p.val) offset.val ∧ q.ring ≤ q.messages ∧
            LeftOwed mem s.host (callNow now) ∧ (h.routes6 = [] ∧ host.now = s.host.now ∨ host.now = callNow now) ∧
            arrives = ok (.Done, { s1 with host }))) := by
  intro arrives taken
  rcases at_.arrive_decoded6 now forward group decode (by rw [upper]; nofun) with ⟨s', st0, dropped, answered⟩ |
    ⟨s1, at1, clock, reached, redirect, idle, waits, addressed, -, called⟩
  · exact .inl ⟨s', _, st0, st0, dropped, answered, .inl ⟨rfl, rfl⟩⟩
  rw [upper] at called
  dsimp only at called
  by_cases long : U32.max < header.end.val
  · obtain ⟨st0, answered⟩ := at1.long6 clock redirect idle group decode upper long
    refine .inl ⟨s1, _, st0, st0, called.trans ?_, answered, .inl ⟨rfl, rfl⟩⟩
    unfold v6.deliver
    rw [upper]
    simp only [lift, bind_ok, gt_iff_lt, UScalar.lt_equiv, u32_max_usize, long, ↓reduceIte]
    rfl
  have again : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
  have accepted := accepted6_taking.mpr ⟨(decode6_readback p header decode).1, addressed, walked_of_decode decode upper⟩
  have message : Message6 p header offset := .of_decode decode upper (by omega)
  rcases at1.deliver6 (link := if group then .Multicast else .Unicast) message again (clock.imp_left And.left) reached with
    ⟨host, q, quiet, time, aged, room, run⟩ | ⟨asks, host, q, quiet, late, ends⟩
  · exact .inr ⟨s1, host, q, at1, redirect, idle, message, accepted, quiet,
      .inl ⟨time, aged, room, called.trans (by rw [run])⟩⟩
  have late : h.routes6 = [] ∧ host.now = s.host.now ∨ host.now = callNow now :=
    late.elim (fun same => clock.imp (fun stays => ⟨stays.1, same.trans stays.2⟩) same.trans) .inr
  rcases ends with ⟨full, left, run⟩ | ⟨aged, host', no, _, short, lost, run⟩
  · exact .inr ⟨s1, host, q, at1, redirect, idle, message, accepted, quiet,
      .inr ⟨asks, full, waits left, late, called.trans (by rw [run, bind_ok]; rfl)⟩⟩
  · exact .inl ⟨{ s1 with host := host' }, _, _, _, called.trans (by rw [run, bind_ok]; rfl),
      quiet.loses at1 redirect idle late group (by
        rw [destination6_eq _ (by simpa [wire_length] using message.long), message.destination]) aged (message.asks accepted asks) short lost,
      .inr ⟨asks, no, rfl⟩⟩

end IpLayerTop
