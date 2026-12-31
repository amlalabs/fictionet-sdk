import IpLayer.Top.Routed.Deliver6
import IpLayer.Top.Routed.EchoTold6
import IpLayer.Top.Routed.TakenFor6

/-! # An Echo Request arrives -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- What `v6::message_of` reads of a message with the type octet of an Echo Request. -/
private theorem request_reads {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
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

section Told

variable {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}
  {taken : TakenAddress}
  {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize} {echo : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
  {fragments : Bool} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {act : Icmp6Action} {owe : List StackBoundary.Frame}
  {fragmented : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}

/-- The reply leaves the Redirect in force. -/
theorem Echoed6.redirect (told : Echoed6 mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6
      taken s st.q header offset echo p fragments host act owe fragmented) : redirOf host = redirOf s.host := by
  have same := hostSameCore_redirOf told.core
  exact same

/-- The state after the reply agrees with the rules. -/
theorem Echoed6.left (told : Echoed6 mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6
      taken s st.q header offset echo p fragments host act owe fragmented) (at_ : RoutedAt mem c₀ h s st)
    (room : st.q.messages < st.q.ring) :
    RoutedAt mem c₀ h { s with host }
        { st with q := { st.q with owed := st.q.owed ++ owe, sent6Frag := fragmented } } := by
  have limit : (hostOwed host).1 = s.host.limit := told.limit
  have inv := at_.inv.owing (o := hostOwed host) (more := []) (by rw [limit]; exact at_.inv.limitLeNow) told.owes
    told.count told.most told.size (congrArg _ told.core.ident4) (by rw [limit]; simpa using at_.inv.limit) (by
      rw [show (hostOwed host).2.1 = s.host.limit4 from told.core.limit4]; exact at_.inv.limit4)
    told.counts (fun f member =>
      have ⟨fits, goes⟩ := told.sent f member
      ⟨fits, goes.tos, goes.header⟩) ((taken_sent told.one (.inr room)).trans at_.inv.waits)
  rw [← told.kept, List.append_nil] at inv
  exact { at_ with inv, entries4 := by rw [told.redirect]; exact at_.entries4 }

/-- The reply goes to a first hop of its own path. -/
theorem Echoed6.goes (told : Echoed6 mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6
      taken s st.q header offset echo p fragments host act owe fragmented) (at_ : RoutedAt mem c₀ h s st) : ∀ f ∈ owe,
      OrderedFirstHopWithStatic (hostConfigTaking h.host taken) h.routes4 h.routes6 st.q.paths s.host.now.val
        (if byteAt f.bytes 0 / 16 = 6 then key6 f.bytes else key4 f.bytes) f.nextHop := by
  intro f member
  have goes := (told.sent f member).2
  have first := goes.first_hop at_.inv.paths at_.entries6 (selectRoute6_longest _ header.source s.host.now) h.addresses4
    h.routes4 h.groups4 h.groups6
  rw [ite_eq_left goes.version] at first ⊢
  exact (ordered_first_hop6_taking rfl).mpr first

end Told

/-- **An Echo Request in a whole IPv6 packet arrives.** The packet is dropped, or the event says what the reply is and
what is owed for it, or the ring of owed messages is full. -/
theorem arrive_echo6 {c₀ : Config} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (now : U64) (forward : s.host.now.val ≤ (callNow now).val) (p : Slice U8) (group : Bool)
    {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (upper : header.tail = .Upper 58#u8 offset) (request : byteAt (wire p.val) offset.val = 128) :
    ∃ s', (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) = ok (.Done, s') ∧
      ((∃ st0 st' ev router,
          Answered6 mem c₀ h (callNow now) s st ev (st.takenFor6 c₀ (callNow now) (wire p.val)) router st0 s' st' ∧
          (ev = .recv6 (wire p.val) group .none ∨
            ∃ act owe, ev = .icmp6 (callNow now).val (wire p.val) group .none act owe)) ∨
        let cfg := hostConfigTaking (st.hostConfig c₀) (st.takenFor6 c₀ (callNow now) (wire p.val))
        ∃ st', Unanswered6 mem c₀ h (callNow now) s st s' st' (Addressed6 cfg (wire p.val) ∧ EchoRequest6 cfg (wire p.val))) := by
  rcases at_.arrive_message6 now forward group decode upper with ⟨s', st0, run, answered⟩ |
    ⟨s1, host, q, at1, redirect, idle, message, accepted, quiet, last⟩
  · exact ⟨s', run, .inl ⟨st0, st0, _, none, answered, .inl rfl⟩⟩
  rcases request_reads message request with ⟨reads, error⟩ | ⟨code, echo, reads, clean, means⟩
  · -- A message with an error is dropped, and asks for no place in the ring.
    rcases last with ⟨time, -, -, run⟩ | ⟨asks, -⟩
    swap
    · exact absurd error.choose_spec (asks.2 _)
    rw [v6_icmp_reads mem host _ false message reads] at run
    dsimp only at run
    rw [bind_ok] at run
    refine ⟨_, run, .inl ⟨{ st with q }, _, .icmp6 (callNow now).val (wire p.val) group .none .discard [], none,
      quiet.answered (estimates := q.paths.paths) (host' := host) at1 redirect idle message accepted nofun
        (StepIcmp6Facts.step { upward := rfl, accepted, state_eq := rfl
                               answer := ⟨fun no => absurd error.choose_spec (no _), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ })
        (fun ⟨position, here, _, clean, _⟩ => ?_) (by simp) (by simpa using quiet.left) rfl rfl time, .inr ⟨_, _, rfl⟩⟩⟩
    cases accepted.2.2.symm.trans here
    exact absurd error.choose_spec (clean _)
  rcases last with ⟨time, aged, room, run⟩ | ⟨-, full, left, late, run⟩
  case inr =>
    refine ⟨_, run, .inr ⟨_, quiet.waits redirect idle late full left ?_⟩⟩
    rw [at_.host]
    exact ⟨accepted.2.1, offset.val, accepted.2.2, accepted.1, clean, _, _, _, _, means⟩
  have at2 := quiet.left
  obtain ⟨host', act, owe, fragmented, told⟩ :=
      v6_echo_told at2.inv (room ⟨request, clean⟩) (by rw [aged, time]) at1.takenFor6_held message.toPlaced6 accepted.2.1 clean means
    (hasFragmentHeader6 (wire p.val))
  have ran := told.run
  dsimp only at ran
  rw [v6_icmp_reads mem host _ false message reads] at run
  dsimp only at run
  rw [ran, bind_ok, bind_ok] at run
  refine ⟨_, run, .inl ⟨{ st with q }, _, .icmp6 (callNow now).val (wire p.val) group .none act owe,
    selectRoute6 h.routes6 header.source (callNow now), quiet.answered (estimates := q.paths.paths) at1 redirect idle message accepted
      (fun gw picked => ⟨header.source.bv, by
        have := selectRoute6_longest h.routes6 header.source (callNow now); rwa [picked] at this⟩)
      (StepIcmp6Facts.step
        { upward := ?_, accepted := (accepted6_hostConfigWithStatic_iff _ none _ _ _ _).mpr accepted, state_eq := rfl
          answer := ?_ }) (fun _ => ?_) (fun f member => ?_)
      (told.left at2 (room ⟨request, clean⟩)) told.redirect (IpLayerId4.hostIds_same told.core.ident4 told.core.now_eq)
      (told.core.now_eq.trans time), .inr ⟨_, _, rfl⟩⟩⟩
  · cases act <;> first | rfl | exact absurd rfl (told.alone _ _)
  · have answer := told.answer
    dsimp only at answer
    rwa [time] at answer
  · have silent := told.silent ⟨accepted.2.2, at2.entries6⟩
    dsimp only at silent ⊢
    rwa [time, ← aged] at silent
  · have goes := told.goes at2 f member
    dsimp only at goes
    rwa [time, ← aged] at goes

end IpLayerTop
