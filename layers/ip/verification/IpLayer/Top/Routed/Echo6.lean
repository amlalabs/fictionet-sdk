import IpLayer.Top.Routed.Deliver6
import IpLayer.Top.Routed.EchoTold6

/-! # An Echo Request arrives -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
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
        Unanswered6 mem c₀ h (callNow now) s st s'
          (EchoRequest6 (hostConfigTaking (st.hostConfig c₀) (st.takenFor6 c₀ (callNow now) (wire p.val))) (wire p.val))) := by
  rcases at_.arrive_message6 now forward group decode upper with ⟨s', st0, run, answered⟩ |
    ⟨s1, host, q, at1, redirect, message, accepted, names, quiet, last⟩
  · exact ⟨s', run, .inl ⟨st0, st0, _, none, answered, .inl rfl⟩⟩
  rcases request_reads message request with ⟨reads, error⟩ | ⟨code, echo, reads, clean, means⟩
  · -- A message with an error is dropped, room or not.
    have run : (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) = ok (.Done, { s1 with host }) := by
      rcases last with ⟨-, -, -, run⟩ | ⟨-, -, -, -, run⟩
      · rw [run, v6_icmp_reads mem host _ false message reads]; dsimp only; rw [bind_ok]; rfl
      · exact run
    refine ⟨_, run, .inl ⟨{ st with q }, _, .icmp6 (callNow now).val (wire p.val) group .none .discard [], none,
      quiet.answered (host' := host) at1 redirect message accepted nofun
        (StepIcmp6Facts.step { upward := rfl, accepted, state_eq := rfl
                               answer := ⟨fun no => absurd error.choose_spec (no _), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ })
        (fun ⟨position, here, _, clean, _⟩ => ?_) (by simp) (by simpa using quiet.left) rfl, .inr ⟨_, _, rfl⟩⟩⟩
    cases accepted.2.2.symm.trans here
    exact absurd error.choose_spec (clean _)
  rcases last with ⟨time, aged, room, run⟩ | ⟨rfl, -, full, left, run⟩
  case inr =>
    refine ⟨_, run, .inr ⟨quiet.left, quiet.redirect.trans redirect, full, left, ?_⟩⟩
    rw [at_.host]
    exact ⟨offset.val, accepted.2.2, accepted.1, clean, _, _, _, _, means⟩
  have at2 := quiet.left
  obtain ⟨host', act, owe, told⟩ := v6_echo_told at2.inv (by rw [aged, time]) message.toPlaced6 accepted.2.1 clean means
    (hasFragmentHeader6 (wire p.val))
  have ran := told.run
  dsimp only at ran
  rw [v6_icmp_reads mem host _ false message reads] at run
  dsimp only at run
  rw [ran, bind_ok, bind_ok] at run
  have limit : (hostOwed host').1 = host.limit := told.limit
  have inv := at2.inv.owing (o := hostOwed host') (more := []) (by rw [limit]; exact at2.inv.limitLeNow) told.owes
    told.count told.size (by rw [limit]; simpa using at2.inv.limit) (by
      rw [show (hostOwed host').2.1 = host.limit4 from told.core.limit4]; exact at2.inv.limit4)
    fun f member => ⟨(told.sent f member).2.2.1, (told.sent f member).2.2.2.1.tos⟩
  rw [← told.kept, List.append_nil] at inv
  have kept := hostSameCore_redirOf told.core
  refine ⟨_, run, .inl ⟨{ st with q }, _, .icmp6 (callNow now).val (wire p.val) group .none act owe,
    selectRoute6 h.routes6 header.source (callNow now), quiet.answered at1 redirect message accepted
      (fun gw picked => ⟨header.source.bv, by
        have := at2.inv.longest6 header.source (callNow now); rwa [picked] at this⟩)
      (StepIcmp6Facts.step
        { upward := ?_, accepted := (accepted6_hostConfigWithStatic_iff _ none _ _ _ _).mpr accepted, state_eq := rfl
          answer := ?_ }) (fun _ => ?_) (fun f member => ?_)
      (at2.with_host inv kept) kept, .inr ⟨_, _, rfl⟩⟩⟩
  · cases act <;> first | rfl | exact absurd rfl (told.alone _ _)
  · have answer := told.answer (callNow now).val (room ⟨request, clean⟩)
    dsimp only at answer
    rwa [time] at answer
  · have silent := told.silent ⟨accepted.2.2, at2.entries6, names⟩
    dsimp only at silent ⊢
    rwa [time, ← aged] at silent
  · have goes := (told.sent f member).2.2.2.1
    dsimp only at goes
    rw [time] at goes
    have first := goes.first_hop at2.inv.paths at2.entries6 (at2.inv.longest6 header.source (callNow now))
      h.addresses4 h.routes4 h.groups4 h.groups6
    rw [aged]
    rw [ite_eq_left goes.version] at first ⊢
    exact (ordered_first_hop6_taking rfl).mpr first

end IpLayerTop
