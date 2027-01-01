import Ip.Facts.HostRules
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.V6.Icmp.V6Meaning
import IpLayer.Lemmas.V6.Icmp.V6Told
import IpLayer.Top.Admission.Named4
import IpLayer.Top.Inside.Accept6
import IpLayer.Top.Inside.ErrorAbout
import IpLayer.Top.Inside.Turn

/-! # What a message of the host to itself brings the transports

A datagram that the host wrote to itself goes to its transport, and an ICMP error about one to the transport it names: neither is
dropped. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerV6 IpLayerOwedSource IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64} {came : Whole.Below}
  {a : ArrivalAnswer} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ev : Whole.Ev} {taken : TakenAddress} {b : List UInt8}
  {f : StackBoundary.Frame} {n t : Nat}

/-- An IPv4 address of the host names one host. -/
theorem RoutedAt.self_host4 (at_ : RoutedAt mem c₀ h s st) {d : U32} (self : st.ToSelf c₀ t (natBytes 4 d.val)) :
    SingleHost4 h.addresses4 d := by
  rcases at_.self4 self with held | ⟨_, -, takes, off, -⟩
  · exact .of_local (at_.inv.cfgOk.at1280 (any := false)) held
  · simp only [IpEvolvedState.takes4, Bool.and_eq_true] at takes
    exact .of_unicast takes.1.2 (bcast4_off_net takes.1.2 off)

/-- So does an IPv6 address. -/
theorem RoutedAt.self_host6 (at_ : RoutedAt mem c₀ h s st) {d : U128} (self : st.ToSelf c₀ t (natBytes 16 d.val)) :
    unicastSource6 d = true := by
  rcases at_.self6 self with own | ⟨_, -, takes, -⟩
  · rw [at_.host, hostOf_own6, List.any_eq_true] at own
    obtain ⟨e, inside, same⟩ := own
    obtain rfl : d = e.address := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) (eq_of_beq same))
    obtain ⟨-, group, zero, loop⟩ := at_.inv.cfgOk.addrs6_ok e inside
    simpa [unicastSource6, zero, loop] using group
  · simp only [IpEvolvedState.takes6, Bool.and_eq_true] at takes
    exact takes.1.1.2

/-- **The host accepts a whole datagram that it wrote to itself.** -/
theorem CameInsideAt.accepted4 (inside : CameInsideAt mem c₀ h s st now (.input (.ipv4 b .unicast)) a host ev taken)
    (plain : Simple4 b) (self : st.ToSelf c₀ now.val (destination4 b)) (back : st.ToSelf c₀ now.val (source4 b)) :
    Accepted4 (insideHost (hostConfigTaking (st.hostConfig c₀) taken)) b .unicast := by
  have own : (hostConfigTaking h.host taken).local4 (destination4 b) = true := by cases inside.event <;> assumption
  have at_ := inside.left
  have long := plain.formed.1
  have to_ : destination4 b = natBytes 4 (wireDestination4 b).val := slice4_word (by omega) (wireDestination4_val b)
  have from_ : source4 b = natBytes 4 (wireSource4 b).val := slice4_word (by omega) (wireSource4_val b)
  rw [to_] at self
  rw [from_] at back
  have there := at_.self_host4 self
  have here := at_.self_host4 back
  rw [at_.host]
  refine ⟨plain.formed, plain.whole, ⟨?_, ?_, nofun⟩, clean4_of_first plain.first⟩
  · have notLoop : loopback4 (destination4 b) = false := by
      rw [to_, Bool.eq_false_iff, ne_eq, loopback4_natBytes]; exact there.notLoop
    simp only [destined4, insideHost, own, notLoop, Bool.not_false, Bool.true_or, Bool.and_self]
  · refine (validSource4InProfile_unrestricted ..).trans ?_
    rw [from_]
    refine (validSource4_hostOf_iff h.config h.addresses4 h.addresses6 h.groups4 h.groups6 _).mpr ?_
    have low := here.low
    rintro ((group | all | linkLocal) | loop | directed)
    · omega
    · omega
    · exact here.notLinkLocal linkLocal
    · exact here.notLoop loop
    · exact here.narrow (.inr (.inr directed))

/-- **The host accepts a whole packet that it wrote to itself.** -/
theorem CameInsideAt.accepted6 (inside : CameInsideAt mem c₀ h s st now (.input (.ipv6 b false)) a host ev taken)
    (plain : Simple6 b n) (self : st.ToSelf c₀ now.val (destination6 b)) (back : st.ToSelf c₀ now.val (source6 b)) :
    Accepted6 (insideHost (hostConfigTaking (st.hostConfig c₀) taken)) b n 40 := by
  have own : (hostConfigTaking h.host taken).own6 (destination6 b) = true := by cases inside.event <;> assumption
  have at_ := inside.left
  have to_ : destination6 b = natBytes 16 (wireDestination6 b).val := by rw [wireDestination6_val, destination6_eq b plain.formed.1]
  have from_ : source6 b = natBytes 16 (wireSource6 b).val := by rw [wireSource6_val, source6_eq b plain.formed.1]
  have there := at_.self_host6 (to_ ▸ self)
  have here := at_.self_host6 (from_ ▸ back)
  simp only [unicastSource6, Bool.and_eq_true, bne_iff_ne] at there here
  have upper := plain.upper
  simp only [UpperHeader, List.mem_cons, List.not_mem_nil, or_false, not_or] at upper
  rw [at_.host, accepted6_inside, accepted6_taking]
  refine ⟨plain.formed, ⟨?_, by rw [own]; rfl, ?_, ?_, ?_, fun local_ => ?_⟩, ?_⟩
  · rw [to_, loopback6_natBytes _ (u128_lt _), decide_eq_false there.1.2]
  · rw [from_, multicast6_natBytes _ (u128_lt _), decide_eq_false here.2]
  · rw [from_, loopback6_natBytes _ (u128_lt _), decide_eq_false here.1.2]
  · rw [to_, scopeZero6_natBytes _ (u128_lt _), decide_eq_false there.2, Bool.false_and]
  · rw [interfaceLocal6, to_, multicast6_natBytes _ (u128_lt _), decide_eq_false there.2, Bool.false_and] at local_
    cases local_
  · have known : n = 58 ∨ h.host.upper6 n = true := (em (n = 58)).imp_right fun other => decide_eq_true
        ⟨other, upper.2.2.2.1, upper.2.2.2.2.1⟩
    rw [plain.next, walkFrom, walk]
    simp [upper, known]

/-- What the event hands up is what the call answers. -/
private theorem CameInsideAt.answers (inside : CameInsideAt mem c₀ h s st now came a host ev taken) {up : Whole.Up}
    (some_ : ipEvolvedUp c₀ (.normal ev) = [up]) : ∃ u, a = .Up u ∧ (ReadUp4 u up ∨ ReadUp6 u up) := by
  obtain ⟨-, none_⟩ | ⟨u, _, answer, one, read⟩ := inside.up
  · cases none_.symm.trans some_
  · cases one.symm.trans some_
    exact ⟨u, answer, read⟩

private theorem CameInsideAt.answers_transport (inside : CameInsideAt mem c₀ h s st now came a host ev taken) {r}
    (some_ : ipEvolvedUp c₀ (.normal ev) = [.upward (.transport n r)]) :
    ∃ protocol d, a = .Up (.Upward (.Transport protocol d)) ∧ protocol.val = n := by
  obtain ⟨u, rfl, read | read⟩ := inside.answers some_
  · unfold ReadUp4 at read
    split at read
    · rename_i same; cases same; exact ⟨_, _, rfl, read.1⟩
    · rename_i same; cases same
    · exact read.elim
  · unfold ReadUp6 at read
    split at read
    · rename_i same; cases same; exact ⟨_, _, rfl, read.1⟩
    · rename_i same; cases same
    · exact read.elim

private theorem CameInsideAt.answers_error (inside : CameInsideAt mem c₀ h s st now came a host ev taken) {r}
    (some_ : ipEvolvedUp c₀ (.normal ev) = [.upward (.error n r)]) :
    ∃ protocol e, a = .Up (.Upward (.Error protocol e)) ∧ protocol.val = n := by
  obtain ⟨u, rfl, read | read⟩ := inside.answers some_
  · unfold ReadUp4 at read
    split at read
    · rename_i same; cases same
    · rename_i same; cases same; exact ⟨_, _, rfl, read.1⟩
    · exact read.elim
  · unfold ReadUp6 at read
    split at read
    · rename_i same; cases same
    · rename_i same; cases same; exact ⟨_, _, rfl, read.1⟩
    · exact read.elim

private theorem Simple4.no_source_route (plain : Simple4 b) : SourceRouteAllowed4 ipChoices b := by
  show (options4 b).any sourceRoute = false
  simp [options4, header4, v4Ihl, plain.first, optionList]

/-- Its length fits 16 bits. -/
private theorem Simple6.short (plain : Simple6 b n) : limit6 b < 2 ^ 32 := by
  have upper := plain.upper
  simp only [UpperHeader, List.mem_cons, List.not_mem_nil, or_false, not_or] at upper
  have : be16 b 4 < 2 ^ 16 := Witness.be16_lt b 4
  simp only [limit6, payloadLength6, v6PacketPayloadLength, v6ValidJumboField, v6JumboField, plain.next, upper, false_and,
    ↓reduceIte, Option.filter_none, Option.map_none, Option.getD_none, v6PayloadLength]
  split <;> omega

/-- **An IPv4 datagram that the host wrote to itself goes to its transport.** -/
theorem CameInsideAt.brings_transport4 (inside : CameInsideAt mem c₀ h s st now (.input (.ipv4 b .unicast)) a host ev taken)
    (plain : Simple4 b) (self : st.ToSelf c₀ now.val (destination4 b)) (back : st.ToSelf c₀ now.val (source4 b))
    (other : v4Protocol b ≠ 1) :
    ∃ protocol d, a = .Up (.Upward (.Transport protocol d)) ∧ protocol.val = v4Protocol b := by
  have accepted := inside.accepted4 plain self back
  obtain ⟨_, _, move, -⟩ := inside.step.inside
  have step := move.step
  have at_ := inside.left.host
  cases inside.event with
  | icmp4 => exact absurd step.1 other
  | @recv4 _ out =>
  obtain ⟨-, receives, -, -⟩ | ⟨no, -⟩ := (step_recv4_facts step).receive
  swap
  · exact absurd plain.no_source_route no
  cases out with
  | none => exact absurd ⟨accepted, other, by rw [at_]; exact decide_eq_true other⟩ receives.1
  | error => exact receives.elim
  | transport protocol r =>
    obtain rfl := receives.protocol
    exact inside.answers_transport rfl

/-- **An IPv6 packet that the host wrote to itself goes to its transport.** -/
theorem CameInsideAt.brings_transport6 (inside : CameInsideAt mem c₀ h s st now (.input (.ipv6 b false)) a host ev taken)
    (plain : Simple6 b n) (self : st.ToSelf c₀ now.val (destination6 b)) (back : st.ToSelf c₀ now.val (source6 b))
    (other : n ≠ 58) : ∃ protocol d, a = .Up (.Upward (.Transport protocol d)) ∧ protocol.val = n := by
  have accepted := inside.accepted6 plain self back
  obtain ⟨_, _, move, -⟩ := inside.step.inside
  have step := move.step
  cases inside.event with
  | icmp6 =>
    obtain ⟨-, _, _, _, icmp, -⟩ := step
    cases accepted.2.2.symm.trans icmp.2.2
    exact absurd rfl other
  | @recv6 _ out =>
  obtain ⟨receives, -⟩ | ⟨-, -, long⟩ := (step_recv6_facts step).recv
  swap
  · exact absurd plain.short (by omega)
  cases out with
  | none =>
    have upper := plain.upper
    simp only [UpperHeader, List.mem_cons, List.not_mem_nil, or_false, not_or] at upper
    have known : n ≠ 58 ∧ n ≠ 50 ∧ n ≠ 51 := ⟨other, upper.2.2.2.1, upper.2.2.2.2.1⟩
    exact absurd ⟨n, 40, accepted, known.1, known.2.1, known.2.2, by rw [inside.left.host]; exact decide_eq_true known⟩ receives
  | error => exact receives.elim
  | transport protocol r =>
    obtain ⟨_, taken_, -⟩ := receives
    cases accepted.2.2.symm.trans taken_.2.2
    exact inside.answers_transport rfl

/-- **An ICMP error about a datagram of the host arrives, and goes to the transport it names.** -/
theorem CameInsideAt.brings_error_about (inside : CameInsideAt mem c₀ h s st now (cameBack f) a host ev taken)
    (about : ErrorAbout n f.bytes) (known : n ∉ [1, 50, 51, 58]) (self : st.ToSelf c₀ now.val (frameKey f).destination)
    (back : st.ToSelf c₀ now.val (frameKey f).source) :
    ∃ protocol e, a = .Up (.Upward (.Error protocol e)) ∧ protocol.val = n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at known
  obtain ⟨_, _, move, -⟩ := inside.step.inside
  have step := move.step
  have at_ := inside.left.host
  cases about with
  | four plain icmp valid error names =>
    have key : frameKey f = Whole.key4 f.bytes := by
      have := plain.formed.2.1
      unfold frameKey; rw [decide_eq_false (by omega)]; rfl
    rw [key] at self back
    rw [cameBack, key] at inside
    have accepted := inside.accepted4 plain self back
    cases inside.event with
    | recv4 =>
      obtain ⟨-, -, no, -⟩ | ⟨no, -⟩ := (step_recv4_facts step).receive
      exacts [absurd ⟨icmp, accepted⟩ no, absurd plain.no_source_route no]
    | @icmp4 _ out =>
      have receives := step.2.2.1
      cases out with
      | none => exact absurd ⟨⟨accepted, icmp, valid⟩, _, n, error, names, by rw [at_]; exact decide_eq_true known.1⟩ receives
      | transport => exact receives.elim
      | error =>
        obtain ⟨-, -, _, again, same, -⟩ := receives
        cases error.symm.trans again
        cases names.symm.trans same
        exact inside.answers_error rfl
  | @six quote _ x _ _ plain valid means error long version names eligible =>
    have key : frameKey f = Whole.key6 f.bytes := by
      have := plain.formed
      unfold frameKey; rw [decide_eq_true ⟨this.1, this.2.1⟩]; rfl
    rw [key] at self back
    rw [cameBack, key] at inside
    have accepted := inside.accepted6 plain self back
    have quotes : errorQuote6 x = some quote := by rcases error with rfl | rfl <;> rfl
    have message := icmp6Message_eq_of_meaning _ _ means
    cases inside.event with
    | recv6 =>
      obtain ⟨-, no, -⟩ | ⟨-, -, long⟩ := (step_recv6_facts step).recv
      exacts [absurd ⟨_, accepted⟩ no, absurd plain.short (by omega)]
    | @icmp6 _ out act =>
      obtain ⟨position, _, _, facts⟩ := step_icmp6_facts (group := false) step
      cases accepted.2.2.symm.trans facts.accepted.2.2
      obtain ⟨_, _, again, -, allowed, -⟩ := facts.answer.1 valid
      cases means.symm.trans again
      rw [ite_eq_right (by rcases error with rfl | rfl <;> simp)] at allowed
      obtain rfl := goes_up_of_allowed error (by rw [deliveredQuotedProtocol6_of_upper long version names, ite_eq_left eligible])
        allowed
      have receives : RecvIcmp6 _ f.bytes out := facts.upward
      cases out with
      | none =>
        have whole : 8 ≤ (slice f.bytes 40 (limit6 f.bytes - 40)).length := by
          rw [quote_eq_drop means quotes, List.length_drop] at long; omega
        have sum := not_not.mp fun wrong => valid .badChecksum ⟨by omega, wrong⟩
        exact absurd ⟨40, _, n, _, accepted, valid_error plain.formed.1 sum means quotes whole,
          by rw [at_]; exact decide_eq_true ⟨known.2.2.2, known.2.1, known.2.2.1⟩, message ▸ quotes, long, version, names, eligible⟩ receives
      | transport => exact receives.elim
      | error =>
        obtain ⟨_, taken_, -, -, _, _, same, -, -, chain, -⟩ := receives
        cases accepted.2.2.symm.trans taken_.2.2
        rw [message, quotes] at same
        cases same
        cases names.symm.trans chain
        exact inside.answers_error rfl

end IpLayerTop
