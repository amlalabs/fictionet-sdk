import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Form.NamesProtocol
import IpLayer.Lemmas.V4.Arrive.Untaken
import IpLayer.Top.LocalCall
import IpLayer.Top.LocalPaths
import IpLayer.Top.Inside.Event
import IpLayer.Top.Inside.Native4
import IpLayer.Top.Inside.Native6
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Runs.Counted4
import IpLayer.Top.Runs.NoRedirect4
import FictionetLayerIp.Groups.Host_arrive_local

/-! # What the host sent to itself arrives

`Host::arrive_local` takes a packet that the host sent to an address of its own, at the time it was sent. Whatever becomes
of it is one event inside the host, about those octets (`CameInside`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerV6 IpLayerSend IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {p : Slice U8}

/-- What IP answers its caller for a packet that arrives. -/
abbrev ArrivalAnswer := fictionet_core.layer.Arrival (fictionet_interface_datagrams.Up
  (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))
  fictionet_interface_packets.Taken

/-- `d` is what the arrival `came`, for the host itself, brought a transport: a datagram that the host can hand back. -/
inductive HandedInside (c₀ : Config) (h : Hosted) (st : IpEvolvedState) (now : U64)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Whole.Below → Prop
  | four {p : List UInt8} (alone : d.link = .Unicast) (packet : wire d.packet.val = datagram4 p)
      (handed : Handed4 (insideHost (hostConfigTaking h.host (takenInside4 h.addresses4 (wireDestination4 (wire d.packet.val)))))
        (wire d.packet.val))
      (self : st.ToSelf c₀ now.val (destination4 (wire d.packet.val)))
      (back : st.ToSelf c₀ now.val (source4 (wire d.packet.val))) : HandedInside c₀ h st now d (.input (.ipv4 p .unicast))
  | six {p : List UInt8} {protocol position : Nat} (alone : d.link = .Unicast) (packet : wire d.packet.val = p.take (limit6 p))
      (accepted : Accepted6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire d.packet.val))) (wire d.packet.val) protocol
        position) (other : protocol ≠ 58) (self : st.ToSelf c₀ now.val (destination6 (wire d.packet.val)))
      (back : st.ToSelf c₀ now.val (source6 (wire d.packet.val))) : HandedInside c₀ h st now d (.input (.ipv6 p false))

theorem HandedInside.alone {now : U64} {d : fictionet_interface_datagrams.Datagram (Slice U8)} {came : Whole.Below}
    (handed : HandedInside c₀ h st now d came) : d.link = .Unicast := by
  cases handed <;> assumption

/-- `ev` takes the packet `came` in at `now`, to an address of the host `cfg`, and owes nothing for it. -/
inductive ArrivalEvent (cfg : HostConfig) (now : Nat) : Whole.Below → Whole.Ev → Prop
  | recv4 {p out} (own : cfg.local4 (destination4 p) = true) :
      ArrivalEvent cfg now (.input (.ipv4 p .unicast)) (.recv4 p .unicast out)
  | icmp4 {p out act} (own : cfg.local4 (destination4 p) = true) :
      ArrivalEvent cfg now (.input (.ipv4 p .unicast)) (.icmp4 now p .unicast out act [])
  | recv6 {p out} (own : cfg.own6 (destination6 p) = true) :
      ArrivalEvent cfg now (.input (.ipv6 p false)) (.recv6 p false out)
  | icmp6 {p out act} (own : cfg.own6 (destination6 p) = true) :
      ArrivalEvent cfg now (.input (.ipv6 p false)) (.icmp6 now p false out act [])

/-- The call at `now` that answered `a` and left `host` is one event inside the host about the arrival `came`. The state of
the rules stays, and the event hands up what the call does. `reason`: what the event says of an IPv6 packet holds of it, and
an ICMPv4 message makes none. -/
structure CameInside (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (now : U64) (came : Whole.Below) (a : ArrivalAnswer)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ev : Whole.Ev) (taken : TakenAddress) : Prop where
  /-- The host chooses its next hops from what it chose them from before: it sends itself no Redirect. -/
  routing : routing host = routing s.host
  step : IpNativeRoutedStep c₀ st (.inHost now.val ev taken) st
  below : ipEvolvedBelow c₀ (.normal ev) = [came]
  whole : (IpNativeRoutedEv.inHost now.val ev taken).partInside = false
  up : a = .Done ∧ ipEvolvedUp c₀ (.normal ev) = [] ∨
    ∃ u u', a = .Up u ∧ ipEvolvedUp c₀ (.normal ev) = [u'] ∧ (ReadUp4 u u' ∨ ReadUp6 u u')
  handed : ∀ {protocol d}, a = .Up (.Upward (.Transport protocol d)) →
    HandedInside c₀ h st now d came ∧ NamesProtocol protocol.val (wire d.packet.val)
  reason : Reasoned6 c₀ st (.inHost now.val ev taken) ∨ ∃ t p link out act, ev = .icmp4 t p link out act []
  plain : Plain4 [came]
  event : ArrivalEvent (hostConfigTaking h.host taken) now.val came ev

/-- The same, and IP and the rules agree afterwards. -/
structure CameInsideAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (now : U64) (came : Whole.Below) (a : ArrivalAnswer)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ev : Whole.Ev) (taken : TakenAddress) : Prop
    extends CameInside mem c₀ h s st now came a host ev taken where
  left : RoutedAt mem c₀ h { s with host } st
  ids : RoutedIds c₀ st (IpLayerId4.hostIds s.host) (.inHost now.val ev taken) st (IpLayerId4.hostIds host)

private theorem not_silent4 {u : RfcFormIpReading.IpLayerUp} (read : ReadUp4 u (.upward .none)) : False := by
  unfold ReadUp4 at read; split at read <;> first | exact read | (rename_i same; cases same)

private theorem not_silent6 {u : RfcFormIpReading.IpLayerUp} (read : ReadUp6 u (.upward .none)) : False := by
  unfold ReadUp6 at read; split at read <;> first | exact read | (rename_i same; cases same)

/-- A datagram that goes up inside the host has a header that names its protocol. -/
theorem CameInside.named {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {came : Whole.Below} {a : ArrivalAnswer}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ev : Whole.Ev} {taken : TakenAddress}
    (inside : CameInside mem c₀ h s st now came a host ev taken) (u) (is : a = .Up u) : UpNamed u := by
  cases u with
  | ProbeDue => trivial
  | Upward record =>
    cases record with
    | Error => trivial
    | Transport => exact (inside.handed is).2

/-- A host with routes has the time of the call. -/
private theorem RoutedAt.clocked (at_ : RoutedAt mem c₀ h s st) {now : U64} (forward : s.host.now.val ≤ (callNow now).val)
    (routes : Bool) :
    ∃ host, (if routes then Host.set_now mem s.host (callNow now) else ok s.host) = ok host ∧
      RoutedAt mem c₀ h { s with host } st ∧ host.ident4 = s.host.ident4 ∧
      s.host.now.val ≤ host.now.val ∧ (routes = false ∨ host.now = callNow now) ∧
      host.now.val ≤ (callNow now).val := by
  have again : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
  cases routes with
  | false => exact ⟨_, rfl, at_, rfl, le_rfl, .inl rfl, forward⟩
  | true =>
    have run := set_now_route_cache_eq_of_le mem s.host (callNow now) (by rw [again]; exact forward)
    exact ⟨_, run, at_.set_now run, rfl, by rw [again]; exact forward, .inr again, le_of_eq (congrArg _ again)⟩

/-- **A whole IPv4 datagram to an address of the host arrives inside**, when it is no Redirect and no Echo Request. -/
theorem RoutedAt.arrive_inside4 (at_ : RoutedAt mem c₀ h s st) {now : U64} (forward : s.host.now.val ≤ (callNow now).val)
    {header : fictionet_proto_ip.ipv4.Header} (taken : v4.taken_ingress p = ok (some header)) (whole : Whole4 (wire p.val))
    (self : st.ToSelf c₀ (callNow now).val (destination4 (wire p.val)))
    (back : v4Protocol (wire p.val) ≠ 1 → st.ToSelf c₀ (callNow now).val (source4 (wire p.val)))
    (quiet : header.protocol = 1#u8 → 0 < (payload4 (wire p.val)).length ∧ byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
      byteAt (payload4 (wire p.val)) 0 ≠ 8) :
    ∃ a host ev address, Host.arrive_local mem s.host now p = ok (a, host) ∧
      CameInsideAt mem c₀ h s st (callNow now) (.input (.ipv4 (wire p.val) .unicast)) a host ev address := by
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  have formed := info.1.well_formed
  have to_ : destination4 (wire p.val) = natBytes 4 header.destination.val := by
    rw [info.1.destination_eq]; exact IpLayerWireFacts.slice_natBytes _ 16 4 (by have := formed.1; omega)
  obtain ⟨host1, sets, at1, ident1, later, clock, reached⟩ := at_.clocked forward (s.host.routes4_len != 0#usize)
  have clock : h.routes4 = [] ∨ host1.now = callNow now := clock.imp_left fun none_ => by
    obtain ⟨_, _, _, rows⟩ := at_.inv.routes4Take
    rw [← rows, show s.host.routes4_len = 0#usize by simpa using none_]; exact triedOrder_nil
  obtain ⟨own, takes, named⟩ := at1.own_inside4 clock (to_ ▸ self)
  have plain : Plain4 [.input (.ipv4 (wire p.val) .unicast)] := by
    rintro _ _ came ⟨icmp, first⟩
    cases List.mem_singleton.mp came
    obtain ⟨some_, none_, -⟩ := quiet (UScalar.eq_of_val_eq (info.1.protocol_eq.trans icmp))
    exact none_ ((byteAt_payload4 some_).trans first)
  have again : (callNow (callNow now)).val = (callNow now).val := by rw [callNow_val, callNow_val]; omega
  obtain ⟨a, host, ev, out, run, left, redirect, ident, step, is, told⟩ := at1.inv.arrive_local4 (callNow now) taken whole own
      fun icmp => (quiet icmp).2
  dsimp only at is step
  rw [again, max_eq_left reached] at is
  have on : host1.now.val ≤ host.now.val := by rcases is with ⟨-, rfl⟩ | ⟨at_, -⟩ <;> omega
  have moves : ∀ {ev}, cameTo ev = some (destination4 (wire p.val)) →
      (∀ t, ipEvolvedTime c₀ (.normal ev) = some t → t = (callNow now).val) →
      TakenStep (insideHost (hostConfigTaking h.host (takenInside4 h.addresses4 header.destination)))
        (insideHost h.host) ipChoices st.q ev st.q →
      IpNativeRoutedStep c₀ st (.inHost (callNow now).val ev (takenInside4 h.addresses4 header.destination)) st :=
    fun came time step => inHost_step (at1.inv.agedLe.trans reached) time takes self came (.inl (to_ ▸ named))
      (by rw [at_.host]; exact step)
  have arrived : Host.arrive_local mem s.host now p = ok (a, host) := by
    have some_ : 0 < p.val.length := by have := formed.1; rw [wire_length] at this; omega
    rw [arrive_local_reads _ _ some_, ite_eq_left formed.2.1, sets, bind_ok, run]
  refine ⟨a, host, ev, takenInside4 h.addresses4 header.destination, arrived, ⟨
    (arrive_local_rests arrived).1.routing.resolve_right fun ⟨_, _, brings⟩ => plain _ _ (.head _) (brings.isRedirect whole),
    ?_, ?_, ?_, ?_, ?_, is.imp (fun ⟨is, _⟩ => is ▸ trivial) fun ⟨_, act, is⟩ => ⟨_, _, _, _, _, is⟩, plain, ?_⟩,
    at1.with_host left redirect, ?_⟩
  · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩
    · exact moves rfl nofun step
    · exact moves rfl (fun _ at_ => (Option.some.inj at_).symm) step
  · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> rfl
  · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> rfl
  · rcases told with ⟨rfl, rfl⟩ | ⟨u, rfl, read, -⟩
    · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨u, _, rfl, ?_, .inl read⟩
      rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> cases out <;> first | rfl | exact (not_silent4 read).elim
  · rintro protocol _ rfl
    obtain ⟨no, -⟩ | ⟨_, same, read, packet⟩ := told
    · cases no
    · cases same
      obtain ⟨alone, cut, handed⟩ := packet rfl
      have names : v4Protocol (wire p.val) = protocol.val := by
        cases out with
        | none | error => exact read.elim
        | transport =>
          rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩
          · obtain ⟨-, receives, -⟩ | ⟨-, no⟩ := (step_recv4_facts step).receive
            exacts [receives.protocol.trans read.1.symm, nomatch no]
          · exact step.2.2.1.elim
      have words := datagram4_header_eq (wire p.val) formed
      have here : wireDestination4 (datagram4 (wire p.val)) = header.destination :=
        UScalar.eq_of_val_eq (by rw [wireDestination4_val, words.dst, info.1.destination_eq])
      exact ⟨.four alone cut (by rw [cut, here]; exact handed) (by rw [cut, words.destination_bytes]; exact self)
        (by rw [cut, words.source_bytes]; exact back fun icmp => handed.not_icmp (words.protocol.trans icmp)),
        cut ▸ .of_datagram4 formed names⟩
  · rw [at_.host, ← to_] at named
    rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩
    exacts [.recv4 named, .icmp4 named]
  · have idle := IpLayerId4.hostIds_idle (ident.trans ident1) (later.trans on)
    rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> exact .silent rfl idle

/-- **An IPv4 datagram to an address of the host that the host does not read is dropped inside**, as one with a source route is. -/
theorem RoutedAt.drop_inside4 (at_ : RoutedAt mem c₀ h s st) {now : U64} (forward : s.host.now.val ≤ (callNow now).val)
    (untaken : v4.taken_ingress p = ok none) (formed : WellFormed4 (wire p.val)) (whole : Whole4 (wire p.val))
    (other : v4Protocol (wire p.val) ≠ 1) (self : st.ToSelf c₀ (callNow now).val (destination4 (wire p.val))) :
    ∃ host address, Host.arrive_local mem s.host now p = ok (.Done, host) ∧
      CameInsideAt mem c₀ h s st (callNow now) (.input (.ipv4 (wire p.val) .unicast)) .Done host
        (.recv4 (wire p.val) .unicast .none) address := by
  have to_ : destination4 (wire p.val) = natBytes 4 (wireDestination4 (wire p.val)).val :=
    slice4_word (by have := formed.1; omega) (wireDestination4_val _)
  obtain ⟨host1, sets, at1, ident1, later, clock, reached⟩ := at_.clocked forward (s.host.routes4_len != 0#usize)
  have clock : h.routes4 = [] ∨ host1.now = callNow now := clock.imp_left fun none_ => by
    obtain ⟨_, _, _, rows⟩ := at_.inv.routes4Take
    rw [← rows, show s.host.routes4_len = 0#usize by simpa using none_]; exact triedOrder_nil
  obtain ⟨own, takes, named⟩ := at1.own_inside4 clock (to_ ▸ self)
  have plain : Plain4 [.input (.ipv4 (wire p.val) .unicast)] := by
    rintro _ _ came ⟨icmp, -⟩
    cases List.mem_singleton.mp came
    exact other icmp
  have arrived : Host.arrive_local mem s.host now p = ok (.Done, host1) := by
    have some_ : 0 < p.val.length := by have := formed.1; rw [wire_length] at this; omega
    rw [arrive_local_reads _ _ some_, ite_eq_left formed.2.1, sets, bind_ok, v4.arrive_local, untaken, bind_ok]
  exact ⟨host1, takenInside4 h.addresses4 (wireDestination4 (wire p.val)), arrived, {
    left := at1
    routing := (arrive_local_rests arrived).1.routing.resolve_right fun ⟨_, _, brings⟩ => plain _ _ (.head _) (brings.isRedirect whole)
    step := inHost_step (at1.inv.agedLe.trans reached) nofun takes self rfl (.inl (to_ ▸ named)) (recv4_untaken untaken)
    ids := .silent rfl (IpLayerId4.hostIds_idle ident1 later)
    below := rfl, whole := rfl, up := .inl ⟨rfl, rfl⟩, handed := nofun, reason := .inl trivial, plain
    event := .recv4 (by rw [← at_.host, to_]; exact named) }⟩

/-- **A whole IPv6 packet to an address of the host arrives inside**, when it has an upper layer and is neither an Echo Request nor a Packet Too Big.
A datagram for a transport comes from an address of the host. -/
theorem RoutedAt.arrive_inside6 (at_ : RoutedAt mem c₀ h s st) {now : U64} (forward : s.host.now.val ≤ (callNow now).val)
    {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper protocol offset) (short : header.end.val ≤ U32.max)
    (self : st.ToSelf c₀ (callNow now).val (destination6 (wire p.val)))
    (quiet : protocol = 58#u8 → byteAt (wire p.val) offset.val ≠ 128 ∧ byteAt (wire p.val) offset.val ≠ 2)
    (back : protocol ≠ 58#u8 → st.ToSelf c₀ (callNow now).val (source6 (wire p.val))) :
    ∃ a host ev address, Host.arrive_local mem s.host now p = ok (a, host) ∧
      CameInsideAt mem c₀ h s st (callNow now) (.input (.ipv6 (wire p.val) false)) a host ev address ∧
      (protocol = 58#u8 → ∀ n d, a ≠ .Up (.Upward (.Transport n d))) := by
  obtain ⟨whole, -, -, -, to_, -, -⟩ := decode6_readback p header decode
  have to_ : destination6 (wire p.val) = natBytes 16 header.destination.val := by rw [destination6_eq _ whole.1, to_]
  obtain ⟨host1, sets, at1, ident1, later, clock, reached⟩ := at_.clocked forward (s.host.routes6_len != 0#usize)
  have clock : h.routes6 = [] ∨ host1.now = callNow now := clock.imp_left fun none_ => by
    obtain ⟨_, _, _, rows⟩ := at_.inv.routes6Take
    rw [← rows, show s.host.routes6_len = 0#usize by simpa using none_]; exact triedOrder_nil
  obtain ⟨own, takes⟩ := at1.own_inside6 to_ self
  have again : (callNow (callNow now)).val = (callNow now).val := by rw [callNow_val, callNow_val]; omega
  obtain ⟨a, host, ev, out, run, left, redirect, ident, step, is, told, reason⟩ := at1.inv.arrive_local6 (callNow now) decode upper
      short quiet
  dsimp only at is step reason
  rw [again, max_eq_left reached] at is
  rw [← at1.taken6 clock to_] at step reason told
  have on : host1.now.val ≤ host.now.val := by rcases is with ⟨-, rfl⟩ | ⟨at_, -⟩ <;> omega
  have moves : ∀ {ev}, cameTo ev = some (destination6 (wire p.val)) →
      (∀ t, ipEvolvedTime c₀ (.normal ev) = some t → t = (callNow now).val) →
      TakenStep (insideHost (hostConfigTaking h.host (st.takenFor6 c₀ (callNow now) (wire p.val))))
        (insideHost h.host) ipChoices st.q ev st.q →
      IpNativeRoutedStep c₀ st (.inHost (callNow now).val ev (st.takenFor6 c₀ (callNow now) (wire p.val))) st :=
    fun came time step => inHost_step (at1.inv.agedLe.trans reached) time takes self came (.inr own)
      (by rw [at_.host]; exact step)
  have version : byteAt (wire p.val) 0 / 16 = 6 := whole.2.1
  have arrived : Host.arrive_local mem s.host now p = ok (a, host) := by
    have some_ : 0 < p.val.length := by have := whole.1; rw [wire_length] at this; omega
    rw [arrive_local_reads _ _ some_, ite_eq_right (by rw [version]; decide), ite_eq_left version, sets, bind_ok, run]
  refine ⟨a, host, ev, st.takenFor6 c₀ (callNow now) (wire p.val), arrived, ⟨⟨
    (arrive_local_rests arrived).1.routing.resolve_right fun ⟨_, four, _⟩ => absurd (version.symm.trans four) (by decide),
    ?_, ?_, ?_, ?_, ?_, .inl ?_, (fun _ _ came => by cases List.mem_singleton.mp came), ?_⟩,
    at1.with_host left redirect, ?_⟩, fun icmp n d up => ?_⟩
  · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩
    · exact moves rfl nofun step
    · exact moves rfl (fun _ at_ => (Option.some.inj at_).symm) step
  · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> rfl
  · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> rfl
  · rcases told with ⟨rfl, rfl⟩ | ⟨u, rfl, read, -⟩
    · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨u, _, rfl, ?_, .inr read⟩
      rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> cases out <;> first | rfl | exact (not_silent6 read).elim
  · rintro _ d rfl
    obtain ⟨no, -⟩ | ⟨_, same, -, packet⟩ := told
    · cases no
    · cases same
      obtain ⟨rfl, other, ⟨alone, cut⟩, there, _, accepted⟩ := packet rfl
      have from_ : source6 (wire d.packet.val) = source6 (wire p.val) := by
        unfold source6
        rw [cut, IpLayerWireFacts.slice_take _ _ 8 16 (by unfold limit6; omega)]
      rw [← takenFor6_same rfl rfl rfl rfl there] at accepted
      exact ⟨.six alone cut accepted (fun is => other (UScalar.eq_of_val_eq is)) (there ▸ self) (from_ ▸ back other),
        .inr ⟨_, _, rfl, accepted⟩⟩
  · unfold Reasoned6
    dsimp only [IpNativeRoutedEv.rule, IpNativeRoutedEv.seen]
    rw [at_.host]
    rcases reason with ⟨rfl, silent⟩ | ⟨loud, kept, other⟩
    · exact .inl silent
    · rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩
      · cases out <;> first | exact absurd rfl loud | exact kept
      · exact ⟨kept, fun asks => absurd asks other⟩
  · rw [at_.host] at own
    rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩
    exacts [.recv6 own, .icmp6 own]
  · have idle := IpLayerId4.hostIds_idle (ident.trans ident1) (later.trans on)
    rcases is with ⟨rfl, -⟩ | ⟨-, act, rfl⟩ <;> exact .silent rfl idle
  · rcases told with ⟨rfl, -⟩ | ⟨u, rfl, -, packet⟩
    · cases up
    · cases up; exact (packet rfl).2.1 icmp

end IpLayerTop
