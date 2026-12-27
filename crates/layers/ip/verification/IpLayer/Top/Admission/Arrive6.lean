import IpLayer.Top.Admission.Class6
import IpLayer.Effect.V6.ProblemOf
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Top.Runs.TakenState

/-! # An IPv6 arrival with `any_ip` on or off, up to the branch it takes

Every IPv6 arrival asks `for_us6` once. Its answer is whether the RFC host accepts the packet when
it counts the address taken in, if any, as its own. `v6.arrive` is then one of three things: nothing,
a Parameter Problem, or the delivery of the decoded packet. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What the host takes in for a packet to `destination`: that address, if its routes give it and it
does not hold it. -/
def IpAdmissionView.taken (view : IpAdmissionView) (destination : U128) : TakenAddress :=
  { v6 := if view.takes6 destination && !view.holds6 destination then some destination else none }

open IpAdmissionView in
theorem IpAdmissionView.taken_off {view : IpAdmissionView} (off : view.config.any_ip = false)
    (destination : U128) : view.taken destination = {} := by
  simp [taken, takes6_off off]

open IpAdmissionView in
theorem IpAdmissionView.taken_v6 {view : IpAdmissionView} {destination d : U128}
    (named : (view.taken destination).v6 = some d) :
    d = destination ∧ view.takes6 destination = true ∧ view.holds6 destination = false := by
  unfold taken at named
  split at named
  · rename_i both
    cases named
    simpa using both
  · cases named

theorem takes6_unicast {view : IpAdmissionView} {d : U128} (takes : view.takes6 d = true) :
    unicastSource6 d = true := by
  unfold IpAdmissionView.takes6 at takes
  simp only [Bool.and_eq_true] at takes
  exact takes.1.2

private theorem names6_val (d : U128) (address : U128) :
    (natBytes 16 address.val == natBytes 16 d.val) = decide (address = d) := by
  have fits (a : U128) : a.val < 256 ^ 16 := by have := u128_lt a; norm_num at *; omega
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => UScalar.eq_of_val_eq (natBytes_inj 16 _ _ (fits _) (fits _) h), fun h => by rw [h]⟩

/-- The wider host accepts what the host accepts, and a packet to the address taken in from a source
that may send. -/
theorem addressed6_taking {cfg : HostConfig} {taken : TakenAddress} {p : List UInt8}
    (unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true) :
    Addressed6 (hostConfigTaking cfg taken) p ↔
      Addressed6 cfg p ∨ (taken.names6 (destination6 p) = true ∧
        multicast6 (source6 p) = false ∧ loopback6 (source6 p) = false) := by
  constructor
  · rintro ⟨loop, ours, group, sourceLoop, zero⟩
    by_cases named : taken.names6 (destination6 p) = true
    · exact .inr ⟨named, group, sourceLoop⟩
    · refine .inl ⟨loop, ?_, group, sourceLoop, zero⟩
      simpa [hostConfigTaking, named] using ours
  · rintro (⟨loop, ours, group, sourceLoop, zero⟩ | ⟨named, group, sourceLoop⟩)
    · refine ⟨loop, ?_, group, sourceLoop, zero⟩
      simp only [hostConfigTaking, Bool.or_eq_true, Bool.and_eq_true] at ours ⊢
      rcases ours with own | joined
      · exact .inl (.inl own)
      · exact .inr joined
    · cases which : taken.v6 with
      | none => simp [TakenAddress.names6, which] at named
      | some d =>
        have at_ : destination6 p = natBytes 16 d.val := by
          simpa [TakenAddress.names6, which] using named
        have single := unicast d which
        unfold unicastSource6 at single
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at single
        refine ⟨?_, ?_, group, sourceLoop, ?_, ?_⟩
        · rw [at_, loopback6_natBytes _ (u128_lt d)]; simpa using single.1.2
        · simp [hostConfigTaking, named]
        · rw [at_, scopeZero6_natBytes _ (u128_lt d), decide_eq_false single.2, Bool.false_and]
        · intro local_
          unfold interfaceLocal6 at local_
          rw [at_, multicast6_natBytes _ (u128_lt d), decide_eq_false single.2, Bool.false_and] at local_
          cases local_

/-- The native answer for a destination is the wider host's, at either setting of `any_ip`. -/
theorem for_us6_taking {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) {cfg : HostConfig} {destination : U128}
    (held : view.holds6 destination = cfg.own6 (natBytes 16 destination.val))
    (off : v6.Host.for_us6 mem (anyIpOff host) destination =
      ok ((!interfaceLocal6 (natBytes 16 destination.val) || cfg.loopback) &&
        (cfg.own6 (natBytes 16 destination.val) || cfg.groups6 (natBytes 16 destination.val)))) :
    v6.Host.for_us6 mem host destination =
      ok ((!interfaceLocal6 (natBytes 16 destination.val) ||
          (hostConfigTaking cfg (view.taken destination)).loopback) &&
        ((hostConfigTaking cfg (view.taken destination)).own6 (natBytes 16 destination.val) ||
          (hostConfigTaking cfg (view.taken destination)).groups6 (natBytes 16 destination.val))) := by
  rw [for_us6_any_ip reads off]
  congr 1
  unfold hostConfigTaking IpAdmissionView.taken TakenAddress.names6
  rw [held]
  cases group : interfaceLocal6 (natBytes 16 destination.val) with
  | true =>
    rw [takes6_interface_local group]
    cases own : cfg.own6 (natBytes 16 destination.val) <;> simp [own]
  | false =>
    cases own : cfg.own6 (natBytes 16 destination.val) <;> cases view.takes6 destination <;>
      cases cfg.groups6 (natBytes 16 destination.val) <;> simp [own]

/-! ## The branches of `v6.arrive` -/

private theorem arrivalBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

section Branches

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {link : fictionet_interface_packets.LinkCast} {p : Slice U8}

/-- A decoded packet, no AH or ESP, from a source that may send, to a destination `for_us6` accepts. -/
theorem v6_arrive_delivers {header : fictionet_proto_ip.ipv6.Packet}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (source : v6.source_ok header.source = ok true)
    (ours : v6.Host.for_us6 mem ip.host header.destination = ok true)
    (whole : ∀ protocol at_, header.tail ≠ .Ipsec protocol at_) :
    v6.arrive mem ip now link p = (match header.tail with
      | .Fragment at_ => v6.gather mem ip now link p header at_
      | _ => (do
        let (a, next) ← v6.deliver mem ip.host now header link false p
        ok (a, { ip with host := next }))) := by
  unfold v6.arrive
  refine arrivalBind decode (arrivalBind (a := some (header.source, header.destination)) rfl ?_)
  dsimp only
  refine arrivalBind source ?_
  rw [ite_eq_left rfl]
  refine arrivalBind ours ?_
  rw [ite_eq_left rfl]
  refine arrivalBind (IpEffect.problem_of_eq (.Ok header)) ?_
  unfold IpEffect.problemOf
  cases tail : header.tail with
  | Ipsec protocol at_ => exact absurd tail (whole protocol at_)
  | Upper _ _ | NoNext _ | Fragment _ => simp only [tail]

/-- A packet with no IPv6 header: nothing happens. -/
theorem v6_arrive_headless {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (ends : v6.ends decoded p = ok none) : v6.arrive mem ip now link p = ok (.Done, ip) := by
  unfold v6.arrive
  exact arrivalBind decode (arrivalBind ends rfl)

/-- A packet the host does not take: nothing happens. -/
theorem v6_arrive_foreign {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    {from_ to_ : U128} {good : Bool}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (ends : v6.ends decoded p = ok (some (from_, to_))) (source : v6.source_ok from_ = ok good)
    (ours : good = true → v6.Host.for_us6 mem ip.host to_ = ok false) :
    v6.arrive mem ip now link p = ok (.Done, ip) := by
  unfold v6.arrive
  refine arrivalBind decode (arrivalBind ends ?_)
  dsimp only
  refine arrivalBind source ?_
  cases good with
  | false => rfl
  | true => rw [ite_eq_left rfl]; exact arrivalBind (ours rfl) rfl

/-- The same for a decoded packet. -/
theorem v6_arrive_not_ours {header : fictionet_proto_ip.ipv6.Packet} {good : Bool}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (source : v6.source_ok header.source = ok good)
    (ours : good = true → v6.Host.for_us6 mem ip.host header.destination = ok false) :
    v6.arrive mem ip now link p = ok (.Done, ip) :=
  v6_arrive_foreign decode rfl source ours

/-- A whole AH or ESP is not handed up. -/
theorem v6_deliver_ipsec {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {header : fictionet_proto_ip.ipv6.Packet}
    {protocol : U8} {at_ : Usize} (tail : header.tail = .Ipsec protocol at_) :
    v6.deliver mem host now header link false p = ok (.Done, host) := by
  unfold v6.deliver; rw [tail]

/-- A packet the host takes, which does not decode or leads to an AH or ESP: a Parameter Problem about it, if there is
one to send, once the ring has room. -/
theorem v6_arrive_wrong {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    {from_ to_ : U128} {answer : Option v6.Problem}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_)
    (ends : v6.ends decoded p = ok (some (from_, to_))) (source : v6.source_ok from_ = ok true)
    (ours : v6.Host.for_us6 mem ip.host to_ = ok true) (posed : v6.problem_of decoded = ok answer) :
    v6.arrive mem ip now link p = match answer with
      | none => ok (.Done, ip)
      | some problem =>
        if True ∧ ip.host.icmp.count.val ≤ ip.host.icmp.len.val then (do
          let host1 ← Host.settle_owed mem ip.host now
          if host1.icmp.count.val ≤ host1.icmp.len.val then ok (.Done, { ip with host := host1 })
          else do
            let (now1, host2) ← Host.tick mem host1 now
            let host3 ← v6.parameter mem host2 now1 link p problem
            ok (.Done, { ip with host := host3 }))
        else (do
          let (now1, host1) ← Host.tick mem ip.host now
          let host2 ← v6.parameter mem host1 now1 link p problem
          ok (.Done, { ip with host := host2 })) := by
  unfold v6.arrive
  refine arrivalBind decode (arrivalBind ends ?_)
  dsimp only
  refine arrivalBind source ?_
  rw [ite_eq_left rfl]
  refine arrivalBind ours ?_
  rw [ite_eq_left rfl]
  refine arrivalBind posed ?_
  cases answer with
  | some problem => simp only [ge_iff_le, UScalar.le_equiv, true_and]
  | none =>
    cases decoded with
    | Err refusal => rfl
    | Ok header =>
      obtain ⟨_, _, tail⟩ := ipsec header rfl
      dsimp only
      rw [tail]
      exact arrivalBind (v6_deliver_ipsec tail) rfl

end Branches

end IpLayerTop
