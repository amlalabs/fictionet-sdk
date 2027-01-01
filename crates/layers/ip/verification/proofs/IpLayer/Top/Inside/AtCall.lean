import IpLayer.Top.Inside.Answer
import IpLayer.Top.Inside.Itself
import IpLayer.Top.Inside.Receives
import IpLayer.Top.Arguments4
import IpLayer.Top.HeaderArguments6

/-! # A send inside the host at the time of its call

`header_inside` leaves IP's clock where it is. What it read is the same at the time of the call, since the clock matters only for
the addresses taken in under `any_ip`, and only when there are routes; then IP's clock is that of the call. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 Unit} {now : U64}

/-- What the host takes in hangs on its clock only when it holds a route. -/
theorem IpAdmissionView.takes4_at_clock {view : IpAdmissionView} (settled : view.tried4 ≠ [] → view.stored = now) (address : U32) :
    { view with stored := now }.takes4 address = view.takes4 address := by
  by_cases none_ : view.tried4 = []
  · simp only [takes4, none_]; rfl
  · rw [← settled none_]

theorem IpAdmissionView.takes6_at_clock {view : IpAdmissionView} (settled : view.tried6 ≠ [] → view.stored = now) (address : U128) :
    { view with stored := now }.takes6 address = view.takes6 address := by
  by_cases none_ : view.tried6 = []
  · simp only [takes6, none_]; rfl
  · rw [← settled none_]

/-- When IP's clock is that of the call, `now`, if it holds a route, its readings at that clock are the same. -/
theorem RoutedInv.settled {view : IpHostView} {q : Whole.State}
    (inv : RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s q)
    (reads : IpReads mem s view)
    (settled : s.host.routes4_len ≠ 0#usize ∨ s.host.routes6_len ≠ 0#usize → s.host.now = now) :
    (view.tried4 ≠ [] → view.stored = now) ∧ (view.tried6 ≠ [] → view.stored = now) := by
  refine ⟨fun some_ => reads.stored.trans (settled (.inl fun none_ => some_ ?_)),
    fun some_ => reads.stored.trans (settled (.inr fun none_ => some_ ?_))⟩
  · obtain ⟨_, _, _, take⟩ := inv.routes4Take
    rw [(inv.reads4 reads).2.2, ← take]; simp [none_, triedOrder, roundFrom]
  · obtain ⟨_, _, _, take⟩ := inv.routes6Take
    rw [(inv.reads6 reads).2.2, ← take]; simp [none_, triedOrder, roundFrom]

/-- IP may go on to the time `now` of a call before it does anything else. -/
theorem RoutedAt.with_now (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ now.val) (below : now.val < U64.max) :
    RoutedAt mem c₀ h { s with host := { s.host with now } } st :=
  { at_ with inv := at_.inv.withNow forward below }

variable (at_ : RoutedAt mem c₀ h s st) {st' : IpEvolvedState}
  (after : RoutedAt mem c₀ h { s with host := { s.host with now } } st')
  (settled : s.host.routes4_len ≠ 0#usize ∨ s.host.routes6_len ≠ 0#usize → s.host.now = now)
include at_ after settled

/-- What IP takes for its own address when it gives the header is one at the time of the call. -/
theorem RoutedAt.own_at_call (address : fictionet_core.addresses.Address) :
    ∃ own, Host.takes_local mem s.host address = ok own ∧ (own = true ↔ st'.ToSelf c₀ now.val (addrOf address)) := by
  obtain ⟨view, reads⟩ := IpReads.exists at_.inv.memLaws s
  have reads' : IpReads mem { s with host := { s.host with now } } { view with stored := now } := { reads with stored := rfl }
  obtain ⟨own, ran, is⟩ := after.takes_itself address
  refine ⟨own, Eq.trans ?_ ran, is⟩
  rw [(after.inv.admission_reads reads').takes_local_run, (at_.inv.admission_reads reads).takes_local_run]
  obtain ⟨settled4, settled6⟩ := at_.inv.settled reads settled
  cases address <;>
    simp only [IpAdmissionView.takesLocal, IpAdmissionView.takes4_at_clock settled4,
      IpAdmissionView.takes6_at_clock settled6] <;> rfl

/-- An IPv4 send inside the host that IP does not refuse for its arguments may be sent at the time of the call, if the host
receives datagrams of its length. -/
theorem RoutedAt.inside_arguments4 {da : Std.Array U8 4#usize} (to_ : rq.destination = .V4 da) {answer}
    (header : Ip.header_inside mem s rq = ok answer) (legal : answer ≠ .Never .Arguments) :
    ∃ view sa most, IpReads mem { s with host := { s.host with now } } view ∧ Arguments4 h.config.hop_limit rq sa da ∧
      SendsFrom4 view.toIpAdmissionView rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) ∧
      (Host.takes_local mem s.host rq.source = ok true ∨ core.num.U32.from_be_bytes da = core.num.U32.MAX) ∧
      most.val + 20 = receives4 h.host st'.q ∧ SizedAnswer rq most answer := by
  obtain ⟨view, reads⟩ := IpReads.exists at_.inv.memLaws s
  obtain ⟨sa, most, source, lives, from_, own, defined, outside, inside, sized⟩ :=
    (at_.inv.admission_reads reads).header_inside4 to_ header legal
  refine ⟨{ view with stored := now }, sa, most, { reads with stored := rfl },
    ⟨source, to_, at_.inv.cfgEq ▸ lives, defined, outside⟩,
    from_.imp_right (.imp_right ?_), own,
    (at_.inv.receives4 (to_ ▸ inside)).trans (at_.inv.receives_same after.inv rfl h.host).1.symm, sized⟩
  simp only [IpAdmissionView.sends4, IpAdmissionView.takes4_at_clock (at_.inv.settled reads settled).1]; exact id

/-- The same for IPv6. -/
theorem RoutedAt.inside_arguments6 {da : Std.Array U8 16#usize} (to_ : rq.destination = .V6 da) {answer}
    (header : Ip.header_inside mem s rq = ok answer) (legal : answer ≠ .Never .Arguments) (goes : answer ≠ .Later) :
    ∃ view sa most, IpReads mem { s with host := { s.host with now } } view ∧ Arguments6 h.config.loopback rq sa da ∧
      SendsFrom6 view.toIpAdmissionView rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da) ∧
      Host.takes_local mem s.host rq.source = ok true ∧
      most.val + 40 = receives6 h.host st'.q ∧ SizedAnswer rq most answer := by
  obtain ⟨view, reads⟩ := IpReads.exists at_.inv.memLaws s
  obtain ⟨sa, most, args, from_, own, inside, sized⟩ := (at_.inv.admission_reads reads).header_inside6 to_ header legal goes
  refine ⟨{ view with stored := now }, sa, most, { reads with stored := rfl }, at_.inv.cfgEq ▸ args,
    from_.imp_right (.imp_right ?_), own,
    (at_.inv.receives6 (to_ ▸ inside)).trans (at_.inv.receives_same after.inv rfl h.host).2.symm, sized⟩
  simp only [IpAdmissionView.sends6_eq, IpAdmissionView.takes6_at_clock (at_.inv.settled reads settled).2]; exact id

end IpLayerTop
