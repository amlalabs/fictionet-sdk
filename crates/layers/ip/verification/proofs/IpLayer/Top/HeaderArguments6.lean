import IpLayer.Lemmas.Host.Arguments6
import IpLayer.Top.HeaderHop6

/-! # IP answers an IPv6 send with arguments it allows by the next hop of its reading, unless it puts it off -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
  {g6 : List U128} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {view : IpHostView}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {sa da : Std.Array U8 16#usize}

/-- An IPv6 send that IP does not refuse for its arguments and does not put off meets the rules for them, and is answered by its
next hop. -/
theorem RoutedInv.header_arguments6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    (to_ : rq.destination = .V6 da) {answer} (run : Host.header_for mem ip.host rq = ok answer)
    (legal : answer ≠ .Never .Arguments) (now : answer ≠ .Later) : ∃ sa, Arguments6 c.loopback rq sa da ∧
      SendsFrom6 view.toIpAdmissionView rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da) ∧
      AnswersHop6 (view.nextHop6 ip.host.now (core.num.U128.from_be_bytes da)) answer := by
  have admission := inv.admission_reads reads
  have table {hop} (route : Host.next_hop6 mem ip.host (core.num.U128.from_be_bytes da) = ok hop) :
      hop = (view.nextHop6 ip.host.now (core.num.U128.from_be_bytes da)).map fun next => .V6 (core.num.U128.to_be_bytes next) :=
    Library.ok_inj (route.symm.trans (admission.six.next_hop6_run _ _))
  have routed {hop} (route : Host.route6_for mem ip.host rq (core.num.U128.from_be_bytes da) = ok (.Ok hop)) :
      ∃ sa, Arguments6 c.loopback rq sa da ∧
        SendsFrom6 view.toIpAdmissionView rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da) ∧
        hop = (view.nextHop6 ip.host.now (core.num.U128.from_be_bytes da)).map
          fun next => .V6 (core.num.U128.to_be_bytes next) := by
    obtain ⟨sa, args, sends⟩ := admission.route6_arguments to_ route
    rw [inv.cfgEq] at args
    refine ⟨sa, args, sends.elim id fun ⟨set, _, last⟩ => .inr ⟨set, ?_⟩, ?_⟩
    · rw [IpAdmissionView.sends6_eq, IpAdmissionView.holds6, (inv.reads6 reads).2.1, (inv.routeCache.last6_valid _ _ _ last).1]
      rfl
    · cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | unspecified _ _ found => exact table found
        | cached _ cached made =>
          simp only [fictionet_core.addresses.Address.v6, lift, Std.bind_ok] at made
          obtain ⟨last, fresh⟩ := IpEffect.cachedHop6_hit cached
          rw [inv.last_hop6 reads last (Nat.le_refl _) fresh, ← Library.ok_inj made]
          rfl
        | lookup _ _ lookup =>
          cases lookup with
          | held _ found | anyIp _ _ found => exact table found
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed there | zeroTtl there | unspecifiedRefused there | unspecified there | held there | anyIp there
  | unowned there => cases to_.symm.trans there
  | v6Refused there found =>
    cases to_.symm.trans there
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | refused route =>
      cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | v4Source | extension | badDestination | badSource => exact (legal rfl).elim
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | unspecifiedRefused => exact (legal rfl).elim
        | lookup _ _ lookup =>
          cases lookup with
          | later _ _ turned => split at turned <;> simp_all
    | tooLarge route =>
      obtain ⟨sa, args, sends, goes⟩ := routed route
      exact ⟨sa, args, sends, .inr ⟨⟨_, rfl⟩, fun none_ => by simp [none_] at goes⟩⟩
  | @v6 _ hop _ there found header =>
    cases to_.symm.trans there
    obtain ⟨sa, args, sends, goes⟩ := routed (hop := hop) (by
      cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
      | noHop route | fits route => exact route)
    refine ⟨sa, args, sends, ?_⟩
    cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
    | noRoute => exact .inl ⟨rfl, Option.map_eq_none_iff.mp goes.symm⟩
    | tooLarge => exact .inr ⟨⟨_, rfl⟩, fun none_ => by simp [none_] at goes⟩
    | now =>
      obtain ⟨next, is, to_⟩ := Option.map_eq_some_iff.mp goes.symm
      exact ⟨next, is, to_.symm⟩

/-- An IPv6 send IP accepts uses the next hop of the reading, including for
a source IP accepts through its routes. -/
theorem RoutedInv.header_now_hop6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {source destination : Std.Array U8 16#usize}
    (six : request.source = .V6 source) (to_ : request.destination = .V6 destination) {header}
    (run : Host.header_for mem ip.host request = ok (.Now header)) :
    AnswersHop6 (view.nextHop6 ip.host.now (core.num.U128.from_be_bytes destination)) (.Now header) ∧
      (core.num.U128.from_be_bytes source ≠ 0#u128 → ∃ a, view.holds6 a = true) := by
  obtain ⟨_, args, from_, answer⟩ := inv.header_arguments6 reads to_ run nofun nofun
  cases six.symm.trans args.source
  refine ⟨answer, fun named => ?_⟩
  obtain ⟨-, allowed⟩ := from_.resolve_left fun zero => named zero.1
  simp only [IpAdmissionView.sends6, Bool.or_eq_true, Bool.and_eq_true] at allowed
  rcases allowed with held | ⟨_, routed⟩
  · exact ⟨_, held⟩
  · cases selected : selectRoute6 view.tried6 (core.num.U128.from_be_bytes source) view.stored with
    | none => simp [selected] at routed
    | some a => exact ⟨a, by simpa [selected] using routed⟩

/-- What IP answers for an IPv6 packet of a transport, by the next hop of its reading. -/
theorem RoutedInv.header_hop6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {source destination : Std.Array U8 16#usize}
    (six : request.source = .V6 source) (to_ : request.destination = .V6 destination) {answer}
    (run : Host.header_for mem ip.host request = ok answer)
    (held : view.holds6 (core.num.U128.from_be_bytes source) = true) (takes : answer ≠ .Never .Arguments) :
    AnswersHop6 (view.nextHop6 ip.host.now (core.num.U128.from_be_bytes destination)) answer := by
  refine (inv.header_arguments6 reads to_ run takes fun later => ?_).elim fun _ is => is.2.2
  subst later
  exact Bool.false_ne_true ((inv.header_later_source6 reads six to_ run).1.symm.trans held)

end IpLayerTop
