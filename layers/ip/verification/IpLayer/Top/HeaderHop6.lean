import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Top.Admission.Takes
import IpLayer.Top.RecordHop6

/-! # Where IP sends an IPv6 packet of a transport, or why it does not

From an address the host holds, unless IP refuses the arguments: the header goes to the next hop that IP's reading gives
at IP's clock, also when IP takes that hop from the last route it chose. IP refuses only a packet that is too large or
has no next hop, and it never asks to wait. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State} {view : IpHostView}

/-- What IP answers for a packet whose next hop is `hop`. -/
def AnswersHop6 (hop : Option U128) : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
    fictionet_interface_datagrams.SendRefusal → Prop
  | .Now head => ∃ next, hop = some next ∧ head.requested.next_hop = .V6 (core.num.U128.to_be_bytes next)
  | .Never why => hop = none ∨ ∃ most, why = .TooLarge most
  | .Later => False

/-- The last route IP chose is the one its reading gives, until it expires. -/
private theorem RoutedInv.cached_hop6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {source destination hop : U128} (cached : IpEffect.cachedHop6 ip.host source destination = some hop) :
    view.nextHop6 ip.host.now destination = some hop := by
  obtain ⟨last, fresh⟩ := IpEffect.cachedHop6_hit cached
  obtain ⟨-, _, early, goes, lasts⟩ := inv.routeCache.last6_valid _ _ _ last
  obtain ⟨rfl, rfl, rfl⟩ := inv.reads6 reads
  rw [IpAdmissionView.nextHop6]
  by_cases none_ : view.routes6 = []
  · rw [none_] at goes ⊢
    exact goes
  · rwa [selectRoute6_before_deadline _ destination early fresh (lasts none_).2]

/-- The route of a packet from an address the host holds. -/
private theorem RoutedInv.route_hop6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {source : Std.Array U8 16#usize} {destination : U128}
    (six : request.source = .V6 source) (held : view.holds6 (core.num.U128.from_be_bytes source) = true) {answer}
    (run : Host.route6_for mem ip.host request destination = ok answer) :
    answer = .Err (.Never .Arguments) ∨
      answer = .Ok ((view.nextHop6 ip.host.now destination).map fun hop => .V6 (core.num.U128.to_be_bytes hop)) := by
  have admission := inv.admission_reads reads
  have holds := admission.holds6_run (core.num.U128.from_be_bytes source)
  rw [held] at holds
  have table {hop} (route : Host.next_hop6 mem ip.host destination = ok hop) :
      hop = (view.nextHop6 ip.host.now destination).map fun hop => .V6 (core.num.U128.to_be_bytes hop) :=
    Library.ok_inj (route.symm.trans (admission.six.next_hop6_run destination ip.host.now))
  cases (IpEffect.route6_for_effect mem _ _ _ _).mp run with
  | v4Source here => cases six.symm.trans here
  | extension | badDestination | badSource => exact .inl rfl
  | checked here _ _ _ _ _ _ pick =>
    cases six.symm.trans here
    cases pick with
    | unspecifiedRefused => exact .inl rfl
    | unspecified _ _ route => exact .inr (congrArg _ (table route))
    | cached _ cached made =>
      simp only [fictionet_core.addresses.Address.v6, lift, Std.bind_ok] at made
      rw [inv.cached_hop6 reads cached, ← Library.ok_inj made]
      exact .inr rfl
    | lookup _ _ lookup =>
      cases lookup with
      | held _ route => exact .inr (congrArg _ (table route))
      | anyIp not_ | later not_ => cases Library.ok_inj (holds.symm.trans not_)

/-- What IP answers for an IPv6 packet of a transport, by the next hop of its reading. -/
theorem RoutedInv.header_hop6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {source destination : Std.Array U8 16#usize}
    (six : request.source = .V6 source) (to_ : request.destination = .V6 destination) {answer}
    (run : Host.header_for mem ip.host request = ok answer)
    (held : view.holds6 (core.num.U128.from_be_bytes source) = true) (takes : answer ≠ .Never .Arguments) :
    AnswersHop6 (view.nextHop6 ip.host.now (core.num.U128.from_be_bytes destination)) answer := by
  have routed {answer} := inv.route_hop6 reads (destination := core.num.U128.from_be_bytes destination) (answer := answer) six held
  have goes {hop} (found : Host.hop6_for mem ip.host request (core.num.U128.from_be_bytes destination) = ok (.Ok hop)) :
      hop = (view.nextHop6 ip.host.now (core.num.U128.from_be_bytes destination)).map
        fun hop => .V6 (core.num.U128.to_be_bytes hop) := by
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | noHop route | fits route => exact core.result.Result.Ok.inj ((routed route).resolve_left nofun)
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed there | zeroTtl there | unspecifiedRefused there | unspecified there | held there | anyIp there
  | unowned there => cases to_.symm.trans there
  | v6Refused there found =>
    cases to_.symm.trans there
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | refused route =>
      obtain is | is := routed route <;> cases is
      exact absurd rfl takes
    | tooLarge => exact .inr ⟨_, rfl⟩
  | v6 there found header =>
    cases to_.symm.trans there
    cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
    | noRoute => exact .inl (Option.map_eq_none_iff.mp (goes found).symm)
    | tooLarge => exact .inr ⟨_, rfl⟩
    | now =>
      obtain ⟨next, is, to_⟩ := Option.map_eq_some_iff.mp (goes found).symm
      exact ⟨next, is, to_.symm⟩

end IpLayerTop
