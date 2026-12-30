import IpLayer.Effect.Host.HeaderAnyIp4
import IpLayer.Top.HeaderHop4
import IpLayer.Top.Routed.Reads

/-! # A packet for the host itself that gets no header

IP has such a packet wait for the same reason as one for the link (`RoutedInv.header_of_local`), and refuses it for its
addresses or for its length (`header_local_never`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
  {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : FictionetSpec.Ip.Host.Whole.State}
  {rq : fictionet_interface_datagrams.IpSend U32 Unit}
  {answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal}

local notation "Answer.Now" => @fictionet_core.layer.Sending.Now (fictionet_interface_packets.Frame U32)
  fictionet_interface_datagrams.SendRefusal
local notation "Answer.Never" => @fictionet_core.layer.Sending.Never (fictionet_interface_packets.Frame U32)
  fictionet_interface_datagrams.SendRefusal

/-- A next hop gives a header, or the packet is too long. -/
theorem header_to_hop {len : Usize} {most : U32} {hop : fictionet_core.addresses.Address}
    (run : header_to rq len most (some hop) = ok answer) :
    (∃ header, answer = .Now header) ∨ ∃ most, answer = .Never (.TooLarge most) := by
  unfold header_to at run
  dsimp only at run
  split at run
  · cases Library.ok_inj run; exact .inr ⟨_, rfl⟩
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; exact .inl ⟨_, rfl⟩

theorem header4_hop {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {destination : U32}
    {hop : fictionet_core.addresses.Address} (run : Host.header4 mem host rq destination (some hop) = ok answer) :
    (∃ header, answer = .Now header) ∨ ∃ most, answer = .Never (.TooLarge most) := by
  unfold Host.header4 at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  exact header_to_hop run

/-- The route cache names no source that the host may not send from. -/
private theorem RoutedInv.not_cached (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {source destination : U128}
    (free : Host.holds6 mem s.host source = ok false) : cachedHop6 s.host source destination = none := by
  cases cached : cachedHop6 s.host source destination with
  | none => rfl
  | some hop =>
    have held := (inv.routeCache.last6_valid _ _ _ (cachedHop6_hit cached).1).1
    cases Library.ok_inj (free.symm.trans ((inv.reads.holds6_run source).trans (congrArg ok held)))

/-- What the checks of an IPv6 packet for the host itself answer without a header, they answer on the link too. -/
private theorem RoutedInv.header_of_check6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {destination : Std.Array U8 16#usize}
    (to_ : rq.destination = .V6 destination)
    (check : Host.check_send6 mem s.host rq (core.num.U128.from_be_bytes destination) false = ok (.Err answer)) :
    Host.header_for mem s.host rq = ok answer := by
  refine (header_for_effect ..).mpr (.v6Refused to_ ((hop6_for_effect ..).mpr (.refused ((route6_for_effect ..).mpr ?_))))
  cases (check_send6_effect ..).mp check with
  | v4Source from_ => exact .v4Source from_
  | extension from_ named => exact .extension from_ named
  | badDestination from_ plain scope top refused => exact .badDestination from_ plain scope top refused
  | badSource from_ plain scope top allowed first refused => exact .badSource from_ plain scope top allowed first refused
  | checked from_ plain scope top allowed first fine pick =>
    refine .checked from_ plain scope top allowed first fine ?_
    cases pick with
    | unspecifiedRefused zero initial => exact .unspecifiedRefused zero initial
    | sender assigned _ sender =>
      cases sender with
      | later holds ours turned => exact .lookup assigned (inv.not_cached holds) (.later holds ours turned)

/-- A packet that waits inside waits on the link too: its source is still being tested. -/
theorem RoutedInv.header_of_local (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (inside : Host.header_local mem s.host rq = ok .Later) : Host.header_for mem s.host rq = ok .Later := by
  have never {P : Prop} (made : (∃ header, .Later = Answer.Now header) ∨ ∃ most, .Later = Answer.Never (.TooLarge most)) : P :=
    made.elim (fun ⟨_, no⟩ => nomatch no) fun ⟨_, no⟩ => nomatch no
  cases (header_local_effect ..).mp inside with
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route =>
    cases route with | routed _ _ _ header => exact never (header4_hop header)
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | v6 _ found header =>
    cases found with
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, -, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits
      exact never (header_to_hop header)
  | v6Refused to_ found =>
    cases found with
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, -, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits
    | refused check => exact inv.header_of_check6 to_ check

/-- **A packet for the host itself that is refused for its addresses** would be refused on the link too, or its source is no address
of the host. Its destination is in neither `0/8` nor `127/8`. -/
theorem RoutedInv.header_local_arguments (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (defined : ∀ d, rq.destination = .V4 d →
      (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0 ∧ (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127)
    (inside : Host.header_local mem s.host rq = ok (.Never .Arguments)) :
    Host.header_for mem s.host rq = ok (.Never .Arguments) ∨ Host.takes_local mem s.host rq.source = ok false := by
  have never {P : Prop} (made : (∃ header, .Never .Arguments = Answer.Now header) ∨
      ∃ most, .Never .Arguments = Answer.Never (.TooLarge most)) : P :=
    made.elim (fun ⟨_, no⟩ => nomatch no) fun ⟨_, no⟩ => nomatch no
  cases (header_local_effect ..).mp inside with
  | mixed to_ from_ => exact .inl ((header_for_effect ..).mpr (.mixed to_ from_))
  | zeroTtl to_ from_ zero => exact .inl ((header_for_effect ..).mpr (.zeroTtl to_ from_ zero))
  | unspecifiedRefused to_ from_ ttl top zero initial =>
    exact .inl ((header_for_effect ..).mpr (.unspecifiedRefused to_ from_ ttl top zero initial))
  | unowned _ from_ _ _ _ foreign => exact .inr (from_ ▸ foreign)
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | unspecified to_ _ _ _ _ _ route | held to_ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ header => exact never (header4_hop header)
    | badDestination top refused =>
      have value := top_octet4 top
      have := defined _ to_
      rcases refused with rfl | rfl
      · exact absurd value.symm this.1
      · exact absurd value.symm this.2
  | v6 _ found header =>
    cases found with
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, -, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits
      exact never (header_to_hop header)
  | v6Refused to_ found =>
    cases found with
    | refused check => exact .inl (inv.header_of_check6 to_ check)
    | foreign _ foreign => exact .inr foreign
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, -, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits

/-- **A packet for the host itself is refused for its addresses or for its length**, and for nothing else. -/
theorem header_local_never {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {why : fictionet_interface_datagrams.SendRefusal}
    (inside : Host.header_local mem host rq = ok (.Never why)) : why = .Arguments ∨ ∃ most, why = .TooLarge most := by
  have long (made : (∃ header, .Never why = Answer.Now header) ∨ ∃ most, .Never why = Answer.Never (.TooLarge most)) :
      why = .Arguments ∨ ∃ most, why = .TooLarge most :=
    .inr (made.elim (fun ⟨_, no⟩ => nomatch no) fun ⟨most, is⟩ => ⟨most, fictionet_core.layer.Sending.Never.inj is⟩)
  cases (header_local_effect ..).mp inside with
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact .inl rfl
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route =>
    cases route with
    | badDestination => exact .inl rfl
    | routed _ _ _ header => exact long (header4_hop header)
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | v6 _ found header =>
    cases found with
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, -, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits
      exact long (header_to_hop header)
  | v6Refused _ found =>
    cases found with
    | foreign => exact .inl rfl
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, -, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits
      exact .inr ⟨_, rfl⟩
    | refused check =>
      cases (check_send6_effect ..).mp check with
      | v4Source | extension | badDestination | badSource => exact .inl rfl
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | unspecifiedRefused => exact .inl rfl
        | sender _ _ sender =>
          cases sender with
          | later _ _ turned => split at turned <;> cases turned; exact .inl rfl

#print axioms RoutedInv.header_of_local
#print axioms RoutedInv.header_local_arguments
#print axioms header_local_never

end IpLayerTop
