import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.Ip.Header
import IpLayer.Effect.Ip.Wake

/-! # What `Ip::header` does not read

The wakeup that `Ip::want` stores. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

local notation "Send" => fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading

/-- `h` with another wakeup. -/
private abbrev other (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : U64) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { h with want_wake := w }

variable {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {send : Send}
  (w : U64)

private theorem route4_other {top s d : U32} {answer : _} (route : IpEffect.Route4 mem h send top s d answer) :
    IpEffect.Route4 mem (other h w) send top s d answer := by
  cases route with
  | badDestination first refused => exact .badDestination first refused
  | routed first zero loopback found made header =>
    refine .routed first zero loopback ?_ made header
    cases found with
    | lookup fresh next => exact .lookup fresh next
    | cached assigned cache => exact .cached assigned cache

private theorem any_ip4_other {s d : U32} {answer : _} (header : Host.header_any_ip4 mem h send s d = ok answer) :
    Host.header_any_ip4 mem (other h w) send s d = ok answer := by
  refine (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mpr ?_
  cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp header with
  | refused first refused => exact .refused first refused
  | broadcast first zero loopback wide => exact .broadcast first zero loopback wide
  | routed first zero loopback route made header narrow => exact .routed first zero loopback route made header narrow

private theorem route6_other {d : U128} {answer : _}
    (route : Host.route6_for mem h send d = ok answer) :
    Host.route6_for mem (other h w) send d = ok answer := by
  refine (IpEffect.route6_for_effect mem _ _ _ _).mpr ?_
  cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
  | v4Source source => exact .v4Source source
  | extension source refused => exact .extension source refused
  | badDestination source plain scope top refused => exact .badDestination source plain scope top refused
  | badSource source plain scope top good first refused => exact .badSource source plain scope top good first refused
  | checked source plain scope top good first allowed pick =>
    refine .checked source plain scope top good first allowed ?_
    cases pick with
    | unspecified zero initialization next => exact .unspecified zero initialization next
    | unspecifiedRefused zero initialization => exact .unspecifiedRefused zero initialization
    | cached set cache made => exact .cached set cache made
    | lookup set cache found =>
      cases found with
      | held holds next => exact .lookup set cache (.held holds next)
      | anyIp holds ours next => exact .lookup set cache (.anyIp holds ours next)
      | later holds ours turned => exact .lookup set cache (.later holds ours turned)

private theorem hop6_other {d : U128} {answer : _}
    (hop : Host.hop6_for mem h send d = ok answer) :
    Host.hop6_for mem (other h w) send d = ok answer := by
  refine (IpEffect.hop6_for_effect mem _ _ _ _).mpr ?_
  cases (IpEffect.hop6_for_effect mem _ _ _ _).mp hop with
  | refused route => exact .refused (route6_other w route)
  | noHop route most => exact .noHop (route6_other w route) most
  | tooLarge route most over => exact .tooLarge (route6_other w route) most over
  | fits route most within => exact .fits (route6_other w route) most within

private theorem header_for_other {answer : _} (header : Host.header_for mem h send = ok answer) :
    Host.header_for mem (other h w) send = ok answer := by
  refine (IpEffect.header_for_effect mem _ _ _).mpr ?_
  cases (IpEffect.header_for_effect mem _ _ _).mp header with
  | mixed aim source => exact .mixed aim source
  | zeroTtl aim source zero => exact .zeroTtl aim source zero
  | unspecifiedRefused aim source ttl top zero refused => exact .unspecifiedRefused aim source ttl top zero refused
  | unspecified aim source ttl top zero initialization route =>
    exact .unspecified aim source ttl top zero initialization (route4_other w route)
  | held aim source ttl top assigned holds route =>
    exact .held aim source ttl top assigned holds (route4_other w route)
  | anyIp aim source ttl top assigned holds ours routed =>
    exact .anyIp aim source ttl top assigned holds ours (any_ip4_other w routed)
  | unowned aim source ttl top assigned holds ours => exact .unowned aim source ttl top assigned holds ours
  | v6 aim found headed => exact .v6 aim (hop6_other w found) headed
  | v6Refused aim found => exact .v6Refused aim (hop6_other w found)

/-- After `Ip::want`, `Ip::header` answers a send as it did before. -/
theorem want_keeps_header {ip asked : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {wanted send : Send}
    {answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal}
    (want : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want mem ip now wanted = ok asked)
    (header : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem ip send = ok (answer, ip)) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem asked send = ok (answer, asked) := by
  obtain ⟨w, rfl⟩ := IpEffect.want_only_updates_wake mem want
  have found := ((IpEffect.header_effect mem _ _ _ _).mp header).1
  exact (IpEffect.header_effect mem _ _ _ _).mpr ⟨header_for_other w found, rfl⟩

#print axioms want_keeps_header

end IpLayerTop
