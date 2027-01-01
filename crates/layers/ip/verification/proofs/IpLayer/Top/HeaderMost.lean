import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Lemmas.Send.HeaderToSize
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Top.HeaderSizes
import IpLayer.Top.PathFloor
import IpLayer.Top.Routed.Inv
import IpLayer.Top.Runs.Limit4

/-! # The size that IP names when it refuses a packet for its size

It is what the path carries (`RoutedInv.header_limit`): less than the packet has, and with the header no less than the floor
of a path, which is 552 octets over IPv4 and 1280 over IPv6, or the MTU of the device (`RoutedInv.header_most`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}

/-- The packet for `request` is longer than `most`, and with the header `most` is no less than the floor of a path from a
device of `mtu`. -/
def OverMost (mtu : Nat) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (most : U32) : Prop :=
  most.val < request.payload.val ∧ match request.destination with
    | .V4 _ => min mtu 552 ≤ most.val + 20
    | .V6 _ => min mtu 1280 ≤ most.val + 40

/-- With the header, the most that IP sends to an IPv4 destination is the limit of its path. -/
theorem RoutedInv.payload_limit4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (aged : q.aged = ip.host.now.val)
    {destination : U32} : ∃ most, Host.payload_max4 mem ip.host destination = ok most ∧
      most.val + 20 = q.pmtu4.limit c.mtu.val destination.bv := by
  obtain ⟨entries, view, learned, floor, -⟩ := inv.pmtu4
  obtain ⟨most, read, value⟩ := IpLayerPmtu.payload_max4_native _ _ entries view destination
  have limit := IpLayerPmtu.ipv4CacheAt_limit entries ip.host.path_mtu_entries.1.val c.mtu.val ip.host.now
    ip.host.config.path_mtu_expiry_ms.1 destination
  rw [IpLayerPmtu.ipv4CacheAt, ← aged, ← learned, IpLayerPmtu.limit_estimates4] at limit
  have low := IpLayerPmtu.pathSlot4_floor entries ip.host.path_mtu_entries.1.val destination
    fun row here some_ => (floor row here some_).1
  rw [inv.cfgEq] at low
  have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
  refine ⟨most, read, ?_⟩
  rw [limit, value, inv.pmax.payload4]
  split
  · rename_i held
    have := low held.1
    omega
  · omega

/-- What IP answers for an IPv4 packet whose arguments it takes comes from the IPv4 header. -/
private theorem header4_of {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {to_ : Std.Array U8 4#usize} (four : request.destination = .V4 to_)
        {answer}
    (run : Host.header_for mem host request = ok answer) (takes : answer ≠ .Never .Arguments) :
    ∃ hop, Host.header4 mem host request (core.num.U32.from_be_bytes to_) hop = ok answer := by
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact (takes rfl).elim
  | v6 there | v6Refused there => cases four.symm.trans there
  | unspecified there _ _ _ _ _ route | held there _ _ _ _ _ route =>
    cases four.symm.trans there
    cases route with
    | badDestination => exact (takes rfl).elim
    | routed _ _ _ _ _ header => exact ⟨_, header⟩
  | anyIp there _ _ _ _ _ _ route =>
    cases four.symm.trans there
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp route with
    | refused | broadcast => exact (takes rfl).elim
    | routed _ _ _ _ _ header => exact ⟨_, header⟩

/-- What an IPv6 path takes is no less than the floor of a path. -/
private theorem RoutedInv.limit_floor6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (destination : List UInt8) :
    min c.mtu.val 1280 ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, [], destination, 0⟩) := by
  have same : q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, [], destination, 0⟩ =
      q.paths.estimate (q.cfg6 (hostOf c e4 e6 g4 g6)) _ := ite_eq_left rfl
  have := path6_floor inv.pmtu inv.pmax (path := ⟨true, [], destination, 0⟩) rfl
  have := inv.pmax.mtu6_floor
  omega

/-- What IP answers for an IPv6 packet: the IPv6 header, for one that its path takes, or that it is too large for its path, or it
takes no such packet now. -/
private theorem header6_of {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {to_ : Std.Array U8 16#usize}
    (six : request.destination = .V6 to_) {answer} (run : Host.header_for mem host request = ok answer) :
    (∃ hop, header_to request v6.HEADER host.payload_max.2 hop = ok answer) ∧ answer ≠ .Never .NoRoute ∧ (∃ most,
        Host.payload_max6 mem host (core.num.U128.from_be_bytes to_) = ok most ∧ ¬ request.payload > most) ∨
      answer = .Never .NoRoute ∨ (∃ most, Host.payload_max6 mem host (core.num.U128.from_be_bytes to_) = ok most ∧
        request.payload > most ∧ answer = .Never (.TooLarge most)) ∨ answer = .Later ∨ answer = .Never .Arguments := by
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed there | zeroTtl there | unspecifiedRefused there | unspecified there | held there | anyIp there
  | unowned there => cases six.symm.trans there
  | v6 there found header =>
    cases six.symm.trans there
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | noHop => cases (IpEffect.header_to_effect _ _ _ _ _).mp header with | noRoute => exact .inr (.inl rfl)
    | fits _ limit within =>
      refine .inl ⟨⟨_, header⟩, ?_, _, limit, within⟩
      cases (IpEffect.header_to_effect _ _ _ _ _).mp header <;> nofun
  | v6Refused there found =>
    cases six.symm.trans there
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | tooLarge _ limit over => exact .inr (.inr (.inl ⟨_, limit, over, rfl⟩))
    | refused route => cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | v4Source | extension | badDestination | badSource => exact .inr (.inr (.inr (.inr rfl)))
      | checked _ _ _ _ _ _ _ pick => cases pick with
        | unspecifiedRefused => exact .inr (.inr (.inr (.inr rfl)))
        | lookup _ _ lookup => cases lookup with
          | later _ _ turned => split at turned <;> simp [← turned]

/-- **The size that IP names** is less than the packet has, and with the header it is what the path takes. -/
theorem RoutedInv.header_limit (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (aged : q.aged = ip.host.now.val)
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {most : U32}
    (run : Host.header_for mem ip.host request = ok (.Never (.TooLarge most))) :
    most.val < request.payload.val ∧ match request.destination with
      | .V4 to_ => most.val + 20 = q.pmtu4.limit c.mtu.val (core.num.U32.from_be_bytes to_).bv
      | .V6 to_ => ∀ source tos, most.val + 40 = min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, source, natBytes 16
              (core.num.U128.from_be_bytes to_).val, tos⟩) := by
  split
  · rename_i to_ four
    obtain ⟨_, header⟩ := header4_of four run nofun
    obtain ⟨_, read, made⟩ := IpEffect.header4_run mem header
    obtain ⟨_, again, limit⟩ := inv.payload_limit4 aged (destination := core.num.U32.from_be_bytes to_)
    cases Library.ok_inj (again.symm.trans read)
    cases (IpEffect.header_to_effect _ _ _ _ _).mp made with
    | tooLarge over => exact ⟨over, limit⟩
  · rename_i to_ six
    have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
    have most6 := inv.cfgOk.mtu_le
    have mtu6 := inv.pmax.mtu6_le
    have value (source : List UInt8) (tos : Nat) := IpLayerSend.payload_max6_read mem c e4 e6 g4 g6 ip q inv.pmtu inv.pmax least
      ip.host.now (fun _ => aged) (core.num.U128.from_be_bytes to_) source tos
    rcases header6_of six run with ⟨⟨_, header⟩, -, named, limit, within⟩ | no | ⟨_, limit, over, is_⟩ | no | no <;> try cases no
    · obtain ⟨_, again, value⟩ := value [] 0
      cases Library.ok_inj (limit.symm.trans again)
      have interface := inv.pmax.payload6
      cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
      | tooLarge over => scalar_tac
    · cases is_
      refine ⟨over, fun source tos => ?_⟩
      obtain ⟨_, again, value⟩ := value source tos
      cases Library.ok_inj (limit.symm.trans again)
      omega

/-- **The packet that IP asks the link for** is its family's header and the payload, no longer than its path takes. -/
theorem RoutedInv.header_now (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (aged : q.aged = ip.host.now.val)
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {head} (run : Host.header_for mem ip.host request = ok (.Now head)) :
    head.requested.tos = request.tos ∧ head.requested.bytes.val = head.len.val + request.payload.val ∧
      match request.destination with
      | .V4 to_ => head.len.val = 20 ∧ request.payload.val + 20 ≤ q.pmtu4.limit c.mtu.val (core.num.U32.from_be_bytes to_).bv
      | .V6 to_ => head.len.val = 40 ∧ ∀ source tos, request.payload.val + 40 ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, source, natBytes 16
              (core.num.U128.from_be_bytes to_).val, tos⟩) := by
  split
  · rename_i to_ four
    obtain ⟨_, header⟩ := header4_of four run nofun
    obtain ⟨_, read, made⟩ := IpEffect.header4_run mem header
    obtain ⟨_, again, limit⟩ := inv.payload_limit4 aged (destination := core.num.U32.from_be_bytes to_)
    cases Library.ok_inj (again.symm.trans read)
    obtain ⟨tos, len, whole, within⟩ := header_to_size (by rw [IpEffect.v4_HEADER_eq]; decide) made
    exact ⟨tos, whole, by rw [len, IpEffect.v4_HEADER_eq]; rfl, limit ▸ Nat.add_le_add_right within 20⟩
  · rename_i to_ six
    have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
    rcases header6_of six run with ⟨⟨_, header⟩, -, _, limit, within⟩ | no | ⟨_, _, _, no⟩ | no | no <;> try cases no
    obtain ⟨tos, len, whole, -⟩ := header_to_size (by rw [v6_header_eq]; decide) header
    refine ⟨tos, whole, by rw [len, v6_header_eq]; rfl, fun source tos => ?_⟩
    obtain ⟨_, again, value⟩ := IpLayerSend.payload_max6_read mem c e4 e6 g4 g6 ip q inv.pmtu inv.pmax least
      ip.host.now (fun _ => aged) (core.num.U128.from_be_bytes to_) source tos
    cases Library.ok_inj (limit.symm.trans again)
    have within : request.payload.val ≤ _ := Nat.le_of_not_lt within
    omega

theorem RoutedInv.header_most (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (aged : q.aged = ip.host.now.val)
    (floor : KeepsFloor4 c.mtu.val q.pmtu4) {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {most : U32}
    (run : Host.header_for mem ip.host request = ok (.Never (.TooLarge most))) : OverMost c.mtu.val request most := by
  obtain ⟨over, limit⟩ := inv.header_limit aged run
  refine ⟨over, ?_⟩
  split at limit
  · exact limit ▸ floor.limit
  · exact limit [] 0 ▸ inv.limit_floor6 _

/-- An IPv6 header has 40 octets. -/
theorem header_len6 {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {to_ : Std.Array U8 16#usize} (six : request.destination = .V6 to_) {head}
    (run : Host.header_for mem host request = ok (.Now head)) : head.len.val = 40 := by
  rcases header6_of six run with ⟨⟨_, header⟩, -⟩ | no | ⟨_, _, _, no⟩ | no | no <;> try cases no
  cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
  | now => rw [v6_header_eq]; rfl

/-- An IPv4 header has 20 octets. -/
theorem header_len4 {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (four : ∃ to_, request.destination = .V4 to_) {head}
    (run : Host.header_for mem host request = ok (.Now head)) : head.len.val = 20 := by
  obtain ⟨_, four⟩ := four
  obtain ⟨_, header⟩ := header4_of four run nofun
  obtain ⟨_, _, made⟩ := IpEffect.header4_run mem header
  cases (IpEffect.header_to_effect _ _ _ _ _).mp made with
  | now => rw [IpEffect.v4_HEADER_eq]; rfl

end IpLayerTop
