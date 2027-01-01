import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.HeaderTo

/-! # IP has one answer for two short packets of a transport between the same addresses

Its choice of an IPv6 next hop does not read the type of service. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {one two : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {from_ to_ : Std.Array U8 16#usize}
  {header : layer.Header (fictionet_interface_packets.Frame U32)}

/-- **For IPv6**, where one packet goes the other is never put off, and it has the same next hop. -/
theorem same_hop6 (first : one.destination = .V6 to_) (second : two.destination = .V6 to_) (source : one.source = .V6 from_)
    (same : two.source = .V6 from_) (specified : core.num.U128.from_be_bytes from_ ≠ 0#u128) (protocol : two.protocol =
        one.protocol) (bare : two.options.len = 0#u8)
    (now_ : Host.header_for mem host one = ok (.Now header)) :
    Host.header_for mem host two ≠ ok .Later ∧ ∀ other, Host.header_for mem host two = ok (.Now other) →
      other.requested.next_hop = header.requested.next_hop := by
  have route {d : U128} {hop} (goes : Host.route6_for mem host one d = ok (.Ok hop)) :
      Host.route6_for mem host two d = ok (.Ok hop) := by
    refine (IpEffect.route6_for_effect mem _ _ _ _).mpr ?_
    cases (IpEffect.route6_for_effect mem _ _ _ _).mp goes with
    | checked from_ plain scopeShift topShift allowed sourceTop sourceAllowed pick =>
      cases source.symm.trans from_
      refine .checked same (fun barred => plain (.inr (protocol ▸ barred.resolve_left (· bare)))) scopeShift topShift allowed sourceTop sourceAllowed ?_
      cases pick with
      | unspecified zero => exact absurd zero specified
      | cached assigned cache made => exact .cached assigned cache made
      | lookup assigned cache lookup => exact .lookup assigned cache lookup
  have hop {d : U128} {hop answer} (goes : Host.hop6_for mem host one d = ok (.Ok (some hop)))
      (again : Host.hop6_for mem host two d = ok answer) : (∃ most, answer = .Err (.Never (.TooLarge most))) ∨ answer =
          .Ok (some hop) := by
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp goes with
    | fits first =>
      cases (IpEffect.hop6_for_effect mem _ _ _ _).mp again with
      | refused other | noHop other => cases Library.ok_inj ((route first).symm.trans other)
      | tooLarge => exact .inl ⟨_, rfl⟩
      | fits other => cases Library.ok_inj ((route first).symm.trans other); exact .inr rfl
  have goes : Host.hop6_for mem host one (core.num.U128.from_be_bytes to_) = ok (.Ok (some header.requested.next_hop)) := by
    cases (IpEffect.header_for_effect mem _ _ _).mp now_ with
    | unspecified there | held there | anyIp there => cases first.symm.trans there
    | v6Refused there found =>
      cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
      | refused found =>
        cases (IpEffect.route6_for_effect mem _ _ _ _).mp found with
        | checked _ _ _ _ _ _ _ pick =>
          cases pick with
          | lookup _ _ lookup => cases lookup with | later _ _ turned => split at turned <;> cases turned
    | v6 there found made =>
      cases first.symm.trans there
      cases (IpEffect.header_to_effect _ _ _ _ _).mp made
      exact found
  refine ⟨fun later => ?_, fun other again => ?_⟩
  · cases (IpEffect.header_for_effect mem _ _ _).mp later with
    | unspecified there | held there | anyIp there => cases second.symm.trans there
    | v6Refused there found =>
      cases second.symm.trans there
      obtain ⟨_, is⟩ | is := hop goes found <;> cases is
    | v6 there _ made => cases (IpEffect.header_to_effect _ _ _ _ _).mp made
  · cases (IpEffect.header_for_effect mem _ _ _).mp again with
    | unspecified there | held there | anyIp there => cases second.symm.trans there
    | v6Refused there found =>
      cases second.symm.trans there
      obtain ⟨_, is⟩ | is := hop goes found <;> cases is
    | v6 there found made =>
      cases second.symm.trans there
      cases (IpEffect.header_to_effect _ _ _ _ _).mp made
      obtain ⟨_, is⟩ | is := hop goes found <;> cases is
      rfl

/-- **For IPv4**, no packet is put off. -/
theorem not_later4 {to_ : Std.Array U8 4#usize} (four : one.destination = .V4 to_) : Host.header_for mem host one ≠ ok .Later := by
  intro later
  cases (IpEffect.header_for_effect mem _ _ _).mp later with
  | v6 there | v6Refused there => cases four.symm.trans there
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ _ _ made =>
      obtain ⟨_, _, made⟩ := IpEffect.header4_run mem made
      cases (IpEffect.header_to_effect _ _ _ _ _).mp made
  | anyIp _ _ _ _ _ _ _ route =>
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp route with
    | routed _ _ _ _ _ made =>
      obtain ⟨_, _, made⟩ := IpEffect.header4_run mem made
      cases (IpEffect.header_to_effect _ _ _ _ _).mp made

end IpLayerTop
