import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Top.NotOwnAnswer6

/-! # What IP answers for a source it does not send from

IPv4 refuses it. IPv6 answers `Later` for an address whose duplicate test still runs, and
refuses any other. The unspecified address is refused in both, outside address acquisition. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IP sends nothing from `source` now: it is unspecified, or neither held nor taken in
under `any_ip`. The IPv6 route cache gives no next hop for it. -/
def IpNotSource (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    fictionet_core.addresses.Address → Prop
  | .V4 s => core.num.U32.from_be_bytes s = 0#u32 ∨
      Host.holds4 mem host (core.num.U32.from_be_bytes s) = ok false ∧
        v4.Host.any_ip_ours4 mem host (core.num.U32.from_be_bytes s) = ok false
  | .V6 s => core.num.U128.from_be_bytes s = 0#u128 ∨
      Host.holds6 mem host (core.num.U128.from_be_bytes s) = ok false ∧
        v6.Host.any_ip_ours6 mem host (core.num.U128.from_be_bytes s) = ok false ∧
        ∀ d, IpEffect.cachedHop6 host (core.num.U128.from_be_bytes s) d = none

private theorem top_of_zero : (0#u32 >>> 24#i32) = ok 0#u32 := rfl

/-- The IPv6 route of such a source: refused, or no answer yet. -/
private theorem route6_not_source {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {send : fictionet_interface_datagrams.IpSend U32 Unit} {d : U128}
    {r : core.result.Result (Option fictionet_core.addresses.Address) (fictionet_core.layer.Sending
      (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)}
    (ran : Host.route6_for mem host send d = ok r) (none_ : IpNotSource mem host send.source)
    (plain : send.initializing = false) :
    r = .Err (.Never .Arguments) ∨
      r = .Err .Later ∧ ∃ s, send.source = .V6 s ∧ core.num.U128.from_be_bytes s ≠ 0#u128 := by
  cases IpEffect.route6_for_to_run mem ran with
  | v4Source | extension | badDestination | badSource => exact .inl rfl
  | @checked s _ _ _ _ source _ _ _ _ _ _ pick =>
    rw [source] at none_
    cases pick with
    | unspecifiedRefused => exact .inl rfl
    | unspecified _ initialization =>
      unfold initialization6 at initialization
      obtain ⟨_, _, initialization⟩ := Library.bind_ok_inv initialization
      obtain ⟨_, _, initialization⟩ := Library.bind_ok_inv initialization
      simp [plain] at initialization
    | cached assigned cache =>
      rcases none_ with zero | ⟨_, _, empty⟩
      · exact absurd zero assigned
      · rw [empty] at cache; cases cache
    | lookup assigned _ lookup =>
      rcases none_ with zero | ⟨off, off', _⟩
      · exact absurd zero assigned
      cases lookup with
      | held holds => cases Library.ok_inj (holds.symm.trans off)
      | anyIp _ ours => cases Library.ok_inj (ours.symm.trans off')
      | later _ _ turned =>
        obtain rfl : IpLayerTop.notOwnAnswer6 host.six (core.num.U128.from_be_bytes s) = _ := turned
        rcases IpLayerTop.notOwnAnswer6_cases host.six (core.num.U128.from_be_bytes s) with ⟨answer, _⟩ | answer <;>
          rw [answer]
        · exact .inr ⟨rfl, s, source, assigned⟩
        · exact .inl rfl

/-- A transport's SEND from such a source never gets a header. -/
theorem ipHeaderFor_not_source {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {send : fictionet_interface_datagrams.IpSend U32 Unit}
    {r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal}
    (ran : Host.header_for mem host send = ok r) (none_ : IpNotSource mem host send.source)
    (plain : send.initializing = false) :
    r = .Never .Arguments ∨
      r = .Later ∧ ∃ s d, send.source = .V6 s ∧ send.destination = .V6 d ∧ core.num.U128.from_be_bytes s ≠ 0#u128 := by
  have run := IpEffect.header_for_to_run mem ran
  cases run with
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact .inl rfl
  | unspecified _ _ _ _ _ initialization =>
    unfold initialization4 at initialization
    simp [plain] at initialization
  | @held d s top _ _ source _ sourceTop assigned holds =>
    rw [source] at none_
    rcases none_ with zero | ⟨off, _⟩
    · rw [zero] at sourceTop
      exact absurd (Library.ok_inj (sourceTop.symm.trans top_of_zero)) assigned
    · cases Library.ok_inj (holds.symm.trans off)
  | @anyIp d s top _ _ source _ sourceTop assigned _ ours =>
    rw [source] at none_
    rcases none_ with zero | ⟨_, off⟩
    · rw [zero] at sourceTop
      exact absurd (Library.ok_inj (sourceTop.symm.trans top_of_zero)) assigned
    · cases Library.ok_inj (ours.symm.trans off)
  | v6 _ found =>
    cases IpEffect.hop6_for_to_run mem found with
    | noHop route | fits route => rcases route6_not_source route none_ plain with h | ⟨h, _⟩ <;> cases h
  | @v6Refused d r destination found =>
    cases IpEffect.hop6_for_to_run mem found with
    | refused route =>
      rcases route6_not_source route none_ plain with h | ⟨h, s, source, named⟩ <;> cases h
      · exact .inl rfl
      · exact .inr ⟨rfl, s, d, source, destination, named⟩
    | tooLarge route => rcases route6_not_source route none_ plain with h | ⟨h, _⟩ <;> cases h

end StackGlue.Poll
