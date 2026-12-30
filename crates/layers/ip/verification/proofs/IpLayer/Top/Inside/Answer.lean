import IpLayer.Effect.Initialization4
import IpLayer.Effect.PayloadMax6
import IpLayer.Lemmas.Host.Arguments6
import IpLayer.Top.HeaderHop4
import IpLayer.Top.Inside.HeaderSource

/-! # What `Host::header_local` answers

A send that is not refused for its arguments asks what the host allows, and its length decides the answer. Its source is an
address of the host itself, but for an initializing host's broadcast. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : fictionet_interface_datagrams.IpSend U32 Unit} {view : IpAdmissionView}

/-- The host sends `rq` from `source` to `destination`: from `0.0.0.0` to every host in address initialization, else from an address
it holds or takes in. -/
def SendsFrom4 (view : IpAdmissionView) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (source destination : U32) : Prop :=
  source = 0#u32 ∧ rq.initializing = true ∧ rq.protocol = UDP ∧ destination = core.num.U32.MAX ∨
    source.val / 2 ^ 24 ≠ 0 ∧ view.sends4 source = true

/-- **`header_local` of an IPv4 send** that it does not refuse for its arguments. -/
theorem IpAdmissionReads.header_local4 (reads : IpAdmissionReads mem host view) {da : Std.Array U8 4#usize}
    (destination : rq.destination = .V4 da) {answer} (run : Host.header_local mem host rq = ok answer)
    (legal : answer ≠ .Never .Arguments) :
    let dst := core.num.U32.from_be_bytes da
    ∃ sa most, rq.source = .V4 sa ∧ rq.hop_limit.getD host.config.hop_limit ≠ 0#u8 ∧
      SendsFrom4 view rq (core.num.U32.from_be_bytes sa) dst ∧
      (Host.takes_local mem host rq.source = ok true ∨ dst = core.num.U32.MAX) ∧
      dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧
      Host.payload_max4 mem host dst = ok most ∧ SizedAnswer rq most answer := by
  have tail (tail : Inside4 mem host rq (core.num.U32.from_be_bytes da) answer) :
      (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0 ∧ (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127 ∧
        ∃ most, Host.payload_max4 mem host (core.num.U32.from_be_bytes da) = ok most ∧ SizedAnswer rq most answer := by
    cases tail with
    | badDestination => exact absurd rfl legal
    | routed first notZero notLoopback header =>
      obtain ⟨most, limit, made⟩ := header4_run mem header
      rw [← top_octet4 first]
      exact ⟨fun h => notZero (UScalar.eq_of_val_eq h), fun h => notLoopback (UScalar.eq_of_val_eq h), most, limit,
        header_to_sized made⟩
  cases (header_local_effect ..).mp run with
  | unspecified aim source nonzero _ _ asked route =>
    cases fictionet_core.addresses.Address.V4.inj (aim.symm.trans destination)
    obtain ⟨above, below, most, limit, sized⟩ := tail route
    rw [initialization4_eq] at asked
    have asked := Library.ok_inj asked
    simp only [initializing4, Bool.and_eq_true, decide_eq_true_eq] at asked
    obtain ⟨⟨⟨booting, protocol⟩, zero⟩, all⟩ := asked
    exact ⟨_, most, source, nonzero, .inl ⟨zero, booting, protocol, all⟩, .inr all, above, below, limit, sized⟩
  | held aim source nonzero shifted assigned own route =>
    cases fictionet_core.addresses.Address.V4.inj (aim.symm.trans destination)
    obtain ⟨above, below, most, limit, sized⟩ := tail route
    refine ⟨_, most, source, nonzero,
      .inr ⟨fun h => assigned (UScalar.eq_of_val_eq ((top_octet4 shifted).trans h)), ?_⟩, .inl own, above, below, limit, sized⟩
    rw [source] at own
    unfold IpAdmissionView.sends4
    rcases reads.takes_local4 own with holds | ⟨ours, narrow⟩
    · rw [Library.ok_inj ((reads.holds4_run _).symm.trans holds), Bool.true_or]
    · rw [Library.ok_inj ((reads.takes4_run _).symm.trans ours), Library.ok_inj ((reads.broadcast4_run _).symm.trans narrow)]
      exact Bool.or_true _
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | v6 aim | v6Refused aim => cases destination.symm.trans aim
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact absurd rfl legal

/-- **`header_local` of an IPv6 send** that it neither refuses for its arguments nor has wait. -/
theorem IpAdmissionReads.header_local6 (reads : IpAdmissionReads mem host view) {entries : Slice Pmtu6}
    (learned : IpLayerPmtu.Pmtu6View mem host entries) {da : Std.Array U8 16#usize}
    (destination : rq.destination = .V6 da) {answer} (run : Host.header_local mem host rq = ok answer)
    (legal : answer ≠ .Never .Arguments) (now : answer ≠ .Later) :
    ∃ sa most, Arguments6 host.config.loopback rq sa da ∧
      SendsFrom6 view rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da) ∧
      Host.takes_local mem host rq.source = ok true ∧
      Host.payload_max6 mem host (core.num.U128.from_be_bytes da) = ok most ∧ SizedAnswer rq most answer := by
  have passed {hop found} (check : Host.check_send6 mem host rq (core.num.U128.from_be_bytes da) false = ok (.Ok hop))
      (own : Host.takes_local mem host rq.source = ok true)
      (fits : Host.finish_hop6 mem host rq (core.num.U128.from_be_bytes da) (some rq.destination) = ok found)
      (sized : ∀ most, Host.payload_max6 mem host (core.num.U128.from_be_bytes da) = ok most →
        (if (some rq.destination).isSome ∧ rq.payload > most then .Err (.Never (.TooLarge most)) else .Ok (some rq.destination)) =
          found → SizedAnswer rq most answer) :
      ∃ sa most, Arguments6 host.config.loopback rq sa da ∧
        SendsFrom6 view rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da) ∧
        Host.takes_local mem host rq.source = ok true ∧
        Host.payload_max6 mem host (core.num.U128.from_be_bytes da) = ok most ∧ SizedAnswer rq most answer := by
    obtain ⟨sa, args, from_⟩ := reads.check6_arguments destination check
    rw [finish_hop6_eq] at fits
    obtain ⟨most, limit, fits⟩ := Library.bind_ok_inv fits
    exact ⟨sa, most, args, from_, own, limit, sized most limit (Library.ok_inj fits)⟩
  cases (header_local_effect ..).mp run with
  | unspecified aim | held aim | anyIp aim => cases destination.symm.trans aim
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact absurd rfl legal
  | v6 aim found made =>
    cases fictionet_core.addresses.Address.V6.inj (destination.symm.trans aim)
    cases found with
    | passed check own fits =>
      refine passed check own fits fun most limit fits => ?_
      split at fits
      · cases fits
      next within =>
        cases fits
        obtain ⟨_, again, value⟩ := IpLayerPmtu.payload_max6_native _ _ entries learned (core.num.U128.from_be_bytes da)
        cases Library.ok_inj (again.symm.trans limit)
        have less : most.val ≤ host.payload_max.2.val := by rw [value]; split <;> omega
        have fits : rq.payload.val ≤ most.val := Nat.le_of_not_lt fun over => within ⟨rfl, over⟩
        exact (header_to_sized made).imp (·.imp_right fun _ => fits) fun ⟨_, over⟩ => by omega
  | v6Refused aim found =>
    cases fictionet_core.addresses.Address.V6.inj (destination.symm.trans aim)
    cases found with
    | refused check => exact (check_send6_refuses check).elim (absurd · legal) (absurd · now)
    | foreign => exact absurd rfl legal
    | passed check own fits =>
      refine passed check own fits fun most limit fits => ?_
      split at fits
      next over => cases fits; exact .inr ⟨rfl, over.2⟩
      · cases fits

#print axioms IpAdmissionReads.header_local4
#print axioms IpAdmissionReads.header_local6

end IpLayerTop
