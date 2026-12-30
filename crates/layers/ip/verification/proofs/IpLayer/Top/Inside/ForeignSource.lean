import IpLayer.Top.Inside.Answered
import IpLayer.Top.Inside.HeaderSource
import IpLayer.Top.Inside.Itself
import IpLayer.Top.Routed.InsideRefused

/-! # A source that is no address of the host

No send from such a source gets a header inside the host (`foreign_no_header`). A send that waits there has one: its source is
still tested (`IpAdmissionReads.later_source`). So has a segment of TCP to an address of the host that IP refuses for its
addresses (`RoutedAt.refused_source`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpEffect IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : fictionet_interface_datagrams.IpSend U32 Unit}

/-- An IPv6 address that the host neither holds nor takes in by its any-IP rule is foreign. -/
private theorem IpAdmissionReads.foreign6 {view : IpAdmissionView} (reads : IpAdmissionReads mem host view)
    {a : Std.Array U8 16#usize} (holds : Host.holds6 mem host (core.num.U128.from_be_bytes a) = ok false)
    (takes : v6.Host.any_ip_ours6 mem host (core.num.U128.from_be_bytes a) = ok false) :
    Host.takes_local mem host (.V6 a) = ok false := by
  rw [reads.takes_local_run, IpAdmissionView.takesLocal, Library.ok_inj ((reads.holds6_run _).symm.trans holds),
    Library.ok_inj ((reads.takes6_run _).symm.trans takes), Bool.and_false, Bool.or_false]

/-- The source of a send that waits inside the host is no address of the host. -/
theorem IpAdmissionReads.later_source {view : IpAdmissionView} (reads : IpAdmissionReads mem host view)
    (waits : Host.header_local mem host rq = ok .Later) : Host.takes_local mem host rq.source = ok false := by
  cases (header_local_effect ..).mp waits with
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ made =>
      obtain ⟨_, _, made⟩ := header4_run mem made
      cases (header_to_effect _ _ _ _ _).mp made
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | v6 _ _ made => cases (header_to_effect _ _ _ _ _).mp made
  | v6Refused _ found =>
    cases found with
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, _, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits
    | refused check =>
      cases (check_send6_effect ..).mp check with
      | checked source _ _ _ _ _ _ pick =>
        cases pick with
        | sender _ _ sender =>
          cases sender with
          | later holds takes _ => exact source ▸ reads.foreign6 holds takes

/-- **No send from a foreign source gets a header inside the host.** Only an initializing host's datagram of UDP has none. -/
theorem foreign_no_header (foreign : Host.takes_local mem host rq.source = ok false) (other : rq.protocol ≠ UDP)
    {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)} :
    Host.header_local mem host rq ≠ ok (.Now head) := by
  intro run
  cases (header_local_effect ..).mp run with
  | unspecified _ _ _ _ _ asked =>
    rw [initialization4_eq] at asked
    simp [initializing4, other] at asked
  | held _ _ _ _ _ own => cases Library.ok_inj (foreign.symm.trans own)
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | v6 _ found => cases found with | passed _ own => cases Library.ok_inj (foreign.symm.trans own)
  | v6Refused _ found =>
    cases found with
    | refused check => rcases check_send6_refuses check with no | no <;> cases no
    | passed _ own => cases Library.ok_inj (foreign.symm.trans own)

variable {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

private theorem top_octet6 {address top : U128} (read : address >>> 120#i32 = ok top) : top.val = address.val / 2 ^ 120 := by
  obtain ⟨_, run, value⟩ := Library.ok_of_spec (show address >>> 120#i32 ⦃ r => r.val = address.val / 2 ^ 120 ⦄ by
    step as ⟨r, is, _⟩; rw [is, Nat.shiftRight_eq_div_pow])
  cases Library.ok_inj (run.symm.trans read)
  exact value

/-- **IP refuses a segment to an address of the host for its addresses** only when its source is foreign. -/
theorem RoutedAt.refused_source (at_ : RoutedAt mem c₀ h s st) (self : st.ToSelf c₀ s.host.now.val (addrOf rq.destination))
    (family : (∃ a, rq.source = .V4 a) ↔ ∃ a, rq.destination = .V4 a) (lives : rq.hop_limit ≠ some 0#u8)
    (plain : ¬ extensionProtocol6 rq.protocol) (refused : Host.header_local mem s.host rq = ok (.Never .Arguments)) :
    Host.takes_local mem s.host rq.source = ok false := by
  obtain ⟨own, ran, same⟩ := at_.takes_itself rq.source
  cases own with
  | false => exact ran
  | true =>
  exfalso
  have from_ := same.mp rfl
  have whole4 {a : Std.Array U8 4#usize} (is : st.ToSelf c₀ s.host.now.val (addrOf (.V4 a))) :
      (core.num.U32.from_be_bytes a).val / 2 ^ 24 ≠ 0 ∧ (core.num.U32.from_be_bytes a).val / 2 ^ 24 ≠ 127 :=
    at_.self_defined4 (by rw [u32_from_be_bytes_wire]; exact is)
  have whole6 {a : Std.Array U8 16#usize} (is : st.ToSelf c₀ s.host.now.val (addrOf (.V6 a))) :
      unicastSource6 (core.num.U128.from_be_bytes a) = true :=
    at_.self_host6 (by rw [u128_from_be_bytes_wire]; exact is)
  have made {answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
      (header : (∃ header, answer = .Now header) ∨ ∃ most, answer = .Never (.TooLarge most)) : answer ≠ .Never .Arguments := by
    rintro rfl; rcases header with ⟨_, no⟩ | ⟨_, no⟩ <;> cases no
  cases (header_local_effect ..).mp refused with
  | mixed to_ source => obtain ⟨_, is⟩ := family.mpr ⟨_, to_⟩; cases source.symm.trans is
  | zeroTtl _ _ zero =>
    have positive := at_.inv.cfgOk.hop_limit_pos
    rw [← at_.inv.cfgEq] at positive
    unfold ttl4 at zero
    cases limit : rq.hop_limit with
    | some => rw [limit] at zero lives; exact lives (congrArg some zero)
    | none => rw [limit] at zero; rw [show s.host.config.hop_limit = 0#u8 from zero] at positive; exact absurd positive (by decide)
  | unspecifiedRefused _ source _ top zero =>
    rw [source] at from_
    exact (whole4 from_).1 ((top_octet4 top).symm.trans (congrArg UScalar.val zero))
  | unowned _ _ _ _ _ foreign => cases Library.ok_inj (ran.symm.trans foreign)
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | unspecified to_ _ _ _ _ _ route | held to_ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ header => exact made (header4_hop header) rfl
    | badDestination top bad =>
      rw [to_] at self
      exact bad.elim (fun zero => (whole4 self).1 ((top_octet4 top).symm.trans (congrArg UScalar.val zero)))
        fun loop => (whole4 self).2 ((top_octet4 top).symm.trans (congrArg UScalar.val loop))
  | v6 _ found header =>
    cases found with
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, -, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits
      exact made (header_to_hop header) rfl
  | v6Refused to_ found =>
    rw [to_] at self
    have good := whole6 self
    simp only [unicastSource6, Bool.and_eq_true, bne_iff_ne] at good
    cases found with
    | foreign _ foreign => cases Library.ok_inj (ran.symm.trans foreign)
    | passed _ _ fits =>
      rw [finish_hop6_eq] at fits
      obtain ⟨_, -, fits⟩ := Library.bind_ok_inv fits
      split at fits <;> cases Library.ok_inj fits
    | refused check =>
      cases (check_send6_effect ..).mp check with
      | v4Source source => obtain ⟨_, is⟩ := family.mp ⟨_, source⟩; cases to_.symm.trans is
      | extension _ named => exact plain named
      | badDestination _ _ _ top bad =>
        have group : _ ≠ 255#u128 := fun is => good.2 ((top_octet6 top).symm.trans (congrArg UScalar.val is))
        have zero : core.num.U128.from_be_bytes _ ≠ 0#u128 := fun is => good.1.1 (congrArg UScalar.val is)
        have loop : core.num.U128.from_be_bytes _ ≠ 1#u128 := fun is => good.1.2 (congrArg UScalar.val is)
        simp [destinationRefused6, group, zero, loop] at bad
      | badSource source _ _ _ _ top bad =>
        rw [source] at from_
        have good := whole6 from_
        simp only [unicastSource6, Bool.and_eq_true, bne_iff_ne] at good
        have group : _ ≠ 255#u128 := fun is => good.2 ((top_octet6 top).symm.trans (congrArg UScalar.val is))
        have loop : core.num.U128.from_be_bytes _ ≠ 1#u128 := fun is => good.1.2 (congrArg UScalar.val is)
        simp [sourceRefused6, group, loop] at bad
      | checked source _ _ _ _ _ _ pick =>
        cases pick with
        | unspecifiedRefused zero =>
          rw [source] at from_
          have good := whole6 from_
          simp only [unicastSource6, Bool.and_eq_true, bne_iff_ne] at good
          exact good.1.1 (congrArg UScalar.val zero)
        | sender _ _ sender =>
          cases sender with
          | later holds takes _ =>
            rw [source] at ran
            cases Library.ok_inj (ran.symm.trans (at_.inv.reads.foreign6 holds takes))

#print axioms IpAdmissionReads.later_source
#print axioms foreign_no_header
#print axioms RoutedAt.refused_source

end IpLayerTop
