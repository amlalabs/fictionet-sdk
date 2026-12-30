import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Route6For
import IpLayer.Top.NotOwnAnswer6
import IpLayer.Top.Admission.Takes
import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static

/-! The source rule of a transport's SEND with `any_ip` on or off: IP makes a header from an
address the host holds and from one it takes in, and from no other; never from a broadcast
address of the host's networks. The IPv4 next hop is `nextHop4`, as for the owed messages. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The IPv4 header of a SEND from an assigned source (its first octet is not 0), with a
TTL that is not 0: from an address the host holds, by the ordinary rule; from one it only
takes in, by the rule of `header_any_ip4`; from any other, and from a broadcast address of
the host's networks, refused. -/
theorem _root_.IpLayerTop.IpAdmissionReads.header4_source {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) {send : fictionet_interface_datagrams.IpSend U32 Unit}
    {s d : Std.Array U8 4#usize} {answer : _}
    (destination : send.destination = .V4 d) (source : send.source = .V4 s)
    (ttl : IpEffect.ttl4 host send ≠ 0#u8) (assigned : (core.num.U32.from_be_bytes s).val / 2 ^ 24 ≠ 0)
    (run : Host.header_for mem host send = ok answer) :
    (view.holds4 (core.num.U32.from_be_bytes s) = true ∧ ∃ top,
        IpEffect.Route4 mem host send top (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) answer) ∨
    (view.holds4 (core.num.U32.from_be_bytes s) = false ∧ view.sends4 (core.num.U32.from_be_bytes s) = true ∧
        IpEffect.HeaderAnyIp4Run mem host send (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) answer) ∨
    (view.sends4 (core.num.U32.from_be_bytes s) = false ∧ answer = .Never .Arguments) := by
  have sourceTop {top : U32} (shift : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) : top ≠ 0#u32 := by
    rintro rfl
    obtain ⟨_, run', value, _⟩ := ok_of_spec
      (U32.ShiftRight_IScalar_spec (core.num.U32.from_be_bytes s) 24#i32 (by decide) (by decide))
    obtain rfl := Library.ok_inj (shift.symm.trans run')
    exact assigned (by simpa [Nat.shiftRight_eq_div_pow] using value.symm)
  have same {a b : Std.Array U8 4#usize}
      (h : fictionet_core.addresses.Address.V4 a = .V4 b) : a = b := by cases h; rfl
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed _ other => rw [source] at other; cases other
  | zeroTtl _ _ zero => exact absurd zero ttl
  | unspecifiedRefused _ source' _ shift zero _ | unspecified _ source' _ shift zero _ _ =>
    obtain rfl := same (source.symm.trans source')
    exact absurd zero (sourceTop shift)
  | held destination' source' _ _ _ holds route =>
    obtain rfl := same (source.symm.trans source')
    obtain rfl := same (destination.symm.trans destination')
    exact .inl ⟨Library.ok_inj ((reads.holds4_run _).symm.trans holds), _, route⟩
  | anyIp destination' source' _ _ _ holds ours header =>
    obtain rfl := same (source.symm.trans source')
    obtain rfl := same (destination.symm.trans destination')
    have held := Library.ok_inj ((reads.holds4_run _).symm.trans holds)
    have taken := Library.ok_inj ((reads.takes4_run _).symm.trans ours)
    have wideRun := reads.broadcast4_run (core.num.U32.from_be_bytes s)
    generalize wideIs : bcast4 view.addresses4 (core.num.U32.from_be_bytes s) = wide at wideRun
    have run' := (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp header
    cases wide with
    | false =>
      exact .inr (.inl ⟨held, by rw [IpAdmissionView.sends4, taken, wideIs]; simp, run'⟩)
    | true =>
      refine .inr (.inr ⟨by rw [IpAdmissionView.sends4, held, wideIs]; simp, ?_⟩)
      cases run' with
      | refused => rfl
      | broadcast => rfl
      | routed _ _ _ _ _ _ narrow => rw [wideRun] at narrow; cases Library.ok_inj narrow
  | unowned _ source' _ _ _ holds ours =>
    obtain rfl := same (source.symm.trans source')
    refine .inr (.inr ⟨?_, rfl⟩)
    rw [IpAdmissionView.sends4, Library.ok_inj ((reads.holds4_run _).symm.trans holds),
      Library.ok_inj ((reads.takes4_run _).symm.trans ours)]
    rfl
  | v6 other => rw [destination] at other; cases other
  | v6Refused other => rw [destination] at other; cases other

/-- The IPv6 route of a SEND from a source that is not `::`: the host's next hop from an
address it holds or takes in; from any other it waits while the link tests that address,
and is refused when it does not. -/
theorem _root_.IpLayerTop.IpAdmissionReads.lookup6_source {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) {source destination : U128}
    {answer : core.result.Result (Option fictionet_core.addresses.Address)
      (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)}
    (found : IpEffect.Lookup6 mem host source destination answer) :
    (view.sends6 source = true ∧ ∃ hop, Host.next_hop6 mem host destination = ok hop ∧ answer = .Ok hop) ∨
    (view.sends6 source = false ∧ answer = .Err (notOwnAnswer6 host.six source)) := by
  cases found with
  | held holds route =>
    have held := Library.ok_inj ((reads.holds6_run source).symm.trans holds)
    exact .inl ⟨by rw [IpAdmissionView.sends6_eq, held, Bool.true_or], _, route, rfl⟩
  | anyIp holds ours route =>
    have taken := Library.ok_inj ((reads.takes6_run source).symm.trans ours)
    exact .inl ⟨by rw [IpAdmissionView.sends6_eq, taken, Bool.or_true], _, route, rfl⟩
  | later holds ours turned =>
    have held := Library.ok_inj ((reads.holds6_run source).symm.trans holds)
    have taken := Library.ok_inj ((reads.takes6_run source).symm.trans ours)
    exact .inr ⟨by rw [IpAdmissionView.sends6_eq, held, taken]; rfl, congrArg _ turned.symm⟩

#print axioms IpAdmissionReads.header4_source
#print axioms IpAdmissionReads.lookup6_source

end StackGlue.Poll
