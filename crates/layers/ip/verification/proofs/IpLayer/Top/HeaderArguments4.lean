import IpLayer.Top.Arguments4
import IpLayer.Top.HeaderHop4

/-! # IP answers an IPv4 send with arguments it allows by the next hop of its reading -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
  {g6 : List U128} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {view : IpHostView}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {sa da : Std.Array U8 4#usize}

/-- **`header_for` of an IPv4 send** that it does not refuse for its arguments: the next hop decides the answer. -/
theorem RoutedInv.header_arguments4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    (to_ : rq.destination = .V4 da) {answer} (run : Host.header_for mem ip.host rq = ok answer)
    (legal : answer ≠ .Never .Arguments) :
    ∃ sa, Arguments4 c.hop_limit rq sa da ∧
      SendsFrom4 view.toIpAdmissionView rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) ∧
      AnswersHop4 (view.nextHop4 ip.host.now (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) rq.tos) answer := by
  have admission := inv.admission_reads reads
  obtain ⟨defined, outside⟩ := header_away to_ run legal
  have args {sa} (source : rq.source = .V4 sa) (lives : IpEffect.ttl4 ip.host rq ≠ 0#u8) : Arguments4 c.hop_limit rq sa da :=
    ⟨source, to_, by rwa [IpEffect.ttl4, inv.cfgEq] at lives, defined, outside⟩
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact absurd rfl legal
  | v6 there | v6Refused there => cases to_.symm.trans there
  | unspecified there source lives top zero asked route =>
    cases to_.symm.trans there
    have asked := Library.ok_inj ((IpEffect.initialization4_eq _ _ _).symm.trans asked)
    simp only [IpEffect.initializing4, Bool.and_eq_true, decide_eq_true_eq] at asked
    obtain ⟨⟨⟨booting, protocol⟩, from_⟩, all⟩ := asked
    refine ⟨_, args source lives, .inl ⟨from_, booting, protocol, all⟩, ?_⟩
    cases route with
    | badDestination => exact absurd rfl legal
    | routed _ _ _ found address header =>
      cases found with
      | lookup _ route =>
        rw [Library.ok_inj ((admission.next_hop4_run _ _ _ _).symm.trans route)]
        exact header4_answers address header
      | cached assigned => exact absurd zero assigned
  | held there source lives top assigned own route =>
    cases to_.symm.trans there
    have own := Library.ok_inj ((admission.holds4_run _).symm.trans own)
    refine ⟨_, args source lives, .inr ⟨fun h => assigned (UScalar.eq_of_val_eq ((top_octet4 top).trans h)), ?_⟩,
      inv.header_hop4 reads source to_ run own ?_ ⟨defined, outside⟩⟩
    · rw [IpAdmissionView.sends4, own, Bool.true_or]
    · intro zero; rw [IpEffect.ttl4, zero] at lives; exact lives rfl
  | anyIp there source lives top assigned _ ours header =>
    cases to_.symm.trans there
    have takes := Library.ok_inj ((admission.takes4_run _).symm.trans ours)
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp header with
    | refused | broadcast => exact absurd rfl legal
    | routed _ _ _ route address made narrow =>
      have narrow := Library.ok_inj ((admission.broadcast4_run _).symm.trans narrow)
      refine ⟨_, args source lives, .inr ⟨fun h => assigned (UScalar.eq_of_val_eq ((top_octet4 top).trans h)), ?_⟩, ?_⟩
      · rw [IpAdmissionView.sends4, takes, narrow]; exact Bool.or_true _
      · rw [Library.ok_inj ((admission.next_hop4_run _ _ _ _).symm.trans route)]
        exact header4_answers address made

end IpLayerTop
