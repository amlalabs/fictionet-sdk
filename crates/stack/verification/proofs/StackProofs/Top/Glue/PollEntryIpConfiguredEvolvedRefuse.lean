import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollNativeOwedHop6
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Top.LaterClock
import IpLayer.Effect.V4.DeliverIcmp
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import StackProofs.Top.Glue.RedirectLowGateway
import IpLayer.Top.Routed.StaticHop4
import IpLayer.Lemmas.Queue.Pop
import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Echo.V4Echo
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import IpLayer.Top.Rfc.IpRefusedV6
import IpLayer.Top.Rfc.HeldThenV6Entries

/-! Unified closing, `refused` (IPv4), and `HeldThen` (IPv4 and IPv6)
lemmas directly on `IpEvolvedRel` against `ipEvolvedRfc` and
`RfcFormIpReading.ipReading`, unconditional across arbitrary live static routes
`r4`/`r6` and retained legacy IPv4 reassemblies / owed frames. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedHeldRefuse

variable {im : IpMemory}

abbrev IpTakesEvolved (im : IpMemory) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (StackEffect.Tx.ipMem im)

theorem ip_refused_version_ev (pkt : Slice U8) (hne : 0 < pkt.length) :
    ∃ b0 ver, core.slice.Slice.is_empty pkt = ok false ∧
      Slice.index_usize pkt 0#usize = ok b0 ∧
      (b0 >>> 4#i32) = ok ver ∧
      ver.val = byteAt (wire pkt.val) 0 / 16 := by
  obtain ⟨b0, hb0, hb0v⟩ := slice_idx_ok pkt 0#usize 0 rfl hne
  obtain ⟨ver, hver, hverv⟩ := ok_of_spec (show (b0 >>> 4#i32) ⦃ v => v.val = b0.val / 16 ⦄ by
    step as ⟨v, hv, _⟩; rw [hv, Nat.shiftRight_eq_div_pow])
  have hempty : core.slice.Slice.is_empty pkt = ok false := by
    have hspec := core.slice.Slice.is_empty_spec pkt
    obtain ⟨b, hb, hbiff⟩ := ok_of_spec hspec
    have hbf : b = false := by
      cases b with | false => rfl | true => exfalso; have := hbiff.mp rfl; omega
    rw [hb, hbf]
  refine ⟨b0, ver, hempty, hb0, hver, ?_⟩
  rw [hverv]; unfold byteAt wire
  have h0 : 0 < pkt.val.length := by simpa [Slice.length] using hne
  simp [List.getElem?_eq_getElem h0, hb0v]

theorem ipWire_eq_ev (bs : List U8) : RfcFormIpReading.ipWire bs = wire bs := rfl
theorem ipCastOf_eq_ev (lc : fictionet_interface_packets.LinkCast) :
    RfcFormIpReading.ipCastOf lc = castOf lc := by cases lc <;> rfl

theorem ip_refused_step_ev
    (s : StackDriven.IpState im) (now eff : U64)
    (h_tick h' : Host im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) im.Reassembly im.Messages im.MessageBytes
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused) (b0 ver : U8)
    (href : refusal_of why = ok (some (d, which)))
    (htick : Host.tick (StackEffect.Tx.ipMem im) s.host now = ok (eff, h_tick))
    (hempty : core.slice.Slice.is_empty d.packet = ok false)
    (hb0 : Slice.index_usize d.packet 0#usize = ok b0)
    (hver : (b0 >>> 4#i32) = ok ver)
    (hcall : (if ver = 6#u8 then v6.refused (StackEffect.Tx.ipMem im) h_tick eff d.link d.packet which
              else v4.refused (StackEffect.Tx.ipMem im) h_tick eff d.link false d.packet which) = ok h') :
    (IpTakesEvolved im).refused s now why = ok { s with host := h' } := by
  have hspec : (IpTakesEvolved im).refused s now why ⦃ res => res = { s with host := h' } ⦄ := by
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      (StackEffect.Tx.ipMem im) s now why ⦃ res => res = { s with host := h' } ⦄
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    have hr : refusal_of why ⦃ o => o = some (d, which) ⦄ := by rw [href]; simp
    have ht : Host.tick (StackEffect.Tx.ipMem im) s.host now ⦃ p => p = (eff, h_tick) ⦄ := by rw [htick]; simp
    have he : core.slice.Slice.is_empty d.packet ⦃ b => b = false ⦄ := by rw [hempty]; simp
    have hb : Slice.index_usize d.packet 0#usize ⦃ x => x = b0 ⦄ := by rw [hb0]; simp
    have hv : (b0 >>> 4#i32) ⦃ v => v = ver ⦄ := by rw [hver]; simp
    step with hr as ⟨o, ho⟩; subst ho
    step with ht as ⟨now1, h1, h1e, h2e⟩; subst h1e; subst h2e
    step with he as ⟨b, hb_eq⟩; subst hb_eq
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with hb as ⟨i, hi_eq⟩; subst hi_eq
    step with hv as ⟨v, hv_eq⟩; subst hv_eq
    split_ifs at hcall ⊢
    · have hc : v6.refused (StackEffect.Tx.ipMem im) h1 now1 d.link d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
    · have hc : v4.refused (StackEffect.Tx.ipMem im) h1 now1 d.link false d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
  obtain ⟨res, hres, rfl⟩ := ok_of_spec hspec
  exact hres

end EvolvedHeldRefuse

end StackGlue.Poll
