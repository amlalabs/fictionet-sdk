import IpLayer.Lemmas.RefusedCall
import IpLayer.Top.HeaderArguments4
import IpLayer.Top.HeaderReady
import IpLayer.Top.Settings.CallsAt
import IpLayer.Top.Settings.TakenFrom

/-! # The next hop that IP gives a datagram of a transport -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s prepared : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState} {request : IpSend U32 fictionet_interface_datagrams.Leading} {head : layer.Header (Frame U32)}

/-- **The next hop in the header that IP gives for an IPv4 datagram** is the one first hop that the rules allow it. -/
theorem CallsAt.next_hop4 (here : CallsAt mem c₀ limits h k s st) {destination : Std.Array U8 4#usize}
    (to_ : request.destination = .V4 destination)
    (header : (ipCompletionNativeLayer mem).LayerInst.header s request = ok (.Now head, prepared)) :
    ∃ at_ : U64, at_.val = st.q.aged ∧ ∀ payload hop,
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) (st.takenFrom c₀ at_ request)) st.tried4 st.tried6 st.q.paths
        at_.val (sendKey (sendOf request payload)) hop ↔ hop = addrOf head.requested.next_hop := by
  have at_ := here.at_
  obtain ⟨view, reads⟩ := IpReads.exists at_.inv.memLaws s
  obtain ⟨source, args, from_, next, is, goes⟩ := at_.inv.header_arguments4 reads to_ (header_ready.mp header).1 nofun
  refine ⟨s.host.now, here.aged.symm, fun payload hop => ?_⟩
  have first := (at_.sends_at4 reads args from_).first payload hop
  have key : sendKey (sendOf request payload) = ⟨false, natBytes 4 (core.num.U32.from_be_bytes source).val,
      natBytes 4 (core.num.U32.from_be_bytes destination).val, request.tos.val⟩ := by
    simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, args.source, to_, RfcFormIpReading.ipAddrOf,
      IpLayerSend.ipWire_eq_wire, ← u32_from_be_bytes_wire]
  rw [key, is] at first
  rw [key, at_.takenFrom4 reads args.source to_, at_.routes4, ← (at_.inv.reads4 reads).2.2, goes, (addrOf_v4 next).2]
  refine (orderedFirstHop4_iff at_.inv.paths.failed (by rw [addr4_natBytes]; exact selectRoute4_ordered ..)).trans
    (first.trans ?_)
  simp

end IpLayerTop
