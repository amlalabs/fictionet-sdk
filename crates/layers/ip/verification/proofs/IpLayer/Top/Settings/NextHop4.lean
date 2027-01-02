import IpLayer.Lemmas.RefusedCall
import IpLayer.Top.Admission.OwedHop4
import IpLayer.Top.HeaderArguments4
import IpLayer.Top.HeaderReady
import IpLayer.Top.Runs.LegalHops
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

/-- The path of a request between IPv4 addresses. -/
private theorem sendKey4 {source destination : Std.Array U8 4#usize} {payload : List UInt8} (from_ : request.source = .V4 source)
    (to_ : request.destination = .V4 destination) :
    sendKey (sendOf request payload) =
      PathKey.v4 (core.num.U32.from_be_bytes source).val (core.num.U32.from_be_bytes destination).val request.tos.val := by
  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, from_, to_, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire,
    ← u32_from_be_bytes_wire]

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
  rw [sendKey4 args.source to_, is] at first
  rw [sendKey4 args.source to_, at_.takenFrom4 reads args.source to_, at_.routes4, ← (at_.inv.reads4 reads).2.2, goes,
    (addrOf_v4 next).2]
  refine (orderedFirstHop4_iff at_.inv.paths.failed (by rw [addr4_natBytes]; exact selectRoute4_ordered ..)).trans
    (first.trans ?_)
  simp

/-- **From an address the host holds, the next hop in that header** is by the host's routes and the Redirects that `came`. Only what
is for a broadcast address goes to one. -/
theorem CallsAt.header_goesBy4 (here : CallsAt mem c₀ limits h k s st) {source destination : Std.Array U8 4#usize}
    {came : List Whole.Below} (from_ : request.source = .V4 source) (to_ : request.destination = .V4 destination)
    (header : (ipCompletionNativeLayer mem).LayerInst.header s request = ok (.Now head, prepared))
    (held : st.holds4 (core.num.U32.from_be_bytes source) = true) (routes : Routes4From came st) :
    ∃ (at_ : U64) (hop : Std.Array U8 4#usize), at_.val = st.q.aged ∧ head.requested.next_hop = .V4 hop ∧
      (bcastHop4 st.addrs4 (core.num.U32.from_be_bytes hop) = true →
        core.num.U32.from_be_bytes hop = core.num.U32.from_be_bytes destination) ∧
      st.GoesBy4 c₀ came at_ (core.num.U32.from_be_bytes source) (core.num.U32.from_be_bytes destination) request.tos
        (natBytes 4 (core.num.U32.from_be_bytes hop).val) := by
  obtain ⟨_, reads⟩ := IpReads.exists here.at_.inv.memLaws s
  obtain ⟨_, _, _, hop, -, is⟩ := here.at_.inv.header_arguments4 reads to_ (header_ready.mp header).1 nofun
  obtain ⟨at_, aged, first⟩ := here.next_hop4 to_ header
  have none_ : st.takenFrom c₀ at_ request = {} := by simp [IpEvolvedState.takenFrom, from_, to_, held]
  have rule := (first [] _).mpr rfl
  rw [sendKey4 from_ to_, none_, is,
    show addrOf (.V4 (core.num.U32.to_be_bytes hop)) = _ from (u32_from_be_bytes_wire _).symm] at rule
  exact ⟨at_, _, aged, is,
    destination_of_legal4 (legal_of_broadcast4 (cfg' := hostOf c₀ st.addrs4 ⟨[], [], []⟩ [] []) rfl rule.legal),
    rule.goesBy4 routes rfl rfl⟩

end IpLayerTop
