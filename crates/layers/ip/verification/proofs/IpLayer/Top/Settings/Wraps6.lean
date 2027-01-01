import IpLayer.Top.HeaderMost
import IpLayer.Top.HostReading
import IpLayer.Top.Routed.PathViews
import IpLayer.Top.Routed.Wrap6
import IpLayer.Top.Settings.TakenFrom
import IpLayer.Top.Settings.WrittenFor

/-! # IP writes an IPv6 packet of a transport, and the rules send it -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {rq : IpSend U32 fictionet_interface_datagrams.Leading} {head : layer.Header (Frame U32)}

/-- **The rules send the packet `out'`** to the first hop on those routes. -/
private theorem Sends6.step {c : Config} {loopback : Bool} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {sa da : Std.Array U8 16#usize}
    {clock : U64} {selected : Option U128} {address : TakenAddress} {next : U128}
    (sends : Sends6 c₀ { st with q := { st.q with paths := routedWrap6PathView st.q.paths } } clock rq selected address (some next))
    (args : Arguments6 loopback rq sa da) (aged : clock.val = st.q.aged) (now : Nat) {e6 : Addresses6} {out out' : Slice U8}
    (wrote : Ipv6BuiltOfWrite c e4 e6 g4 g6 rq sa da next out out')
    (built : Ipv6Built (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none selected) address)
      (sendOf rq (wire (out.val.drop 40))) ⟨natBytes 16 next.val, wire out'.val, rq.tos.val⟩)
    (link : out.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6)
    (path : out.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (sendKey (sendOf rq (wire (out.val.drop 40))))) :
    IpNativeRoutedStep c₀ st
      (.evolved (.routedWrap6 (.send6 now (sendOf rq (wire (out.val.drop 40)))
        [⟨natBytes 16 next.val, wire out'.val, rq.tos.val⟩] .sent)
        st.q.aged address selected))
      { st with q := { st.q with sent6 := st.q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))] } } := by
  refine ⟨?_, IpEvolvedEv.noEnd4 rfl⟩
  have taking : st.Taking c₀ clock address none := let ⟨four, connected, six⟩ := sends.taking; ⟨four, connected, six⟩
  have hop := (Whole.firstHop_cfg6 st.q ..).mpr (sends.first (wire (out.val.drop 40)) next rfl)
  have key : Whole.key6 (wire out'.val) = sendKey (sendOf rq (wire (out.val.drop 40))) := by
    simp [Whole.key6, wrote.source_eq, wrote.destination_eq, wrote.traffic_class_eq, sendKey, sendOf, RfcFormIpReading.ipSendOf,
      args.source, args.destination, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
  have whole : chainHasFragment (v6NextHeader (wire out'.val)) (v6Payload (wire out'.val)) = false := by
    rw [wrote.next_header_eq]
    exact chainHasFragment_nonext _ _ args.p0 args.p43 args.p44 args.p51 args.p60
  have octets : (wire out'.val).length = out.length := (wire_length _).trans wrote.length_eq
  obtain ⟨entries, cache⟩ := cacheAfterSend_exists
    (st.q.cfg6 (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none selected) address))
    (routedWrap6PathView st.q.paths) (sendKey (sendOf rq (wire (out.val.drop 40)))) (natBytes 16 next.val)
  refine ⟨now, _, _, _, rfl, rfl, ⟨clock, aged, taking⟩, aged ▸ sends.longest,
    ⟨{ st.q with
        paths := { st.q.paths with routes := entries }
        sent6 := st.q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))] },
      Whole.StepSend6Facts.step (sent6Frag' := st.q.sent6Frag) ⟨?_, nofun, .inl ⟨nofun, rfl⟩,
        fun _ _ => .inl ⟨rfl, nofun, fun _ inside => by cases List.mem_singleton.mp inside; exact whole⟩,
        fun _ _ _ inside => by cases List.mem_singleton.mp inside; exact whole,
        .inr (.inl ⟨_, rfl, built, ⟨?_, ?_, .inl ?_, octets.trans_le link, wrote.traffic_class_eq.symm⟩, rfl⟩), rfl⟩, rfl⟩, rfl⟩
  · simp [sendOf, RfcFormIpReading.ipSendOf, args.destination]
  · change FirstHop _ _ (Whole.key6 _) _; rw [key]; exact hop
  · change CacheAfterSend _ _ (Whole.key6 _) _ _; rw [key]; exact cache
  · change _ ≤ HostPaths.sendLimit _ _ (Whole.key6 _); rw [key]; exact octets.trans_le path

/-- **IP writes an IPv6 packet for the link.** -/
theorem RoutedAt.wraps6 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val) {da : Std.Array U8 16#usize}
    (to_ : rq.destination = .V6 da) (ran : Host.header_for mem s.host rq = ok (.Now head)) (now : U64) {out : Slice U8}
    (size : out.length = head.requested.bytes.val) :
    ∃ s' out' ev q, WrittenFor mem c₀ h st s rq head now out s' out' (st.takenFrom c₀ s.host.now rq) ev q := by
  obtain ⟨view, reads⟩ := IpReads.exists at_.inv.memLaws s
  obtain ⟨sa, args, from_, next, is, goes⟩ := at_.inv.header_arguments6 reads to_ ran nofun nofun
  obtain ⟨traffic, bytes, asks⟩ := at_.inv.header_now aged ran
  rw [to_] at asks
  obtain ⟨forty, asks⟩ := asks
  obtain ⟨config, addresses, -⟩ := at_.inv.reads6 reads
  have sends := at_.viewed6.sends_at6 reads args from_
  rw [is] at sends
  have room := Nat.le_min.mp (asks (natBytes 16 (core.num.U128.from_be_bytes sa).val) rq.tos.val)
  have most := at_.inv.pmax.mtu6_le.trans at_.inv.cfgOk.mtu_le
  obtain ⟨_, out', wrote, built⟩ := args.written from_ h.addresses4 h.groups4 h.groups6 next out (by omega) (by omega)
  rw [addresses] at built
  obtain ⟨host, run, inv, redirect, ident4⟩ := at_.inv.wraps6 args.source to_ args.bare wrote.write_eq now
  have key : sendKey (sendOf rq (wire (out.val.drop 40))) = ⟨true, natBytes 16 (core.num.U128.from_be_bytes sa).val,
      natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩ := by
    simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, args.source, to_, RfcFormIpReading.ipAddrOf,
      IpLayerSend.ipWire_eq_wire, ← u128_from_be_bytes_wire]
  have path : out.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (sendKey (sendOf rq (wire (out.val.drop 40)))) := by
    rw [key, at_.host]; exact (show out.length = _ by omega).trans_le room.2
  have step := sends.step args aged.symm (st.clock now) wrote (by rw [at_.host]; exact built)
    (by rw [at_.host]; exact (show out.length = _ by omega).trans_le room.1) path
  have hop : addrOf head.requested.next_hop = natBytes 16 next.val := by rw [goes, (addrOf_v6 next).2]
  rw [at_.takenFrom6 reads args.source to_]
  exact ⟨{ s with host }, out', _, _, {
    run := wrap_iff.mpr ⟨host, rfl, run⟩
    length := wrote.length_eq
    payload := by rw [forty, args.bare]; exact wrote.drop_eq
    event := by
      rw [forty, hop, traffic]
      exact .v6 _ (((wire_length _).trans wrote.length_eq).trans_le path)
    step := step
    ids := .silent rfl (hostIds_idle ident4 (by
      obtain ⟨_, _, _, _, _, _, later, -, same⟩ := IpEffect.wrap_writes (wrap_iff.mpr ⟨host, rfl, run⟩)
      exact (Nat.le_max_left ..).trans (later.symm.trans (congrArg (·.host.now.val) same).symm).le))
    inv := routedInv_frame inv [] [.sent6] (by ip_frame_same) (by ip_frame_same) (by routed_frame_rest)
    kept := rfl }⟩

end IpLayerTop
