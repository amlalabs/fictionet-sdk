import IpLayer.Lemmas.RefusedCall
import IpLayer.Top.HeaderArguments4
import IpLayer.Top.HostReading
import IpLayer.Top.Routed.PathViews
import IpLayer.Top.Routed.Wrap4
import IpLayer.Top.Settings.HeaderRefused4
import IpLayer.Top.Settings.TakenFrom
import IpLayer.Top.Settings.WrittenFor

/-! # IP writes an IPv4 datagram of a transport, and the rules send it -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {rq : IpSend U32 fictionet_interface_datagrams.Leading} {head : layer.Header (Frame U32)}

/-- **The rules send the datagram `dg`** to the first hop on those routes. -/
private theorem RoutedAt.step4 (at_ : RoutedAt mem c₀ h s st) {da : Std.Array U8 4#usize}
    (to_ : rq.destination = .V4 da) {clock : U64} {selected : Option U32} {address : TakenAddress} {next : U32}
    (sends : Sends4 c₀ { st with q := { st.q with
      paths := routedWrap4PathView st.q.paths (redirOf s.host) } } clock rq selected address
      (some next)) (aged : clock.val = st.q.aged) {now : Nat} {payload : List UInt8} {dg : Ipv4Datagram} {keep : Nat → Bool}
    {frame : StackBoundary.Frame}
    (mayForget : ∀ i, keep i = false → (st.q.pmtu4.entry i).isSome = true →
      Ipv4PmtuIncreaseAllowed now (st.q.pmtu4.tooBigAt i) none)
    (built : Ipv4Built (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) selected none) address) 0 (sendOf rq payload) dg
      ((st.q.pmtu4.keep keep).floorHeld (core.num.U32.from_be_bytes da).bv))
    (path : dg.header.totalLength.toNat ≤ st.q.pmtu4.limit h.config.mtu.val (core.num.U32.from_be_bytes da).bv)
    (hands : HandsLink4 (st.hostConfig c₀) (.sent (natBytes 4 next.val) [dg]) [frame]) :
    IpNativeRoutedStep c₀ st
      (.evolved (.routedWrap4 (.send4 now 0 (sendOf rq payload) (.sent (natBytes 4 next.val) [dg]) [frame] .sent) st.q.aged address
        selected (redirOf s.host)))
      { st with q := { st.q with sent4 := st.q.sent4 ++ [(now, h.host.mdl, dg)] } } := by
  refine ⟨?_, IpEvolvedEv.noEnd4 rfl⟩
  have taking : st.Taking c₀ clock address none := let ⟨four, connected, six⟩ := sends.taking; ⟨four, connected, six⟩
  have hop := (sends.first payload _).mpr ⟨next, rfl, rfl⟩
  obtain ⟨entries, cache⟩ := cacheAfterSend_exists
    (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) selected none) address)
    (routedWrap4PathView st.q.paths (redirOf s.host)) (sendKey (sendOf rq payload)) (natBytes 4 next.val)
  refine ⟨now, 0, _, _, dg, frame, _, rfl, rfl, ⟨clock, aged, taking⟩, aged ▸ sends.longest, fun rs rd rt rg is => ?_,
    ⟨{ st.q with
        paths := { st.q.paths with routes := entries }
        sent4 := st.q.sent4 ++ [(now, h.host.mdl, dg)] }, ?_, rfl⟩, rfl⟩
  · exact congrArg (Option.map (·.gateway)) (at_.inv.paths.inForce rs rd rt rg is)
  · refine anyIds4_iff.mpr (Whole.StepAnyIds4.of_empty (q₁ := { st.q with
        paths := { st.q.paths with routes := entries }
        sent4 := [(now, h.host.mdl, dg)] })
      (Whole.StepSend4Facts.step ⟨nofun, ⟨keep, mayForget, dg, ⟨destination4_of to_ payload ▸ built, hop, cache, ?_⟩,
        .inl ⟨?_, rfl⟩⟩, hands, rfl,
        (Whole.uniqueEach_single ..).2 ?_, ?_⟩))
    · rw [at_.host]; nofun
    · rw [at_.host]; exact path.trans_eq (sendLimit4_of to_ ..).symm
    · rw [at_.host]; exact hostOf_mdl_pos h.config h.addresses4 h.addresses6 h.groups4 h.groups6
    · rw [at_.host]; rfl

/-- **IP writes an IPv4 send whose arguments are allowed**, whatever its first hop, from an address of its own or one it takes
in. The path limits that it forgot by then may be forgotten. -/
theorem RoutedAt.writes4 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val) {view : IpHostView}
    (reads : IpReads mem s view) {sa da : Std.Array U8 4#usize} (args : Arguments4 h.config.hop_limit rq sa da)
    (from_ : SendsFrom4 view.toIpAdmissionView rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    {out : Slice U8} (header : 20 ≤ out.length) (fits : out.length ≤ 65535) (now : U64) :
    ∃ host out' dg keep e4' floorHeld id stamp, let sent := { st.q with sent4 := st.q.sent4 ++ [(st.clock now, h.host.mdl, dg)] }
      (ipCompletionNativeLayer mem).LayerInst.wrap s now rq out = ok ({ s with host }, out') ∧ host.now.val = st.clock now ∧
      Ipv4BuiltOfWrite h.config e4' h.addresses6 h.groups4 h.groups6 rq sa da out 0 out' dg floorHeld id stamp ∧
      Ipv4Built (hostConfigTaking h.host (view.takenFrom4 (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))) 0
        (sendOf rq (wire (out.val.drop 20))) dg ((st.q.pmtu4.keep keep).floorHeld (core.num.U32.from_be_bytes da).bv) ∧
      (∀ i, keep i = false → (st.q.pmtu4.entry i).isSome = true →
        Ipv4PmtuIncreaseAllowed (st.clock now) (st.q.pmtu4.tooBigAt i) none) ∧
      (∀ req hop frame, IdsStep h.config st.q (hostIds s.host)
        (.send4 (st.clock now) 0 req (.sent hop [dg]) [frame] .sent) sent (hostIds host)) ∧
      redirOf host = redirOf s.host ∧
      RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 { s with host } sent := by
  obtain ⟨config, addresses, tried⟩ := at_.inv.reads4 reads
  have clock : max (Machines.callTime now) s.host.now.val = st.clock now := by
    rw [IpEvolvedState.clock, aged, Machines.callNow_val]; rfl
  obtain ⟨host, out', dg, keep, e4', floorHeld, id, stamp, run, time, rest⟩ := at_.inv.wraps4 aged args.source args.destination
    (fun one => by
      obtain ⟨_, _, _, take⟩ := at_.inv.routes4Take
      obtain ⟨-, own⟩ := from_.resolve_left fun zero => one.assigned (by rw [zero.1]; rfl)
      have none_ : view.tried4 = [] := by rw [tried, ← take]; simp [one.noRoute, triedOrder, roundFrom]
      simpa [IpAdmissionView.sends4, IpAdmissionView.takes4, none_, selectRoute4, IpAdmissionView.holds4, addresses, beq_eq_decide]
        using own)
    (may := fun floorHeld dg => Ipv4Built (hostConfigTaking h.host (view.takenFrom4 (core.num.U32.from_be_bytes sa)
      (core.num.U32.from_be_bytes da))) 0 (sendOf rq (wire (out.val.drop 20))) dg floorHeld)
    (fun floorHeld id stamp => by
      obtain ⟨e4', out', dg, wrote, built⟩ := (config ▸ args : Arguments4 view.config.hop_limit rq sa da).written
        (addresses ▸ at_.inv.cfgOk.addrs4_ok) from_ h.addresses6 h.groups4 h.groups6 out 0 header fits floorHeld id stamp
      rw [config, addresses] at built
      exact ⟨e4', out', dg, config ▸ wrote, built⟩) now
  rw [time, clock] at rest
  exact ⟨host, out', dg, keep, e4', floorHeld, id, stamp, run, time.trans clock, rest⟩

/-- **IP writes an IPv4 datagram for the link.** -/
theorem RoutedAt.wraps4 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val) {da : Std.Array U8 4#usize}
    (to_ : rq.destination = .V4 da) (ran : Host.header_for mem s.host rq = ok (.Now head)) (now : U64) {out : Slice U8}
    (size : out.length = head.requested.bytes.val) :
    ∃ s' out' ev q, WrittenFor mem c₀ h st s rq head now out s' out' (st.takenFrom c₀ s.host.now rq) ev q := by
  obtain ⟨view, reads⟩ := IpReads.exists at_.inv.memLaws s
  obtain ⟨sa, args, from_, next, is, goes⟩ := at_.inv.header_arguments4 reads to_ ran nofun
  obtain ⟨traffic, bytes, asks⟩ := at_.inv.header_now aged ran
  rw [to_] at asks
  obtain ⟨twenty, path⟩ := asks
  have sends := at_.viewed4.sends_at4 reads args from_
  rw [is] at sends
  have room := path.trans (limit_le ..)
  have most := at_.inv.cfgOk.mtu_le
  obtain ⟨host, out', dg, keep, _, _, _, _, run, -, wrote, built, mayForget, ids, redirect, inv⟩ :=
    at_.writes4 aged reads args from_ (out := out) (by omega) (by omega) now
  have step := at_.step4 to_ sends aged.symm mayForget (by rw [at_.host]; exact built) (by rw [wrote.total_length]; omega)
    (frame := ⟨natBytes 4 next.val, wire out'.val, rq.tos.val⟩) (by
      rw [at_.host]
      refine ⟨rfl, fun _ inside => ?_⟩
      obtain rfl := List.mem_singleton.mp inside
      exact ⟨rfl, wrote.encodes, ((wire_length _).trans wrote.length_eq).trans_le (by change _ ≤ h.config.mtu.val; omega),
        wrote.tos_eq.symm⟩)
  have hop : addrOf head.requested.next_hop = natBytes 4 next.val := by rw [goes, (addrOf_v4 next).2]
  rw [at_.takenFrom4 reads args.source to_]
  exact ⟨_, out', _, _, {
    run
    length := wrote.length_eq
    payload := by rw [twenty]; exact wrote.drop_eq
    event := by rw [twenty, hop, traffic]; exact .v4 dg _
    step := step
    ids := by
      have := ids (sendOf rq (wire (out.val.drop 20))) (natBytes 4 next.val) ⟨natBytes 4 next.val, wire out'.val, rq.tos.val⟩
      rw [IdsStep, counterOf, at_.idKey] at this
      exact this
    inv := inv
    kept := rfl }⟩

end IpLayerTop
