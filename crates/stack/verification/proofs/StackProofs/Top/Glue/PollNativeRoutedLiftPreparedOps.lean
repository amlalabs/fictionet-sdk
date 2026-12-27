import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollEntryIpNativePrepareExpire4

/-! Native prepared-frame emission, an unsent prepared frame, and ordered IPv4
first-hop lookup on the routed IP invariant. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftPreparedOps

variable {R MB : Usize}

private theorem step_bind_prep {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by rw [hx, bind_ok, hf]

/-! ## Section 1: Prepared-frame `emit` & `unsent` on `IpNativeRoutedInv` -/

/-- Emitting a queued frame leaves the Redirect in force. -/
theorem ip_emit_keeps_redirect {s s' : StackDriven.IpState R MB} {now : U64} {out out' : Slice U8}
    (ran : (ipTakes R MB).LayerInst.emit s now out = ok (s', out')) : redirOf s'.host = redirOf s.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = _ at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at ran
  obtain ⟨eff, _, tick⟩ := host_tick_val (ipMem R MB) s.host now
  rw [tick.run, bind_ok, tick.host_eq] at ran
  obtain ⟨⟨_, _⟩, _, last⟩ := Library.bind_ok_inv ran
  rw [← (Library.ok_pair_inj last).1]
  rfl

/-- Dropping a queued frame leaves the Redirect in force. -/
theorem ip_unsent_keeps_redirect {s s' : StackDriven.IpState R MB} {now : U64} {why : SendRefusal}
    (ran : (ipTakes R MB).LayerInst.unsent s now why = ok s') : redirOf s'.host = redirOf s.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = _ at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at ran
  obtain ⟨_, _, last⟩ := Library.bind_ok_inv ran
  rw [← Library.ok_inj last]
  rfl

theorem ipNativeRoutedInv_prepared_emit
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st.addrs4 = e4) (hinv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd))
    (length : out.length = hd.len.val)
    (hfit6 : ∀ frame rest, st.q.owed = frame :: rest →
      decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true →
      frame.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 ∧
      frame.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (Whole.key6 frame.bytes)) :
    let effVal := max (Machines.callTime now) s.host.now.val
    ∃ s' out' frame keep4 keep6 after,
      (ipTakes R MB).LayerInst.emit s now out = ok (s', out') ∧
      out'.length = out.length ∧
      RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame frame) ∧
      IpNativeRoutedStep c₀ st (.evolved (.configuredOut effVal frame))
        { st with q := { st.q with
            owed := st.q.owed.tail
            sent6 := if decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6)
              then st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] else st.q.sent6 } } ∧
      IpNativeRoutedStep c₀
        { st with q := { st.q with
            owed := st.q.owed.tail
            sent6 := if decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6)
              then st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] else st.q.sent6 } }
        (.evolved (.normal (.age effVal keep4 keep6))) after ∧
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' after.q ∧
      after.q.paths.routes = st.q.paths.routes ∧ after.q.reasm = st.q.reasm ∧
      s'.host.now.val = effVal ∧ after.q.aged = effVal := by
  intro effVal
  obtain ⟨candidate, read, empty, nonempty⟩ := front_spec (ipMem R MB) s.host.icmp st.q.owed hinv.owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : st.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, size, _, hop, _, tos, _⟩ := nonempty frame rest queue
    cases Option.some.inj (actualEq.symm.trans candidateEq)
    obtain ⟨icmp', out', pop⟩ := pop_into_spec (ipMem R MB) s.host.icmp frame rest out (queue ▸ hinv.owed) (length.trans size)
    obtain ⟨eff, _, tick⟩ := host_tick_val (ipMem R MB) s.host now
    have heff : eff.val = effVal := by rw [tick.eff_val]; simp only [effVal, Machines.callTime]; exact Nat.max_comm _ _
    have effGe : s.host.now.val ≤ eff.val := by omega
    have effLt : eff.val < U64.max := by
      rw [heff]; simp only [effVal, Machines.callTime]; have := hinv.nowBelowMax; omega
    let s' : StackDriven.IpState R MB := { s with host := { s.host with now := eff, icmp := icmp' } }
    have ran : (ipTakes R MB).LayerInst.emit s now out = ok (s', out') := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      rw [tick.run, bind_ok, tick.host_eq]
      change (icmp.Icmp.pop_into (ipMem R MB) s.host.icmp out >>= fun (i, o) =>
        ok ({ s with host := { s.host with now := eff, icmp := i } }, o)) = ok (s', out')
      rw [pop.run, bind_tc_ok]
    let ipv6 := decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6)
    let sent6 := if ipv6 then st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] else st.q.sent6
    let q1 : Whole.State := { st.q with owed := rest, sent6 := sent6 }
    have hmtu : c.mtu = c₀.mtu := by rw [hcfgBase]
    have hwire := hinv.owedWire frame (by rw [queue]; simp)
    have step1 : IpNativeRoutedStep c₀ st (.evolved (.configuredOut effVal frame)) { st with q := q1 } :=
      ⟨⟨rest, queue, by simpa only [hmtu] using hwire.1, hwire.2.1, hfit6 frame rest queue, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
    have timed := hinv.with_now effGe effLt
    have inv1 : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q1 :=
      { timed with
        pmax := timed.pmax.frame rfl rfl rfl, owed := pop.owes
        routeCache := ⟨timed.routeCache.last4_empty, timed.routeCache.last6_valid⟩
        icmpCountHalf := by show icmp'.count.val + icmp'.count.val ≤ _; rw [pop.count_eq]; exact timed.icmpCountHalf
        icmpSizeMtu := by show c.mtu.val ≤ icmp'.size.val; rw [pop.size_eq]; exact timed.icmpSizeMtu
        icmpSizeMax := by show icmp'.size.val ≤ 65535; rw [pop.size_eq]; exact timed.icmpSizeMax
        owedWire := fun f hm => timed.owedWire f (by rw [queue]; exact List.mem_cons_of_mem _ hm)
        ringFrozen := by show st.q.ring = icmp'.count.val; rw [pop.count_eq]; exact timed.ringFrozen }
    obtain ⟨keep4, keep6, agedQ, ageStep, agedInv, ageEq⟩ := inv1.age_step eff.val timed.agedLe le_rfl
    have sameCfg : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase inv1.six (inv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) inv1.loopback inv1.timeout4
    have stepAge : IpNativeRoutedStep c₀ { st with q := q1 }
        (.evolved (.normal (.age effVal keep4 keep6))) { st with q := agedQ } := by
      refine ⟨(IpEvolvedStep.normal id agedQ (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
      change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 (.age effVal keep4 keep6) agedQ
      rw [sameCfg, ← heff]; exact ageStep
    have hdown : RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame frame) := by
      change frame = _; cases frame; simp only [ipAddrOf_eq, IpLayerTop.ipWire_eq_wire, hop, tos, pop.out_wire]
    have houtLen : out'.length = out.length := by
      have h1 : out'.length = (wire out'.val).length := (wire_length out'.val).symm
      rw [h1, pop.out_wire, ← size, ← length]
    refine ⟨s', out', frame, keep4, keep6, { st with q := agedQ }, ran, houtLen, hdown,
      by simpa only [queue, List.tail_cons] using step1, by simpa only [queue, List.tail_cons] using stepAge,
      agedInv, by rw [ageEq], by rw [ageEq], heff, by rw [ageEq]; exact heff⟩

theorem ipNativeRoutedInv_prepared_unsent
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd)) :
    ∃ s' frame next,
      (ipTakes R MB).LayerInst.unsent s now why = ok s' ∧
      RfcFormIpReading.ipReading.down (.request hd.requested) (.request frame.nextHop frame.bytes.length frame.tos) ∧
      IpNativeRoutedStep c₀ st (.evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))) next ∧
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' next.q ∧
      next.q.paths.routes = st.q.paths.routes ∧ next.q.reasm = st.q.reasm ∧
      s'.host.now = s.host.now ∧ next.q.aged = st.q.aged := by
  obtain ⟨candidate, read, empty, nonempty⟩ := front_spec (ipMem R MB) s.host.icmp st.q.owed hinv.owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : st.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, _, _, hop, bytes, tos, _⟩ := nonempty frame rest queue
    cases Option.some.inj (actualEq.symm.trans candidateEq)
    obtain ⟨icmp', pop⟩ := pop_spec (ipMem R MB) s.host.icmp frame rest (queue ▸ hinv.owed)
    let s' : StackDriven.IpState R MB := { s with host := { s.host with icmp := icmp' } }
    let next : IpEvolvedState := { st with q := { st.q with owed := rest } }
    have ran : (ipTakes R MB).LayerInst.unsent s now why = ok s' := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent; rw [pop.run, bind_ok]
    have hmtu : c.mtu = c₀.mtu := by rw [hcfgBase]
    have hwire := hinv.owedWire frame (by rw [queue]; simp)
    have step : IpNativeRoutedStep c₀ st (.evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))) next :=
      ⟨⟨rest, queue, by simpa only [hmtu] using hwire.1, hwire.2.1, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
    have inv' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' next.q :=
      { hinv with
        pmax := hinv.pmax.frame rfl rfl rfl, owed := pop.owes
        routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
        icmpCountHalf := by show icmp'.count.val + icmp'.count.val ≤ _; rw [pop.count_eq]; exact hinv.icmpCountHalf
        icmpSizeMtu := by show c.mtu.val ≤ icmp'.size.val; rw [pop.size_eq]; exact hinv.icmpSizeMtu
        icmpSizeMax := by show icmp'.size.val ≤ 65535; rw [pop.size_eq]; exact hinv.icmpSizeMax
        owedWire := fun f hm => hinv.owedWire f (by rw [queue]; exact List.mem_cons_of_mem _ hm)
        ringFrozen := by show st.q.ring = icmp'.count.val; rw [pop.count_eq]; exact hinv.ringFrozen }
    have hreq : RfcFormIpReading.ipReading.down (.request hd.requested) (.request frame.nextHop frame.bytes.length frame.tos) := by
      simp [RfcFormIpReading.ipReading, ipAddrOf_eq, hop, bytes, tos]
    exact ⟨s', frame, next, ran, hreq, step, inv', rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Native ordered IPv4 route lookup -/

/-- Exact deterministic `OrderedRoute4Match` lookup on `IpNativeRoutedInv`. -/
theorem ipNativeRouted_next_hop4_at_ordered_lookup
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (own : OwnSource4 (ipMem R MB) s.host src) :
    ∃ selected : Option U32,
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now = ok selected ∧
      OrderedRoute4Match r4 dst.bv now.val selected ∧
      Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now =
        ok (hop4WithStatic c e4 (redirOf s.host) selected src dst tos) := by
  obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
  obtain ⟨selected, tableRun, _, hopSpec⟩ := next_hop4_for_at_static_lookup_spec
    (ipMem R MB) s.host addrs s.host.routes4.to_slice read bound rfl src dst tos now own
  obtain ⟨selected', tableRun', hord⟩ := lookup4_ordered_spec s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now
  obtain rfl := Library.ok_inj (tableRun.symm.trans tableRun')
  have rows : triedOrder (·.prefix_len) s.host.default4.val (s.host.routes4.to_slice.val.take s.host.routes4_len.val) = r4 := by
    simpa only [Array.val_to_slice, triedRoutes4, liveRoutes4] using inv.routes4Take
  rw [rows] at hord
  obtain ⟨hop, hopRun, hopEq⟩ := ok_of_spec hopSpec
  rw [inv.cfgEq, entries] at hopEq
  change hop = hop4WithStatic c e4 (redirOf s.host) selected src dst tos at hopEq
  exact ⟨selected, tableRun, hord, by rw [hopRun, hopEq]⟩

end RoutedLiftPreparedOps

end StackGlue.Poll
