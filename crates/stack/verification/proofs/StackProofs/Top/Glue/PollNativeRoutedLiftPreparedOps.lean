import IpLayer.Lemmas.Queue.Pop
import IpLayer.Lemmas.Queue.Front
import IpLayer.Effect.Host.IdentificationLifetime
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import IpLayer.Top.SameWay

/-! Native prepared-frame emission and an unsent prepared frame on the routed IP invariant. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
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

variable {im : IpMemory}

/-- Emitting a queued frame leaves the Redirect in force. -/
theorem ip_emit_keeps_redirect {s s' : StackDriven.IpState im} {now : U64} {out out' : Slice U8}
    (ran : (ipTakes im).LayerInst.emit s now out = ok (s', out')) : redirOf s'.host = redirOf s.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem im) s now out = _ at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at ran
  obtain ⟨eff, _, tick⟩ := host_tick_val (ipMem im) s.host now
  rw [tick.run, bind_ok, tick.host_eq] at ran
  iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, last⟩ := Library.bind_ok_inv ran
  rw [← (Library.ok_pair_inj last).1]
  rfl

/-- Dropping a queued frame leaves the Redirect in force. -/
theorem ip_unsent_keeps_redirect {s s' : StackDriven.IpState im} {now : U64} {why : SendRefusal}
    (ran : (ipTakes im).LayerInst.unsent s now why = ok s') : redirOf s'.host = redirOf s.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem im) s now why = _ at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at ran
  obtain ⟨_, _, last⟩ := Library.bind_ok_inv ran
  rw [← Library.ok_inj last]
  rfl

theorem ipNativeRoutedInv_prepared_emit
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st.addrs4 = e4) (hinv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd))
    (length : out.length = hd.len.val)
    (hfit6 : ∀ frame rest, st.q.owed = frame :: rest →
      decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true →
      frame.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 ∧
      frame.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (Whole.key6 frame.bytes)) :
    let effVal := max (Machines.callTime now) s.host.now.val
    ∃ s' out' frame keep4 keep6 q',
      (ipTakes im).LayerInst.emit s now out = ok (s', out') ∧ frame ∈ st.q.owed ∧
      RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame frame) ∧
      RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host)
        [.evolved (.configuredOut effVal frame), .evolved (.normal (.age effVal keep4 keep6))]
        { st with q := q' } (IpLayerId4.hostIds s'.host) ∧
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' ∧
      q'.paths.routes = st.q.paths.routes ∧ q'.reasm = st.q.reasm ∧
      s'.host.now.val = effVal ∧ q'.aged = effVal := by
  intro effVal
  obtain ⟨candidate, read, empty, nonempty⟩ := front_spec (ipMem im) s.host.icmp st.q.owed hinv.owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : st.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, size, hop, _, tos, -⟩ := nonempty frame rest queue
    cases Option.some.inj (actualEq.symm.trans candidateEq)
    obtain ⟨icmp', out', pop⟩ := pop_into_spec (ipMem im) StackDriven.ipMem_laws s.host.icmp frame rest out (queue ▸ hinv.owed) (length.trans size)
    obtain ⟨eff, _, tick⟩ := host_tick_val (ipMem im) s.host now
    have heff : eff.val = effVal := by rw [tick.eff_val]; simp only [effVal, Machines.callTime]; exact Nat.max_comm _ _
    have effGe : s.host.now.val ≤ eff.val := by omega
    have effLt : eff.val < U64.max := by
      rw [heff]; simp only [effVal, Machines.callTime]; have := hinv.nowBelowMax; omega
    obtain ⟨life, lifetime, lasts⟩ := identification_lifetime_spec (ipMem im) { s.host with now := eff }
    obtain ⟨ident4, hold, key, same, held⟩ := IpLayerId4.left_spec s.host.ident4 eff life
    let s' : StackDriven.IpState im := { s with host := { s.host with now := eff, icmp := icmp', ident4 } }
    have ran : (ipTakes im).LayerInst.emit s now out = ok (s', out') := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem im) s now out = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      rw [tick.run, bind_ok, tick.host_eq]
      simp only [Std.uncurry_apply_pair, lifetime, hold, pop.run, bind_ok]
      rfl
    let ipv6 := decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6)
    let sent6 := if ipv6 then st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] else st.q.sent6
    let q1 : Whole.State := { st.q with owed := rest, sent6 := sent6 }
    have hmtu : c.mtu = c₀.mtu := by rw [hcfgBase]
    have hwire := hinv.owedWire frame (by rw [queue]; simp)
    have step1 : IpNativeRoutedStep c₀ st (.evolved (.configuredOut effVal frame)) { st with q := q1 } :=
      ⟨⟨rest, queue, by simpa only [hmtu] using hwire.1, hwire.2.1, hinv.owed.sameWay, hfit6 frame rest queue, rfl⟩,
          IpEvolvedEv.noEnd4 rfl⟩
    have timed := hinv.with_now effGe effLt
    have inv1 : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q1 :=
      timed.popped queue (.refl _) pop.owes pop.count_eq pop.size_eq key sent6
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
    have lasting : (st.hostConfig c₀).mdl ≤ life.val := by
      rw [show st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 from sameCfg, lasts, hinv.cfgEq]
      exact le_rfl
    have ids1 : RoutedIds c₀ st (IpLayerId4.hostIds s.host) (.evolved (.configuredOut effVal frame))
        { st with q := q1 } (IpLayerId4.hostIds s'.host) := by
      refine ⟨effGe, same, held.ge.trans' (Nat.le_max_left _ _), fun t _ d member => ?_⟩
      obtain ⟨_, -, sent⟩ := List.mem_map.mp member
      cases sent
      have alive := hostOf_mdl_pos c e4 e6 st.groups4 st.groups6
      rw [← sameCfg] at alive
      refine ⟨heff.symm, alive, held.ge.trans' ((Nat.le_max_right _ _).trans' ?_)⟩
      rw [heff]
      exact min_le_min_right _ (Nat.add_le_add_left lasting _)
    refine ⟨s', out', frame, keep4, keep6, agedQ, ran, by simp, hdown,
      (CountedRun.one step1 ids1).snoc stepAge (.still rfl), agedInv, by rw [ageEq], by rw [ageEq], heff, by rw [ageEq]; exact heff⟩

theorem ipNativeRoutedInv_prepared_unsent
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd)) :
    ∃ s' frame q',
      (ipTakes im).LayerInst.unsent s now why = ok s' ∧ frame ∈ st.q.owed ∧
      RfcFormIpReading.ipReading.down (.request hd.requested) (.request frame.nextHop frame.bytes.length frame.tos) ∧
      RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host)
        [.evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))]
        { st with q := q' } (IpLayerId4.hostIds s'.host) ∧
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' ∧
      q'.paths.routes = st.q.paths.routes ∧ q'.reasm = st.q.reasm ∧
      s'.host.now = s.host.now ∧ q'.aged = st.q.aged := by
  obtain ⟨candidate, read, empty, nonempty⟩ := front_spec (ipMem im) s.host.icmp st.q.owed hinv.owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : st.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, _, hop, bytes, tos, -⟩ := nonempty frame rest queue
    cases Option.some.inj (actualEq.symm.trans candidateEq)
    obtain ⟨icmp', pop⟩ := pop_spec (ipMem im) s.host.icmp frame rest (queue ▸ hinv.owed)
    let s' : StackDriven.IpState im := { s with host := { s.host with icmp := icmp' } }
    let q' : Whole.State := { st.q with owed := rest.dropWhile Whole.laterFragment }
    have ran : (ipTakes im).LayerInst.unsent s now why = ok s' := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem im) s now why = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent; rw [pop.run, bind_ok]
    have hmtu : c.mtu = c₀.mtu := by rw [hcfgBase]
    have hwire := hinv.owedWire frame (by rw [queue]; simp)
    have step : IpNativeRoutedStep c₀ st (.evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why)))
        { st with q := q' } :=
      ⟨⟨rest, queue, by simpa only [hmtu] using hwire.1, hwire.2.1, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
    have inv' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
      hinv.popped queue (List.dropWhile_sublist _) pop.owes pop.count_eq pop.size_eq rfl _
    have hreq : RfcFormIpReading.ipReading.down (.request hd.requested) (.request frame.nextHop frame.bytes.length frame.tos) := by
      simp [RfcFormIpReading.ipReading, ipAddrOf_eq, hop, bytes, tos]
    exact ⟨s', frame, q', ran, by simp, hreq, CountedRun.one step (IpLayerId4.hostIds_idle rfl le_rfl), inv', rfl, rfl, rfl, rfl⟩

end RoutedLiftPreparedOps

end StackGlue.Poll
