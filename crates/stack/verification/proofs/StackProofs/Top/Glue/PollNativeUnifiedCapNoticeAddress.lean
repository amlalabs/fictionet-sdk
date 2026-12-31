import StackProofs.Top.Glue.PollNativeUnifiedCapNotices

/-! The IPv6 address reports (`ToIp.Address`, all five) on the unified native IP
relation. More assigned addresses than the host holds are admitted. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

private theorem arrive_address
    {s s1 s2 : StackDriven.IpState im} (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (report : Ip.address6 (ipMem im) s (callNow now) r_ = ok s1)
    (lower : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress (ipMem im) s1 = ok s2) :
    (ipTakes im).arrive s now (.Address r_) = ok (.Done, s2) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  rw [call_time_eq, bind_ok]
  change (do let s1 ← Ip.address6 (ipMem im) s (callNow now) r_
             let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress (ipMem im) s1
             ok (fictionet_core.layer.Arrival.Done, s2)) = _
  rw [report, bind_tc_ok, lower, bind_tc_ok]

/-- A report that changes no entry of the RFC's table changes at most the refused marks. -/
private theorem IpNativeUnifiedAt.address_unchanged_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ c e4 e6 r4 r6 s l h st}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (refused : Array Bool 8#usize)
    (report : Ip.address6 (ipMem im) s (callNow now) r_ =
      ok { s with host := { s.host with six := { s.host.six with refused } } })
    (same : (st.q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured = st.q.six.configured) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Address r_) := by
  obtain ⟨s', lower, hhost, inv'⟩ := (atSt.inv.with_refused refused).lower_progress
  let rep := RfcFormIpReading.ipAddressReportOf r_
  have step : IpNativeRoutedStep c₀ st (.evolved (.normal (.linkAddress rep))) st :=
    ⟨⟨⟨id, st.q, .of_host (Or.inl ⟨same, rfl⟩), rfl⟩, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
  have runs := atSt.runs.snoc step (i' := IpLayerId4.hostIds s'.host) (by rw [hhost]; exact .still rfl)
  exact atSt.notice_arrives_quiet (ev := .evolved (.normal (.linkAddress rep))) htail (ipEvQuiet_of_normal _) rfl
    (arrive_address now r_ report lower) (st' := st) { atSt with
      places := atSt.places.kept (by rw [hhost]; rfl)
      tables := (SameFitted.of_host hhost).settled.liveTables_eq.trans atSt.tables
      runs := runs
      inv := inv'
      noStale4 := by rw [hhost]; exact atSt.noStale4
      kept := kept_native_routed_append runs atSt.kept
        rfl rfl .nil .nil
      control := atSt.control.step step
      passed := atSt.passed.append (by simp [answer])
      redirects := atSt.redirects_after (by rw [hhost]; exact fun _ => id)
      hops := atSt.hops_step step
      reports := atSt.reports.kept (by rw [hhost]; rfl)
      errors := atSt.errors_after (by rw [hhost])
      now_eq := by rw [hhost, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      aged := by rw [hhost]; exact atSt.aged }

/-- A report that changes an entry runs `Ip.apply6` on the changed table. -/
private theorem IpNativeUnifiedAt.address_changed_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ c e4 e6 r4 r6 s l h st}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (h1280 : 1280 ≤ c₀.mtu.val) (six1 : Configured6)
    (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (hgw : six1.gateway = s.host.six.gateway) (hrt : six1.router = s.host.six.router)
    (changed : (st.q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured = configuredOf six1)
    (moved : (st.q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured ≠ st.q.six.configured)
    (report : Ip.address6 (ipMem im) s (callNow now) r_ =
      Ip.apply6 (ipMem im) { s with host := { s.host with six := six1 } } (callNow now)) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Address r_) := by
  obtain ⟨s2, post⟩ := apply6_static_trunc_spec { s with host := { s.host with six := six1 } } (callNow now) r6
    atSt.inv.memLaws (by rw [hlen]; exact atSt.inv.sixLen)
    (by show ∀ e ∈ six1.addresses.val.take six1.len.val, _; rw [haddr, hlen]; exact atSt.inv.sixValid)
    atSt.inv.routes6Take
    st.q.owed atSt.inv.owed atSt.inv.icmpCountHalf
  let rep := RfcFormIpReading.ipAddressReportOf r_
  exact atSt.reconfig6_arrives_quiet htail s st.q atSt.inv rfl rfl rfl rfl rfl rfl six1 haddr hlen
    (fun _ => by rw [atSt.mtu_eq_base]; exact h1280)
    (st.q.six.report rep) changed
    (by rw [hgw]; unfold Whole.Six.report; cases rep <;> exact atSt.inv.six.gateway)
    (by rw [hrt]; unfold Whole.Six.report; cases rep <;> exact atSt.inv.six.router)
    (.linkAddress rep) rfl (.refl s) (Or.inr ⟨rep, rfl, rfl⟩) rfl
    s2 post
    (fun same => moved (congrArg Whole.Six.configured same))
    (fun _ lower => arrive_address now r_ (report.trans post.run) lower)

/-- Quiet-tail IPv6 address report on the unified relation (all five kinds). -/
theorem ipNativeUnifiedRel_notice_address_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (h1280 : 1280 ≤ c₀.mtu.val)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Address r_) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨six1, ch, done⟩ := address6_report (ipMem im) s (callNow now) r_ atSt.inv.sixLen
  have reads := done.reads st.q.six atSt.inv.six.configured
  cases ch with
  | true =>
    exact IpNativeUnifiedAt.address_changed_quiet now r_ atSt htail h1280 six1 done.addresses done.len done.gateway
      done.router reads (by rw [reads, atSt.inv.six.configured]; exact done.moved rfl) done.run
  | false =>
    have run := done.run
    rw [done.quiet rfl] at run reads
    exact IpNativeUnifiedAt.address_unchanged_quiet now r_ atSt htail six1.refused run
      (reads.trans atSt.inv.six.configured.symm)

/-- An IPv6 address report on the unified relation, each of the five kinds, whether or
not it changes an entry. -/
theorem ipNativeUnifiedRel_notice_address
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (h1280 : 1280 ≤ c₀.mtu.val)
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Address r_) :=
  (ipNativeUnifiedRel_notice_address_quiet (apart := True) (l₀ := l) now r_ h1280 ⟨rel, .refl⟩).imp (·.1)

end StackGlue.Poll
