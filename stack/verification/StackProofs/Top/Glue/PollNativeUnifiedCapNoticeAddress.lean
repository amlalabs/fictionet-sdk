import StackProofs.Top.Glue.PollNativeUnifiedCapNotices

/-! The IPv6 address reports (`ToIp.Address`, all five) on the unified native IP
relation. More assigned addresses than the host holds are admitted. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem arrive_address
    {s s1 s2 : StackDriven.IpState R MB} (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (report : Ip.address6 (ipMem R MB) s (callNow now) r_ = ok s1)
    (lower : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress (ipMem R MB) s1 = ok s2) :
    (ipTakes R MB).arrive s now (.Address r_) = ok (.Done, s2) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  rw [call_time_eq, bind_ok]
  change (do let s1 ← Ip.address6 (ipMem R MB) s (callNow now) r_
             let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress (ipMem R MB) s1
             ok (fictionet_core.layer.Arrival.Done, s2)) = _
  rw [report, bind_tc_ok, lower, bind_tc_ok]

/-- A report that changes no entry leaves the native state and the addresses alone. -/
private theorem IpNativeUnifiedAt.address_unchanged_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ c e4 e6 r4 r6 s l h st}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (report : Ip.address6 (ipMem R MB) s (callNow now) r_ = ok s)
    (same : (st.q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured = st.q.six.configured) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Address r_) := by
  obtain ⟨s', lower, hhost, inv'⟩ := atSt.inv.lower_progress
  let rep := RfcFormIpReading.ipAddressReportOf r_
  have step : IpNativeRoutedStep c₀ st (.evolved (.normal (.linkAddress rep))) st :=
    ⟨⟨⟨id, st.q, .quietHost (Or.inl ⟨same, rfl⟩), rfl⟩, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
  have runs := atSt.runs.snoc step
  exact atSt.notice_arrives_quiet (ev := .evolved (.normal (.linkAddress rep))) htail (ipEvQuiet_of_normal _) rfl
    (arrive_address now r_ report lower) (st' := st) { atSt with
      places := atSt.places.kept (by rw [hhost])
      runs := runs
      inv := inv'
      noStale4 := by rw [hhost]; exact atSt.noStale4
      lt1280NoV6 := by rw [hhost]; exact atSt.lt1280NoV6
      kept := kept_native_routed_append (runs_start_imp (fun _ hi =>
          ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs) atSt.kept
        rfl rfl .nil .nil
      control := atSt.control.step step
      left := atSt.left.append (by simp)
      noRedirect := atSt.noRedirect_after (by rw [hhost]; exact id)
      hops := atSt.hops_step step
      errors := atSt.errors_after (by rw [hhost])
      now_eq := by rw [hhost, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      aged := by rw [hhost]; exact atSt.aged }

/-- A report that changes an entry runs `Ip.apply6` on the changed table. -/
private theorem IpNativeUnifiedAt.address_changed_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ c e4 e6 r4 r6 s l h st}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (h1280 : 1280 ≤ c₀.mtu.val) (six1 : Configured6)
    (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (hgw : six1.gateway = s.host.six.gateway) (hrt : six1.router = s.host.six.router)
    (changed : (st.q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured = configuredOf six1)
    (moved : six1.assigned ≠ s.host.six.assigned ∨ six1.deprecated ≠ s.host.six.deprecated)
    (report : ∀ s2, Ip.apply6 (ipMem R MB) { s with host := { s.host with six := six1 } } (callNow now) = ok s2 →
      Ip.address6 (ipMem R MB) s (callNow now) r_ = ok s2) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Address r_) := by
  obtain ⟨s2, post⟩ := apply6_static_trunc_spec { s with host := { s.host with six := six1 } } (callNow now) r6
    atSt.inv.shadowRouted.memLaws (by rw [hlen]; exact atSt.inv.sixLen)
    (by show ∀ e ∈ six1.addresses.val.take six1.len.val, _; rw [haddr, hlen]; exact atSt.inv.sixValid)
    atSt.inv.shadowRouted.routes6Take
    st.q.owed atSt.inv.shadowRouted.owed atSt.inv.shadowRouted.icmpCountHalf
  let rep := RfcFormIpReading.ipAddressReportOf r_
  exact atSt.reconfig6_arrives_quiet htail s st.q atSt.inv rfl rfl rfl rfl rfl six1 haddr hlen
    (fun _ => by rw [atSt.mtu_eq_base]; exact h1280) (fun low => by omega)
    (st.q.six.report rep) changed
    (by rw [hgw]; unfold Whole.Six.report; cases rep <;> exact atSt.inv.six.gateway)
    (by rw [hrt]; unfold Whole.Six.report; cases rep <;> exact atSt.inv.six.router)
    (.linkAddress rep) rfl rfl (Or.inr ⟨rep, rfl, rfl⟩) rfl
    s2 post
    (fun s3 ran kept => report_differs atSt.inv.sixLen atSt.inv.six.configured ran fun same => by
      rw [kept, post.shape] at same
      exact moved.elim (absurd (congrArg Configured6.assigned same) ·)
        (absurd (congrArg Configured6.deprecated same) ·))
    (fun _ lower => arrive_address now r_ (report s2 post.run) lower)

/-- Quiet-tail IPv6 address report on the unified relation (all five kinds). -/
theorem ipNativeUnifiedRel_notice_address_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (h1280 : 1280 ≤ c₀.mtu.val)
    (rel : IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Address r_) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  cases r_ with
  | Deprecated a =>
    obtain ⟨asg, ch, hloop⟩ := deprecate6_loop_ok a true _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := deprecate6_loop_marks a true _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact IpNativeUnifiedAt.address_changed_quiet now (.Deprecated a) atSt htail h1280
        { s.host.six with deprecated := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_deprecated atSt.inv.sixLen hm])
        (Or.inr fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := deprecate6_loop_unchanged a true _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact IpNativeUnifiedAt.address_unchanged_quiet now (.Deprecated a) atSt htail
        (by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_deprecate_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))
  | Preferred a =>
    obtain ⟨asg, ch, hloop⟩ := deprecate6_loop_ok a false _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := deprecate6_loop_marks a false _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact IpNativeUnifiedAt.address_changed_quiet now (.Preferred a) atSt htail h1280
        { s.host.six with deprecated := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_deprecated atSt.inv.sixLen hm])
        (Or.inr fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := deprecate6_loop_unchanged a false _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact IpNativeUnifiedAt.address_unchanged_quiet now (.Preferred a) atSt htail
        (by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_deprecate_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))
  | Assigned a =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop0_ok a _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := address6_loop0_marks a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact IpNativeUnifiedAt.address_changed_quiet now (.Assigned a) atSt htail h1280
        { s.host.six with assigned := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_marked atSt.inv.sixLen hm])
        (Or.inl fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := address6_loop0_unchanged a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact IpNativeUnifiedAt.address_unchanged_quiet now (.Assigned a) atSt htail
        (by unfold Ip.address6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_mark_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))
  | Duplicate a d =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop1_ok a _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := address6_loop1_marks a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact IpNativeUnifiedAt.address_changed_quiet now (.Duplicate a d) atSt htail h1280
        { s.host.six with assigned := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_marked atSt.inv.sixLen hm])
        (Or.inl fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := address6_loop1_unchanged a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact IpNativeUnifiedAt.address_unchanged_quiet now (.Duplicate a d) atSt htail
        (by unfold Ip.address6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_mark_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))
  | Invalid a =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop2_ok a _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := address6_loop2_marks a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact IpNativeUnifiedAt.address_changed_quiet now (.Invalid a) atSt htail h1280
        { s.host.six with assigned := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_marked atSt.inv.sixLen hm])
        (Or.inl fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := address6_loop2_unchanged a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact IpNativeUnifiedAt.address_unchanged_quiet now (.Invalid a) atSt htail
        (by unfold Ip.address6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_mark_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))

/-- An IPv6 address report on the unified relation, each of the five kinds, whether or
not it changes an entry. -/
theorem ipNativeUnifiedRel_notice_address
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (h1280 : 1280 ≤ c₀.mtu.val)
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Address r_) :=
  (ipNativeUnifiedRel_notice_address_quiet (l₀ := l) now r_ h1280 ⟨rel, .refl⟩).imp (·.1)

#print axioms ipNativeUnifiedRel_notice_address_quiet
#print axioms ipNativeUnifiedRel_notice_address

end StackGlue.Poll
