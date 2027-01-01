import StackProofs.Acceptance.Sent
import LinkLayer.Top.NotLearned
import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Accept.LinkLeftOut
import StackProofs.Top.Accept.CrossedLower
import StackProofs.Top.Accept.StartsWithTicks
import StackProofs.Top.Glue.PollLinkPlacesKept
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage

/-! # `Crossed.lower` for the records that begin empty

The records of `Replay` leave out the first `n` events of the model's Link log, the ticks of the constructor
(`StartsWithTicks`). The rest is still a log Link's rules allow, with the same crossings, so the clause holds of them
too, at every reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept LinkLayerForm

variable {p : PublicProfile} {n : Nat} {clock : U64}

theorem LowerKept.of_left_out {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
    (reached : PublicReached p state m) (holds : HoldsSettings s m) (starts : StartsWithTicks n clock m)
    (records : RecordsOf n m r) : LowerKept s r := by
  have quiet := noAddressCall_of_linked reached.crossed.lower.linked
  have whole := m.base.linkRfc ▸ reached.crossed.lower.lower
  rw [← List.take_append_drop n m.linkLog] at whole
  have kept := kept_left_out starts.ticks starts.late whole
  have link := kept_of (bySetters_of_kept kept quiet) kept
  rw [← linkEventOf_eq (bySetters_of_kept kept quiet)] at link
  unfold LowerKept linkRules
  rw [ipRules_code, holds.link, holds.ip, records.linkLog, records.linkEvents, records.ipLog, records.ipEvents]
  exact ⟨link, reached.crossed.lower.upper, reached.crossed.lower.linked⟩

/-- The record without constructor ticks reaches the same Link state, with at most an earlier clock. -/
theorem linkNow_of_run {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
    {cs : LinkConfigState} (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r)
    (runs : Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs) :
    ∃ cs', LinkNow s r (· = .of cs') ∧ ∃ t, cs'.state.arp.clock ≤ t ∧ cs = { cs' with state := cs'.state.at t } := by
  have kept := m.base.linkRfc ▸ reached.crossed.lower.lower
  have setters : BySetters (m.linkLog.drop n) := fun ev member =>
    bySetters_of_kept kept (noAddressCall_of_linked reached.crossed.lower.linked) ev (List.mem_of_mem_drop member)
  rw [← List.take_append_drop n m.linkLog] at runs
  obtain ⟨cs', runs', same⟩ := ticks_left_out starts.ticks starts.late runs
  refine ⟨cs', ⟨_, ?_, rfl⟩, ?_⟩
  · rw [records.linkLog, linkEventOf_eq setters, holds.link]
    exact runs_of setters runs'
  · have behind : cs'.state.arp.clock ≤ cs.state.arp.clock := by
      rw [linkConfigRuns_clock_eq_latest runs', linkConfigRuns_clock_eq_latest runs, Machines.Calls.latest_append]
      exact Nat.le_max_right _ _
    rcases same with rfl | ⟨-, -, -, -, t, rfl⟩
    · exact ⟨_, Nat.le_refl _, rfl⟩
    · exact ⟨t, behind, rfl⟩

private theorem group_or_broadcast {cfg : _root_.Link.Calls.Config} {cs : LinkConfigState}
    {address : _root_.Link.Bytes}
    (group : (effectiveConfig cfg cs).station.ipv4ArpGroup address = true) :
    224 ≤ (address.headD 0).toNat ∨ address ∈ cs.broadcasts := by
  unfold _root_.Link.Station.Config.ipv4ArpGroup at group
  split at group
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at group
    rcases group with (all | multicast) | ⟨-, directed⟩
    · cases all; exact .inl (by decide)
    · exact .inl (by simp only [List.headD_cons]; omega)
    · exact .inr directed
  · cases group

/-- The native refusal about the earlier ARP record gives the original public disjunction. -/
theorem notLearned_of_prior_arp_refusal {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
    {address : U32} {mac : Std.Array U8 6#usize} {cs : LinkConfigState} (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r)
    (runs : Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs)
    (refused : PriorArpRefusal s.neighbours m.base.linkCfg cs address mac) :
    NotLearned s r (FictionetSpec.Ip.natBytes 4 address.val) (mac.val.map _root_.Link.ofWire) := by
  rw [four_octets]
  obtain ⟨recorded, ⟨_, now, rfl⟩, callTick, behind, rfl⟩ := linkNow_of_run reached holds starts records runs
  rcases refused with group | ⟨entry, stored, same, confirmed, merged⟩ | ⟨noPair, full⟩
  · exact .inr ((group_or_broadcast group).imp_right fun directed => ⟨_, now, .inl directed⟩)
  · exact .inr (.inr ⟨_, now, .inr (.inl ⟨entry, stored, same, confirmed, behind.trans merged⟩)⟩)
  · refine .inr (.inr ⟨_, now, .inr (.inr ⟨noPair, ?_⟩)⟩)
    apply Nat.le_trans full
    apply Nat.add_le_add_left
    let keep (stamp : Nat) (row : _root_.Link.Bytes × Nat) : Bool :=
      decide (stamp < row.2 + 1000 ∧ row.1 ∉ recorded.state.arp.unanswered.map Prod.fst ∧
        row.1 ∉ recorded.state.arp.table.map (·.1.spa))
    change (List.filter (keep callTick) recorded.state.arp.asked).length ≤
      (List.filter (keep recorded.state.arp.clock) recorded.state.arp.asked).length
    have kept : ∀ row, keep callTick row = true → keep recorded.state.arp.clock row = true := by
      intro row counted
      exact decide_eq_true ((of_decide_eq_true counted).imp (fun recent => behind.trans_lt recent) id)
    apply List.Sublist.length_le
    have same : (recorded.state.arp.asked.filter (keep recorded.state.arp.clock)).filter (keep callTick) =
        recorded.state.arp.asked.filter (keep callTick) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro row _
      cases here : keep callTick row <;> simp [here, kept row]
    rw [← same]
    exact List.filter_sublist

/-- An unchanged Ethernet teaching reads its refusal from the reached, earlier record. -/
theorem notLearned_of_ethernet_readback {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
    {address : U32} {mac : Std.Array U8 6#usize} {result : Bool} {target : U64}
    (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r)
    (places : (LinkLayerTop.reading state.ifaceState.stack.link).places.neighbours = s.neighbours)
    (ethernet : m.base.medium = .Ethernet) (early : target.val ≤ state.ifaceState.stack.last_now.val)
    (stage : m.base.linkClock.Stage (unlimitedStack state.ifaceState.stack).link target m.linkLog m.linkEvents)
    (pairs : LinkArpTableHeld m.base.linkCfg
      { (unlimitedStack state.ifaceState.stack).link with now := target } m.linkLog)
    (requests : LinkArpRequestsRecorded m.base.linkCfg (unlimitedStack state.ifaceState.stack).link m.linkLog)
    (ran : fictionet_layer_link.Link.learn p.link.mem (unlimitedStack state.ifaceState.stack).link
      address mac state.ifaceState.stack.last_now .Yes .Told =
        ok (result, (unlimitedStack state.ifaceState.stack).link)) :
    NotLearned s r (FictionetSpec.Ip.natBytes 4 address.val) (mac.val.map _root_.Link.ofWire) := by
  have earlyEnough := (callNow_eq_of_le_max_instant_ms reached.lower.maxTime).1
  have sent := (reached.lower.called.set_receive_limit
    (LinkLayerTop.set_receive_limit_eq _ _ core.num.Usize.MAX)).unresolved_requests_sent
  rw [m.base.linkClock_stage, ethernet] at stage
  by_cases ipv6 : 1280 ≤ m.base.mtu.val
  · rw [configuredLinkStage_ethernet ipv6] at stage
    obtain ⟨_, ranBefore, why⟩ := stage.1.prior_arp_refusal early earlyEnough pairs requests sent ran
    rw [unlimited_places, places] at why
    exact notLearned_of_prior_arp_refusal reached holds starts records ranBefore why
  · rw [configuredLinkStage_disabledV6 ipv6] at stage
    obtain ⟨_, ranBefore, why⟩ := stage.1.prior_arp_refusal early earlyEnough pairs requests sent ran
    rw [unlimited_places, places] at why
    exact notLearned_of_prior_arp_refusal reached holds starts records ranBefore why

/-- On Ethernet the log so far is a stage of Link not past the stack's clock, and at its clock Link's table is on the
record. -/
theorem _root_.StackGlue.Poll.PublicReached.arp_stage {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (ethernet : m.base.medium = .Ethernet) :
    ∃ target, target.val ≤ state.ifaceState.stack.last_now.val ∧
      m.base.linkClock.Stage (unlimitedStack state.ifaceState.stack).link target m.linkLog m.linkEvents ∧
      LinkArpRecord m.base.linkCfg { (unlimitedStack state.ifaceState.stack).link with now := target } m.linkLog := by
  obtain ⟨target, early, stage⟩ : ∃ target, target.val ≤ state.ifaceState.stack.last_now.val ∧
      m.base.linkClock.Stage (unlimitedStack state.ifaceState.stack).link target m.linkLog m.linkEvents := by
    rcases reached.lower.lower with staged | aligned
    · have early := staged.targetTime
      rw [(callTime_eq_val_of_le_max_instant reached.lower.maxTime).2.1] at early
      exact ⟨_, early, staged.link⟩
    · exact ⟨_, reached.lower.ready.any_limit.linkClock, m.base.linkClock.of_rel aligned.link⟩
  have relation := m.base.link_log_at stage
  rw [ethernet] at relation
  exact ⟨target, early, stage, reached.lower.arp ethernet target (configuredLinkRel_latest relation)⟩

/-- A teaching uses the already reached ARP record if the native table did
not change. If it did change, the teaching itself is in the newly recorded log. -/
theorem learned_or_refused_of_arp_record {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
    {address : U32} {mac : Std.Array U8 6#usize} {out : stackOn! p.link p.ip} {set : p.Sockets}
    (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r)
    (places : (LinkLayerTop.reading state.ifaceState.stack.link).places.neighbours = s.neighbours)
    (ran : Stack.learn_neighbour4 p.link.mem p.ip.mem (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
      state.ifaceState.stack state.sockets address mac = ok (out, set))
    {events : List LinkConfigEv}
    (shown : LearnShownWithForget state.ifaceState.stack.link.medium state.ifaceState.stack out address mac events) :
    .neighbour (FictionetSpec.Ip.natBytes 4 address.val) (mac.val.map _root_.Link.ofWire) ∈ events.map linkEventOf ∨
      NotLearned s r (FictionetSpec.Ip.natBytes 4 address.val) (mac.val.map _root_.Link.ofWire) := by
  rw [reached.lower.medium] at shown
  cases medium : m.base.medium with
  | Ip => exact .inr (.inl (holds.medium.trans medium))
  | Ethernet =>
    rw [medium] at shown
    obtain ⟨own, _, ⟨same, _⟩ | ⟨_, forgot, rfl, _⟩⟩ := shown
    · obtain ⟨target, early, stage, record⟩ := reached.arp_stage medium
      obtain ⟨result, readback⟩ := stack_learn_neighbour4_call (stack_learn_neighbour4_unlimited ran)
      have sameWide : (unlimitedStack out).link = (unlimitedStack state.ifaceState.stack).link := by
        exact congrArg (LinkLayerTop.limited core.num.Usize.MAX) same
      change fictionet_layer_link.Link.learn p.link.mem (unlimitedStack state.ifaceState.stack).link
        address mac state.ifaceState.stack.last_now .Yes .Told = ok (result, (unlimitedStack out).link) at readback
      rw [sameWide] at readback
      exact .inr (notLearned_of_ethernet_readback reached holds starts records places medium early stage
        record.1 (by exact record.2) readback)
    · exact .inl (List.mem_map_of_mem (f := linkEventOf)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))

#print axioms learned_or_refused_of_arp_record
#print axioms LowerKept.of_left_out
#print axioms notLearned_of_ethernet_readback
#print axioms notLearned_of_prior_arp_refusal

end StackAcceptJoin
