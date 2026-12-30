import IpLayer.Top.Form.KeptMarks
import LinkLayer.Top.BareTold
import LinkLayer.Top.Constants
import StackProofs.Top.Accept.AddressesShown
import StackProofs.Top.Accept.BelowCrossed
import StackProofs.Top.Accept.CommitsAsked
import StackProofs.Top.Accept.LinkAsked
import StackProofs.Top.Accept.RunStepsShown
import StackProofs.Top.Accept.SourceHeldNow
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.PollConfigureRequestsFew
import StackProofs.Top.Glue.PollNetTraceLinkStage
import StackProofs.Top.Glue.PollPublicPollJoinCalls

/-! # On bare IP the host has each IPv6 address that Link has

Link tests no address there and tells IP of each one it assigns (`LinkLayerForm.bare_passed`). So between two calls no
report waits, and IP has each address of Link marked as assigned (`BareStand`). A new list of addresses is the only call
that asks Link for one: IP is configured with the list first, and the pull that ends the call hands up the reports.
What crosses from Link in a call IP takes (`report_taken`), and no configuration takes a mark off (`marked_after`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines.Calls
open IpLayerTop LinkLayerForm LinkLayerState StackGlue.Poll StackAccept
open FictionetSpec.Ip (natBytes)
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAcceptJoin

variable {p : PublicProfile} {before after state : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {a : U128} {st : IpEvolvedState} {cs : LinkConfigState}

private abbrev LinkRuns (m : PublicModel p) : LinkConfigState → Prop :=
  Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog

private abbrev IpRuns (m : PublicModel p) : IpEvolvedState → Prop :=
  IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog

/-- IP has each address of Link marked as assigned, or the report that it is waits in Link. -/
private def MarkedOrOwed (state : p.State) (m : PublicModel p) : Prop :=
  ∀ st cs, IpRuns m st → LinkRuns m cs → ∀ a ∈ heldAddrs6 state.ifaceState.stack.link,
    AllMarked st.q.six (natBytes 16 a.val) ∨ toldAssigned (ip6Of a) ∈ cs.state.nd.owedUp

/-- What stands between two calls on bare IP. -/
structure BareStand (state : p.State) (m : PublicModel p) : Prop where
  untested : Untested m.base.linkCfg
  rests : ∀ cs, Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs →
    cs.state.nd.owedUp = []
  marked : ∀ st, IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog st →
    ∀ a ∈ heldAddrs6 state.ifaceState.stack.link, AllMarked st.q.six (natBytes 16 a.val)

private theorem bare_link (reached : PublicReached p state m) (bare : m.base.medium = .Ip) :
    BareIpLogRel True m.base.linkCfg (unlimitedStack state.ifaceState.stack).link m.linkLog m.linkEvents :=
  reached.lower.bare_link (reached.lower.medium.trans bare)

private theorem link_runs (reached : PublicReached p state m) (bare : m.base.medium = .Ip) : ∃ cs, LinkRuns m cs :=
  (bare_link reached bare).reads.imp fun _ => And.left

/-- The addresses of Link are those of its rules. -/
private theorem held_iff (reached : PublicReached p state m) (bare : m.base.medium = .Ip) (runs : LinkRuns m cs) :
    a ∈ heldAddrs6 state.ifaceState.stack.link ↔ ∃ o ∈ cs.state.nd.own, o.address = ip6Of a :=
  (bare_link reached bare).own6_iff runs

/-- A table with the addresses of an interface that shows `a` has it. -/
private theorem configured_of {six : Whole.Six} {addressing : iface.Addressing}
    (cidrs : six.configured.map (·.cidr) = (requested6 addressing).map IpLayerSend.cidr6Of)
    (asked : a ∈ (requested6 addressing).map (·.address)) : Configured six (natBytes 16 a.val) := by
  obtain ⟨cidr, there, rfl⟩ := List.mem_map.mp asked
  have there := List.mem_map_of_mem (f := IpLayerSend.cidr6Of) there
  rw [← cidrs] at there
  obtain ⟨entry, inside, is⟩ := List.mem_map.mp there
  exact ⟨entry, inside, congrArg Prod.fst is⟩

/-- IP is configured with each address of Link. -/
private theorem configured_held (reached : PublicReached p state m) (runs : IpRuns m st)
    (held : a ∈ heldAddrs6 state.ifaceState.stack.link) : Configured st.q.six (natBytes 16 a.val) :=
  configured_of (((reached_ip reached).in_force runs).addresses6.trans reached.lower.held.configured6)
    ((reached.lower.held.link.addrs6 a).mp held)

/-- **A report that an address is assigned**, that Link hands up in a call, IP takes in it. -/
private theorem report_taken (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next)
    (handed : toldAssigned (ip6Of a) ∈ (PublicObservation.linkSteps seen).flatMap (linkConfigRfc m.base.linkCfg).up) :
    .linkAddress (.assigned (natBytes 16 a.val)) ∈
      (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedBelow m.base.ipCfg) := by
  obtain ⟨x, reads, taken⟩ := up_crossed reached there follows handed
  obtain ⟨b, rfl, same⟩ : ∃ b, x = .record (.Address (.Assigned b)) ∧ (ip6Of a).toList = bytes16 b := by
    rcases x with (packet | report | _ | _) | _ <;> try cases reads
    · cases packet <;> cases reads
    · cases report with
      | Assigned b => exact ⟨b, rfl, StackBoundary.AddressReport.assigned.inj (_root_.Link.Calls.Up.report.inj reads)⟩
      | _ => cases reads
  obtain rfl := eq_of_octets same
  rcases taken with ⟨_, took⟩ | ⟨_, is, left⟩
  · exact took
  · cases is
    obtain ⟨past, later, split⟩ := List.append_of_mem left
    obtain ⟨_, _, _, _, _, _, at_⟩ := there.ipRel.1
    obtain ⟨_, _, log, -, -, busy⟩ := at_.passed.left past _ later split
    obtain ⟨_, _, _, no⟩ := busy fun e inside => there.covered e (log ▸ List.mem_append_left _ inside)
    cases no

/-- On such a link every report that IP takes is that an address is assigned. -/
private theorem only_assigned (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next) (untested : Untested m.base.linkCfg) (runs : LinkRuns next cs)
    {report : StackBoundary.AddressReport}
    (took : .linkAddress report ∈ (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedBelow m.base.ipCfg)) :
    ∃ b, report = .assigned b := by
  obtain ⟨x, _, is, _, handed, reads⟩ := below_crossed reached there follows took
  rcases x with ((_ | _ | _) | shown | _ | _) | _ <;> try cases is
  subst reads
  rw [LinkRuns, follows.base, follows.linkLog] at runs
  obtain none_ | ⟨b, is⟩ := (bare_passed untested idle_init runs).plain _
    (List.mem_append_left _ (by rw [List.flatMap_append]; exact List.mem_append_right _ handed))
  · cases none_
  · cases shown <;> cases is
    exact ⟨_, rfl⟩

/-- **A stretch of a call** in which IP is configured only with the addresses that Link has after it. For an address that
Link did not have before it, no report crosses in it, and Link has a place for each. -/
private theorem MarkedOrOwed.carried (owed : MarkedOrOwed before m) (untested : Untested m.base.linkCfg)
    (bare : m.base.medium = .Ip) (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next)
    (commits : ∀ change, .evolved (.commit change) ∈ PublicObservation.ipSteps seen →
      CommitAsked after.ifaceState.cx.addressing change)
    (fresh : ∀ a ∈ heldAddrs6 after.ifaceState.stack.link, a ∉ heldAddrs6 before.ifaceState.stack.link →
      (∀ report, .linkAddress report ∉ (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedBelow m.base.ipCfg)) ∧
        ∀ cs, LinkRuns m cs → cs.state.nd.owedUp.length + (PublicObservation.linkSteps seen).countP (·.request6.isSome) ≤ 16) :
    MarkedOrOwed after next := by
  intro st' cs' ipRuns linkRuns a held
  have inside := (held_iff there (follows.base ▸ bare) linkRuns).mp held
  have plain {report} (took : Whole.Below.linkAddress report ∈ _) := only_assigned reached there follows untested linkRuns took
  have commits change here := configured_of (commits change here).configured6 ((there.lower.held.shown.1.addrs6 a).mp held)
  rw [LinkRuns, follows.base, follows.linkLog] at linkRuns
  rw [IpRuns, follows.base, follows.ipLog] at ipRuns
  obtain ⟨cs, first, more⟩ := LinkLayerProgress.runs_split_append linkRuns
  obtain ⟨st, was, steps⟩ := LinkLayerProgress.runs_split_append ipRuns
  have passed := bare_passed untested (bare_passed untested idle_init first).idle more
  by_cases old : a ∈ heldAddrs6 before.ifaceState.stack.link
  · have after_ := marked_after steps (configured_held reached was old) (fun _ => plain) commits
    rcases owed st cs was first a old with marked | waits
    · exact .inl (after_ (.inl marked))
    · exact (List.mem_append.mp (passed.waits _ waits)).imp_left fun handed =>
        after_ (.inr (report_taken reached there follows handed))
  · obtain ⟨none_, room⟩ := fresh a held old
    obtain ⟨own, here, named⟩ := inside
    rcases passed.own (room cs first) own here with was | told
    · exact (old ((held_iff reached bare first).mpr ⟨own, was, named⟩)).elim
    · rw [named] at told
      exact .inr ((List.mem_append.mp told).resolve_left fun handed => none_ _ (report_taken reached there follows handed))

/-- With the same addresses at the interface Link has the same. -/
private theorem held_same (reached : PublicReached p before m) (there : PublicReached p after next)
    (same : heldBy after.ifaceState.cx.addressing true = heldBy before.ifaceState.cx.addressing true) :
    a ∈ heldAddrs6 after.ifaceState.stack.link → a ∈ heldAddrs6 before.ifaceState.stack.link := by
  rw [there.lower.held.shown.1.addrs6, reached.lower.held.shown.1.addrs6]
  intro held
  obtain ⟨cidr, here, rfl⟩ := List.mem_map.mp held
  have here := List.mem_map_of_mem (f := fun c : fictionet_layer_ip.Cidr6 => (c.address.val, c.«prefix».val)) here
  change _ ∈ heldBy after.ifaceState.cx.addressing true at here
  rw [same] at here
  obtain ⟨old, here, is⟩ := List.mem_map.mp here
  exact List.mem_map.mpr ⟨old, here, UScalar.eq_of_val_eq (congrArg Prod.fst is)⟩

/-- A new network: Link has only seen time pass, and IP has no address. -/
theorem BareStand.of_start {start : PublicNetStart p before} (made : p.InitialModel start m)
    (reached : PublicReached p before m) (bare : m.base.medium = .Ip) : BareStand before m where
  untested := by
    obtain ⟨_, _, _, -, -, cfg⟩ := made.linkCfg
    rw [cfg, bare]
    exact ⟨rfl, rfl, rfl, congrArg some LinkConstants.default_notices_val⟩
  rests cs runs := owedUp_of_only_ticks made.linkStart.ticks runs
  marked st runs a held := by
    obtain ⟨_, inside, -⟩ := configured_held reached runs held
    rw [made.ipLog] at runs
    generalize none_ : ([] : List IpNativeRoutedEv) = log at runs
    cases runs with
    | nil init =>
      obtain ⟨_, -, -, -, -, -, -, ⟨six, -⟩, -⟩ := init
      rw [six] at inside
      cases inside
    | _ => simp at none_

/-- **It stands after every public call.** -/
theorem BareStand.step {call : PublicCall p before after} (stand : BareStand before m) (reached : PublicReached p before m)
    (there : PublicReached p after next) (follows : m.Follows seen next) (saw : call.Saw m next seen)
    (bare : m.base.medium = .Ip) : BareStand after next := by
  have commits : ∀ change, .evolved (.commit change) ∈ PublicObservation.ipSteps seen →
      CommitAsked after.ifaceState.cx.addressing change := by
    obtain ⟨⟨_, ran⟩, -⟩ := run_step call reached
    rw [← ran.shown.addressing_eq]
    exact commits_asked reached saw ran.shown
  have owed : MarkedOrOwed before m := fun st _ runs _ a held => .inl (stand.marked st runs a held)
  suffices after_ : MarkedOrOwed after next ∧ ∀ cs, LinkRuns next cs → cs.state.nd.owedUp = [] by
    obtain ⟨marked, rests⟩ := after_
    refine ⟨follows.base ▸ stand.untested, rests, fun st runs a held => ?_⟩
    obtain ⟨cs, linkRuns⟩ := link_runs there (follows.base ▸ bare)
    exact (marked st cs runs linkRuns a held).resolve_right (by rw [rests cs linkRuns]; exact List.not_mem_nil)
  by_cases accepted : ∃ asked, shownBy call = .addresses asked true
  · obtain ⟨_, accepted⟩ := accepted
    cases call <;> simp only [shownBy, ProgramCall.addresses.injEq, reduceCtorEq] at accepted
    case setIpAddrs ran =>
    obtain ⟨-, rfl⟩ := accepted
    obtain ⟨given, _, taking, _, gives, gave, rfl, ⟨no, -⟩ | ⟨-, told⟩⟩ := saw.addresses
    · cases no
    have base := gave.follows.base
    rw [told.kept.addressing] at commits
    have marked := owed.carried stand.untested bare reached told.reached gave.follows
      (fun change here => commits change (by rw [PublicObservation.ipSteps_append]; exact List.mem_append_left _ here))
      fun _ _ _ => ⟨fun report took => ?_, fun cs runs => ?_⟩
    rotate_left
    · rcases gave.ipShown gives with ⟨-, none_⟩ | ⟨-, _, _, one⟩
      · rw [none_] at took; cases took
      · rw [one] at took; exact nomatch (show _ ∈ ([] : List Whole.Below) from took)
    · rw [stand.rests cs runs, List.length_nil, Nat.zero_add]
      by_cases none_ : PublicObservation.linkSteps taking = []
      · rw [none_]; exact Nat.zero_le _
      · obtain ⟨_, here⟩ := List.exists_mem_of_ne_nil _ none_
        obtain ⟨_, _, adds, -⟩ := gave.adds gives here
        exact (adds.few_requests6 reached.lower.called).trans (by decide)
    have untested := base.symm ▸ stand.untested
    have bare := (congrArg (·.medium) base).trans bare
    refine ⟨marked.carried untested bare told.reached there told.follows
      (fun change here => nomatch (give_ip_addrs_applies gives).symm.trans (told.kept.commitOfRoutes change here).1)
      fun a held new => (new (held_same told.reached there (congrArg (heldBy · true) told.kept.addressing) held)).elim,
      fun cs runs => (bare_link there ((congrArg (·.medium) told.follows.base).trans bare)).none_waits ?_ runs⟩
    obtain ⟨_, gives', ⟨no, -⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · cases no
    cases Library.ok_inj (gives.symm.trans gives')
    obtain ⟨_, _, _, _, _, ⟨⟨-, pulled⟩, -⟩, _⟩ := public_told_ran (public_poll_step_laws p) told.reached tells
    exact pulled.2
  · have same : heldBy after.ifaceState.cx.addressing true = heldBy before.ifaceState.cx.addressing true := by
      rw [call.addresses_after reached.lower.held.context true]
      split
      · exact absurd ⟨_, ‹_›⟩ accepted
      · rfl
    refine ⟨owed.carried stand.untested bare reached there follows commits
      fun a held new => (new (held_same reached there same held)).elim, fun cs runs => ?_⟩
    rw [LinkRuns, follows.base, follows.linkLog] at runs
    obtain ⟨cs₀, first, more⟩ := LinkLayerProgress.runs_split_append runs
    have few := (bare_passed stand.untested (bare_passed stand.untested idle_init first).idle more).few
    have none_ : (PublicObservation.linkSteps seen).countP (·.request6.isSome) = 0 := List.countP_eq_zero.mpr fun e here => by
      cases e with
      | normal own => rw [request6_of_normal there follows here ⟨own, rfl⟩]; nofun
      | directRequest6 => exact (accepted (address_event_given there follows saw here trivial).1).elim
      | _ => nofun
    rw [stand.rests cs₀ first, none_] at few
    exact List.length_eq_zero_iff.mp (Nat.le_zero.mp few)

/-- **IP has each IPv6 address that the interface shows**, between two calls on bare IP. -/
theorem BareStand.has (stand : BareStand state m) (reached : PublicReached p state m) {s : Settings}
    (ip : s.ip = m.base.ipCfg) {address : Std.Array U8 16#usize}
    (shown : HoldsNow state.ifaceState.cx.addressing (.V6 address)) : IpHas state.ifaceState.stack.ip (.V6 address) := by
  obtain ⟨st, run, -⟩ := reached.controlled
  have run : ControlRun s.ip (ipStart s) m.ipLog st := by unfold ipStart; rw [ip]; exact run.control.any_start
  have runs := ip ▸ ControlRun.runs run
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
  obtain ⟨-, -, -, -, -, -, six⟩ := ipNativeRoutedRuns_det runs at_.runsInit
  have cidrs := ((reached_ip reached).in_force runs).addresses6.trans reached.lower.held.configured6
  obtain ⟨_, among, value⟩ := shown
  obtain ⟨cidr, asked, rfl⟩ := List.mem_map.mp among
  obtain ⟨⟨entry, inside, named⟩, marked⟩ := stand.marked st runs cidr.address
    ((reached.lower.held.shown.1.addrs6 _).mpr (List.mem_map_of_mem asked))
  have few : st.q.six.assigned.length ≤ 4 := by
    refine (assigned_le _).trans ?_
    rw [← List.length_map, cidrs, List.length_map]
    exact (List.length_take_le ..).trans reached.lower.held.fits.six
  have places : state.ifaceState.stack.ip.host.address_limits.2 = 4#usize := congrArg (·.1.2) reached.lower.table_limits
  have held : entry.cidr ∈ st.q.six.held := by
    rw [six, at_.inv.six.held_assigned, places, ← six, List.take_of_length_le (i := min 4 _) (few.trans (by decide))]
    exact six_assigned_mem.mpr ⟨entry, inside, marked entry inside named, rfl⟩
  refine (ipHas_six reached ip run address).mpr (List.any_eq_true.mpr ⟨_, held, beq_iff_eq.mpr ?_⟩)
  rw [named]
  exact (IpLayerWire.u128_from_be_bytes_wire address).symm.trans (congrArg (natBytes 16) value.symm)

#print axioms BareStand.of_start
#print axioms BareStand.step
#print axioms BareStand.has

end StackAcceptJoin
