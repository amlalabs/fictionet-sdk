import IpLayer.Top.Form.MarkedAddresses
import LinkLayer.Top.AssignedKept
import StackProofs.Top.Accept.BelowCrossed
import StackProofs.Top.Accept.IpHeldStep
import StackProofs.Top.Accept.LinkAsked
import StackProofs.Top.Glue.PollReportsRest

/-! # An IPv6 address that IP has as assigned is assigned at Link

On Ethernet, between two calls (`AssignedStand`): Link owes IP no report that an address is assigned, and each address that
IP has marked as assigned is so at Link. IP marks one only by a report of Link that it takes in the call
(`report_crossed`), and Link reports only what it assigned. No request in the call is about a marked address
(`spares_marked`): a configuration takes back only what it leaves out and asks only for what Link did not hold. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines.Calls
open IpLayerTop LinkLayerForm LinkLayerState LinkLayerTop StackJoinParts StackGlue.Poll StackAccept
open FictionetSpec.Ip (natBytes)

set_option autoImplicit false

namespace StackAcceptJoin

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)} {a : U128}

/-- The address `a` is assigned at Link. -/
def LinkAssigned (link : p.link.State) (a : U128) : Prop := ∃ own ∈ givenOwn link, own.address = a ∧ own.state = .Assigned

structure AssignedStand (state : p.State) (m : PublicModel p) : Prop where
  told : ∀ a, ¬ AssignedOwed state.ifaceState.stack.link a
  assigned : ∀ st, IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog st →
    ∀ a : U128, Marked st.q.six (natBytes 16 a.val) → LinkAssigned state.ifaceState.stack.link a

/-- A report that an address is assigned, taken by IP in a call, is one Link handed up in it. -/
private theorem report_crossed (before_ : PublicReached p before m) (after_ : PublicReached p after next)
    (follows : m.Follows seen next)
    (took : .linkAddress (.assigned (natBytes 16 a.val)) ∈
      (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedBelow m.base.ipCfg)) :
    toldAssigned (ip6Of a) ∈ (PublicObservation.linkSteps seen).flatMap (linkConfigRfc m.base.linkCfg).up := by
  obtain ⟨x, _, is, _, made, reads⟩ := below_crossed before_ after_ follows took
  rcases x with ((_ | _ | _) | report | _ | _) | _ <;> try cases is
  cases report with
  | Assigned b =>
    obtain rfl : a = b := UScalar.eq_of_val_eq (IpLayerWire.natBytes16_inj _ _ (by scalar_tac) (by scalar_tac)
      (StackBoundary.AddressReport.assigned.inj (FictionetSpec.Ip.Host.Whole.Below.linkAddress.inj is)))
    subst reads
    rw [toldAssigned, ip6Of_toList]
    exact made
  | _ => cases is

variable {given : p.Iface} {mid : PublicModel p} {taking : List (PublicObservation p)}
  {cidrs : Slice fictionet_core.addresses.Cidr}

/-- Taking a list of addresses marks none: IP takes no report in it. -/
private theorem marked_before (gave : AddressesGiven before.ifaceState cidrs true given m mid taking)
    (gives : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (true, given)) {st st' : IpEvolvedState}
    (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep m.base.ipCfg) (PublicObservation.ipSteps taking) st')
    {a : List UInt8} (marked : Marked st'.q.six a) : Marked st.q.six a := by
  refine (marked_of_runs runs marked).resolve_right fun told => ?_
  rcases gave.ipShown gives with ⟨-, none_⟩ | ⟨-, _, _, one⟩
  · rw [none_] at told; cases told
  · rw [one] at told; exact nomatch (show _ ∈ ([] : List FictionetSpec.Ip.Host.Whole.Below) from told)

/-- No event that Link logs when a list is taken is a request about an address that IP has marked after it. -/
private theorem spares_marked (stand : AssignedStand before m) (reached : PublicReached p before m)
    (there : PublicReached p (before.withIface given) mid)
    (gave : AddressesGiven before.ifaceState cidrs true given m mid taking)
    (gives : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (true, given))
    (held : HeldIn given.stack.ip (heldBy given.cx.addressing)) {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix mid.ipLog st)
    (marked : Marked st.q.six (natBytes 16 a.val)) : ∀ e ∈ PublicObservation.linkSteps taking, Spares (ip6Of a) e := by
  have follows := gave.follows
  intro e here asked is
  cases e with
  | normal own => exact nomatch (request6_of_normal there follows here ⟨own, rfl⟩).symm.trans is
  | directRequest6 =>
    cases is
    obtain ⟨_, _, _, logged, adds, -⟩ := gave.adds gives here
    have there_ : a ∈ (requested6 given.cx.addressing).map (·.address) := by
      have now := (reached_ip there).in_force (by rw [follows.base]; exact runs)
      obtain ⟨entry, inside, named, -⟩ := marked
      obtain ⟨e, same, shown⟩ := ((heldIn_rules now.addresses4 now.addresses6).1 held).sixes _ (List.mem_map_of_mem inside)
      obtain ⟨cidr, asks, is⟩ := List.mem_map.mp shown
      refine List.mem_map.mpr ⟨cidr, asks, UScalar.eq_of_val_eq ((congrArg Prod.fst is).trans ?_)⟩
      exact IpLayerWire.natBytes16_inj _ _ (by scalar_tac) (by scalar_tac) ((congrArg Prod.fst same).trans named)
    have held_ : a ∈ heldAddrs6 before.ifaceState.stack.link := by
      rw [follows.ipLog] at runs
      obtain ⟨_, was, more⟩ := LinkLayerProgress.runs_split_append runs
      obtain ⟨own, inside, same, -⟩ := stand.assigned _ was a (marked_before gave gives more marked)
      exact List.mem_map.mpr ⟨own, inside, same⟩
    obtain ⟨b, ⟨rfl, -, absent⟩ | ⟨rfl, left, -⟩⟩ := adds.requests6 reached.lower.called logged
    · exact ⟨fun same => absent (bytes16_inj (same.trans (ip6Of_toList a)) ▸ held_), rfl⟩
    · exact fun same => left (bytes16_inj (same.trans (ip6Of_toList a)) ▸ there_)
  | _ => cases is

/-- A new network: Link has only seen time pass, and IP has no address. -/
theorem AssignedStand.of_start {start : PublicNetStart p before} (made : p.InitialModel start m)
    (reached : PublicReached p before m) (ethernet : m.base.medium = .Ethernet) : AssignedStand before m where
  told a owed := by
    obtain ⟨_, runs, _, reads⟩ := reached.link_reads (reached.lower.medium.trans ethernet)
    have owed := (reads.told6 a).mpr owed
    rw [owedUp_of_only_ticks made.linkStart.ticks runs] at owed
    cases owed
  assigned st runs a marked := by
    rw [made.ipLog] at runs
    generalize none_ : ([] : List IpNativeRoutedEv) = log at runs
    cases runs with
    | nil init =>
      obtain ⟨_, -, -, -, -, -, -, ⟨six, -⟩, -⟩ := init
      obtain ⟨_, inside, -⟩ := marked
      rw [six] at inside
      cases inside
    | _ => simp at none_

/-- **An address that IP has marked at some event of a call is assigned at Link after it**, if no event that Link logs in the
call is a request about it. -/
theorem AssignedStand.carried (stand : AssignedStand before m) (reached : PublicReached p before m)
    (there : PublicReached p after next) (follows : m.Follows seen next) (ethernet : m.base.medium = .Ethernet)
    {past later : List IpNativeRoutedEv} (split : PublicObservation.ipSteps seen = past ++ later) {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix (m.ipLog ++ past) st)
    (marked : Marked st.q.six (natBytes 16 a.val)) (spares : ∀ e ∈ PublicObservation.linkSteps seen, Spares (ip6Of a) e) :
    LinkAssigned after.ifaceState.stack.link a := by
  obtain ⟨cs, first, _, reads⟩ := reached.link_reads (reached.lower.medium.trans ethernet)
  obtain ⟨cs', last, _, reads'⟩ := there.link_reads (there.lower.medium.trans (follows.base ▸ ethernet))
  rw [follows.base, follows.linkLog] at last
  obtain ⟨_, was, more⟩ := LinkLayerProgress.runs_split_append runs
  obtain ⟨mid, first', rest⟩ := LinkLayerProgress.runs_split_append last
  have same := (linkConfigRuns_agree first first').2
  refine (reads'.assigned6 a).mp (assigned_of_runs rest ?_ ?_ ?_ spares ?_)
  · exact linkConfigRuns_ownNodup first'
  · rw [LinkLayerProgress.Untimed, ← same.own_eq]; exact reads.untimed
  · intro owed
    rw [← same.owedUp_perm.mem_iff, toldAssigned, ip6Of_toList, reads.told6] at owed
    exact (stand.told a owed).elim
  · refine (marked_of_runs more marked).imp (fun marked => ?_)
      fun took => report_crossed reached there follows (by rw [split, List.flatMap_append]; exact List.mem_append_left _ took)
    rw [_root_.Link.Calls.NdState.assigned, ← same.own_eq]
    exact (reads.assigned6 a).mpr (stand.assigned _ was a marked)

/-- Taking a list of addresses keeps it. -/
private theorem AssignedStand.taken (stand : AssignedStand before m) (reached : PublicReached p before m)
    (there : PublicReached p (before.withIface given) mid)
    (gave : AddressesGiven before.ifaceState cidrs true given m mid taking)
    (gives : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (true, given))
    (held : HeldIn given.stack.ip (heldBy given.cx.addressing)) (ethernet : m.base.medium = .Ethernet) :
    AssignedStand (before.withIface given) mid where
  told := reached.given_owes_no_report ethernet stand.told gives
  assigned st runs a marked := by
    have follows := gave.follows
    rw [follows.base] at runs
    exact stand.carried reached there follows ethernet (List.append_nil _).symm (follows.ipLog ▸ runs) marked
      (spares_marked stand reached there gave gives held runs marked)

theorem AssignedStand.step {call : PublicCall p before after} (stand : AssignedStand before m)
    (reached : PublicReached p before m) (there : PublicReached p after next) (follows : m.Follows seen next)
    (saw : call.Saw m next seen) (held : HeldIn before.ifaceState.stack.ip (heldBy before.ifaceState.cx.addressing))
    (ethernet : m.base.medium = .Ethernet) : AssignedStand after next where
  told := call.owes_no_report reached ethernet stand.told
  assigned st runs a marked := by
    by_cases accepted : ∃ asked, shownBy call = .addresses asked true
    · obtain ⟨_, accepted⟩ := accepted
      cases call <;> simp only [shownBy, ProgramCall.addresses.injEq, reduceCtorEq] at accepted
      obtain ⟨-, rfl⟩ := accepted
      obtain ⟨_, _, _, _, gives, gave, rfl, ⟨no, -⟩ | ⟨-, told⟩⟩ := saw.addresses
      · cases no
      have stand := stand.taken reached told.reached gave gives (set_ip_addrs_held reached gives fun _ => held) ethernet
      have follows := told.follows
      rw [follows.base] at runs
      exact stand.carried told.reached there follows (gave.follows.base ▸ ethernet) (List.append_nil _).symm
        (follows.ipLog ▸ runs) marked fun e here asked is =>
          nomatch (request6_of_normal there follows here (told.kept.linkNormal e here)).symm.trans is
    · rw [follows.base] at runs
      refine stand.carried reached there follows ethernet (List.append_nil _).symm (follows.ipLog ▸ runs) marked
        fun e here asked is => ?_
      cases e with
      | normal own => exact nomatch (request6_of_normal there follows here ⟨own, rfl⟩).symm.trans is
      | directRequest6 => exact (accepted (address_event_given there follows saw here trivial).1).elim
      | _ => cases is

/-- An IPv6 address that the host of the rules holds is one that IP has marked as assigned. -/
theorem marked_of_own6 (reached : PublicReached p before m) {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog st)
    (own : (st.hostConfig m.base.ipCfg).own6 (natBytes 16 a.val) = true) : Marked st.q.six (natBytes 16 a.val) := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
  obtain ⟨-, -, -, -, -, -, six⟩ := ipNativeRoutedRuns_det runs at_.runsInit
  obtain ⟨cidr, here, same⟩ := List.any_eq_true.mp own
  rw [six, at_.inv.six.held_assigned, ← six] at here
  exact marked_of_assigned ⟨cidr, List.mem_of_mem_take here, (beq_iff_eq.mp same).symm⟩

/-- **An IPv6 address that the host of the rules holds is assigned at Link.** -/
theorem AssignedStand.of_own6 (stand : AssignedStand before m) (reached : PublicReached p before m) {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog st)
    (own : (st.hostConfig m.base.ipCfg).own6 (natBytes 16 a.val) = true) : LinkAssigned before.ifaceState.stack.link a :=
  stand.assigned _ runs a (marked_of_own6 reached runs own)

end StackAcceptJoin
