import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Effect.InterfaceLists
import StackProofs.Top.Accept.GivenHeld
import StackProofs.Top.Accept.GroupsHeld
import StackProofs.Top.Accept.LimitKept
import StackProofs.Top.Accept.ProgramSetKept

/-! # The reads of what the program set at every call of every trace

Five arms of `ReadsTrue`: a group joined (`has_group4`, `has_group6`), `any_ip`, the receive limit, and the
lists of addresses and of routes. Each asks that the answer is what the program itself set, as the ledger
has it. `setting_reads_run` says so for the running stack: for a network the public constructor made as
asked, at every call of every trace of public calls, from the ledger of `Replay.nil`, for every ledger a
`Tells` and `Program.after` can give, and for any records.

Arms of `CallShows.reads`; the others are NOT proved here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-! ## A read -/

/-- `has_group4` answers, and yes exactly for a group of the ledger. -/
theorem GroupsHeld.answer4 {im : IpMemory} {s : stackOn! lm im} {groups : List (Bool × Nat)} (held : GroupsHeld s.ip groups)
    (group : U32) : ∃ joined, Stack.has_group4 lm.mem im.mem s group = ok joined ∧
      (joined = true ↔ (false, group.val) ∈ groups) := by
  unfold Stack.has_group4 fictionet_layer_ip.Host.has_group4
  obtain ⟨joined, run, member, -⟩ := IpLayerMulticast.has_group4_rfc s.ip.host.groups4.to_slice s.ip.host.groups4_len
    group (by simpa [Array.to_slice, Slice.length] using held.room4)
  refine ⟨joined, by simpa only [lift, Std.bind_ok] using run, ?_⟩
  rw [member, held.same4]
  constructor
  · intro mem
    obtain ⟨other, there, same⟩ := List.mem_map.mp mem
    exact ⟨other, by simpa [liveGroups4, IpLayerTop.groups4Of, Array.to_slice] using there, congrArg BitVec.toNat same⟩
  · rintro ⟨other, there, same⟩
    obtain rfl : other = group := UScalar.eq_of_val_eq same
    exact List.mem_map_of_mem (by simpa [liveGroups4, IpLayerTop.groups4Of, Array.to_slice] using there)

/-- What a run of `has_group4` answered. -/
theorem GroupsHeld.read4 {im : IpMemory} {s : stackOn! lm im} {groups : List (Bool × Nat)} (held : GroupsHeld s.ip groups)
    {group : U32} {joined : Bool} (ran : Stack.has_group4 lm.mem im.mem s group = ok joined) :
    joined = true ↔ (false, group.val) ∈ groups := by
  obtain ⟨answer, run, member⟩ := held.answer4 group
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact member

/-- `has_group6` answers, and yes exactly for a group of the ledger. -/
theorem GroupsHeld.answer6 {im : IpMemory} {s : stackOn! lm im} {groups : List (Bool × Nat)} (held : GroupsHeld s.ip groups)
    (group : U128) : ∃ joined, Stack.has_group6 lm.mem im.mem s group = ok joined ∧
      (joined = true ↔ (true, group.val) ∈ groups) := by
  unfold Stack.has_group6 fictionet_layer_ip.Host.has_group6
  obtain ⟨joined, run, member, -⟩ := IpLayerMulticast.has_group6_rfc s.ip.host.groups6.to_slice s.ip.host.groups6_len
    group (by simpa [Array.to_slice, Slice.length] using held.room6)
  refine ⟨joined, by simpa only [lift, Std.bind_ok] using run, ?_⟩
  rw [member, held.same6]
  constructor
  · intro mem
    obtain ⟨other, there, same⟩ := List.mem_map.mp mem
    exact ⟨other, by simpa [liveGroups6, IpLayerTop.groups6Of, Array.to_slice] using there, congrArg BitVec.toNat same⟩
  · rintro ⟨other, there, same⟩
    obtain rfl : other = group := UScalar.eq_of_val_eq same
    exact List.mem_map_of_mem (by simpa [liveGroups6, IpLayerTop.groups6Of, Array.to_slice] using there)

/-- What a run of `has_group6` answered. -/
theorem GroupsHeld.read6 {im : IpMemory} {s : stackOn! lm im} {groups : List (Bool × Nat)} (held : GroupsHeld s.ip groups)
    {group : U128} {joined : Bool} (ran : Stack.has_group6 lm.mem im.mem s group = ok joined) :
    joined = true ↔ (true, group.val) ∈ groups := by
  obtain ⟨answer, run, member⟩ := held.answer6 group
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact member

/-! ## A call -/

/-- The stack holds what the ledger says the program set. -/
structure SettingsHeld (state : p.State) (g : Program) : Prop where
  limit : LimitHeld state g
  anyIp : g.anyIp = state.ifaceState.stack.ip.host.config.any_ip
  groups : GroupsHeld state.ifaceState.stack.ip g.groups
  given : GivenHeld state.ifaceState.cx g

/-- `any_ip` is off when the stack is made. -/
private theorem any_ip_start {initial : p.State} {start : PublicNetStart p initial} {m : PublicModel p}
    (made : p.InitialModel start m) (reached : PublicReached p initial m) :
    initial.ifaceState.stack.ip.host.config.any_ip = false := by
  obtain ⟨c, _, _, _, _, st, held⟩ := reached.lower.lower.ip
  obtain ⟨_, _, -, -, cfg⟩ := made.ipCfg
  have fresh := ipNativeRoutedRuns_nil_inv (made.ipLog ▸ held.runsInit)
  have native : initial.ifaceState.stack.ip.host.config.any_ip = c.any_ip :=
    congrArg (·.any_ip) held.inv.cfgEq
  have model : c.any_ip = st.anyIp := congrArg (·.any_ip) held.cfgBase
  rw [native, model, fresh.1.2.1, cfg]
  rfl

theorem SettingsHeld.start {initial : p.State} {o : Offsets} {s : Settings} {start : PublicNetStart p initial}
    {m : PublicModel p} (asked : MadeAsAsked o start s) (made : p.InitialModel start m)
    (reached : PublicReached p initial m) : SettingsHeld initial { limit := s.receiveLimit, now := s.started } where
  limit := LimitHeld.start asked made
  anyIp := (any_ip_start made reached).symm
  groups := GroupsHeld.start made reached
  given := GivenHeld.start start rfl rfl

/-- The groups of the ledger are the ones IP is in after every public call. -/
private theorem groups_step {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {groups : List (Bool × Nat)} (held : GroupsHeld before.ifaceState.stack.ip groups) (call : PublicCall p before after) :
    GroupsHeld after.ifaceState.stack.ip (groupsAfter groups (shownBy call)) := by
  by_cases other : ∀ change answer, shownBy call ≠ .group change answer
  · obtain ⟨live4, live6, len4, len6⟩ := PublicCall.keeps_groups call reached other
    have stays : groupsAfter groups (shownBy call) = groups := by
      unfold groupsAfter
      split <;> first | rfl | exact absurd ‹_› (other _ _)
    rw [stays]
    obtain ⟨room4, room6, once4, once6, same4, same6⟩ := held
    constructor <;> simp only [live4, live6, len4, len6] <;> assumption
  · cases call <;> simp only [shownBy, ne_eq, ProgramCall.group.injEq, reduceCtorEq, not_false_eq_true,
      implies_true, not_true_eq_false] at other
    case joinGroup4 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
      exact held.group reached (call := .join4 group) took
    case joinGroup6 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
      exact held.group reached (call := .join6 group) took
    case leaveGroup4 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
      exact held.group reached (call := .leave4 group) took
    case leaveGroup6 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
      exact held.group reached (call := .leave6 group) took

/-- **After every public call** the stack holds what the ledger says. -/
theorem SettingsHeld.step {before after : p.State} {m : PublicModel p} {call : PublicCall p before after}
    (reached : PublicReached p before m) {o : Offsets} {s : Settings} {r r' more : Records} {g told : Program}
    {step : Step} {tcpNow : Nat} (held : SettingsHeld before g) (shown : StepOf call step)
    (tells : TellsOne o s r more g told step) : SettingsHeld after (told.after o s step r' more tcpNow) where
  limit := LimitHeld.step reached held.limit shown tells
  anyIp := by
    have native := PublicCall.any_ip_after call reached
    have same : told.anyIp = g.anyIp := congrArg (·.2.1) tells.settings
    rw [← shown.said, ← held.anyIp, ← same] at native
    exact native.symm
  groups := by
    show GroupsHeld _ (groupsAfter told.groups step.call)
    rw [tells.groups, shown.said]
    exact groups_step reached held.groups call
  given := held.given.step shown tells

/-- The five arms: what the read answers is what the ledger `g` has. -/
structure SettingReadsTrue (o : Offsets) (s : Settings) (g : Program) (step : Step) : Prop where
  group : ∀ r v6 group joined, step.call = .reads (.group v6 group joined) →
    ReadsTrue o s r g step (.group v6 group joined)
  anyIp : ∀ r on, step.call = .reads (.anyIp on) → ReadsTrue o s r g step (.anyIp on)
  receiveLimit : ∀ r limit, step.call = .reads (.receiveLimit limit) → ReadsTrue o s r g step (.receiveLimit limit)
  addresses : ∀ r list, step.call = .reads (.addresses list) → ReadsTrue o s r g step (.addresses list)
  routes : ∀ r list, step.call = .reads (.routes list) → ReadsTrue o s r g step (.routes list)

theorem SettingsHeld.readsTrue {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
    {g : Program} {step : Step} (held : SettingsHeld before g) (shown : StepOf call step) :
    SettingReadsTrue o s g step where
  group := by
    intro r v6 group joined said
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.group.injEq, reduceCtorEq] at said
    case hasGroup4 ran => obtain ⟨rfl, rfl, rfl⟩ := said; exact held.groups.read4 ran
    case hasGroup6 ran => obtain ⟨rfl, rfl, rfl⟩ := said; exact held.groups.read6 ran
  anyIp := by
    intro r on said
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.anyIp.injEq, reduceCtorEq] at said
    case readAnyIp ran => subst said; exact (Library.ok_inj ran).symm.trans held.anyIp.symm
  receiveLimit := by
    intro r limit said
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.receiveLimit.injEq, reduceCtorEq] at said
    case readReceiveLimit ran => subst said; exact (Library.ok_inj ran).symm.trans held.limit.symm
  addresses := by
    intro r list said
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.addresses.injEq, reduceCtorEq] at said
    case readIpAddrs answer ran =>
      subst said
      obtain ⟨_, read, same⟩ := IpGiven.given_addrs_as_slice before.ifaceState.cx.given_addrs
      obtain rfl := Library.ok_inj (read.symm.trans ran)
      exact same.trans held.given.addresses
  routes := by
    intro r list said
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.routes.injEq, reduceCtorEq] at said
    case readRoutes answer ran =>
      subst said
      obtain ⟨_, read, same⟩ := IpGiven.given_routes_as_slice before.ifaceState.cx.given_routes
      obtain rfl := Library.ok_inj (read.symm.trans ran)
      exact same.trans held.given.routes

/-! ## A trace -/

/-- The arms at every call of the trace from the ledger `g`: for every step the call shows the arms
hold, and then from every ledger a `Tells` and `Program.after` can give for that step. -/
def SettingReadsFrom (o : Offsets) (s : Settings) :
    {before after : p.State} → PublicTrace p before after → Program → Prop
  | _, _, .nil _, _ => True
  | _, _, .cons call rest, g =>
    ∀ step, StepOf call step → SettingReadsTrue o s g step ∧
      ∀ (told : Program) (r r' more : Records) (tcpNow : Nat), TellsOne o s r more g told step →
        SettingReadsFrom o s rest (told.after o s step r' more tcpNow)

theorem setting_reads_from (o : Offsets) (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p} {g : Program}, PublicReached p before m → SettingsHeld before g →
      SettingReadsFrom o s calls g := by
  induction calls with
  | nil => intros; trivial
  | cons call rest ih =>
    intro m g reached held step shown
    obtain ⟨next, seen, valid, there⟩ := public_call_steps call reached
    exact ⟨held.readsTrue shown, fun told r r' more tcpNow tells => ih there (held.step reached shown tells)⟩

/-- **The reads of what the program set, for the running stack.** A network the public constructor made as
asked with the settings `s`, and any trace of public calls from it, from the ledger of `Replay.nil`. -/
theorem setting_reads_run {o : Offsets} {s : Settings} {initial final : p.State} {start : PublicNetStart p initial}
    (made : MadeAsAsked o start s) (calls : PublicTrace p initial final) :
    SettingReadsFrom o s calls { limit := s.receiveLimit, now := s.started } := by
  obtain ⟨m, model, reached⟩ := public_net_constructed_reached start
  exact setting_reads_from o s calls reached (SettingsHeld.start made model reached)

#print axioms SettingsHeld.step
#print axioms setting_reads_run

end StackAccept
