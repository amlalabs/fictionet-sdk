import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.GroupsKept
import StackProofs.Top.Accept.GroupsHeld
import StackProofs.Top.Accept.SettingsTold

/-! # The reads of the groups joined (row 50 of #865) at every call of every trace

`ReadsTrue` asks of `has_group4` and `has_group6` that they answer yes exactly for a group the program is
in: one it joined and has not left (`groupsAfter`). `group_reads_run` says so for the running stack: for
a network the public constructor made, at every call of every trace of public calls, from the ledger of
`Replay.nil`, for every ledger a `Tells` and `Program.after` can give, and for any records.

Arms of `CallShows.reads`; the others are NOT proved here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-! ## A read -/

/-- `has_group4` answers yes exactly for a group of the ledger. -/
theorem GroupsHeld.read4 {R MB : Usize} {s : Stack R MB} {groups : List (Bool × Nat)} (held : GroupsHeld s.ip groups)
    {group : U32} {joined : Bool} (ran : Stack.has_group4 s group = ok joined) :
    joined = true ↔ (false, group.val) ∈ groups := by
  unfold Stack.has_group4 fictionet_layer_ip.Host.has_group4 at ran
  obtain ⟨answer, run, says, -⟩ := IpLayerMulticast.has_group4_rfc s.ip.host.groups4.to_slice s.ip.host.groups4_len
    group (by simpa [Array.to_slice, Slice.length] using held.room4)
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  rw [says, held.same4]
  constructor
  · intro mem
    obtain ⟨other, there, same⟩ := List.mem_map.mp mem
    exact ⟨other, there, congrArg BitVec.toNat same⟩
  · rintro ⟨other, there, same⟩
    obtain rfl : other = group := UScalar.eq_of_val_eq same
    exact List.mem_map_of_mem there

/-- `has_group6` answers yes exactly for a group of the ledger. -/
theorem GroupsHeld.read6 {R MB : Usize} {s : Stack R MB} {groups : List (Bool × Nat)} (held : GroupsHeld s.ip groups)
    {group : U128} {joined : Bool} (ran : Stack.has_group6 s group = ok joined) :
    joined = true ↔ (true, group.val) ∈ groups := by
  unfold Stack.has_group6 fictionet_layer_ip.Host.has_group6 at ran
  obtain ⟨answer, run, says, -⟩ := IpLayerMulticast.has_group6_rfc s.ip.host.groups6.to_slice s.ip.host.groups6_len
    group (by simpa [Array.to_slice, Slice.length] using held.room6)
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  rw [says, held.same6]
  constructor
  · intro mem
    obtain ⟨other, there, same⟩ := List.mem_map.mp mem
    exact ⟨other, there, congrArg BitVec.toNat same⟩
  · rintro ⟨other, there, same⟩
    obtain rfl : other = group := UScalar.eq_of_val_eq same
    exact List.mem_map_of_mem there

/-! ## A call -/

/-- **After every public call** the groups of the ledger are the ones IP is in. -/
theorem GroupsHeld.step {before after : p.State} {m : PublicModel p} {call : PublicCall p before after}
    (reached : PublicReached p before m) {o : Offsets} {s : Settings} {r r' more : Records} {g told : Program}
    {step : Step} {tcpNow : Nat} (held : GroupsHeld before.ifaceState.stack.ip g.groups) (shown : StepOf call step)
    (tells : Tells o s r more g told step) :
    GroupsHeld after.ifaceState.stack.ip (told.after o s step r' more tcpNow).groups := by
  show GroupsHeld _ (groupsAfter told.groups step.call)
  rw [tells.groups, shown.said]
  by_cases other : ∀ change answer, shownBy call ≠ .group change answer
  · have same := PublicCall.keeps_group_tables call reached other
    obtain ⟨groups4, same⟩ := Prod.mk.inj same
    obtain ⟨len4, same⟩ := Prod.mk.inj same
    obtain ⟨groups6, len6⟩ := Prod.mk.inj same
    have stays : groupsAfter g.groups (shownBy call) = g.groups := by
      unfold groupsAfter
      split <;> first | rfl | exact absurd ‹_› (other _ _)
    rw [stays]
    obtain ⟨room4, room6, once4, once6, same4, same6⟩ := held
    constructor <;> simp only [liveGroups4, liveGroups6, groups4, groups6, len4, len6] <;> assumption
  · cases call <;> simp only [shownBy, ne_eq, ProgramCall.group.injEq, reduceCtorEq, not_false_eq_true,
      implies_true, not_true_eq_false] at other
    case joinGroup4 group answer next ran => exact held.group reached (call := .join4 group) ran
    case joinGroup6 group answer next ran => exact held.group reached (call := .join6 group) ran
    case leaveGroup4 group answer next ran => exact held.group reached (call := .leave4 group) ran
    case leaveGroup6 group answer next ran => exact held.group reached (call := .leave6 group) ran

/-- A read of a group in the step answers what the ledger `g` has. -/
def GroupReadTrue (o : Offsets) (s : Settings) (g : Program) (step : Step) : Prop :=
  ∀ (r : Records) (v6 : Bool) (group : Nat) (joined : Bool), step.call = .reads (.group v6 group joined) →
    ReadsTrue o s r g step (.group v6 group joined)

theorem GroupsHeld.readTrue {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
    {g : Program} {step : Step} (held : GroupsHeld before.ifaceState.stack.ip g.groups) (shown : StepOf call step) :
    GroupReadTrue o s g step := by
  intro r v6 group joined said
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.group.injEq, reduceCtorEq] at said
  case hasGroup4 ran => obtain ⟨rfl, rfl, rfl⟩ := said; exact held.read4 ran
  case hasGroup6 ran => obtain ⟨rfl, rfl, rfl⟩ := said; exact held.read6 ran

/-! ## A trace -/

/-- The two arms at every call of the trace from the ledger `g`: for every step the call shows, and then
from every ledger a `Tells` and `Program.after` can give for that step. -/
def GroupReadsFrom (o : Offsets) (s : Settings) :
    {before after : p.State} → PublicTrace p before after → Program → Prop
  | _, _, .nil _, _ => True
  | _, _, .cons call rest, g =>
    ∀ step, StepOf call step → GroupReadTrue o s g step ∧
      ∀ (told : Program) (r r' more : Records) (tcpNow : Nat), Tells o s r more g told step →
        GroupReadsFrom o s rest (told.after o s step r' more tcpNow)

theorem group_reads_from (o : Offsets) (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p} {g : Program}, PublicReached p before m →
      GroupsHeld before.ifaceState.stack.ip g.groups → GroupReadsFrom o s calls g := by
  induction calls with
  | nil => intros; trivial
  | cons call rest ih =>
    intro m g reached held step shown
    obtain ⟨next, seen, valid, there⟩ := public_call_steps call reached
    exact ⟨held.readTrue shown, fun told r r' more tcpNow tells => ih there (held.step reached shown tells)⟩

/-- **The reads of the groups joined, for the running stack.** A network the public constructor made and
any trace of public calls from it, from the ledger of `Replay.nil`. -/
theorem group_reads_run (o : Offsets) (s : Settings) {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) :
    GroupReadsFrom o s calls { limit := s.receiveLimit, now := s.started } := by
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  exact group_reads_from o s calls reached (GroupsHeld.start made reached)

#print axioms GroupsHeld.step
#print axioms group_reads_run

end StackAccept
