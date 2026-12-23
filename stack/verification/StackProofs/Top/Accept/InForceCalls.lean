import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

/-! # What a call asked is in force after it (`InForce` of #865, row 49), but for the polls

`any_ip`, the reassembly timeout and the hardware address are in force from the call that set them.
Every other call that is no poll asks nothing of `InForce`.

NOT PROVED here: the polls, which put the addresses and routes in force; and, as in ReadsStored, that the
records have a run of the rules at all, which is a premise. So is `StartsAtStation`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- A hardware address the native setter took is the link's. -/
theorem set_hardware_addr_taken {R MB : Usize} {before after : Stack R MB} {address : Std.Array U8 6#usize}
    (ran : Stack.set_hardware_addr before (some address) = ok (true, after)) :
    after.link.address = address ∧ after.link.medium = .Ethernet := by
  unfold Stack.set_hardware_addr at ran
  rw [LinkHardware.set_hardware_addr_spec, Std.bind_ok] at ran
  cases on : before.link.medium <;> simp only [on] at ran
  · split at ran
    · cases (Library.ok_pair_inj ran).1
    · cases (Library.ok_pair_inj ran).2; exact ⟨rfl, rfl⟩
  · cases (Library.ok_pair_inj ran).1

/-- `InForce` after a call that is no poll, when the records have a run of the rules. -/
theorem inForce_call {s : Settings} {before after : p.State} {past m : PublicModel p} {n : Nat}
    {r : Records} (was : PublicReached p before past) (reached : PublicReached p after m) (link : s.link = m.base.linkCfg) (ip : s.ip = m.base.ipCfg)
    (starts : StartsAtStation n m) (records : RecordsOf n m r) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) (quiet : polls step.call = false) (ipRun : IpNow s r fun _ => True)
    (linkRun : s.medium = .Ethernet → LinkNow s r fun _ => True) : InForce s r step where
  settings := by
    obtain ⟨st, run, -⟩ := ipRun
    refine ⟨st, run, ?_⟩
    rw [records.ipLog] at run
    obtain ⟨anyIp, timeout⟩ := settings_read reached ip run
    rw [shown.said] at quiet ⊢
    cases call
    case setAnyIp on next ran =>
      change st.anyIp = on
      have kept := (ipNativeUnifiedRel_any_ip (reached_ip was) ran).2.ip
      exact anyIp.trans (congrArg (·.host.config.any_ip) kept)
    case setReassemblyTimeout asked answer next ran =>
      cases answer
      · trivial
      · change st.timeout4.val = asked.micros.val / 1000
        rcases StackEffect.set_reassembly_timeout_cases ran with ⟨_, _, rfl⟩ | ⟨no, _⟩
        · rw [timeout, ← StackEffect.millis_val]; rfl
        · cases no
    all_goals trivial
  link := by
    intro ethernet
    obtain ⟨q, runs, -⟩ := linkRun ethernet
    refine ⟨q, runs, ?_⟩
    rw [link] at runs
    rw [shown.said] at quiet ⊢
    cases call
    case setHardwareAddr address answer next ran =>
      cases address <;> cases answer <;> try trivial
      case some.true address =>
        obtain ⟨taken, on⟩ := set_hardware_addr_taken ran
        have read := station_read reached starts records on runs
        change q.station.hw = _
        rw [read, ← taken]
    all_goals trivial
  link6 := by
    intro _ poll
    rw [quiet] at poll; cases poll

/-- `InForce` at every call of the trace that is no poll, as `StoredReadsAlong` says the reads. -/
def InForceAlong (s : Settings) (n : Nat) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → Prop
  | _, _, .nil _, _ => True
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m =>
    (∃ next seen, call.Valid p m next seen ∧ PublicReached p middle next) ∧
      ∀ next seen, call.Valid p m next seen → PublicReached p middle next →
        (∀ r step, RecordsOf n next r → StepOf call step → polls step.call = false → (IpNow s r fun _ => True) →
          (s.medium = .Ethernet → LinkNow s r fun _ => True) → InForce s r step) ∧ InForceAlong s n rest next

theorem inForce_along {s : Settings} {n : Nat} {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → s.link = m.base.linkCfg → s.ip = m.base.ipCfg →
      StartsAtStation n m → InForceAlong s n calls m := by
  induction calls with
  | nil => intros; trivial
  | cons call _ ih =>
    intro m reached link ip starts
    refine ⟨let ⟨next, seen, valid, there⟩ := public_call_steps call reached; ⟨next, seen, valid, there⟩, ?_⟩
    intro next seen valid there
    have link' := link.trans (congrArg (·.linkCfg) valid.follows.base).symm
    have ip' := ip.trans (congrArg (·.ipCfg) valid.follows.base).symm
    have starts' := starts.step valid.follows
    exact ⟨fun r step records shown quiet ipRun linkRun =>
      inForce_call reached there link' ip' starts' records call shown quiet ipRun linkRun, ih there link' ip' starts'⟩

/-- **`InForce` for the running stack, but for the polls.** A network the public constructor made and any
trace of public calls from it. The premises left are in the file's head. -/
theorem inForce_run (tcpPlaces : Nat) {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : ∃ m, p.InitialModel start m ∧ PublicReached p initial m ∧
      (StartsAtStation m.linkLog.length m → InForceAlong (startSettings start m tcpPlaces) m.linkLog.length calls m) := by
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  exact ⟨m, made, reached, inForce_along calls reached rfl rfl⟩

#print axioms inForce_run

end StackAcceptJoin
