import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Accept.LinkAsked
import StackProofs.Top.Accept.LinkGivenRecord
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

/-! # What a call asked is in force after it (`InForce` of the whole-stack statement), but for the polls

`any_ip`, the reassembly timeout and the hardware address are in force from the call that set them.
Every other call that is no poll asks nothing of `InForce`.

NOT PROVED here: the polls, which put the addresses and routes in force; and `RecordsHold`, another clause of
the text, which is a premise. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The IPv6 addresses shown after a poll were installed on Ethernet, including addresses whose
duplicate-address check failed. The dropped prefix is the constructor's ticks. -/
theorem inForce_poll_given6 {s : Settings} {after : p.State} {m : PublicModel p} {n : Nat}
    {r : Records} (reached : PublicReached p after m) (medium : s.medium = m.base.medium)
    (records : RecordsOf n m r) (ticks : ∀ e ∈ m.linkLog.take n, ∃ t, e = .normal (.tick t))
    (ethernet : s.medium = .Ethernet) :
    ∀ address ∈ shown6 after.ifaceState.cx.addressing, StackAccept.Given6 r.linkLog address := by
  intro address shown
  rw [shown6_octets] at shown
  obtain ⟨nativeAddress, asked, rfl⟩ := List.mem_map.mp shown
  have held := (reached.lower.held.shown.1.addrs6 nativeAddress).mpr asked
  obtain ⟨own, here, rfl⟩ := List.mem_map.mp held
  exact given6_reached_record reached (medium.symm.trans ethernet) records ticks here

/-- `InForce` after a call that is no poll, when the records hold. -/
theorem inForce_call {o : Offsets} {s : Settings} {before after : p.State} {past m : PublicModel p} {n : Nat}
    {r : Records} (was : PublicReached p before past) (reached : PublicReached p after m)
    (link : s.link = m.base.linkCfg) (ip : s.ip = m.base.ipCfg)
    (starts : StartsAtStation n m) (records : RecordsOf n m r) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) (quiet : polls step.call = false) (holds : RecordsHold o s r) : InForce s r step where
  settings := by
    obtain ⟨st, run, -⟩ := holds.control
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
    intro _
    obtain ⟨q, runs, -⟩ := linkNow_of_holds holds
    refine ⟨q, runs, ?_⟩
    rw [link] at runs
    rw [shown.said] at quiet ⊢
    cases call
    case setHardwareAddr address answer next ran =>
      cases address <;> cases answer <;> try trivial
      case some.true address =>
        obtain ⟨taken, on⟩ := StackEffect.set_hardware_addr_taken ran
        have read := station_read reached starts records on runs
        change q.station.hw = _
        rw [read, ← taken]
    all_goals trivial
  link6 := by
    intro _ poll
    rw [quiet] at poll; cases poll

/-- `InForce` at every call of the trace that is no poll, as `StoredReadsAlong` says the reads. -/
def InForceAlong (o : Offsets) (s : Settings) (n : Nat) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → Prop
  | _, _, .nil _, _ => True
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m =>
    (∃ next seen, call.Valid p m next seen ∧ PublicReached p middle next) ∧
      ∀ next seen, call.Valid p m next seen → PublicReached p middle next →
        (∀ r step, RecordsOf n next r → StepOf call step → polls step.call = false → RecordsHold o s r → InForce s r step) ∧
          InForceAlong o s n rest next

theorem inForce_along (o : Offsets) {s : Settings} {n : Nat} {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → s.link = m.base.linkCfg → s.ip = m.base.ipCfg →
      StartsAtStation n m → InForceAlong o s n calls m := by
  induction calls with
  | nil => intros; trivial
  | cons call _ ih =>
    intro m reached link ip starts
    refine ⟨let ⟨next, seen, valid, there⟩ := public_call_steps call reached; ⟨next, seen, valid, there⟩, ?_⟩
    intro next seen valid there
    have link' := link.trans (congrArg (·.linkCfg) valid.follows.base).symm
    have ip' := ip.trans (congrArg (·.ipCfg) valid.follows.base).symm
    have starts' := starts.step valid.follows
    exact ⟨fun r step records shown quiet holds =>
      inForce_call reached there link' ip' starts' records call shown quiet holds, ih there link' ip' starts'⟩

/-- **`InForce` for the running stack, but for the polls.** A network the public constructor made and any
trace of public calls from it. `InForceAlong` asks `RecordsHold`. -/
theorem inForce_run (o : Offsets) (tcpPlaces udpPlaces : Nat) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) : ∃ m, p.InitialModel start m ∧ PublicReached p initial m ∧
      InForceAlong o (startSettings start m tcpPlaces udpPlaces) m.linkLog.length calls m := by
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  exact ⟨m, made, reached, inForce_along o calls reached rfl rfl (starts_at_station start made reached)⟩

#print axioms inForce_run

end StackAcceptJoin
