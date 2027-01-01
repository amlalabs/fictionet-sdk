import LinkLayer.Top.LateArpWait
import LinkLayer.Top.WaitsAnyLimit
import StackProofs.Top.Accept.MessageWait4

/-! # An owed IPv4 message cannot stop waiting during a rest -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop LinkLayerState StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat}
  {state : p.State} {m : PublicModel p} {g : Program} {r : Records}

private theorem no_wait_at_ceiling (stood : Stood o s n state m g r) {address : U32} {time : U64}
    (end_ : time.val = U64.max - 1) : ¬ Waits4 state.ifaceState.stack.link address time := by
  have reached := stood.with_.reached
  cases medium : m.base.medium with
  | Ip => exact (reached.lower.bare_link (reached.lower.medium.trans medium)).quiet.not_waits
  | Ethernet =>
    obtain ⟨target, early, stage, _⟩ := reached.arp_stage medium
    have related : LinkRelated m.base _ := ⟨_, _, m.base.linkClock.at_target stage⟩
    rw [m.base.ethernet_atTarget medium] at related
    intro waits
    have clock := reached.lower.maxTime
    have clock : state.ifaceState.stack.last_now.val ≤ U64.max / 1000 := clock
    rw [U64.max_eq] at clock
    have late : target.val + 1000 ≤ time.val := by
      rw [end_]
      have maxValue : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
      omega
    exact (related.ethernet medium).no_waits4_after (related.hold medium) late (Waits4.any_limit.mpr waits)

/-- If the native hop of the first message waits at the start of a rest, it still waits at any later
rest, or there is no such later rest. -/
theorem message_wait4_at_rest (stood : Stood o s n state m g r) {start : U64} {t : Nat}
    (clock : state.ifaceState.stack.last_now.val ≤ start.val)
    (rest : AtRest state t) {wake : U64}
    (woke : (StackDriven.Prepare.ipTakes p.ip).LayerInst.wake state.ifaceState.stack.ip = ok wake)
    {address : U32}
    (waits : StillAsks state.ifaceState.stack.link address start ∨
      ∀ u : U64, u.val < wake.val → WaitsUntil state.ifaceState.stack.link address u) :
    LinkWaits s r (bytes4 address) ∨ NoRequestYet s r t (bytes4 address) := by
  have maxValue : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have cap : min t (U64.max - 1) < U64.max := by rw [maxValue]; omega
  let u := U64.ofNatCore (min t (U64.max - 1)) (by scalar_tac)
  have value : u.val = min t (U64.max - 1) := UScalar.ofNatCore_val_eq _
  have small : u.val < U64.max := value.symm ▸ cap
  have uRest : AtRest state u.val := by
    refine ⟨?_, fun selected ran => (rest.past selected ran).imp_right (Nat.lt_of_le_of_lt ?_)⟩
    · rw [value]
      refine le_min rest.clock ?_
      have maxTime : state.ifaceState.stack.last_now.val ≤ U64.max / 1000 :=
        stood.with_.reached.lower.maxTime
      rw [U64.max_eq] at maxTime
      rw [maxValue]
      omega
    · rw [value]
      exact min_le_left _ _
  obtain ⟨link, ip, linkRun, linkPast, ipRun, ipPast⟩ :=
    (uRest.lower stood.with_.reached stood.with_.table.ready).layers stood.with_.reached
  obtain rfl := Library.ok_inj (ipRun.symm.trans woke)
  have free : state.ifaceState.stack.link.deferred ≠ .At state.ifaceState.stack.link.now := by
    rw [stood.link.called.never_deferred]
    exact nofun
  have wait : Waits4 state.ifaceState.stack.link address u := by
    rcases waits with asks | timed
    · have arp := (link_quiet (past := u.val) free linkRun (by omega)).2.2.1
      exact still_asked_waits stood (stood.lower uRest)
        (asks.later (stood.with_.reached.lower.ready.linkClock.trans clock) arp)
    · exact (timed u (by omega)).waits (stood.with_.reached.lower.ready.linkClock.trans uRest.clock)
  by_cases inside : t < U64.max
  · have same : u.val = t := by rw [value, min_eq_left (by omega)]
    exact same ▸ waits_by_record stood (stood.lower uRest) wait
  · have end_ : u.val = U64.max - 1 := by rw [value, min_eq_right (by omega)]
    exact (no_wait_at_ceiling stood end_ wait).elim

#print axioms message_wait4_at_rest

end StackAccept
