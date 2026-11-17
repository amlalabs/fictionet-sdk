import MptcpEngineSpec.ExecutionConforms

namespace MptcpEngine.Interface.Satisfiable.DeferredJoin

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open MptcpSpec MptcpEngine MptcpEngine.Interface
open Execution (tuple synAck dataAck sendByte)

def config : Config := { Execution.config with maxSubflows := 4 }

/-- A seed in the protected service's uniform sample space. The third
nonce collides with the second; the fourth would allow a retry. -/
def seed : Seed 4 := fun i => (7, if i.val = 0 then 13 else if i.val = 3 then 17 else 0)

def random : RandomSource := source 4 seed

noncomputable def opened : State := finish (act random (Initial config []) (.open tuple))
noncomputable def synAcked : State := finish (act random opened (.packet synAck true))
noncomputable def established : State := finish (act random synAcked (.packet dataAck true))
noncomputable def queued : State := finish (act random established (.send [42]))
noncomputable def sent : State := finish (act random queued (.dispatch sendByte))

def attempt (n : Nat) : Join :=
  { path := n, tuple := ⟨⟨tuple.localEnd.address, UInt16.ofNat (1234 + n)⟩,
      ⟨tuple.remoteEnd.address, UInt16.ofNat (8442 + n)⟩⟩,
    localId := 0, remoteId := 0 }

noncomputable def joined : Nat → State
  | 0 => sent
  | n + 1 => finish (act random (joined n) (.join (attempt (n + 1))))

theorem joins_allowed (i : Fin 3) :
    JoinAllowed random (joined i.val) (attempt (i.val + 1)) := by
  fin_cases i
  all_goals
    refine ⟨?_, by decide +kernel⟩
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      ?_, ?_, ?_⟩
  all_goals try (intro noJoin; have impossible : false = true := noJoin; cases impossible)
  all_goals decide +kernel

theorem queued_ready : Execution.DispatchReady queued false := by
  constructor <;> decide +kernel

theorem driver_seed_valid : seed ∈ (impl 4).seeds ∧ (impl 4).entropy seed = random := by
  constructor
  · simp [impl, specImpl, specParts, seeds]
  · rfl

theorem run_to_collision : Run random (Initial config [])
    [⟨0, .open tuple, opened⟩, ⟨0, .packet synAck true, synAcked⟩,
     ⟨0, .packet dataAck true, established⟩, ⟨0, .send [42], queued⟩,
     ⟨0, .dispatch sendByte, sent⟩,
     ⟨0, .join (attempt 1), joined 1⟩, ⟨0, .join (attempt 2), joined 2⟩,
     ⟨0, .join (attempt 3), joined 3⟩] := by
  refine ⟨MptcpEngine.Execution.step_at_same_time random _ 0 (.open tuple) rfl ⟨rfl, rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact MptcpEngine.Execution.step_at_same_time random opened 0 (.packet synAck true)
      (by decide +kernel) (by change opened.phase ≠ .closed; decide +kernel)
  · exact MptcpEngine.Execution.step_at_same_time random synAcked 0 (.packet dataAck true)
      (by decide +kernel) (by change synAcked.phase ≠ .closed; decide +kernel)
  · exact MptcpEngine.Execution.step_at_same_time random established 0 (.send [42])
      (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact MptcpEngine.Execution.step_at_same_time random queued 0 (.dispatch sendByte)
      (by decide +kernel) (Execution.byte_dispatch_allowed queued false queued_ready)
  · exact MptcpEngine.Execution.step_at_same_time random (joined 0) 0 (.join (attempt 1))
      (by decide +kernel) (joins_allowed ⟨0, by omega⟩)
  · exact MptcpEngine.Execution.step_at_same_time random (joined 1) 0 (.join (attempt 2))
      (by decide +kernel) (joins_allowed ⟨1, by omega⟩)
  · exact MptcpEngine.Execution.step_at_same_time random (joined 2) 0 (.join (attempt 3))
      (by decide +kernel) (joins_allowed ⟨2, by omega⟩)

/-- An admitted collision consumes the nonce but reserves the caller's
handle without allocating a path or sending a third JOIN SYN. -/
theorem collision_reserves :
    (joined 3).pendingLocalJoin = some (attempt 3) ∧ (joined 3).nextPath = 4 ∧
    (joined 3).nonceDraw = 3 ∧ (joined 3).paths.length = 3 ∧
    getPath (joined 3) 3 = none ∧ (joined 3).due = some 120000 := by
  decide +kernel

theorem peer_avoids_reserved (t : Tuple)
    (fresh : (joined 3).paths.find? (fun p => decide (p.tuple = t)) = none) :
    3 < pathFor (joined 3) t := by
  have lower := pathFor_fresh_ge_next (joined 3) t fresh
  rw [collision_reserves.2.1] at lower
  omega

noncomputable def timedOut : State :=
  finish (act random { joined 3 with now := 120000 } .tick)

theorem expiration_step : Step random (joined 3) 120000 .tick timedOut :=
  step_tick random (joined 3) 120000 (by decide +kernel)

/-- Timer service cannot be starved by a pending nonce retry. Expiration
reports failure and cancels the retry before drawing its next nonce. -/
theorem expiration_cancels_retry :
    timedOut.phase = .closed ∧ timedOut.due = none ∧
    timedOut.pendingLocalJoin = none ∧ timedOut.nonceDraw = 3 ∧
    getPath timedOut 3 = none ∧ .failed ∈ newOutputs (joined 3) timedOut := by
  decide +kernel

theorem expired_retry_rejected :
    ¬ (timedOut.phase = .established ∧ (getPath timedOut 3).isSome = true) := by
  intro old
  have closed := expiration_cancels_retry.1
  rw [closed] at old
  cases old.1

theorem local_interfaces_and_collision_run :
    MptcpSpec.Interface.Obligations decode encChoice crypto ∧
    Obligations config 4 (impl 4) ∧ ValidConfig config ∧
    Run random (Initial config [])
      [⟨0, .open tuple, opened⟩, ⟨0, .packet synAck true, synAcked⟩,
       ⟨0, .packet dataAck true, established⟩, ⟨0, .send [42], queued⟩,
       ⟨0, .dispatch sendByte, sent⟩,
       ⟨0, .join (attempt 1), joined 1⟩, ⟨0, .join (attempt 2), joined 2⟩,
       ⟨0, .join (attempt 3), joined 3⟩, ⟨120000, .tick, timedOut⟩] := by
  refine ⟨protocol_satisfiable, satisfiable config 4, ?_, ?_⟩
  · unfold ValidConfig
    decide +kernel
  · exact ⟨run_to_collision.1, run_to_collision.2.1, run_to_collision.2.2.1,
      run_to_collision.2.2.2.1, run_to_collision.2.2.2.2.1,
      run_to_collision.2.2.2.2.2.1, run_to_collision.2.2.2.2.2.2.1,
      run_to_collision.2.2.2.2.2.2.2.1, expiration_step, True.intro⟩

#print axioms joins_allowed
#print axioms queued_ready
#print axioms driver_seed_valid
#print axioms run_to_collision
#print axioms collision_reserves
#print axioms peer_avoids_reserved
#print axioms expiration_step
#print axioms expiration_cancels_retry
#print axioms expired_retry_rejected
#print axioms local_interfaces_and_collision_run

end MptcpEngine.Interface.Satisfiable.DeferredJoin
