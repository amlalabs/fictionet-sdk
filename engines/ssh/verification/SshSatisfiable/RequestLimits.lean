import SshSatisfiable.Limits
import SshSatisfiable.RequestRelease

/-! # The session reaches both request limits, waits, and is released

The example configuration holds one undecided global request and one
undecided channel request (`globalLimit = requestLimit = 1`). These runs
continue the session from `initial config`:

* `global_full_waits`: with the peer's first GLOBAL_REQUEST queued for the
  application (state `s22`), a second one makes `requestFull` true and no
  `process` step is enabled. `global_full_released`: the application's
  answer to the first is enabled, after it `requestFull` is false, and
  `process` queues the second and shows it (RFC 4254 section 4).
* `request_full_waits` and `request_full_released`: the same for a channel
  request on channel 0 while the shell request is undecided (state `s32`,
  RFC 4254 sections 4 and 5.4). -/

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- No `process` step from a state whose oldest packet is not data and
whose `requestFull` is true. -/
theorem no_process_of_full {s : State} (full : requestFull config s = true)
    (notData : ∀ p tail, s.inbox = p :: tail →
      ∀ id bytes code, p.packet.message ≠ .channelData id bytes ∧
        p.packet.message ≠ .channelExtendedData id code bytes) :
    ¬ ∃ t, EngineStep config s .process t := by
  rintro ⟨t, st⟩
  cases st with
  | process _ _ _ _ _ _ requests =>
    rw [full] at requests
    cases requests
  | excessError p tail other bytes kind _ _ head _ _ _ message _ =>
    cases kind with
    | none => exact (notData p tail head other.localId bytes 0).1 message
    | some code => exact (notData p tail head other.localId bytes code).2 message

/-- The global request a notice shows the application, if it shows one. -/
def shownGlobal : Notice → Option GlobalReq
  | .global r => some r
  | _ => none

/-- The channel request a notice shows the application, if it shows one. -/
def shownRequest : Notice → Option (UInt32 × ChanReq)
  | .request id r => some (id, r)
  | _ => none

/-! ## Global requests -/

def global2 : GlobalReq := .other (nm "second@example.com") []

theorem s22_reachable : Capacity.Steps config (initial config) s22 :=
  steps_of_reachable (reachable 22 (by omega))

noncomputable def g1 : State := SshSpec.receive config s22 (incoming (.globalRequest true global2))
noncomputable def g2 : State := answerGlobal config g1 false 0
noncomputable def g3 : State := process config g2

theorem g1_step : EngineStep config s22 (.receive (incoming (.globalRequest true global2))) g1 :=
  .receive _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel)

theorem g1_reachable : Capacity.Steps config (initial config) g1 :=
  s22_reachable.tail ⟨_, _, .step _ _ _ config_valid g1_step⟩

theorem g1_inbox : g1.inbox.map (fun q => q.packet.message) = [.globalRequest true global2] := by
  decide +kernel

/-- RFC 4254 section 4: the first global request fills the one slot, so the
second waits: `requestFull` is true and no `process` step is enabled. -/
theorem global_full_waits :
    config.globalLimit = 1 ∧ g1.globalIn.map (·.request) = [global] ∧
    requestFull config g1 = true ∧ (¬ ∃ t, EngineStep config g1 .process t) ∧
    Capacity.Steps config (initial config) g1 := by
  have full : requestFull config g1 = true := by decide +kernel
  refine ⟨rfl, by decide +kernel, full, ?_, g1_reachable⟩
  refine no_process_of_full full ?_
  intro p tail head id bytes code
  have msgs := g1_inbox
  rw [head] at msgs
  simp only [List.map_cons, List.cons.injEq] at msgs
  rw [msgs.1]
  exact ⟨by simp, by simp⟩

theorem g2_step : EngineStep config g1 (.answerGlobal false 0) g2 :=
  .answerGlobal _ _ _ (by decide +kernel) (by unfold readyRoom; decide +kernel) (by decide +kernel)

theorem g3_step : EngineStep config g2 .process g3 :=
  .process _ (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel)
    (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- RFC 4254 section 4: the answer to the first request releases the wait.
After it `requestFull` is false; `process` then queues the second request
in the freed slot and shows it to the application. -/
theorem global_full_released :
    requestFull config g2 = false ∧ g3.globalIn.map (·.request) = [global2] ∧ g3.inbox = [] ∧
    g3.notices.getLast?.bind shownGlobal = some global2 ∧
    Capacity.Steps config (initial config) g3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (g1_reachable.tail ⟨_, _, .step _ _ _ config_valid g2_step⟩).tail
    ⟨_, _, .step _ _ _ config_valid g3_step⟩

/-! ## Channel requests -/

def exec : ChanReq := .exec (nm "date")

theorem s32_reachable : Capacity.Steps config (initial config) s32 :=
  steps_of_reachable (reachable 32 (by omega))

noncomputable def r1 : State := SshSpec.receive config s32 (incoming (.channelRequest 0 true exec))
noncomputable def r2 : State := answerRequest config r1 (ch r1) false
noncomputable def r3 : State := process config r2

theorem r1_step : EngineStep config s32 (.receive (incoming (.channelRequest 0 true exec))) r1 :=
  .receive _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel)

theorem r1_reachable : Capacity.Steps config (initial config) r1 :=
  s32_reachable.tail ⟨_, _, .step _ _ _ config_valid r1_step⟩

theorem r1_inbox : r1.inbox.map (fun q => q.packet.message) = [.channelRequest 0 true exec] := by
  decide +kernel

/-- RFC 4254 sections 4, 5.4: the undecided shell request fills channel 0's
one slot, so the exec request waits: `requestFull` is true and no `process`
step is enabled. -/
theorem request_full_waits :
    config.requestLimit = 1 ∧ (r1.requestsIn 0).map (·.request) = [.shell] ∧
    requestFull config r1 = true ∧ (¬ ∃ t, EngineStep config r1 .process t) ∧
    Capacity.Steps config (initial config) r1 := by
  have full : requestFull config r1 = true := by decide +kernel
  refine ⟨rfl, by decide +kernel, full, ?_, r1_reachable⟩
  refine no_process_of_full full ?_
  intro p tail head id bytes code
  have msgs := r1_inbox
  rw [head] at msgs
  simp only [List.map_cons, List.cons.injEq] at msgs
  rw [msgs.1]
  exact ⟨by simp, by simp⟩

theorem r2_step : EngineStep config r1 (.answerRequest (ch r1).localId false) r2 :=
  .answerRequest _ (ch r1) false (by decide +kernel) (by unfold readyRoom; decide +kernel)
    (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)

theorem r3_step : EngineStep config r2 .process r3 :=
  .process _ (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel)
    (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- RFC 4254 sections 4, 5.4: refusing the shell request releases the wait.
After the answer `requestFull` is false; `process` then queues the exec
request in the freed slot and shows it to the application. -/
theorem request_full_released :
    requestFull config r2 = false ∧ (r3.requestsIn 0).map (·.request) = [exec] ∧ r3.inbox = [] ∧
    r3.notices.getLast?.bind shownRequest = some (0, exec) ∧
    Capacity.Steps config (initial config) r3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (r1_reachable.tail ⟨_, _, .step _ _ _ config_valid r2_step⟩).tail
    ⟨_, _, .step _ _ _ config_valid r3_step⟩

#print axioms global_full_waits
#print axioms global_full_released
#print axioms request_full_waits
#print axioms request_full_released

end SshSpec.Satisfiable.Session
