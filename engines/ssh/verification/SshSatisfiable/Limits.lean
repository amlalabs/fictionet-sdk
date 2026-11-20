import SshSatisfiable.Session
import SshChannelCapacity

/-! # The session reaches the channel and buffer limits

The example configuration holds one channel and one received segment
(`channelLimit = bufferLimit = 1`). These runs continue the session:

* `open_at_limit`: with channel 0 open, a peer CHANNEL_OPEN is processed
  and fails with SSH_OPEN_RESOURCE_SHORTAGE (reason 4), and no opening is
  held (RFC 4254 section 5.1).
* `full_waits` and `read_releases`: with "hello" held on channel 0, a second
  data packet waits; `process` has no step. Reading "hello" releases it:
  `process` is enabled again and buffers "world" (RFC 4254 sections 5.2,
  6.6).
* `full_over_window`: with "hello" held, data past the remaining window and
  the maximum packet does not wait: `process` disconnects, and the spec's
  excess-error step is enabled too (RFC 4254 section 5.2).
* `full_after_eof`: with "hello" held and EOF received, more data does not
  wait: `process` disconnects with reason 2 (RFC 4254 section 5.3).

Every state is reached from `initial config` through the spec's
transitions, so the limits proved in `SshChannelCapacity` apply to it. -/

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A reachable state of the example engine is reachable in the spec. -/
theorem steps_of_reachable {cs : Config × State} (h : Engine.Reachable impl config cs) :
    Capacity.Steps config (initial config) cs.2 := by
  induction h with
  | start => exact Relation.ReflTransGen.refl
  | step hr hs ih =>
    have spec := stepOf_spec hs
    rw [reachable_config hr] at spec
    exact ih.tail ⟨_, _, spec.1⟩

theorem s35_reachable : Capacity.Steps config (initial config) s35 :=
  steps_of_reachable (reachable 35 (by omega))

theorem s37_reachable : Capacity.Steps config (initial config) s37 :=
  steps_of_reachable (reachable 37 (by omega))

/-! ## A peer open at the channel limit -/

def secondOpen : Message := .channelOpen 8 65536 32768 .session

noncomputable def o1 : State := SshSpec.receive config s35 (incoming secondOpen)
noncomputable def o2 : State := process config o1

theorem o1_step : EngineStep config s35 (.receive (incoming secondOpen)) o1 :=
  .receive _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel)

theorem o2_step : EngineStep config o1 .process o2 :=
  .process _ (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel)
    (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- RFC 4254 section 5.1: channel 0 fills the limit, so the peer's second
open fails with reason 4 and nothing is held for it. -/
theorem open_at_limit :
    s35.channels.length + s35.openings.length = config.channelLimit ∧
    ¬ channelRoom config o1 ∧
    o2.ready = s35.ready ++ [.channelOpenFailure 8 4 [] []] ∧
    o2.openings = [] ∧ o2.channels.map (·.localId) = [0] ∧
    Capacity.Steps config (initial config) o2 := by
  refine ⟨by decide +kernel, by unfold channelRoom; decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  exact (s35_reachable.tail ⟨_, _, .step _ _ _ config_valid o1_step⟩).tail
    ⟨_, _, .step _ _ _ config_valid o2_step⟩

/-! ## Data waits on a full buffer until the application reads -/

def more : Bytes := nm "world"

noncomputable def u1 : State := SshSpec.receive config s37 (incoming (.channelData 0 more))
noncomputable def u2 : State := readData u1 (ch u1) data.length
noncomputable def u3 : State := process config u2

theorem u1_step : EngineStep config s37 (.receive (incoming (.channelData 0 more))) u1 :=
  .receive _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel)

theorem u1_reachable : Capacity.Steps config (initial config) u1 :=
  s37_reachable.tail ⟨_, _, .step _ _ _ config_valid u1_step⟩

/-- RFC 4254 sections 5.2, 6.6: "hello" fills channel 0's one segment, so
the queued "world" waits: no `process` step is enabled. -/
theorem full_waits :
    (ch u1).buffered = [(none, data)] ∧ bufferFull config u1 = true ∧
    ¬ ∃ t, EngineStep config u1 .process t := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨t, st⟩
  cases st with
  | process _ _ _ _ _ buffers =>
    have full : bufferFull config u1 = true := by decide +kernel
    rw [full] at buffers
    cases buffers
  | excessError p tail other bytes kind _ _ head _ _ known message excess =>
    have msgs : u1.inbox.map (fun q => q.packet.message) = [.channelData 0 more] := by
      decide +kernel
    rw [head] at msgs
    simp only [List.map_cons, List.cons.injEq] at msgs
    have eq := single_channel (s := u1) rfl known
    subst other
    rw [msgs.1] at message
    cases kind with
    | none =>
      have eq : more = bytes := (Msg.channelData.inj message).2
      subst bytes
      have small : more.length ≤ (ch u1).receiveWindow := by decide +kernel
      exact False.elim (Nat.not_lt_of_ge small excess)
    | some k => cases message

/-! The over-window counterpart of `full_waits`: the same full buffer, but
the queued data is longer than channel 0's remaining window (65536 less the
5 octets of "hello") and than its maximum packet (32755). That is a peer
error (RFC 4254 section 5.2). `process` would not append it, so it does not
wait (`bufferFull` is false) and disconnects; the spec's `excessError` step
is enabled as well. An engine that refuses `process` here would refuse an
enabled step. -/

def big : Bytes := List.replicate 65532 0

/-- The reason of the last notice, when it reports a disconnect. -/
def lastDisconnect (s : State) : Option UInt32 :=
  match s.notices.getLast? with
  | some (.disconnected reason) => some reason
  | _ => none

noncomputable def w1 : State := SshSpec.receive config s37 (incoming (.channelData 0 big))

theorem w1_step : EngineStep config s37 (.receive (incoming (.channelData 0 big))) w1 :=
  .receive _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel)

theorem big_length : big.length = 65532 := List.length_replicate ..

/-- RFC 4254 section 5.2: with channel 0's one segment held, data past its
window and its maximum packet still ends the connection with reason 2,
through `process` and through `excessError`. -/
theorem full_over_window :
    (ch w1).buffered.length = config.bufferLimit ∧ bufferFull config w1 = false ∧
    EngineStep config w1 .process (process config w1) ∧
    (process config w1).closed = true ∧
    lastDisconnect (process config w1) = some 2 ∧
    EngineStep config w1 .process (disconnect { w1 with inbox := [] } 2) ∧
    Capacity.Steps config (initial config) w1 := by
  have inbox : w1.inbox = [⟨incoming (.channelData 0 big), 9, true, .other⟩] := rfl
  have window : (ch w1).receiveWindow = 65531 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel, ?_,
    s37_reachable.tail ⟨_, _, .step _ _ _ config_valid w1_step⟩⟩
  · exact .process _ (by decide +kernel) (by decide +kernel)
      (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel)
      (by unfold noticeRoom; decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact .excessError _ _ [] (ch w1) big none (by decide +kernel) (by decide +kernel) inbox
      (by decide +kernel) rfl rfl rfl (by rw [window, big_length]; decide)

/-! Data after EOF on a full channel: channel 0 holds "hello" (its one
segment) and has received EOF, and the peer sends more data. `process`
would not append it (RFC 4254 section 5.3: no data after EOF), so it does
not wait on the full buffer; it is enabled and disconnects with reason 2. -/

noncomputable def x1 : State := SshSpec.receive config s37 (incoming (.channelEof 0))
noncomputable def x2 : State := process config x1
noncomputable def x3 : State := SshSpec.receive config x2 (incoming (.channelData 0 more))

theorem x1_step : EngineStep config s37 (.receive (incoming (.channelEof 0))) x1 :=
  .receive _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel)

theorem x2_step : EngineStep config x1 .process x2 :=
  .process _ (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel)
    (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem x3_step : EngineStep config x2 (.receive (incoming (.channelData 0 more))) x3 :=
  .receive _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel)

/-- RFC 4254 sections 5.2, 5.3, 6.6: a full buffer and data after EOF:
`process` does not wait and ends the connection with reason 2. -/
theorem full_after_eof :
    (ch x3).buffered = [(none, data)] ∧ (ch x3).receivedEof = true ∧
    (ch x3).buffered.length = config.bufferLimit ∧ bufferFull config x3 = false ∧
    EngineStep config x3 .process (process config x3) ∧
    (process config x3).closed = true ∧
    lastDisconnect (process config x3) = some 2 ∧
    Capacity.Steps config (initial config) x3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, ?_⟩
  · exact .process _ (by decide +kernel) (by decide +kernel)
      (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel)
      (by unfold noticeRoom; decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact ((s37_reachable.tail ⟨_, _, .step _ _ _ config_valid x1_step⟩).tail
      ⟨_, _, .step _ _ _ config_valid x2_step⟩).tail ⟨_, _, .step _ _ _ config_valid x3_step⟩

theorem u2_step : EngineStep config u1 (.read 0 data.length) u2 :=
  .read _ (ch u1) data.length none data [] (by unfold noticeRoom; decide +kernel)
    rfl rfl ⟨by decide +kernel, le_refl _⟩

theorem u3_step : EngineStep config u2 .process u3 :=
  .process _ (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel)
    (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- RFC 4254 sections 5.2, 6.6: reading "hello" frees the segment; `process`
then takes "world" into the buffer. -/
theorem read_releases :
    (ch u2).buffered = [] ∧ bufferFull config u2 = false ∧
    (ch u3).buffered = [(none, more)] ∧
    Capacity.Steps config (initial config) u3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (u1_reachable.tail ⟨_, _, .step _ _ _ config_valid u2_step⟩).tail
    ⟨_, _, .step _ _ _ config_valid u3_step⟩

/-! The release path `full_releases` states for every valid `noticeLimit`:
read, drain the read's notice, then `process`. Its `process` guard needs
only the notice room the state had before the read, so it covers
`noticeLimit = 1`, where no room is left right after the read. -/

noncomputable def v2 : State := { u2 with notices := u2.notices.tail }
noncomputable def v3 : State := process config v2

theorem v2_step : EngineStep config u2 .drainNotice v2 := by
  obtain ⟨first, tail, split⟩ : ∃ first tail, u2.notices = first :: tail := by
    cases h : u2.notices with
    | nil => have : u2.notices ≠ [] := by decide +kernel
             exact absurd h this
    | cons x xs => exact ⟨x, xs, rfl⟩
  have tl : u2.notices.tail = tail := by rw [split]; rfl
  unfold v2; rw [tl]
  exact .drainNotice _ first tail split

theorem v3_step : EngineStep config v2 .process v3 :=
  .process _ (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel)
    (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- RFC 4254 sections 5.2, 6.6: the drained run of `full_releases`. After
the read and the drain, the notice queue is as long as before the read, and
`process` buffers "world". -/
theorem drained_releases :
    v2.notices.length = u1.notices.length ∧ bufferFull config v2 = false ∧
    (ch v3).buffered = [(none, more)] ∧
    Capacity.Steps config (initial config) v3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact ((u1_reachable.tail ⟨_, _, .step _ _ _ config_valid u2_step⟩).tail
    ⟨_, _, .step _ _ _ config_valid v2_step⟩).tail ⟨_, _, .step _ _ _ config_valid v3_step⟩

#print axioms open_at_limit
#print axioms full_waits
#print axioms full_over_window
#print axioms full_after_eof
#print axioms read_releases
#print axioms drained_releases

end SshSpec.Satisfiable.Session
