module

public import RttSpec.Runs

@[expose] public section

set_option autoImplicit false

/-! Work counts scalar arithmetic/comparisons and list visits. The finite
profiles bound their scalar representation separately; this is not a cost
theorem for arbitrary-precision rational evaluation or translated Rust.
Every ACK packet and timer candidate is charged, including ineligible ones.
-/

namespace RttSpec.Work

def anyEliciting : List Quic.Packet → Nat
  | [] => 1
  | packet :: rest => 1 + if packet.eliciting then 0 else anyEliciting rest

theorem anyEliciting_bound (packets : List Quic.Packet) :
    anyEliciting packets ≤ packets.length + 1 := by
  induction packets with
  | nil => simp [anyEliciting]
  | cons packet rest ih => simp only [anyEliciting, List.length_cons]; split <;> omega

/-- `highest` has one fold step, one optional match and at most one number
comparison per row. This recurrence includes the terminal list inspection. -/
def highest : List Quic.Packet → Nat
  | [] => 1
  | _ :: rest => 3 + highest rest

theorem highest_cost (packets : List Quic.Packet) : highest packets = 3 * packets.length + 1 := by
  induction packets with
  | nil => rfl
  | cons packet rest ih => simp only [highest, ih, List.length_cons]; omega

def sample (ack : Quic.Ack) : Nat :=
  if ack.receivedAt > ack.processedAt then 1 else
  2 + anyEliciting ack.newly +
    if !ack.newly.any (·.eliciting) then 0 else highest ack.newly + 10

theorem sample_bound (ack : Quic.Ack) : sample ack ≤ 4 * ack.newly.length + 14 := by
  have := anyEliciting_bound ack.newly
  have := highest_cost ack.newly
  unfold sample
  split
  · omega
  · split <;> omega

def quicStep (event : Quic.Event) : Nat :=
  match event with
  | .receive _ ack => sample ack + 60
  | .refresh _ => 4
  | .expire => 3
  | .discardKeys => 1

def quicInput (event : Quic.Event) : Nat :=
  match event with
  | .receive _ ack => ack.newly.length + 1
  | _ => 1

theorem quic_step_bound (event : Quic.Event) : quicStep event ≤ 74 * quicInput event := by
  cases event with
  | receive choice ack =>
    have := sample_bound ack
    simp only [quicStep, quicInput]
    omega
  | refresh newest => simp [quicStep, quicInput]
  | expire => decide
  | discardKeys => decide

def quicRun (before : Quic.State) : List Quic.Event → Nat
  | [] => 0
  | event :: rest => quicStep event + quicRun (Quic.stepWithin before event) rest

theorem quic_run_bound (before : Quic.State) (events : List Quic.Event) :
    quicRun before events ≤ 74 * (events.map quicInput).sum := by
  induction events generalizing before with
  | nil => simp [quicRun]
  | cons event rest ih =>
    have head := quic_step_bound event
    have tail := ih (Quic.stepWithin before event)
    simp only [quicRun, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- Timer selection follows the same candidate loop as `Quic.arm`. PTO and
deadline arithmetic are fixed scalar expressions; no candidate is rescanned. -/
def arm (confirmed : Bool) (lossTimer : Option Nat) (candidates : List Quic.TimerCandidate) : Nat :=
  if lossTimer.isSome then 1 else 1 + scan candidates
where
  scan : List Quic.TimerCandidate → Nat
    | [] => 1
    | candidate :: rest =>
        (if Quic.eligibleTimer confirmed candidate then 20 else 2) + scan rest

theorem arm_scan_bound (confirmed : Bool) (candidates : List Quic.TimerCandidate) :
    arm.scan confirmed candidates ≤ 20 * candidates.length + 1 := by
  induction candidates with
  | nil => simp [arm.scan]
  | cons candidate rest ih =>
    simp only [arm.scan, List.length_cons]
    split <;> omega

theorem arm_bound (confirmed : Bool) (lossTimer : Option Nat) (candidates : List Quic.TimerCandidate) :
    arm confirmed lossTimer candidates ≤ 20 * candidates.length + 2 := by
  have := arm_scan_bound confirmed candidates
  unfold arm
  split <;> omega

def tcpStep (before : FiniteTcp.State) (event : FiniteTcp.Event) : Nat :=
  match event with
  | .observe sample =>
      if sample.Eligible then if before.estimate.isSome then 80 else 30 else 1
  | .expire _ => 20
  | .beginData => 4
  | .clear _ => 4

theorem tcp_step_bound (before : FiniteTcp.State) (event : FiniteTcp.Event) :
    tcpStep before event ≤ 80 := by
  cases event with
  | observe sample => simp only [tcpStep]; split; split <;> decide; decide
  | expire syn => simp [tcpStep]
  | beginData => simp [tcpStep]
  | clear forget => simp [tcpStep]

def tcpRun (cfg : Tcp.Config.Checked) (before : FiniteTcp.State) : List FiniteTcp.Event → Nat
  | [] => 0
  | event :: rest => tcpStep before event + tcpRun cfg (FiniteTcp.step cfg before event) rest

theorem tcp_run_bound (cfg : Tcp.Config.Checked) (before : FiniteTcp.State) (events : List FiniteTcp.Event) :
    tcpRun cfg before events ≤ 80 * events.length := by
  induction events generalizing before with
  | nil => simp [tcpRun]
  | cons event rest ih =>
    have head := tcp_step_bound before event
    have tail := ih (FiniteTcp.step cfg before event)
    simp only [tcpRun, List.length_cons]
    omega

#print axioms quic_run_bound
#print axioms arm_bound
#print axioms tcp_run_bound

end RttSpec.Work
