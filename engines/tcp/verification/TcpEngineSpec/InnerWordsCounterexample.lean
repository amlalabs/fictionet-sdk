import TcpEngineSpec.Inner
import TcpEngineSpec.OwnedReceive

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

private def recoveryWitness : Tcb :=
  { state := .established, iss := 2 ^ 32, sndUna := 2 ^ 32 + 1, sndNext := 2 ^ 32 + 2,
    outstanding := [{ start := 2 ^ 32 + 1, data := [0] }],
    congestion := { mss := 1, ssthresh := horizon, fastRecovery := true } }

example : Inner ({} : Choice) 0 recoveryWitness ∧
    recoveryWitness.delivered < horizon - 2 ^ 32 ∧
    recoveryWitness.congestion.cwnd < horizon - 2 ^ 32 ∧
    recoveryWitness.congestion.duplicateAcks < horizon - 2 ^ 32 ∧
    recoveryWitness.congestion.mss ≤ 65535 ∧
    ¬ ((ackAdvance recoveryWitness {} {} (2 ^ 32 + 2)).congestion.cwnd : Int) <
      ((horizon - 2 ^ 32 : Nat) : Int) + (1 : Int) * 2 ^ 32 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_⟩
  · constructor <;>
      norm_num [recoveryWitness, Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf, Sent.length,
        Tcb.WindowWf, Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished,
        honoredWindow, largestWindow, Allowed, Tcb.Within, innerSlack, horizon,
        Tcb.Carried, Tcb.Opened, Tcb.Unacked, holdsSequence, Tcb.IssBelow,
        Tcb.SackSafe, Tcb.HistOk, Tcb.DeferredNoSack, Tcb.DeferredMore, Tcb.ScaleWord, Tcb.SynText, Tcb.PendingSyn,
        Tcb.SendFacts, Tcb.SendOut, Tcb.MssWord, Tcb.TextShort, Tcb.SendHigh, Tcb.SacksSep,
        Tcb.AllowanceWord, Tcb.SentOrder, Tcb.UpQueued, beforeEstablished, Scoreboard.Sep]
  · have value : (ackAdvance recoveryWitness {} {} (2 ^ 32 + 2)).congestion.cwnd =
        horizon := by decide
    rw [value]
    norm_num [horizon]

example : ¬ ((step recoveryWitness {} 0
    (.segment { segment := message (ack := some 2) } (2 ^ 32))).1.congestion.cwnd : Int) <
      ((horizon - 2 ^ 32 : Nat) : Int) + (1 : Int) * 2 ^ 32 := by decide

/-- The machine tests the threshold too (`Engine.Spent`, T0 07:44 ruling 5
and `WordsCounterexample.lean`), so it takes no work in this state: its
threshold is at the horizon. -/
example (pair : SocketPair) :
    (Engine.mk pair recoveryWitness [] [] none 40 24 16).Spent := by
  norm_num [Engine.Spent, recoveryWitness, horizon]

private def deliveryState (bytes : List UInt8) : Tcb :=
  { state := .established, iss := 2 ^ 32, sndUna := 2 ^ 32, sndNext := 2 ^ 32,
    rcvNext := 2 ^ 32 + 1, rcvWindow := 0, receiveCapacity := 2 ^ 32 + 1,
    ready := bytes, deliveryLimit := UInt64.ofNat (2 ^ 32 + 1),
    delivered := horizon - 2 ^ 32 - 1 }

private def deliveryWitness : Tcb := deliveryState (List.replicate (2 ^ 32 + 1) 0)

private theorem deliveryState_bound (bytes : List UInt8) (length : bytes.length = 2 ^ 32 + 1) :
    Inner ({} : Choice) 0 (deliveryState bytes) ∧
    (deliveryState bytes).delivered < horizon - 2 ^ 32 ∧
    (deliveryState bytes).congestion.cwnd < horizon - 2 ^ 32 ∧
    (deliveryState bytes).congestion.duplicateAcks < horizon - 2 ^ 32 ∧
    ¬ ((deliver (deliveryState bytes)).1.delivered : Int) <
      ((horizon - 2 ^ 32 : Nat) : Int) + (1 : Int) * 2 ^ 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;>
      norm_num [deliveryState, length, Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf,
        Tcb.WindowWf, Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished,
        honoredWindow, largestWindow, Allowed, Tcb.Within, innerSlack, horizon,
        Tcb.Carried, Tcb.Opened, Tcb.Unacked, holdsSequence, Tcb.IssBelow,
        Tcb.SackSafe, Tcb.HistOk, Tcb.DeferredNoSack, Tcb.DeferredMore, Tcb.ScaleWord, Tcb.SynText, Tcb.PendingSyn,
        Tcb.SendFacts, Tcb.SendOut, Tcb.MssWord, Tcb.TextShort, Tcb.SendHigh, Tcb.SacksSep,
        Tcb.AllowanceWord, Tcb.SentOrder, Tcb.UpQueued, beforeEstablished, Scoreboard.Sep]
  · norm_num [deliveryState, horizon]
  · norm_num [deliveryState, horizon]
  · norm_num [deliveryState, horizon]
  · rw [Owned.deliver_count]
    norm_num [deliveryState, length, horizon]

example : Inner ({} : Choice) 0 deliveryWitness ∧
    deliveryWitness.delivered < horizon - 2 ^ 32 ∧
    deliveryWitness.congestion.cwnd < horizon - 2 ^ 32 ∧
    deliveryWitness.congestion.duplicateAcks < horizon - 2 ^ 32 ∧
    ¬ ((deliver deliveryWitness).1.delivered : Int) <
      ((horizon - 2 ^ 32 : Nat) : Int) + (1 : Int) * 2 ^ 32 := by
  unfold deliveryWitness
  exact deliveryState_bound (List.replicate (2 ^ 32 + 1) (0 : UInt8))
    (by simp only [List.length_replicate])

private theorem deliveryState_live (bytes : List UInt8) (pair : SocketPair) :
    ¬ (Engine.mk pair (deliveryState bytes) [] [] none 40 24 16).Spent := by
  norm_num [Engine.Spent, deliveryState, horizon, largestWindow]

example (pair : SocketPair) :
    ¬ (Engine.mk pair deliveryWitness [] [] none 40 24 16).Spent := by
  unfold deliveryWitness
  exact deliveryState_live (List.replicate (2 ^ 32 + 1) (0 : UInt8)) pair

private theorem finishEffects_delivered (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.delivered = t.delivered := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.delivered = t.delivered)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

private theorem finalize_delivered (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : (finalize before c refresh after effects).1.delivered =
      after.delivered := by
  unfold finalize
  dsimp only
  exact finishEffects_delivered before _ _

private theorem step_delivered (t : Tcb) (c : Choice) (time : Tick) :
    (step t c time .deliver).1.delivered =
      t.delivered + min t.deliveryLimit.toNat t.ready.length := by
  change (finalize _ _ _ _ _).1.delivered = _
  rw [finalize_delivered]
  change (deliver (advance t time)).1.delivered = _
  rw [Owned.deliver_count]
  rfl

private theorem deliveryState_step (bytes : List UInt8) (length : bytes.length = 2 ^ 32 + 1) :
    ¬ ((step (deliveryState bytes) {} 0 .deliver).1.delivered : Int) <
      ((horizon - 2 ^ 32 : Nat) : Int) + (1 : Int) * 2 ^ 32 := by
  rw [step_delivered]
  norm_num [deliveryState, length, horizon]

example : ¬ ((step deliveryWitness {} 0 .deliver).1.delivered : Int) <
    ((horizon - 2 ^ 32 : Nat) : Int) + (1 : Int) * 2 ^ 32 := by
  unfold deliveryWitness
  exact deliveryState_step (List.replicate (2 ^ 32 + 1) (0 : UInt8))
    (by simp only [List.length_replicate])

end TcpSpec
