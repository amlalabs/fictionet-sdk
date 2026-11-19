import TcpEngineSpec.Inner
import TcpEngineSpec.SendStep

/-!
`Inner` cannot carry the existential send invariant under its existing
sub-function contracts. Take a default CLOSED TCB with send capacity one
and unsent text `[0]`. It satisfies `Inner` at zero slack and
`SendReach.Side 1 0 0`, with no outstanding entry. `zeroWindowProbe` sends
the byte and appends an entry while keeping CLOSED. Every `Side S Y D`
requires an empty outstanding queue in CLOSED, so the result has no such
invariant. The checked witness below has an empty outstanding queue.

Other contracts also lack the side conditions of their send lemmas.
Take SYN-SENT with ISS and SND.UNA equal to `2^32`, SND.NXT `2^32 + 1`,
one outstanding SYN at ISS, and every other field at its default.
Using the default choice, ACK `2^32 + 1` and a segment with sequence zero,
wire ACK one and all other fields at their defaults, `ackAdvance`,
`receiveAck`, `completeAck`, `receiveAccepted` and `receiveSynchronized`
leave SYN-SENT with SND.UNA equal to SND.NXT, contrary to `Side.synSent`.
This starting TCB satisfies `Inner` at zero slack and `Side 65535 0 0`.

`holdAcks` accepts any SACK-free effects. Starting from the CLOSED TCB
above, pass `more = true` and one segment effect with ACK zero, data `[0]`,
three MSS options and every other field at its default. It defers that
segment, contrary to `Side.deferred`'s bound of two options.

The other contracts use the send lemmas in `SendSide`, `SendHandlers`
and `SendStep`. The additional lemmas here remove unnecessary conditions
from state changes, supply the view-only leaves, and show that the
finalizers need only the SACK-free premise their `Inner` contracts have.
-/

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

namespace InnerSide

open SendReach

private def probeWitness : Tcb := { sendCapacity := 1, unsent := [0] }

example : Inner ({} : Choice) 0 probeWitness := by
  constructor <;>
    norm_num [probeWitness, Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf, Tcb.WindowWf,
      Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished, honoredWindow,
      largestWindow, Allowed, Tcb.Within, innerSlack, horizon, Tcb.Carried,
      Tcb.Opened, Tcb.Unacked, holdsSequence, Tcb.IssBelow, Tcb.SackSafe,
      Tcb.HistOk, Tcb.DeferredNoSack, Tcb.DeferredMore, Tcb.ScaleWord, Tcb.SynText, Tcb.PendingSyn,
        Tcb.SendFacts, Tcb.SendOut, Tcb.MssWord, Tcb.TextShort, Tcb.SendHigh, Tcb.SacksSep,
        Tcb.AllowanceWord, Tcb.SentOrder, Tcb.UpQueued, beforeEstablished, Scoreboard.Sep]

example : Side 1 0 0 probeWitness := by
  constructor <;>
    norm_num [probeWitness, view, dataCells, Chain, synCount, finCount, holdsSequence]

example : probeWitness.outstanding = [] := rfl

example : ¬ ∃ S Y D, Side S Y D (zeroWindowProbe probeWitness).1 := by
  rintro ⟨S, Y, D, side⟩
  have idle := side.idle (by decide)
  have nonempty : (zeroWindowProbe probeWitness).1.outstanding ≠ [] := by decide
  exact nonempty idle

private def synWitness : Tcb :=
  { state := .synSent, iss := 2 ^ 32, sndUna := 2 ^ 32, sndNext := 2 ^ 32 + 1,
    outstanding := [{ start := 2 ^ 32, syn := true }] }

example : Inner ({} : Choice) 0 synWitness := by
  constructor <;>
    norm_num [synWitness, Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf, Sent.length,
      Tcb.WindowWf, Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished,
      honoredWindow, largestWindow, Allowed, Tcb.Within, innerSlack, horizon,
      Tcb.Carried, Tcb.Opened, Tcb.Unacked, holdsSequence, Tcb.IssBelow,
      Tcb.SackSafe, Tcb.HistOk, Tcb.DeferredNoSack, Tcb.DeferredMore, Tcb.ScaleWord, Tcb.SynText, Tcb.PendingSyn,
        Tcb.SendFacts, Tcb.SendOut, Tcb.MssWord, Tcb.TextShort, Tcb.SendHigh, Tcb.SacksSep,
        Tcb.AllowanceWord, Tcb.SentOrder, Tcb.UpQueued, beforeEstablished, Scoreboard.Sep]

example : Side 65535 0 0 synWitness := by
  constructor <;>
    norm_num [synWitness, view, dataCells, Chain, Sent.length, synCount, finCount,
      holdsSequence]

example : ¬ ∃ S Y D, Side S Y D (ackAdvance synWitness {} {} (2 ^ 32 + 1)) := by
  rintro ⟨S, Y, D, side⟩
  have sent := side.synSent (by decide)
  have equal : (ackAdvance synWitness {} {} (2 ^ 32 + 1)).sndNext =
      (ackAdvance synWitness {} {} (2 ^ 32 + 1)).sndUna := by decide
  omega

example :
    let p := message (ack := some 1)
    [(receiveAck synWitness {} p (2 ^ 32 + 1)).1,
      (completeAck synWitness {} p (2 ^ 32 + 1)).1,
      (receiveAccepted synWitness {} p).1,
      (receiveSynchronized synWitness {} p false).1].map
        (fun t => (t.state, t.sndUna, t.sndNext)) =
      List.replicate 4 (.synSent, 2 ^ 32 + 1, 2 ^ 32 + 1) := by decide

private def deferredWitness : Segment :=
  message (ack := some 0) (data := [0]) (options := [.mss 1, .mss 1, .mss 1])

example : SackPlain [.segment deferredWitness] := by
  simp [SackPlain, Effect.NoSack, Segment.NoSack, deferredWitness, message]

example : ¬ ∃ S Y D,
    Side S Y D (holdAcks true (probeWitness, [.segment deferredWitness], false)).1 := by
  rintro ⟨S, Y, D, side⟩
  have deferred := side.deferred deferredWitness (by decide)
  have impossible : ¬ PlainSeg (S + 1) deferredWitness := by
    simp [PlainSeg, deferredWitness, message]
  exact impossible deferred

theorem takeTimestampSample_side {S Y D : Nat} (t : Tcb) (p : Segment) (ack : Int)
    (side : Side S Y D t) : Side S Y D (takeTimestampSample t p ack) :=
  side.of_view (takeTimestampSample_view t p ack)

theorem ackWindow_side {S Y D : Nat} (t : Tcb) (p : Segment) (ack : Int) (u : Tcb)
    (side : Side S Y D u) : Side S Y D (ackWindow t p ack u) :=
  side.of_view (ackWindow_view t p ack u)

theorem reactEcn_side {S Y D : Nat} (before after : Tcb) (p : Segment)
    (side : Side S Y D after) : Side S Y D (reactEcn before after p) :=
  side.of_view (reactEcn_view before after p)

theorem finishHandshake_side {S Y D : Nat} (t : Tcb) (c : Choice)
    (side : Side S Y D t) : Side S Y D (finishHandshake t c) :=
  side.of_view (finishHandshake_view t c)

theorem updatePath_side {S Y D : Nat} (t : Tcb) (mtu : Nat)
    (side : Side S Y D t) : Side S Y D (updatePath t mtu) :=
  side.of_view (updatePath_view t mtu)

theorem receiveSegment_side {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment)
    (iss : Int) (ce : Bool) (side : Side S Y D t) :
    Side S (max Y (p.data.length + Scoreboard.optionCells p)) D
      (receiveSegment t c p iss ce).1 := by
  have enlarged : Side S (max Y (p.data.length + Scoreboard.optionCells p)) D t := by
    refine { side with retained := ?_ }
    intro syn retained
    exact (side.retained syn retained).trans (Nat.le_max_left _ _)
  exact (SendReach.receiveSegment_side t c p iss ce enlarged (Nat.le_max_right _ _)).1

theorem ackStart_side {S Y D : Nat} (t : Tcb) (c : Choice) (ack : Int)
    (side : Side S Y D t) : Side S Y D (ackStart t c ack) := by
  have initial : Side S Y D (if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established } else t) := by
    split
    · rename_i state
      exact samestate_side t _ side
        (by dsimp only; rw [state]; split <;> rfl)
        (by dsimp only; split <;> simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact side
  unfold ackStart
  dsimp only
  split
  · exact finishHandshake_side _ c initial
  · exact initial

theorem ackFin_side {S Y D : Nat} (t : Tcb) (ack : Int) (u : Tcb)
    (side : Side S Y D u) (state : u.state = t.state) :
    Side S Y D (ackFin t ack u) := by
  unfold ackFin
  repeat' split
  all_goals first
    | exact side
    | exact flush_side u _ rfl side
    | exact enterTimeWait_side u (by simp_all [holdsSequence]) side

theorem sackCount_noSack (p : Segment) (plain : p.NoSack) : sackCount p.options = 0 := by
  have go : ∀ os : List TcpOption, (∀ bs, TcpOption.sack bs ∉ os) → sackCount os = 0 := by
    intro os
    induction os with
    | nil => intro _; rfl
    | cons o os ih =>
      intro no
      have rest := ih (fun bs mem => no bs (List.mem_cons_of_mem _ mem))
      cases o <;> simp_all [sackCount]
      exact ((no _).1 rfl).elim
  exact go p.options plain

theorem sacksAfter_side {S Y D : Nat} (before a : Tcb) (raw : Segment)
    (side : Side S Y D a) (plain : raw.NoSack) :
    (sacksAfter a (decorate before (wire before a raw) raw)).length ≤ 4 := by
  unfold sacksAfter
  split
  · refine (flatMap_sack _ ?_ _).trans ?_
    · intro o; cases o <;> simp [sackCount]
    · have bound := SendReach.decorate_sack before (wire before a raw) raw
      rw [sackCount_noSack raw plain] at bound
      omega
  · exact side.sackHist

theorem finishEffects_side {S Y D : Nat} (before t : Tcb) (effects : List Effect)
    (side : Side S Y D t) (plain : SackPlain effects) :
    Side S Y D (finishEffects before t effects).1 := by
  unfold finishEffects
  dsimp only
  have plain' : SackPlain (if effects.any (fun
      | .segment p => p.ack.isSome && !p.rst && !bareAck (.segment p)
      | _ => false) then effects.filter (fun e => !bareAck e) else effects) := by
    split
    · exact fun e he => plain e (List.mem_of_mem_filter he)
    · exact plain
  apply foldl_mem_keeps (fun acc : Tcb × List Effect => Side S Y D acc.1) _ _ _ _ side
  intro acc eff mem current
  cases eff with
  | segment raw =>
    have hist := histAfter_ok acc.1 (decorate before (wire before acc.1 raw) raw) current
    exact hist_side acc.1 _ (histAfter acc.1 (decorate before (wire before acc.1 raw) raw))
      (sacksAfter acc.1 (decorate before (wire before acc.1 raw) raw)) current rfl
      hist.1 hist.2.1 hist.2.2 (sacksAfter_side before acc.1 raw current (plain' _ mem))
  | _ => exact current

theorem finalize_side {S Y D : Nat} (before : Tcb) (c : Choice) (refresh : Bool)
    (after : Tcb) (effects : List Effect) (side : Side S Y D after)
    (plain : SackPlain effects) : Side S Y D (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  refine Side.of_view (finishEffects_side before _ _ ?mid ?_) rfl
  case mid => exact side.of_view rfl
  apply SackPlain.append
  · apply SackPlain.append plain
    split <;> simp [SackPlain, Effect.NoSack]
  · split <;> simp [SackPlain, Effect.NoSack]

#print axioms takeTimestampSample_side
#print axioms ackWindow_side
#print axioms reactEcn_side
#print axioms finishHandshake_side
#print axioms updatePath_side
#print axioms receiveSegment_side
#print axioms ackStart_side
#print axioms ackFin_side
#print axioms finishEffects_side
#print axioms finalize_side

end InnerSide

end TcpSpec
