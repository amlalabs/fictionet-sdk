import TcpEngineSpec.InnerKeep
import TcpEngineSpec.WorkRecv

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

open SendReach Work

theorem startedOf_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (ack : Int)
    (i : Inner c n t) (room : n < innerSlack)
    (_holds : holdsSequence t.state = true) (_notSent : t.state ≠ .synSent) :
    Inner c (n + 1) (startedOf t c p ack) := by
  have start := ackStart_inner ack i
  unfold startedOf
  split
  · exact ⟨start.wf, start.allowed, start.base, start.capacity, offeredWindow_le t p,
      start.within.mono (Nat.le_succ n), by omega, start.clock, start.carried,
      (start.mono (Nat.le_succ n) (by omega)).duplicateAcks⟩
  · exact start.mono (Nat.le_succ n) (by omega)

theorem startedOf_side {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (side : Side S Y D t) : Side S Y D (startedOf t c p ack) := by
  have start := InnerSide.ackStart_side t c ack side
  unfold startedOf
  split
  · exact start.of_view rfl
  · exact start

theorem clearRetainedSyn_inner {c : Choice} {n : Nat} {u : Tcb} (i : Inner c n u) :
    Inner c n { u with retainedSyn := none } :=
  ⟨i.wf, i.allowed, i.base, i.capacity, i.peerWindow, i.within, i.few, i.clock, i.carried,
    i.duplicateAcks⟩

theorem clearRetainedSyn_side {S Y D : Nat} {u : Tcb} (side : Side S Y D u) :
    Side S Y D { u with retainedSyn := none } := by
  exact Side.make side.capacity side.room side.chain side.idle side.syns side.fins
    side.finNone side.synSent side.order side.flight side.tsNodup side.tsLen side.tsUpper
    side.sackRange side.sackHist side.deferred side.deferredLen (fun _ h => by cases h)

/-- The ECN state passed from synchronized reception to ACK processing. -/
def synchronizedEcn (t : Tcb) (p : Segment) (ce : Bool) : Tcb :=
  if t.ecnActive && !p.syn then
    { updateRecent t p with
      echoCe := (ce && !p.data.isEmpty && decide (acceptable t p)) ||
        (t.echoCe && !p.header.flags.cwr) }
  else updateRecent t p

theorem synchronizedEcn_eq (t : Tcb) (p : Segment) (ce : Bool) :
    synchronizedEcn t p ce =
      (if t.ecnActive && !p.syn then
        { updateRecent t p with
          echoCe := (ce && !p.data.isEmpty && decide (acceptable t p)) ||
            (t.echoCe && !p.header.flags.cwr) }
      else updateRecent t p) := rfl

theorem synchronizedEcn_eq_syncStateOf (t : Tcb) (p : Segment) (ce : Bool) :
    synchronizedEcn t p ce = syncStateOf t p ce := rfl

theorem synchronizedEcn_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (ce : Bool)
    (i : Inner c n t) : Inner c n (synchronizedEcn t p ce) := by
  have recent := updateRecent_inner p i
  unfold synchronizedEcn
  split
  · exact ⟨recent.wf, recent.allowed, recent.base, recent.capacity, recent.peerWindow,
      recent.within, recent.few, recent.clock, recent.carried, recent.duplicateAcks⟩
  · exact recent

theorem synchronizedEcn_side {S Y D : Nat} (t : Tcb) (p : Segment) (ce : Bool)
    (side : Side S Y D t) : Side S Y D (synchronizedEcn t p ce) := by
  have recent := side.of_view (updateRecent_view t p)
  unfold synchronizedEcn
  split
  · exact recent.of_view rfl
  · exact recent

theorem synchronizedEcn_arm_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (ce : Bool)
    (i : Inner c n t) :
    Inner c n { updateRecent t p with
      echoCe := (ce && !p.data.isEmpty && decide (acceptable t p)) ||
        (t.echoCe && !p.header.flags.cwr) } := by
  have recent := updateRecent_inner p i
  exact ⟨recent.wf, recent.allowed, recent.base, recent.capacity, recent.peerWindow,
    recent.within, recent.few, recent.clock, recent.carried, recent.duplicateAcks⟩

theorem synchronizedEcn_arm_side {S Y D : Nat} (t : Tcb) (p : Segment) (ce : Bool)
    (side : Side S Y D t) :
    Side S Y D { updateRecent t p with
      echoCe := (ce && !p.data.isEmpty && decide (acceptable t p)) ||
        (t.echoCe && !p.header.flags.cwr) } := by
  have recent := side.of_view (updateRecent_view t p)
  exact recent.of_view rfl

#print axioms startedOf_inner
#print axioms startedOf_side
#print axioms clearRetainedSyn_inner
#print axioms clearRetainedSyn_side
#print axioms synchronizedEcn_eq
#print axioms synchronizedEcn_eq_syncStateOf
#print axioms synchronizedEcn_inner
#print axioms synchronizedEcn_side
#print axioms synchronizedEcn_arm_inner
#print axioms synchronizedEcn_arm_side

end TcpSpec
