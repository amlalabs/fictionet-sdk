import TcpEngineSpec.SendShort
import TcpEngineSpec.SendOutDef
import TcpEngineSpec.SacksSep
import TcpEngineSpec.AllowanceWord
import TcpEngineSpec.SentOrder
import TcpEngineSpec.UpQueued

/-!
# TS2's send facts, bundled for `Tcb.Carried`

`Tcb.SendFacts` is `Tcb.SendOut` (SendShort.lean: the MSS words, short
queue and deferred text, SND.NXT at least `2^32` while anything is in
flight), the separated SACK scoreboard (`Tcb.SacksSep`, SacksSep.lean),
`Tcb.AllowanceWord` (AllowanceWord.lean), the queue's order of counts
(`Tcb.SentOrder`, SentOrder.lean) and the send urgent pointer before
ESTABLISHED (`Tcb.UpQueued`, UpQueued.lean). TS2 proved each kept by
`step`; here each is kept by every sub-function an event calls, from the
per-function lemmas (`SendShort.*_same`, `*_good`, `ReceiveReach.*_keeps`,
`*_allowanceWord`, `*_sentOrder`, `*_upKeep`), so `Inner` can carry them.
-/

namespace TcpSpec

set_option autoImplicit false

open SendShort UpQueued


namespace SendFacts

theorem of_good {t u : Tcb} {fx : List Effect} (h : t.SendFacts) (g : Good t (u, fx))
    (k : ReceiveReach.Keeps t u) (a : u.AllowanceWord) (o : u.SentOrder) (q : u.UpQueued) :
    u.SendFacts :=
  ⟨g.1, k.2.2.1 h.2.1, a, o, q⟩

theorem of_same {t u : Tcb} (h : t.SendFacts) (s : Same t u) (k : ReceiveReach.Keeps t u)
    (a : u.AllowanceWord) (q : Keep t u) : u.SendFacts :=
  of_good h (Same.good (fx := []) h.1 s Quiet.nil) k a (SentOrder.of_same h.sentOrder s)
    (q.queued h.upQueued)

theorem of_same_sacks {t u : Tcb} (h : t.SendFacts) (s : Same t u)
    (sacks : u.peerSacks = t.peerSacks) (a : u.AllowanceWord) (q : Keep t u) : u.SendFacts :=
  ⟨(Same.good (fx := []) h.1 s Quiet.nil).1, by rw [sacks]; exact h.2.1, a,
    SentOrder.of_same h.sentOrder s, q.queued h.upQueued⟩

theorem updateRecent (t : Tcb) (p : Segment) (h : t.SendFacts) :
    (TcpSpec.updateRecent t p).SendFacts :=
  of_same h (updateRecent_same t p) (ReceiveReach.updateRecent_keeps t p)
    (updateRecent_allowanceWord t p h.allowance) (updateRecent_upKeep t p)

theorem flush (t : Tcb) (h : t.SendFacts) : (TcpSpec.flush t .closed).SendFacts :=
  of_same h (flush_same t .closed rfl) (ReceiveReach.flush_keeps t .closed)
    (flush_allowanceWord t .closed h.allowance) (flush_upKeep t .closed)

/-- `five`: the return to LISTEN comes from a state before ESTABLISHED
(`returnToListen_upQueued_counterexample`). -/
theorem returnToListen (t : Tcb) (five : beforeEstablished t.state = true) (h : t.SendFacts) :
    (TcpSpec.returnToListen t).SendFacts :=
  of_same h (returnToListen_same t) (ReceiveReach.returnToListen_keeps t)
    (returnToListen_allowanceWord t h.allowance) (returnToListen_upKeep t five)

theorem enterTimeWait (t : Tcb) (hs : holdsSequence t.state = true) (h : t.SendFacts) :
    (TcpSpec.enterTimeWait t).SendFacts :=
  of_same h (enterTimeWait_same t hs) (ReceiveReach.enterTimeWait_keeps t)
    (enterTimeWait_allowanceWord t h.allowance) (enterTimeWait_upKeep t)

/-- `five`: the first SYN is sent from CLOSED or LISTEN, where the queued
urgent pointer is bounded. -/
theorem startSyn (t : Tcb) (iss : Int) (passive : Bool) (cycle : 2 ^ 32 ≤ iss)
    (five : beforeEstablished t.state = true) (h : t.SendFacts) :
    (TcpSpec.startSyn t iss passive).1.SendFacts :=
  of_good h (startSyn_good t iss passive cycle h.1) (ReceiveReach.startSyn_keeps t iss passive)
    (startSyn_allowanceWord t iss passive h.allowance)
    (startSyn_sentOrder t iss passive) (startSyn_upQueued t iss passive h.upQueued five)

theorem receiveText (t : Tcb) (p : Segment) (h : t.SendFacts) :
    (TcpSpec.receiveText t p).1.SendFacts :=
  of_same_sacks h (receiveText_same t p) (Scoreboard.receiveText_peerSacks t p)
    (receiveText_allowanceWord t p h.allowance) (receiveText_upKeep t p)

theorem takeFin (t : Tcb) (h : t.SendFacts) : (TcpSpec.takeFin t).SendFacts :=
  of_same_sacks h (takeFin_same t) (Scoreboard.takeFin_peerSacks t) (takeFin_allowanceWord t h.allowance)
    (takeFin_upKeep t)

theorem settleFin (t : Tcb) (h : t.SendFacts) : (TcpSpec.settleFin t).SendFacts :=
  of_same_sacks h (settleFin_same (Same.refl t)) (Scoreboard.settleFin_peerSacks t)
    (settleFin_allowanceWord t h.allowance) (settleFin_upKeep t)

theorem receiveFin (t : Tcb) (p : Segment) (h : t.SendFacts) :
    (TcpSpec.receiveFin t p).1.SendFacts :=
  of_same_sacks h (receiveFin_same t p) (Scoreboard.receiveFin_peerSacks t p)
    (receiveFin_allowanceWord t p h.allowance) (receiveFin_upKeep t p)

theorem receiveUrgent (t : Tcb) (p : Segment) (h : t.SendFacts) :
    (TcpSpec.receiveUrgent t p).1.SendFacts :=
  of_same_sacks h (receiveUrgent_same t p) (Scoreboard.receiveUrgent_peerSacks t p)
    (receiveUrgent_allowanceWord t p h.allowance) (receiveUrgent_upKeep t p)

theorem receiveData (t : Tcb) (p : Segment) (h : t.SendFacts) :
    (TcpSpec.receiveData t p).1.SendFacts :=
  of_same h (receiveData_same t p) (ReceiveReach.receiveData_keeps t p)
    (receiveData_allowanceWord t p h.allowance) (receiveData_upKeep t p)

theorem acknowledge (t : Tcb) (c : Choice) (need : AckNeed) (h : t.SendFacts) :
    (TcpSpec.acknowledge t c need).1.SendFacts :=
  of_same h (acknowledge_same t c need) (ReceiveReach.acknowledge_keeps t c need)
    (acknowledge_allowanceWord t c need h.allowance) (acknowledge_upKeep t c need)

theorem challenge (t : Tcb) (h : t.SendFacts) : (TcpSpec.challenge t).1.SendFacts :=
  of_same h (challenge_same t) (ReceiveReach.challenge_keeps t) (challenge_allowanceWord t h.allowance)
    (challenge_upKeep t)

theorem takeTimestampSample (t : Tcb) (p : Segment) (ack : Int) (h : t.SendFacts) :
    (TcpSpec.takeTimestampSample t p ack).SendFacts :=
  of_same h (takeTimestampSample_same t p ack) (ReceiveReach.takeTimestampSample_keeps t p ack)
    (takeTimestampSample_allowanceWord t p ack h.allowance) (takeTimestampSample_upKeep t p ack)

theorem retransmitHead (t : Tcb) (h : t.SendFacts) : (TcpSpec.retransmitHead t).1.SendFacts :=
  of_good h (retransmitHead_good t h.1) (ReceiveReach.retransmitHead_keeps t)
    (retransmitHead_allowanceWord t h.allowance)
    (retransmitHead_sentOrder t h.sentOrder) ((retransmitHead_upKeep t).queued h.upQueued)

theorem ackAdvance (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SendFacts) :
    (TcpSpec.ackAdvance t c p ack).SendFacts :=
  of_good h (ackAdvance_good t c p ack h.1) (ReceiveReach.ackAdvance_keeps t c p ack)
    (ackAdvance_allowanceWord t c p ack h.allowance)
    (ackAdvance_sentOrder t c p ack h.sentOrder) ((ackAdvance_upKeep t c p ack).queued h.upQueued)

theorem ackWindow (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (h : u.SendFacts) :
    (TcpSpec.ackWindow t p ack u).SendFacts :=
  of_same h (ackWindow_same t p ack u) (ReceiveReach.ackWindow_keeps t p ack u)
    (ackWindow_allowanceWord t p ack u h.allowance) (ackWindow_upKeep t p ack u)

theorem ackFin (t : Tcb) (ack : Int) (u : Tcb) (state : u.state = t.state) (h : u.SendFacts) :
    (TcpSpec.ackFin t ack u).SendFacts :=
  of_same h (ackFin_same t ack u state) (ReceiveReach.ackFin_keeps t ack u)
    (ackFin_allowanceWord t ack u h.allowance) (ackFin_upKeep t ack u)

theorem reactEcn (before after : Tcb) (p : Segment) (h : after.SendFacts) :
    (TcpSpec.reactEcn before after p).SendFacts :=
  of_same h (reactEcn_same before after p) (ReceiveReach.reactEcn_keeps before after p)
    (reactEcn_allowanceWord before after p h.allowance) (reactEcn_upKeep before after p)

theorem sendFin (t : Tcb) (h : t.SendFacts) : (TcpSpec.sendFin t).1.SendFacts :=
  of_good h (sendFin_good t h.1) (ReceiveReach.sendFin_keeps t) (sendFin_allowanceWord t h.allowance)
    (sendFin_sentOrder t h.sentOrder) ((sendFin_upKeep t).queued h.upQueued)

theorem dispatch (t : Tcb) (c : Choice) (count : Nat) (h : t.SendFacts) :
    (TcpSpec.dispatch t c count).1.SendFacts :=
  of_good h (dispatch_good t c count h.1) (ReceiveReach.dispatch_keeps t c count)
    (dispatch_allowanceWord t c count h.allowance)
    (dispatch_sentOrder t c count h.sentOrder) ((dispatch_upKeep t c count).queued h.upQueued)

theorem receiveAck (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SendFacts) :
    (TcpSpec.receiveAck t c p ack).1.SendFacts :=
  of_good h (receiveAck_good t c p ack h.1) (ReceiveReach.receiveAck_keeps t c p ack)
    (receiveAck_allowanceWord t c p ack h.allowance)
    (receiveAck_sentOrder t c p ack h.sentOrder) ((receiveAck_upKeep t c p ack).queued h.upQueued)

theorem finishHandshake (t : Tcb) (c : Choice) (h : t.SendFacts) :
    (TcpSpec.finishHandshake t c).SendFacts :=
  of_same h (finishHandshake_same t c) (ReceiveReach.finishHandshake_keeps t c)
    (finishHandshake_allowanceWord t c h.allowance) (finishHandshake_upKeep t c)

theorem receiveReset (t : Tcb) (h : t.SendFacts) : (TcpSpec.receiveReset t).1.SendFacts :=
  of_good h (receiveReset_good t h.1) (ReceiveReach.receiveReset_keeps t)
    (receiveReset_allowanceWord t h.allowance)
    (receiveReset_sentOrder t) ((receiveReset_upKeep t).queued h.upQueued)

theorem ackStart (t : Tcb) (c : Choice) (ack : Int) (h : t.SendFacts) :
    (TcpSpec.ackStart t c ack).SendFacts :=
  of_same h (ackStart_same t c ack) (ReceiveReach.ackStart_keeps t c ack)
    (ackStart_allowanceWord t c ack h.allowance) (ackStart_upKeep t c ack)

theorem retainedData (t : Tcb) (ack : Int) (u : Tcb) (h : u.SendFacts) :
    (TcpSpec.retainedData t ack u).1.SendFacts :=
  of_good h (retainedData_good t ack u h.1) (ReceiveReach.retainedData_keeps t ack u)
    (retainedData_allowanceWord t ack u h.allowance)
    (retainedData_sentOrder t ack u h.sentOrder) ((retainedData_upKeep t ack u).queued h.upQueued)

theorem completeAck (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SendFacts) :
    (TcpSpec.completeAck t c p ack).1.SendFacts :=
  of_good h (completeAck_good t c p ack h.1) (ReceiveReach.completeAck_keeps t c p ack)
    (completeAck_allowanceWord t c p ack h.allowance)
    (completeAck_sentOrder t c p ack h.sentOrder) ((completeAck_upKeep t c p ack).queued h.upQueued)

theorem receiveAccepted (t : Tcb) (c : Choice) (p : Segment) (h : t.SendFacts) :
    (TcpSpec.receiveAccepted t c p).1.SendFacts :=
  of_good h (receiveAccepted_good t c p h.1) (ReceiveReach.receiveAccepted_keeps t c p)
    (receiveAccepted_allowanceWord t c p h.allowance)
    (receiveAccepted_sentOrder t c p h.sentOrder) ((receiveAccepted_upKeep t c p).queued h.upQueued)

theorem receiveSynchronized (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) (h : t.SendFacts) :
    (TcpSpec.receiveSynchronized t c p ce).1.SendFacts :=
  of_good h (receiveSynchronized_good t c p ce h.1)
    (ReceiveReach.receiveSynchronized_keeps t c p ce)
    (receiveSynchronized_allowanceWord t c p ce h.allowance)
    (receiveSynchronized_sentOrder t c p ce h.sentOrder)
    ((receiveSynchronized_upKeep t c p ce).queued h.upQueued)

theorem reject (t : Tcb) (h : t.SendFacts) : (TcpSpec.reject t).1.SendFacts :=
  of_good h (reject_good t h.1) (ReceiveReach.reject_keeps t) (reject_allowanceWord t h.allowance)
    (SentOrder.of_nil rfl) ((reject_upKeep t).queued h.upQueued)

theorem abort (t : Tcb) (h : t.SendFacts) : (TcpSpec.abort t).1.SendFacts :=
  of_good h (abort_good t h.1) (ReceiveReach.abort_keeps t) (abort_allowanceWord t h.allowance)
    (abort_sentOrder t h.sentOrder) ((abort_upKeep t).queued h.upQueued)

theorem receiveSegment (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (cycle : 2 ^ 32 ≤ iss) (h : t.SendFacts) :
    (TcpSpec.receiveSegment t c p iss ce).1.SendFacts :=
  of_good h (receiveSegment_good t c p iss ce cycle h.1)
    (ReceiveReach.receiveSegment_keeps t c p iss ce)
    (receiveSegment_allowanceWord t c p iss ce h.allowance)
    (receiveSegment_sentOrder t c p iss ce h.sentOrder)
    (receiveSegment_upQueued t c p iss ce h.upQueued)

theorem deliver (t : Tcb) (h : t.SendFacts) : (TcpSpec.deliver t).1.SendFacts :=
  of_good h (deliver_good t h.1) (ReceiveReach.deliver_keeps t) (deliver_allowanceWord t h.allowance)
    (deliver_sentOrder t h.sentOrder) ((deliver_upKeep t).queued h.upQueued)

/-- `active`: the probe runs only in a state that sends text
(`zeroWindowProbe_upQueued_counterexample`). -/
theorem zeroWindowProbe (t : Tcb) (high : 2 ^ 32 ≤ t.sndNext) (active : sending t = true)
    (h : t.SendFacts) : (TcpSpec.zeroWindowProbe t).1.SendFacts :=
  of_good h (zeroWindowProbe_good t h.1 high) (ReceiveReach.zeroWindowProbe_keeps t)
    (zeroWindowProbe_allowanceWord t h.allowance)
    (zeroWindowProbe_sentOrder t h.sentOrder) ((zeroWindowProbe_upKeep t active).queued h.upQueued)

/-- The TCB part of `sendKeepAlive`: a flush to CLOSED or two timer fields. -/
theorem sendKeepAlive (t : Tcb) (c : Choice) (h : t.SendFacts) :
    (TcpSpec.sendKeepAlive t c).1.SendFacts := by
  have s : Same t (TcpSpec.sendKeepAlive t c).1 := by
    unfold TcpSpec.sendKeepAlive
    split
    · exact flush_same t .closed rfl
    · exact Same.rfl' rfl rfl rfl rfl rfl rfl
  exact of_same h s (ReceiveReach.sendKeepAlive_keeps t c) (sendKeepAlive_allowanceWord t c h.allowance)
    (sendKeepAlive_upKeep t c)

theorem poll (t : Tcb) (c : Choice) (h : t.SendFacts) : (TcpSpec.poll t c).1.SendFacts :=
  of_good h (poll_good t c h.1) (ReceiveReach.poll_keeps t c) (poll_allowanceWord t c h.allowance)
    (poll_sentOrder t c h.sentOrder) ((poll_upKeep t c).queued h.upQueued)

theorem receiveIcmp (t : Tcb) (e : IcmpError) (h : t.SendFacts) :
    (TcpSpec.receiveIcmp t e).1.SendFacts :=
  of_good h (receiveIcmp_good t e h.1) (ReceiveReach.receiveIcmp_keeps t e)
    (receiveIcmp_allowanceWord t e h.allowance)
    (receiveIcmp_sentOrder t e h.sentOrder) ((receiveIcmp_upKeep t e).queued h.upQueued)

theorem updatePath (t : Tcb) (mtu : Nat) (h : t.SendFacts) :
    (TcpSpec.updatePath t mtu).SendFacts :=
  of_good h (updatePath_good t mtu h.1) (ReceiveReach.updatePath_keeps t mtu)
    (updatePath_allowanceWord t mtu h.allowance)
    (SentOrder.of_out h.sentOrder rfl) ((updatePath_upKeep t mtu).queued h.upQueued)

/-- `holdAcks` defers segments of the event's own effects, so their text
bound comes from the effects: `sends` is that bound. -/
theorem holdAcks (more : Bool) (r : Tcb × List Effect × Bool)
    (sends : SendShort.Sends (SendShort.High r.1) r.2.1) (h : r.1.SendFacts) :
    (TcpSpec.holdAcks more r).1.SendFacts :=
  of_good h (holdAcks_good r.1 more r ⟨h.1, id, sends⟩) (ReceiveReach.holdAcks_keeps more r)
    (holdAcks_allowanceWord more r h.allowance)
    (holdAcks_sentOrder more r h.sentOrder) ((holdAcks_upKeep more r).queued h.upQueued)

theorem finishEffects (before t : Tcb) (effects : List Effect) (h : t.SendFacts) :
    (TcpSpec.finishEffects before t effects).1.SendFacts :=
  ⟨finishEffects_sendOut before t effects h.1,
    by rw [Scoreboard.finishEffects_peerSacks]; exact h.2.1,
    finishEffects_allowanceWord before t effects h.allowance,
    finishEffects_sentOrder before t effects h.sentOrder,
    (finishEffects_upKeep before t effects).queued h.upQueued⟩

theorem finalize (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.SendFacts) :
    (TcpSpec.finalize before c refresh after effects).1.SendFacts :=
  ⟨finalize_sendOut before c refresh after effects h.1,
    (ReceiveReach.finalize_keeps before after c refresh effects).2.2.1 h.2.1,
    finalize_allowanceWord before c refresh after effects h.allowance,
    finalize_sentOrder before c refresh after effects h.sentOrder,
    (finalize_upKeep before c refresh after effects).queued h.upQueued⟩

theorem stepCore (t : Tcb) (c : Choice) (ev : Event) (cycle : ev.IssFloor) (h : t.SendFacts) :
    (TcpSpec.stepCore t c ev).1.SendFacts :=
  of_good h (stepCore_good t c ev cycle h.1) (ReceiveReach.stepCore_keeps t c ev)
    (stepCore_allowanceWord t c ev h.allowance)
    (stepCore_sentOrder t c ev h.sentOrder) (stepCore_upQueued t c ev h.upQueued)

theorem step (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (cycle : ev.IssInCycle)
    (h : t.SendFacts) : (TcpSpec.step t c time ev).1.SendFacts :=
  ⟨step_sendOut t c time ev h.1 cycle, step_sacksSep t c time ev h.2.1,
    step_allowanceWord t c time ev h.allowance, step_sentOrder t c time ev h.sentOrder,
    step_upQueued t c time ev h.upQueued⟩

theorem initial (config : Tcb) (recovery : Bool) : (TcpSpec.initial config recovery).SendFacts :=
  ⟨initial_sendOut config recovery, initial_sacksSep config recovery,
    initial_allowanceWord config recovery, initial_sentOrder config recovery,
    initial_upQueued config recovery⟩

end SendFacts

end TcpSpec
