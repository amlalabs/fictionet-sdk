import TcpEngineSpec.Inner
import TcpEngineSpec.SendSide
import TcpEngineSpec.WorkRecv

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

open Work

private def probeFoldWitness : Tcb :=
  { state := .synSent, iss := 2 ^ 32, sndUna := 2 ^ 32,
    sndNext := 2 ^ 32 + 1, unsent := [0] }

/-- A persist probe can queue text while the caller is still in SYN-SENT. -/
example : Inner ({} : Choice) 0 probeFoldWitness ∧
    ¬ (zeroWindowProbe probeFoldWitness).1.SynText := by
  constructor
  · constructor <;> norm_num [probeFoldWitness, Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf, Tcb.WindowWf,
      Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished, honoredWindow,
      largestWindow, Allowed, Tcb.Within, innerSlack, horizon, Tcb.Carried,
      Tcb.Opened, Tcb.Unacked, holdsSequence, Tcb.IssBelow, Tcb.SackSafe, Tcb.HistOk,
      Tcb.DeferredNoSack, Tcb.DeferredMore, Tcb.ScaleWord, Tcb.SynText, Tcb.PendingSyn,
        Tcb.SendFacts, Tcb.SendOut, Tcb.MssWord, Tcb.TextShort, Tcb.SendHigh, Tcb.SacksSep,
        Tcb.AllowanceWord, Tcb.SentOrder, Tcb.UpQueued, beforeEstablished, Scoreboard.Sep]
  · intro h
    have empty := h (Or.inl rfl)
    have queue : (zeroWindowProbe probeFoldWitness).1.outstanding =
        [{ start := 2 ^ 32 + 1, data := [0], psh := true, probe := true }] := by decide
    rw [queue] at empty
    have bad := empty _ List.mem_cons_self
    cases bad

/-- Updating the path accepts an arbitrary natural number in isolation. -/
example :
    let t : Tcb := {}
    Inner ({} : Choice) 0 t ∧ ¬ (updatePath t (2 ^ 32)).MtuWord := by
  dsimp only
  constructor
  · constructor <;> norm_num [Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf, Tcb.WindowWf,
      Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished, honoredWindow,
      largestWindow, Allowed, Tcb.Within, innerSlack, horizon, Tcb.Carried,
      Tcb.Opened, Tcb.Unacked, holdsSequence, Tcb.IssBelow, Tcb.SackSafe, Tcb.HistOk,
      Tcb.DeferredNoSack, Tcb.DeferredMore, Tcb.ScaleWord, Tcb.SynText, Tcb.PendingSyn,
        Tcb.SendFacts, Tcb.SendOut, Tcb.MssWord, Tcb.TextShort, Tcb.SendHigh, Tcb.SacksSep,
        Tcb.AllowanceWord, Tcb.SentOrder, Tcb.UpQueued, beforeEstablished, Scoreboard.Sep]
  · norm_num [Tcb.MtuWord, updatePath]

def dispatchEntry (t : Tcb) (c : Choice) (count : Nat) : Sent :=
  let u := restarted t c
  { start := u.sndNext, data := u.unsent.take count,
    psh := decide (count = u.unsent.length), firstSentAt := u.now, sentAt := u.now }

def dispatchSent (t : Tcb) (c : Choice) (count : Nat) : Tcb :=
  let u := restarted t c
  { u with
    sndNext := u.sndNext + count, unsent := u.unsent.drop count, lastSentAt := u.now,
    outstanding := u.outstanding ++ [dispatchEntry t c count],
    congestion := { u.congestion with
      limitedSent := u.congestion.limitedSent + beyondCwnd u count },
    timing := u.timing.or (some ⟨u.sndNext, u.sndNext + count, u.now⟩) }

/-- The ECN state passed from synchronized reception to ACK processing. -/
def synchronizedEcn (t : Tcb) (p : Segment) (ce : Bool) : Tcb :=
  if t.ecnActive && !p.syn then
    { updateRecent t p with
      echoCe := (ce && !p.data.isEmpty && decide (acceptable t p)) ||
        (t.echoCe && !p.header.flags.cwr) }
  else updateRecent t p

namespace CarriedFold

theorem flush_pathMtu (t : Tcb) (state : State) (h : t.pathMtu < 2 ^ 32) :
    (flush t state).pathMtu < 2 ^ 32 := (flush_more t state h).2.1

theorem flush_probeMtu (t : Tcb) (state : State) (h : t.pathMtu < 2 ^ 32) :
    ∀ s ∈ (flush t state).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (flush_more t state h).2.2

theorem returnToListen_pathMtu (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    (returnToListen t).pathMtu < 2 ^ 32 := (returnToListen_more t h).2.1

theorem returnToListen_probeMtu (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    ∀ s ∈ (returnToListen t).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (returnToListen_more t h).2.2

theorem enterTimeWait_pathMtu (t : Tcb) (h : t.More) :
    (enterTimeWait t).pathMtu < 2 ^ 32 := (enterTimeWait_more t h).2.1

theorem enterTimeWait_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (enterTimeWait t).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (enterTimeWait_more t h).2.2

theorem startSyn_pathMtu (t : Tcb) (iss : Int) (passive : Bool) (h : t.More) :
    (startSyn t iss passive).1.pathMtu < 2 ^ 32 := (startSyn_more t iss passive h).2.1

theorem startSyn_probeMtu (t : Tcb) (iss : Int) (passive : Bool) (h : t.More) :
    ∀ s ∈ (startSyn t iss passive).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (startSyn_more t iss passive h).2.2

theorem finishHandshake_pathMtu (t : Tcb) (c : Choice) (h : t.More) :
    (finishHandshake t c).pathMtu < 2 ^ 32 := (finishHandshake_more t c h).2.1

theorem finishHandshake_probeMtu (t : Tcb) (c : Choice) (h : t.More) :
    ∀ s ∈ (finishHandshake t c).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (finishHandshake_more t c h).2.2

theorem updateRecent_pathMtu (t : Tcb) (p : Segment) (h : t.More) :
    (updateRecent t p).pathMtu < 2 ^ 32 := (updateRecent_more t p h).2.1

theorem updateRecent_probeMtu (t : Tcb) (p : Segment) (h : t.More) :
    ∀ s ∈ (updateRecent t p).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (updateRecent_more t p h).2.2

theorem receiveText_pathMtu (t : Tcb) (p : Segment) (h : t.More) :
    (receiveText t p).1.pathMtu < 2 ^ 32 := (receiveText_more t p h).2.1

theorem receiveText_probeMtu (t : Tcb) (p : Segment) (h : t.More) :
    ∀ s ∈ (receiveText t p).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveText_more t p h).2.2

theorem settleFin_pathMtu (t : Tcb) (h : t.More) :
    (settleFin t).pathMtu < 2 ^ 32 := (settleFin_more t h).2.1

theorem settleFin_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (settleFin t).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (settleFin_more t h).2.2

theorem takeFin_pathMtu (t : Tcb) (h : t.More) :
    (takeFin t).pathMtu < 2 ^ 32 := (takeFin_more t h).2.1

theorem takeFin_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (takeFin t).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (takeFin_more t h).2.2

theorem receiveUrgent_pathMtu (t : Tcb) (p : Segment) (h : t.More) :
    (receiveUrgent t p).1.pathMtu < 2 ^ 32 := (receiveUrgent_more t p h).2.1

theorem receiveUrgent_probeMtu (t : Tcb) (p : Segment) (h : t.More) :
    ∀ s ∈ (receiveUrgent t p).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveUrgent_more t p h).2.2

theorem receiveData_pathMtu (t : Tcb) (p : Segment) (h : t.More) :
    (receiveData t p).1.pathMtu < 2 ^ 32 := (receiveData_more t p h).2.1

theorem receiveData_probeMtu (t : Tcb) (p : Segment) (h : t.More) :
    ∀ s ∈ (receiveData t p).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveData_more t p h).2.2

theorem acknowledge_pathMtu (t : Tcb) (c : Choice) (need : AckNeed) (h : t.More) :
    (acknowledge t c need).1.pathMtu < 2 ^ 32 := (acknowledge_more t c need h).2.1

theorem acknowledge_probeMtu (t : Tcb) (c : Choice) (need : AckNeed) (h : t.More) :
    ∀ s ∈ (acknowledge t c need).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (acknowledge_more t c need h).2.2

theorem challenge_pathMtu (t : Tcb) (h : t.More) :
    (challenge t).1.pathMtu < 2 ^ 32 := (challenge_more t h).2.1

theorem challenge_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (challenge t).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (challenge_more t h).2.2

theorem updatePath_pathMtu (t : Tcb) (mtu : Nat) (h : t.More) (bound : mtu < 2 ^ 32) :
    (updatePath t mtu).pathMtu < 2 ^ 32 := (updatePath_more t mtu h bound).2.1

theorem updatePath_probeMtu (t : Tcb) (mtu : Nat) (h : t.More) (bound : mtu < 2 ^ 32) :
    ∀ s ∈ (updatePath t mtu).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (updatePath_more t mtu h bound).2.2

theorem reactEcn_pathMtu (before after : Tcb) (p : Segment) (h : after.More) :
    (reactEcn before after p).pathMtu < 2 ^ 32 := (reactEcn_more before after p h).2.1

theorem reactEcn_probeMtu (before after : Tcb) (p : Segment) (h : after.More) :
    ∀ s ∈ (reactEcn before after p).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (reactEcn_more before after p h).2.2

theorem ackWindow_pathMtu (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (h : u.More) :
    (ackWindow t p ack u).pathMtu < 2 ^ 32 := (ackWindow_more t p ack u h).2.1

theorem ackWindow_probeMtu (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (h : u.More) :
    ∀ s ∈ (ackWindow t p ack u).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (ackWindow_more t p ack u h).2.2

theorem ackFin_pathMtu (t : Tcb) (ack : Int) (u : Tcb) (h : u.More) :
    (ackFin t ack u).pathMtu < 2 ^ 32 := (ackFin_more t ack u h).2.1

theorem ackFin_probeMtu (t : Tcb) (ack : Int) (u : Tcb) (h : u.More) :
    ∀ s ∈ (ackFin t ack u).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (ackFin_more t ack u h).2.2

theorem retransmitHead_pathMtu (t : Tcb) (h : t.More) :
    (retransmitHead t).1.pathMtu < 2 ^ 32 := (retransmitHead_more t h).2.1

theorem retransmitHead_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (retransmitHead t).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (retransmitHead_more t h).2.2

theorem takeTimestampSample_pathMtu (t : Tcb) (p : Segment) (ack : Int) (h : t.More) :
    (takeTimestampSample t p ack).pathMtu < 2 ^ 32 := (takeTimestampSample_more t p ack h).2.1

theorem takeTimestampSample_probeMtu (t : Tcb) (p : Segment) (ack : Int) (h : t.More) :
    ∀ s ∈ (takeTimestampSample t p ack).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (takeTimestampSample_more t p ack h).2.2

theorem ackAdvance_pathMtu (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    (ackAdvance t c p ack).pathMtu < 2 ^ 32 := (ackAdvance_more t c p ack h).2.1

theorem ackAdvance_probeMtu (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    ∀ s ∈ (ackAdvance t c p ack).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (ackAdvance_more t c p ack h).2.2

theorem sendFin_pathMtu (t : Tcb) (h : t.More) :
    (sendFin t).1.pathMtu < 2 ^ 32 := (sendFin_more t h).2.1

theorem sendFin_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (sendFin t).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (sendFin_more t h).2.2

theorem dispatch_pathMtu (t : Tcb) (c : Choice) (count : Nat) (h : t.More) :
    (dispatch t c count).1.pathMtu < 2 ^ 32 := (dispatch_more t c count h).2.1

theorem dispatch_probeMtu (t : Tcb) (c : Choice) (count : Nat) (h : t.More) :
    ∀ s ∈ (dispatch t c count).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (dispatch_more t c count h).2.2

theorem receiveAck_pathMtu (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    (receiveAck t c p ack).1.pathMtu < 2 ^ 32 := (receiveAck_more t c p ack h).2.1

theorem receiveAck_probeMtu (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    ∀ s ∈ (receiveAck t c p ack).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveAck_more t c p ack h).2.2

theorem retainedData_pathMtu (t : Tcb) (ack : Int) (u : Tcb) (h : u.More) :
    (retainedData t ack u).1.pathMtu < 2 ^ 32 := (retainedData_more t ack u h).2.1

theorem retainedData_probeMtu (t : Tcb) (ack : Int) (u : Tcb) (h : u.More) :
    ∀ s ∈ (retainedData t ack u).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (retainedData_more t ack u h).2.2

theorem ackStart_pathMtu (t : Tcb) (c : Choice) (ack : Int) (h : t.More) :
    (ackStart t c ack).pathMtu < 2 ^ 32 := (ackStart_more t c ack h).2.1

theorem ackStart_probeMtu (t : Tcb) (c : Choice) (ack : Int) (h : t.More) :
    ∀ s ∈ (ackStart t c ack).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (ackStart_more t c ack h).2.2

theorem completeAck_pathMtu (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    (completeAck t c p ack).1.pathMtu < 2 ^ 32 := (completeAck_more t c p ack h).2.1

theorem completeAck_probeMtu (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    ∀ s ∈ (completeAck t c p ack).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (completeAck_more t c p ack h).2.2

theorem receiveAccepted_pathMtu (t : Tcb) (c : Choice) (p : Segment) (h : t.More) :
    (receiveAccepted t c p).1.pathMtu < 2 ^ 32 := (receiveAccepted_more t c p h).2.1

theorem receiveAccepted_probeMtu (t : Tcb) (c : Choice) (p : Segment) (h : t.More) :
    ∀ s ∈ (receiveAccepted t c p).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveAccepted_more t c p h).2.2

theorem receiveReset_pathMtu (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    (receiveReset t).1.pathMtu < 2 ^ 32 := (receiveReset_more t h).2.1

theorem receiveReset_probeMtu (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    ∀ s ∈ (receiveReset t).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveReset_more t h).2.2

theorem receiveSynchronized_pathMtu (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.More) :
    (receiveSynchronized t c p ce).1.pathMtu < 2 ^ 32 := (receiveSynchronized_more t c p ce h).2.1

theorem receiveSynchronized_probeMtu (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.More) :
    ∀ s ∈ (receiveSynchronized t c p ce).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveSynchronized_more t c p ce h).2.2

theorem receiveSegment_pathMtu (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.More) :
    (receiveSegment t c p iss ce).1.pathMtu < 2 ^ 32 := (receiveSegment_more t c p iss ce h).2.1

theorem receiveSegment_probeMtu (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.More) :
    ∀ s ∈ (receiveSegment t c p iss ce).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveSegment_more t c p iss ce h).2.2

theorem reject_pathMtu (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    (reject t).1.pathMtu < 2 ^ 32 := (reject_more t h).2.1

theorem reject_probeMtu (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    ∀ s ∈ (reject t).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (reject_more t h).2.2

theorem abort_pathMtu (t : Tcb) (h : t.More) :
    (abort t).1.pathMtu < 2 ^ 32 := (abort_more t h).2.1

theorem abort_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (abort t).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (abort_more t h).2.2

theorem deliver_pathMtu (t : Tcb) (h : t.More) :
    (deliver t).1.pathMtu < 2 ^ 32 := (deliver_more t h).2.1

theorem deliver_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (deliver t).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (deliver_more t h).2.2

theorem zeroWindowProbe_pathMtu (t : Tcb) (h : t.More) :
    (zeroWindowProbe t).1.pathMtu < 2 ^ 32 := (zeroWindowProbe_more t h).2.1

theorem zeroWindowProbe_probeMtu (t : Tcb) (h : t.More) :
    ∀ s ∈ (zeroWindowProbe t).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (zeroWindowProbe_more t h).2.2

theorem sendKeepAlive_pathMtu (t : Tcb) (c : Choice) (h : t.More) :
    (sendKeepAlive t c).1.pathMtu < 2 ^ 32 := (sendKeepAlive_more t c h).2.1

theorem sendKeepAlive_probeMtu (t : Tcb) (c : Choice) (h : t.More) :
    ∀ s ∈ (sendKeepAlive t c).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (sendKeepAlive_more t c h).2.2

theorem poll_pathMtu (t : Tcb) (c : Choice) (h : t.More) :
    (poll t c).1.pathMtu < 2 ^ 32 := (poll_more t c h).2.1

theorem poll_probeMtu (t : Tcb) (c : Choice) (h : t.More) :
    ∀ s ∈ (poll t c).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (poll_more t c h).2.2

theorem receiveIcmp_pathMtu (t : Tcb) (e : IcmpError) (h : t.More) :
    (receiveIcmp t e).1.pathMtu < 2 ^ 32 := (receiveIcmp_more t e h).2.1

theorem receiveIcmp_probeMtu (t : Tcb) (e : IcmpError) (h : t.More) :
    ∀ s ∈ (receiveIcmp t e).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (receiveIcmp_more t e h).2.2

theorem holdAcks_pathMtu (more : Bool) (r : Tcb × List Effect × Bool) (h : r.1.More) :
    (holdAcks more r).1.pathMtu < 2 ^ 32 := (holdAcks_more more r h).2.1

theorem holdAcks_probeMtu (more : Bool) (r : Tcb × List Effect × Bool) (h : r.1.More) :
    ∀ s ∈ (holdAcks more r).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (holdAcks_more more r h).2.2

theorem finishEffects_pathMtu (before t : Tcb) (effects : List Effect) (h : t.More) :
    (finishEffects before t effects).1.pathMtu < 2 ^ 32 := (finishEffects_more before t effects h).2.1

theorem finishEffects_probeMtu (before t : Tcb) (effects : List Effect) (h : t.More) :
    ∀ s ∈ (finishEffects before t effects).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (finishEffects_more before t effects h).2.2

theorem finalize_pathMtu (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.More) :
    (finalize before c refresh after effects).1.pathMtu < 2 ^ 32 := (finalize_more before c refresh after effects h).2.1

theorem finalize_probeMtu (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.More) :
    ∀ s ∈ (finalize before c refresh after effects).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (finalize_more before c refresh after effects h).2.2

theorem stepCore_pathMtu (t : Tcb) (c : Choice) (ev : Event) (h : t.More) :
    (stepCore t c ev).1.pathMtu < 2 ^ 32 := (stepCore_more t c ev h).2.1

theorem stepCore_probeMtu (t : Tcb) (c : Choice) (ev : Event) (h : t.More) :
    ∀ s ∈ (stepCore t c ev).1.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 :=
  (stepCore_more t c ev h).2.2

end CarriedFold

theorem dispatchSent_scaleWord (t : Tcb) (c : Choice) (count : Nat)
    (h : t.ScaleWord) : (dispatchSent t c count).ScaleWord := h

theorem dispatchSent_synText (t : Tcb) (c : Choice) (count : Nat)
    (send : sending (restarted t c) = true) : (dispatchSent t c count).SynText := by
  intro state
  change t.state = .synSent ∨ t.state = .synReceived at state
  rcases state with state | state <;> simp [sending, restarted, state] at send

theorem dispatchSent_pendingSyn (t : Tcb) (c : Choice) (count : Nat)
    (h : t.PendingSyn) : (dispatchSent t c count).PendingSyn := h

theorem dispatchSent_pathMtu (t : Tcb) (c : Choice) (count : Nat)
    (h : t.pathMtu < 2 ^ 32) : (dispatchSent t c count).pathMtu < 2 ^ 32 := h

theorem dispatchSent_probeMtu (t : Tcb) (c : Choice) (count : Nat) (h : t.MtuWord) :
    ∀ s ∈ (dispatchSent t c count).outstanding, ∀ m,
      s.probeMtu = some m → m < 2 ^ 32 := by
  intro s mem m probe
  change s ∈ t.outstanding ++ [dispatchEntry t c count] at mem
  rcases List.mem_append.mp mem with old | fresh
  · exact h.2 s old m probe
  · simp only [List.mem_singleton] at fresh
    subst s
    cases probe

theorem startedOf_scaleWord (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.ScaleWord) : (startedOf t c p ack).ScaleWord := by
  unfold startedOf
  split <;> exact ackStart_scaleWord t c ack h

theorem synchronizedEcn_scaleWord (t : Tcb) (p : Segment) (ce : Bool)
    (h : t.ScaleWord) : (synchronizedEcn t p ce).ScaleWord := by
  unfold synchronizedEcn
  split <;> exact updateRecent_scaleWord t p h

theorem startedOf_synText (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.SynText) : (startedOf t c p ack).SynText := by
  unfold startedOf
  split <;> exact ackStart_synText t c ack h

theorem synchronizedEcn_synText (t : Tcb) (p : Segment) (ce : Bool)
    (h : t.SynText) : (synchronizedEcn t p ce).SynText := by
  unfold synchronizedEcn
  split <;> exact updateRecent_synText t p h

theorem startedOf_pendingSyn (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.PendingSyn) : (startedOf t c p ack).PendingSyn := by
  unfold startedOf
  split <;> exact ackStart_pendingSyn t c ack h

theorem synchronizedEcn_pendingSyn (t : Tcb) (p : Segment) (ce : Bool)
    (h : t.PendingSyn) : (synchronizedEcn t p ce).PendingSyn := by
  unfold synchronizedEcn
  split <;> exact updateRecent_pendingSyn t p h

theorem startedOf_pathMtu (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.More) : (startedOf t c p ack).pathMtu < 2 ^ 32 := by
  unfold startedOf
  split <;> exact CarriedFold.ackStart_pathMtu t c ack h

theorem synchronizedEcn_pathMtu (t : Tcb) (p : Segment) (ce : Bool)
    (h : t.More) : (synchronizedEcn t p ce).pathMtu < 2 ^ 32 := by
  unfold synchronizedEcn
  split <;> exact CarriedFold.updateRecent_pathMtu t p h

theorem startedOf_probeMtu (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.More) : ∀ s ∈ (startedOf t c p ack).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 := by
  unfold startedOf
  split <;> exact CarriedFold.ackStart_probeMtu t c ack h

theorem synchronizedEcn_probeMtu (t : Tcb) (p : Segment) (ce : Bool)
    (h : t.More) : ∀ s ∈ (synchronizedEcn t p ce).outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32 := by
  unfold synchronizedEcn
  split <;> exact CarriedFold.updateRecent_probeMtu t p h

theorem clearRetainedSyn_scaleWord (t : Tcb) (h : t.ScaleWord) :
    ({ t with retainedSyn := none } : Tcb).ScaleWord := h

theorem clearRetainedSyn_synText (t : Tcb) (h : t.SynText) :
    ({ t with retainedSyn := none } : Tcb).SynText := h

theorem clearRetainedSyn_pendingSyn (t : Tcb) :
    ({ t with retainedSyn := none } : Tcb).PendingSyn := by
  simp [Tcb.PendingSyn]

theorem clearRetainedSyn_pathMtu (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    ({ t with retainedSyn := none } : Tcb).pathMtu < 2 ^ 32 := h

theorem clearRetainedSyn_probeMtu (t : Tcb) (h : t.MtuWord) :
    ∀ s ∈ ({ t with retainedSyn := none } : Tcb).outstanding, ∀ m,
      s.probeMtu = some m → m < 2 ^ 32 := h.2

end TcpSpec
