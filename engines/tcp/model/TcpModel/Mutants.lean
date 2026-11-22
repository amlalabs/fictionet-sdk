import TcpModel.Ends
import TcpModel.Run

/-! # The theorems can fail

Each top theorem about the model's RFC logs is false for a model with one
step changed. Each mutant here is the model's own step with one bug, and
the theorem shows the RFC rule fails for it from every state the real
model reaches with the step's precondition, using the same invariant the
proof of the real model uses.

* `overRead_fails`, `overRead_breaks`: a RECEIVE that reads one octet past
  the ready ones (an off-by-one over-read) breaks `ReceiveDataOk` in every
  good record, and so from a state the model reaches: RECEIVE then returns
  more than RCV.NXT has advanced over.
* `bareSent_breaks`: a send step that enters its segment as a bare
  `.wire (.sent _)` breaks `ShapeOk`.
* `sayEarly_fails`, `sayEarly_breaks`: a report stamped one millisecond
  before the step's time breaks `EntryTimesOk` after any entry made at the
  step's time, and so from a state the model reaches.
* `resetAsClose_breaks`: a reset by the peer reported as a normal close
  breaks `CloseReportOk`.
* `abortAsClose_breaks`: an ABORT whose deletion is entered as the user's
  CLOSE breaks `AbortCallOk`.
* `clearEarly_breaks`: clearing the RTT estimate before the timer backed
  off twice breaks `RttClearOk`. -/

namespace TcpModel.Mutants

open TcpProtoSpec TcpModel.LogFacts TcpModel.Inv TcpModel.Steps

/-- A mutant RECEIVE (`Tcb.receive` with one bug): it returns the octets
read in place and one octet past them. -/
def overRead (now count : Nat) (t : Tcb) : Tcb :=
  { t.note (.user now (.receive ((t.rcvBuf ++ [0]).take (count + 1)))) with
    rcvBuf := t.rcvBuf.drop count }

/-- The over-reading RECEIVE of every ready octet breaks `ReceiveDataOk`,
from any record the real model keeps good. -/
theorem overRead_fails (a : Agreed) (t : Tcb) (h : Ok a t) (now : Nat) :
    ¬ ReceiveDataOk a (overRead now t.rcvBuf.length t).log := by
  intro hr
  have hb := ((receiveDataOk_concat a t.log _).1 hr).2
  have hd : ((t.rcvBuf ++ [0]).take (t.rcvBuf.length + 1)).length = t.rcvBuf.length + 1 := by
    simp
  have hbody : (receivedStream t.log).length + ((t.rcvBuf ++ [0]).take (t.rcvBuf.length + 1)).length ≤
      rcvdData a (proj t.log) := hb.1
  rw [hd] at hbody
  cases hps : peerSyn (proj t.log) with
  | none =>
    obtain ⟨-, q2, q3, -, q5⟩ := h.noPeer hps
    rw [q3, q5] at hbody
    simp at hbody
  | some ps =>
    obtain ⟨-, -, q3, -, -, -⟩ := h.peer ps hps
    rw [q3] at hbody
    simp only [stream, List.length_append, view] at hbody
    omega

/-- A passive OPEN on port 80 (`TcpModel.Run`'s endpoint and buffers). -/
def listening (cfg : HostConfig) : Host :=
  stepAbove (Host.init cfg) 0 [.opening (.Listen (Run.endpoint none 80 none) Run.buffer Run.buffer)]

theorem listening_reachable (cfg : HostConfig) : Reach.Reachable cfg (listening cfg) :=
  .stepAbove 0 _ .init

theorem listening_slots (cfg : HostConfig) : (listening cfg).slots ≠ [] := by
  simp [listening, stepAbove, Host.tick, Host.init, Host.fromApp, Host.opening]

/-- The model with the over-reading RECEIVE fails `ReceiveDataOk`: from a
state the model reaches (a passive OPEN), RECEIVE on its record breaks
the rule. -/
theorem overRead_breaks (cfg : HostConfig) (a : Agreed) (now : Nat) :
    ∃ s, Reach.Reachable cfg s ∧ ∃ p ∈ s.slots,
      ¬ ReceiveDataOk a (overRead now p.2.tcb.rcvBuf.length p.2.tcb).log := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (listening_slots cfg)
  exact ⟨_, listening_reachable cfg, p, hp,
    overRead_fails a _ ((Reach.reachable_good cfg a (listening_reachable cfg)).1 p hp).1 now⟩

/-- A mutant send step: the segment is entered as a bare protocol event,
without the values `ShapeOk` asks for. -/
def bareSent (x : Tx) (t : Tcb) : Tcb := t.note (.wire (.sent x))

theorem bareSent_fails (x : Tx) (t : Tcb) : ¬ ShapeOk (bareSent x t).log := by
  intro h
  exact h _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- The model with the bare send step fails `ShapeOk` from a state it
reaches. -/
theorem bareSent_breaks (cfg : HostConfig) (x : Tx) :
    ∃ s, Reach.Reachable cfg s ∧ ∃ p ∈ s.slots, ¬ ShapeOk (bareSent x p.2.tcb).log := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (listening_slots cfg)
  exact ⟨_, listening_reachable cfg, p, hp, bareSent_fails x p.2.tcb⟩

/-- A mutant report: stamped one millisecond before the step's time. -/
def sayEarly (now : Nat) (r : TcpProtoSpec.Report) (t : Tcb) : Tcb := t.note (.report (now - 1) r)

theorem sayEarly_fails (now : Nat) (r : TcpProtoSpec.Report) (t : Tcb) (hpos : 0 < now)
    (he : ∃ e ∈ t.log, e.time = now) : ¬ EntryTimesOk (sayEarly now r t).log := by
  intro h
  rw [Times.entryTimesOk_iff] at h
  simp only [sayEarly, Tcb.note, List.pairwise_append, List.mem_singleton] at h
  obtain ⟨e, he, ht⟩ := he
  have h1 : e.time ≤ now - 1 := h.2.2 e he _ rfl
  omega

/-- A passive OPEN at time 5. -/
def listening5 (cfg : HostConfig) : Host :=
  stepAbove (Host.init cfg) 5 [.opening (.Listen (Run.endpoint none 80 none) Run.buffer Run.buffer)]

theorem listening5_entry (cfg : HostConfig) :
    ∃ p ∈ (listening5 cfg).slots, ∃ e ∈ p.2.tcb.log, e.time = 5 := by
  simp [listening5, stepAbove, Host.tick, Host.init, Host.fromApp, Host.opening, Tcb.fresh, Entry.time]

/-- The model with the early report fails `EntryTimesOk` from a state it
reaches, at that state's time. -/
theorem sayEarly_breaks (cfg : HostConfig) (r : TcpProtoSpec.Report) :
    ∃ s, Reach.Reachable cfg s ∧ ∃ p ∈ s.slots, ¬ EntryTimesOk (sayEarly 5 r p.2.tcb).log := by
  obtain ⟨p, hp, he⟩ := listening5_entry cfg
  exact ⟨_, .stepAbove 5 _ .init, p, hp, sayEarly_fails 5 r p.2.tcb (by decide) he⟩

/-- A mutant reset step: the peer's reset is reported as a normal close. -/
def resetAsClose (now : Nat) (x : Rx) (m : RecvMore) (t : Tcb) : Log :=
  t.log ++ [.received x m, .report now .closedNormally]

theorem resetAsClose_fails (now : Nat) (x : Rx) (m : RecvMore) (t : Tcb) (hx : x.d.action = .reset) :
    ¬ CloseReportOk (resetAsClose now x m t) := by
  intro h
  have hy : (resetAsClose now x m t)[t.log.length]? = some (.received x m) := by
    simp [resetAsClose]
  have hl : (resetAsClose now x m t).length = t.log.length + 2 := by simp [resetAsClose]
  obtain ⟨k, t', hk, hkt⟩ := (h t.log.length (by omega)).1 x m hy hx
  have hlt := lt_of_inResponse hk
  have hkl : k < t.log.length + 2 := hl ▸ (List.getElem?_eq_some_iff.mp hkt).1
  obtain rfl : k = t.log.length + 1 := by omega
  simp [resetAsClose] at hkt

/-- The model with the mutant reset step fails `CloseReportOk` from a state
it reaches. -/
theorem resetAsClose_breaks (cfg : HostConfig) (now : Nat) (x : Rx) (m : RecvMore) (hx : x.d.action = .reset) :
    ∃ s, Reach.Reachable cfg s ∧ ∃ p ∈ s.slots, ¬ CloseReportOk (resetAsClose now x m p.2.tcb) := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (listening_slots cfg)
  exact ⟨_, listening_reachable cfg, p, hp, resetAsClose_fails now x m p.2.tcb hx⟩

/-- A mutant ABORT: the deletion is entered as the user's CLOSE. -/
def abortAsClose (now : Nat) (t : Tcb) : Log :=
  t.log ++ [.user now .abort, .wire (.closed now .userClose)]

theorem abortAsClose_fails (now : Nat) (t : Tcb) : ¬ AbortCallOk (abortAsClose now t) := by
  intro h
  have hpe : (t.log ++ [.user now .abort], (.wire (.closed now .userClose) : Entry Message)) ∈
      prefixes (abortAsClose now t) := by
    rw [show abortAsClose now t = (t.log ++ [.user now .abort]) ++ [.wire (.closed now .userClose)]
      from by simp [abortAsClose], prefixes_concat]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have := h _ hpe (by simp [Entry.abortCall])
  cases this

/-- The model with the mutant ABORT fails `AbortCallOk` from a state it
reaches. -/
theorem abortAsClose_breaks (cfg : HostConfig) (now : Nat) :
    ∃ s, Reach.Reachable cfg s ∧ ∃ p ∈ s.slots, ¬ AbortCallOk (abortAsClose now p.2.tcb) := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (listening_slots cfg)
  exact ⟨_, listening_reachable cfg, p, hp, abortAsClose_fails now p.2.tcb⟩

/-- A mutant: SRTT and RTTVAR cleared without the timer backing off twice
(RFC 6298 §5: "after backing off the timer multiple times"). -/
def clearEarly (now : Nat) (t : Tcb) : Log := t.log ++ [.rttCleared now]

theorem clearEarly_fails (p : RtoProfile) (a : Agreed) (now : Nat) (t : Tcb)
    (h : (rtoAfter p a t.log).backoffs < 2) : ¬ RttClearOk p a (clearEarly now t) := by
  intro hr
  have := hr (t.log, .rttCleared now) (by
    rw [clearEarly, prefixes_concat]
    exact List.mem_append_right _ (List.mem_singleton_self _))
  exact absurd this (by simp only; omega)

theorem rtoAfter_concat (p : RtoProfile) (a : Agreed) (tr : Log) (e : Entry Message) :
    rtoAfter p a (tr ++ [e]) = rtoStep p a (rtoAfter p a tr) (tr, e) := by
  simp [rtoAfter, prefixes_concat, List.foldl_append]

theorem ite_backoffs (c : Bool) (x : RtoState) :
    (if c = true then { x with rto := 3000, shortSyn := false } else x).backoffs = x.backoffs := by
  split <;> rfl

/-- Without a timer expiry, the timer has not backed off. -/
theorem backoffs_zero (p : RtoProfile) (a : Agreed) (tr : Log)
    (h : ∀ e ∈ tr, ∀ t, e ≠ .timerExpired t) : (rtoAfter p a tr).backoffs = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    rw [rtoAfter_concat]
    have ih' := ih (fun x hx => h x (List.mem_append_left _ hx))
    have he := h e (List.mem_append_right _ (List.mem_singleton_self e))
    unfold rtoStep
    dsimp only
    rw [ite_backoffs]
    split
    all_goals first
      | exact absurd rfl (h _ (List.mem_append_right _ (List.mem_singleton_self _)) _)
      | simp_all

theorem listening_quiet (cfg : HostConfig) :
    ∃ q ∈ (listening cfg).slots, ∀ e ∈ q.2.tcb.log, ∀ t, e ≠ .timerExpired t := by
  simp [listening, stepAbove, Host.tick, Host.init, Host.fromApp, Host.opening, Tcb.fresh]

/-- The model clearing its RTT estimate early fails `RttClearOk` from a
state it reaches. -/
theorem clearEarly_breaks (cfg : HostConfig) (p : RtoProfile) (a : Agreed) (now : Nat) :
    ∃ s, Reach.Reachable cfg s ∧ ∃ q ∈ s.slots, ¬ RttClearOk p a (clearEarly now q.2.tcb) := by
  obtain ⟨q, hq, he⟩ := listening_quiet cfg
  exact ⟨_, listening_reachable cfg, q, hq,
    clearEarly_fails p a now q.2.tcb (by rw [backoffs_zero p a _ he]; decide)⟩

#print axioms clearEarly_breaks
#print axioms overRead_fails
#print axioms overRead_breaks
#print axioms bareSent_breaks
#print axioms sayEarly_breaks
#print axioms resetAsClose_breaks
#print axioms abortAsClose_breaks

end TcpModel.Mutants
