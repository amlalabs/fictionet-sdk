import TcpEngineSpec.Scoreboard

/-!
# Receive storage in every reachable state

`ReceiveMemory` proves that each receive handler keeps the held and unread
text within the receive buffer (`Tcb.ReceiveFits`). This module lifts that
to every state of every public `Run`: every handler of `step` either leaves
the receive storage alone, clears it (termination, a return to LISTEN), or is
one of the checked receive handlers (`receiveData`, `consume`, `deliver`); `enqueue`
may restore a saved TIME-WAIT TCB, which is itself a reachable state. The
buffer size is configuration and never changes (`run_receive`).

This is the reachable premise of the reassembly work bounds
(`TcpSpec.Work.receiveDataW_work`, `receiveAll_work`): at every reachable
state, with `C` the run's configured receive buffer, one arrival of `d`
octets through the urgent/text/FIN step costs at most
`(2 * C + 3) * C + 40 * (C + 1) * (d + 1)` (`run_receiveData_work`), and any
sequence of arrivals from that state costs at most `(2 * C + 3) * C` plus
`40 * (C + 1) * (d + 1)` per arrival (`run_receiveAll_work`).

The same induction carries the SACK scoreboard: every handler leaves it
separated (`Scoreboard.Sep`), so in every reachable state an ACK reads at
most one range per octet in flight (`run_sack`), and one decoded ACK's
scoreboard work is bounded by `run_scoreboard_work`.
-/

namespace TcpSpec.ReceiveReach

set_option autoImplicit false
set_option pp.structureInstances false

open TcpSpec.Work
open TcpSpec.Scoreboard

/-- A handler keeps the receive storage and the scoreboard: the buffer
    size is unchanged, the storage still fits it (`Tcb.ReceiveFits`, written
    out), and the SACK scoreboard stays separated (`Scoreboard.Sep`). -/
abbrev Keeps (t u : Tcb) : Prop :=
  u.receiveCapacity = t.receiveCapacity ∧
    (t.ready.length + t.held.length ≤ t.receiveCapacity →
      u.ready.length + u.held.length ≤ u.receiveCapacity) ∧
    (Sep t.peerSacks → Sep u.peerSacks) ∧ u.rtt.ceiling = t.rtt.ceiling

theorem Keeps.refl (t : Tcb) : Keeps t t := ⟨rfl, id, id, rfl⟩

theorem Keeps.trans {t u v : Tcb} (tu : Keeps t u) (uv : Keeps u v) : Keeps t v :=
  ⟨uv.1.trans tu.1, fun fits => uv.2.1 (tu.2.1 fits), fun s => uv.2.2.1 (tu.2.2.1 s),
    uv.2.2.2.trans tu.2.2.2⟩

theorem Keeps.fits {t u : Tcb} (k : Keeps t u) (fits : t.ReceiveFits) : u.ReceiveFits :=
  k.2.1 fits

/-- A TCB with the same receive storage and scoreboard as one that keeps
    them keeps them too. -/
theorem Keeps.via {t u v : Tcb} (k : Keeps t u) (ready : v.ready = u.ready)
    (held : v.held = u.held) (cap : v.receiveCapacity = u.receiveCapacity)
    (sacks : v.peerSacks = u.peerSacks) (ceil : v.rtt.ceiling = u.rtt.ceiling) : Keeps t v := by
  refine ⟨cap.trans k.1, fun fits => ?_, fun sep => ?_, ceil.trans k.2.2.2⟩
  · have := k.2.1 fits
    rw [ready, held, cap]
    exact this
  · rw [sacks]
    exact k.2.2.1 sep

theorem flush_keeps (t : Tcb) (state : State) : Keeps t (flush t state) :=
  ⟨rfl, fun _ => Nat.zero_le _, fun _ => sep_nil, rfl⟩

theorem returnToListen_keeps (t : Tcb) : Keeps t (returnToListen t) := by
  refine ⟨rfl, fun fits => ?_, fun _ => sep_nil, rfl⟩
  change t.ready.length + 0 ≤ t.receiveCapacity
  omega

/-! The RTT state, and so the RTO ceiling, through `receiveData` (as `Scoreboard`'s peerSacks lemmas). -/

theorem receiveUrgent_rtt (t : Tcb) (p : Segment) :
    (receiveUrgent t p).1.rtt = t.rtt := by
  unfold receiveUrgent
  cases p.urgent <;> dsimp only
  all_goals (try split_ifs)
  all_goals rfl

theorem receiveText_rtt (t : Tcb) (p : Segment) :
    (receiveText t p).1.rtt = t.rtt := by
  unfold receiveText
  repeat' split
  all_goals rfl

theorem settleFin_rtt (u : Tcb) : (settleFin u).rtt = u.rtt := by
  unfold settleFin
  split <;> rfl

theorem takeFin_rtt (t : Tcb) : (takeFin t).rtt = t.rtt := by
  unfold takeFin
  rw [settleFin_rtt]

theorem receiveFin_rtt (t : Tcb) (p : Segment) :
    (receiveFin t p).1.rtt = t.rtt := by
  unfold receiveFin
  dsimp only
  split_ifs <;> first | rfl | exact takeFin_rtt t

theorem primeFin_rtt (t : Tcb) (p : Segment) (u : Tcb) :
    (primeFin t p u).1.rtt = u.rtt := by
  unfold primeFin
  split <;> rfl

theorem receiveData_rtt (t : Tcb) (p : Segment) :
    (receiveData t p).1.rtt = t.rtt := by
  rw [← receiveDataW_result]
  unfold receiveDataW
  dsimp only
  rw [receiveFin_rtt, receiveTextW_result, receiveText_rtt, primeFin_rtt,
    receiveUrgent_rtt]

theorem receiveData_keeps (t : Tcb) (p : Segment) : Keeps t (receiveData t p).1 :=
  ⟨receiveData_capacity t p, receiveData_fits t p,
    fun sep => by rw [receiveData_peerSacks]; exact sep, by rw [receiveData_rtt]⟩

theorem consume_keeps (t : Tcb) (count : Nat) : Keeps t (consume t count).1 := by
  refine ⟨?_, consume_fits t count, fun sep => by rw [consume_peerSacks]; exact sep, ?_⟩
  all_goals
    unfold consume
    dsimp only
    split <;> rfl

theorem deliver_keeps (t : Tcb) : Keeps t (deliver t).1 := by
  refine ⟨?_, deliver_fits t, fun sep => by rw [deliver_peerSacks]; exact sep, ?_⟩
  all_goals
    unfold deliver
    split <;> rfl

theorem enterTimeWait_keeps (t : Tcb) : Keeps t (enterTimeWait t) := ⟨rfl, id, id, rfl⟩

theorem startSyn_keeps (t : Tcb) (iss : Int) (passive : Bool) :
    Keeps t (startSyn t iss passive).1 := ⟨rfl, id, fun _ => sep_nil, rfl⟩

theorem negotiate_keeps (t : Tcb) (c : Choice) (p : Segment) : Keeps t (negotiate t c p) :=
  ⟨rfl, id, id, rfl⟩

theorem updatePath_keeps (t : Tcb) (mtu : Nat) : Keeps t (updatePath t mtu) := ⟨rfl, id, id, rfl⟩

/-- Close a receive-storage obligation without unfolding any handler: an
    update of other fields, a termination, a return to LISTEN, or a
    hypothesis. -/
macro "rsame" : tactic => `(tactic| first
  | with_reducible exact Keeps.refl _
  | with_reducible exact (⟨rfl, id, id, rfl⟩ : Keeps _ _)
  | with_reducible exact (⟨rfl, id, fun _ => sep_nil, rfl⟩ : Keeps _ _)
  | with_reducible exact flush_keeps _ _
  | with_reducible exact returnToListen_keeps _
  | with_reducible exact enterTimeWait_keeps _
  | with_reducible exact updatePath_keeps _ _
  | with_reducible assumption
  | exact (⟨rfl, id, id, rfl⟩ : Keeps _ _))

/-- Every branch of a handler whose branches update other fields. -/
macro "rleaf" : tactic => `(tactic| ((try dsimp only); repeat' (first | rsame | split)))

theorem updateRecent_keeps (t : Tcb) (p : Segment) : Keeps t (updateRecent t p) := by
  unfold updateRecent
  rleaf

theorem challenge_keeps (t : Tcb) : Keeps t (challenge t).1 := by
  unfold challenge
  rleaf

theorem receiveReset_keeps (t : Tcb) : Keeps t (receiveReset t).1 := by
  unfold receiveReset
  rleaf

theorem takeSample_keeps (t : Tcb) (ack : Int) : Keeps t (takeSample t ack) := by
  unfold takeSample
  rleaf

theorem takeTimestampSample_keeps (t : Tcb) (p : Segment) (ack : Int) :
    Keeps t (takeTimestampSample t p ack) := by
  have sampled := takeSample_keeps t ack
  unfold takeTimestampSample
  rleaf

theorem ackAdvance_keeps (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Keeps t (ackAdvance t c p ack) := by
  have sampled := takeTimestampSample_keeps t p ack
  refine ⟨?_, ?_, ackAdvance_sep t c p ack, ?_⟩
  · unfold ackAdvance
    dsimp only
    split
    · exact sampled.1
    · rfl
  · unfold ackAdvance
    dsimp only
    split
    · exact sampled.2.1
    · exact id
  · unfold ackAdvance
    dsimp only
    split
    · exact sampled.2.2.2
    · rfl

theorem ackWindow_keeps (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    Keeps u (ackWindow t p ack u) := by
  unfold ackWindow
  rleaf

theorem ackFin_keeps (t : Tcb) (ack : Int) (u : Tcb) : Keeps u (ackFin t ack u) := by
  unfold ackFin
  rleaf

theorem reactEcn_keeps (before after : Tcb) (p : Segment) : Keeps after (reactEcn before after p) := by
  unfold reactEcn
  rleaf

theorem retransmitHead_keeps (t : Tcb) : Keeps t (retransmitHead t).1 := by
  unfold retransmitHead
  rleaf

theorem sendFin_keeps (t : Tcb) : Keeps t (sendFin t).1 := by
  unfold sendFin
  rleaf

theorem dispatch_keeps (t : Tcb) (c : Choice) (count : Nat) : Keeps t (dispatch t c count).1 := by
  unfold dispatch
  dsimp only
  split
  · refine Keeps.trans ?_ (sendFin_keeps _)
    rsame
  · refine Keeps.trans ?_ (sendFin_keeps _)
    rsame

theorem receiveAck_keeps (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Keeps t (receiveAck t c p ack).1 := by
  unfold receiveAck
  extract_lets advanced u effects result
  have hu : Keeps t u :=
    ((ackAdvance_keeps t c p ack).trans (reactEcn_keeps _ _ p)).trans
      ((ackWindow_keeps t p ack _).trans (ackFin_keeps t ack _))
  have hres : Keeps t result.1 := by
    simp only [result]
    split
    · exact hu.trans (retransmitHead_keeps u)
    · exact hu
  split
  · dsimp only
    refine Keeps.trans ?_ (dispatch_keeps _ c _)
    exact hres
  · exact hres

theorem finishHandshake_keeps (t : Tcb) (c : Choice) : Keeps t (finishHandshake t c) := by
  unfold finishHandshake
  rleaf

theorem ackStart_keeps (t : Tcb) (c : Choice) (ack : Int) : Keeps t (ackStart t c ack) := by
  unfold ackStart
  dsimp only
  split
  · refine Keeps.trans ?_ (finishHandshake_keeps _ c)
    rleaf
  · rleaf

theorem retainedData_keeps (t : Tcb) (ack : Int) (u : Tcb) :
    Keeps u (retainedData t ack u).1 := by
  unfold retainedData
  split
  · split
    · exact Keeps.refl u
    · refine Keeps.trans ?_ (receiveData_keeps _ _)
      rsame
  · exact Keeps.refl u

theorem acknowledge_keeps (t : Tcb) (c : Choice) (need : AckNeed) :
    Keeps t (acknowledge t c need).1 := by
  unfold acknowledge
  rleaf

theorem completeAck_keeps (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Keeps t (completeAck t c p ack).1 := by
  unfold completeAck
  extract_lets started started' u retained v w
  have hs : Keeps t started' := by
    simp only [started']
    split
    · exact (ackStart_keeps t c ack).via rfl rfl rfl rfl rfl
    · exact ackStart_keeps t c ack
  exact ((((hs.trans (receiveAck_keeps started' c p ack)).trans
    (retainedData_keeps t ack u.1)).trans (receiveData_keeps _ p)).trans
    (acknowledge_keeps _ c _))

theorem receiveAccepted_keeps (t : Tcb) (c : Choice) (p : Segment) :
    Keeps t (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  split
  · exact Keeps.refl t
  · split
    · exact Keeps.refl t
    · exact Keeps.refl t
    all_goals exact completeAck_keeps t c p _

theorem receiveSynchronized_keeps (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    Keeps t (receiveSynchronized t c p ce).1 := by
  have recent := updateRecent_keeps t p
  have reset := receiveReset_keeps t
  have challenged := challenge_keeps t
  have waited : Keeps t (enterTimeWait (updateRecent t p)) :=
    recent.trans (enterTimeWait_keeps _)
  have accepted : ∀ u, Keeps t u → Keeps t (receiveAccepted u c (trimSyn t p)).1 :=
    fun u k => k.trans (receiveAccepted_keeps u c _)
  unfold receiveSynchronized quiet
  repeat' (first
    | rsame
    | (with_reducible apply accepted; split <;> exact recent)
    | split)

theorem reject_keeps (t : Tcb) : Keeps t (reject t).1 := flush_keeps t .closed

theorem abort_keeps (t : Tcb) : Keeps t (abort t).1 := by
  unfold abort
  split
  · exact Keeps.refl t
  · exact reject_keeps t
  all_goals exact flush_keeps t .closed

theorem receiveSegment_keeps (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    Keeps t (receiveSegment t c p iss ce).1 := by
  have synced := receiveSynchronized_keeps t c p ce
  have opened : ∀ u, Keeps t u → Keeps t (startSyn u iss true).1 :=
    fun u k => k.trans (startSyn_keeps u iss true)
  have crossed : ∀ u, Keeps t u → Keeps t (retransmitHead u).1 :=
    fun u k => k.trans (retransmitHead_keeps u)
  unfold receiveSegment quiet
  dsimp only
  repeat' (first
    | rsame
    | (with_reducible apply opened; first
        | exact Keeps.via (negotiate_keeps t c p) rfl rfl rfl rfl rfl
        | exact Keeps.via (Keeps.trans (flush_keeps t .listen) (negotiate_keeps _ c p)) rfl rfl rfl rfl rfl)
    | (with_reducible apply crossed; exact Keeps.via (negotiate_keeps t c p) rfl rfl rfl rfl rfl)
    | (with_reducible refine Keeps.trans ?_ (receiveData_keeps _ p)
       refine Keeps.trans ?_ (finishHandshake_keeps _ c)
       refine Keeps.via (u := takeTimestampSample _ p _) ?_ rfl rfl rfl rfl rfl
       refine Keeps.trans ?_ (takeTimestampSample_keeps _ p _)
       exact Keeps.via (negotiate_keeps t c p) rfl rfl rfl rfl rfl)
    | split)

theorem receiveIcmp_keeps (t : Tcb) (e : IcmpError) : Keeps t (receiveIcmp t e).1 := by
  unfold receiveIcmp
  rleaf

theorem zeroWindowProbe_keeps (t : Tcb) : Keeps t (zeroWindowProbe t).1 := by
  unfold zeroWindowProbe
  rleaf

theorem sendKeepAlive_keeps (t : Tcb) (c : Choice) : Keeps t (sendKeepAlive t c).1 := by
  unfold sendKeepAlive
  rleaf

theorem poll_keeps (t : Tcb) (c : Choice) : Keeps t (poll t c).1 := by
  have probe := zeroWindowProbe_keeps t
  have keep := sendKeepAlive_keeps t c
  delta poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil
  · rw [ite_eq_left h0]
    exact flush_keeps t .closed
  rw [ite_eq_right h0]
  by_cases h1 : due t.now t.applicationDeadline
  · rw [ite_eq_left h1]
    exact flush_keeps t .closed
  rw [ite_eq_right h1]
  by_cases h2 : failureReady t ∧ due t.now t.userDeadline
  · rw [ite_eq_left h2]
    exact flush_keeps t .closed
  rw [ite_eq_right h2]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil
  · rw [ite_eq_left h3]
    exact flush_keeps t .closed
  rw [ite_eq_right h3]
  by_cases h4 : due t.now t.retransmitAt ∧ t.sndUna < t.sndNext
  · rw [ite_eq_left h4]
    dsimp only
    refine Keeps.via (u := (retransmitHead _).1) ?_ rfl rfl rfl rfl rfl
    refine Keeps.trans ?_ (retransmitHead_keeps _)
    -- RFC 2018 section 5.1: the timeout discards the scoreboard.
    exact ⟨rfl, id, fun _ => sep_nil, by dsimp only; split <;> rfl⟩
  rw [ite_eq_right h4]
  by_cases h5 : due t.now t.ackDue
  · rw [ite_eq_left h5]
    exact Keeps.refl t
  rw [ite_eq_right h5]
  by_cases h6 : persisting t ∧ due t.now t.probeAt
  · rw [ite_eq_left h6]
    exact probe
  rw [ite_eq_right h6]
  by_cases h7 : due t.now t.overrideAt
  · rw [ite_eq_left h7]
    dsimp only
    refine Keeps.via (u := (dispatch _ c _).1) ?_ rfl rfl rfl rfl rfl
    refine Keeps.trans ?_ (dispatch_keeps _ c _)
    rsame
  rw [ite_eq_right h7]
  by_cases h8 : keepAliveEligible t ∧ due t.now t.keepAt
  · rw [ite_eq_left h8]
    exact keep
  rw [ite_eq_right h8]
  exact Keeps.refl t

theorem holdAcks_keeps (more : Bool) (r : Tcb × List Effect × Bool) :
    Keeps r.1 (holdAcks more r).1 := by
  unfold holdAcks
  rleaf

theorem stepCore_keeps (t : Tcb) (c : Choice) (e : Event) : Keeps t (stepCore t c e).1 := by
  have sent : ∀ u, Keeps t u → Keeps t (sendFin u).1 := fun u k => k.trans (sendFin_keeps u)
  cases e with
  | activeOpen iss broadcastRemote =>
    simp only [stepCore, quiet]
    repeat' (first | rsame | exact startSyn_keeps t iss false | split)
  | passiveOpen => simp only [stepCore]; rleaf
  | request syn wait => simp only [stepCore]; rleaf
  | accept iss =>
    simp only [stepCore]
    repeat' (first
      | rsame
      | (refine Keeps.trans ?_ (receiveSegment_keeps _ c _ iss false); rsame)
      | split)
  | reject =>
    simp only [stepCore, quiet]
    repeat' (first | rsame | exact reject_keeps t | split)
  | write span urgent => simp only [stepCore]; rleaf
  | consumed count => exact consume_keeps t count
  | deliver => exact deliver_keeps t
  | close =>
    simp only [stepCore, quiet]
    repeat' (first
      | rsame
      | exact reject_keeps t
      | (apply sent; with_reducible exact (⟨rfl, id, id, rfl⟩ : Keeps _ _))
      | split)
  | reset => exact abort_keeps t
  | segment a iss =>
    simp only [stepCore]
    split
    · refine Keeps.trans ?_ (holdAcks_keeps _ _)
      dsimp only
      refine Keeps.via (u := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl rfl rfl rfl rfl
      refine Keeps.trans ?_ (receiveSegment_keeps _ c a.segment iss a.ce)
      refine Keeps.trans ?_ (updatePath_keeps _ _)
      rleaf
    · exact holdAcks_keeps _ _
  | finishBatch => exact holdAcks_keeps _ _
  | dispatch count => exact dispatch_keeps t c count
  | poll => exact poll_keeps t c
  | setNagle on => simp only [stepCore]; rleaf
  | setThresholds r1 r2 => simp only [stepCore]; rleaf
  | setSynTimeout duration => simp only [stepCore]; rleaf
  | setUserTimeout duration => simp only [stepCore]; rleaf
  | holdWindow on => simp only [stepCore]; rleaf
  | setKeepAlive on idle interval limit => simp only [stepCore]; rleaf
  | setReports on => simp only [stepCore]; rleaf
  | setDiffserv value => simp only [stepCore]; rleaf
  | setTtl value => simp only [stepCore]; rleaf
  | setSourceRoute route => simp only [stepCore]; rleaf
  | status => simp only [stepCore]; rleaf
  | urgentStatus => simp only [stepCore]; rleaf
  | icmp e => exact receiveIcmp_keeps t e
  | pathMtu mtu => simp only [stepCore]; rleaf
  | probePath mtu =>
    simp only [stepCore]
    repeat' (first
      | rsame
      | (refine Keeps.via (u := (dispatch (updatePath t mtu) c _).1) ?_ rfl rfl rfl rfl rfl
         exact Keeps.trans (updatePath_keeps t mtu) (dispatch_keeps _ c _))
      | split)
  | illegalOptions =>
    simp only [stepCore, quiet]
    repeat' (first | rsame | exact abort_keeps t | split)
  | recover => exact (flush_keeps t .closed).via rfl rfl rfl rfl rfl

theorem finishEffects_view (before t : Tcb) (effects : List Effect) :
    recvView (finishEffects before t effects).1 = recvView t := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => recvView acc.1 = recvView t)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl


theorem finishEffects_rtt (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.rtt = t.rtt := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.rtt = t.rtt)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

theorem finalize_keeps (before after : Tcb) (c : Choice) (refresh : Bool) (effects : List Effect) :
    Keeps after (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  have view := fun (b u : Tcb) (es : List Effect) => recvView_eq (finishEffects_view b u es)
  exact Keeps.via (Keeps.refl after) (view _ _ _).2.1 (view _ _ _).1 (view _ _ _).2.2
    (finishEffects_peerSacks _ _ _) (congrArg Rtt.ceiling (finishEffects_rtt _ _ _))

theorem step_keeps (t : Tcb) (c : Choice) (time : Tick) (e : Event) :
    Keeps t (step t c time e).1 := by
  unfold step
  dsimp only
  refine Keeps.trans ?_ (finalize_keeps _ _ c _ _)
  refine Keeps.trans (⟨rfl, id, id, rfl⟩ : Keeps t (advance t time)) ?_
  split
  · exact Keeps.refl _
  · exact stepCore_keeps _ c e

/-! ## Engines and runs -/

/-- Receive storage within a buffer of `C` and a separated scoreboard. -/
def TcbOk (C : Nat) (t : Tcb) : Prop :=
  t.receiveCapacity = C ∧ t.ReceiveFits ∧ Sep t.peerSacks

/-- `TcbOk` of an engine: the TCB, and the saved TIME-WAIT TCB that
    `enqueue` may restore. -/
def ReceiveOk (C : Nat) (e : Engine) : Prop :=
  TcbOk C e.tcb ∧ ∀ old, e.previousTimeWait = some old → TcbOk C old

/-- The TIME-WAIT TCB `enqueue` keeps while a reused pair is in SYN-RECEIVED. -/
def savedOf (before : Engine) (result : Tcb × List Effect) : Option Tcb :=
  if before.tcb.state = .timeWait ∧ result.1.state = .synReceived then some before.tcb
  else before.previousTimeWait

/-- The result `enqueue` installs: the step's, or the restored TIME-WAIT TCB. -/
def restoredOf (before : Engine) (result : Tcb × List Effect) : Tcb × List Effect :=
  if before.tcb.state = .synReceived ∧ result.1.state = .listen then
    match savedOf before result with
    | some old => (enterTimeWait { old with now := result.1.now, deferredSegments := [] }, result.2)
    | none => result
  else result

theorem enqueue_shape (before : Engine) (result : Tcb × List Effect) :
    (enqueue before result).tcb = (restoredOf before result).1 ∧
      (enqueue before result).previousTimeWait =
        (if (restoredOf before result).1.state = .synReceived then savedOf before result
         else none) := by
  unfold enqueue
  dsimp only
  apply foldl_keeps (fun out : Engine => out.tcb = (restoredOf before result).1 ∧
    out.previousTimeWait = (if (restoredOf before result).1.state = .synReceived then
      savedOf before result else none))
  · intro out effect kept
    cases effect <;> exact kept
  · exact ⟨rfl, rfl⟩

theorem enqueue_receiveOk {C : Nat} (before : Engine) (result : Tcb × List Effect)
    (ok : ReceiveOk C before) (fits : TcbOk C result.1) :
    ReceiveOk C (enqueue before result) := by
  have savedOk : ∀ old, savedOf before result = some old → TcbOk C old := by
    intro old h
    unfold savedOf at h
    split at h
    · cases h
      exact ok.1
    · exact ok.2 old h
  have resultOk : TcbOk C (restoredOf before result).1 := by
    unfold restoredOf
    split
    · cases h : savedOf before result with
      | none => exact fits
      | some old => exact savedOk old h
    · exact fits
  obtain ⟨tcbEq, prevEq⟩ := enqueue_shape before result
  refine ⟨?_, ?_⟩
  · rw [tcbEq]
    exact resultOk
  · intro old h
    rw [prevEq] at h
    split at h
    · exact savedOk old h
    · cases h

theorem step_receiveOk {C : Nat} (s : Engine) (c : Choice) (time : Tick) (e : Event)
    (ok : ReceiveOk C s) : ReceiveOk C (enqueue s (step s.tcb c time e)) := by
  have k := step_keeps s.tcb c time e
  exact enqueue_receiveOk s _ ok ⟨k.1.trans ok.1.1, k.fits ok.1.2.1, k.2.2.1 ok.1.2.2⟩

theorem timerAdvance_receiveOk {C : Nat} {s next : Engine} {target : Tick}
    (run : TimerAdvance s target next) (ok : ReceiveOk C s) : ReceiveOk C next := by
  cases run with
  | done _ _ _ => exact ok
  | blocked _ _ _ _ _ => exact ok
  | service s next _ c _ _ _ result _ =>
    rw [result]
    exact step_receiveOk s c _ .poll ok

theorem engineStep_receiveOk {src : IssSource} {C : Nat} {s next : Engine} {input : Input}
    {observation : Observation} (step : EngineStep src s input observation next)
    (ok : ReceiveOk C s) : ReceiveOk C next := by
  cases step with
  | event e c _ _ _ _ => exact step_receiveOk s c s.tcb.now e ok
  | tick _ _ _ timers => exact timerAdvance_receiveOk timers ok
  | drainIp => exact ok
  | drainUser => exact ok

theorem run_start_receiveOk {src : IssSource} (r : Run src) :
    ReceiveOk (r.state 0).tcb.receiveCapacity (r.state 0) := by
  obtain ⟨⟨config, recovery, fresh⟩, _, _, _, previous⟩ := r.initial
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · unfold Tcb.ReceiveFits
    rw [fresh]
    exact Nat.zero_le _
  · rw [fresh]
    exact sep_nil
  · intro old h
    rw [previous] at h
    cases h

theorem run_receiveOk {src : IssSource} (r : Run src) (n : Nat) :
    ReceiveOk (r.state 0).tcb.receiveCapacity (r.state n) := by
  induction n with
  | zero => exact run_start_receiveOk r
  | succ n ih => exact engineStep_receiveOk (r.follows n) ih

/-- The RTO ceiling of an engine: its TCB's and its saved TIME-WAIT TCB's. -/
def CeilingOk (R : Option Tick) (e : Engine) : Prop :=
  e.tcb.rtt.ceiling = R ∧ ∀ old, e.previousTimeWait = some old → old.rtt.ceiling = R

theorem enqueue_ceilingOk {R : Option Tick} (before : Engine) (result : Tcb × List Effect)
    (ok : CeilingOk R before) (kept : result.1.rtt.ceiling = R) :
    CeilingOk R (enqueue before result) := by
  have savedOk : ∀ old, savedOf before result = some old → old.rtt.ceiling = R := by
    intro old h
    unfold savedOf at h
    split at h
    · cases h
      exact ok.1
    · exact ok.2 old h
  have resultOk : (restoredOf before result).1.rtt.ceiling = R := by
    unfold restoredOf
    split
    · cases h : savedOf before result with
      | none => exact kept
      | some old => exact (enterTimeWait_keeps _).2.2.2.trans (savedOk old h)
    · exact kept
  obtain ⟨tcbEq, prevEq⟩ := enqueue_shape before result
  refine ⟨?_, ?_⟩
  · rw [tcbEq]
    exact resultOk
  · intro old h
    rw [prevEq] at h
    split at h
    · exact savedOk old h
    · cases h

theorem step_ceilingOk {R : Option Tick} (s : Engine) (c : Choice) (time : Tick) (e : Event)
    (ok : CeilingOk R s) : CeilingOk R (enqueue s (step s.tcb c time e)) :=
  enqueue_ceilingOk s _ ok ((step_keeps s.tcb c time e).2.2.2.trans ok.1)

theorem engineStep_ceilingOk {src : IssSource} {R : Option Tick} {s next : Engine} {input : Input}
    {observation : Observation} (step : EngineStep src s input observation next)
    (ok : CeilingOk R s) : CeilingOk R next := by
  cases step with
  | event e c _ _ _ _ => exact step_ceilingOk s c s.tcb.now e ok
  | tick _ _ _ timers =>
    cases timers with
    | done _ _ _ => exact ok
    | blocked _ _ _ _ _ => exact ok
    | service s next _ c _ _ _ result _ =>
      rw [result]
      exact step_ceilingOk s c _ .poll ok
  | drainIp => exact ok
  | drainUser => exact ok

/-- In every reachable state the RTO ceiling is the one the run was
    configured with: no handler changes it. -/
theorem run_ceiling {src : IssSource} (r : Run src) (n : Nat) :
    CeilingOk (r.state 0).tcb.rtt.ceiling (r.state n) := by
  induction n with
  | zero =>
    obtain ⟨_, _, _, _, previous⟩ := r.initial
    exact ⟨rfl, fun old h => by rw [previous] at h; cases h⟩
  | succ n ih => exact engineStep_ceilingOk (r.follows n) ih

/-- In every reachable state the SACK scoreboard is separated, so an ACK
    reads at most one range per octet in flight
    (`Scoreboard.currentBoard_length`). -/
theorem run_sack {src : IssSource} (r : Run src) (n : Nat) : Sep (r.state n).tcb.peerSacks :=
  (run_receiveOk r n).1.2.2

/-- Check 5 for the scoreboard at every reachable state: one decoded ACK's
    SACK work is at most `m + 41 * (2 * F + 44) + 167`, with `F` the octets
    in flight and `m` the stored ranges. -/
theorem run_scoreboard_work {src : IssSource} (r : Run src) (n : Nat) (p : Segment)
    (wire : p.FromWire) :
    scoreboardWork (r.state n).tcb p ≤ (r.state n).tcb.peerSacks.length +
      41 * (2 * ((r.state n).tcb.sndNext - (r.state n).tcb.sndUna).toNat + 44) + 167 :=
  scoreboard_work_wire _ p (run_sack r n) wire

/-- Check 1 for receive storage, in every reachable state: the held and
    unread text fit the receive buffer the run was configured with, whatever
    the peer, the application and the clock do. -/
theorem run_receive {src : IssSource} (r : Run src) (n : Nat) :
    (r.state n).tcb.ReceiveFits ∧
      (r.state n).tcb.receiveCapacity = (r.state 0).tcb.receiveCapacity := by
  have reach := run_receiveOk r n
  exact ⟨(reach.1.2.1), reach.1.1⟩

/-- Check 5 for reassembly at every reachable state: one arrival of `d`
    octets through the urgent/text/FIN step costs at most
    `(2 * C + 3) * C + 40 * (C + 1) * (d + 1)`, with `C` the configured
    receive buffer of the run. -/
theorem run_receiveData_work {src : IssSource} (r : Run src) (n : Nat) (p : Segment) :
    (receiveDataW (r.state n).tcb p).2 ≤
      (2 * (r.state 0).tcb.receiveCapacity + 3) * (r.state 0).tcb.receiveCapacity +
        40 * ((r.state 0).tcb.receiveCapacity + 1) * (p.data.length + 1) := by
  obtain ⟨fits, cap⟩ := run_receive r n
  have := receiveDataW_work _ p fits
  rw [cap] at this
  exact this

/-- From every reachable state, any sequence of arrivals, in any order and
    with any overlaps, gaps and duplicates, costs at most `(2 * C + 3) * C`
    plus `40 * (C + 1) * (d + 1)` for each arrival of `d` octets. -/
theorem run_receiveAll_work {src : IssSource} (r : Run src) (n : Nat) (ps : List Segment) :
    receiveAllW (r.state n).tcb ps ≤
      (2 * (r.state 0).tcb.receiveCapacity + 3) * (r.state 0).tcb.receiveCapacity +
        40 * ((r.state 0).tcb.receiveCapacity + 1) * arrivalSize ps := by
  obtain ⟨fits, cap⟩ := run_receive r n
  have := receiveAll_work _ ps fits
  rw [cap] at this
  exact this

#print axioms step_keeps
#print axioms run_receive
#print axioms run_sack
#print axioms run_scoreboard_work
#print axioms run_receiveData_work
#print axioms run_receiveAll_work

end TcpSpec.ReceiveReach
