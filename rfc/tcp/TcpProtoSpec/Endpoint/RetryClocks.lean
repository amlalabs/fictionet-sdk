import TcpProtoSpec.Endpoint.TransmissionStalls

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.8.6.1, verbatim:

  As long as the receiving TCP peer continues to send acknowledgments in
  response to the probe segments, the sending TCP peer MUST allow the
  connection to stay open (MUST-37).
-/

/-- Unanswered transmissions of position `y` during zero-window probing:
resets whenever `y` stops being outstanding or whenever a processed ACK
arrives while the peer's advertised window is zero (RFC 9293 §3.8.6.1,
MUST-37), so answered probes never accumulate toward R1/R2. -/
def probeTransmissions (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Nat × Option Nat :=
  (prefixes tr).foldl (fun acc pe =>
    let q := proj pe.1
    let qAfter := proj (pe.1 ++ [pe.2])
    match pe.2 with
    | .sent x _ =>
      if zeroWindowRegime a q && !x.seg.header.flags.syn &&
          streamSend a q x.seg && occupies x.seg y then (acc.1 + 1, acc.2.or (some x.t)) else acc
    | .received r _ =>
      let zeroNow :=
        zeroWindowRegime a q ||
        zeroWindowRegime a qAfter
      if !outstanding (sndState a qAfter) y || (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then
        (0, none)
      else acc
    | _ => if outstanding (sndState a qAfter) y then acc else (0, none)) (0, none)

/-- A SYN or SYN,ACK cannot add to zero-window probe accounting. -/
theorem probeTransmissions_snoc_syn (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore) (hsyn : x.seg.header.flags.syn = true) (y : UInt32) :
    probeTransmissions a (tr ++ [.sent x m]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [hsyn]

/-- A transmission outside the zero-window regime cannot start a probe count. -/
theorem probeTransmissions_snoc_outside_regime (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore) (hregime : zeroWindowRegime a (proj tr) = false) (y : UInt32) :
    probeTransmissions a (tr ++ [.sent x m]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [hregime]

/-- Effective transmissions of position `y` for R1/R2 thresholds: counts only
unanswered probes since the last processed ACK when the effective send window
is zero (`adoptedZero`, MUST-37), and all transmissions since `y` became
outstanding otherwise. -/
def effectiveTransmissions (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Nat × Option Nat :=
  if zeroWindowRegime a (proj tr) then probeTransmissions a tr y else transmissions a tr y

/-- The peer answers zero-window probes (§3.8.6.1, MUST-37): its effective window is
zero, a probe was sent, and an ACK arrived after the last probe. -/
def probesAnswered (a : Agreed) (p : List Event) : Bool :=
  adoptedZero a p &&
  match ((withPrefix p).filter fun pe => match pe.2 with
      | .sent x => isEffProbe a pe.1 x.seg
      | _ => false).getLast? with
  | none => false
  | some last =>
    ((withPrefix p).drop (last.1.length + 1)).any fun pe => match pe.2 with
      | .received r => r.seg.header.flags.ack && r.d.action == .process
      | _ => false

/-- The local first-send deferral is invisible to the protocol history. -/
theorem proj_snoc_lowerDeferred (tr : List (Entry Message)) (t : Nat) (y : UInt32) (syn : Bool) :
    proj (tr ++ [.lowerDeferred t y syn]) = proj tr := by
  unfold proj
  rw [List.filterMap_append]
  exact List.append_nil _

/-- A due timer leaves the origin of the stall unchanged. -/
theorem deferredRtoOrigin_snoc_timer (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    deferredRtoOrigin a (tr ++ [.timerExpired t]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A first-send deferral records the position, origin and probe clock. -/
theorem deferredRtoOrigin_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.lowerDeferred t y syn]) =
      some ⟨t, y, syn, if zeroWindowRegime a (proj tr) then some t else none⟩ := by
  unfold deferredRtoOrigin at *
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [horigin, hflight]
  rfl

/-- Initially deferring an occupying segment starts the stall even though
the TCP sending state still has no octet outstanding. -/
theorem earliestRtoPosition_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none) :
    earliestRtoPosition a (tr ++ [.lowerDeferred t y syn]) = some y := by
  simp [earliestRtoPosition, proj_snoc_lowerDeferred, hflight,
    deferredRtoOrigin_snoc_lowerDeferred a tr t y syn hflight horigin]

/-- The clock of ordinary retransmission. It includes the time spent waiting for
the first send. -/
def ordinaryRtoStallSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  let deferred := (deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)
  (deferred.map (·.time)).or (stalledSince a tr y)

/-- An unanswered probe can have its first retransmission clock armed while
the lower layer is still holding it. -/
def rtoProbeSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  let deferred := (deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)
  (deferred.bind (·.probe)).or (probeTransmissions a tr y).2

/-- The first local deferral starts the retransmission clock at its own
observation time. -/
theorem ordinaryRtoStallSince_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none) :
    ordinaryRtoStallSince a (tr ++ [.lowerDeferred t y syn]) y = some t := by
  simp [ordinaryRtoStallSince, deferredRtoOrigin_snoc_lowerDeferred a tr t y syn hflight horigin]

/-- In the zero-window regime the first local deferral also starts the
probe clock. -/
theorem rtoProbeSince_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none)
    (hprobe : zeroWindowRegime a (proj tr) = true) :
    rtoProbeSince a (tr ++ [.lowerDeferred t y syn]) y = some t := by
  simp [rtoProbeSince, deferredRtoOrigin_snoc_lowerDeferred a tr t y syn hflight horigin, hprobe, Option.filter_some]

/-- Emitting the waiting segment keeps its original retransmission clock. -/
theorem deferredRtoOrigin_snoc_sent (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent x m]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- After a lower-layer deferral the actual first send starts the clock of the
transmitted stream and leaves the ordinary clock at the deferral. -/
theorem first_deferred_send_clocks (a : Agreed) (tr : List (Entry Message))
    (origin : DeferredSend) (x : Tx) (m : SendMore)
    (deferred : deferredRtoOrigin a tr = some origin)
    (physical : stalledSince a tr origin.seq = none)
    (stream : streamSend a (proj tr) x.seg = true)
    (position : occupies x.seg origin.seq = true) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) origin.seq = some origin.time ∧
      stalledSince a (tr ++ [.sent x m]) origin.seq = some x.t := by
  constructor
  · simp [ordinaryRtoStallSince, deferredRtoOrigin_snoc_sent, deferred]
  · unfold stalledSince at physical ⊢
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [physical]
    simp [stream, position]

/-- The active stall clock, of R1, of R2 and of the user timeout. In the
zero-window regime it runs from the first unanswered probe (MUST-37). -/
def rtoStallSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  if zeroWindowRegime a (proj tr) then rtoProbeSince a tr y
  else ordinaryRtoStallSince a tr y

/-- Only a running stall with unanswered probes can add an R1 timeout. -/
def rtoCounts (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Bool :=
  (rtoStallSince a tr y).isSome &&
    !(zeroWindowRegime a (proj tr) && probesAnswered a (proj tr))

/-- A due timer has no effect on the oldest position that is waiting for
transmission or acknowledgment. -/
theorem earliestRtoPosition_snoc_timer (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    earliestRtoPosition a (tr ++ [.timerExpired t]) = earliestRtoPosition a tr := by
  have hp : proj (tr ++ [.timerExpired t]) = proj tr := by
    unfold proj
    rw [List.filterMap_append]
    exact List.append_nil _
  simp only [earliestRtoPosition, hp, deferredRtoOrigin_snoc_timer]

/-- Due retransmission timeouts during the current stall at SND.UNA.
A processed acknowledgment resets the probe stall while the window is zero.
A timer with neither an outstanding segment nor a first segment waiting
for the layer below does not count. -/
def retransmissionTimeouts (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Nat :=
  (prefixes tr).foldl (fun count (pre, e) =>
    let q := proj pre
    let qAfter := proj (pre ++ [e])
    if earliestRtoPosition a (pre ++ [e]) != some y then 0
    else match e with
    | .timerExpired _ => if rtoCounts a pre y then count + 1 else count
    | .received r _ =>
      if r.seg.header.flags.ack && r.d.action == .process &&
          (zeroWindowRegime a q || zeroWindowRegime a qAfter) then 0
      else count
    | _ => count) 0

/-- A due timeout counts once for the current stall. -/
theorem retransmissionTimeouts_snoc_timeout (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t : Nat) :
    retransmissionTimeouts a (tr ++ [.timerExpired t]) y =
      if earliestRtoPosition a tr != some y then 0
      else if rtoCounts a tr y then retransmissionTimeouts a tr y + 1
      else retransmissionTimeouts a tr y := by
  unfold retransmissionTimeouts
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [earliestRtoPosition_snoc_timer]

/-- Receiving an ACK can restart a zero-window stall and can advance the
first outstanding position. -/
theorem retransmissionTimeouts_snoc_received (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (r : Rx) (m : RecvMore) :
    retransmissionTimeouts a (tr ++ [.received r m]) y =
      if earliestRtoPosition a (tr ++ [.received r m]) != some y then 0
      else if r.seg.header.flags.ack && r.d.action == .process &&
          (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received r m]))) then 0
      else retransmissionTimeouts a tr y := by
  unfold retransmissionTimeouts
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Sending a segment or delivering a report cannot add another timeout. -/
theorem retransmissionTimeouts_snoc_other (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (e : Entry Message)
    (ht : ∀ t, e ≠ .timerExpired t) (hr : ∀ r m, e ≠ .received r m) :
    retransmissionTimeouts a (tr ++ [e]) y =
      if earliestRtoPosition a (tr ++ [e]) != some y then 0
      else retransmissionTimeouts a tr y := by
  unfold retransmissionTimeouts
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | timerExpired t => exact (ht t rfl).elim
  | received r m => exact (hr r m rfl).elim
  | _ => rfl

/-- Once the waiting position is actually sent, the same unacknowledged
position keeps the timeouts already counted while the layer below held it. -/
theorem retransmissionTimeouts_snoc_first_deferred_send (a : Agreed)
    (tr : List (Entry Message)) (y : UInt32) (x : Tx) (m : SendMore)
    (oldest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some y) :
    retransmissionTimeouts a (tr ++ [.sent x m]) y = retransmissionTimeouts a tr y := by
  rw [retransmissionTimeouts_snoc_other a tr y (.sent x m)
    (by intro t impossible; cases impossible) (by intro r n impossible; cases impossible)]
  simp [earliestRtoPosition, oldest]

/-- A position without any active retransmission stall has a zero count. -/
theorem retransmissionTimeouts_of_no_position (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (inactive : earliestRtoPosition a tr ≠ some y) :
    retransmissionTimeouts a tr y = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton init e _ =>
    unfold retransmissionTimeouts
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [inactive]

/-- Arming a first send leaves the expiry count at zero. -/
theorem retransmissionTimeouts_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none) :
    retransmissionTimeouts a (tr ++ [.lowerDeferred t y syn]) y = 0 := by
  have inactive : earliestRtoPosition a tr ≠ some y := by
    simp [earliestRtoPosition, hflight, horigin]
  rw [retransmissionTimeouts_snoc_other a tr y (.lowerDeferred t y syn)
    (by intro _ different; cases different) (by intro _ _ different; cases different),
    retransmissionTimeouts_of_no_position a tr y inactive]
  simp

end TcpProtoSpec
