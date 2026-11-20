import Http2EngineSpec

/-!
# A capped content-length changes nothing below 2^64

Owner decision 1 (2026-11-18): the engine's content counters (`received`,
`sentContent`) are 64-bit, and the supported domain keeps them below 2^64
(`Interface.Input.supported`, fail closed). The engine keeps a declared
content-length as `capLength n = min n 2^64` (RFC 9110 section 8.6: a
recipient "MUST anticipate potentially large decimal numerals and prevent
parsing errors due to integer conversion overflows"). The spec's three
places that keep a declared length (`Sized`, `SemanticHeaders`,
`SendHeaders`) take the keeping function as `keep`, `capLength` by default.

This file proves that the capped spec is the exact one (`keep := id`) read
through `capState`, which caps every kept length: on a state whose
counters are below 2^64, for every option set and every supported input,
`advance options (capState a) input = capState (advance options a input id)`.

`capState` changes only the two kept lengths of each stream record. Every
spec function is shown to commute with it, one at a time. The only reads of
a kept length are `Length` (`FrameError`, `detectedCodes`), where
`length_capped` applies: the counter plus the octets of the frame stay below
2^64, from `Below` and the domain guard on DATA.
-/

namespace Http2Spec.Capped

open Http2Spec

/-! ## The capped reading -/

/-- A stream record with its kept content-lengths capped. -/
def capRec (s : Stream) : Stream :=
  { s with declared := s.declared.map capLength, sendDeclared := s.sendDeclared.map capLength }

/-- Every record capped. -/
def capStreams : Records Stream → Records Stream
  | .finite rows => .finite (rows.map fun _ v => capRec v)
  | .arbitrary read => .arbitrary fun k => capRec (read k)

/-- A connection with every record capped. -/
def capConn (c : Connection) : Connection := { c with streams := capStreams c.streams }

/-- A kernel result with its connection capped. -/
def capOut (r : Output × Connection) : Output × Connection := (r.1, capConn r.2)

/-- The content counters of every record are below 2^64. -/
def Below (c : Connection) : Prop :=
  ∀ id, (c.streams id).received < 2 ^ 64 ∧ (c.streams id).sentContent < 2 ^ 64

/-! ## Records -/

section fields
variable (s : Stream)
@[simp] theorem capRec_state : (capRec s).state = s.state := rfl
@[simp] theorem capRec_sendWindow : (capRec s).sendWindow = s.sendWindow := rfl
@[simp] theorem capRec_sendAwaitsPositive :
    (capRec s).sendAwaitsPositive = s.sendAwaitsPositive := rfl
@[simp] theorem capRec_recvWindow : (capRec s).recvWindow = s.recvWindow := rfl
@[simp] theorem capRec_owed : (capRec s).owed = s.owed := rfl
@[simp] theorem capRec_sendPhase : (capRec s).sendPhase = s.sendPhase := rfl
@[simp] theorem capRec_recvPhase : (capRec s).recvPhase = s.recvPhase := rfl
@[simp] theorem capRec_received : (capRec s).received = s.received := rfl
@[simp] theorem capRec_delivered : (capRec s).delivered = s.delivered := rfl
@[simp] theorem capRec_requested : (capRec s).requested = s.requested := rfl
@[simp] theorem capRec_responded : (capRec s).responded = s.responded := rfl
@[simp] theorem capRec_failed : (capRec s).failed = s.failed := rfl
@[simp] theorem capRec_endDelivered : (capRec s).endDelivered = s.endDelivered := rfl
@[simp] theorem capRec_closedDelivered : (capRec s).closedDelivered = s.closedDelivered := rfl
@[simp] theorem capRec_racing : (capRec s).racing = s.racing := rfl
@[simp] theorem capRec_closedAt : (capRec s).closedAt = s.closedAt := rfl
@[simp] theorem capRec_passed : (capRec s).passed = s.passed := rfl
@[simp] theorem capRec_declared : (capRec s).declared = s.declared.map capLength := rfl
@[simp] theorem capRec_resetAt : (capRec s).resetAt = s.resetAt := rfl
@[simp] theorem capRec_connectRequested : (capRec s).connectRequested = s.connectRequested := rfl
@[simp] theorem capRec_headRequested : (capRec s).headRequested = s.headRequested := rfl
@[simp] theorem capRec_tunnel : (capRec s).tunnel = s.tunnel := rfl
@[simp] theorem capRec_noContent : (capRec s).noContent = s.noContent := rfl
@[simp] theorem capRec_sendDeclared :
    (capRec s).sendDeclared = s.sendDeclared.map capLength := rfl
@[simp] theorem capRec_sentContent : (capRec s).sentContent = s.sentContent := rfl
@[simp] theorem capRec_sendNoContent : (capRec s).sendNoContent = s.sendNoContent := rfl
@[simp] theorem capRec_connectReady : (capRec s).connectReady = s.connectReady := rfl
@[simp] theorem capRec_peerSaw : (capRec s).peerSaw = s.peerSaw := rfl
end fields

theorem capLength_capLength (n : Nat) : capLength (capLength n) = capLength n := by
  simp only [capLength]; omega

@[simp] theorem capRec_capRec (s : Stream) : capRec (capRec s) = capRec s := by
  simp [capRec, Option.map_map, Function.comp_def, capLength_capLength]

@[simp] theorem capRec_empty : capRec {} = {} := rfl

theorem capRec_eq_empty {s : Stream} : capRec s = {} ↔ s = {} := by
  constructor
  · intro h
    have hd : s.declared.map capLength = none := congrArg Stream.declared h
    have hs : s.sendDeclared.map capLength = none := congrArg Stream.sendDeclared h
    rw [Option.map_eq_none_iff] at hd hs
    rw [← h]
    cases s
    simp only at hd hs
    subst hd hs
    rfl
  · intro h; subst h; rfl

@[simp] theorem capRec_eq_default {s : Stream} : capRec s = default ↔ s = default :=
  capRec_eq_empty

@[simp] theorem capRec_beq_empty (s : Stream) : (capRec s == {}) = (s == {}) := by
  by_cases h : s = {}
  · subst h; rfl
  · have h' : capRec s ≠ {} := fun e => h (capRec_eq_empty.mp e)
    simp [h, h']

@[simp] theorem capRec_bne_empty (s : Stream) : (capRec s != {}) = (s != {}) := by
  simp only [bne, capRec_beq_empty]

@[simp] theorem capStreams_get (r : Records Stream) (k : Nat) :
    capStreams r k = capRec (r k) := by
  cases r with
  | arbitrary read => rfl
  | finite rows =>
    show (rows.map fun _ v => capRec v).getD k default = capRec (rows.getD k default)
    rw [Std.ExtTreeMap.getD_map, Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases rows[k]? <;> rfl

theorem capStreams_put (r : Records Stream) (k : Nat) (v : Stream) :
    (capStreams r).put k (capRec v) = capStreams (r.put k v) := by
  cases r with
  | arbitrary read =>
    show Records.arbitrary _ = Records.arbitrary _
    congr 1; funext o
    by_cases h : o = k <;> simp [h]
  | finite rows =>
    show Records.finite _ = Records.finite _
    congr 1
    by_cases e : v = default
    · have e' : capRec v = default := capRec_eq_default.mpr e
      rw [ite_eq_left e, ite_eq_left e']
      apply Std.ExtTreeMap.ext_getElem?; intro o
      simp only [Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_erase]
      split <;> simp
    · have e' : capRec v ≠ default := fun h => e (capRec_eq_default.mp h)
      rw [ite_eq_right e, ite_eq_right e']
      apply Std.ExtTreeMap.ext_getElem?; intro o
      simp only [Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_insert]
      split <;> simp

@[simp] theorem capStreams_keys (r : Records Stream) (high : Nat) :
    (capStreams r).keys high = r.keys high := by
  cases r with
  | arbitrary read => rfl
  | finite rows =>
    show (rows.map fun _ v => capRec v).keys.filter _ = rows.keys.filter _
    rw [Std.ExtTreeMap.keys_map]

/-- `change` commutes with capping when the change does. -/
theorem capStreams_change (r : Records Stream) (f g : Nat → Stream → Stream)
    (hfg : ∀ id s, g id (capRec s) = capRec (f id s)) :
    (capStreams r).change g = capStreams (r.change f) := by
  cases r with
  | arbitrary read =>
    show Records.arbitrary _ = Records.arbitrary _
    congr 1; funext o
    exact hfg o (read o)
  | finite rows =>
    show Records.finite _ = Records.finite _
    congr 1
    apply Std.ExtTreeMap.ext_getElem?; intro o
    simp only [Std.ExtTreeMap.getElem?_filterMap', Std.ExtTreeMap.getElem?_map]
    cases rows[o]? with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.bind_some, hfg, capRec_eq_default]
      split <;> rfl

/-- `every` reads the capped records as the uncapped ones when its test does. -/
theorem capStreams_every (r : Records Stream) (t u : Nat → Stream → Bool)
    (htu : ∀ id s, u id (capRec s) = t id s) :
    (capStreams r).every u = r.every t := by
  cases r with
  | arbitrary read =>
    simp only [capStreams, Records.every]
    congr 1
    apply propext
    exact forall_congr' fun id => by rw [htu]
  | finite rows =>
    simp only [capStreams, Records.every, Std.ExtTreeMap.keys_map]
    congr 1
    funext id
    simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_map]
    cases h : rows[id]? with
    | none => simpa [capRec_empty] using htu id {}
    | some v => simpa using htu id v

/-! ## The connection -/

@[simp] theorem capConn_streams (c : Connection) (id : Nat) :
    (capConn c).streams id = capRec (c.streams id) := capStreams_get _ _

@[simp] theorem capConn_keys (c : Connection) (high : Nat) :
    (capConn c).streams.keys high = c.streams.keys high := capStreams_keys _ _

@[simp] theorem capConn_role (c : Connection) : (capConn c).role = c.role := rfl
@[simp] theorem capConn_localHigh (c : Connection) : (capConn c).localHigh = c.localHigh := rfl
@[simp] theorem capConn_remoteHigh (c : Connection) : (capConn c).remoteHigh = c.remoteHigh := rfl
@[simp] theorem capConn_peerSettings (c : Connection) :
    (capConn c).peerSettings = c.peerSettings := rfl
@[simp] theorem capConn_localSettings (c : Connection) :
    (capConn c).localSettings = c.localSettings := rfl
@[simp] theorem capConn_unacked (c : Connection) : (capConn c).unacked = c.unacked := rfl
@[simp] theorem capConn_waiting (c : Connection) : (capConn c).waiting = c.waiting := rfl
@[simp] theorem capConn_sendWindow (c : Connection) : (capConn c).sendWindow = c.sendWindow := rfl
@[simp] theorem capConn_recvWindow (c : Connection) : (capConn c).recvWindow = c.recvWindow := rfl
@[simp] theorem capConn_owed (c : Connection) : (capConn c).owed = c.owed := rfl
@[simp] theorem capConn_prefaceReceived (c : Connection) :
    (capConn c).prefaceReceived = c.prefaceReceived := rfl
@[simp] theorem capConn_failure (c : Connection) : (capConn c).failure = c.failure := rfl
@[simp] theorem capConn_goawaySent (c : Connection) : (capConn c).goawaySent = c.goawaySent := rfl
@[simp] theorem capConn_goawayReceived (c : Connection) :
    (capConn c).goawayReceived = c.goawayReceived := rfl
@[simp] theorem capConn_transportClosed (c : Connection) :
    (capConn c).transportClosed = c.transportClosed := rfl
@[simp] theorem capConn_pings (c : Connection) : (capConn c).pings = c.pings := rfl
@[simp] theorem capConn_block (c : Connection) : (capConn c).block = c.block := rfl
@[simp] theorem capConn_settingsAcked (c : Connection) :
    (capConn c).settingsAcked = c.settingsAcked := rfl
@[simp] theorem capConn_now (c : Connection) : (capConn c).now = c.now := rfl
@[simp] theorem capConn_rtt (c : Connection) : (capConn c).rtt = c.rtt := rfl
@[simp] theorem capConn_settingsDelay (c : Connection) :
    (capConn c).settingsDelay = c.settingsDelay := rfl
@[simp] theorem capConn_settingsSentAt (c : Connection) :
    (capConn c).settingsSentAt = c.settingsSentAt := rfl
@[simp] theorem capConn_firstGoawayAt (c : Connection) :
    (capConn c).firstGoawayAt = c.firstGoawayAt := rfl
@[simp] theorem capConn_unackedEntries (c : Connection) :
    (capConn c).unackedEntries = c.unackedEntries := rfl
@[simp] theorem capConn_reservedLimit (c : Connection) :
    (capConn c).reservedLimit = c.reservedLimit := rfl
@[simp] theorem capConn_pingClosed (c : Connection) : (capConn c).pingClosed = c.pingClosed := rfl
@[simp] theorem capConn_settingsLimit (c : Connection) :
    (capConn c).settingsLimit = c.settingsLimit := rfl

@[simp] theorem local_capConn (c : Connection) (id : Nat) : Local (capConn c) id = Local c id := rfl

theorem lookup_capConn (c : Connection) (id : Nat) : Lookup (capConn c) id = capRec (Lookup c id) := by
  have hs := capConn_streams c id
  unfold Lookup
  rw [hs]
  generalize c.streams id = s
  generalize hb : (s.state == State.idle &&
    decide (id ≤ if Local c id = true then c.localHigh else c.remoteHigh)) = b
  change (if (s.state == State.idle &&
      decide (id ≤ if Local c id = true then c.localHigh else c.remoteHigh)) = true
      then { capRec s with state := .closed } else capRec s) =
    capRec (if (s.state == State.idle &&
      decide (id ≤ if Local c id = true then c.localHigh else c.remoteHigh)) = true
      then { s with state := .closed } else s)
  rw [hb]
  cases b <;> rfl

theorem put_capConn (c : Connection) (id : Nat) (s : Stream) :
    Put (capConn c) id (capRec s) = capConn (Put c id s) := by
  simp only [Put, capConn, capStreams_put]

theorem establish_capConn (c : Connection) (id : Nat) (s : Stream) :
    Establish (capConn c) id (capRec s) = capConn (Establish c id s) := by
  simp only [Establish, put_capConn, local_capConn, capConn_localHigh, capConn_remoteHigh]
  split <;> rfl

/-- Capping a result pushed inside a stored record, as the capped spec builds it. -/
theorem capConn_put (c : Connection) (id : Nat) (s : Stream) :
    capConn (Put c id s) = Put (capConn c) id (capRec s) := (put_capConn c id s).symm

theorem capConn_establish (c : Connection) (id : Nat) (s : Stream) :
    capConn (Establish c id s) = Establish (capConn c) id (capRec s) :=
  (establish_capConn c id s).symm

@[simp] theorem capOut_mk (o : Output) (c : Connection) : capOut (o, c) = (o, capConn c) := rfl

@[simp] theorem lastProcessed_capConn (c : Connection) : LastProcessed (capConn c) = LastProcessed c := rfl

theorem fail_capConn (c : Connection) (e : ErrorCode) : Fail (capConn c) e = capOut (Fail c e) := by
  simp only [Fail, capOut_mk, lookup_capConn, capConn_keys, capRec_tunnel, capRec_state,
    capConn_role, capConn_localHigh, capConn_remoteHigh, lastProcessed_capConn]
  rfl

theorem reset_capConn (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) :
    Reset (capConn c) id e send = capOut (Reset c id e send) := by
  simp only [Reset, capOut_mk, lookup_capConn, capRec_state, capRec_racing, capRec_resetAt,
    capRec_peerSaw, capRec_closedAt, capRec_tunnel, capRec_failed, capConn_role, capConn_now,
    capConn_establish]
  rfl

/-! ## Reading a kept length -/

/-- A message's content stays below 2^64 on its stream's count, in the
direction it travels: the domain guard on DATA (`Input.supported`). -/
def Room64 (c : Connection) (d : Direction) (id : Nat) : Message → Prop
  | .data bytes _ _ =>
    (match d with | .receive => (c.streams id).received | .send => (c.streams id).sentContent) +
      bytes < 2 ^ 64
  | _ => True

/-- `Lookup` changes only the state of a record. -/
theorem lookup_with (c : Connection) (id : Nat) :
    Lookup c id = c.streams id ∨ Lookup c id = { c.streams id with state := .closed } := by
  unfold Lookup
  dsimp only
  generalize c.streams id = s
  generalize (if Local c id = true then c.localHigh else c.remoteHigh) = high
  split
  · exact .inr rfl
  · exact .inl rfl

theorem lookup_received (c : Connection) (id : Nat) :
    (Lookup c id).received = (c.streams id).received := by
  rcases lookup_with c id with h | h <;> rw [h]

theorem lookup_sentContent (c : Connection) (id : Nat) :
    (Lookup c id).sentContent = (c.streams id).sentContent := by
  rcases lookup_with c id with h | h <;> rw [h]

theorem length_below (d : Option Nat) {r b : Nat} (l : Bool) (h : r + b < 2 ^ 64) :
    Length (d.map capLength) r b l = Length d r b l := length_capped d r b l h

@[simp] theorem fresh_capConn (c : Connection) (d : Direction) (id : Nat) :
    Fresh (capConn c) d id = Fresh c d id := rfl

@[simp] theorem receiveRoom_capConn (c : Connection) (n : Nat) :
    ReceiveRoom (capConn c) n = ReceiveRoom c n := rfl

@[simp] theorem receiveWindow_capConn (c : Connection) (s : Stream) :
    ReceiveWindow (capConn c) (capRec s) = ReceiveWindow c s := rfl

@[simp] theorem sendDataAllowed_capRec (s : Stream) :
    SendDataAllowed (capRec s) = SendDataAllowed s := rfl

@[simp] theorem projected_capConn (c : Connection) (s : Stream) :
    Projected (capConn c) (capRec s) = Projected c s := rfl

theorem activeCount_capConn (c : Connection) (side : Bool) :
    ActiveCount (capConn c) side = ActiveCount c side := by
  simp only [ActiveCount, capConn_keys, capConn_localHigh, capConn_remoteHigh, local_capConn,
    lookup_capConn]
  rfl

/-- `FrameError` reads a kept length only through `Length`, with the
stream's count plus at most the frame's content, which stays below 2^64. -/
theorem frameError_capConn (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (below : Below c) (room : Room64 c d id m) :
    FrameError (capConn c) d id m = FrameError c d id m := by
  have hr : (Lookup c id).received < 2 ^ 64 := by rw [lookup_received]; exact (below id).1
  have hs : (Lookup c id).sentContent < 2 ^ 64 := by rw [lookup_sentContent]; exact (below id).2
  unfold FrameError
  simp only [lookup_capConn, capConn_streams, capRec_state, capRec_recvPhase, capRec_sendPhase,
    capRec_passed, capRec_received, capRec_sentContent, capRec_declared, capRec_sendDeclared,
    capRec_tunnel, capRec_noContent, capRec_sendNoContent, capRec_sendWindow,
    sendDataAllowed_capRec, capConn_role, capConn_sendWindow, capConn_recvWindow,
    capConn_goawayReceived, capConn_peerSettings, capConn_localSettings, local_capConn,
    fresh_capConn, receiveRoom_capConn, activeCount_capConn, receiveWindow_capConn,
    projected_capConn]
  have rs : (Direction.receive == Direction.send) = false := rfl
  have sr : (Direction.send == Direction.receive) = false := rfl
  have ss : (Direction.send == Direction.send) = true := rfl
  have rr : (Direction.receive == Direction.receive) = true := rfl
  cases m <;> simp only [Room64] at room
  all_goals try rfl
  case headers =>
    have h1 : ∀ l, Length ((Lookup c id).declared.map capLength) (Lookup c id).received 0 l =
        Length (Lookup c id).declared (Lookup c id).received 0 l :=
      fun l => length_below _ l (by omega)
    have h2 : ∀ l, Length ((Lookup c id).sendDeclared.map capLength) (Lookup c id).sentContent 0 l =
        Length (Lookup c id).sendDeclared (Lookup c id).sentContent 0 l :=
      fun l => length_below _ l (by omega)
    simp only [h1, h2]
  case data bytes padding last =>
    cases d
    · have h1 : ∀ l, Length ((Lookup c id).sendDeclared.map capLength) (Lookup c id).sentContent
          bytes l = Length (Lookup c id).sendDeclared (Lookup c id).sentContent bytes l :=
        fun l => length_below _ l (by rw [lookup_sentContent]; exact room)
      simp only [h1, sr, ss, Bool.false_and, Bool.true_and]; rfl
    · have h1 : ∀ l, Length ((Lookup c id).declared.map capLength) (Lookup c id).received
          bytes l = Length (Lookup c id).declared (Lookup c id).received bytes l :=
        fun l => length_below _ l (by rw [lookup_received]; exact room)
      simp only [h1, rs, rr, Bool.false_and, Bool.true_and]

/-! ## Kernel functions, one at a time

Each takes the capped connection to the capped result of the uncapped one. -/

@[simp] theorem unprocessed_capConn (c : Connection) (l id : Nat) :
    Unprocessed (capConn c) l id = Unprocessed c l id := by
  simp only [Unprocessed, lookup_capConn, capRec_state, local_capConn]

/-- The same, as a filter predicate. -/
@[simp] theorem unprocessed_capConn_fun (c : Connection) (l : Nat) :
    Unprocessed (capConn c) l = Unprocessed c l := funext (unprocessed_capConn c l)

@[simp] theorem goawayLast_capConn (c : Connection) (l : Nat) :
    GoawayLast (capConn c) l = GoawayLast c l := rfl

@[simp] theorem closeMark_capConn (c : Connection) : CloseMark (capConn c) = CloseMark c := rfl

@[simp] theorem undelivered_capRec (s : Stream) : Undelivered (capRec s) = Undelivered s := rfl

@[simp] theorem refused_capRec (s : Stream) (mark : Nat) :
    Refused (capRec s) mark = capRec (Refused s mark) := rfl

theorem receiveGoaway_capConn (c : Connection) (last : Nat) (e : ErrorCode) :
    ReceiveGoaway (capConn c) last e = capOut (ReceiveGoaway c last e) := by
  have hch : (capStreams c.streams).change (fun id stream =>
        if Unprocessed c (GoawayLast c last) id then
          Refused (capRec (Lookup c id)) (CloseMark c) else stream) =
      capStreams (c.streams.change (fun id stream =>
        if Unprocessed c (GoawayLast c last) id then
          Refused (Lookup c id) (CloseMark c) else stream)) :=
    capStreams_change _ _ _ (by intro id s; split <;> rfl)
  unfold ReceiveGoaway
  simp only [capOut_mk, capConn_keys, unprocessed_capConn_fun, unprocessed_capConn,
    goawayLast_capConn, lookup_capConn,
    undelivered_capRec, closeMark_capConn, capConn_localHigh, capConn_owed]
  rw [show (capConn c).streams = capStreams c.streams from rfl, hch]
  rfl

end Http2Spec.Capped
