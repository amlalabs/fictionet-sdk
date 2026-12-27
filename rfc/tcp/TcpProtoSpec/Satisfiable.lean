import TcpProtoSpec.Decide
import TcpProtoSpec.Wire
import TcpProtoSpec.Mathlib

/-!
# The TCP spec is satisfiable by a connection that does real work

A whole connection, built segment by segment, meets every MUST rule of
`TcpProtoSpec.ValidTrace` and is a finished log (`ValidFinishedTrace`):
an active open with an MSS option, five octets sent and acknowledged, six
octets received and acknowledged, an active close with both FINs, and the
deletion of the connection after TIME-WAIT has run for 2 MSL.
-/

namespace TcpProtoSpec.Satisfiable

open TcpProtoSpec TcpProtoSpec.Decide

/-- The octets of a segment over `exNet`, with the checksum the RFC 1071
algorithm gives in the checksum field (RFC 9293 §3.1). `opts` is the option
area, a multiple of four octets. -/
def wire (src dst : UInt16) (seq ack : UInt32) (flags window : Nat) (opts data : Bytes) : Bytes :=
  let raw := beBytes 2 src.toNat ++ beBytes 2 dst.toNat ++ beBytes 4 seq.toNat ++ beBytes 4 ack.toNat ++
    [UInt8.ofNat ((20 + opts.length) / 4 * 16), UInt8.ofNat flags] ++ beBytes 2 window ++
    [0, 0, 0, 0] ++ opts ++ data
  let c := computedChecksum exNet raw
  (raw.set 16 (UInt8.ofNat (c / 256))).set 17 (UInt8.ofNat (c % 256))

/-- The segment those octets carry. -/
def segOf (bs : Bytes) (opts : List TcpOption) : Segment :=
  { header := parseHeader bs, options := opts, data := payload bs }

/-- This side: 10.0.0.1 port 12345. The peer: 10.0.0.2 port 80. -/
def lp : UInt16 := 12345
def rp : UInt16 := 80

/-- The local inputs of a send: a 65535-octet receive window, MMS_S 1500. -/
def loc : SendLocal :=
  { rcvWnd := 65535, ipOptionSize := 0, sndUp := none, held := fun _ => false }

def tx (t : Nat) (bs : Bytes) (opts : List TcpOption) : Tx :=
  { t := t, bytes := bs, seg := segOf bs opts, ect := false, loc := loc }

def rx (t : Nat) (bs : Bytes) (opts : List TcpOption) (rcvNxt : UInt32) : Rx :=
  { t := t, bytes := bs, arrival := { segment := segOf bs opts },
    d := { rcvNxt := rcvNxt, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process,
           ceHonored := false } }

def mss1460 : Bytes := [2, 4, 5, 180]

/-- The connection's log. -/
def openSyn : Tx := tx 1 (wire lp rp 1000 0 2 65535 mss1460 []) [.mss 1460]
def peerSynAck : Rx :=
  let base := rx 10 (wire rp lp 5000 1001 18 65535 mss1460 []) [.mss 1460] 5001
  { base with d := { base.d with activeOpen := true } }
def hello : Tx := tx 11 (wire lp rp 1001 5001 24 65535 [] [104, 101, 108, 108, 111]) []
def helloAcked : Rx := rx 20 (wire rp lp 5001 1006 16 65535 [] []) [] 5001
def world : Rx := rx 21 (wire rp lp 5001 1006 24 65535 [] [119, 111, 114, 108, 100, 33]) [] 5001
def worldAck : Tx := tx 22 (wire lp rp 1006 5007 16 65535 [] []) []
def ourFin : Tx := tx 30 (wire lp rp 1006 5007 17 65535 [] []) []
def finAcked : Rx := rx 40 (wire rp lp 5007 1007 16 65535 [] []) [] 5007
def peerFin : Rx := rx 50 (wire rp lp 5007 1007 17 65535 [] []) [] 5007
def peerFinAck : Tx := tx 51 (wire lp rp 1007 5008 16 65535 [] []) []

def conn : List Event :=
  [.sent openSyn, .received peerSynAck, .sent hello, .received helloAcked, .received world,
   .sent worldAck, .sent ourFin, .received finAcked, .received peerFin, .sent peerFinAck,
   .closed (51 + 2 * mslMs) .timeWaitDone]

/-- What the handshake agreed: the peer's MSS of 1460, no scaling, no
timestamps. -/
def agreed : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }

/-! ## Bounded forms of the rules that range over every index -/

/-- `AckCountOk` needs checking only up to the log's length: past it,
`tr.take n` is the whole log. -/
theorem ackCountOk_of_bounded (a : Agreed) (tr : List Event)
    (h : (∀ n ≤ tr.length, acksSpent a (tr.take n) ≤ (rxs (tr.take n)).length) ∧
      (withPrefix tr).all (fun pe => match pe.2 with
        | .sent t => !(bareAck a pe.1 t.seg && !windowUpdate a pe.1 t.seg) || decide (0 < (ackAllowance a pe.1).1)
        | _ => true) = true) : AckCountOk a tr := by
  refine ⟨fun n => ?_, fun pe hpe => ?_⟩
  · by_cases hn : n ≤ tr.length
    · exact h.1 n hn
    · have := h.1 tr.length (Nat.le_refl _)
      rw [List.take_of_length_le (by omega)]
      rwa [List.take_length] at this
  · have hall := List.all_eq_true.mp h.2 pe hpe
    cases he : pe.2 with
    | sent t =>
      rw [he] at hall
      intro hb hw
      simp [hb, hw] at hall
      exact hall
    | _ => trivial

/-- MUST-40 holds when every arrival that must be acknowledged is
acknowledged by a send within 500 ms, and nothing between the arrival and
that send comes 500 ms or more after the arrival. -/
theorem ackDeadlinesOk_of_acked (a : Agreed) (tr : List Event)
    (h : ∀ i < tr.length, ∀ r, (tr[i]?.bind Event.rx?) = some r → needsAck a (tr.take i) r = true →
      ∃ k ∈ List.range tr.length, i < k ∧ (∀ j < k, i < j → ((tr[j]?).map Event.time).getD 0 < r.t + ackDelayMs) ∧
        ∃ t, (tr[k]?.bind Event.tx?) = some t ∧ t.t < r.t + ackDelayMs ∧
          acksRx a (tr.take i) r t = true) :
    AckDeadlinesOk a tr := by
  intro i j r hij hi hn ⟨e, he, hlate⟩
  have hilen : i < tr.length := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨k, _, hik, hbefore, t, ht, htime, hacks⟩ := h i hilen r (by simp [hi, Event.rx?]) hn
  have hkt : tr[k]? = some (.sent t) := by
    cases hk : tr[k]? with
    | none => simp [hk] at ht
    | some ev => cases ev <;> simp [hk, Event.tx?] at ht; subst ht; rfl
  refine ⟨k, t, hik, ?_, hkt, htime, hacks⟩
  by_contra hkj
  have hjk : j ≤ k := by omega
  rcases Nat.lt_or_eq_of_le hjk with hjk | hjk
  · have := hbefore j hjk hij
    simp [he] at this
    omega
  · subst hjk
    rw [hkt] at he
    cases he
    simp [Event.time] at hlate
    omega

/-- The finished-log rule on acknowledgments, in the same bounded form. -/
theorem finishedAcks_of_acked (a : Agreed) (tr : List Event)
    (h : ∀ i < tr.length, ∀ r, (tr[i]?.bind Event.rx?) = some r → needsAck a (tr.take i) r = true →
      ∃ k ∈ List.range tr.length, i < k ∧ ∃ t, (tr[k]?.bind Event.tx?) = some t ∧ t.t < r.t + ackDelayMs ∧
        acksRx a (tr.take i) r t = true) :
    ∀ i r, tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
      (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧ acksRx a (tr.take i) r t = true) ∨
      (∃ k e, i < k ∧ tr[k]? = some e ∧ e.time < r.t + ackDelayMs ∧ ended (tr.take (k + 1)) = true) := by
  intro i r hi hn
  have hilen : i < tr.length := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨k, _, hik, t, ht, htime, hacks⟩ := h i hilen r (by simp [hi, Event.rx?]) hn
  have hkt : tr[k]? = some (.sent t) := by
    cases hk : tr[k]? with
    | none => simp [hk] at ht
    | some ev => cases ev <;> simp [hk, Event.tx?] at ht; subst ht; rfl
  exact .inl ⟨k, t, hik, hkt, htime, hacks⟩

instance decTimesOk : (tr : List Event) → Decidable (TimesOk tr)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: rest =>
    have := decTimesOk (b :: rest)
    inferInstanceAs (Decidable (a.time ≤ b.time ∧ TimesOk (b :: rest)))

/-! ## Each entry meets the rules after the ones before it -/

/-- The simplification that exposes a rule's decidable parts. -/
macro "event_rules" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
    simp only [EventOk, SendOk, SendRules, RecvOk, Received]
    try simp only [$xs,*]
    try simp only [reduceCtorEq, Bool.false_eq_true, implies_true, List.not_mem_nil,
      IsEmpty.forall_iff, true_and, and_true, exists_false, imp_false, false_implies, forall_const]
    and_intros
    all_goals first
      | decide +kernel
      | exact Wire.tolerated_of_parse _ _ (by decide +kernel)))

theorem openSyn_isn :
    UInt32.ofNat (exWireConfig.isnClock (1000 * openSyn.t) +
      exWireConfig.isnOffset exNet openSyn.seg.header.srcPort openSyn.seg.header.dstPort) = 1000 :=
  exWireIsn

theorem ev0 : EventOk exNet exWireConfig agreed ([], .sent openSyn) := by
  have h1 : openSyn.loc.held = fun _ => false := rfl
  have h2 : openSyn.seg.sackValues = [] := rfl
  have h3 : openSyn.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed [] = [] := rfl
  event_rules [h1, h2, h3, h4, openSyn_isn]

theorem ev1 : EventOk exNet exWireConfig agreed ([.sent openSyn], .received peerSynAck) := by
  event_rules []

theorem ev2 : EventOk exNet exWireConfig agreed (conn.take 2, .sent hello) := by
  have h1 : hello.loc.held = fun _ => false := rfl
  have h2 : hello.seg.sackValues = [] := rfl
  have h3 : hello.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (conn.take 2) = [.ackData] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem ev3 : EventOk exNet exWireConfig agreed (conn.take 3, .received helloAcked) := by
  event_rules []

theorem ev4 : EventOk exNet exWireConfig agreed (conn.take 4, .received world) := by
  event_rules []

theorem ev5 : EventOk exNet exWireConfig agreed (conn.take 5, .sent worldAck) := by
  have h1 : worldAck.loc.held = fun _ => false := rfl
  have h2 : worldAck.seg.sackValues = [] := rfl
  have h3 : worldAck.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (conn.take 5) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem ev6 : EventOk exNet exWireConfig agreed (conn.take 6, .sent ourFin) := by
  have h1 : ourFin.loc.held = fun _ => false := rfl
  have h2 : ourFin.seg.sackValues = [] := rfl
  have h3 : ourFin.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (conn.take 6) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem ev7 : EventOk exNet exWireConfig agreed (conn.take 7, .received finAcked) := by
  event_rules []

theorem ev8 : EventOk exNet exWireConfig agreed (conn.take 8, .received peerFin) := by
  event_rules []

theorem ev9 : EventOk exNet exWireConfig agreed (conn.take 9, .sent peerFinAck) := by
  have h1 : peerFinAck.loc.held = fun _ => false := rfl
  have h2 : peerFinAck.seg.sackValues = [] := rfl
  have h3 : peerFinAck.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (conn.take 9) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem ev10 : EventOk exNet exWireConfig agreed (conn.take 10, .closed (51 + 2 * mslMs) .timeWaitDone) := by
  event_rules []

theorem conn_withPrefix : withPrefix conn =
    [([], .sent openSyn), ([.sent openSyn], .received peerSynAck), (conn.take 2, .sent hello),
     (conn.take 3, .received helloAcked), (conn.take 4, .received world), (conn.take 5, .sent worldAck),
     (conn.take 6, .sent ourFin), (conn.take 7, .received finAcked), (conn.take 8, .received peerFin),
     (conn.take 9, .sent peerFinAck), (conn.take 10, .closed (51 + 2 * mslMs) .timeWaitDone)] := rfl

/-! ## The connection is a correct, finished log -/

/-- RFC 9293 §3.4.1: no timestamps are sent, so no timestamp clock rule
applies; the ISN clock is the exact 4 µs counter and F() is keyed. -/
theorem conn_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed conn := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [conn_withPrefix]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10⟩

/-- **Satisfiable.** A whole connection meets every MUST rule and finishes
with nothing owed: the handshake completes, five octets go out and are
acknowledged, six octets arrive and are acknowledged within 500 ms, both
FINs are exchanged and acknowledged, and the connection is deleted after
TIME-WAIT has run for 2 MSL. -/
theorem conn_finished :
    ValidFinishedTrace exWireCfgOf 0 exNet 0 agreed conn := by
  refine ⟨conn_valid, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  apply finishedAcks_of_acked
  decide +kernel

/-- The log does real work: the handshake completed (both SYNs acknowledged),
the peer's six octets and FIN were taken (RCV.NXT went from 5001 to 5008),
this side's five octets and FIN were acknowledged (SND.UNA went from 1000
to 1007), and the connection was deleted after TIME-WAIT. -/
theorem conn_does_work :
    established agreed (conn.take 2) = true ∧
    (receiveState agreed (conn.take 2)).map (·.next) = some 5001 ∧
    (receiveState agreed conn).map (·.next) = some 5008 ∧
    (sndState agreed conn).iss = some 1000 ∧ (sndState agreed conn).una = 1007 ∧
    (txs conn).map (·.seg.data.length) = [0, 5, 0, 0, 0] ∧
    (rxs conn).map (·.seg.data.length) = [0, 0, 6, 0, 0] ∧
    timeWait agreed (conn.take 10) = true ∧ ended conn = true := by
  decide +kernel

/-! ## Doing nothing does not meet the rules where the RFC says act

The rules of `ValidTrace` hold of every prefix of a correct log, so the
empty log and any log cut short meet them; what the RFC requires this side
to do appears as an obligation that a later entry, or the end of the log,
must discharge. Each theorem below takes an endpoint that receives a segment
and then does nothing, and shows the spec rejects it. -/

/-- A <SYN> from the peer arriving in LISTEN, processed (RFC 9293 §3.10.7.2). -/
def listenSyn : Rx := rx 5 (wire rp lp 7000 0 2 65535 [] []) [] 0

/-- With no MSS option in the peer's SYN, SendMSS is the IPv4 default 536
(MUST-15). -/
def listenAgreed : Agreed := { sendMss := 536, rcvShift := 0, sndShift := 0, tsOk := false }

theorem listen_ev : EventOk exNet exWireConfig listenAgreed ([], .received listenSyn) := by
  event_rules []

/-- The arrival alone is a correct log. -/
theorem listen_valid :
    ValidTrace exWireCfgOf 0 exNet 0 listenAgreed
      [.received listenSyn] := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · intro pe hpe
    simp only [withPrefix, withPrefixAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
    subst hpe
    exact listen_ev

/-- **Do nothing on a SYN.** RFC 9293 §3.10.7.2: on a <SYN> in LISTEN,
"ISS should be selected and a SYN segment sent of the form:
<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>". A listener that takes the SYN and
sends nothing leaves the <SYN,ACK> owed, so its log is not finished. -/
theorem listen_silent_not_finished :
    owedReplies listenAgreed [.received listenSyn] = [.synAck] ∧
    ¬ValidFinishedTrace exWireCfgOf 0 exNet 0 listenAgreed
      [.received listenSyn] := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have := h.2.1
  revert this
  decide +kernel

/-- An entry 579 ms after the peer's data, with no ACK sent in between. -/
def idle : List Event := conn.take 5 ++ [.cwndReduced 600]

/-- **Do nothing on data.** MUST-40 (RFC 9293 §3.8.6.3): "the delay MUST be
less than 0.5 seconds". After the peer's six octets arrive at 21 ms, an
endpoint that sends nothing has no correct log reaching 600 ms. -/
theorem idle_invalid :
    ¬ValidTrace exWireCfgOf 0 exNet 0 agreed idle := by
  intro hv
  have hdead := hv.2.2.2.2.2.2.2.2.2.1
  obtain ⟨k, t, hk, hkj, hkt, _⟩ := hdead 4 5 world (by decide) rfl (by decide +kernel)
    ⟨.cwndReduced 600, rfl, by decide⟩
  omega

/-- The same entry after the ACK went out at 22 ms is correct: only the
missing acknowledgment makes `idle` wrong. -/
theorem acked_then_idle_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed
      (conn.take 6 ++ [.cwndReduced 600]) := by
  have hev : EventOk exNet exWireConfig agreed (conn.take 6, .cwndReduced 600) := by
    event_rules []
  have hpre : withPrefix (conn.take 6 ++ [.cwndReduced 600]) =
      [([], .sent openSyn), ([.sent openSyn], .received peerSynAck), (conn.take 2, .sent hello),
       (conn.take 3, .received helloAcked), (conn.take 4, .received world), (conn.take 5, .sent worldAck),
       (conn.take 6, .cwndReduced 600)] := rfl
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, ev2, ev3, ev4, ev5, hev⟩

end TcpProtoSpec.Satisfiable
