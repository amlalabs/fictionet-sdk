import TcpModel.Host

/-! # A segment no connection takes, against `rfc/tcp`

Where the host sends a segment it decoded (RFC 9293 §§3.3.1, 3.9.1.1,
3.10.7), proved against `rfc/tcp`'s own rules:

* `resetFor_rstForm`: the reset the model forms for an offending segment is
  the one §3.5.2 prescribes (`TcpProtoSpec.RstFormOk`).
* `closed_ok`: a segment for no connection and no record in LISTEN is
  processed in CLOSED, and the reply is one `TcpProtoSpec.ClosedOk` allows
  (§3.10.7.1): none for an RST or a silenced SYN, else the reset.
* `listen_ok`: a segment a record in LISTEN takes has an outcome
  `TcpProtoSpec.ListenOk` allows (§3.10.7.2): ignored, answered with the
  reset, or the connection opens. The record's RFC log takes the segment
  in each case.
* `wrongReset_fails`: the rule can fail: a reset that always takes sequence
  number zero breaks `RstFormOk` for a segment with an ACK. -/

namespace TcpModel

open TcpProtoSpec

/-- The reset the model forms is the one of §3.5.2 and §3.10.7.1:
`<SEQ=SEG.ACK><CTL=RST>` for a segment with ACK, else
`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`. -/
theorem resetFor_rstForm (s : Segment) :
    RstFormOk s (Tcb.resetFor s.header.dstPort s.header.srcPort s) := by
  unfold RstFormOk Tcb.resetFor Tcb.flags
  cases s.header.flags.ack <;> simp

/-- The SEND the host makes for a reply to a segment for `l`, `r`. -/
def Host.reply (s : Host) (l r : Socket) (rs : Segment) : IpRequest :=
  sendOf l.address r.address rs s.cfg.conn.diffserv (some s.cfg.conn.ttl)

/-- CLOSED (§3.10.7.1): with no connection of the pair and no record in
LISTEN awaiting it, the host sends exactly the reply `ClosedOk` allows, and
changes nothing else. -/
theorem closed_ok (s : Host) (now : Nat) (d : Datagram) (l r : Socket) (seg : Segment)
    (hc : s.connOf l r = none) (hl : s.listenerOf l r = none) :
    ∃ reply : Option Segment, ClosedOk (dgArrival d seg) reply ∧
      s.segment now d l r seg = { s with down := s.down ++ (reply.map (s.reply l r)).toList } := by
  unfold Host.segment
  simp only [hc, hl]
  have e : (dgArrival d seg).segment = seg := rfl
  by_cases h : (discardsSyn (dgArrival d seg) || seg.header.flags.rst) = true
  · refine ⟨none, ?_, ?_⟩
    · unfold ClosedOk
      simp only [e, h, ↓reduceIte]
    · simp only [h, ↓reduceIte, Option.map_none, Option.toList_none, List.append_nil]
  · refine ⟨some (Tcb.resetFor seg.header.dstPort seg.header.srcPort seg), ?_, ?_⟩
    · unfold ClosedOk
      simp only [e, h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, resetFor_rstForm seg⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- LISTEN (§3.10.7.2): with no connection of the pair and a record in
LISTEN awaiting it, the outcome is one `ListenOk` allows: ignored (nothing
sent or told; the record's log takes the segment), answered with the reset,
or the record opens the connection the SYN makes of it. -/
theorem listen_ok (s : Host) (now : Nat) (d : Datagram) (l r : Socket) (seg : Segment)
    (h : Handle) (rc : Record) (hc : s.connOf l r = none) (hl : s.listenerOf l r = some (h, rc)) :
    ∃ o : ListenOutcome, ListenOk (dgArrival d seg) o ∧
      match o with
      | .ignore => (s.segment now d l r seg).down = s.down ∧ (s.segment now d l r seg).up = s.up
      | .reply rs => (s.segment now d l r seg).down =
          s.down ++ [sendOf l.address r.address rs rc.tcb.diffserv (some rc.tcb.ttl)]
      | .opens => ∃ rc' : Record, s.segment now d l r seg =
          s.apply now h rc' (Tcb.Step.keep (Tcb.listenSyn s.cfg.conn now rc'.tcb l r seg)) := by
  unfold Host.segment
  simp only [hc, hl]
  have e : (dgArrival d seg).segment = seg := rfl
  by_cases hd : discardsSyn (dgArrival d seg) = true
  · refine ⟨.ignore, Or.inl hd, ?_⟩
    simp [hd, Host.setSlot]
  by_cases hr : seg.header.flags.rst = true
  · refine ⟨.ignore, Or.inr (Or.inl (by rw [e]; exact hr)), ?_⟩
    simp [hr, Host.setSlot]
  by_cases ha : seg.header.flags.ack = true
  · refine ⟨.reply (Tcb.resetFor seg.header.dstPort seg.header.srcPort seg),
      ⟨Bool.eq_false_iff.mpr hd, by rw [e]; exact Bool.eq_false_iff.mpr hr, by rw [e]; exact ha,
        by rw [e]; exact resetFor_rstForm seg⟩, ?_⟩
    simp only [Bool.eq_false_iff.mpr hd, Bool.eq_false_iff.mpr hr, ha, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
  by_cases hs : seg.header.flags.syn = true
  · refine ⟨.opens, ⟨Bool.eq_false_iff.mpr hd, by rw [e]; exact Bool.eq_false_iff.mpr hr,
      by rw [e]; exact Bool.eq_false_iff.mpr ha, by rw [e]; exact hs⟩, ?_⟩
    simp only [Bool.eq_false_iff.mpr hd, Bool.eq_false_iff.mpr hr, Bool.eq_false_iff.mpr ha, hs,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  · refine ⟨.ignore, Or.inr (Or.inr ⟨by rw [e]; exact Bool.eq_false_iff.mpr hr,
      by rw [e]; exact Bool.eq_false_iff.mpr ha, by rw [e]; exact Bool.eq_false_iff.mpr hs⟩), ?_⟩
    simp [Bool.eq_false_iff.mpr hd, Bool.eq_false_iff.mpr hr, Bool.eq_false_iff.mpr ha,
      Bool.eq_false_iff.mpr hs, Host.setSlot]

/-- A segment with ACK set and acknowledgment number 1. -/
def ackOne : Segment :=
  { header := { srcPort := 1, dstPort := 2, seq := 0, ack := 1, dataOffset := 5, reserved := 0,
                flags := Tcb.flags true false false false false, window := 0, checksum := 0,
                urgent := 0 }
    options := []
    data := [] }

/-- The rule can fail: a reset that always takes sequence number zero is not
the reset §3.5.2 prescribes for a segment with ACK set. -/
theorem wrongReset_fails :
    ¬ ∀ s : Segment, RstFormOk s
      (let r := Tcb.resetFor s.header.dstPort s.header.srcPort s
       { r with header := { r.header with seq := 0 } }) := by
  intro h
  have := h ackOne
  revert this
  decide

#print axioms resetFor_rstForm
#print axioms closed_ok
#print axioms listen_ok
#print axioms wrongReset_fails

end TcpModel
