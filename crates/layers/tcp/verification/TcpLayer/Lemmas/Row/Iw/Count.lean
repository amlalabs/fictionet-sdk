import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard

/-! # The initial window's segment count on the row (`IwCount`)

RFC 5681 section 3.1: "IW = 4 * SMSS bytes and MUST NOT be more than 4 segments" (3 above an
SMSS of 1095, 2 above 2190), and one segment after a lost SYN or SYN,ACK. The native planner
(`sendable_counted`, output.rs) holds new text once `iw_sent` reaches its count while
`COLD_IW` is set, SND.UNA = ISS + 1 and fast recovery is not on; `sent_cold` counts every
segment of new text sent while `COLD_IW` is set.

The row clause `cwndBnd_new`'s count conjunct needs at an emit of new text: while no ACK of
new data has come since ESTABLISHED, no recovery was entered, and either no CLOSE was
called or new text is still queued past SND.MAX (`close` clears the bit when none is unsent,
and no text is queued after it), outside TIME-WAIT (which sends no text), the bit is set, SND.UNA = ISS + 1, the spec's count of new-text sends is
at most `iw_sent` (Limited Transmit sends included on both sides, RFC 3042 section 2), and a
lost SYN or SYN,ACK (`synLost`) shows on the row as the native one-segment test (cwnd at most
one SMSS outside a timeout's recovery).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowIwCount

/-- `row'.state ≠ .TimeWait → row.state ≠ .TimeWait` at a step, from the equations in context. -/
macro "iw_ntw" : tactic =>
  `(tactic| first
    | exact id
    | assumption
    | (intro f; subst_vars; exact f)
    | (intro f; simp only [*, conn.Conn.state] at f ⊢; exact f)
    | (intro f; rw [‹(_ : conn.Conn _ _) = _›] at f; exact f))

/-- The sends of new stream text since ESTABLISHED, Limited Transmit sends included. -/
def iwSends (a : Agreed) (tr : List (Entry Msg)) : Nat :=
  ((prefixes tr).filter fun q => match q.2 with
    | .sent t _ => established a (proj q.1) && streamSend a (proj q.1) t.seg &&
        decide (0 < newOctets a (proj q.1) t.seg)
    | _ => false).length

/-- The row clause. -/
def IwCount {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait → established inc.agreed inc.proto = true →
    firstDataAcked inc.agreed inc.proto = false →
    recoveryEntered inc.agreed (entries inc.log) = false →
    (row.send.fin = .None ∨ row.send.max.val < textStart row + row.send_buffer.len.val) →
    (row.cold_mask.val &&& conn.COLD_IW.val) ≠ 0 ∧
    row.send.una.val = row.send.iss.val + 1 ∧
    iwSends inc.agreed (entries inc.log) ≤ row.send_cold.iw_sent.val ∧
    (synLost inc.proto = true →
      row.congestion.cwnd.val ≤ row.congestion.mss.val ∧ row.congestion.recovery ≠ .Timeout)

/-! ## The log side -/

theorem iwSends_snoc (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg) :
    iwSends a (tr ++ [e]) = iwSends a tr + (match e with
      | .sent t _ => if (established a (proj tr) && streamSend a (proj tr) t.seg &&
          decide (0 < newOctets a (proj tr) t.seg)) = true then 1 else 0
      | _ => 0) := by
  unfold iwSends
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.filter_append, List.length_append]
  cases e <;> simp; split <;> simp_all

/-- An entry that is no send keeps the count. -/
theorem iwSends_snoc_not_sent (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (h : ∀ t m, e ≠ .sent t m) : iwSends a (tr ++ [e]) = iwSends a tr := by
  rw [iwSends_snoc]
  cases e with
  | sent t m => exact absurd rfl (h t m)
  | _ => rfl

theorem iwSends_append_not_sent (a : Agreed) (tr es : List (Entry Msg))
    (h : ∀ e ∈ es, ∀ t m, e ≠ .sent t m) : iwSends a (tr ++ es) = iwSends a tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => h x (List.mem_cons_of_mem e hx)),
      iwSends_snoc_not_sent a tr e (h e List.mem_cons_self)]

/-- An ACK of new data since ESTABLISHED stays seen. -/
theorem firstDataAcked_append (a : Agreed) (p q : List Event) (h : firstDataAcked a p = true) :
    firstDataAcked a (p ++ q) = true := by
  unfold firstDataAcked at h ⊢
  rw [List.any_eq_true] at h ⊢
  obtain ⟨pe, hm, hv⟩ := h
  exact ⟨pe, TcpProtoSpec.SendStream.withPrefix_append_mem hm, hv⟩

/-- An advancing ACK on an established connection ends initial-window accounting. -/
theorem firstDataAcked_snoc_ack (a : Agreed) (p : List Event) (rx : Rx)
    (live : established a p = true) (advances : acksNew a p rx = true) :
    firstDataAcked a (p ++ [.received rx]) = true := by
  unfold firstDataAcked
  rw [TcpProtoSpec.Progress.withPrefix_append, List.any_append]
  simp [live, advances]

/-- An established row with an open loss episode has already entered recovery. -/
theorem recoveryEntered_of_episode (a : Agreed) (tr : List (Entry Msg))
    (live : established a (proj tr) = true) (episode : (lossEpisode a tr).1.isSome = true) :
    recoveryEntered a tr = true := by
  cases tr using List.reverseRecOn with
  | nil => cases (show false = true from episode)
  | append_singleton tr entry =>
    unfold recoveryEntered
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.any_append]
    simp [live, episode]

/-! ## Frames -/

theorem IwCount.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : IwCount row inc := fun f => absurd f h

/-- Before ESTABLISHED. -/
theorem IwCount.of_not_est {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : established inc.agreed inc.proto = false) : IwCount row inc :=
  fun _ _ e => absurd e (by rw [h]; simp)

/-- After CLOSE with no new text queued past SND.MAX. -/
theorem IwCount.of_fin {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.fin ≠ .None) (t : textStart row + row.send_buffer.len.val ≤ row.send.max.val) :
    IwCount row inc :=
  fun _ _ _ _ _ q => q.elim (fun q => absurd q h) (fun q => absurd q (Nat.not_lt.mpr t))

/-- TIME-WAIT. -/
theorem IwCount.of_tw {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state = .TimeWait) : IwCount row inc := fun _ t => absurd h t

/-- The log side of the frame: the premises at the new step give the old ones, and the count
and the lost SYN do not grow. -/
def IwLogKept (inc inc' : Inc Msg) : Prop :=
  established inc'.agreed inc'.proto = true →
    firstDataAcked inc'.agreed inc'.proto = false →
    recoveryEntered inc'.agreed (entries inc'.log) = false →
    established inc.agreed inc.proto = true ∧ firstDataAcked inc.agreed inc.proto = false ∧
    recoveryEntered inc.agreed (entries inc.log) = false ∧
    iwSends inc'.agreed (entries inc'.log) ≤ iwSends inc.agreed (entries inc.log) ∧
    (synLost inc'.proto = true → synLost inc.proto = true)

theorem IwLogKept.rfl (inc : Inc Msg) : IwLogKept inc inc :=
  fun e d r => ⟨e, d, r, Nat.le_refl _, id⟩

/-- The frame with the queued-text premise carried back instead of SND.MAX, FIN and the send
buffer kept (a SEND that queues text, a send that moves SND.MAX). -/
theorem IwCount.of_pre {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : IwCount row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (pre : (row'.send.fin = .None ∨ row'.send.max.val < textStart row' + row'.send_buffer.len.val) →
      (row.send.fin = .None ∨ row.send.max.val < textStart row + row.send_buffer.len.val))
    (bit : (row.cold_mask.val &&& conn.COLD_IW.val) ≠ 0 → (row'.cold_mask.val &&& conn.COLD_IW.val) ≠ 0)
    (iw : row.send_cold.iw_sent.val ≤ row'.send_cold.iw_sent.val)
    (lost : row.congestion.cwnd.val ≤ row.congestion.mss.val → row.congestion.recovery ≠ .Timeout →
      row'.congestion.cwnd.val ≤ row'.congestion.mss.val ∧ row'.congestion.recovery ≠ .Timeout)
    (log : IwLogKept inc inc')
    (ntw : row'.state ≠ .TimeWait → row.state ≠ .TimeWait := by iw_ntw) :
    IwCount row' inc' := by
  intro f t e d r q
  obtain ⟨e0, d0, r0, c0, s0⟩ := log e d r
  obtain ⟨m1, u1, i1, l1⟩ := h (four f) (ntw t) e0 d0 r0 (pre q)
  refine ⟨bit m1, by rw [una, iss]; exact u1, by omega, fun hs => ?_⟩
  obtain ⟨a, b⟩ := l1 (s0 hs)
  exact lost a b

/-- **The frame.** The row fields the clause reads kept, the log kept. -/
theorem IwCount.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : IwCount row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max) (fin : row'.send.fin = row.send.fin)
    (len : row'.send_buffer.len = row.send_buffer.len)
    (bit : (row'.cold_mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val))
    (iw : row'.send_cold.iw_sent = row.send_cold.iw_sent)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd) (mss : row'.congestion.mss = row.congestion.mss)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (log : IwLogKept inc inc')
    (ntw : row'.state ≠ .TimeWait → row.state ≠ .TimeWait := by iw_ntw) :
    IwCount row' inc' := by
  intro f t e d r q
  obtain ⟨e0, d0, r0, c0, s0⟩ := log e d r
  have q0 : row.send.fin = .None ∨ row.send.max.val < textStart row + row.send_buffer.len.val := by
    unfold textStart at q ⊢; rw [fin, smax, una, iss, len] at q; exact q
  obtain ⟨m1, u1, i1, l1⟩ := h (four f) (ntw t) e0 d0 r0 q0
  refine ⟨by rw [bit]; exact m1, by rw [una, iss]; exact u1, by rw [iw]; omega, fun hs => ?_⟩
  rw [cwnd, mss, recovery]; exact l1 (s0 hs)

/-- The frame for the same row. -/
theorem IwCount.of_log {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : IwCount row inc) (log : IwLogKept inc inc') : IwCount row inc' :=
  h.of_same id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl log

/-! ## The Limited Transmit credit (`LtCredit`)

A Limited Transmit credit only while the spec allows a Limited Transmit send: one or two
duplicate ACKs, no fast recovery, and on a SACK connection new SACK information on the last
duplicate ACK against the blocks held since the last timeout (RFC 3042 section 2, RFC 5681
section 3.2 step 1, RFC 6675 section 2; native `duplicate`, with `ingest_sack_blocks` counting
a block new only on a hole at or past the scoreboard's dropped edge). -/

/-- The row clause. -/
def LtCredit {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait → established inc.agreed inc.proto = true →
    row.send_cold.limited_credit ≠ 0#u8 →
    limitedTransmitAllowed inc.agreed (entries inc.log) = true

theorem newSackInfo_snoc_received (a : Agreed) (tr : List (Entry Msg)) (rx : Rx) (m : RecvMore) :
    newSackInfo a (tr ++ [.received rx m]) =
      if isDuplicateAck a (proj tr) rx then
        rx.seg.sackValues.flatten.any (fun block =>
          !(sackedBlocksSinceRto a tr).any (fun held => SackBlock.within block held))
      else newSackInfo a tr := by
  unfold newSackInfo
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.filter_append]
  by_cases duplicate : isDuplicateAck a (proj tr) rx = true
  · simp [dupAckEntry, duplicate]
  · simp [dupAckEntry, duplicate]

theorem LtCredit.of_zero {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send_cold.limited_credit = 0#u8) : LtCredit row inc :=
  fun _ _ _ c => absurd h c

/-- TIME-WAIT. -/
theorem LtCredit.of_tw {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state = .TimeWait) : LtCredit row inc := fun _ t => absurd h t

/-- Before ESTABLISHED. -/
theorem LtCredit.of_not_est {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : established inc.agreed inc.proto = false) : LtCredit row inc :=
  fun _ _ e => absurd e (by rw [h]; simp)

/-- The log side of the frame: a Limited Transmit send the old log allowed is still allowed,
while established. -/
def LtLogKept (inc inc' : Inc Msg) : Prop :=
  established inc'.agreed inc'.proto = true →
    established inc.agreed inc.proto = true ∧
    (limitedTransmitAllowed inc.agreed (entries inc.log) = true →
      limitedTransmitAllowed inc'.agreed (entries inc'.log) = true)

theorem LtLogKept.rfl (inc : Inc Msg) : LtLogKept inc inc := fun e => ⟨e, id⟩

/-- The frame: the credit kept, the log's verdict kept. -/
theorem LtCredit.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : LtCredit row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (log : LtLogKept inc inc')
    (ntw : row'.state ≠ .TimeWait → row.state ≠ .TimeWait := by iw_ntw) :
    LtCredit row' inc' := by
  intro f t e c
  obtain ⟨e0, l0⟩ := log e
  exact l0 (h (four f) (ntw t) e0 (by rw [← credit]; exact c))

theorem LtCredit.of_log {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : LtCredit row inc) (log : LtLogKept inc inc') : LtCredit row inc' :=
  h.of_same id rfl log

end TcpLayerTopRowIwCount
