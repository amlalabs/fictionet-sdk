import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.InvalidAckPaced

/-! # The receiver's decision on an open row (`TcpLayerTopDataGeneralRx`)

For a segment arriving on a row in a synchronized state other than
TIME-WAIT, the decision `RxDecision` the layer made, built from the row as the
Rust reads it: RCV.NXT and RCV.WND (`rxRcvNxt`, `rxRcvWnd`), the acceptability
verdict of Table 6 (`rxInWin`), the TSval PAWS uses (`rxTsVal`), the
invalidation of TS.Recent after the 24-day idle limit (`rxInv`, RFC 7323
section 5.5), and the PAWS verdict (`rxVerd`: RFC 7323 section 3.2's silent
drop of a segment missing its TSopt, section 5.3's R1, then the window).

`openRx` is the `Rx` with those fields, the action and the fields the
processing decides (CE taken, out-of-order positions, RTT sample).

Pure lemmas against `rfc/tcp`:

* `tsState_snoc_received`: the timestamp state after a received segment is
  `rxEffect`'s second component;
* `rxEffect_open_verdict`: `rxEffect`'s verdict is `rxVerd`'s for a segment
  that is not missing its TSopt;
* `tsState_snoc_open_stay`: a segment that is not processed leaves TS.Recent,
  Last.ACK.sent and the last-record time as the row has them, and a TS.Recent
  that becomes invalid is past the idle limit;
* `pawsTsInput_open`, `invalidateOk_open`, `rcvNxtOk_open`,
  `inWindowOk_open`: the matching `RecvOk` parts.

The facts about the agreement that settles at the handshake (`tsOkNow` is
the row's Timestamps flag) and the row's timestamp fields (`ts_sync`) are
hypotheses here; `RowMatchesInc` and the endpoint trace give them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralRx

variable {B E : Type}

/-- RCV.NXT on the wire. -/
def rxRcvNxt (c : conn.Conn B E) : UInt32 := UInt32.ofNat c.recv.next.val

/-- RCV.WND in octets. -/
def rxRcvWnd (c : conn.Conn B E) : Nat := c.recv.edge.val - c.recv.next.val

/-- The acceptability test against RCV.NXT and RCV.WND with window-overlap
and right-edge empty-segment handling enabled. -/
def rxInWin (c : conn.Conn B E) (s : Segment) : Bool :=
  acceptableWith true true (rxRcvNxt c) (rxRcvWnd c) s

/-- Timestamps are on for the row. -/
def rxTsOn (c : conn.Conn B E) : Bool :=
  match c.agreed.stamps with | .On => true | .Off => false

/-- The TSval PAWS uses: the segment's first TSopt when Timestamps are on. -/
def rxTsVal (c : conn.Conn B E) (s : Segment) : Option UInt32 :=
  if rxTsOn c then (s.tsValues.map (·.1)).head? else none

/-- TS.Recent was recorded more than the idle limit ago (RFC 7323 section 5.5). -/
def rxIdle (c : conn.Conn B E) : Bool :=
  decide (tsIdleLimitMs < c.now.val - c.recv_cold.ts_recent_at.val)

/-- TS.Recent is taken as invalid before PAWS runs: Timestamps on, a TSopt on
a non-<RST> segment, and TS.Recent older than the idle limit. -/
def rxInv (c : conn.Conn B E) (s : Segment) : Bool :=
  rxTsOn c && !s.header.flags.rst && !s.tsValues.isEmpty && rxIdle c

/-- PAWS R1 rejects: a non-<RST> segment whose TSval is before a valid
TS.Recent. -/
def rxPawsRej (c : conn.Conn B E) (s : Segment) : Bool :=
  rxTsOn c && !s.header.flags.rst &&
    (match (s.tsValues.map (·.1)).head? with
     | some v => lt32 v (UInt32.ofNat c.ts_recent.val) && !rxIdle c
     | none => false)

/-- The PAWS and window verdict. -/
def rxVerd (c : conn.Conn B E) (s : Segment) : PawsVerdict :=
  if rxPawsRej c s then .rejectSendAck
  else if rxInWin c s then .accept
  else .outsideWindow

/-- `rxVerd` never yields `.dropMissingTs`. -/
theorem rxVerd_ne_dropMissingTs (c : conn.Conn B E) (s : Segment) :
    rxVerd c s ≠ .dropMissingTs := by
  unfold rxVerd; split <;> [decide; split <;> decide]

/-- An accepted segment lies in the receive window (`rxVerd`, RFC 9293 section 3.10.7.4). -/
theorem rxInWin_of_accept {c : conn.Conn B E} {seg : Segment}
    (hverd : rxVerd c seg = .accept) : rxInWin c seg = true := by
  have hrej : rxPawsRej c seg = false := by
    cases h0 : rxPawsRej c seg
    · rfl
    · simp [rxVerd, h0] at hverd
  cases h0 : rxInWin c seg
  · simp [rxVerd, hrej, h0] at hverd
  · rfl

/-- A segment let through by the zero-window allowance (`rxVerd = .outsideWindow`) lies outside
the receive window. -/
theorem rxInWin_of_outside {c : conn.Conn B E} {seg : Segment}
    (hverd : rxVerd c seg = .outsideWindow) : rxInWin c seg = false := by
  have hrej : rxPawsRej c seg = false := by
    cases h0 : rxPawsRej c seg
    · rfl
    · simp [rxVerd, h0] at hverd
  cases h0 : rxInWin c seg
  · rfl
  · simp [rxVerd, hrej, h0] at hverd

/-- The verdicts that reach the ACK and text stages of an open row: acceptable, or outside the
window with RFC 9293 section 3.10.7.4's zero-window allowance ("If the RCV.WND is zero, no
segments will be acceptable, but special allowance should be made to accept valid ACKs, URGs,
and RSTs"), as `ActionOk` forces it on `.outsideWindow`. Outside the window the run ignores
the CE mark (RFC 3168 section 6.1.5; `TcpEffect.arrive_open_general_with_ce_unaccepted`), so the run is taken with `ce = false`. -/
abbrev AcceptOrZeroWindow (c : conn.Conn B E) (seg : Segment) (ce : Bool) : Prop :=
  rxVerd c seg = .accept ∨
    (rxVerd c seg = .outsideWindow ∧ ce = false ∧ rxRcvWnd c = 0 ∧
      ((seg.header.seq = rxRcvNxt c ∧ (seg.header.flags.ack = true ∨ seg.header.flags.urg = true)) ∨
       (seg.header.seq = rxRcvNxt c + 1 ∧ seg.header.flags.ack = true)))

/-- The verdict of an accepted segment or one of the zero-window allowance. -/
theorem acceptOrZeroWindow_verd {c : conn.Conn B E} {seg : Segment} {ce : Bool}
    (hverd : AcceptOrZeroWindow c seg ce) :
    rxVerd c seg = .accept ∨ rxVerd c seg = .outsideWindow := by
  rcases hverd with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- An accepted segment, or one of the zero-window allowance, passes PAWS. -/
theorem acceptOrZeroWindow_checks {c : conn.Conn B E} {seg : Segment} {ce : Bool}
    (hverd : AcceptOrZeroWindow c seg ce) :
    rxPawsRej c seg = false := by
  have hv : rxVerd c seg = .accept ∨ rxVerd c seg = .outsideWindow := by
    rcases hverd with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  cases h0 : rxPawsRej c seg
  · rfl
  · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv

/-- The TSecr kept for the stricter <RST> test: the first one an <RST> carries. -/
def rxRstEcho (s : Segment) : Option UInt32 :=
  if s.header.flags.rst then (s.tsValues.map (·.2)).head? else none

/-- The reply to a segment without text or FIN, processed under the zero-window
allowance, is withheld by the pacing (`TcpEffect.invalidAckWithinPace`). -/
def rxReplyPaced (c : conn.Conn B E) (s : Segment) (act : RxAction) : Bool :=
  act == .process && rxVerd c s == .outsideWindow && s.data.isEmpty && !s.header.flags.fin &&
    TcpEffect.invalidAckWithinPace c

/-- The decision on a segment arriving on open row `c` at `t`. -/
def openRx (c : conn.Conn B E) (t : Nat) (bytes : Bytes) (arv : Arrival)
    (act : RxAction) (ceHon : Bool) (queued : List UInt32) (samp : Option UInt32) : Rx :=
  { t := t, bytes := bytes, arrival := arv,
    d := { rcvNxt := rxRcvNxt c, rcvWnd := rxRcvWnd c, inWindow := rxInWin c arv.segment,
           tsVal := rxTsVal c arv.segment, invalidate := rxInv c arv.segment,
           verdict := rxVerd c arv.segment, action := act, ceHonored := ceHon,
           queued := queued, rttSampleTicks := samp, rstEcho := rxRstEcho arv.segment,
           throttled := rxReplyPaced c arv.segment act } }

/-- The receive event of a segment that is not processed records whether the
native challenge was withheld. -/
def openRxWithThrottle (c : conn.Conn B E) (t : Nat) (bytes : Bytes) (arv : Arrival)
    (act : RxAction) (ceHon : Bool) (queued : List UInt32) (samp : Option UInt32)
    (throttled : Bool) : Rx :=
  let rx := openRx c t bytes arv act ceHon queued samp
  { rx with d.throttled := throttled }

theorem openRxWithThrottle_false (c : conn.Conn B E) (t : Nat) (bytes : Bytes)
    (arv : Arrival) (act : RxAction) (ceHon : Bool) (queued : List UInt32) (samp : Option UInt32)
    (unprocessed : act ≠ .process) :
    openRxWithThrottle c t bytes arv act ceHon queued samp false =
      openRx c t bytes arv act ceHon queued samp := by
  cases act <;> first | exact absurd rfl unprocessed | rfl

/-- The timestamp facts of a row against the timestamp state of its log
(`RowMatchesInc.ts_sync`, on rows with Timestamps on). -/
def TsSync (c : conn.Conn B E) (tc : TsConn) : Prop :=
  tc.st.tsRecent = UInt32.ofNat c.ts_recent.val ∧
  tc.st.lastAckSent = UInt32.ofNat c.last_ack_sent.val ∧
  tc.lastRecordMs = c.recv_cold.ts_recent_at.val ∧
  (tc.st.tsRecentValid = false → tsIdleLimitMs < c.now.val - c.recv_cold.ts_recent_at.val)

theorem tsState_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    tsState a (p ++ [.received x]) = (rxEffect a (tsState a p) p x).2 := by
  unfold tsState
  rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.foldl_append]
  rfl

private theorem head_none_iff {α : Type} (l : List α) : l.head? = none ↔ l = [] := by
  cases l <;> simp

/-- `rxEffect` on an open row, Timestamps on: the timestamp state of the log
is `tc`, its update by `x`. -/
private theorem rxEffect_on (a : Agreed) (p : List Event) (x : Rx) (tc : TsConn)
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hts_now : tsOkNow a p = true) :
    rxEffect a (some tc) p x =
      let st1 := if x.d.invalidate then { tc.st with tsRecentValid := false } else tc.st
      let pr := paws st1 x.seg x.d.tsVal x.d.inWindow
      let record := x.d.action == .process && !x.seg.header.flags.syn && x.seg.header.flags.ack &&
        pawsRecords st1 x.seg x.d.tsVal x.d.inWindow
      (pr.1, some { st := if record then pr.2 else st1, lastSegmentMs := x.t,
                    lastRecordMs := if record then x.t else tc.lastRecordMs }) := by
  have hnone : (peerSyn p).isNone = false := by
    cases h : peerSyn p <;> simp_all
  unfold rxEffect
  rw [hnone, hts_now, hpaws]
  rfl

/-- The verdict `rxEffect` gives a segment on an open row is `rxVerd`'s. -/
theorem rxEffect_open_verdict (a : Agreed) (p : List Event) (c : conn.Conn B E) (x : Rx)
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hts_now : tsOkNow a p = rxTsOn c)
    (hts_some : rxTsOn c = true → (tsState a p).isSome = true)
    (hts_sync : rxTsOn c = true → ∀ tc, tsState a p = some tc → TsSync c tc)
    (hin : x.d.inWindow = rxInWin c x.seg) (htv : x.d.tsVal = rxTsVal c x.seg)
    (hinv : x.d.invalidate = rxInv c x.seg) :
    (rxEffect a (tsState a p) p x).1 = rxVerd c x.seg := by
  have hnone : (peerSyn p).isNone = false := by
    cases h : peerSyn p <;> simp_all
  unfold rxVerd
  cases hon : rxTsOn c with
  | false =>
    have hrej : rxPawsRej c x.seg = false := by simp [rxPawsRej, hon]
    rw [hrej]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hon] at hts_now
    unfold rxEffect
    rw [hnone]
    cases tsState a p <;> simp [hts_now, hin]
  | true =>
    obtain ⟨tc, htc⟩ : ∃ tc, tsState a p = some tc := by
      have h := hts_some hon
      cases h0 : tsState a p with
      | none => rw [h0] at h; cases h
      | some tc => exact ⟨tc, rfl⟩
    obtain ⟨hrec, -, -, hvalid⟩ := hts_sync hon tc htc
    rw [htc, rxEffect_on a p x tc hps hpaws (by rw [hts_now, hon])]
    dsimp only
    cases hrst : x.seg.header.flags.rst with
    | true =>
      have hrej : rxPawsRej c x.seg = false := by simp [rxPawsRej, hrst]
      rw [hrej]
      simp only [paws, hrst, ↓reduceIte, Bool.false_eq_true, hin]
    | false =>
      cases hl : x.seg.tsValues with
      | nil =>
        have htv' : x.d.tsVal = none := by rw [htv]; simp [rxTsVal, hon, hl]
        have hrej : rxPawsRej c x.seg = false := by simp [rxPawsRej, hon, hrst, hl]
        rw [hrej, htv']
        simp only [Bool.false_eq_true, ↓reduceIte, paws, hrst, hin]
      | cons q qs =>
        have hne : x.seg.tsValues ≠ [] := by rw [hl]; nofun
        have hcons : x.seg.tsValues.map (·.1) = q.1 :: qs.map (·.1) := by rw [hl]; rfl
        have htv' : x.d.tsVal = some q.1 := by rw [htv]; simp [rxTsVal, hon, hcons]
        have hinv' : x.d.invalidate = rxIdle c := by
          rw [hinv]; simp [rxInv, hon, hrst, hne]
        have hrej : rxPawsRej c x.seg = (lt32 q.1 (UInt32.ofNat c.ts_recent.val) && !rxIdle c) := by
          simp [rxPawsRej, hon, hrst, hcons]
        rw [hrej, htv', hinv']
        cases hidle : rxIdle c with
        | true =>
          simp only [↓reduceIte, paws, hrst, Bool.false_eq_true, Bool.false_and, Bool.not_true,
            Bool.and_false, hin]
          cases rxInWin c x.seg <;> simp
          split <;> rfl
        | false =>
          have hval : tc.st.tsRecentValid = true := by
            cases hv : tc.st.tsRecentValid
            · have h1 := hvalid hv
              simp only [rxIdle, decide_eq_false_iff_not] at hidle
              exact absurd h1 hidle
            · rfl
          simp only [Bool.false_eq_true, ↓reduceIte, paws, hrst, hval, Bool.true_and, hrec,
            Bool.not_false, Bool.and_true, hin]
          cases lt32 q.1 (UInt32.ofNat c.ts_recent.val) <;> cases rxInWin c x.seg <;> simp
          split <;> rfl

/-- A segment that is not processed leaves the row's timestamp facts true of
the new timestamp state (the row's clock `c'.now` past the arrival time and
the row's timestamp fields unchanged). -/
theorem tsState_snoc_open_stay (a : Agreed) (p : List Event) (c c' : conn.Conn B E) (x : Rx)
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hts_now : tsOkNow a p = rxTsOn c)
    (hts_some : rxTsOn c = true → (tsState a p).isSome = true)
    (hts_sync : rxTsOn c = true → ∀ tc, tsState a p = some tc → TsSync c tc)
    (hinv : x.d.invalidate = rxInv c x.seg)
    (hact : x.d.action ≠ .process)
    (hrec : c'.ts_recent = c.ts_recent) (hlas : c'.last_ack_sent = c.last_ack_sent)
    (hat : c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at)
    (hnow : c.now.val ≤ c'.now.val) :
    rxTsOn c = true → ∀ tc, tsState a (p ++ [.received x]) = some tc → TsSync c' tc := by
  intro hon tc' htc'
  rw [tsState_snoc_received] at htc'
  have hon' : tsOkNow a p = true := by rw [hts_now, hon]
  cases htc : tsState a p with
  | none => have h := hts_some hon; rw [htc] at h; cases h
  | some tc =>
    obtain ⟨hr, hl, hlr, hv⟩ := hts_sync hon tc htc
    rw [htc, rxEffect_on a p x tc hps hpaws hon'] at htc'
    have hact' : (x.d.action == .process) = false := by simpa using hact
    simp only [hact', Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at htc'
    subst htc'
    refine ⟨?_, ?_, ?_, ?_⟩
    · split <;> simp [hr, hrec]
    · split <;> simp [hl, hlas]
    · simp [hlr, hat]
    · intro hfalse
      dsimp only at hfalse
      split at hfalse
      · rename_i hi
        rw [hinv] at hi
        simp only [rxInv, rxIdle, Bool.and_eq_true, decide_eq_true_eq] at hi
        rw [hat]; omega
      · have := hv hfalse; rw [hat]; omega

end TcpLayerTopDataGeneralRx
