import FictionetLayerTcp
import Library
import ReceiveBufferProofs
import TcpLayer.Effect.Flight.FinNeedsRepair
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.Effect.Icmp.SentUnacknowledged

/-! # `Conn::icmp_error_with_quote`, the one place proofs read it

`icmp_error_with_quote` takes an ICMP or `ICMPv6` error about one of the
connection's segments, quoting its sequence number. A Source Quench is
discarded (RFC 6633 section 3), and so is an error quoting a sequence number
this end has not sent or has seen acknowledged (outside SND.UNA up to
SND.MAX, RFC 5927 section 4.1): the row is left as it was. A fragmentation
needed or Packet Too Big hands the reported MTU to `path_mtu`, whose row it
answers. A hard or soft error is recorded (`icmpDisposition`): a hard error
aborts an opening connection (SYN-SENT or SYN-RECEIVED, RFC 9293 section
3.9.2.2); otherwise it is kept as the soft error, and with reports on it is
reported.

`icmp_error_with_quote_effect` states a run as `IcmpErrorWithQuoteRun`. It is
the only proof that unfolds `icmp.Conn.icmp_error_with_quote`. Read a run with
`cases (icmp_error_with_quote_effect …).mp h with | quench … | outside … | tooBig … | tooBigRetry … | ordinary … => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a hard or soft error `said` does to the row: it aborts an opening
connection on a hard error and otherwise keeps `msg` as the soft error; the row
is marked changed, and with reports on the error is reported. -/
def icmpDisposition (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (said : icmp.Reading) : icmp.Effect × conn.Conn B E :=
  let abort := match said, row.incarnation.state with
    | .Hard, .SynSent | .Hard, .SynReceived => true
    | _, _ => false
  let reports :=
    match row.settings.reports with
    | .On =>
      { row.reports with
        icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
        pending := true }
    | .Off => row.reports
  (if abort then .Abort else .Kept,
   { row with
     changed := true
     reports := reports
     incarnation.soft_error := if abort then row.incarnation.soft_error else some msg })

private abbrev icmpFinOutstanding (row : conn.Conn B E) : Bool :=
  match row.incarnation.send.fin with
  | .None | .Queued => false
  | .Sent at_ => decide (row.incarnation.send.una ≤ at_)

/-- FIN can be selected only while it is outstanding and its last packet
exceeds the reduced TCP limit. -/
abbrev icmpRetryFin (row : conn.Conn B E) : Bool :=
  icmpFinOutstanding row &&
    decide (core.num.U64.saturating_sub row.flight.fin_packet_len
      (UScalar.cast .U64 fictionet_proto_tcp.segment.FIXED_LEN) >
      row.incarnation.send_cold.path_mss)

theorem icmp_retry_fin_facts (row : conn.Conn B E) (eligible : icmpRetryFin row = true) :
    ∃ at_, row.incarnation.send.fin = .Sent at_ ∧ row.incarnation.send.una ≤ at_ ∧
      row.incarnation.send_cold.path_mss.val +
        (UScalar.cast .U64 fictionet_proto_tcp.segment.FIXED_LEN).val < row.flight.fin_packet_len.val := by
  obtain ⟨pending, oversized⟩ := (Bool.and_eq_true _ _).mp eligible
  have larger := of_decide_eq_true oversized
  have length := Library.u64_saturating_sub_val row.flight.fin_packet_len
    (UScalar.cast .U64 fictionet_proto_tcp.segment.FIXED_LEN)
  change row.incarnation.send_cold.path_mss.val <
    (core.num.U64.saturating_sub row.flight.fin_packet_len
      (UScalar.cast .U64 fictionet_proto_tcp.segment.FIXED_LEN)).val at larger
  cases fin : row.incarnation.send.fin with
  | None => simp [icmpFinOutstanding, fin] at pending
  | Queued => simp [icmpFinOutstanding, fin] at pending
  | Sent at_ =>
    simp only [icmpFinOutstanding, fin, decide_eq_true_eq] at pending
    exact ⟨at_, rfl, pending, by omega⟩

theorem icmp_retry_fin_has_history (row : conn.Conn B E) (eligible : icmpRetryFin row = true) :
    row.flight.fin_packet_len ≠ 0#u64 := by
  obtain ⟨at_, fin, outstanding, oversized⟩ := icmp_retry_fin_facts row eligible
  intro zero
  rw [zero] at oversized
  exact (Nat.not_lt_zero _ oversized).elim

/-- A retry the reported MTU arms once R1 is reached: the resend is one more
transmission, so negative advice is owed before it (RFC 9293 section 3.8.3 (b)). -/
abbrev icmpRetryAdvises (row : conn.Conn B E) (f : flight.Flight E) : Bool :=
  f.retry_end != 0#u64 && decide (row.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS)

/-- The row once a reported MTU has set the flight retry to `f`. -/
abbrev icmpRetryRow (row : conn.Conn B E) (f : flight.Flight E) : conn.Conn B E :=
  { row with
    owes := true
    flight := f
    incarnation.retrans.negative_advice_owed :=
      icmpRetryAdvises row f || row.incarnation.retrans.negative_advice_owed }

/-- The answer once a reported MTU has set the flight retry to `f`. -/
def icmpRetryEffect (row : conn.Conn B E) (f : flight.Flight E) : icmp.Effect :=
  if icmpRetryAdvises row f then .Advise else .Kept

theorem icmpRetryEffect_ne_abort {row : conn.Conn B E} {f : flight.Flight E} :
    icmpRetryEffect row f ≠ .Abort := by
  unfold icmpRetryEffect
  split <;> nofun

/-- What a run of `icmp_error_with_quote` answered. -/
inductive IcmpErrorWithQuoteRun (self : conn.Conn B E)
    (message : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (quotedSeq : U32)
    (total ihl : U16) : icmp.Effect × conn.Conn B E → Prop
  /-- A Source Quench: discarded. -/
  | quench (reading : icmp.reading message v6 = ok .Quench) :
      IcmpErrorWithQuoteRun self message v6 quotedSeq total ihl (.Kept, self)
  /-- The quoted sequence number is not in flight: discarded. -/
  | outside {said : icmp.Reading} {pos : U64} (reading : icmp.reading message v6 = ok said)
      (notQuench : said ≠ .Quench)
      (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
      (outside : pos < self.incarnation.send.una ∨ self.incarnation.send.max ≤ pos) :
      IcmpErrorWithQuoteRun self message v6 quotedSeq total ihl (.Kept, self)
  /-- A reported MTU for a segment in flight that does not arm a flight retry. -/
  | tooBig {mtu : U32} {pos : U64} {reduced : conn.Conn B E}
      (reading : icmp.reading message v6 = ok (.TooBig mtu))
      (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
      (inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max)
      (pathMtu : icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = ok reduced)
      (noRetry : ¬ (reduced.incarnation.agreed.send_mss < self.incarnation.agreed.send_mss ∧
        reduced.incarnation.send.iss < reduced.incarnation.send.una)) :
      IcmpErrorWithQuoteRun self message v6 quotedSeq total ihl (.Kept, reduced)
  /-- A reported MTU that lowers `send_mss` after SYN is acked: arms flight retry and sets `owes`. -/
  | tooBigRetry {mtu : U32} {pos : U64} {reduced : conn.Conn B E} {f : flight.Flight E}
      (reading : icmp.reading message v6 = ok (.TooBig mtu))
      (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
      (inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max)
      (pathMtu : icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = ok reduced)
      (lowered : reduced.incarnation.agreed.send_mss < self.incarnation.agreed.send_mss)
      (synced : reduced.incarnation.send.iss < reduced.incarnation.send.una)
      (beginRetry : flight.Flight.begin_retry eR eM reduced.flight
        reduced.incarnation.send.una reduced.incarnation.send.max
        reduced.incarnation.agreed.send_mss (icmpRetryFin reduced) = ok f) :
      IcmpErrorWithQuoteRun self message v6 quotedSeq total ihl
        (icmpRetryEffect reduced f, icmpRetryRow reduced f)
  /-- A hard or soft error for a segment in flight: recorded. -/
  | ordinary {said : icmp.Reading} {pos : U64} (reading : icmp.reading message v6 = ok said)
      (ordinary : said = .Hard ∨ said = .Soft)
      (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
      (inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max) :
      IcmpErrorWithQuoteRun self message v6 quotedSeq total ihl (icmpDisposition self message v6 said)

/-- A path-MTU limit is `path_mtu` itself. -/
theorem limit_segment_path_mtu (self : conn.Conn B E) (mtu : U32) (total ihl : U16) :
    icmp.Conn.limit_segment iR iM eR eM self (.PathMtu mtu) total ihl =
      icmp.Conn.path_mtu iR iM eR eM self mtu total ihl := rfl

private theorem quench_eq (self : conn.Conn B E)
    (message : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (quotedSeq : U32)
    (total ihl : U16) (reading : icmp.reading message v6 = ok .Quench) :
    icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq total ihl =
      ok (.Kept, self) := by
  unfold icmp.Conn.icmp_error_with_quote
  rw [reading, bind_ok]
  simp only [bind_ok, ↓reduceIte]

private theorem outside_eq (self : conn.Conn B E)
    (message : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (quotedSeq : U32)
    (total ihl : U16) {said : icmp.Reading} {pos : U64} (reading : icmp.reading message v6 = ok said)
    (notQuench : said ≠ .Quench)
    (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
    (outside : pos < self.incarnation.send.una ∨ self.incarnation.send.max ≤ pos) :
    icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq total ihl =
      ok (.Kept, self) := by
  have notIn : ((pos >= self.incarnation.send.una) && (pos < self.incarnation.send.max)) = false := by
    rcases outside with below | atOrAbove
    · have h1 : ¬ (pos ≥ self.incarnation.send.una) := not_le_of_gt below
      simp [h1]
    · have h2 : ¬ (pos < self.incarnation.send.max) := not_lt_of_ge atOrAbove
      simp [h2]
  unfold icmp.Conn.icmp_error_with_quote
  rw [reading, bind_ok]
  cases said
  case Quench => exact (notQuench rfl).elim
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, sent_unacknowledged_eq, position, notIn]

private theorem tooBig_eq (self : conn.Conn B E)
    (message : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (quotedSeq : U32)
    (total ihl : U16) {mtu : U32} {pos : U64} {reduced : conn.Conn B E}
    (reading : icmp.reading message v6 = ok (.TooBig mtu))
    (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
    (inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max)
    (pathMtu : icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = ok reduced)
    (noRetry : ¬ (reduced.incarnation.agreed.send_mss < self.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una)) :
    icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq total ihl =
      ok (.Kept, reduced) := by
  have isIn : ((pos >= self.incarnation.send.una) && (pos < self.incarnation.send.max)) = true := by
    obtain ⟨atOrAbove, belowMax⟩ := inFlight
    simp [atOrAbove, belowMax]
  have hcond :
      (decide (reduced.incarnation.agreed.send_mss < self.incarnation.agreed.send_mss) &&
        decide (reduced.incarnation.send.iss < reduced.incarnation.send.una)) = false := by
    cases hb : decide (reduced.incarnation.agreed.send_mss < self.incarnation.agreed.send_mss) &&
        decide (reduced.incarnation.send.iss < reduced.incarnation.send.una) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact absurd hb noRetry
  unfold icmp.Conn.icmp_error_with_quote
  simp only [reading, bind_ok, Bool.false_eq_true, ↓reduceIte, sent_unacknowledged_eq, position, isIn,
    limit_segment_path_mtu, pathMtu, hcond]

private theorem retry_armed (row : conn.Conn B E) (f : flight.Flight E) :
    (if icmpRetryAdvises row f then
        ok (.Advise, { row with owes := true, flight := f, incarnation.retrans.negative_advice_owed := true })
      else ok (.Kept, { row with owes := true, flight := f }) : Result (icmp.Effect × conn.Conn B E)) =
      ok (icmpRetryEffect row f, icmpRetryRow row f) := by
  unfold icmpRetryEffect icmpRetryRow
  cases icmpRetryAdvises row f <;> rfl

private theorem tooBigRetry_eq (self : conn.Conn B E)
    (message : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (quotedSeq : U32)
    (total ihl : U16) {mtu : U32} {pos : U64} {reduced : conn.Conn B E} {f : flight.Flight E}
    (reading : icmp.reading message v6 = ok (.TooBig mtu))
    (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
    (inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max)
    (pathMtu : icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = ok reduced)
    (lowered : reduced.incarnation.agreed.send_mss < self.incarnation.agreed.send_mss)
    (synced : reduced.incarnation.send.iss < reduced.incarnation.send.una)
    (beginRetry : flight.Flight.begin_retry eR eM reduced.flight
      reduced.incarnation.send.una reduced.incarnation.send.max
      reduced.incarnation.agreed.send_mss (icmpRetryFin reduced) = ok f) :
    icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq total ihl =
      ok (icmpRetryEffect reduced f, icmpRetryRow reduced f) := by
  have isIn : ((pos >= self.incarnation.send.una) && (pos < self.incarnation.send.max)) = true := by
    obtain ⟨atOrAbove, belowMax⟩ := inFlight
    simp [atOrAbove, belowMax]
  unfold icmp.Conn.icmp_error_with_quote
  simp only [reading, bind_ok, Bool.false_eq_true, ↓reduceIte, sent_unacknowledged_eq, position, isIn,
    limit_segment_path_mtu, pathMtu, lowered, synced, decide_true, Bool.and_self]
  cases fin : reduced.incarnation.send.fin with
  | None | Queued =>
    simp only [icmpRetryFin, icmpFinOutstanding, fin, Bool.false_and] at beginRetry
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, beginRetry, flight_has_retry_eq]
    rw [← fin]
    exact retry_armed reduced f
  | Sent at_ =>
    by_cases outstanding : reduced.incarnation.send.una ≤ at_
    · simp only [icmpRetryFin, icmpFinOutstanding, fin, outstanding, decide_true, Bool.true_and] at beginRetry
      simp only [outstanding, bind_ok, uncurry_apply_pair, ↓reduceIte, flight_fin_needs_repair_eq,
        beginRetry, flight_has_retry_eq]
      rw [← fin]
      exact retry_armed reduced f
    · simp only [icmpRetryFin, icmpFinOutstanding, fin, outstanding, decide_false, Bool.false_and] at beginRetry
      simp only [outstanding, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, beginRetry,
        flight_has_retry_eq]
      rw [← fin]
      exact retry_armed reduced f

private theorem ordinary_eq (self : conn.Conn B E)
    (message : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (quotedSeq : U32)
    (total ihl : U16) {said : icmp.Reading} {pos : U64} (reading : icmp.reading message v6 = ok said)
    (ordinary : said = .Hard ∨ said = .Soft)
    (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
    (inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max) :
    icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq total ihl =
      ok (icmpDisposition self message v6 said) := by
  have isIn : ((pos >= self.incarnation.send.una) && (pos < self.incarnation.send.max)) = true := by
    simp [inFlight.1, inFlight.2]
  unfold icmp.Conn.icmp_error_with_quote icmpDisposition
  rw [reading, bind_ok]
  rcases ordinary with rfl | rfl
  · cases hstate : self.incarnation.state <;> cases henabled : self.settings.reports <;>
      simp only [hstate, icmp.Conn.report_icmp, henabled, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        sent_unacknowledged_eq, position, isIn]
  · cases henabled : self.settings.reports <;>
      simp only [icmp.Conn.report_icmp, henabled, bind_ok, Bool.false_eq_true, ↓reduceIte,
        sent_unacknowledged_eq, position, isIn]

/-- `icmp_error_with_quote`, stated once: a run answers `res` exactly when
`IcmpErrorWithQuoteRun` says so. -/
theorem icmp_error_with_quote_effect (self : conn.Conn B E)
    (message : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (quotedSeq : U32)
    (total ihl : U16) (res : icmp.Effect × conn.Conn B E) :
    icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq total ihl = ok res ↔
      IcmpErrorWithQuoteRun iR iM eR eM self message v6 quotedSeq total ihl res := by
  constructor
  · intro h
    have run := h
    unfold icmp.Conn.icmp_error_with_quote at run
    obtain ⟨said, reading, run⟩ := ReceiveBufferProofs.bind_ok_inv run
    have answer : ∀ {x : icmp.Effect × conn.Conn B E},
        icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq total ihl = ok x →
        res = x := fun e => Result.ok_injective (h.symm.trans e)
    by_cases quench : said = .Quench
    · subst quench
      rw [answer (quench_eq iR iM eR eM self message v6 quotedSeq total ihl reading)]
      exact .quench reading
    · have outsideOf : ∀ pos : U64,
          ¬ (self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max) →
          pos < self.incarnation.send.una ∨ self.incarnation.send.max ≤ pos := by
        intro pos notIn
        by_cases below : pos < self.incarnation.send.una
        · exact Or.inl below
        · exact Or.inr (le_of_not_gt fun above => notIn ⟨le_of_not_gt below, above⟩)
      cases said with
      | Quench => exact (quench rfl).elim
      | TooBig mtu =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, sent_unacknowledged_eq] at run
        obtain ⟨b1, hb1, run⟩ := ReceiveBufferProofs.bind_ok_inv run
        obtain ⟨pos, position, hb1⟩ := ReceiveBufferProofs.bind_ok_inv hb1
        simp only [ok.injEq] at hb1
        by_cases inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max
        · have hb1T : b1 = true := by
            rw [← hb1]; simp [inFlight.1, inFlight.2]
          subst hb1T
          simp only [↓reduceIte] at run
          obtain ⟨reduced, pathMtu, run⟩ := ReceiveBufferProofs.bind_ok_inv run
          by_cases retry : reduced.incarnation.agreed.send_mss < self.incarnation.agreed.send_mss ∧
              reduced.incarnation.send.iss < reduced.incarnation.send.una
          · obtain ⟨lowered, synced⟩ := retry
            simp only [lowered, synced, decide_true, Bool.and_self, ↓reduceIte] at run
            have finish {retryFin : Bool} {f : flight.Flight E}
                (eligible : icmpRetryFin reduced = retryFin)
                (beginRetry : flight.Flight.begin_retry eR eM reduced.flight
                  reduced.incarnation.send.una reduced.incarnation.send.max
                  reduced.incarnation.agreed.send_mss retryFin = ok f) :
                IcmpErrorWithQuoteRun iR iM eR eM self message v6 quotedSeq total ihl res := by
              rw [← eligible] at beginRetry
              rw [answer (tooBigRetry_eq iR iM eR eM self message v6 quotedSeq total ihl reading
                position inFlight pathMtu lowered synced beginRetry)]
              exact .tooBigRetry reading position inFlight pathMtu lowered synced beginRetry
            cases fin : reduced.incarnation.send.fin with
            | None | Queued =>
              simp [fin, bind_ok, uncurry_apply_pair] at run
              obtain ⟨_, beginRetry, _⟩ := ReceiveBufferProofs.bind_ok_inv run
              exact finish (by simp [icmpRetryFin, icmpFinOutstanding, fin]) beginRetry
            | Sent at_ =>
              by_cases outstanding : reduced.incarnation.send.una ≤ at_
              · simp [fin, outstanding, bind_ok, uncurry_apply_pair, flight_fin_needs_repair_eq] at run
                obtain ⟨_, beginRetry, _⟩ := ReceiveBufferProofs.bind_ok_inv run
                exact finish (by simp [icmpRetryFin, icmpFinOutstanding, fin, outstanding]) beginRetry
              · simp [fin, outstanding, bind_ok, uncurry_apply_pair] at run
                obtain ⟨_, beginRetry, _⟩ := ReceiveBufferProofs.bind_ok_inv run
                exact finish (by simp [icmpRetryFin, icmpFinOutstanding, fin, outstanding]) beginRetry
          · rw [answer (tooBig_eq iR iM eR eM self message v6 quotedSeq total ihl reading
              position inFlight pathMtu retry)]
            exact .tooBig reading position inFlight pathMtu retry
        · rw [answer (outside_eq iR iM eR eM self message v6 quotedSeq total ihl reading
            (fun e => by cases e) position (outsideOf pos inFlight))]
          exact .outside reading (fun e => by cases e) position (outsideOf pos inFlight)
      | Hard =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, sent_unacknowledged_eq] at run
        obtain ⟨b1, hb1, _⟩ := ReceiveBufferProofs.bind_ok_inv run
        obtain ⟨pos, position, _⟩ := ReceiveBufferProofs.bind_ok_inv hb1
        by_cases inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max
        · rw [answer (ordinary_eq iR iM eR eM self message v6 quotedSeq total ihl reading
            (Or.inl rfl) position inFlight)]
          exact .ordinary reading (Or.inl rfl) position inFlight
        · rw [answer (outside_eq iR iM eR eM self message v6 quotedSeq total ihl reading
            (fun e => by cases e) position (outsideOf pos inFlight))]
          exact .outside reading (fun e => by cases e) position (outsideOf pos inFlight)
      | Soft =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, sent_unacknowledged_eq] at run
        obtain ⟨b1, hb1, _⟩ := ReceiveBufferProofs.bind_ok_inv run
        obtain ⟨pos, position, _⟩ := ReceiveBufferProofs.bind_ok_inv hb1
        by_cases inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max
        · rw [answer (ordinary_eq iR iM eR eM self message v6 quotedSeq total ihl reading
            (Or.inr rfl) position inFlight)]
          exact .ordinary reading (Or.inr rfl) position inFlight
        · rw [answer (outside_eq iR iM eR eM self message v6 quotedSeq total ihl reading
            (fun e => by cases e) position (outsideOf pos inFlight))]
          exact .outside reading (fun e => by cases e) position (outsideOf pos inFlight)
  · intro run
    cases run with
    | quench reading => exact quench_eq iR iM eR eM self message v6 quotedSeq total ihl reading
    | outside reading notQuench position outside =>
      exact outside_eq iR iM eR eM self message v6 quotedSeq total ihl reading notQuench position outside
    | tooBig reading position inFlight pathMtu noRetry =>
      exact tooBig_eq iR iM eR eM self message v6 quotedSeq total ihl reading position inFlight pathMtu noRetry
    | tooBigRetry reading position inFlight pathMtu lowered synced beginRetry =>
      exact tooBigRetry_eq iR iM eR eM self message v6 quotedSeq total ihl reading
        position inFlight pathMtu lowered synced beginRetry
    | ordinary reading ordinary position inFlight =>
      exact ordinary_eq iR iM eR eM self message v6 quotedSeq total ihl reading ordinary position inFlight

end TcpEffect
