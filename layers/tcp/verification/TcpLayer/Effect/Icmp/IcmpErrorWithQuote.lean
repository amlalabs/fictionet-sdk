import FictionetLayerTcp
import ReceiveBufferProofs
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
`cases (icmp_error_with_quote_effect …).mp h with | quench … | outside … | tooBig … | ordinary … => …`.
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
  /-- A reported MTU for a segment in flight: the row `path_mtu` answers. -/
  | tooBig {mtu : U32} {pos : U64} {reduced : conn.Conn B E}
      (reading : icmp.reading message v6 = ok (.TooBig mtu))
      (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
      (inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max)
      (pathMtu : icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = ok reduced) :
      IcmpErrorWithQuoteRun self message v6 quotedSeq total ihl (.Kept, reduced)
  /-- A hard or soft error for a segment in flight: recorded. -/
  | ordinary {said : icmp.Reading} {pos : U64} (reading : icmp.reading message v6 = ok said)
      (ordinary : said = .Hard ∨ said = .Soft)
      (position : seq.lift_seq self.incarnation.send.una quotedSeq = ok pos)
      (inFlight : self.incarnation.send.una ≤ pos ∧ pos < self.incarnation.send.max) :
      IcmpErrorWithQuoteRun self message v6 quotedSeq total ihl (icmpDisposition self message v6 said)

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
    (pathMtu : icmp.Conn.path_mtu iR iM eR eM self mtu total ihl = ok reduced) :
    icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq total ihl =
      ok (.Kept, reduced) := by
  have isIn : ((pos >= self.incarnation.send.una) && (pos < self.incarnation.send.max)) = true := by
    simp [inFlight.1, inFlight.2]
  unfold icmp.Conn.icmp_error_with_quote
  simp only [reading, bind_ok, Bool.false_eq_true, ↓reduceIte, sent_unacknowledged_eq, position,
    isIn, pathMtu]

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
      simp only [hstate, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        sent_unacknowledged_eq, position, isIn]
  · cases henabled : self.settings.reports <;>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, sent_unacknowledged_eq, position, isIn]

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
          obtain ⟨reduced, pathMtu, _⟩ := ReceiveBufferProofs.bind_ok_inv run
          rw [answer (tooBig_eq iR iM eR eM self message v6 quotedSeq total ihl reading position
            inFlight pathMtu)]
          exact .tooBig reading position inFlight pathMtu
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
    | tooBig reading position inFlight pathMtu =>
      exact tooBig_eq iR iM eR eM self message v6 quotedSeq total ihl reading position inFlight pathMtu
    | ordinary reading ordinary position inFlight =>
      exact ordinary_eq iR iM eR eM self message v6 quotedSeq total ihl reading ordinary position inFlight

end TcpEffect
