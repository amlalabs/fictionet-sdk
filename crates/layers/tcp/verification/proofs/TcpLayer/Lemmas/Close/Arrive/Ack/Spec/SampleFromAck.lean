import RttProofs
import FictionetLayerTcp
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Congestion.HyStartConstants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Flight.SentOnce

/-! # The RTT sample of an ACK

`ackRttSample` is the sample an ACK gives: this end's own clock when it knows a
segment sent once that the ACK covers (`ownSentAt`: the one Karn's algorithm
times, else one the packet table shows), else the echoed timestamp (RFC 6298
section 3, RFC 7323 section 4.1). `sample_from_ack_observation_spec` says that
`arrive.Conn.sample_from_ack` always answers, and observes exactly that sample.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveAckSpec

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The packet table of the row answers whether an ACK from `una` to `ack` covers a segment that
went once. -/
abbrev TableAnswers (c : conn.Conn B E) (una ack : U64) : Prop :=
  ∃ sentAt, flight.Flight.sent_once eR eM c.flight una ack (TcpEffect.sendingFinAt c.send.fin) = ok sentAt

variable {eR eM} in
/-- A well-formed table answers. -/
theorem TableAnswers.of_wf {lwE : PoolProofs.Lawful eR eM} {c : conn.Conn B E}
    (wf : TcpLayerTopInv.RowFlightWf lwE c) (limit : c.send.max.val ≤ seq.LIMIT.val) (una ack : U64) :
    TableAnswers eR eM c una ack :=
  let ⟨sentAt, run, _⟩ := TcpLayerFlight.sent_once_rfc wf limit una ack _
  ⟨sentAt, run⟩

/-- When the packet table shows that a segment an ACK from `una` to `ack` covers went, once. -/
def tableSentAt (c : conn.Conn B E) (una ack : U64) : Option U64 :=
  match (flight.Flight.sent_once eR eM c.flight una ack (TcpEffect.sendingFinAt c.send.fin)).match with
  | .ok sentAt => if sentAt = flight.RESENT then none else some sentAt
  | _ => none

/-- When the segment this end's own clock measures with an ACK from `una` to `ack` went: the one
Karn's algorithm times if the ACK covers it; else, past what the last measurement covered, one
the packet table shows. None while the clock reads before then. -/
def ownSentAt (c : conn.Conn B E) (una ack : U64) : Option U64 :=
  (if c.karn.active = true ∧ c.karn.seq.val ≤ ack.val then some c.karn.sent_at
    else if ack.val ≤ c.karn.measured.val then none
    else tableSentAt eR eM c una ack).filter fun sentAt => sentAt.val ≤ c.now.val

/-- A time this end's own clock measures from is not after now. -/
theorem ownSentAt_le {c : conn.Conn B E} {una ack sentAt : U64}
    (own : ownSentAt eR eM c una ack = some sentAt) : sentAt.val ≤ c.now.val :=
  of_decide_eq_true (Option.filter_eq_some_iff.mp own).2

/-- Where the table shows no segment sent once, this end's own clock measures only the segment
Karn's algorithm times. -/
theorem ownSentAt_of_resent {c : conn.Conn B E} {una ack : U64}
    (once : flight.Flight.sent_once eR eM c.flight una ack (TcpEffect.sendingFinAt c.send.fin) =
      ok flight.RESENT) :
    ownSentAt eR eM c una ack =
      if c.karn.active = true ∧ c.karn.seq.val ≤ ack.val ∧ c.karn.sent_at.val ≤ c.now.val then
        some c.karn.sent_at
      else none := by
  have silent : tableSentAt eR eM c una ack = none := by
    unfold tableSentAt
    rw [once, Result.match.ok]
    exact ite_eq_left rfl
  unfold ownSentAt
  rw [silent, ite_self]
  by_cases covered : c.karn.active = true ∧ c.karn.seq.val ≤ ack.val
  · simp [Option.filter_some, covered]
  · rw [ite_eq_right covered, ite_eq_right fun all => covered ⟨all.1, all.2.1⟩]
    rfl

/-- The native estimator's input: this end's own clock, else the echoed timestamp. -/
def ackRttSample (c : conn.Conn B E) (stamps : Option (U32 × U32)) (una ack : U64)
    (tv : U32) : Option fictionet_core.rtt.TcpSample :=
  match ownSentAt eR eM c una ack with
  | some sentAt => some (TcpEffect.sentSample c sentAt)
  | none =>
    match c.agreed.stamps, stamps with
    | .On, some (_, echo) =>
      let delta := core.num.U32.wrapping_sub tv echo
      if delta.val < 2147483648 then
        some { sent_at := 0#u64,
               acknowledged_at := core.convert.num.FromU64U32.from delta,
               retransmitted := false, timestamp_disambiguated := true }
      else none
    | _, _ => none

theorem ackRttSample_of_own {c : conn.Conn B E} {stamps : Option (U32 × U32)} {una ack sentAt : U64}
    {tv : U32} (own : ownSentAt eR eM c una ack = some sentAt) :
    ackRttSample eR eM c stamps una ack tv = some (TcpEffect.sentSample c sentAt) := by
  unfold ackRttSample
  rw [own]

/-- An ACK that covers the segment Karn's algorithm times gives its sample. -/
theorem ackRttSample_of_karn {c : conn.Conn B E} {stamps : Option (U32 × U32)} {una ack : U64}
    {tv : U32} (active : c.karn.active = true) (covered : c.karn.seq.val ≤ ack.val)
    (past : c.karn.sent_at.val ≤ c.now.val) :
    ackRttSample eR eM c stamps una ack tv = some (TcpEffect.sentSample c c.karn.sent_at) := by
  refine ackRttSample_of_own eR eM ?_
  unfold ownSentAt
  rw [ite_eq_left ⟨active, covered⟩]
  exact Option.filter_some_pos (decide_eq_true past)

/-- Two rows on which an ACK gives the same sample: the clock, Karn's record, the agreement, the
packet table and the FIN's place are the same, and so is the timestamp offset. -/
structure SameSampleInputs (d c : conn.Conn B E) : Prop where
  now : d.now = c.now
  karn : d.karn = c.karn
  agreed : d.agreed = c.agreed
  offset : d.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset
  flight : d.flight = c.flight
  fin : d.send.fin = c.send.fin

variable {eR eM} in
theorem SameSampleInputs.ackRttSample {d c : conn.Conn B E} (same : SameSampleInputs d c)
    (stamps : Option (U32 × U32)) (una ack : U64) (tv : U32) :
    ackRttSample eR eM d stamps una ack tv = ackRttSample eR eM c stamps una ack tv := by
  unfold TcpLayerTopCloseArriveAckSpec.ackRttSample ownSentAt tableSentAt TcpEffect.sentSample
  rw [same.now, same.karn, same.agreed, same.flight, same.fin]

theorem SameSampleInputs.tx_tsval {d c : conn.Conn B E} (same : SameSampleInputs d c) :
    conn.Conn.tx_tsval iR iM eR eM d = conn.Conn.tx_tsval iR iM eR eM c := by
  simp only [conn.Conn.tx_tsval_eq]
  rw [same.now, same.offset]

/-- An ACK's native RTT update, or the unchanged estimator when there is no sample, while the
clock reads less than the last instant (`seq.FAR`). -/
def AckRttObservation (c : conn.Conn B E) (stamps : Option (U32 × U32)) (una ack : U64)
    (rtt' : fictionet_core.rtt.Tcp) (valid : (RttProofs.config c.incarnation.rtt_config).Valid) : Prop :=
  c.now.val < seq.FAR.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
    match ackRttSample eR eM c stamps una ack tv with
    | none => rtt' = c.incarnation.rtt
    | some observed =>
      RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, valid⟩
        (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample observed)

/-- This end's own clock: the sample of `ownSentAt`, or `NO_RTT` and the estimator as it was. -/
theorem sample_own_clock_total (c : conn.Conn B E) (una ack : U64)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (table : TableAnswers eR eM c una ack) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool) (k e : U64),
      arrive.Conn.sample_own_clock iR iM eR eM c una ack =
        ok (e, { c with
          incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
          incarnation.karn := { c.karn with active := kact, measured := k } }) ∧
      (RttProofs.tcp rtt').Bounded ∧
      (kact = true ↔ c.karn.active = true ∧ ack.val < c.karn.seq.val) ∧
      match ownSentAt eR eM c una ack with
      | none => rtt' = c.incarnation.rtt ∧ e = congestion.NO_RTT
      | some sentAt =>
        RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
          (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample (TcpEffect.sentSample c sentAt)) ∧
        e.val = c.now.val - sentAt.val := by
  have filtered (sentAt : U64) {rtt' : fictionet_core.rtt.Tcp} {e : U64}
      (before : c.now.val < sentAt.val → rtt' = c.incarnation.rtt ∧ e = congestion.NO_RTT)
      (after : sentAt.val ≤ c.now.val →
        RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
          (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample (TcpEffect.sentSample c sentAt)) ∧
        e.val = c.now.val - sentAt.val) :
      match (some sentAt).filter fun sentAt => sentAt.val ≤ c.now.val with
      | none => rtt' = c.incarnation.rtt ∧ e = congestion.NO_RTT
      | some sentAt =>
        RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
          (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample (TcpEffect.sentSample c sentAt)) ∧
        e.val = c.now.val - sentAt.val := by
    by_cases past : sentAt.val ≤ c.now.val
    · simpa only [Option.filter, past, decide_true, ↓reduceIte] using after past
    · simpa only [Option.filter, past, decide_false, Bool.false_eq_true, ↓reduceIte] using
        before (Nat.lt_of_not_le past)
  unfold ownSentAt
  by_cases covered : c.karn.active = true ∧ c.karn.seq.val ≤ ack.val
  · obtain ⟨rtt', m, k, e, run, bounded, before, after⟩ :=
      sample_sent_total_spec iR iM eR eM (TcpEffect.unkarned c) c.karn.sent_at hvalid hbound
    refine ⟨rtt', m, false, k, e, (TcpEffect.sample_own_clock_effect iR iM eR eM c _ una ack e).mpr
      (.timed covered.1 covered.2 ((TcpEffect.sample_karn_effect iR iM eR eM c _ e).mpr
        ((TcpEffect.sample_sent_effect iR iM eR eM _ _ _ e).mp run))), bounded, ?_, ?_⟩
    · exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Nat.not_lt_of_le covered.2 h.2).elim⟩
    · rw [ite_eq_left covered]
      exact filtered c.karn.sent_at before after
  · have skip : TcpEffect.KarnSkips c ack := by
      by_cases active : c.karn.active = true
      · exact .inr (Nat.lt_of_not_le fun le => covered ⟨active, le⟩)
      · exact .inl (Bool.eq_false_iff.mpr active)
    have kept : c.karn.active = true ↔ c.karn.active = true ∧ ack.val < c.karn.seq.val :=
      ⟨fun active => ⟨active, Nat.lt_of_not_le fun le => covered ⟨active, le⟩⟩, fun h => h.1⟩
    rw [ite_eq_right covered]
    by_cases old : ack.val ≤ c.karn.measured.val
    · rw [ite_eq_left old]
      exact ⟨_, _, _, _, _, (TcpEffect.sample_own_clock_effect iR iM eR eM c c una ack _).mpr
        (.passed skip old), hbound, kept, rfl, rfl⟩
    · rw [ite_eq_right old]
      obtain ⟨sentAt, once⟩ := table
      unfold tableSentAt
      simp only [once, Result.match.ok]
      by_cases resent : sentAt = flight.RESENT
      · rw [ite_eq_left resent]
        exact ⟨_, _, _, _, _, (TcpEffect.sample_own_clock_effect iR iM eR eM c c una ack _).mpr
          (.resent skip old (resent ▸ once)), hbound, kept, rfl, rfl⟩
      · obtain ⟨rtt', m, k, e, run, bounded, before, after⟩ :=
          sample_sent_total_spec iR iM eR eM c sentAt hvalid hbound
        rw [ite_eq_right resent]
        exact ⟨rtt', m, _, k, e, (TcpEffect.sample_own_clock_effect iR iM eR eM c _ una ack e).mpr
          (.fresh skip old once resent run), bounded, kept, filtered sentAt before after⟩

/-- HyStart++ counting the sample `e` on the rounded row: `hyAcked` with the sample taken
when there is one. -/
private theorem sampled_rounded (c : conn.Conn B E) (ack : U64) (pass : Bool) (e : U64)
    (t : fictionet_core.rtt.Tcp) (m : Option U64) (k : conn.KarnRtt) :
    TcpEffect.sampled { c with
        incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k,
        incarnation.congestion := (TcpEffect.rounded c ack pass).incarnation.congestion } pass e =
      { c with
        incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k,
        incarnation.congestion := TcpEffect.hyAcked c.incarnation.congestion ack c.incarnation.send.max pass
          (if e != congestion.NO_RTT then some e else none) } := by
  unfold TcpEffect.sampled TcpEffect.hyAcked TcpEffect.rounded
  cases pass <;> by_cases taken : (e != congestion.NO_RTT) = true <;>
    simp only [taken, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `sample_from_ack` always answers. It changes the estimator, the least sample, Karn's record
and the congestion state (`hyAcked`); Karn's timer stays on exactly when it was on and the ACK
does not reach its segment; and the estimator observes `ackRttSample`. -/
theorem sample_from_ack_observation_spec (c : conn.Conn B E)
    (stamps : Option (U32 × U32)) (una ack : U64)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hiss : c.incarnation.send.iss.val + 1 ≤ U64.max)
    (table : TableAnswers eR eM c una ack) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool) (k : U64) (pass : Bool)
      (r : Option U64),
      arrive.Conn.sample_from_ack iR iM eR eM c stamps una ack =
        ok { c with
          incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
          incarnation.karn := { c.karn with active := kact, measured := k },
          incarnation.congestion := TcpEffect.hyAcked c.incarnation.congestion ack c.incarnation.send.max pass r } ∧
      (∀ i, c.incarnation.send.iss + 1#u64 = ok i → pass = decide (ack > i)) ∧
      (RttProofs.tcp rtt').Bounded ∧
      (kact = true ↔ c.karn.active = true ∧ ack.val < c.karn.seq.val) ∧
      AckRttObservation iR iM eR eM c stamps una ack rtt' hvalid := by
  obtain ⟨i, first, -⟩ := ok_of_spec (UScalar.add_spec (x := c.incarnation.send.iss) (y := 1#u64)
    (by simpa using hiss))
  have passOf : ∀ i', c.incarnation.send.iss + 1#u64 = ok i' → decide (ack > i) = decide (ack > i') := by
    intro i' second
    obtain rfl := Result.ok_injective (first.symm.trans second)
    rfl
  obtain ⟨rtt', m, kact, k, e, own, bounded, kept, observed⟩ :=
    sample_own_clock_total iR iM eR eM (TcpEffect.rounded c ack (decide (ack > i))) una ack hvalid hbound table
  change match ownSentAt eR eM c una ack with
    | none => rtt' = c.incarnation.rtt ∧ e = congestion.NO_RTT
    | some sentAt => _ ∧ e.val = c.now.val - sentAt.val at observed
  by_cases echoed : e = congestion.NO_RTT ∧ c.agreed.stamps = .On ∧ stamps.isSome
  · obtain ⟨rfl, on, carried⟩ := echoed
    obtain ⟨⟨value, echo⟩, rfl⟩ := Option.isSome_iff_exists.mp carried
    obtain ⟨rtt'', m', k', e', run, bounded', echoSample⟩ :=
      sample_total_spec iR iM eR eM { TcpEffect.rounded c ack (decide (ack > i)) with
        incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
        incarnation.karn := { c.karn with active := kact, measured := k } } echo hvalid bounded
    refine ⟨rtt'', m', kact, k', _, _, ((TcpEffect.sample_from_ack_effect iR iM eR eM c _ _ una ack).mpr
      (.echoed first own on rfl run)).trans (congrArg ok (sampled_rounded c ack _ e' rtt'' m' _)),
      passOf, bounded', kept, fun clock tv now => ?_⟩
    have none : ownSentAt eR eM c una ack = none := by
      cases own : ownSentAt eR eM c una ack with
      | none => rfl
      | some sentAt =>
        rw [own] at observed
        have full : congestion.NO_RTT.val = c.now.val - sentAt.val := observed.2
        have same : congestion.NO_RTT.val = seq.FAR.val := by
          rw [congestion.NO_RTT_eq, seq.FAR_eq]
        omega
    rw [none] at observed
    obtain ⟨rejected, accepted⟩ := echoSample tv now
    unfold ackRttSample
    simp only [none, on]
    split <;> rename_i chosen
    · split at chosen
      · cases chosen
      · rename_i old
        exact (rejected (by omega)).trans observed.1
    · split at chosen
      · rename_i young
        cases chosen
        rw [accepted young]
        exact congrArg (fun t => RttSpec.FiniteTcp.observe _ (RttProofs.tcp t) _) observed.1
      · cases chosen
  · have done : e ≠ congestion.NO_RTT ∨ c.agreed.stamps = .Off ∨ stamps = none := by
      cases on : c.agreed.stamps <;> cases stamps <;> simp_all
    refine ⟨rtt', m, kact, k, _, _, ((TcpEffect.sample_from_ack_effect iR iM eR eM c _ stamps una ack).mpr
      (.own first own done)).trans (congrArg ok (sampled_rounded c ack _ e rtt' m _)),
      passOf, bounded, kept, fun _ tv _ => ?_⟩
    unfold ackRttSample
    cases own : ownSentAt eR eM c una ack with
    | some sentAt => rw [own] at observed; exact observed.1
    | none =>
      rw [own] at observed
      rcases done.resolve_left (fun h => h observed.2) with off | bare
      · simp only [off]; exact observed.1
      · subst bare
        cases c.agreed.stamps <;> exact observed.1

#print axioms sample_from_ack_observation_spec

end TcpLayerTopCloseArriveAckSpec
