import FictionetLayerTcp.Groups.output_Conn_probe_timeout
import TcpLayer.Effect.Output.ProbeAt
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Output.TimedOut

/-! # `Conn::probe_timeout`, the one place proofs read it

The persist timer ran out behind a closed window (RFC 9293 section 3.8.6.1). The timeout is counted
(`timeout_counted`), unless the retransmission timer counts for what the link put off. When that does not end the row, a probe is owed, an ACK waiting on its delay is
owed now, and the persist timer runs again (`probeOwed`).

`probe_timeout_eq` states the run, and is the only proof that unfolds `output.Conn.probe_timeout`;
`probe_timeout_effect` reads it on a row that probes, through the count's own run, and `probe_timeout_cases` names
the row it leaves. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerRetransmitTimeout (TimeoutCountedRun)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- When the persist timer that owes a probe at `now` runs out again. -/
def probeAgainAt (row : conn.Conn B E) (now : U64) : U64 :=
  core.num.U64.saturating_add now (rtoMs row)

/-- A probe is owed. One that goes next already stays next. -/
def probeAsked : conn.Probe → conn.Probe
  | .No => .Owed
  | owed => owed

theorem probeAsked_ne_no (owed : conn.Probe) : probeAsked owed ≠ .No := by
  cases owed <;> exact nofun

theorem probeAsked_next {owed : conn.Probe} : probeAsked owed = .Next ↔ owed = .Next := by
  cases owed <;> simp [probeAsked]

/-- The row with a probe owed at `now`. -/
def probeOwed (row : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { row with
    incarnation := { row.incarnation with
      ack_owed := row.incarnation.timers.ack != seq.FAR || row.incarnation.ack_owed
      timers := { row.incarnation.timers with
        ack := seq.FAR, persist := probeAgainAt row now }
      retrans := { row.incarnation.retrans with probe_owed := probeAsked row.incarnation.retrans.probe_owed } } }

/-- The effect lemma of `probe_timeout`, the only proof that unfolds it. -/
theorem probe_timeout_eq (row : conn.Conn B E) (now : U64) :
    output.Conn.probe_timeout iR iM eR eM row now = (do
      let (ended, counted) ←
        if probeCounts row then output.Conn.timeout_counted iR iM eR eM row now false else ok (false, row)
      ok (ended, if ended then counted else probeOwed counted now)) := by
  have same {handoff : conn.FirstHandoff} (at_ : row.incarnation.retrans.first_handoff = handoff) :
      { row with incarnation.retrans.first_handoff := handoff } = row := by
    subst at_; rfl
  unfold output.Conn.probe_timeout probeOwed probeAgainAt
  cases handoff : row.incarnation.retrans.first_handoff with
  | None =>
    simp only [probeCounts, handoff, bind_ok, uncurry_apply_pair, ↓reduceIte, same handoff]
    refine congrArg (Aeneas.Std.bind _) (funext fun ⟨ended, counted⟩ => ?_)
    cases ended
    · cases owed : counted.incarnation.retrans.probe_owed <;>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, rto_ms_eq, lift] <;>
        split <;> simp_all [probeAsked, rtoMs, UScalar.eq_equiv]
    · rfl
  | Deferred =>
    cases owed : row.incarnation.retrans.probe_owed <;>
      simp only [probeCounts, handoff, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, rto_ms_eq, lift] <;>
      split <;> simp_all [probeAsked, rtoMs, UScalar.eq_equiv]

/-- What the count of `probe_timeout` leaves on a row that probes: nothing while the link has put something off, and
else the run of `timeout_counted` on a row whose SYN is acknowledged. -/
inductive ProbeCounted (row : conn.Conn B E) (now : U64) : Bool → conn.Conn B E → Prop
  | put_off (put : row.incarnation.retrans.first_handoff = .Deferred) : ProbeCounted row now false row
  | counts {ended : Bool} {counted : conn.Conn B E} (none_ : row.incarnation.retrans.first_handoff = .None)
      (count : TimeoutCountedRun iR iM eR eM row now ended counted) : ProbeCounted row now ended counted

/-- `probe_timeout` on a row that probes. -/
theorem probe_timeout_effect {row : conn.Conn B E} (probes : probing row = true) (now : U64) (ended : Bool)
    (out : conn.Conn B E) :
    output.Conn.probe_timeout iR iM eR eM row now = ok (ended, out) ↔
      ∃ counted, ProbeCounted iR iM eR eM row now ended counted ∧
        out = if ended then counted else probeOwed counted now := by
  have acked : TcpLayerRetransmitTimeout.synUnacked row = false :=
    decide_eq_false fun same => by
      have past := (probing_iff.mp probes).2.2.1
      rw [same] at past
      exact Nat.lt_irrefl _ past
  have count_ (counted : conn.Conn B E) := TcpLayerRetransmitTimeout.timeout_counted_effect iR iM eR eM row now ended counted
  rw [acked] at count_
  rw [probe_timeout_eq]
  constructor
  · intro run
    obtain ⟨⟨_, counted⟩, count, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    refine ⟨counted, ?_, rfl⟩
    cases handoff : row.incarnation.retrans.first_handoff with
    | None =>
      simp only [probeCounts, handoff, ↓reduceIte] at count
      exact .counts handoff ((count_ _).mp count)
    | Deferred =>
      simp only [probeCounts, handoff, Bool.false_eq_true, ↓reduceIte] at count
      cases Library.ok_inj count
      exact .put_off handoff
  · rintro ⟨_, put | ⟨none_, count⟩, rfl⟩
    · simp only [probeCounts, put, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    · simp only [probeCounts, none_, ↓reduceIte, (count_ _).mpr count,
        bind_ok, uncurry_apply_pair]

/-- The timeout reads no persist timer, and leaves none that it found. -/
private theorem counted_persist {row counted : conn.Conn B E} {now persist : U64} {ended : Bool}
    (run : ProbeCounted iR iM eR eM { row with incarnation.timers.persist := persist } now ended counted) :
    ∃ counted', ProbeCounted iR iM eR eM row now ended counted' ∧
      (if ended then counted else probeOwed counted now) = if ended then counted' else probeOwed counted' now := by
  rcases run with put | ⟨none_, run⟩
  · exact ⟨_, .put_off put, rfl⟩
  cases run with
  | listen elapsed r2 received back listen =>
    obtain ⟨again⟩ := (TcpLayerPassiveBackToListen.passive_back_to_listen_effect ..).mp listen
    rw [listen_again_eq] at again
    exact ⟨_, .counts none_ (.listen elapsed r2 received back
      ((TcpLayerPassiveBackToListen.passive_back_to_listen_effect ..).mpr ⟨(listen_again_eq ..).trans again⟩)), rfl⟩
  | close elapsed r2 stays notBack send early sacked closed =>
    rw [close_row_eq] at closed
    exact ⟨counted, .counts none_
      (.close elapsed r2 stays notBack send early sacked ((close_row_eq ..).trans closed)), rfl⟩
  | goOn elapsed below => exact ⟨_, .counts none_ (.goOn elapsed below), rfl⟩

/-- The tick sets the persist timer to `probe_at` before the timeout, which does not change what that answers. -/
theorem probe_timeout_timed {row : conn.Conn B E} (probes : probing row = true) (now : U64) (ended : Bool)
    (out : conn.Conn B E) :
    output.Conn.probe_timeout iR iM eR eM (probeTimed row) now = ok (ended, out) ↔
      output.Conn.probe_timeout iR iM eR eM row now = ok (ended, out) := by
  rw [probe_timeout_effect iR iM eR eM probes, probe_timeout_effect iR iM eR eM (row := probeTimed row) probes]
  constructor
  · rintro ⟨_, run, rfl⟩
    exact counted_persist iR iM eR eM run
  · rintro ⟨_, run, rfl⟩
    exact counted_persist iR iM eR eM (row := probeTimed row) (persist := row.incarnation.timers.persist) run

/-- The two outcomes on a row that probes: R2 ends it, which takes a timeout that counts, or a probe is owed. -/
theorem probe_timeout_cases {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64} {ended : Bool} (probes : probing row = true)
    (run : output.Conn.probe_timeout iR iM eR eM row now = ok (ended, out)) :
    (ended = true ∧ row.incarnation.retrans.first_handoff = .None ∧ TimeoutCountedRun iR iM eR eM row now true out) ∨
    (ended = false ∧
      (row.incarnation.retrans.first_handoff = .None → ∃ elapsed,
        seq.sub0 now (TcpLayerRetransmitTimeout.since row) = ok elapsed ∧
          TcpLayerRetransmitTimeout.r2Due row elapsed = false) ∧
      out = probeOwed (timedOut row) now) := by
  obtain ⟨counted, put | ⟨none_, count⟩, rfl⟩ := (probe_timeout_effect iR iM eR eM probes now ended out).mp run
  · exact .inr ⟨rfl, (nomatch put.symm.trans ·), by rw [timedOut_put_off put]; rfl⟩
  · cases ended with
    | true => exact .inl ⟨rfl, none_, count⟩
    | false =>
      cases count with
      | goOn elapsed below => exact .inr ⟨rfl, fun _ => ⟨_, elapsed, below⟩, by rw [timedOut_counted none_]; rfl⟩

end TcpEffect
