import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanPathRetry
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.Fits
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Sub0

/-! # What the planner answers after a timer ran out

The planner reads the timers, the probes, the keep-alives and an owed acknowledgment only for what goes when no text
and no FIN goes. So a segment with text or a FIN stays the same after a timer ran out, and a bare segment is replaced
by a bare one at most (`plan_quietly`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- A segment with no text, no SYN and no FIN. -/
def Bare (plan : output.Plan) : Prop := plan.text = 0#u64 ∧ plan.flags = arrive.ACK

/-- From `planned` to `next` no segment with text, a SYN or a FIN came or went, and what was sent still is. -/
inductive Quietly : output.Planned → output.Planned → Prop
  | same (plan : output.Plan) : Quietly (.Segment plan) (.Segment plan)
  | bare {planned : output.Planned} {plan : output.Plan} (was : ∀ old, planned = .Segment old → Bare old)
      (bare : Bare plan) : Quietly planned (.Segment plan)
  | none {planned next : output.Planned} (was : ∀ old, planned ≠ .Segment old) (is : ∀ plan, next ≠ .Segment plan) :
      Quietly planned next

variable {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row other : conn.Conn B E} {out : output.Planned}

/-- `other`'s timers do not change which text goes from `row`: the planner's marks are the same, the persist timer has
run out in both or the window is closed, and what goes without text is an acknowledgment or a keep-alive. -/
structure SameText (row other : conn.Conn B E) : Prop where
  flat : row.incarnation.send.next = row.incarnation.send.una
  started : 0 < row.incarnation.send.next.val
  synchronized : ¬ BeforeSync row.incarnation.state
  marks : other.incarnation.cold_mask &&& planNewColdMask = row.incarnation.cold_mask &&& planNewColdMask
  persist : seq.reached other.incarnation.timers.persist row.now = seq.reached row.incarnation.timers.persist row.now ∨
    row.incarnation.send.window = 0#u64
  answers : other.incarnation.ack_owed = true ∨ (row.incarnation.ack_owed = false ∧ other.incarnation.ack_owed = false ∧
    probing row = false ∧ (row.incarnation.keep_alive_owed = .Owed → other.incarnation.keep_alive_owed = .Owed))

/-- `run` answers `row` with `other`'s timers as it answers `row`, but for a bare segment. -/
abbrev QuietRun (run : conn.Conn B E → Result output.Planned) (row other : conn.Conn B E) (out : output.Planned) : Prop :=
  ∃ next, run (withTimersOf row other) = ok next ∧ Quietly out next

private theorem ack (same : SameText row other) (owed : other.incarnation.ack_owed = true) :
    output.Conn.plan_ack iR iM eR eM (withTimersOf row other) = ok (some (ackPlan row)) :=
  (plan_ack_effect ..).mpr (.owed owed same.synchronized)

private theorem no_ack (quiet : row.incarnation.ack_owed = false) : output.Conn.plan_ack iR iM eR eM row = ok none :=
  (plan_ack_effect ..).mpr (.quiet fun owed => by simp [quiet] at owed)

private theorem no_ask (none_ : askDue row = false) : output.Conn.plan_ask iR iM eR eM row = ok none := by
  rw [plan_ask_eq, ite_eq_right (by simp [none_])]

private theorem not_sent {waits : Bool} (plan : output.Plan) :
    (if waits then output.Planned.Held else output.Planned.Nothing) ≠ .Segment plan := by
  cases waits <;> nofun

private theorem ack_bare {old : output.Plan} (run : output.Conn.plan_ack iR iM eR eM row = ok (some old)) : Bare old := by
  obtain rfl := plan_ack_some _ _ _ _ run
  exact ⟨rfl, rfl⟩

private theorem ask_bare {old : output.Plan} (run : output.Conn.plan_ask iR iM eR eM row = ok (some old)) : Bare old :=
  (plan_ask_some _ _ _ _ run).2.2

/-- What goes once no text and no FIN goes: a segment that asks, an acknowledgment, or nothing. -/
private inductive RestRun (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (waits : Bool) : output.Planned → Prop
  | ask {plan : output.Plan} (ask : output.Conn.plan_ask iR iM eR eM row = ok (some plan)) :
    RestRun iR iM eR eM row waits (.Segment plan)
  | ack {plan : output.Plan} (no_ask : output.Conn.plan_ask iR iM eR eM row = ok none)
      (ack : output.Conn.plan_ack iR iM eR eM row = ok (some plan)) : RestRun iR iM eR eM row waits (.Segment plan)
  | none (no_ask : output.Conn.plan_ask iR iM eR eM row = ok none)
      (no_ack : output.Conn.plan_ack iR iM eR eM row = ok none) :
    RestRun iR iM eR eM row waits (if waits then .Held else .Nothing)

private theorem RestRun.bare {waits : Bool} (run : RestRun iR iM eR eM row waits out) (old : output.Plan)
    (is : out = .Segment old) : Bare old := by
  cases run with
  | ask ask => cases is; exact ask_bare ask
  | ack _ ack => cases is; exact ack_bare ack
  | none => exact absurd is (not_sent old)

private theorem RestRun.quietly (same : SameText row other) {waits : Bool} (run : RestRun iR iM eR eM row waits out) :
    ∃ next, RestRun iR iM eR eM (withTimersOf row other) waits next ∧ Quietly out next := by
  obtain ⟨below, minus, -⟩ := Library.sub_ok row.incarnation.send.next 1#u64 same.started
  have ask (due : askDue (withTimersOf row other) = true) : output.Conn.plan_ask iR iM eR eM (withTimersOf row other) =
      ok (some { seq := below, text := 0#u64, flags := arrive.ACK }) := by
    rw [plan_ask_eq, ite_eq_left due, show (withTimersOf row other).incarnation.send.next - 1#u64 = ok below from minus, bind_ok]
  rcases same.answers with owed | ⟨quiet, still, open_, kept⟩
  · cases due : askDue (withTimersOf row other) with
    | true => exact ⟨_, .ask (ask due), .bare run.bare ⟨rfl, rfl⟩⟩
    | false => exact ⟨_, .ack (no_ask due) (TcpEffect.ack same owed), .bare run.bare ⟨rfl, rfl⟩⟩
  have probes : probing (withTimersOf row other) = false := open_
  cases run with
  | ask ask' =>
    have due := plan_ask_due _ _ _ _ ask'
    rw [plan_ask_eq, ite_eq_left due, minus, bind_ok] at ask'
    obtain rfl := Option.some.inj (Library.ok_inj ask')
    refine ⟨_, .ask (ask ?_), .same _⟩
    have keeps := kept (keep_alive_owed_of_askDue due open_)
    simp_all [askDue]
  | ack _ ack => cases Library.ok_inj ((no_ack quiet).symm.trans ack)
  | none =>
    cases due : askDue (withTimersOf row other) with
    | true => exact ⟨_, .ask (ask due), .bare (fun _ is => absurd is (not_sent _)) ⟨rfl, rfl⟩⟩
    | false => exact ⟨_, .none (no_ask due) (no_ack still), .none not_sent not_sent⟩

/-- What goes when an acknowledgment is owed, and else nothing. -/
private theorem ack_quietly (same : SameText row other) {owed : Option output.Plan}
    (run : output.Conn.plan_ack iR iM eR eM row = ok owed) :
    (∃ plan, output.Conn.plan_ack iR iM eR eM (withTimersOf row other) = ok (some plan) ∧ Bare plan) ∨
      (owed = none ∧ output.Conn.plan_ack iR iM eR eM (withTimersOf row other) = ok none) := by
  rcases same.answers with owed | ⟨quiet, still, -⟩
  · exact .inl ⟨_, ack same owed, rfl, rfl⟩
  · exact .inr ⟨(Library.ok_inj ((no_ack quiet).symm.trans run)).symm, no_ack still⟩

private theorem mark (same : SameText row other) {bit : U8} (in_ : planNewColdMask &&& bit = bit) :
    other.incarnation.cold_mask &&& bit = row.incarnation.cold_mask &&& bit := by
  have assoc (m : U8) : m &&& bit = (m &&& planNewColdMask) &&& bit := by
    refine UScalar.eq_of_val_eq (congrArg BitVec.toNat (?_ : m.bv &&& bit.bv = (m.bv &&& planNewColdMask.bv) &&& bit.bv))
    rw [BitVec.and_assoc, show planNewColdMask.bv &&& bit.bv = bit.bv from congrArg UScalar.bv in_]
  rw [assoc, same.marks, ← assoc]

private theorem zero_min64 {a : U64} : seq.min64 0#u64 a = ok 0#u64 := by
  rw [min64_eq]
  exact congrArg ok (UScalar.eq_of_val_eq ((lesser_val ..).trans (Nat.zero_min _)))

private theorem add_zero_ok (a : U64) : a + 0#u64 = ok a := by
  obtain ⟨sum, run, value⟩ := Library.add_ok a 0#u64 (by scalar_tac)
  rw [run, UScalar.eq_of_val_eq (value.trans (Nat.add_zero _))]

/-- Nothing fits a closed window. -/
private theorem fits_shut {unsent mss : U64} (flat : row.incarnation.send.next = row.incarnation.send.una)
    (shut : row.incarnation.send.window = 0#u64) : output.Conn.fits iR iM eR eM row unsent mss = ok 0#u64 := by
  refine (fits_effect ..).mpr (.mk (window := 0#u64) (rightEdge := row.incarnation.send.una) (room := 0#u64)
    (minRoom := 0#u64) ?_ ?_ ?_ ?_ ?_)
  · rw [shut, zero_min64]
  · exact add_zero_ok _
  · rw [flat, sub0_eq]
    exact congrArg ok (UScalar.eq_of_val_eq ((Library.u64_saturating_sub_val ..).trans (Nat.sub_self _)))
  · exact zero_min64
  · exact zero_min64

private theorem no_persist (same : SameText row other) {unsent : U64} {reached : Bool}
    (clock : seq.reached row.incarnation.timers.persist row.now = ok reached)
    (stays : PlanNewTextNoPersist iR iM eR eM row unsent reached) :
    ∃ reached', seq.reached other.incarnation.timers.persist row.now = ok reached' ∧
      PlanNewTextNoPersist iR iM eR eM (withTimersOf row other) unsent reached' := by
  rcases same.persist with is | shut
  · exact ⟨reached, is.trans clock, stays⟩
  · exact ⟨_, TcpLayerTier1.seq_reached_eq .., .inr (fits_shut same.flat shut)⟩

theorem plan_new_text_quietly (same : SameText row other) {unsent text : U64}
    (run : output.Conn.plan_new_text iR iM eR eM row unsent text = ok out) :
    QuietRun (output.Conn.plan_new_text iR iM eR eM · unsent text) row other out := by
  have rest {fg reached : Bool} (fin : output.Conn.fin_goes iR iM eR eM row text unsent = ok fg)
      (none_ : (decide (text > 0#u64) || fg) = false)
      (clock : seq.reached row.incarnation.timers.persist row.now = ok reached)
      (stays : PlanNewTextNoPersist iR iM eR eM row unsent reached)
      (was : ∀ old, out = .Segment old → Bare old)
      (sends : ∀ old, out = .Segment old → row.incarnation.ack_owed = false →
        row.incarnation.keep_alive_owed = .Owed ∧ row.incarnation.send.max = row.incarnation.send.una) :
      QuietRun (output.Conn.plan_new_text iR iM eR eM · unsent text) row other out := by
    obtain ⟨_, clock, stays⟩ := no_persist (reached := reached) same clock stays
    rcases same.answers with owed | ⟨quiet, still, -, kept⟩
    · refine ⟨_, (plan_new_text_effect ..).mpr (.ack (fg := fg) fin none_ clock stays ?_ (ack same owed)), .bare was ⟨rfl, rfl⟩⟩
      simp [planNewTextKeepAliveGuard, owed]
    obtain ⟨below, minus, -⟩ := Library.sub_ok row.incarnation.send.next 1#u64 same.started
    cases guard : planNewTextKeepAliveGuard (withTimersOf row other) with
    | true =>
      exact ⟨_, (plan_new_text_effect ..).mpr (.keep_alive (fg := fg) fin none_ clock stays guard minus), .bare was ⟨rfl, rfl⟩⟩
    | false =>
      refine ⟨_, (plan_new_text_effect ..).mpr (.no_ack (fg := fg) fin none_ clock stays guard (no_ack still)), .none ?_ not_sent⟩
      rintro old is
      obtain ⟨owed, empty⟩ := sends old is quiet
      simp [planNewTextKeepAliveGuard, kept owed, empty, still] at guard
  cases (plan_new_text_effect ..).mp run with
  | segment fin sends => exact ⟨_, (plan_new_text_effect ..).mpr (.segment fin sends), .same _⟩
  | persist fin none_ clock due fits some_ =>
    rcases same.persist with is | shut
    · exact ⟨_, (plan_new_text_effect ..).mpr (.persist fin none_ (is.trans clock) due fits some_), .same _⟩
    · cases Library.ok_inj (fits.symm.trans (fits_shut same.flat shut))
      cases some_
  | keep_alive fin none_ clock stays guard =>
    refine rest fin none_ clock stays (by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩) fun _ _ _ => ?_
    cases owed : row.incarnation.keep_alive_owed <;> simp [planNewTextKeepAliveGuard, owed] at guard ⊢
    exact guard.1
  | ack fin none_ clock stays _ ack =>
    exact rest fin none_ clock stays (by rintro _ ⟨⟩; exact ack_bare ack) fun _ _ quiet => by
      cases Library.ok_inj ((no_ack quiet).symm.trans ack)
  | no_ack fin none_ clock stays =>
    exact rest fin none_ clock stays (fun _ is => absurd is (not_sent _)) fun _ is => absurd is (not_sent _)

theorem plan_ecn_hold_quietly (same : SameText row other) {unsent : U64}
    (run : output.Conn.plan_ecn_hold iR iM eR eM row unsent = ok out) :
    QuietRun (output.Conn.plan_ecn_hold iR iM eR eM · unsent) row other out := by
  have rest {out} {fg : Bool} (fin : output.Conn.fin_goes iR iM eR eM row 0#u64 unsent = ok fg)
      (none_ : (finAlreadySent row.incarnation.send.fin && fg) = false) (run : RestRun iR iM eR eM row (waitsWith row unsent) out) :
      ∃ next, PlanEcnHoldTail iR iM eR eM (withTimersOf row other) unsent next ∧ Quietly out next := by
    obtain ⟨_, run, quietly⟩ := run.quietly same
    cases run with
    | ask ask => exact ⟨_, .ask fin none_ ask, quietly⟩
    | ack no_ask ack => exact ⟨_, .ack fin none_ no_ask ack, quietly⟩
    | none no_ask no_ack => exact ⟨_, .no_ack fin none_ no_ask no_ack, quietly⟩
  have tail {out} (run : PlanEcnHoldTail iR iM eR eM row unsent out) :
      ∃ next, PlanEcnHoldTail iR iM eR eM (withTimersOf row other) unsent next ∧ Quietly out next := by
    cases run with
    | bare_fin fin sends => exact ⟨_, .bare_fin fin sends, .same _⟩
    | ask fin none_ ask => exact rest fin none_ (.ask ask)
    | ack fin none_ no_ask ack => exact rest fin none_ (.ack no_ask ack)
    | no_ack fin none_ no_ask no_ack => exact rest fin none_ (.none no_ask no_ack)
  cases (plan_ecn_hold_effect ..).mp run with
  | data mss room sent goes avail min1 min2 some_ fin =>
    exact ⟨_, (plan_ecn_hold_effect ..).mpr (.data mss room sent goes avail min1 min2 some_ fin), .same _⟩
  | zero_text mss room sent goes avail min1 min2 none_ rest =>
    obtain ⟨_, rest, quietly⟩ := tail rest
    exact ⟨_, (plan_ecn_hold_effect ..).mpr (.zero_text mss room sent goes avail min1 min2 none_ rest), quietly⟩
  | no_room mss room sent stays rest =>
    obtain ⟨_, rest, quietly⟩ := tail rest
    exact ⟨_, (plan_ecn_hold_effect ..).mpr (.no_room mss room sent stays rest), quietly⟩

theorem plan_new_tx_quietly (same : SameText row other) {unsent : U64} {counted : Bool}
    (run : output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok out) :
    QuietRun (output.Conn.plan_new_tx iR iM eR eM · unsent counted) row other out := by
  have texts {mss tsRoom text} (run : PlanNewTxText iR iM eR eM row unsent counted mss tsRoom text) :
      PlanNewTxText iR iM eR eM (withTimersOf row other) unsent counted mss tsRoom text := by
    cases run with
    | no_room none_ => exact .no_room none_
    | direct room sendable raw other => exact .direct room sendable raw other
    | sack_cwnd_full a b c d e f g h i => exact .sack_cwnd_full a b c d e f g h i
    | sack_capped a b c d e f g h i j => exact .sack_capped a b c d e f g h i j
  have tail {out mss tsRoom epHolds} (run : PlanNewTxTail iR iM eR eM row unsent mss tsRoom epHolds out) :
      ∃ next, PlanNewTxTail iR iM eR eM (withTimersOf row other) unsent mss tsRoom epHolds next ∧ Quietly out next := by
    have rest {reached} (clock : seq.reached row.incarnation.timers.persist row.now = ok reached)
        (stays : PlanNewTxNoPersist iR iM eR eM row unsent mss tsRoom epHolds reached)
        (run : RestRun iR iM eR eM row (waitsWith row unsent) out) :
        ∃ next, PlanNewTxTail iR iM eR eM (withTimersOf row other) unsent mss tsRoom epHolds next ∧ Quietly out next := by
      have clocked : ∃ reached', seq.reached other.incarnation.timers.persist row.now = ok reached' ∧
          PlanNewTxNoPersist iR iM eR eM (withTimersOf row other) unsent mss tsRoom epHolds reached' := by
        rcases same.persist with is | shut
        · refine ⟨_, is.trans clock, ?_⟩
          cases stays with
          | not_due guard => exact .not_due guard
          | nothing_fits guard fits min => exact .nothing_fits guard fits min
        · refine ⟨_, TcpLayerTier1.seq_reached_eq .., ?_⟩
          cases guard : planNewTxPersistGuard (withTimersOf row other) epHolds
              (decide (other.incarnation.timers.persist.val ≤ row.now.val ∧ other.incarnation.timers.persist.val < seq.FAR.val)) with
          | false => exact .not_due guard
          | true => exact .nothing_fits guard (fits_shut same.flat shut) zero_min64
      obtain ⟨_, clock, stays⟩ := clocked
      obtain ⟨_, run, quietly⟩ := run.quietly same
      cases run with
      | ask ask => exact ⟨_, .ask clock stays ask, quietly⟩
      | ack no_ask ack => exact ⟨_, .ack clock stays no_ask ack, quietly⟩
      | none no_ask no_ack => exact ⟨_, .no_ack clock stays no_ask no_ack, quietly⟩
    cases run with
    | persist_text clock due fits min some_ =>
      rcases same.persist with is | shut
      · exact ⟨_, .persist_text (is.trans clock) due fits min some_, .same _⟩
      · cases Library.ok_inj (fits.symm.trans (fits_shut same.flat shut))
        cases Library.ok_inj (min.symm.trans zero_min64)
        cases some_
    | ask clock stays ask => exact rest clock stays (.ask ask)
    | ack clock stays no_ask ack => exact rest clock stays (.ack no_ask ack)
    | no_ack clock stays no_ask no_ack => exact rest clock stays (.none no_ask no_ack)
  cases (plan_new_tx_effect ..).mp run with
  | ecn_hold hold run =>
    obtain ⟨_, run, quietly⟩ := plan_ecn_hold_quietly same run
    exact ⟨_, (plan_new_tx_effect ..).mpr (.ecn_hold hold run), quietly⟩
  | send a b c d e f text fin emit =>
    exact ⟨_, (plan_new_tx_effect ..).mpr (.send a b c d e f (texts text) fin emit), .same _⟩
  | zero_text a b c d e f text fin none_ rest =>
    obtain ⟨_, rest, quietly⟩ := tail rest
    exact ⟨_, (plan_new_tx_effect ..).mpr (.zero_text a b c d e f (texts text) fin none_ rest), quietly⟩
  | held_by_ep a b c d e f rest =>
    obtain ⟨_, rest, quietly⟩ := tail rest
    exact ⟨_, (plan_new_tx_effect ..).mpr (.held_by_ep a b c d e f rest), quietly⟩

theorem plan_new_initial_quietly (same : SameText row other) {unsent : U64}
    (run : output.Conn.plan_new_initial iR iM eR eM row unsent = ok out) :
    QuietRun (output.Conn.plan_new_initial iR iM eR eM · unsent) row other out := by
  have tx := mark same (bit := conn.COLD_TX) (by simp only [planNewColdMask_eq, conn.COLD_TX_eq]; decide)
  cases (plan_new_initial_effect ..).mp run with
  | cold_tx set run =>
    obtain ⟨_, run, quietly⟩ := plan_new_tx_quietly same run
    exact ⟨_, (plan_new_initial_effect ..).mpr (.cold_tx (tx ▸ set) run), quietly⟩
  | hot_pos clear some_ counted run =>
    obtain ⟨_, run, quietly⟩ := plan_new_text_quietly same run
    exact ⟨_, (plan_new_initial_effect ..).mpr (.hot_pos (tx ▸ clear) some_ counted run), quietly⟩
  | hot_zero clear none_ run =>
    obtain ⟨_, run, quietly⟩ := plan_new_text_quietly same run
    exact ⟨_, (plan_new_initial_effect ..).mpr (.hot_zero (tx ▸ clear) none_ run), quietly⟩

theorem plan_new_cold_quietly (same : SameText row other) {unsent : U64}
    (run : output.Conn.plan_new_cold iR iM eR eM row unsent = ok out) :
    QuietRun (output.Conn.plan_new_cold iR iM eR eM · unsent) row other out := by
  have iw := mark same (bit := conn.COLD_IW) (by simp only [planNewColdMask_eq, conn.COLD_IW_eq]; decide)
  cases (plan_new_cold_effect ..).mp run with
  | awaits_ack awaits owed =>
    obtain ⟨_, ack, bare⟩ | ⟨none_, -⟩ := ack_quietly same owed
    · exact ⟨_, (plan_new_cold_effect ..).mpr (.awaits_ack awaits ack), .bare (by rintro _ ⟨⟩; exact ack_bare owed) bare⟩
    · cases none_
  | awaits awaits none_ =>
    obtain ⟨_, ack, bare⟩ | ⟨-, none_⟩ := ack_quietly same none_
    · exact ⟨_, (plan_new_cold_effect ..).mpr (.awaits_ack awaits ack), .bare nofun bare⟩
    · exact ⟨_, (plan_new_cold_effect ..).mpr (.awaits awaits none_), .none nofun nofun⟩
  | limited_transmit goes some_ => exact ⟨_, (plan_new_cold_effect ..).mpr (.limited_transmit goes some_), .same _⟩
  | initial goes none_ set run =>
    obtain ⟨_, run, quietly⟩ := plan_new_initial_quietly same run
    exact ⟨_, (plan_new_cold_effect ..).mpr (.initial goes none_ (iw ▸ set) run), quietly⟩
  | tx goes none_ clear run =>
    obtain ⟨_, run, quietly⟩ := plan_new_tx_quietly same run
    exact ⟨_, (plan_new_cold_effect ..).mpr (.tx goes none_ (iw ▸ clear) run), quietly⟩

theorem plan_no_resend_quietly (same : SameText row other) (waits : waitsWith row (unsentOf row) = true)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok out) :
    QuietRun (output.Conn.plan_no_resend iR iM eR eM ·) row other out := by
  have busy (count : conn.Conn.unsent iR iM eR eM row = ok 0#u64) : row.incarnation.send.fin ≠ .None := fun none_ => by
    rw [conn.Conn.unsent_eq] at count
    have empty : unsentOf row = 0#u64 := Library.ok_inj count
    simp [waitsWith, finUnsent, none_, empty] at waits
  cases (plan_no_resend_effect ..).mp run with
  | ack_only count none_ => exact absurd none_ (busy count)
  | cold count _ cold run =>
    obtain ⟨_, run, quietly⟩ := plan_new_cold_quietly same run
    exact ⟨_, (plan_no_resend_effect ..).mpr (.cold count (fun zero idle => busy (zero ▸ count) idle.1) (same.marks ▸ cold) run), quietly⟩
  | warm_zero count _ warm run =>
    obtain ⟨_, run, quietly⟩ := plan_new_text_quietly same run
    exact ⟨_, (plan_no_resend_effect ..).mpr (.warm_zero count (busy count ·.1) (same.marks ▸ warm) run), quietly⟩
  | warm_pos count some_ warm sendable run =>
    obtain ⟨_, run, quietly⟩ := plan_new_text_quietly same run
    exact ⟨_, (plan_no_resend_effect ..).mpr (.warm_pos count some_ (same.marks ▸ warm) sendable run), quietly⟩

private theorem tx_mark (same : SameText row other) :
    other.incarnation.cold_mask &&& conn.COLD_TX = row.incarnation.cold_mask &&& conn.COLD_TX :=
  mark same (by simp only [planNewColdMask_eq, conn.COLD_TX_eq]; decide)

theorem plan_owed_quietly (same : SameText row other) (waits : waitsWith row (unsentOf row) = true)
    (run : output.Conn.plan_owed iR iM eR eM row = ok out) :
    QuietRun (output.Conn.plan_owed iR iM eR eM ·) row other out := by
  have resend := plan_resend_timers iR iM eR eM (tx_mark same)
  cases (plan_owed_effect ..).mp run with
  | none none_ run =>
    obtain ⟨_, run, quietly⟩ := plan_no_resend_quietly same waits run
    exact ⟨_, (plan_owed_effect ..).mpr (.none (resend.trans none_) run), quietly⟩
  | direct some_ free => exact ⟨_, (plan_owed_effect ..).mpr (.direct (resend.trans some_) free), .same _⟩
  | held some_ stamps none_ =>
    obtain ⟨_, ack, bare⟩ | ⟨-, none_⟩ := ack_quietly same none_
    · exact ⟨_, (plan_owed_effect ..).mpr (.held_ack (resend.trans some_) stamps ack), .bare nofun bare⟩
    · exact ⟨_, (plan_owed_effect ..).mpr (.held (resend.trans some_) stamps none_), .none nofun nofun⟩
  | held_ack some_ stamps owed =>
    obtain ⟨_, ack, bare⟩ | ⟨none_, -⟩ := ack_quietly same owed
    · exact ⟨_, (plan_owed_effect ..).mpr (.held_ack (resend.trans some_) stamps ack),
        .bare (by rintro _ ⟨⟩; exact ack_bare owed) bare⟩
    · cases none_

theorem plan_open_quietly (same : SameText row other) (waits : waitsWith row (unsentOf row) = true)
    (past : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (run : output.Conn.plan_open iR iM eR eM row = ok out) :
    QuietRun (output.Conn.plan_open iR iM eR eM ·) row other out := by
  have retry := plan_path_retry_timers iR iM eR eM (tx_mark same)
  cases (plan_open_effect ..).mp run with
  | syn atIss => exact absurd atIss past
  | owed _ resend run =>
    obtain ⟨_, run, quietly⟩ := plan_owed_quietly same waits run
    exact ⟨_, (plan_open_effect ..).mpr (.owed past resend run), quietly⟩
  | pathRetry _ none_ has some_ free =>
    exact ⟨_, (plan_open_effect ..).mpr (.pathRetry past none_ has (retry.trans some_) free), .same _⟩
  | pathRetryAck _ none_ has some_ stamps owed =>
    obtain ⟨_, ack, bare⟩ | ⟨never, -⟩ := ack_quietly same owed
    · exact ⟨_, (plan_open_effect ..).mpr (.pathRetryAck past none_ has (retry.trans some_) stamps ack),
        .bare (by rintro _ ⟨⟩; exact ack_bare owed) bare⟩
    · cases never
  | pathRetryHeld _ none_ has some_ stamps never =>
    obtain ⟨_, ack, bare⟩ | ⟨-, never⟩ := ack_quietly same never
    · exact ⟨_, (plan_open_effect ..).mpr (.pathRetryAck past none_ has (retry.trans some_) stamps ack), .bare nofun bare⟩
    · exact ⟨_, (plan_open_effect ..).mpr (.pathRetryHeld past none_ has (retry.trans some_) stamps never), .none nofun nofun⟩
  | fresh _ none_ noRetry run =>
    obtain ⟨_, run, quietly⟩ := plan_no_resend_quietly same waits run
    refine ⟨_, (plan_open_effect ..).mpr (.fresh past none_ (noRetry.imp_right fun has => ⟨has.1, retry.trans has.2⟩) run), quietly⟩

/-- **A row's timers change the planner's answer by a bare segment at most.** -/
theorem plan_quietly (same : SameText row other) (waits : waitsWith row (unsentOf row) = true)
    (opened : Opened row.incarnation.state) (past : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (run : output.Conn.plan iR iM eR eM row = ok out) :
    QuietRun (output.Conn.plan iR iM eR eM ·) row other out := by
  obtain ⟨next, run, quietly⟩ := plan_open_quietly same waits past ((plan_of_opened iR iM eR eM opened).symm.trans run)
  have opened : Opened (withTimersOf row other).incarnation.state := opened
  exact ⟨next, (plan_of_opened iR iM eR eM opened).trans run, quietly⟩

end TcpEffect
