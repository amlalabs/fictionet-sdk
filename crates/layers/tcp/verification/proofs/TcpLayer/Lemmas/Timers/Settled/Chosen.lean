import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.OfferRow.HeldWindowWaits
import TcpLayer.Lemmas.Timers.Plan.AskFirst
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.ArmsWaits
import TcpLayer.Lemmas.Timers.Settled.PutOff

/-! # The connection whose segment `prepare` chose

If the segment starts no timer when it is put off, the connection is settled (`ChosenRow.stands`), and of a settled
connection no segment starts one (`ChosenRow.starts_none`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerSettled TcpLayerTopInv TcpLayerTopTimersOfferRow
open TcpProtoSpec.HostCalls TcpProtoSpec.HostForm
open TcpLayerTopStreamResendGate (R2Blocked)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} {row : conn.Conn Bf Rn}

local notation "iR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "iM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

variable (mem) in
/-- The last pass of the planner over the connection chose the segment. -/
def LastRun (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) : Prop :=
  ∃ (last : conn.Conn Bf Rn) (key : Std.Array U8 32#usize) (before : output.Built),
    plan_row iR iM eR eM last key s.micros before s.clock = ok (1#u8, row, s.built)

/-- Where the segment starts if nothing is in flight: at SND.UNA with something new, at SND.UNA as the acknowledgment
that is owed, or before it as a probe or a keep-alive. -/
private inductive Place (una : U64) (owed due : Bool) (plan : output.Plan) : Prop
  | new (seq : plan.seq = una)
      (occupies : plan.text ≠ 0#u64 ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
  | ack (seq : plan.seq = una) (bare : Bare plan) (owes : owed = true)
  | asks (seq : plan.seq ≠ una) (bare : Bare plan) (quiet : owed = false ∨ due = true)

private theorem ChosenRow.cursors (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    row.incarnation.send.iss.val ≤ row.incarnation.send.una.val ∧
      row.incarnation.send.una.val ≤ row.incarnation.send.next.val ∧
      row.incarnation.send.next.val ≤ row.incarnation.send.max.val := by
  obtain ⟨_, _, rows, _⟩ := rel.witness
  have wf := (rows.slot_wf at_ row chosen.slot).connected chosen.ready.live
  exact ⟨wf.iss_le_una, wf.una_le_next, wf.next_le_max⟩

/-- With nothing in flight the planner chooses the segment from the row as `prepare` leaves it, or it asks, R2 holds
that back, and the acknowledgment that is owed goes. -/
private theorem ChosenRow.place (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (run : LastRun mem s row)
    (empty : row.incarnation.send.max = row.incarnation.send.una)
    (opened : row.incarnation.send.una ≠ row.incarnation.send.iss → Opened row.incarnation.state) :
    Place row.incarnation.send.una row.incarnation.ack_owed (askDue row) s.built.plan ∧
      (output.Conn.plan iR iM eR eM row = ok (.Segment s.built.plan) ∨
      Bare s.built.plan ∧ row.incarnation.ack_owed = true ∧ R2Blocked row s.clock ∧
        ∃ asked, output.Conn.plan iR iM eR eM row = ok (.Segment asked) ∧ Bare asked) := by
  obtain ⟨issUna, unaNext, nextMax⟩ := chosen.cursors rel
  obtain ⟨_, _, _, run⟩ := run
  obtain ⟨_, resumed, -, -, planned⟩ := plan_row_run run
  generalize one : (1#u8) = code at planned
  have flat : row.incarnation.send.next = row.incarnation.send.una :=
    UScalar.eq_of_val_eq (Nat.le_antisymm (nextMax.trans_eq (congrArg UScalar.val empty)) unaNext)
  have place {plan : output.Plan} (planned : output.Conn.plan iR iM eR eM resumed = ok (.Segment plan))
      (send : resumed.incarnation.send = row.incarnation.send) (within : plan.seq.val ≤ row.incarnation.send.max.val) :
      Place row.incarnation.send.una resumed.incarnation.ack_owed (askDue resumed) plan := by
    rcases plan_segment_una_le_or_quiet iR iM eR eM (runsLaw laws) resumed plan (send ▸ issUna) (send ▸ unaNext)
      (send ▸ nextMax) planned with ⟨least, -, occupies⟩ | ⟨none_, ⟨seq, owes⟩ | ⟨before, -, quiet, -⟩, flags⟩
    · exact .new (UScalar.eq_of_val_eq (Nat.le_antisymm (within.trans_eq (congrArg UScalar.val empty)) (send ▸ least)))
        (occupies.imp_left fun text none_ => by simp [none_] at text)
    all_goals have bare : Bare plan := ⟨UScalar.eq_of_val_eq (by simpa using (Bool.or_eq_false_iff.mp none_).1), flags⟩
    · refine .ack ?_ bare owes
      rw [seq, send]
      exact (emptySeqOf_cases _).elim And.left (·.trans empty)
    · refine .asks (fun same => ?_) bare quiet
      rw [send, flat, same] at before
      omega
  have again (on : probing resumed = true) (owed : row.incarnation.ack_owed = true)
      (marks : row.incarnation.cold_mask = resumed.incarnation.cold_mask)
      (send : resumed.incarnation.send = row.incarnation.send) (state : resumed.incarnation.state = row.incarnation.state)
      {plan : output.Plan} (planned : output.Conn.plan iR iM eR eM resumed = ok (.Segment plan)) (bare : Bare plan) :
      ∃ asked, output.Conn.plan iR iM eR eM (withTimersOf resumed row) = ok (.Segment asked) ∧ Bare asked := by
    obtain ⟨shut, -, acked, waits⟩ := probing_iff.mp on
    have past : resumed.incarnation.send.una ≠ resumed.incarnation.send.iss := fun same => acked.ne' (congrArg UScalar.val same)
    have opened : Opened resumed.incarnation.state := by rw [state]; rw [send] at past; exact opened past
    have flat : resumed.incarnation.send.next = resumed.incarnation.send.una := by rw [send]; exact flat
    obtain ⟨_, run, quietly⟩ := plan_quietly (other := row) {
      flat
      started := by rw [flat]; exact Nat.zero_lt_of_lt acked
      synchronized := by rcases opened with is | is | is | is | is | is <;> simp [BeforeSync, is]
      marks := by rw [marks]
      persist := .inr shut
      answers := .inl owed } waits opened (by rwa [flat]) planned
    cases quietly with
    | same => exact ⟨_, run, bare⟩
    | bare _ is => exact ⟨_, run, is⟩
    | none was => exact absurd rfl (was _)
  cases planned with
  | nothing | held => exact absurd one (by decide)
  | again => rw [PLAN_AGAIN_eq] at one; cases one
  | segment planned goes =>
    rw [goes one.symm]
    exact ⟨place planned rfl (goes one.symm ▸ chosen.ready.plan_facts.seq_le_max), .inl planned⟩
  | denied planned before occupies _ goes refused =>
    cases place planned rfl (Nat.le_of_lt before) with
    | new seq | ack seq => exact absurd (congrArg UScalar.val (seq.trans empty.symm)) (Nat.ne_of_lt before)
    | asks _ bare =>
      have owes := goes one.symm
      generalize is : some _ = owed at owes
      cases (plan_ack_effect ..).mp owes with
      | owed due =>
        rw [Option.some.inj is]
        have on := (Bool.or_eq_true_iff.mp occupies).resolve_left
          (by simp [bare.1, bare.2, TcpLayerTopTimersBurstSent.ack_bits_syn_fin])
        obtain ⟨_, allowed, blocked, -⟩ := TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM _ _ s.clock
        refine ⟨.ack ((emptySeqOf_cases _).elim And.left (·.trans empty)) ⟨rfl, rfl⟩ due,
          .inr ⟨⟨rfl, rfl⟩, due, ?_, again on due rfl rfl rfl planned bare⟩⟩
        exact blocked (Library.ok_inj (allowed.symm.trans refused))
      | quiet => cases is

/-- What waits to go for the first time goes as a bare segment, if it starts no timer when it is put off. -/
private theorem ChosenRow.bare_goes (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (run : LastRun mem s row)
    (none_ : armDeferredEligible row s.built.plan = false) (first : firstWaits row = true) :
    BareGoes iR iM eR eM s.clock row := by
  obtain ⟨untimed, waits⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨empty, live, -, again⟩ := firstUntimed_iff.mp untimed
  obtain ⟨_, _, rows, _⟩ := rel.witness
  have synced := mt ((rows.syn_una_iss_sync at_ row chosen.slot) chosen.ready.live).1
  have opened (past : row.incarnation.send.una ≠ row.incarnation.send.iss) : Opened row.incarnation.state := by
    have synced := synced past
    cases state : row.incarnation.state <;> simp_all [Opened, liveState]
  obtain ⟨place, plans⟩ := chosen.place rel run empty opened
  obtain ⟨issUna, unaNext, nextMax⟩ := chosen.cursors rel
  have idle : armDeferredFirstWaits row s.built.plan = false := by simpa [armDeferredEligible, untimed] using none_
  have flat := UScalar.eq_of_val_eq (Nat.le_antisymm (nextMax.trans_eq (congrArg UScalar.val empty)) unaNext)
  have ⟨bare, answers⟩ : Bare s.built.plan ∧ (row.incarnation.ack_owed = true ∨ probing row = false) := by
    cases place with
    | new seq occupies =>
      rw [armDeferredFirstWaits, ite_eq_left seq, Bool.or_eq_false_iff, bne_eq_false_iff_eq, bne_eq_false_iff_eq] at idle
      exact occupies.elim (absurd idle.1) (absurd idle.2)
    | ack _ bare owed => exact ⟨bare, .inl owed⟩
    | asks seq bare => exact ⟨bare, .inr (by rwa [armDeferredFirstWaits, ite_eq_right seq] at idle)⟩
  have past : row.incarnation.send.una ≠ row.incarnation.send.iss := fun unsent => by
    have syn := chosen.ready.unsent_syn (flat.trans unsent) (empty.trans unsent) fun closing => by simp [closing, liveState] at live
    rw [bare.2, arrive.ACK_eq] at syn
    exact absurd syn (by decide)
  have acked : row.incarnation.send.iss.val < row.incarnation.send.una.val :=
    issUna.lt_of_ne fun same => past (UScalar.eq_of_val_eq same.symm)
  have waits : waitsWith row (unsentOf row) = true := by simpa [past] using waits
  have opened := opened past
  exact {
    opened
    clock := chosen.rowNow
    acked, empty, flat, waits
    handoff := fun deferred => window_of_zeroWindow (again deferred).1
    answers := answers.imp_right fun open_ shut => by simp [probing_iff.mpr ⟨shut, empty, acked, waits⟩] at open_
    probe_blocked := fun next shut => by
      refine (plans.resolve_left fun plans => ?_).2.2.1
      have on := probing_iff.mpr ⟨shut, empty, acked, waits⟩
      have wf := rows.slot_wf at_ row chosen.slot
      have four := chosen.ready.live
      obtain ⟨below, minus, value⟩ := Library.sub_ok row.incarnation.send.next 1#u64 (by rw [flat]; exact Nat.zero_lt_of_lt acked)
      have ask : output.Conn.plan_ask iR iM eR eM row = ok (some { seq := below, text := 0#u64, flags := arrive.ACK }) := by
        rw [plan_ask_eq, ite_eq_left (by simp [askDue, on, next]), minus, bind_ok]
      have cold := cold_of_closed (rows.cold_mask_sound at_ row chosen.slot) (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four)
        (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four) (fun syn => synced past (.inl syn)) shut
      have same := TcpLayerTopTimersPlan.asks_first ask bare opened (flat ▸ past) waits cold empty.symm (runsLaw laws)
        wf.sack_board (wf.connected four).congestion_wf.1 wf.flight.bounds.retry_end_le plans
      have before : s.built.plan.seq ≠ row.incarnation.send.una := by
        rw [same, ← flat]
        refine fun is => ?_
        have positive := Nat.zero_lt_of_lt acked
        have is := congrArg UScalar.val is
        rw [← flat] at positive
        dsimp only at is
        scalar_tac
      rw [armDeferredFirstWaits, ite_eq_right before, on] at idle
      cases idle
    plans := plans.elim (⟨_, ·, bare⟩) (·.2.2.2) }

/-- **If the chosen segment starts no timer when it is put off, no later one does.** -/
theorem ChosenRow.stands (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (run : LastRun mem s row)
    (none_ : armDeferredEligible row s.built.plan = false) (retransmit : s.clock.val < row.incarnation.timers.retransmit.val) :
    Stands iR iM eR eM s.clock row where
  retransmit
  rto := fun _ => Nat.lt_of_lt_of_le (by decide) chosen.ready.rto_ge
  kind := by
    cases first : firstWaits row with
    | true => exact .inr (chosen.bare_goes rel run none_ first)
    | false =>
      refine .inl ⟨first, fun unsent => absurd ((synUnsent_true row).mp unsent) chosen.ready.syn_seated, ?_⟩
      intro live probes _ probed _
      have open_ : row.incarnation.state ≠ .TimeWait := fun closing => by simp [closing, liveState] at live
      rcases (chosen.twLive row chosen.slot).probe chosen.ready.live open_ probes with later | ⟨-, unprobed | far⟩
      · exact later
      · exact absurd unprobed probed
      · exact rel.clock_inv.clock_lt_far.trans_eq (congrArg UScalar.val far).symm

/-- **No segment of a settled connection starts a timer when it is put off.** -/
theorem ChosenRow.starts_none (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (run : LastRun mem s row)
    (settled : Settled iR iM eR eM s.clock row) : armDeferredEligible row s.built.plan = false := by
  refine Bool.eq_false_iff.mpr fun starts => ?_
  obtain ⟨untimed, first⟩ := Bool.and_eq_true_iff.mp starts
  obtain ⟨-, unaNext, nextMax⟩ := chosen.cursors rel
  rcases settled with ⟨rests, -⟩ | ⟨-, -, timed | bare⟩
  · cases rests.owes.symm.trans chosen.plan.owes
  · refine Bool.eq_false_iff.mp timed.started (Bool.and_eq_true_iff.mpr ⟨untimed, ?_⟩)
    by_cases unsent : row.incarnation.send.una = row.incarnation.send.iss
    · simp [unsent]
    · have waits := TcpLayerTopTimersRowEmitResidual.waits_of_arms (armDeferredEligible_iff.mp starts) chosen.plan.flags chosen.span
        chosen.finOk unaNext nextMax unsent
      simp [(TcpLayerTopTimersWaits.waitsWith_iff (unsent_val row)).mpr waits]
  · obtain ⟨place, plans⟩ := chosen.place rel run bare.empty fun _ => bare.opened
    have ⟨none_, flags⟩ : Bare s.built.plan := plans.elim (fun plans => by
      obtain ⟨_, same, is⟩ := bare.plans
      cases Library.ok_inj (plans.symm.trans same)
      exact is) And.left
    unfold armDeferredFirstWaits at first
    cases place with
    | new | ack => simp_all [TcpLayerTopTimersBurstSent.ack_bits_syn_fin]
    | asks seq _ quiet =>
      rw [ite_eq_right seq] at first
      have shut := (probing_iff.mp first).1
      have owed := bare.answers.resolve_right (absurd shut)
      have next : row.incarnation.retrans.probe_owed = .Next := by_contra fun other => by
        simp [ack_not_owed_of_askDue (quiet.resolve_left (by simp [owed])) other] at owed
      have before : s.built.plan.seq.val < row.incarnation.send.una.val :=
        ((chosen.ready.plan_facts.seq_le_max).trans_eq (congrArg UScalar.val bare.empty)).lt_of_ne
          fun same => seq (UScalar.eq_of_val_eq same)
      refine chosen.plan.gate (before.trans_eq (congrArg UScalar.val bare.empty).symm) (.inr (.inr ⟨before, first⟩))
        (fun exempt => exempt.2 ?_) (bare.probe_blocked next shut)
      rw [flags, arrive.ACK_eq, arrive.SYN_eq]
      decide

end TcpLayerTopTimersRowEmit
