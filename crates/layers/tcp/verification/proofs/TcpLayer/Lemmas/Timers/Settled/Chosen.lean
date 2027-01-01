import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.ArmsWaits
import TcpLayer.Lemmas.Timers.Settled.PutOff

/-! # The connection whose segment `prepare` chose

If the segment starts no timer when it is put off, the connection is settled (`ChosenRow.stands`), and of a settled
connection no segment starts one (`ChosenRow.starts_none`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerSettled TcpLayerTopInv TcpLayerTopTimersOfferRow
open TcpProtoSpec.HostCalls TcpProtoSpec.HostForm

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
private inductive Place (row : conn.Conn Bf Rn) (plan : output.Plan) : Prop
  | new (seq : plan.seq = row.incarnation.send.una)
      (occupies : plan.text ≠ 0#u64 ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
  | ack (seq : plan.seq = row.incarnation.send.una) (bare : Bare plan) (owed : row.incarnation.ack_owed = true)
  | asks (seq : plan.seq ≠ row.incarnation.send.una) (bare : Bare plan) (quiet : row.incarnation.ack_owed = false)

private theorem ChosenRow.cursors (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    row.incarnation.send.iss.val ≤ row.incarnation.send.una.val ∧
      row.incarnation.send.una.val ≤ row.incarnation.send.next.val ∧
      row.incarnation.send.next.val ≤ row.incarnation.send.max.val := by
  obtain ⟨_, _, rows, _⟩ := rel.witness
  have wf := (rows.slot_wf at_ row chosen.slot).connected chosen.ready.live
  exact ⟨wf.iss_le_una, wf.una_le_next, wf.next_le_max⟩

/-- With nothing in flight the planner chooses the segment from the row as `prepare` leaves it. -/
private theorem ChosenRow.place (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (run : LastRun mem s row)
    (empty : row.incarnation.send.max = row.incarnation.send.una) :
    output.Conn.plan iR iM eR eM row = ok (.Segment s.built.plan) ∧ Place row s.built.plan := by
  obtain ⟨issUna, unaNext, nextMax⟩ := chosen.cursors rel
  obtain ⟨_, _, _, run⟩ := run
  obtain ⟨_, resumed, -, -, planned⟩ := plan_row_run run
  generalize one : (1#u8) = code at planned
  have flat : row.incarnation.send.next = row.incarnation.send.una :=
    UScalar.eq_of_val_eq (Nat.le_antisymm (nextMax.trans_eq (congrArg UScalar.val empty)) unaNext)
  have place {plan : output.Plan} (planned : output.Conn.plan iR iM eR eM resumed = ok (.Segment plan))
      (send : resumed.incarnation.send = row.incarnation.send) (owed : resumed.incarnation.ack_owed = row.incarnation.ack_owed)
      (within : plan.seq.val ≤ row.incarnation.send.max.val) : Place row plan := by
    rcases plan_segment_una_le_or_quiet iR iM eR eM (runsLaw laws) resumed plan (send ▸ issUna) (send ▸ unaNext)
      (send ▸ nextMax) planned with ⟨least, -, occupies⟩ | ⟨none_, ⟨seq, owes⟩ | ⟨before, -, quiet, -⟩, flags⟩
    · exact .new (UScalar.eq_of_val_eq (Nat.le_antisymm (within.trans_eq (congrArg UScalar.val empty)) (send ▸ least)))
        (occupies.imp_left fun text none_ => by simp [none_] at text)
    all_goals have bare : Bare plan := ⟨UScalar.eq_of_val_eq (by simpa using (Bool.or_eq_false_iff.mp none_).1), flags⟩
    · refine .ack ?_ bare (owed ▸ owes)
      rw [seq, send]
      exact (emptySeqOf_cases _).elim And.left (·.trans empty)
    · refine .asks (fun same => ?_) bare (owed ▸ quiet)
      rw [send, flat, same] at before
      omega
  cases planned with
  | nothing | held => exact absurd one (by decide)
  | again => rw [PLAN_AGAIN_eq] at one; cases one
  | segment planned goes =>
    rw [goes one.symm]
    exact ⟨planned, place planned rfl rfl (goes one.symm ▸ chosen.ready.plan_facts.seq_le_max)⟩
  | denied planned before _ _ goes =>
    cases place planned rfl rfl (Nat.le_of_lt before) with
    | new seq | ack seq => exact absurd (congrArg UScalar.val (seq.trans empty.symm)) (Nat.ne_of_lt before)
    | asks _ _ quiet =>
      have owes := goes one.symm
      generalize is : some _ = owed at owes
      cases (plan_ack_effect ..).mp owes with
      | owed due => cases quiet.symm.trans due
      | quiet => cases is

/-- What waits to go for the first time goes as a bare segment, if it starts no timer when it is put off. -/
private theorem ChosenRow.bare_goes (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (run : LastRun mem s row)
    (none_ : armDeferredEligible row s.built.plan = false) (first : firstWaits row = true) :
    BareGoes iR iM eR eM s.clock row := by
  obtain ⟨untimed, waits⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨empty, live, -, again⟩ := firstUntimed_iff.mp untimed
  obtain ⟨plans, place⟩ := chosen.place rel run empty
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
  obtain ⟨_, _, rows, _⟩ := rel.witness
  exact {
    opened := by
      have synced := mt ((rows.syn_una_iss_sync at_ row chosen.slot) chosen.ready.live).1 past
      cases state : row.incarnation.state <;> simp_all [Opened, liveState]
    clock := chosen.rowNow
    acked, empty, flat, waits
    handoff := fun deferred => window_of_zeroWindow (again deferred).1
    answers := answers.imp_right fun open_ shut => by simp [probing_iff.mpr ⟨shut, empty, acked, waits⟩] at open_
    plans := ⟨_, plans, bare⟩ }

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
  · obtain ⟨plans, place⟩ := chosen.place rel run bare.empty
    obtain ⟨_, same, none_, flags⟩ := bare.plans
    cases Library.ok_inj (plans.symm.trans same)
    unfold armDeferredFirstWaits at first
    cases place with
    | new | ack => simp_all [TcpLayerTopTimersBurstSent.ack_bits_syn_fin]
    | asks seq _ quiet =>
      rw [ite_eq_right seq] at first
      exact bare.answers.elim (by simp [quiet]) (absurd (probing_iff.mp first).1)

end TcpLayerTopTimersRowEmit
