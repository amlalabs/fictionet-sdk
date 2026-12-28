import TcpLayer.Lemmas.Late.Window.EmptySent
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec

/-! # What waits for the window after a segment went

A segment that uses sequence space is in flight after it, so nothing waits for the window. After any other segment a row
with something that waits still owes it (`WindowWaits.of_empty_sent`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_agreed appendOwn_entries)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (SentCorePreserved)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

variable {deviceMtu : U32} {M B E Rw Ow : Type} {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {l₀ l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg} {tx : Tx} {more : SendMore}
  {built : output.Built} {len : Usize} {now end_ : U64} {before matched : Prop}

/-- With nothing in flight after it, the segment that went used no sequence space. -/
private theorem carries_nothing (cursor : SentCursor row built.plan after end_) (idle : after.send.max = after.send.una)
    (start : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send.una.val ≤ built.plan.seq.val) :
    built.plan.text = 0#u64 ∧ built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8 := by
  suffices none_ : ¬ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) from
    ⟨UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos (not_or.mp none_).1), Classical.not_not.mp (not_or.mp none_).2⟩
  intro some_
  have := start some_
  have : end_.val ≠ built.plan.seq.val := fun same => cursor.end_ne.mpr some_ (UScalar.eq_of_val_eq same)
  have := cursor.end_val
  have := congrArg UScalar.val cursor.una
  have := cursor.max_val
  have := congrArg UScalar.val idle
  simp only [conn.Conn.send] at *
  omega

/-- What still waits after a segment is owed. -/
private theorem still_owed (post : SentPost (bufLaw laws) row after built now end_) (owes : row.owes = true)
    (una_next : after.send.una.val ≤ after.send.next.val) (next_max : after.send.next.val ≤ after.send.max.val)
    (idle : after.send.max = after.send.una) (due : TcpLayerTopTimersWaits.Waits after) : after.owes = true := by
  refine (post.owes_kept ?_).trans owes
  exact due.elim (fun text => .inr (.inr (.inr (.inr (.inr (.inr ⟨text, UScalar.eq_of_val_eq (by
    have := congrArg UScalar.val idle; simp only [conn.Conn.send] at *; omega)⟩)))))) fun fin => .inr (.inl fin)

/-- Text that still waits after a segment went waits from the time it waited from, and SND.UNA stood. -/
theorem textWaitsFrom_after_emit {since : Nat} (from_ : TextWaitsFrom row since)
    (ready : PreparedRowReady iR iM eR eM row built len)
    (run : output.Conn.sent iR iM eR eM row built now = ok after) (core : SentCorePreserved row after)
    (cursor : SentCursor row built.plan after end_) (post : SentPost (bufLaw laws) row after built now end_)
    (owes : row.owes = true)
    (start : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send.una.val ≤ built.plan.seq.val)
    (una_next : after.send.una.val ≤ after.send.next.val) (next_max : after.send.next.val ≤ after.send.max.val)
    (idle : after.send.max = after.send.una) (due : TcpLayerTopTimersWaits.Waits after)
    (waits : TcpLayerTopTimersWaits.WaitsFlat row) (window : row.send.window ≠ 0#u64) :
    after.retrans.una_since = row.retrans.una_since ∧ TextWaitsFrom after since := by
  obtain ⟨noText, noFlags⟩ := carries_nothing cursor idle start
  obtain ⟨sent, -⟩ := TcpLayerTopTimersWaits.sent_empty run noText noFlags ready.plan_facts.seq_le_max
  exact ⟨sent.origins.1, from_.of_empty_sent sent waits window (still_owed post owes una_next next_max idle due)
    post.ecn_hold_kept core.now_eq⟩

/-- In SYN-SENT the SYN is outstanding after any segment. -/
theorem syn_outstanding (ready : PreparedRowReady iR iM eR eM row built len) (wf₀ : ConnectedRowWfWith laws before row)
    (core : SentCorePreserved row after) (cursor : SentCursor row built.plan after end_)
    (first : row.state = .SynSent → row.send.una = row.send.iss) (syn : after.state = .SynSent) :
    after.send.max ≠ after.send.una := fun idle => by
  have was : row.incarnation.state = .SynSent := by
    change after.incarnation.state = _ at syn
    rcases core.state_step with is | ⟨-, is⟩ | ⟨-, is⟩ | ⟨-, is⟩ <;> rw [is] at syn
    · exact syn
    all_goals cases syn
  have una := congrArg UScalar.val (first was)
  have := wf₀.una_le_next
  have := wf₀.next_le_max
  have := cursor.max_val
  have := congrArg UScalar.val cursor.una
  have := congrArg UScalar.val idle
  simp only [conn.Conn.send] at *
  have bit := ready.unsent_syn (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq (by omega)) (by rw [was]; nofun)
  have carries : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := fun clear => by
    have bits := congrArg (·.val.testBit 1) clear
    rw [arrive.SYN_eq, arrive.FIN_eq] at bits
    simp [UScalar.val_and, UScalar.val_or, bit] at bits
    exact absurd bits (by decide)
  have : end_.val ≠ built.plan.seq.val := fun same => cursor.end_ne.mpr (.inr carries) (UScalar.eq_of_val_eq same)
  have := cursor.end_val
  have := ready.plan_facts.seq_ge_iss_or_asks.resolve_right fun below => carries below.2.2.1
  omega

theorem windowWaits_after_emit (kept : WindowWaits row inc.agreed (entries inc.log))
    (matched₀ : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l₀ nm row inc)
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (wf₀ : ConnectedRowWfWith laws before row) (four : HasFourTuple after.state) (wf : ConnectedRowWfWith laws matched after)
    (ready : PreparedRowReady iR iM eR eM row built len)
    (run : output.Conn.sent iR iM eR eM row built now = ok after) (core : SentCorePreserved row after)
    (cursor : SentCursor row built.plan after end_) (post : SentPost (bufLaw laws) row after built now end_)
    (clock : row.now = now) (time : tx.t = now.val) (past : ∀ e ∈ entries inc.log, e.time ≤ now.val) (owes : row.owes = true)
    (start : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send.una.val ≤ built.plan.seq.val)
    (went : ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (config : row.rtt_config.maximum = some 60000#u64)
    (asked : built.plan.text = 0#u64 → built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8 →
      built.plan.seq < row.send.una → TcpEffect.askDue row = true)
    (probe : built.plan.text = 0#u64 → built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8 →
      (isWindowProbe inc.agreed (entries inc.log) tx.seg = true ↔
        built.plan.seq < row.send.una ∧ TcpEffect.probing row = true))
    (opening : after.state = .SynSent → after.send.max ≠ after.send.una) :
    WindowWaits after (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) := by
  have off (syn : after.state = .SynSent) : after.timers.persist = seq.FAR := post.persist_eq.1 (.inr (opening syn))
  by_cases flight : after.send.una.val < after.send.max.val
  · exact .of_flight same four wf flight off
  have := wf.una_le_next
  have := wf.next_le_max
  have idle : after.send.max = after.send.una := UScalar.eq_of_val_eq (by omega)
  obtain ⟨noText, noFlags⟩ := carries_nothing cursor idle start
  obtain ⟨sent, send, buffer, counted⟩ := TcpLayerTopTimersWaits.sent_empty run noText noFlags ready.plan_facts.seq_le_max
  rw [appendOwn_agreed, appendOwn_entries]
  exact kept.of_empty_sent matched₀ same ready.live wf₀ four wf sent idle send buffer counted core.rtt_eq post.ecn_hold_kept
    clock core.now_eq time past (fun over => by simp only [conn.Conn.state] at over ⊢; rw [post.state_eq, over]; split <;> rfl)
    (still_owed post owes wf.una_le_next wf.next_le_max idle) went config (asked noText noFlags) (probe noText noFlags) off

end TcpLayerTopTimersRowEmitResidual
