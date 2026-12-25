import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.SentEmpty

/-! # What waits for the window after a segment went

A segment that uses sequence space is in flight after it, so nothing waits for the window. After any other segment, a
row with something that waits still owes it, and its timers are kept. -/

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
  {built : output.Built} {len : Usize} {now end_ : U64} {matched : Prop}

/-- With nothing in flight after it, the segment that went used no sequence space. -/
private theorem carries_nothing (cursor : SentCursor row built.plan after end_) (idle : after.send.max = after.send.una)
    (start : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send.una.val ≤ built.plan.seq.val) :
    ¬ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := fun some_ => by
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
    (idle : after.send.max = after.send.una) (due : TcpLayerTopTimersWaits.Waits after) : RowReadyOrDeferred after := by
  refine .inl ((post.owes_kept ?_).trans owes)
  exact due.elim (fun text => .inr (.inr (.inr (.inr (.inr (.inr ⟨text, UScalar.eq_of_val_eq (by
    have := congrArg UScalar.val idle; simp only [conn.Conn.send] at *; omega)⟩)))))) fun fin => .inr (.inl fin)

/-- A segment that carries nothing leaves the timers of the wait. -/
private theorem sent_nothing (run : output.Conn.sent iR iM eR eM row built now = ok after)
    (empty : ¬ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) :
    after.incarnation.retrans = row.incarnation.retrans ∧
      after.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
      (TcpLayerTopTimersWaits.Waits after → after.incarnation.send.max = after.incarnation.send.una →
        after.incarnation.timers.persist.val ≤ row.incarnation.timers.persist.val) :=
  TcpLayerTopTimersWaits.sent_empty run
    (UScalar.eq_of_val_eq (by have := fun some_ => empty (.inl some_); simp at this ⊢; omega))
    (Classical.not_not.mp fun some_ => empty (.inr some_))

/-- Text that still waits after a segment went waits from the time it waited from. -/
theorem textWaitsFrom_after_emit {since : Nat} (from_ : TextWaitsFrom row since)
    (run : output.Conn.sent iR iM eR eM row built now = ok after) (core : SentCorePreserved row after)
    (cursor : SentCursor row built.plan after end_) (post : SentPost (bufLaw laws) row after built now end_)
    (owes : row.owes = true)
    (start : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send.una.val ≤ built.plan.seq.val)
    (una_next : after.send.una.val ≤ after.send.next.val) (next_max : after.send.next.val ≤ after.send.max.val)
    (idle : after.send.max = after.send.una) (waits : TcpLayerTopTimersWaits.Waits after) : TextWaitsFrom after since := by
  have empty := carries_nothing cursor idle start
  obtain ⟨retrans, -, persist⟩ := sent_nothing run empty
  exact from_.of_frame (fun _ => still_owed post owes una_next next_max idle waits) (congrArg UScalar.val core.now_eq).ge
    post.ecn_hold_kept (congrArg UScalar.val (post.retransmit_kept_empty
      (Classical.not_not.mp fun moved => empty (cursor.end_ne.mp moved)))).ge
    (persist waits idle) (by simp only [conn.Conn.retrans]; rw [retrans])
    (by simp only [conn.Conn.retrans]; rw [retrans])

theorem windowWaits_after_emit (kept : WindowWaits row inc.agreed (entries inc.log))
    (matched₀ : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l₀ nm row inc)
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (four : HasFourTuple after.state) (wf : ConnectedRowWfWith laws matched after)
    (ready : PreparedRowReady iR iM eR eM row built len)
    (run : output.Conn.sent iR iM eR eM row built now = ok after) (core : SentCorePreserved row after)
    (cursor : SentCursor row built.plan after end_) (post : SentPost (bufLaw laws) row after built now end_)
    (clock : row.now = now) (dated : row.retrans.una_since.val ≤ now.val) (time : tx.t = now.val) (owes : row.owes = true)
    (start : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send.una.val ≤ built.plan.seq.val) :
    WindowWaits after (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) := by
  by_cases flight : after.send.una.val < after.send.max.val
  · exact .of_flight same four wf flight
  have := wf.una_le_next
  have := wf.next_le_max
  have idle : after.send.max = after.send.una := UScalar.eq_of_val_eq (by omega)
  have empty := carries_nothing cursor idle start
  obtain ⟨retrans, counted, -⟩ := sent_nothing run empty
  have waits (due : DataWaits (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)) : TcpLayerTopTimersWaits.Waits after :=
    Classical.not_not.mp fun none_ => TcpLayerNothingLeft.not_dataWaits same four wf (.inl none_) due
  have owing (due : TcpLayerTopTimersWaits.Waits after) : RowReadyOrDeferred after :=
    still_owed post owes wf.una_le_next wf.next_le_max idle due
  have rested (grown : Rested (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)) : Rested inc.agreed (entries inc.log) := by
    obtain ⟨past, -⟩ := TcpLayerNothingLeft.row_acked same four wf (Bool.and_eq_true_iff.mp grown.1).2 grown.2
    have := congrArg UScalar.val cursor.una
    have := congrArg UScalar.val core.send_iss_eq
    have := cursor.max_val
    have := ready.una_max
    have all : row.send.una = row.send.max := UScalar.eq_of_val_eq (by simp only [conn.Conn.send] at *; omega)
    have past : row.send.iss.val < row.send.una.val := by simp only [conn.Conn.send] at *; omega
    obtain ⟨-, una, nxt, acked, -⟩ := matched₀.snd_sync ready.live (all ▸ past)
    have syn := (Bool.and_eq_true_iff.mp grown.1).1
    rw [appendOwn_entries] at syn
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, acked.trans (decide_eq_true past)⟩, una.trans ((congrArg (UInt32.ofNat ·.val) all).trans nxt.symm)⟩
    rwa [SendStream.proj_append, show proj (entries [.entry (.sent tx more)]) = [.sent tx] from rfl,
      peerSyn_snoc_nonRx_keep _ (.sent tx) fun _ => nofun] at syn
  rw [appendOwn_agreed, appendOwn_entries] at waits rested ⊢
  have open_ (live : after.state ≠ .TimeWait) : row.state ≠ .TimeWait := fun over => live (by
    simp only [conn.Conn.state] at over ⊢
    rw [post.state_eq, over]
    split <;> rfl)
  have retried (live : after.state ≠ .TimeWait) (grown : Rested inc.agreed (entries inc.log ++ [.sent tx more]))
      (put : after.retrans.first_handoff = .Deferred) : after.retrans.retry_since.val ≤ after.now.val := by
    simp only [conn.Conn.retrans] at put ⊢
    rw [retrans] at put ⊢
    rw [core.now_eq]
    exact kept.retried (open_ live) (rested grown) put
  refine kept.append (fun live _ _ _ => ⟨open_ live, by simp only [conn.Conn.retrans]; rw [retrans]⟩)
    (fun live grown => by simp only [conn.Conn.send_cold, conn.Conn.retrans]; rw [counted, retrans]; exact kept.counted (open_ live) (rested grown))
    (fun due => .inl (owing (waits due.1)))
    (fun _ due _ from_ => textWaitsFrom_after_emit from_ run core cursor post owes start wf.una_le_next wf.next_le_max
      idle (waits due.1))
    (fun _ i e at_ _ => ?_) (fun i x m at_ _ => ?_) retried
    (fun live due put => .of_ready (owing (waits due.1)) put (retried live ⟨due.1.1, due.1.2.1⟩ put))
    fun live grown none_ => ?_
  · obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? at_)
    simp only [conn.Conn.retrans]
    rw [retrans]
    exact dated.trans_eq time.symm
  · cases List.mem_singleton.mp (List.mem_of_getElem? at_)
  · by_cases due : TcpLayerTopTimersWaits.Waits after
    case neg => exact .inl ⟨post.persist_eq.1 (.inl due), fun text => absurd (waits text.1) due⟩
    have window : after.send.window ≠ 0#u64 := RestedWith.window
      (by rw [appendOwn_agreed, appendOwn_entries]; exact grown) same four wf live
    rcases post.persist_eq.2 ⟨due, idle⟩ with ⟨kept_, -, -⟩ | armed
    · have old : RestedWith false inc.agreed (entries inc.log) := by
        have := congrArg UScalar.val cursor.una
        have past := (TcpLayerNothingLeft.row_acked same four wf (by
          rw [appendOwn_agreed, appendOwn_proto]; exact (Bool.and_eq_true_iff.mp grown.1.1).2) (by
          rw [appendOwn_agreed, appendOwn_proto]; exact grown.1.2)).1
        have := congrArg UScalar.val core.send_iss_eq
        refine ⟨rested grown.1, (TcpLayerTopDataArriveQuietResidual.zeroWindowRegime_of_row_snd_sync matched₀.snd_sync
          ready.live (open_ live) (by simp only [conn.Conn.send] at *; omega) ready.una_max).trans (decide_eq_false ?_)⟩
        rwa [conn.Conn.send, core.send_window_eq] at window
      exact (kept.timed (open_ live) old (by simpa only [conn.Conn.retrans, retrans] using none_)).of_frame
        (fun _ _ => owing due)
        (fun from_ => (congrArg UScalar.val core.now_eq) ▸ textWaitsFrom_after_emit from_ run core cursor post owes start
          wf.una_le_next wf.next_le_max idle due) kept_
    · refine .inr (.inl ?_)
      have most : TcpLayerTopTimersEmitRow.persistDelay after ≤ output.SWS_OVERRIDE_MS.val := by
        unfold TcpLayerTopTimersEmitRow.persistDelay
        rw [ite_eq_right window]
        exact Nat.min_le_right _ _
      have at_ : after.now.val = now.val := congrArg UScalar.val (core.now_eq.trans clock)
      simp only [conn.Conn.timers]
      omega

end TcpLayerTopTimersRowEmitResidual
