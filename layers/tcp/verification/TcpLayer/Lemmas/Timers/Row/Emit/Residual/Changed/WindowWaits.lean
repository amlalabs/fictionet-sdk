import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.NothingLeft.RowAcked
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

theorem windowWaits_after_emit (kept : WindowWaits row inc.agreed (entries inc.log))
    (matched₀ : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l₀ nm row inc)
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (four : HasFourTuple after.state) (wf : ConnectedRowWfWith laws matched after)
    (ready : PreparedRowReady iR iM eR eM row built len)
    (run : output.Conn.sent iR iM eR eM row built now = ok after) (core : SentCorePreserved row after)
    (cursor : SentCursor row built.plan after end_) (post : SentPost (bufLaw laws) row after built now end_)
    (dated : row.retrans.una_since.val ≤ now.val) (time : tx.t = now.val) (owes : row.owes = true)
    (start : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send.una.val ≤ built.plan.seq.val) :
    WindowWaits after (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) := by
  by_cases flight : after.send.una.val < after.send.max.val
  · exact .of_flight same four wf flight
  have := wf.una_le_next
  have := wf.next_le_max
  have idle : after.send.max = after.send.una := UScalar.eq_of_val_eq (by omega)
  have empty : ¬ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := fun some_ => by
    have := start some_
    have : end_.val ≠ built.plan.seq.val := fun same => cursor.end_ne.mpr some_ (UScalar.eq_of_val_eq same)
    have := cursor.end_val
    have := congrArg UScalar.val cursor.una
    have := cursor.max_val
    simp only [conn.Conn.send] at *
    omega
  obtain ⟨retrans, counted, persist⟩ := TcpLayerTopTimersWaits.sent_empty run
    (UScalar.eq_of_val_eq (by have := fun some_ => empty (.inl some_); simp at this ⊢; omega))
    (Classical.not_not.mp fun some_ => empty (.inr some_))
  have waits (due : DataWaits (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)) : TcpLayerTopTimersWaits.Waits after :=
    Classical.not_not.mp fun none_ => TcpLayerNothingLeft.not_dataWaits same four wf (.inl none_) due
  have owing (due : TcpLayerTopTimersWaits.Waits after) : RowReadyOrDeferred after := by
    refine .inl ((post.owes_kept ?_).trans owes)
    exact due.elim (fun text => .inr (.inr (.inr (.inr (.inr (.inr ⟨text, UScalar.eq_of_val_eq (by
      have := congrArg UScalar.val idle; simp only [conn.Conn.send] at *; omega)⟩)))))) fun fin => .inr (.inl fin)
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
    simp only [conn.Conn.retrans, conn.Conn.now] at put ⊢
    rw [retrans] at put ⊢
    rw [core.now_eq]
    exact kept.retried (open_ live) (rested grown) put
  refine kept.append (fun live _ _ _ => ⟨open_ live, by simp only [conn.Conn.retrans]; rw [retrans]⟩)
    (fun live grown => by simp only [conn.Conn.send_cold, conn.Conn.retrans]; rw [counted, retrans]; exact kept.counted (open_ live) (rested grown))
    (fun due => .inl (owing (waits due.1)))
    (fun _ due _ from_ => from_.of_frame (fun _ => owing (waits due.1)) (congrArg UScalar.val core.now_eq).ge
      post.ecn_hold_kept (congrArg UScalar.val (post.retransmit_kept_empty
        (Classical.not_not.mp fun moved => empty (cursor.end_ne.mp moved)))).ge
      (persist (waits due.1) idle) (by simp only [conn.Conn.retrans]; rw [retrans])
      (by simp only [conn.Conn.retrans]; rw [retrans]))
    (fun _ i e at_ _ => ?_) (fun i x m at_ _ => ?_) retried
    fun live due put => .of_ready (owing (waits due.1)) put (retried live ⟨due.1.1, due.1.2.1⟩ put)
  · obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? at_)
    simp only [conn.Conn.retrans]
    rw [retrans]
    exact dated.trans_eq time.symm
  · cases List.mem_singleton.mp (List.mem_of_getElem? at_)

end TcpLayerTopTimersRowEmitResidual
