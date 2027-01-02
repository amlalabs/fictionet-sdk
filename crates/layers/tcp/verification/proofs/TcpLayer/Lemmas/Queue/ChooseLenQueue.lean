import TcpLayer.Effect.SliceUpdate
import Pool
import FictionetLayerTcp
import RfcRefines
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Lemmas.Timers.ColdWalk.Keeps
import TcpLayer.Lemmas.Queue.OwedKeeps

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueue

open TcpLayerTopInv (OwedRing owedAt ringAt)

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

/-! # The queue of owed replies stays in its storage

`OwedRing` says the queue's first place is inside the caller's memory and it
holds at most as many replies as that has places. Queuing a reply keeps it
(`queue_owed_queue`), and so does `prepare` (`choose_len_queue`), which
changes the queue only by queuing the resets of aborted connections. -/

section host
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

/-- Queuing an owed segment (`Tcp::queue_owed`) keeps the ring in its arena. -/
theorem queue_owed_queue (s : Tcp M Bf Rn Rw Ow) (o : Owed) (r : Bool × Tcp M Bf Rn Rw Ow)
    (h : Tcp.queue_owed mem s o = ok r) (hq : OwedRing lw s) : OwedRing lw r.2 := by
  obtain ⟨back, hm, hback⟩ := lw.as_mut s.owed
  have keep : ∀ x : Slice Owed, x.length = (lw.view s.owed).length → ∀ n : Usize,
      n.val ≤ (lw.view s.owed).length →
      OwedRing lw { s with owed := back x, owed_len := n } := by
    intro x hx n hn
    constructor <;> dsimp only <;> rw [hback x hx, hx]
    exacts [hq.start_lt, hn]
  cases (TcpEffect.queue_owed_effect mem s o r).mp h with
  | full asMut _ =>
    rw [hm] at asMut
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj asMut)
    subst e1 e2
    exact keep _ rfl _ hq.len_le
  | queued asMut room _ _ write grow =>
    rw [hm] at asMut
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj asMut)
    subst e1 e2
    have hlt : s.owed_len.val < (lw.view s.owed).length := by
      have : s.owed_len.val < (Slice.len (lw.view s.owed)).val := room
      rw [Slice.len_val] at this
      exact this
    have := add_ok _ _ _ grow
    exact keep _ (update_len write) _ (by simp only [this]; simp; omega)

theorem owe_with_ts_queue (s s' : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (reply : arrive.Reply)
    (tos : U8) (hop : Option U8) (ts_present : Bool) (ts_val ts_ecr : U32)
    (h : Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok s')
    (hq : OwedRing lw s) : OwedRing lw s' := by
  rcases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop ts_present ts_val ts_ecr s').mp h with
    _ | _ | ⟨_, q⟩ | ⟨_, q⟩
  · exact hq
  · exact ⟨hq.start_lt, hq.len_le⟩
  all_goals exact queue_owed_queue lw _ _ _ ((TcpEffect.queue_owed_effect mem _ _ _).mpr q) hq

theorem step_clock_queue (s s' : Tcp M Bf Rn Rw Ow) (now t : U64)
    (hq : OwedRing lw s) (h : Tcp.step_clock mem s now = ok (t, s')) : OwedRing lw s' := by
  rw [TcpLayerStepClock.step_clock_ite] at h
  split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨hq.start_lt, hq.len_le⟩)

/-- `OwedRing` reads only the owed ring, and owing a reply keeps it. -/
theorem queue_owed_only : OwedOnly mem (OwedRing lw) where
  frame := fun s s' hq h1 h2 h3 _ => by
    constructor <;> rw [h1] <;> (try rw [h2]) <;> (try rw [h3])
    exacts [hq.start_lt, hq.len_le]
  owe := fun h hq => owe_with_ts_queue lw _ _ _ _ _ _ _ _ _ h hq

theorem choose_rows_cold_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) reply o s'
    (hq : OwedRing lw s) (h : Tcp.choose_rows_cold mem s now reply = ok (o, s')) : OwedRing lw s' :=
  choose_rows_cold_keeps (queue_owed_only lw) s now reply o s' hq h

theorem choose_len_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : OwedRing lw s) (h : Tcp.choose_len mem s now = ok (o, s')) : OwedRing lw s' :=
  choose_len_keeps (queue_owed_only lw) s now o s' hq h

end host
end TcpLayerQueue
