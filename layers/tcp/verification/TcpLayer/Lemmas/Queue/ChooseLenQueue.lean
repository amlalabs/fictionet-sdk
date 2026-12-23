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

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

/-! # The reset queue stays in its arena

The host holds the resets it owes for segments no connection took in a
ring on the owed arena (`owed`, `owed_start`, `owed_len`): the caller's
memory, read through `AsRef` and written through `AsMut` (`Memory`'s
`Owed`). `QueueOk` says the ring's first place is inside the arena and it
holds at most as many resets as the arena has places: what `prepare` reads
(`Slice.index_usize` at `owed_start`) and what `owe` and `take_owed` keep.
The arena is read and written in place as `PoolProofs.Lawful` says (both
traits show the same slice, and a slice of that length written back is
stored), the one fact of the caller's memory the host needs.

`QueueOk` is part of the TCP layer's relation: every call of the host that
changes its state keeps it.

* `new_queue`: the host `Tcp::new` builds meets it (`Tcp::new` refuses an
  owed arena with no place).
* `owe_queue`, `take_owed_queue`: the two functions that change the queue
  keep it.
* Every other function leaves the queue as it was or changes it only
  through those two: `write_reset_queue`, `write_chosen_queue`,
  `unsent_chosen_queue`, `deferred_chosen_queue` (`emit`, `unsent` and
  `deferred`); `choose_len_queue` (`prepare`, through
  `TcpLayerQueue.choose_len_keeps`: `HostOk` reads only the owed ring,
  `queue_owed_only`);
  `take_queue`, `report_queue`, `arrive_queue` (`arrive`). -/

-- Close a leaf whose state is the host `hq` is about, with only its rows,
-- turn, built segment or choice changed: `finp` for `h : ok r = ok (_, s')`,
-- `finq` for `h : ok r = ok (s', _)`, `fins` for `h : ok r = ok s'`.
set_option hygiene false in
macro "finp" : tactic => `(tactic| (rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq))
set_option hygiene false in
macro "fins" : tactic => `(tactic| (have e := ok_inj h; subst e; exact hq))

theorem update_len {α : Type} {v v' : Slice α} {i : Usize} {x : α}
    (h : Slice.update v i x = ok v') : v'.length = v.length := by
  by_cases hb : i.val < v.length
  · obtain ⟨w, hw, e⟩ := ok_of_spec (Slice.update_spec v i x hb)
    rw [hw] at h
    rw [← ok_inj h, e]
    simp
  · unfold Slice.update at h
    have : v.val[i.val]? = none := List.getElem?_eq_none (by simpa [Slice.length] using hb)
    rw [this] at h
    exact absurd h fail_not_ok

theorem after_lt {a size r : Usize} (h : after a size = ok r) (hs : a.val < size.val) :
    r.val < size.val := by
  simp only [TcpEffect.after_eq] at h
  obtain ⟨i, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    exact hlt
  · rw [← ok_inj h]
    have h0 : (0#usize).val = 0 := by simp
    omega

section host
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

/-- The ring's first place is inside the owed arena `owed`, and the ring
holds at most as many resets as the arena has places. -/
abbrev QueueOk (owed : Ow) (start len : Usize) : Prop :=
  start.val < (lw.view owed).length ∧ len.val ≤ (lw.view owed).length

/-- The queue of the host `s`. -/
abbrev HostOk (s : Tcp M Bf Rn Rw Ow) : Prop := QueueOk lw s.owed s.owed_start s.owed_len

theorem ite_ok {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α}
    (h : (if p then a else b) = ok r) (ha : a = ok r → P) (hb : b = ok r → P) : P := by
  split at h
  · exact ha h
  · exact hb h

/-- Queuing an owed segment (`Tcp::queue_owed`) keeps the ring in its arena. -/
theorem queue_owed_queue (s : Tcp M Bf Rn Rw Ow) (o : Owed) (r : Bool × Tcp M Bf Rn Rw Ow)
    (h : Tcp.queue_owed mem s o = ok r) (hq : HostOk lw s) : HostOk lw r.2 := by
  obtain ⟨back, hm, hback⟩ := lw.as_mut s.owed
  have keep : ∀ x : Slice Owed, x.length = (lw.view s.owed).length → ∀ n : Usize,
      n.val ≤ (lw.view s.owed).length →
      QueueOk lw (back x) s.owed_start n := by
    intro x hx n hn
    unfold QueueOk
    rw [hback x hx, hx]
    exact ⟨hq.1, hn⟩
  cases (TcpEffect.queue_owed_effect mem s o r).mp h with
  | full asMut _ =>
    rw [hm] at asMut
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj asMut)
    subst e1 e2
    exact keep _ rfl _ hq.2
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
    (hq : HostOk lw s) : HostOk lw s' := by
  rcases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop ts_present ts_val ts_ecr s').mp h with
    _ | _ | ⟨_, q⟩ | ⟨_, q⟩
  · exact hq
  · exact hq
  all_goals exact queue_owed_queue lw _ _ _ ((TcpEffect.queue_owed_effect mem _ _ _).mpr q) hq

theorem take_owed_queue (s s' : Tcp M Bf Rn Rw Ow) (o : Owed)
    (hq : HostOk lw s) (h : Tcp.take_owed mem s = ok (o, s')) : HostOk lw s' := by
  simp only [TcpEffect.Tcp.take_owed_eq] at h
  obtain ⟨places, hp, h⟩ := bind_ok_inv h
  rw [lw.as_ref] at hp
  have e := ok_inj hp
  subst e
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  have hd' := sub_ok _ _ _ hd
  have hs : s.owed_start.val < (Slice.len (lw.view s.owed)).val := by
    rw [Slice.len_val]; exact hq.1
  have ha' := after_lt ha hs
  rw [Slice.len_val] at ha'
  split at h <;> (
    have e := (Prod.mk.inj (ok_inj h)).2
    subst e
    exact ⟨ha', by dsimp only; rw [hd'.2]; have := hq.2; omega⟩)

theorem step_clock_queue (s s' : Tcp M Bf Rn Rw Ow) (now t : U64)
    (hq : HostOk lw s) (h : Tcp.step_clock mem s now = ok (t, s')) : HostOk lw s' := by
  rw [TcpLayerStepClock.step_clock_ite] at h
  split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact hq)

/-- `HostOk` reads only the owed ring, and owing a reply keeps it. -/
theorem queue_owed_only : OwedOnly mem (HostOk lw) where
  frame := fun s s' hq h1 h2 h3 _ => by
    show QueueOk lw s'.owed s'.owed_start s'.owed_len
    rw [h1, h2, h3]; exact hq
  owe := fun h hq => owe_with_ts_queue lw _ _ _ _ _ _ _ _ _ h hq

theorem choose_rows_cold_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.choose_rows_cold mem s now = ok (o, s')) : HostOk lw s' :=
  choose_rows_cold_keeps (queue_owed_only lw) s now o s' hq h

theorem choose_len_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.choose_len mem s now = ok (o, s')) : HostOk lw s' :=
  choose_len_keeps (queue_owed_only lw) s now o s' hq h

end host
end TcpLayerQueue
