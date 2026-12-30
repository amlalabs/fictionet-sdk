import FictionetLayerTcp
import Library
import TcpLayer.Effect.Output.EmptySeq

/-! # `Conn::queue_active_reset`, the one place proofs read it

`queue_active_reset` builds and stores `Reset.Owed` with `<SEQ=SND.NXT><CTL=RST>` at `emptySeqOf`,
carrying timestamps if agreed. `queue_active_reset_eq` is the only proof that
unfolds `user.Conn.queue_active_reset`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

/-- Stamps pair selected by `queue_active_reset`. -/
def activeResetStamps (stamps : conn.Stamps) : Result (conn.Stamps × Bool) :=
  match stamps with
  | .Off => ok (conn.Stamps.Off, false)
  | .On => ok (conn.Stamps.On, true)

/-- Effect lemma for `Conn::queue_active_reset`. -/
theorem queue_active_reset_eq (row : conn.Conn B E) :
    user.Conn.queue_active_reset bufferRef bufferMut runsRef runsMut row = (do
      let tos ← lift (row.settings.tos &&& 252#u8)
      let (stamps, present) ← activeResetStamps row.incarnation.agreed.stamps
      let ts ← if present then
        conn.Conn.tx_tsval bufferRef bufferMut runsRef runsMut
          { row with incarnation.agreed.stamps := stamps }
        else ok 0#u32
      if row.incarnation.send.max > row.incarnation.send.iss then
        let sequence ← seq.wire (emptySeqOf row.incarnation.send)
        ok { row with
          incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps } },
          reset := .Owed row.incarnation.ends sequence tos row.settings.hop_limit present ts 0#u32 }
      else
        ok { row with
          incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps } },
          reset := .Owed row.incarnation.ends 0#u32 tos row.settings.hop_limit present ts 0#u32 }) := by
  unfold user.Conn.queue_active_reset activeResetStamps
  simp only [empty_seq_eq, bind_ok]
  rfl

omit bufferRef bufferMut runsRef runsMut in
/-- The reset it queues leaves the type of service octet and what was sent. -/
theorem queue_active_reset_keeps {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row queued : conn.Conn B E} (queue : user.Conn.queue_active_reset iR iM eR eM row = ok queued) :
    queued.settings.tos = row.settings.tos ∧ queued.incarnation.send = row.incarnation.send := by
  rw [queue_active_reset_eq] at queue
  iterate 3 obtain ⟨_, -, queue⟩ := Library.bind_ok_inv queue
  split at queue
  · obtain ⟨_, -, queue⟩ := Library.bind_ok_inv queue
    cases Library.ok_inj queue; exact ⟨rfl, rfl⟩
  · cases Library.ok_inj queue; exact ⟨rfl, rfl⟩

/-- `Conn::queue_active_reset` when timestamps were not agreed. -/
theorem queue_active_reset_off_eq (row : conn.Conn B E)
    (hoff : row.incarnation.agreed.stamps = .Off) :
    user.Conn.queue_active_reset bufferRef bufferMut runsRef runsMut row = (do
      let tos ← lift (row.settings.tos &&& 252#u8)
      let sequence ← if row.incarnation.send.max > row.incarnation.send.iss then
        seq.wire (emptySeqOf row.incarnation.send) else ok 0#u32
      ok { row with
        incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := .Off } },
        reset := .Owed row.incarnation.ends sequence tos row.settings.hop_limit false 0#u32 0#u32 }) := by
  rw [queue_active_reset_eq, hoff]
  simp only [activeResetStamps, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt : row.incarnation.send.max > row.incarnation.send.iss
  · simp only [hgt, ↓reduceIte]
  · simp only [hgt, ↓reduceIte, bind_ok]

/-- `Conn::queue_active_reset` when timestamps were agreed. -/
theorem queue_active_reset_on_eq (row : conn.Conn B E)
    (hon : row.incarnation.agreed.stamps = .On) :
    user.Conn.queue_active_reset bufferRef bufferMut runsRef runsMut row = (do
      let tos ← lift (row.settings.tos &&& 252#u8)
      let ts ← conn.Conn.tx_tsval bufferRef bufferMut runsRef runsMut
        { row with incarnation.agreed.stamps := .On }
      let sequence ← if row.incarnation.send.max > row.incarnation.send.iss then
        seq.wire (emptySeqOf row.incarnation.send) else ok 0#u32
      ok { row with
        incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := .On } },
        reset := .Owed row.incarnation.ends sequence tos row.settings.hop_limit true ts 0#u32 }) := by
  rw [queue_active_reset_eq, hon]
  simp only [activeResetStamps, lift, bind_ok, uncurry_apply_pair, ↓reduceIte]
  congr 1; funext ts
  by_cases hgt : row.incarnation.send.max > row.incarnation.send.iss
  · simp only [hgt, ↓reduceIte]
  · simp only [hgt, ↓reduceIte, bind_ok]

end TcpEffect
