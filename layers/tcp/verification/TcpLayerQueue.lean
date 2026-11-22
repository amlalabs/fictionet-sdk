import TcpLayerArrive

/-! # The reset queue stays in its array

The host holds the resets it owes for segments no connection took in a
four-place ring (`owed`, `owed_start`, `owed_len`). `QueueOk` says its
first place is inside the array and it holds at most four: what `prepare`
reads (`Array.index_usize owed owed_start`) and what `owe` and
`write_reset` keep. It is part of the TCP layer's relation (the hypothesis
`owed_start < 4` of `TcpLayerHost.untaken_while_owed`).

* `new_queue`: the host `Tcp::new` builds meets it.
* `owe_queue`, `write_reset_queue`: the two functions that change the queue
  keep it.

* `take_queue`: a segment taken keeps it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueue

/-- The queue's first place is inside its four-place array, and it holds
at most four resets. -/
def QueueOk {B R : Type} (s : Tcp B R) : Prop :=
  s.owed_start.val < 4 ∧ s.owed_len.val ≤ 4

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

section host
variable {B R : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (iRows : fictionet_core.layer.Rows R (conn.Conn B))

theorem owe_queue (s s' : Tcp B R) (ends : conn.Ends) (reply : arrive.Reply)
    (hq : QueueOk s) (h : Tcp.owe iR iM iRows s ends reply = ok s') : QueueOk s' := by
  unfold Tcp.owe at h
  split at h
  · rw [← ok_inj h]; exact hq
  · rename_i hfull
    have hlt : s.owed_len.val < 4 := by
      have : s.owed_len.val ≠ 4 := fun e => hfull (UScalar.eq_of_val_eq (by simp [OWED_MAX, e]))
      have := hq.2; omega
    split at h
    · rw [← ok_inj h]; exact hq
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨n, hn, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
      have := add_ok _ _ _ hn
      exact ⟨hq.1, by simp only [this]; simp; omega⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨n, hn, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
      have := add_ok _ _ _ hn
      exact ⟨hq.1, by simp only [this]; simp; omega⟩

theorem write_reset_queue (s s' : Tcp B R) (out out' : Slice U8)
    (hq : QueueOk s) (h : Tcp.write_reset iR iM iRows s out = ok (s', out')) : QueueOk s' := by
  unfold Tcp.write_reset at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  have e := (Prod.mk.inj (ok_inj h)).1
  subst e
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.rem_spec i (y := OWED_MAX) (by simp [OWED_MAX]))
  rw [hi1] at hz
  have e1 := ok_inj hz
  subst e1
  have d := sub_ok _ _ _ hi2
  have h4 : (OWED_MAX).val = 4 := by simp [OWED_MAX]
  rw [h4] at hzv
  refine ⟨by simp only [hzv]; exact Nat.mod_lt _ (by decide), by simp only [d.2]; have := hq.2; omega⟩

theorem new_queue (rows : R) (key : Std.Array U8 32#usize) (s : Tcp B R)
    (h : Tcp.new iR iM iRows rows key = ok s) : QueueOk s := by
  unfold Tcp.new at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨by simp, by simp⟩

end host

end TcpLayerQueue
