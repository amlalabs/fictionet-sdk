import FictionetLayerTcp.Groups.Prepared
import Library

/-! # `Tcp::queue_owed`, the one place proofs read it

`queue_owed` puts an owed control segment (a cookie `<SYN,ACK>`) at the tail
of the owed ring, when the ring has room: it writes the slot `owed_start +
owed_len` (wrapped once past the ring's end), counts one more entry and
answers `true`. A full ring is left as it was (but for the write-back of the
borrow) and the call answers `false`.

The call has two outcomes, so it is stated as `QueueOwedRun` (`full`,
`queued`) with `queue_owed_effect`, the iff. It is the only proof that
unfolds `Tcp.queue_owed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The ring slot after the tail at `at_` in a ring of `size` slots: `at_`, or
`at_ - size` once past the end. -/
def wrapAt (at_ size : Usize) : Result Usize :=
  if at_ >= size then at_ - size else ok at_

/-- A run of `Tcp::queue_owed`, one constructor per outcome. -/
inductive QueueOwedRun (s : Tcp M Bf Rn Rw Ow) (owed : Owed) : Bool × Tcp M Bf Rn Rw Ow → Prop
  /-- The ring is full: nothing is queued. -/
  | full {places : Slice Owed} {back : Slice Owed → Ow}
      (asMut : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back))
      (noRoom : Slice.len places ≤ s.owed_len) :
      QueueOwedRun s owed (false, { s with owed := back places })
  /-- The ring has room: `owed` is written at the tail and counted. -/
  | queued {places places1 : Slice Owed} {back : Slice Owed → Ow} {tail slot len : Usize}
      (asMut : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back))
      (room : s.owed_len < Slice.len places)
      (sum : s.owed_start + s.owed_len = ok tail)
      (wrap : wrapAt tail (Slice.len places) = ok slot)
      (write : Slice.update places slot owed = ok places1)
      (grow : s.owed_len + 1#usize = ok len) :
      QueueOwedRun s owed (true, { s with owed := back places1, owed_len := len })

/-- The effect lemma of `Tcp::queue_owed`. -/
theorem queue_owed_effect (s : Tcp M Bf Rn Rw Ow) (owed : Owed) (r : Bool × Tcp M Bf Rn Rw Ow) :
    Tcp.queue_owed mem s owed = ok r ↔ QueueOwedRun mem s owed r := by
  unfold Tcp.queue_owed
  constructor
  · intro run
    obtain ⟨places, back, asMut, run⟩ := Library.bind_pair_ok_inv run
    by_cases noRoom : s.owed_len >= Slice.len places
    · simp only [noRoom, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .full asMut noRoom
    · simp only [noRoom, ↓reduceIte] at run
      obtain ⟨tail, sum, run⟩ := Library.bind_ok_inv run
      obtain ⟨slot, wrap, run⟩ := Library.bind_ok_inv run
      obtain ⟨places1, write, run⟩ := Library.bind_ok_inv run
      obtain ⟨len, grow, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .queued asMut (by simpa using noRoom) sum wrap write grow
  · intro run
    cases run with
    | full asMut noRoom =>
      rw [asMut, Library.bind_ok_pair]
      simp only [show s.owed_len >= Slice.len _ from noRoom, ↓reduceIte]
    | queued asMut room sum wrap write grow =>
      rw [asMut, Library.bind_ok_pair]
      simp only [show ¬ (s.owed_len >= Slice.len _) from by simpa using room, ↓reduceIte, sum,
        bind_ok]
      unfold wrapAt at wrap
      simp only [wrap, bind_ok, write, grow]

/-- `queue_owed` reads and writes only the owed ring: on a host with other rows it answers
as on the host itself, with those rows. -/
theorem queue_owed_rows (s : Tcp M Bf Rn Rw Ow) (R : Rw) (owed : Owed) :
    Tcp.queue_owed mem { s with rows := R } owed =
      (do let r ← Tcp.queue_owed mem s owed; ok (r.1, { r.2 with rows := R })) := by
  unfold Tcp.queue_owed
  cases mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed with
  | ok pb =>
    obtain ⟨places, back⟩ := pb
    simp only [bind_ok]
    split
    · rfl
    · cases s.owed_start + s.owed_len with
      | ok tail =>
        simp only [bind_ok]
        cases (if tail >= Slice.len places then tail - Slice.len places else ok tail) with
        | ok slot =>
          simp only [bind_ok]
          cases Slice.update places slot owed with
          | ok p1 =>
            simp only [bind_ok]
            cases s.owed_len + 1#usize with
            | ok len => rfl
            | fail e => rfl
            | div => rfl
          | fail e => rfl
          | div => rfl
        | fail e => rfl
        | div => rfl
      | fail e => rfl
      | div => rfl
  | fail e => rfl
  | div => rfl

end TcpEffect
