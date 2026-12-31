import DnsSockets.Connections

/-! # What `AnswersConnection` refuses

The server here says each message back. The client wrote the messages `[1]` and `[2]`. The program that writes both replies passes
(`right_passes`). Refused are the ones that take the first message and write no reply (`lost_refuted`) or a part of it (`cut_refuted`), that
write the replies in the wrong order (`swapped_refuted`), one of them twice (`twice_refuted`), or a reply of another connection
(`other_refuted`). -/

open Aeneas Aeneas.Std
open DnsResponderRun

set_option autoImplicit false

namespace DnsSockets.WrongConnections

/-- What the client wrote, which is what the program has to write too. -/
def both : List U8 := [0#u8, 1#u8, 1#u8, 0#u8, 1#u8, 2#u8]

/-- What the server says to a message. -/
def Echoes (message : Dns.Bytes) (reply : Option Dns.Bytes) : Prop := reply = some message

theorem right_passes : AnswersConnection Echoes both both 6 :=
  ⟨[[1], [2]], [some [1], some [2]], .cons rfl (.cons rfl .nil), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- What such a program wrote is a start of what the client wrote, and is as long as what it took, or longer. -/
theorem wrote_of {wrote : List U8} {taken : Nat} (answers : AnswersConnection Echoes both wrote taken) :
    wireOf wrote <+: wireOf both ∧ taken ≤ (wireOf wrote).length := by
  obtain ⟨messages, replies, says_, asked, wrote, taken⟩ := answers
  obtain rfl : messages.map some = replies :=
    List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.mpr (says_.imp fun _ _ is => is.symm)
  rw [wrote]
  simpa [List.filterMap_map] using ⟨asked, taken⟩

theorem lost_refuted : ¬ AnswersConnection Echoes both [] 3 := fun answers => absurd (wrote_of answers) (by decide +kernel)

theorem cut_refuted : ¬ AnswersConnection Echoes both [0#u8, 1#u8] 3 := fun answers => absurd (wrote_of answers) (by decide +kernel)

theorem swapped_refuted : ¬ AnswersConnection Echoes both [0#u8, 1#u8, 2#u8, 0#u8, 1#u8, 1#u8] 6 :=
  fun answers => absurd (wrote_of answers) (by decide +kernel)

theorem twice_refuted : ¬ AnswersConnection Echoes both [0#u8, 1#u8, 1#u8, 0#u8, 1#u8, 1#u8] 3 :=
  fun answers => absurd (wrote_of answers) (by decide +kernel)

theorem other_refuted : ¬ AnswersConnection Echoes both [0#u8, 1#u8, 3#u8] 3 := fun answers => absurd (wrote_of answers) (by decide +kernel)

end DnsSockets.WrongConnections
