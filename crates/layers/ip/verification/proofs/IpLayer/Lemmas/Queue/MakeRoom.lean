import IpLayer.Inv.Roomy
import IpLayer.Lemmas.Queue.Grow
import IpLayer.Lemmas.Queue.WholeMessages

/-! # Room for one more message

`reply_room`, `timeout_room`: `Icmp::make_room` for a message with a place. A reply leaves the octets of the Time Exceeded messages
free, and a Time Exceeded may take them. Either the message has room, or the memory refused the one request made for it
(`Refuses`): a reply can be refused only when the octets there from the start are too few for the messages, a Time Exceeded only behind as many messages
as there are reassembly slots. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip.Host.Whole (wholeMessage)

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {held : List OwedMessage} {data : Nat} {refused : List Machines.Storage.Refusal}

/-- The memory of `q` may refuse `no`, a request for `needs` octets more. -/
structure Refuses (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (needs : Nat)
    (no : Machines.Storage.Refusal) : Prop where
  grows : mem.MESSAGE_BYTES_GROW = ok true
  asked : no.asked ≤ min q.limit.val (max (no.had + needs) (2 * no.had))

/-- What `Icmp::make_room` leaves of a ring that owes `fs`, asked for one more message of `len` octets: `q'`, with `room` for it
or not. -/
inductive RoomAsked (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (fs : List StackBoundary.Frame) (kept len : Nat) :
    Bool → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop
  | room {q'} (same : SameQueue mem [] q q') (room : HasRoom mem q' fs len) : RoomAsked mem q fs kept len true q'
  | refused {q' no} (same : SameQueue mem [no] q q') (owes : Owes mem q' fs) (refuses : Refuses mem q (kept + len) no) :
      RoomAsked mem q fs kept len false q'

/-- `Icmp::make_room` where all octets there can be are enough, and a message with room keeps the queue packed. -/
private theorem room_made (laws : MemLaws mem) (holds : Holds mem q held) (roomy : Roomy mem q data refused)
    (place : q.len.val < q.count.val) {kept len : Usize} (most : kept.val + octets held + len.val ≤ q.limit.val)
    (takes : ∀ {bytes : Mb}, size mem q.bytes ≤ size mem bytes → kept.val + octets held + len.val ≤ size mem bytes →
      Takes mem { q with bytes } held len.val) :
    ∃ room q', icmp.Icmp.make_room mem q kept len = ok (room, q') ∧
      RoomAsked mem q (held.flatMap OwedMessage.frames) kept.val len.val room q' ∧
      (room = false → size mem q.bytes < kept + octets held + len) := by
  obtain ⟨bytes, run, holds', asked⟩ := make_room_spec laws holds kept len (roomy.size.imp_left And.left)
  refine ⟨_, _, run, ?_⟩
  rcases asked with ⟨enough, same⟩ | ⟨few, long, no⟩
  · rw [Nat.min_eq_right most] at enough
    rw [decide_eq_true enough]
    exact ⟨.room ⟨rfl, rfl, rfl, rfl, same⟩ ⟨held, holds', rfl, place, by simp only []; omega, takes same.size enough⟩, nofun⟩
  · rw [decide_eq_false (by rw [long]; exact Nat.not_le.mpr few)]
    refine ⟨.refused ⟨rfl, rfl, rfl, rfl, no⟩ ⟨held, holds', rfl⟩ ⟨?_, ?_⟩, fun _ => few⟩
    · exact (roomy.size.resolve_right fun all => absurd (most.trans all) (Nat.not_le.mpr few)).1
    · have := holds.octets_le
      simp only [growth]
      omega

variable {fs : List StackBoundary.Frame}

/-- A reply. -/
theorem reply_room (laws : MemLaws mem) (owes : Owes mem q fs) (roomy : Roomy mem q data refused) (below : q.most.val ≤ q.count.val)
    (place : q.len.val < q.most.val) {len : Usize} (short : len.val ≤ data + 40) :
    ∃ room q', icmp.Icmp.make_room mem q q.kept len = ok (room, q') ∧ RoomAsked mem q fs q.kept.val len.val room q' ∧
      (room = false → (∃ f ∈ fs, wholeMessage f = false) ∨ 4 * 576 < (fs.map (·.bytes.length)).sum + len.val) := by
  obtain ⟨held, holds, rfl⟩ := owes
  have long := roomy.longest (Nat.zero_lt_of_lt place)
  have packed := holds.packed
  have place' : (held.map (·.bytes.length)).length < q.most.val := by simpa [holds.held_len] using place
  have most := packed.reply_fits place' (long ▸ short)
  rw [long, ← roomy.kept, ← roomy.limit] at most
  obtain ⟨room, q', run, made, few⟩ := room_made laws holds roomy (place.trans_le below) most fun longer enough =>
    (packed.grown longer).reply place' (long ▸ short) (by rw [long, ← roomy.kept]; exact enough)
  refine ⟨room, q', run, made, fun no => or_iff_not_imp_left.mpr fun cut => ?_⟩
  have few := few no
  rw [octets_whole holds.sound (by simpa using cut)]
  rcases roomy.size with ⟨_, first⟩ | all
  · omega
  · exact absurd (most.trans all) (Nat.not_le.mpr few)

/-- A Time Exceeded. -/
theorem timeout_room (laws : MemLaws mem) (owes : Owes mem q fs) (roomy : Roomy mem q data refused)
    (some_ : 0 < q.most.val) (below : q.most.val ≤ q.count.val) (place : q.len.val < q.count.val) {len : Usize}
    (short : len.val ≤ errorLong (data + 40)) :
    ∃ room q', icmp.Icmp.make_room mem q 0#usize len = ok (room, q') ∧ RoomAsked mem q fs 0 len.val room q' ∧
      (room = false → q.count.val - q.most.val ≤ q.len.val) := by
  obtain ⟨held, holds, rfl⟩ := owes
  have long := roomy.longest some_
  have packed := holds.packed
  have held_ := holds.held_len
  have place' : (held.map (·.bytes.length)).length < q.most.val + (q.count.val - q.most.val) := by simp; omega
  have most := packed.timeout_fits place' (long ▸ short)
  rw [long, ← roomy.kept, ← roomy.limit, ← Nat.zero_add (List.sum _)] at most
  obtain ⟨room, q', run, made, few⟩ := room_made laws holds roomy place (kept := 0#usize) most fun longer _ =>
    (packed.grown longer).timeout (long ▸ short)
  refine ⟨room, q', run, made, fun no => Nat.le_of_not_lt fun early => ?_⟩
  have few : size mem q.bytes < 0 + octets held + len.val := few no
  rw [Nat.zero_add] at few
  exact absurd (packed.timeout_early (by simpa [held_] using early) (long ▸ short)) (Nat.not_le.mpr few)

end IpLayerQueue
