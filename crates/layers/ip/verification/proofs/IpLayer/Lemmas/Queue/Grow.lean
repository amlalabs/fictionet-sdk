import IpLayer.Lemmas.Queue.Octets
import FictionetLayerIp.Groups.icmp_Icmp_make_room

/-! # The queue's octets grow

`make_room_spec`: whatever the memory answers, `Icmp::make_room` leaves the messages, their order and the free places. It asks
once, and only for a message without room. Then the message has room, or the queue has all the octets it can have, or the request
was refused: the octets are as many as before, and the refusal is on record. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open Ip.Calls (refused)

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {held : List OwedMessage}

/-- What `Icmp::grow` asks for, where one more message of `len` needs its octets beside `kept` free ones. -/
def growth (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (held : List OwedMessage) (kept len had : Nat) : Nat :=
  min q.limit.val (max (kept + octets held + len) (2 * had))

/-- What becomes of the memory `before` when one more message of `len` is to have room beside `kept` free octets: `after` has room
for it, or all the octets there can be, and nothing was refused; or it is as long as before and refused `growth`. -/
def Asked (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (held : List OwedMessage) (kept len : Nat) (after : Mb) : Prop :=
  min q.limit.val (kept + octets held + len) ≤ size mem after ∧ Later mem [] q.bytes after ∨
    size mem q.bytes < kept + octets held + len ∧ size mem after = size mem q.bytes ∧
      Later mem [⟨size mem q.bytes, growth q held kept len (size mem q.bytes)⟩] q.bytes after

/-- Octets behind the ones there are change no message. -/
theorem Holds.longer (holds : Holds mem q held) {bytes : Mb} {bs bs' : Slice U8}
    (before : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs)
    (after : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok bs') (first : bs.val <+: bs'.val) :
    Holds mem { q with bytes } held := by
  obtain ⟨ms, _, front, slices⟩ := holds.slices
  obtain rfl := Library.ok_inj (slices.bytes_ref.symm.trans before)
  have inside := slices.tail_le
  rw [slices.tail] at inside
  exact { holds with
    packed := holds.packed.grown (by rw [size_eq before, size_eq after]; exact first.length_le)
    slices := ⟨ms, bs', front, { slices with
      bytes_ref := after
      row := slices.row.kept (fun _ _ => rfl) (fun p _ last => by
        obtain ⟨more, eq⟩ := first
        rw [← eq, List.getElem?_append_left (last.trans_le inside)]) first.length_le }⟩ }

/-- `Icmp::grow` for a message without room. -/
theorem grow_spec (laws : MemLaws mem) (holds : Holds mem q held) {kept len : Usize}
    (may : mem.MESSAGE_BYTES_GROW = ok true ∨ q.limit.val ≤ size mem q.bytes)
    (full : size mem q.bytes < kept.val + octets held + len.val) :
    ∃ bytes, icmp.Icmp.grow mem q kept len = ok { q with bytes } ∧ Holds mem { q with bytes } held ∧
      Asked mem q held kept.val len.val bytes := by
  obtain ⟨o, run, ov⟩ := octets_spec holds
  obtain ⟨_, bs, _, slices⟩ := holds.slices
  have read := slices.bytes_ref
  have length := size_eq read
  by_cases all : Slice.len bs >= q.limit
  · refine ⟨q.bytes, by simp only [icmp.Icmp.grow, read, bind_ok, all, ↓reduceIte], holds, .inl ⟨?_, Written.rfl.later⟩⟩
    rw [length]
    scalar_tac
  have few : bs.length < q.limit.val := by scalar_tac
  obtain ⟨n, ask, nv⟩ : ∃ n : Usize, (∀ {α : Type} (k : Usize → Result α), (do
      let more ← if core.num.Usize.saturating_add (Slice.len bs) (Slice.len bs) <
          core.num.Usize.saturating_add (core.num.Usize.saturating_add o kept) len
        then ok (core.num.Usize.saturating_add (core.num.Usize.saturating_add o kept) len)
        else ok (core.num.Usize.saturating_add (Slice.len bs) (Slice.len bs))
      let more ← if more < q.limit then ok more else ok q.limit
      k more) = k n) ∧ n.val = growth q held kept.val len.val (size mem q.bytes) := by
    unfold growth
    split <;> simp only [bind_ok] <;> split <;> refine ⟨_, fun _ => bind_ok _ _, ?_⟩ <;> rw [length] <;>
      simp only [core.num.Usize.saturating_add_val_eq, UScalar.lt_equiv] at * <;> scalar_tac
  have more : bs.length < n.val := by rw [nv, growth, ← length]; rw [← length] at few; omega
  obtain ⟨bytes, bs', asked, read', first, answer⟩ := laws.more (may.resolve_right (by rw [length]; omega)) read more
  refine ⟨bytes, ?_, holds.longer read read' first, ?_⟩
  · simp only [icmp.Icmp.grow, read, bind_ok, all, ↓reduceIte, run, lift, ask, asked]
  · rw [← length, nv] at answer
    refine answer.imp (fun ⟨enough, later⟩ => ⟨?_, later⟩) fun ⟨same, later⟩ => ⟨full, same, later⟩
    unfold growth at enough
    omega

/-- `Icmp::make_room`: whether one more message of `len` has room now. -/
theorem make_room_spec (laws : MemLaws mem) (holds : Holds mem q held) (kept len : Usize)
    (may : mem.MESSAGE_BYTES_GROW = ok true ∨ q.limit.val ≤ size mem q.bytes) :
    ∃ bytes, icmp.Icmp.make_room mem q kept len =
        ok (decide (kept.val + octets held + len.val ≤ size mem bytes), { q with bytes }) ∧
      Holds mem { q with bytes } held ∧ Asked mem q held kept.val len.val bytes := by
  by_cases room : kept.val + octets held + len.val ≤ size mem q.bytes
  · exact ⟨q.bytes, by simp only [icmp.Icmp.make_room, has_room_spec holds, bind_ok, room, decide_true, ↓reduceIte], holds,
      .inl ⟨(Nat.min_le_right _ _).trans room, Written.rfl.later⟩⟩
  · obtain ⟨bytes, run, holds', asked⟩ := grow_spec laws holds may (Nat.lt_of_not_le room)
    exact ⟨bytes, by simp only [icmp.Icmp.make_room, has_room_spec holds, bind_ok, room, decide_false, Bool.false_eq_true,
      ↓reduceIte, run, has_room_spec holds'], holds', asked⟩

end IpLayerQueue
