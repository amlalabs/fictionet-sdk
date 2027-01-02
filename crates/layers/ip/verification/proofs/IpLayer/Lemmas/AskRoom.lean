import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.Host.Room
import IpLayer.Lemmas.Queue.Longest
import IpLayer.Lemmas.Queue.MakeRoom
import IpLayer.Top.Routed.Frame

/-! # The memory is asked for the octets of a message

`RoutedInv.asks_reply`, `RoutedInv.asks_timeout`: `Icmp::make_room` of a host between two calls, in the words of the rules
(`Asked`). The host stays between two calls, with the refusal on record (`RoutedInv.asked`, `IpInv.asked`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The memory refused the octets of a message of `len` octets, by one request that the rules allow. The message is a Time Exceeded
that comes behind as many messages as there are slots (`timeout`), or a reply for which the octets there from the start are too few. -/
structure NoRoom (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (timeout : Bool) (len : Nat)
    (no : Machines.Storage.Refusal) : Prop where
  grows : mem.MESSAGE_BYTES_GROW = ok true
  may : q.MayAsk ((if timeout then 0 else q.kept) + len) no
  late : if timeout then q.slots ≤ q.messages else q.Asks len

/-- What `Icmp::make_room` leaves of `ring` for one more message of `len` octets: the ring `ring'`, with `room` for the message, or
without it after the memory refused `no`. -/
inductive Asked (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : Whole.State) (timeout : Bool) (len : Nat) :
    Bool → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List Machines.Storage.Refusal → Prop
  | room {ring'} (same : SameQueue mem [] ring ring') (room : HasRoom mem ring' q.owed len) :
      Asked mem ring q timeout len true ring' []
  | refused {ring' no} (same : SameQueue mem [no] ring ring') (owes : Owes mem ring' q.owed)
      (lost : NoRoom mem q timeout len no) : Asked mem ring q timeout len false ring' [no]

variable {timeout room : Bool} {len : Nat} {ring' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {no : List Machines.Storage.Refusal}

theorem Asked.same (asked : Asked mem ring q timeout len room ring' no) : SameQueue mem no ring ring' := by
  cases asked <;> assumption

theorem Asked.owes (asked : Asked mem ring q timeout len room ring' no) : Owes mem ring' q.owed := by
  cases asked with
  | room _ room => exact room.owes
  | refused _ owes => exact owes

theorem RoutedInv.asked (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (asked : Asked mem s.host.icmp q timeout len room ring no) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring } } { q with refused := q.refused ++ no } :=
  routedInv_frame inv [.icmp] [.refused] (by ip_frame_same [asked.same.count_eq, asked.same.most_eq]) (by ip_frame_same) (by
    routed_frame_rest
    case owed => exact asked.owes
    case icmpRoom => exact inv.icmpRoom.after asked.same)

theorem _root_.IpLayerSend.IpInv.asked (inv : IpInv mem c e4 e6 g4 g6 s q) (asked : Asked mem s.host.icmp q timeout len room ring no) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := ring } } { q with refused := q.refused ++ no } :=
  IpInvFrame.inv_frame inv [.icmp] [.refused] (by ip_frame_same [asked.same.count_eq, asked.same.most_eq]) (by ip_frame_same) (by
    ip_frame_rest
    case owed => exact asked.owes
    case icmpRoom => exact inv.icmpRoom.after asked.same)

/-- The rules have the octets kept free as the ring does. -/
theorem RoutedInv.kept_eq (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) : q.kept = s.host.icmp.kept.val := by
  have places := inv.placesFrozen
  rw [inv.icmpRoom.kept, Whole.State.kept, Whole.State.longest, inv.reassemblyData4, places, inv.ringFrozen]
  simp [errorLong]

private theorem RoutedInv.asked_of (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {kept len : Nat} {room : Bool}
    (made : RoomAsked mem s.host.icmp q.owed kept len room ring) (is : kept = if timeout then 0 else q.kept)
    (late : room = false → if timeout then q.slots ≤ q.messages else q.Asks len) :
    ∃ no, Asked mem s.host.icmp q timeout len room ring no := by
  cases made with
  | room same room => exact ⟨_, .room same room⟩
  | refused same owes refuses =>
    have asked := refuses.asked
    rw [inv.icmpRoom.limit, ← inv.kept_eq, ← inv.ringFrozen,
      show s.reasm.data_max.val + 40 = q.longest by rw [Whole.State.longest, inv.reassemblyData4]; rfl, is] at asked
    exact ⟨_, .refused same owes ⟨refuses.grows, asked, late rfl⟩⟩

/-- The longest reply that the host owes. -/
theorem RoutedInv.longest_spec (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    ∃ most, icmp.Icmp.longest mem s.host.icmp = ok most ∧ most.val = min s.reasm.data_max.val 65535 + 40 :=
  inv.icmpRoom.longest_spec (inv.ringFrozen ▸ inv.ringPos)

/-- **A reply with a place** has room, or the memory refused it. -/
theorem RoutedInv.asks_reply (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (place : q.messages < q.ring) {len : Usize}
    (short : len.val ≤ s.reasm.data_max.val + 40) :
    ∃ room ring no, icmp.Icmp.make_room mem s.host.icmp s.host.icmp.kept len = ok (room, ring) ∧
      Asked mem s.host.icmp q false len room ring no := by
  obtain ⟨room, ring, run, made, long⟩ :=
    reply_room inv.memLaws inv.owed inv.icmpRoom inv.most_le (inv.room_iff.mp place) short
  obtain ⟨no, asked⟩ := inv.asked_of (timeout := false) made inv.kept_eq.symm long
  exact ⟨room, ring, no, run, asked⟩

/-- The room of an answer: without a place (`placed`) there is none, and with one it has room or the memory refused it. -/
theorem RoutedInv.answer_room {host placed : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {place : Bool}
    (runs : Host.place_for_answer mem host now = ok (place, placed))
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := placed } q) {len : Usize}
    (short : len.val ≤ s.reasm.data_max.val + 40) (means : place = decide (q.messages < q.ring)) :
    (q.ring ≤ q.messages ∧ Host.room_for_answer mem host now len = ok (false, placed)) ∨
      (q.messages < q.ring ∧ ∃ room ring no, Host.room_for_answer mem host now len = ok (room, { placed with icmp := ring }) ∧
        Asked mem placed.icmp q false len room ring no) := by
  subst means
  by_cases free : q.messages < q.ring
  · obtain ⟨room, ring, no, run, asked⟩ := inv.asks_reply free short
    rw [decide_eq_true free] at runs
    exact .inr ⟨free, room, ring, no, by rw [IpEffect.room_for_answer_placed runs, run, bind_ok]; rfl, asked⟩
  · rw [decide_eq_false free] at runs
    exact .inl ⟨Nat.le_of_not_lt free, IpEffect.room_for_answer_unplaced runs len⟩

/-- **A Time Exceeded with a place** has room, or the memory refused it. -/
theorem RoutedInv.asks_timeout (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (place : q.messages < q.ring + q.slots) {len : Usize}
    (short : len.val ≤ min (s.reasm.data_max.val + 40) 1280) :
    ∃ room ring no, icmp.Icmp.make_room mem s.host.icmp 0#usize len = ok (room, ring) ∧
      Asked mem s.host.icmp q true len room ring no := by
  have places := inv.placesFrozen
  obtain ⟨room, ring, run, made, late⟩ := timeout_room inv.memLaws inv.owed inv.icmpRoom (inv.ringFrozen ▸ inv.ringPos) inv.most_le
    (by rw [places, ← inv.messages]; exact place) short
  obtain ⟨no, asked⟩ := inv.asked_of (timeout := true) made rfl fun none_ => by
    have := late none_
    rw [places, ← inv.ringFrozen, ← inv.messages] at this
    simpa using this
  exact ⟨room, ring, no, run, asked⟩

end IpLayerTop
