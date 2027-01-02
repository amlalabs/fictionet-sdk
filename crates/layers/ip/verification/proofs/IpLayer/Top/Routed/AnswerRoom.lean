import IpLayer.Lemmas.MessageLost
import IpLayer.Top.Routed.ReportRoom

/-! # The room for an answer

`RoutedInv.asks_answer`: what the room check for an answer leaves of a host between two calls (`AnswerRoom`), at the host's clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerQueue IpLayerSend IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What the room check for an answer of `len` octets leaves of the ring of `host`, which owed `q`: the messages `drops` went, and
`left` stays. Either there is room for the answer, or no place is free, or the memory refused its octets. -/
inductive AnswerRoom (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t len : Nat) :
    Bool → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → List StackBoundary.Frame → Prop
  | full {ring left drops} (prefix_ : ReportPrefix mem cfg host q now t ring left drops) (full : left.ring ≤ left.messages) :
      AnswerRoom mem cfg host q now t len false ring left drops
  | lost {h' no ring left drops} (lost : MessageLost mem cfg host q now t false len h' no ring left drops) :
      AnswerRoom mem cfg host q now t len false h'.icmp left drops
  | room {place ring left drops} (prefix_ : ReportPrefix mem cfg host q now t place left drops) (free : left.messages < left.ring)
      (same : SameQueue mem [] place ring) (room : HasRoom mem ring left.owed len) :
      AnswerRoom mem cfg host q now t len true ring left drops

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q left : Whole.State} {now : U64} {t len : Nat}
  {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {drops : List StackBoundary.Frame}

/-- A host with room for an answer is one between two calls. -/
theorem AnswerRoom.routed_inv (answer : AnswerRoom mem (hostOf c e4 e6 g4 g6) s.host q now t len true ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring } } left := by
  cases answer with
  | room prefix_ _ same room =>
    simpa only [List.append_nil] using (prefix_.routed_inv inv).asked (timeout := false) (.room same room)

theorem AnswerRoom.ip_inv (answer : AnswerRoom mem (hostOf c e4 e6 g4 g6) s.host q now t len true ring left drops)
    (inv : IpInv mem c e4 e6 g4 g6 s q) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := ring } } left := by
  cases answer with
  | room prefix_ _ same room =>
    simpa only [List.append_nil] using (prefix_.ip_inv inv).asked (timeout := false) (.room same room)

/-- **An answer asks for its room.** -/
theorem RoutedInv.asks_answer (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : (callNow now).val ≤ s.host.now.val) (t : Nat)
    {len : Usize} (short : len.val ≤ s.reasm.data_max.val + 40) :
    ∃ room ring left drops, Host.room_for_answer mem s.host now len = ok (room, { s.host with icmp := ring }) ∧
      AnswerRoom mem (hostOf c e4 e6 g4 g6) s.host q now t len room ring left drops := by
  obtain ⟨ring, left, drops, place, post⟩ := inv.report_room_at_clock clock t
  have prefix_ := ReportPrefix.checked post
  have kept := prefix_.routed_inv inv
  rcases RoutedInv.answer_room post.run kept short post.room_eq with ⟨full, run⟩ | ⟨free, room, ring', no, run, asked⟩
  · exact ⟨_, _, _, _, run, .full prefix_ full⟩
  cases asked with
  | room same room => exact ⟨_, _, _, _, run, .room prefix_ free same room⟩
  | refused same owes lost =>
    exact ⟨_, _, _, _, run, .lost (h' := { s.host with icmp := ring' })
      { prefix_, whole := nofun, same := rfl, asked := .refused same owes lost, free := fun _ => kept.room_iff.mp free }⟩

end IpLayerTop
