import FictionetProtoDnsCounted.dns_message_WriteMessage_Insts_Fictionet_codecEmitEmit_emit_loop
import ProtoDnsWork.Copy
import ProtoDnsWork.NextPiece

/-! # The work to write a message

Each piece pays for finding it and for copying it, whether the room is enough or not. -/

open Aeneas Aeneas.Std Result Counted DnsEncEmit

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

variable (questions : Slice dns_message.Question) (answers authorities additionals : Slice dns_message.Record)
  (bytes : Slice U8) (chains : dns_message.Chains)

/-- `next` finds these pieces one after another, and then none. -/
def Finds (pieces : dns_message.Pieces) : List dns_message.Piece → Prop
  | [] => ∃ last, pieces.next questions answers authorities additionals bytes chains = ok (.Ok none, last)
  | piece :: rest => ∃ after, pieces.next questions answers authorities additionals bytes chains = ok (.Ok (some piece), after) ∧ Finds after rest

theorem finds_of_adv {found : List dns_message.Piece} {pieces last : dns_message.Pieces} (stop : 4 ≤ last.section.val)
    (run : Adv questions answers authorities additionals bytes chains pieces found last) (begun : pieces.header = none) :
    Finds questions answers authorities additionals bytes chains pieces found := by
  have follows := next_of_adv _ _ _ _ _ _ _ _ _ run stop
  induction found generalizing pieces with
  | nil => exact ⟨_, next_of_loop _ _ _ _ _ _ _ _ _ begun (follows.1 rfl)⟩
  | cons piece rest ih =>
    obtain ⟨after, loop, run, same⟩ := follows.2 piece rest rfl
    exact ⟨after, next_of_loop _ _ _ _ _ _ _ _ _ begun loop, ih run (same.trans begun) (next_of_adv _ _ _ _ _ _ _ _ _ run stop)⟩

/-- What a run of pieces pays. -/
def writing (found : List dns_message.Piece) : Nat :=
  (found.map fun piece => finding (some piece) + (pieceOcts bytes piece).length).sum

/-- The octets written pay for all of it, since the data that a record announces is written too. -/
theorem writing_le {found : List dns_message.Piece} (whole : Whole bytes found) :
    writing bytes found ≤ 102 * (found.flatMap (pieceOcts bytes)).length := by
  have each : writing bytes found ≤ 91 * (found.flatMap (pieceOcts bytes)).length + 11 * (found.map announced).sum := by
    have inside := whole.ok
    clear whole
    induction found with
    | nil => simp [writing]
    | cons piece rest ih =>
      have := ih fun x is => inside x (List.mem_cons_of_mem _ is)
      have := inside piece List.mem_cons_self
      have : finding (some piece) ≤ 90 * (pieceOcts bytes piece).length + 11 * announced piece := by
        cases piece with
        | Bytes span =>
          obtain ⟨_, _⟩ : span.start.val ≤ span.end.val ∧ span.end.val ≤ bytes.length := inside _ List.mem_cons_self
          rw [finding, pieceOcts, DnsEncFlatRData.slice_length _ (by simp [DnsEncWalk.spec, Slice.length] at *; omega)]
          omega
        | _ => grind [finding, announced, pieceOcts_len_header, pieceOcts_len_question, pieceOcts_len_record]
      simp only [writing, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at *
      omega
  have := whole.given
  omega

theorem dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop.gives (pieces : dns_message.Pieces) (found : List dns_message.Piece)
    (at' : Usize) (out : Slice U8) (written : Usize) (finds : Finds questions answers authorities additionals bytes chains pieces found) :
    Gives (dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none questions answers authorities additionals bytes chains pieces at'
        out written)
      fun _ c => c ≤ writing bytes found + 12 * waiting pieces + 5 := by
  have copy := dns_message.Piece.copy.work
  induction found generalizing pieces at' out written with
  | nil =>
    obtain ⟨last, run⟩ := finds
    have next := (dns_message.Pieces.next.gives pieces questions answers authorities additionals bytes chains).known
        (fun _ => dns_message.Pieces.next.erase ..) run
    rw [emit_loop]
    gives_walk
    all_goals grind [finding, copying]
  | cons piece rest ih =>
    obtain ⟨after, run, finds⟩ := finds
    have next := (dns_message.Pieces.next.gives pieces questions answers authorities additionals bytes chains).known
        (fun _ => dns_message.Pieces.next.erase ..) run
    have paid : writing bytes (piece :: rest) = finding (some piece) + (pieceOcts bytes piece).length + writing bytes rest := by simp [writing]
    have rest := fun at' out written => ih after at' out written finds
    rw [emit_loop]
    gives_walk
    case h_2.refine_1 _ _ _ _ _ _ _ found _ _ _ _ _ _ _ _ _ _ _ =>
      cases found.1
      exact (rest ..).mono (by grind [copying])
    all_goals grind [copying]

theorem dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit.work (self : dns_message.WriteMessage) (out : Slice U8)
    (found : List dns_message.Piece)
    (new : self.current = none)
    (finds : Finds self.questions self.answers self.authorities self.additionals self.bytes self.chains self.pieces found) :
    Bounded (dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit self out) (writing self.bytes found + 12 * waiting self.pieces + 6) := by
  have loop := (emit_loop.gives _ _ _ _ _ _ _ _ self.at out 0#usize finds).bounded
  unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
  rw [new]
  bound_walk
  all_goals omega

end fictionet_proto_dns.Counted
