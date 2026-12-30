import DnsEncEmitLonger
import DnsEngine.Lemmas.Responder.Lift
import DnsEngine.Effect.Responder.Resolve.Answer
import DnsEngine.Effect.Responder.Resolve.Standard
import DnsEngine.Effect.Responder.Resolve.Unsupported
import DnsEngine.Effect.Responder.Resolve.ErrorReply
import DnsEngine.Effect.Responder.Write.Emit
import DnsEngine.Effect.Responder.Write.Finish
import DnsEngine.Effect.Responder.Write.EmitTruncated

/-! # An answer for which the buffer had room is the answer for a longer buffer

`answer` looks at the length of its buffer in one place only: where the finished reply is written. So a call that did not end with `NoRoom`
does the same with a longer buffer (`answer_repeats`). What is proved of `answer` with a buffer for every message then holds for a short one
too, except that a short one may end with `NoRoom`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Write DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
  {out out' long : Slice U8} {outcome : responder.Outcome} {q : responder.read.Query} {reply : responder.write.Reply}
  {on : responder.Transport} {ask : responder.Ask} {query : Slice U8}

/-- With the buffer `long`, `run` too has the outcome `outcome` and leaves the server `s'`. A reply has the octets that are in `out'`. -/
def Repeats (run : Slice U8 → responder.Outcome → responder.Server M Z R B O S X → Slice U8 → Prop) (long : Slice U8)
    (outcome : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice U8) : Prop :=
  ∃ long', run long outcome s' long' ∧
    ∀ length, outcome = .Reply length → (wireOf long'.val).take length.val = (wireOf out'.val).take length.val

theorem Repeats.imp {run run' : Slice U8 → responder.Outcome → responder.Server M Z R B O S X → Slice U8 → Prop}
    (repeats : Repeats run long outcome s' out') (step : ∀ long', run long outcome s' long' → run' long outcome s' long') :
    Repeats run' long outcome s' out' :=
  let ⟨long', again, same⟩ := repeats
  ⟨long', step long' again, same⟩

theorem emit_repeats {tc : Bool} {count size : Usize} (longer : out.length ≤ long.length) (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.write.Server.emit MI s q reply tc count size out = ok (outcome, s', out')) :
    Repeats (fun out o s' out' => responder.write.Server.emit MI s q reply tc count size out = ok (o, s', out')) long outcome s' out' := by
  cases (emit_effect MI s q reply tc count size out _ _ _).mp run with
  | unfit stage rows sum over => exact ⟨long, (emit_effect ..).mpr (.unfit stage rows sum over), nofun⟩
  | refused stage rows sum rowsFit stageFit sectionsFit flags questions message staged encode =>
    exact ⟨long, (emit_effect ..).mpr (.refused stage rows sum rowsFit stageFit sectionsFit flags questions message staged encode), nofun⟩
  | @encoded _ _ _ _ _ _ _ _ _ _ length done _ stage rows sum rowsFit stageFit sectionsFit flags questions message staged encode write =>
    cases done with
    | false => exact absurd rfl (room size)
    | true =>
      obtain ⟨long', write', same⟩ := DnsEncEmit.emit_longer encode write longer
      exact ⟨long', (emit_effect ..).mpr
        (.encoded stage rows sum rowsFit stageFit sectionsFit flags questions message staged encode write'),
        fun _ isLength => by cases isLength; exact same⟩

theorem emit_truncated_repeats (longer : out.length ≤ long.length) (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.write.Server.emit_truncated MI s q reply out = ok (outcome, s', out')) :
    Repeats (fun out o s' out' => responder.write.Server.emit_truncated MI s q reply out = ok (o, s', out')) long outcome s' out' := by
  cases (emit_truncated_effect MI s q reply out _ _ _).mp run with
  | unplaced at_ row put => exact ⟨long, (emit_truncated_effect ..).mpr (.unplaced at_ row put), nofun⟩
  | emitted at_ row put records head size emit =>
    exact (emit_repeats longer room emit).imp fun _ emit' => (emit_truncated_effect ..).mpr (.emitted at_ row put records head size emit')

theorem sized_repeats {most : Usize} (longer : out.length ≤ long.length) (room : ∀ length, outcome ≠ .NoRoom length)
    (run : Sized MI s q reply most out outcome s' out') : Repeats (Sized MI s q reply most) long outcome s' out' := by
  cases run with
  | whole measured fits emit => exact (emit_repeats longer room emit).imp fun _ => .whole measured fits
  | required measured over drop size fits emit => exact (emit_repeats longer room emit).imp fun _ => .required measured over drop size fits
  | truncated measured over drop size over' emit =>
    exact (emit_truncated_repeats longer room emit).imp fun _ => .truncated measured over drop size over'

theorem finish_repeats (longer : out.length ≤ long.length) (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.write.Server.finish MI s q reply on out = ok (outcome, s', out')) :
    Repeats (fun out o s' out' => responder.write.Server.finish MI s q reply on out = ok (o, s', out')) long outcome s' out' := by
  obtain ⟨_, _, isRoom, run⟩ := (finish_effect MI s q reply on out _ _ _).mp run
  have again {out outcome s' out'} (run : FinishRun MI s q _ _ out outcome s' out') := (finish_effect ..).mpr ⟨_, _, isRoom, run⟩
  cases run with
  | plain opt sized => exact (sized_repeats longer room sized).imp fun _ sized' => again (.plain opt sized')
  | unstaged opt at_ stage => exact ⟨long, again (.unstaged opt at_ stage), nofun⟩
  | unplaced opt at_ stage put => exact ⟨long, again (.unplaced opt at_ stage put), nofun⟩
  | placed opt at_ stage put sized => exact (sized_repeats longer room sized).imp fun _ sized' => again (.placed opt at_ stage put sized')

theorem error_repeats {rcode : U16} (longer : out.length ≤ long.length) (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.resolve.Server.error MI s q query rcode on out = ok (outcome, s', out')) :
    Repeats (fun out o s' out' => responder.resolve.Server.error MI s q query rcode on out = ok (o, s', out')) long outcome s' out' := by
  cases (error_effect MI s q query rcode on out _).mp run with
  | plain empty opcode silent finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (error_effect ..).mpr (.plain empty opcode silent finish')
  | noQuestion empty opcode echo none_ finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (error_effect ..).mpr (.noQuestion empty opcode echo none_ finish')
  | unread empty opcode echo first view expand finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' =>
      (error_effect ..).mpr (.unread empty opcode echo first view expand finish')
  | echoed empty opcode echo first view expand finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' =>
      (error_effect ..).mpr (.echoed empty opcode echo first view expand finish')

theorem standard_repeats (longer : out.length ≤ long.length) (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.resolve.Server.standard MI s q reply on out ask = ok (outcome, s', out')) :
    Repeats (fun out o s' out' => responder.resolve.Server.standard MI s q reply on out ask = ok (o, s', out')) long outcome s' out' := by
  cases (standard_effect MI s q reply on out ask _).mp run with
  | refused bad finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (standard_effect ..).mpr (.refused bad finish')
  | ended good follow ends view fits finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (standard_effect ..).mpr (.ended good follow ends view fits finish')
  | noRoom good follow ends view full finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (standard_effect ..).mpr (.noRoom good follow ends view full finish')
  | full good follow finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (standard_effect ..).mpr (.full good follow finish')
  | missing good follow view copied => exact ⟨long, (standard_effect ..).mpr (.missing good follow view copied), nofun⟩

theorem answer_repeats (longer : out.length ≤ long.length) (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.resolve.Server.answer MI s on query out ask = ok (outcome, s', out')) :
    Repeats (fun out o s' out' => responder.resolve.Server.answer MI s on query out ask = ok (o, s', out')) long outcome s' out' := by
  cases (answer_effect MI s on query out ask _).mp run with
  | dropped octet short => exact ⟨long, (answer_effect ..).mpr (.dropped octet short), nofun⟩
  | unsupported head opcode notQuery unsupported =>
    cases (unsupported_effect MI s _ on out _).mp unsupported with
    | mk version empty finish =>
      exact (finish_repeats longer room finish).imp fun _ finish' =>
        (answer_effect ..).mpr (.unsupported head opcode notQuery ((unsupported_effect ..).mpr (.mk version empty finish')))
  | malformed head opcode isQuery notWhole error =>
    exact (error_repeats longer room error).imp fun _ error' => (answer_effect ..).mpr (.malformed head opcode isQuery notWhole error')
  | count whole notOne empty finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (answer_effect ..).mpr (.count whole notOne empty finish')
  | noQuestion whole one none_ => exact ⟨long, (answer_effect ..).mpr (.noQuestion whole one none_), nofun⟩
  | unexpanded whole expanded => exact ⟨long, (answer_effect ..).mpr (.unexpanded whole expanded), nofun⟩
  | badVersion whole bad expanded finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (answer_effect ..).mpr (.badVersion whole bad expanded finish')
  | transfer whole version expanded xfr finish =>
    exact (finish_repeats longer room finish).imp fun _ finish' => (answer_effect ..).mpr (.transfer whole version expanded xfr finish')
  | standard whole version expanded notXfr standard =>
    exact (standard_repeats longer room standard).imp fun _ standard' =>
      (answer_effect ..).mpr (.standard whole version expanded notXfr standard')

end DnsResponderWrites
