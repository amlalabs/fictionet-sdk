import DnsEncEmitElsewhere
import DnsEngine.Lemmas.Responder.Lift
import DnsEngine.Effect.Responder.Resolve.ReplyTo
import DnsEngine.Effect.Responder.Resolve.Standard
import DnsEngine.Effect.Responder.Resolve.Unsupported
import DnsEngine.Effect.Responder.Resolve.ErrorReply
import DnsEngine.Effect.Responder.Write.Emit
import DnsEngine.Effect.Responder.Write.Finish
import DnsEngine.Effect.Responder.Write.EmitTruncated

/-! # An answer for which the buffer had room says what comes of another buffer

`answer` looks at its buffer in one place only: where the finished reply is written. So if a call did not end with `NoRoom`, the same call
returns with every other buffer, and does the same with a longer one (`answer_elsewhere`). What is proved of `answer` with a buffer for every
message then says something about every buffer. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Write DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
  {out out' other : Slice U8} {outcome : responder.Outcome} {q : responder.read.Query} {reply : responder.write.Reply}
  {on : responder.Transport} {truncate : responder.Truncate} {ask : responder.Ask} {query : Slice U8}

/-- `run` had the outcome `outcome`, the server `s'` and the octets `out'` with the buffer `out`. It returns with the buffer `other` too. If that
is not shorter, it has the same outcome and leaves the same server, and a reply has the same octets. -/
def Elsewhere (run : Slice U8 → responder.Outcome → responder.Server M Z R B O S X → Slice U8 → Prop) (out other : Slice U8)
    (outcome : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice U8) : Prop :=
  ∃ outcome1 s1 other', run other outcome1 s1 other' ∧ (out.length ≤ other.length → outcome1 = outcome ∧ s1 = s' ∧
    ∀ length, outcome = .Reply length → (wireOf other'.val).take length.val = (wireOf out'.val).take length.val)

variable {run run' : Slice U8 → responder.Outcome → responder.Server M Z R B O S X → Slice U8 → Prop}

theorem Elsewhere.imp (elsewhere : Elsewhere run out other outcome s' out')
    (step : ∀ {outcome s' other'}, run other outcome s' other' → run' other outcome s' other') : Elsewhere run' out other outcome s' out' :=
  let ⟨_, _, _, again, same⟩ := elsewhere
  ⟨_, _, _, step again, same⟩

/-- A call that sends no reply does not look at its buffer. -/
theorem Elsewhere.silent (again : run other outcome s' other) (noReply : ∀ length, outcome ≠ .Reply length) :
    Elsewhere run out other outcome s' out' :=
  ⟨_, _, _, again, fun _ => ⟨rfl, rfl, fun length is => absurd is (noReply length)⟩⟩

theorem emit_elsewhere {tc : Bool} {count size : Usize} (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.write.Server.emit MI s q reply tc count size out = ok (outcome, s', out')) :
    Elsewhere (fun out o s' out' => responder.write.Server.emit MI s q reply tc count size out = ok (o, s', out')) out other outcome s' out' := by
  cases (emit_effect MI s q reply tc count size out _ _ _).mp run with
  | unfit stage rows sum over => exact .silent ((emit_effect ..).mpr (.unfit stage rows sum over)) nofun
  | refused stage rows sum rowsFit stageFit sectionsFit flags questions message staged encode =>
    exact .silent ((emit_effect ..).mpr (.refused stage rows sum rowsFit stageFit sectionsFit flags questions message staged encode)) nofun
  | @encoded _ _ _ _ _ _ _ _ _ _ length done _ stage rows sum rowsFit stageFit sectionsFit flags questions message staged encode write =>
    cases done with
    | false => exact absurd rfl (room size)
    | true =>
      obtain ⟨_, _, _, _, write', same⟩ := DnsEncEmit.emit_elsewhere encode write other
      refine ⟨_, _, _, (emit_effect ..).mpr
        (.encoded stage rows sum rowsFit stageFit sectionsFit flags questions message staged encode write'), fun longer => ?_⟩
      obtain ⟨rfl, rfl, octets⟩ := same longer
      exact ⟨rfl, rfl, fun _ isLength => by cases isLength; exact octets⟩

theorem emit_truncated_elsewhere (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.write.Server.emit_truncated MI s q reply out = ok (outcome, s', out')) :
    Elsewhere (fun out o s' out' => responder.write.Server.emit_truncated MI s q reply out = ok (o, s', out')) out other outcome s' out' := by
  cases (emit_truncated_effect MI s q reply out _ _ _).mp run with
  | unplaced at_ row put => exact .silent ((emit_truncated_effect ..).mpr (.unplaced at_ row put)) nofun
  | emitted at_ row put records head size emit =>
    exact (emit_elsewhere room emit).imp fun emit' => (emit_truncated_effect ..).mpr (.emitted at_ row put records head size emit')

theorem sized_elsewhere {most : Usize} (room : ∀ length, outcome ≠ .NoRoom length)
    (run : Sized MI s q reply most out outcome s' out') : Elsewhere (Sized MI s q reply most) out other outcome s' out' := by
  cases run with
  | whole measured fits emit => exact (emit_elsewhere room emit).imp (.whole measured fits)
  | required measured over drop size fits emit => exact (emit_elsewhere room emit).imp (.required measured over drop size fits)
  | truncated measured over drop size over' emit =>
    exact (emit_truncated_elsewhere room emit).imp (.truncated measured over drop size over')

theorem finish_elsewhere (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.write.Server.finish MI s q reply on truncate out = ok (outcome, s', out')) :
    Elsewhere (fun out o s' out' => responder.write.Server.finish MI s q reply on truncate out = ok (o, s', out')) out other outcome s' out' := by
  obtain ⟨_, _, isRoom, run⟩ := (finish_effect MI s q reply on truncate out _ _ _).mp run
  have again {out outcome s' out'} (run : FinishRun MI s q _ _ out outcome s' out') := (finish_effect ..).mpr ⟨_, _, isRoom, run⟩
  cases run with
  | plain opt sized => exact (sized_elsewhere room sized).imp fun sized' => again (.plain opt sized')
  | unstaged opt at_ stage => exact .silent (again (.unstaged opt at_ stage)) nofun
  | unplaced opt at_ stage put => exact .silent (again (.unplaced opt at_ stage put)) nofun
  | placed opt at_ stage put sized => exact (sized_elsewhere room sized).imp fun sized' => again (.placed opt at_ stage put sized')

theorem error_elsewhere {rcode : U16} (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.resolve.Server.error MI s q query rcode on truncate out = ok (outcome, s', out')) :
    Elsewhere (fun out o s' out' => responder.resolve.Server.error MI s q query rcode on truncate out = ok (o, s', out')) out other outcome s' out' := by
  cases (error_effect MI s q query rcode on truncate out _).mp run with
  | plain empty opcode silent finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (error_effect ..).mpr (.plain empty opcode silent finish')
  | noQuestion empty opcode echo none_ finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (error_effect ..).mpr (.noQuestion empty opcode echo none_ finish')
  | unread empty opcode echo first view expand finish =>
    exact (finish_elsewhere room finish).imp fun finish' =>
      (error_effect ..).mpr (.unread empty opcode echo first view expand finish')
  | echoed empty opcode echo first view expand finish =>
    exact (finish_elsewhere room finish).imp fun finish' =>
      (error_effect ..).mpr (.echoed empty opcode echo first view expand finish')

theorem standard_elsewhere (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.resolve.Server.standard MI s q reply on truncate out ask = ok (outcome, s', out')) :
    Elsewhere (fun out o s' out' => responder.resolve.Server.standard MI s q reply on truncate out ask = ok (o, s', out')) out other outcome s' out' := by
  cases (standard_effect MI s q reply on truncate out ask _).mp run with
  | refused bad finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (standard_effect ..).mpr (.refused bad finish')
  | ended good follow ends view fits finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (standard_effect ..).mpr (.ended good follow ends view fits finish')
  | noRoom good follow ends view full finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (standard_effect ..).mpr (.noRoom good follow ends view full finish')
  | full good follow finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (standard_effect ..).mpr (.full good follow finish')
  | missing good follow view copied => exact .silent ((standard_effect ..).mpr (.missing good follow view copied)) nofun

theorem answer_elsewhere (room : ∀ length, outcome ≠ .NoRoom length)
    (run : responder.resolve.Server.reply_to MI s on truncate query out ask = ok (outcome, s', out')) :
    Elsewhere (fun out o s' out' => responder.resolve.Server.reply_to MI s on truncate query out ask = ok (o, s', out')) out other outcome s' out' := by
  cases (reply_to_effect MI s on truncate query out ask _).mp run with
  | dropped octet short => exact .silent ((reply_to_effect ..).mpr (.dropped octet short)) nofun
  | unsupported head opcode notQuery unsupported =>
    cases (unsupported_effect MI s _ on truncate out _).mp unsupported with
    | mk version empty finish =>
      exact (finish_elsewhere room finish).imp fun finish' =>
        (reply_to_effect ..).mpr (.unsupported head opcode notQuery ((unsupported_effect ..).mpr (.mk version empty finish')))
  | malformed head opcode isQuery notWhole error =>
    exact (error_elsewhere room error).imp fun error' => (reply_to_effect ..).mpr (.malformed head opcode isQuery notWhole error')
  | count whole notOne empty finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (reply_to_effect ..).mpr (.count whole notOne empty finish')
  | noQuestion whole one none_ => exact .silent ((reply_to_effect ..).mpr (.noQuestion whole one none_)) nofun
  | unexpanded whole expanded => exact .silent ((reply_to_effect ..).mpr (.unexpanded whole expanded)) nofun
  | badVersion whole bad expanded finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (reply_to_effect ..).mpr (.badVersion whole bad expanded finish')
  | transfer whole version expanded xfr finish =>
    exact (finish_elsewhere room finish).imp fun finish' => (reply_to_effect ..).mpr (.transfer whole version expanded xfr finish')
  | standard whole version expanded notXfr standard =>
    exact (standard_elsewhere room standard).imp fun standard' =>
      (reply_to_effect ..).mpr (.standard whole version expanded notXfr standard')

end DnsResponderWrites
