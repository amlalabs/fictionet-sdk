import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryWriterPublic
import Http1Engine.Effect.Returns.ReadDecoder

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts
open fictionet_proto_http1 http1.decoder

def observeInput (s : Engine) (keep : Bool) : Origin B :=
  { WriterSafe.originOf s with
    cursor := fun left r => left = segmentLeft s.segment ∧ r = s.reading
    carried := if keep then fun span => span = s.carry else fun _ => True }

theorem trackInput (h : WriterSafe s) (keep : Bool) : Observed (observeInput s keep) s := by
  have cursor : (observeInput s keep).cursor (segmentLeft s.segment) s.reading := ⟨rfl, rfl⟩
  have carried : (observeInput s keep).carried s.carry := by cases keep <;> simp [observeInput]
  have waiting : Incoming (observeInput s keep) s := ⟨cursor, carried, fun _ _ => trivial⟩
  exact ⟨h, (WriterSafe.watch (request := false) h).2.1, waiting⟩

private theorem ended_input (h : WriterSafe s)
    (eos : EosDecOutcome aR aM cB hH kK cC s next) :
    WriterSafe next ∧ segmentLeft next.segment = segmentLeft s.segment ∧
      next.carry = s.carry ∧ next.reading.settled = true := by
  have path := (WriterSafe.watch (request := false) h).ready
  cases eos with
  | skipped _ eq => rw [eq]; exact ⟨h, rfl, rfl, rfl⟩
  | decNone _ _ _ ended _ eq =>
    rw [eq]
    exact ⟨((WriterSafe.watch (request := false) h).decoder (path.eof ended)).1, rfl, rfl, rfl⟩
  | decEvent _ _ after ended _ ev read =>
    have report := (path.offer.eof ended).2
    rw [ev] at report
    have facts := decoder_end_meta s.decoder ended
    have before := ((WriterSafe.watch (request := false) h).decoder (path.eof ended)).1
    have seen := WriterSafe.decoded aR aM cB hH kK cC read report
      (origin := observeInput { s with decoder := after, reading := { s.reading with started := false, settled := true } } true)
      (by
        intro sp content
        by_cases head : s.decoder.state = .Head
        · have choice := facts.head_event head
          grind only
        · have choice := facts.non_head_event head
          grind only)
      (trackInput (s := { s with decoder := after, reading := { s.reading with started := false, settled := true } }) before true)
    have cursor : segmentLeft next.segment = segmentLeft s.segment ∧ next.reading = { s.reading with started := false, settled := true } := seen.right.right.left
    have span : next.carry = s.carry := seen.right.right.right.left
    exact ⟨seen.1, cursor.1, span, congrArg ReadActivity.settled cursor.2⟩

theorem eof_less (h : WriterSafe s)
    (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (true, next)) : Less next s := by
  cases (end_of_stream_iff ..).mp run with
  | notEnded _ eq | alreadySettled _ _ _ eq => cases eq
  | ran ending _ fresh mid _ dec tail eq =>
    cases eq
    obtain ⟨safe, same, span, done⟩ := ended_input aR aM cB hH kK cC h dec
    have seen := WriterSafe.eofTail aR aM cB hH kK cC tail (trackInput safe true)
    have cursor : segmentLeft next.segment = segmentLeft mid.segment ∧ next.reading = mid.reading :=
      seen.right.right.left
    have carried : next.carry = mid.carry := seen.right.right.right.left
    apply Less.read (cursor.1.trans same) (carried.trans span)
    have := messages_le next.read
    simp only [readLeft, cursor.2, done, fresh, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega

end Http1EngineReturns
