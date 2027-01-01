import Millis
import Table
import Http1Engine.Effect.Http1.RetryRequestEncoding
import Http1Engine.Effect.Http1.EncodeResponse
import Http1SendDate

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open http1.encoder http1.send Http1EngineRuns fictionet_core.piece
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

open Http1Bridge.Encoder Http1Spec Http1Spec.Ref

theorem status_line_returns (e : Encoder K LINES) (out : Slice U8) (v : http1.start.Version)
    (status : U16) (reason : Slice U8) :
    ∃ result, Encoder.status_line kK e out v status reason = ok result := by
  by_cases valid : e.state = .Idle ∧
      (versionOf v == http11 || versionOf v == http10) = true ∧ 100 ≤ status.val ∧ status.val ≤ 599
  · obtain ⟨_, _, _, rest⟩ := status_line_spec kK e valid.1 out v status reason valid.2.1 valid.2.2
    exact rest.elim fun _ spec => ⟨_, spec.left⟩
  · refine ⟨_, status_line_refused kK e out v status reason ?_⟩
    push Not at valid
    grind

theorem date_returns (clock : ∀ c t, ∃ date, cC.date c t = ok date) (s : Engine) :
    ∃ date, rules.Http1.date aR aM cB hH kK cC s = ok date := by
  obtain ⟨date, read⟩ := clock s.clock (Machines.moment s.now)
  unfold rules.Http1.date
  rw [Machines.from_micros_eq, bind_ok, read, bind_ok]
  cases date with
  | none => exact ⟨_, rfl⟩
  | some d =>
    simp only [lift, bind_ok, Http1Rfc.SendDate.imf_fixdate_spec]
    split <;> exact ⟨_, rfl⟩

theorem response_context_returns (req : RequestFacts) (bytes : Slice U8) (ctx : ResponseContext)
    (date : Option (Array U8 29#usize)) (closes received : Bool) :
    ∃ server, rules.response_context req bytes ctx date closes received = ok server := by
  obtain ⟨_, acceptable⟩ := part_returns bytes ctx.upgrade_acceptable.start ctx.upgrade_acceptable.end
  have value (o : Option (alloc.vec.Vec U8)) : ∃ v, rules.value_bytes o = ok v := by
    cases o <;> exact ⟨_, rfl⟩
  obtain ⟨_, te⟩ := value req.te
  obtain ⟨_, upgrade⟩ := value req.upgrade
  cases date <;> simp only [rules.response_context, te, upgrade, acceptable, bind_ok, lift] <;>
    exact ⟨_, rfl⟩

def closeName := (Array.make 10#usize
  [67#u8, 111#u8, 110#u8, 110#u8, 101#u8, 99#u8, 116#u8, 105#u8, 111#u8, 110#u8]).to_slice

def closeValue := (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8]).to_slice

/-- The exact encoder and output passed to head validation, including
the optional Connection field. -/
def ResponseValidation (s : Engine) (h : H) (response : rules.ResponseMessage) (room : B)
    (closes : Bool) : Prop :=
  ∀ octets out back reason first buf written data facts e output req info date ctx,
    hH.octets h = ok octets → aM.as_mut room = ok (out, back) →
    fields.part octets response.reason.start response.reason.end = ok reason →
    Encoder.status_line kK s.encoder out response.version response.status reason = ok (.Ok (), first, buf) →
    rules.write_fields hH kK first buf h = ok (true, written, data) →
    fields.facts_of hH h = ok facts →
    (if closes && !facts.connection.close then
      Encoder.field kK written data closeName closeValue = ok (.Ok (), e, output)
    else e = written ∧ output = data) →
    fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req) →
    connection.Rules.oldest s.rules = ok (some info) →
    rules.Http1.date aR aM cB hH kK cC { s with encoder := e } = ok date →
    rules.response_context req.request octets response.context date closes info.received = ok ctx →
    HeadValidation kK e output (.Response ctx) response.kind

theorem encode_response_iff_validation {h response room closes info facts}
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut room = ok view) (heads : HeadCalls hH)
    (clock : ∀ c t, ∃ date, cC.date c t = ok date)
    (oldest : connection.Rules.oldest s.rules = ok (some info))
    (found : fields.facts_of hH h = ok facts) :
    (∃ result, rules.Http1.encode_response aR aM cB hH kK cC s h response room closes = ok result) ↔
      ResponseValidation aR aM cB hH kK cC s h response room closes := by
  constructor
  · rintro ⟨_, ran⟩ octets out back reason first buf written data f e output req ex date ctx
      read view part start lines checked extra item current today context
    have state := status_started kK start
    have initial := (fields_safe kK hH state.safe lines).2 rfl state
    simp only [rules.Http1.encode_response, read, view, part, start, lines, checked, bind_ok,
      uncurry_apply_pair, ↓reduceIte, lift] at ran
    split at extra
    · rename_i need
      apply (head_iff_validation kK (field_started kK initial extra) _ _).mp
      unfold closeName closeValue at extra
      rw [Bool.and_eq_true, Bool.not_eq_true'] at need
      rw [need.1] at context
      simp only [need.1, need.2, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_self,
        ↓reduceIte, extra, item, current, today, context, bind_ok, uncurry_apply_pair] at ran
      obtain ⟨_, call, _⟩ := bind_eq_ok.mp ran
      exact ⟨_, call⟩
    · rename_i skip
      obtain ⟨rfl, rfl⟩ := extra
      apply (head_iff_validation kK initial _ _).mp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at skip
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, skip, ↓reduceIte, item, current,
        today, context, bind_ok] at ran
      obtain ⟨_, call, _⟩ := bind_eq_ok.mp ran
      exact ⟨_, call⟩
  · intro validate
    obtain ⟨octets, read⟩ := heads.octets h
    obtain ⟨⟨out, back⟩, view⟩ := writable
    obtain ⟨reason, part⟩ := part_returns octets response.reason.start response.reason.end
    refine (status_line_returns kK s.encoder out response.version response.status reason).elim
      fun result start => ?_
    obtain ⟨answer, first, buf⟩ := result
    simp only [encode_response_iff]
    cases answer with
    | Err _ =>
      exact ⟨_, .linesFalse octets out buf buf back reason _ first first read view part start ⟨rfl, rfl⟩ rfl⟩
    | Ok u =>
      cases u
      refine (write_fields_returns kK hH heads (status_started kK start) h).elim fun result spec => ?_
      obtain ⟨lines, kept⟩ := spec
      obtain ⟨good, written, data⟩ := result
      cases good with
      | false =>
        exact ⟨_, .linesFalse octets out buf data back reason _ first written read view part start lines rfl⟩
      | true =>
        have initial := kept rfl
        have tail (e : Encoder K LINES) (output : Slice U8) (prepared : Started e output)
            (extra : if closes && !facts.connection.close then
                Encoder.field kK written data closeName closeValue = ok (.Ok (), e, output)
              else e = written ∧ output = data) :
            ∃ res, EncodeResponseTail aR aM cB hH kK cC s octets response closes back e output res := by
          have get := TableProofs.get_spec s.exchanges s.oldest
          generalize (s.exchanges.rows.val[s.oldest.val]?).bind TableProofs.valueOf = record at get
          cases record with
          | none => exact ⟨_, .noExchange get rfl⟩
          | some req =>
            obtain ⟨date, today⟩ := date_returns aR aM cB hH kK cC clock { s with encoder := e }
            obtain ⟨ctx, context⟩ := response_context_returns req.request octets response.context
              date closes info.received
            have check := validate octets out back reason first buf written data facts e output req
              info date ctx read view part start lines found extra get oldest today context
            refine ((head_iff_validation kK prepared _ _).mpr check).elim fun result call => ?_
            obtain ⟨status, final, result⟩ := result
            cases status with
            | Err err => exact ⟨_, .headErr req info date ctx err final result get oldest today context call rfl⟩
            | Ok length =>
              obtain ⟨range, bytes, made, trunc⟩ := piece_returns aR refs (back result) length
              exact ⟨_, .headOk req info date ctx length final result range bytes get oldest today
                context call made trunc rfl⟩
        cases need : closes && !facts.connection.close with
        | false =>
          obtain ⟨_, rest⟩ := tail written data initial (by simp [need])
          exact ⟨_, .noCloseField octets out buf data back reason () first written facts
            read view part start lines found need rest⟩
        | true =>
          obtain ⟨_, proof⟩ := initial
          obtain ⟨_, status, e, rest⟩ := field_spec kK written false (.inl ⟨proof.st, rfl⟩) data
            closeName closeValue
          refine rest.elim fun output spec => ?_
          have added := spec.1
          cases status with
          | Err err =>
            exact ⟨_, .closeFieldErr octets out buf data output closeName closeValue back reason ()
              first written e facts err read view part start lines found need rfl rfl added rfl⟩
          | Ok u =>
            cases u
            obtain ⟨_, rest⟩ := tail e output (field_started kK (kept rfl) added) (by rw [ite_eq_left need]; exact added)
            exact ⟨_, .closeFieldOk octets out buf data output closeName closeValue back reason () ()
              first written e facts read view part start lines found need rfl rfl added rest⟩

end Http1EnginePorts
