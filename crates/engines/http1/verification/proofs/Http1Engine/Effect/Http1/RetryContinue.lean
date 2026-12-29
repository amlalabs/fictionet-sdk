import Http1Engine.Effect.Http1.RetryResponseProgress
import Http1SendContinue

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1EngineRuns Http1EngineRules
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts.Response

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}


open Http1Rfc.SendContinue Http1Rfc.Witness http1.send http1.encoder
open fictionet_core.byte_stream.octets

private theorem facts_return (e : Encoder K LINES) (bytes : Slice U8) (rows : Slice http1.lines.Row)
    (names : Names LINES) (ctx : ServerSendCtx) (hs : e.status = 100#u16)
    (hv : e.version = http1.start.Version.HTTP_11) (hr : e.request = false) :
    ∃ facts, Encoder.response_facts kK e (h0 bytes rows) names ctx .None = ok facts := by
  by_cases ver : http1.start.Version.at_least_11 ctx.request_version = ok true
  · exact ⟨_, facts_100 kK e bytes rows names ctx ver hs hv hr⟩
  have old : http1.start.Version.at_least_11 ctx.request_version = ok false := by
    simp only [Http1Bridge.at_least_11_spec, ok.injEq] at ver ⊢
    exact Bool.eq_false_iff.mpr ver
  have same : http1.start.Version.Insts.CoreCmpPartialEqVersion.eq http1.start.Version.HTTP_11
      http1.start.Version.HTTP_11 = ok true := by
    rw [Http1Bridge.version_eq_spec, Http1Bridge.version_HTTP_11_eq]
    rfl
  have reject : http1.send.response_head kK e.knowledge ctx (h0 bytes rows) names
      (http1.start.Version.HTTP_11, 100#u16) .None = ok false := by
    simp (config := { decide := true }) [http1.send.response_head, same, Http1Bridge.is_10_spec,
      fields_ok_empty, repeats_empty, old]
  obtain ⟨a, read⟩ := asked_ok ctx.method
  have checked := response_ok_100 kK e (h0 bytes rows).bytes (h0 bytes rows).rows
    (h0 bytes rows).section (h0_section bytes rows) hs a
  rw [Http1Rfc.SendHead.response_facts_eq, read, bind_ok, checked, bind_ok, hv, hs, reject, bind_ok]
  exact ⟨_, rfl⟩

private theorem automatic_head {e start : Encoder K LINES} {out data empty : Slice U8}
    (room : 17 ≤ out.val.length) (nil : empty.val = [])
    (ran : Encoder.status_line kK e out http1.start.Version.HTTP_11 100#u16 empty =
      ok (.Ok (), start, data)) (ctx : ServerSendCtx) :
    ∃ result, Encoder.head kK start data (.Response ctx) .None = ok result := by
  apply (head_iff_validation kK (status_started kK ran) _ _).mpr
  have idle : e.state = .Idle := by
    by_contra bad
    have refused := Http1Bridge.Encoder.status_line_refused kK e out
      http1.start.Version.HTTP_11 100#u16 empty (by grind)
    rw [ran] at refused
    cases Result.ok_injective refused
  refine (status_line_100 kK e idle out room empty nil).elim fun first rest =>
    rest.elim fun buf spec => ?_
  have eq := Result.ok_injective (ran.symm.trans spec.1)
  cases eq
  have more := And.right (And.right (And.right spec))
  have zero := spec.2.2.1
  obtain ⟨req, status, version, _⟩ := more
  intro _ sec rows bytes hd names sectionRead _ headers _
  rw [zero, written_section_zero] at sectionRead
  cases Result.ok_injective sectionRead
  rw [zero, headers_new_empty] at headers
  cases Result.ok_injective headers
  exact facts_return kK _ _ _ names ctx status version req


theorem continue_returns (queues : RetryQueues s)
    (clock : ∀ c t, ∃ date, cC.date c t = ok date) (info : connection.Info) :
    ∃ next, rules.Http1.continue_now aR aM cB hH kK cC s info = ok next := by
  obtain ⟨r, sent⟩ := interim_sent s.rules 100#u16 false
  have get := TableProofs.get_spec s.exchanges s.oldest
  generalize (s.exchanges.rows.val[s.oldest.val]?).bind TableProofs.valueOf = record at get
  simp only [rules.Http1.continue_now, sent, get, bind_ok]
  cases record with
  | none => exact ⟨_, rfl⟩
  | some req =>
    obtain ⟨date, today⟩ := date_returns aR aM cB hH kK cC clock { s with rules := r }
    let empty := (Std.Array.empty U8).to_slice
    have automatic : ∃ rc, rules.automatic_context = ok rc := ⟨_, rfl⟩
    obtain ⟨rc, auto⟩ := automatic
    obtain ⟨ctx, context⟩ := response_context_returns req.request empty rc date false info.received
    have short : ∃ head, Short.new = ok head := ⟨_, rfl⟩
    obtain ⟨head, made⟩ := short
    have room : ∃ out back, Short.room head = ok (out, back) ∧ 17 ≤ out.val.length := by
      simp only [Short.room, Array.to_slice_mut, bind_ok, lift]
      refine ⟨_, _, rfl, ?_⟩
      simp
    obtain ⟨out, back, view, size⟩ := room
    refine (status_line_returns kK s.encoder out http1.start.Version.HTTP_11 100#u16 empty).elim
      fun result status => ?_
    obtain ⟨answer, e, data⟩ := result
    unfold empty at context status
    simp only [today, lift, auto, context, made, view, status, bind_ok, uncurry_apply_pair]
    cases answer with
    | Err _ => exact ⟨_, rfl⟩
    | Ok u =>
      cases u
      refine (automatic_head kK size rfl status ctx).elim fun result encoded => ?_
      obtain ⟨answer, final, output⟩ := result
      simp only [encoded, bind_ok, uncurry_apply_pair]
      cases answer with
      | Err _ => exact ⟨_, rfl⟩
      | Ok len =>
        dsimp only
        split
        · exact ⟨_, rfl⟩
        · have keep : ∃ kept, Short.keep (back output) len = ok kept := by
            unfold Short.keep
            split <;> exact ⟨_, rfl⟩
          obtain ⟨kept, read⟩ := keep
          simp only [read, rules.Http1.active, bind_ok]
          exact send_returns aR aM cB hH kK cC (by exact queues) _

end Http1EnginePorts.Response
