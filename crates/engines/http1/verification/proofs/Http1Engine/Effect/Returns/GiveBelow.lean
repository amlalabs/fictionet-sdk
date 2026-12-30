import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.TimeoutHistory
import Http1Engine.Effect.Http1.RetryRest

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {cfg : Config} {opened : fictionet_core.Time}
variable {turns : List (Http1 B H K C HEAD LINES PENDING USER WIRE × Http1Timeout.Call B H)}


theorem give_below_returns (ops : Supplied aR aM cB hH kK cC)
    (run : Http1Timeout.Run driver cfg opened turns s) :
    Returns (Http1.give_below aR aM cB hH kK cC s) := by
  have covered := Http1Timeout.history_of_run aR aM cB hH kK cC run
  obtain ⟨ws, held, bound, _⟩ := covered.safe.1.2
  obtain ⟨q, popped, _⟩ := QueueProofs.pop_spec _ _ held
  suffices ∃ out next, Http1EngineRuns.GiveDownRun aR cB s next out by
    obtain ⟨out, next, down⟩ := this
    exact ⟨_, (Http1EngineRuns.give_down_iff aR aM cB hH kK cC s next out).mpr down⟩
  cases hf : s.front with
  | none => exact ⟨_, _, .empty hf rfl rfl⟩
  | some w =>
    cases w with
    | Finish => exact ⟨_, _, .finish hf _ q popped rfl rfl⟩
    | Close => exact ⟨_, _, .close hf _ q popped rfl rfl⟩
    | Octets bytes content =>
      let len := OctetsProofs.length bytes
      let count := core.cmp.impls.OrdUsize.min len s.config.stream_segment
      have size := OctetsProofs.len_spec aR bytes
      have paid : ∃ i, (if content then s.wire_octets - count else ok s.wire_octets) = ok i := by
        cases content
        · exact ⟨_, rfl⟩
        · rw [hf] at bound
          change Http1EngineLengthBody.olen bytes + _ ≤ _ at bound
          have length := Http1EngineLengthBody.octets_len aR bytes len size
          have fits : count.val ≤ s.wire_octets.val := by
            unfold count
            rw [core.cmp.impls.OrdUsize.min_val]
            omega
          obtain ⟨_, debit, _⟩ := TableProofs.ok_of_spec
            (Usize.sub_spec (x := s.wire_octets) (y := count) (by scalar_tac))
          exact ⟨_, debit⟩
      obtain ⟨i, debit⟩ := paid
      by_cases short : count < len
      · have cut := Http1EnginePorts.octets_part_returns aR cB ops.clone bytes
        obtain ⟨_, first⟩ := cut 0#usize count
        obtain ⟨_, rest⟩ := cut count len
        exact ⟨_, _, .octetsSplit bytes content hf len size i debit short _ _ first rest rfl rfl⟩
      · exact ⟨_, _, .octetsWhole bytes content hf len size i debit short _ q popped rfl rfl⟩

end Http1EngineReturns
