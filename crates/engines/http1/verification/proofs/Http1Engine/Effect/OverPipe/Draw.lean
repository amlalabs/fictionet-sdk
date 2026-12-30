import Http1Engine.Effect.OverPipe.Provider
import Http1Engine.Effect.Timeout.CancelSpace

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Http1EngineReturns Streams.Pipe
set_option autoImplicit false

namespace Http1EngineOverPipe

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

open Http1EngineRuns Http1EngineLengthBody

def Public (s : Engine) : Prop :=
  ∃ cfg opened turns, Http1Timeout.Run driver cfg opened turns s

variable {aR aM cB hH kK cC} {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem Public.calls (past : Public aR aM cB hH kK cC s) (ops : Supplied aR aM cB hH kK cC) :
    AtState aR aM cB hH kK cC s := by
  obtain ⟨_,_,_,run⟩ := past
  exact (public_returns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE).2 ops _ _ _ _ run

theorem Public.more (past : Public aR aM cB hH kK cC s) (call : Http1Timeout.Call B H)
    (ran : Http1Timeout.Returned driver s call next) : Public aR aM cB hH kK cC next := by
  obtain ⟨cfg,opened,_,run⟩ := past
  exact ⟨cfg,opened,_,.more run ran⟩

private theorem segment_positive {cfg t turns} (run : Http1Timeout.Run driver cfg t turns s) :
    0 < cfg.stream_segment.val := by
  induction run with
  | more _ _ ih => exact ih
  | start made =>
    cases (http1_new_iff aR aM cB hH kK cC _ _ _ _ _ _).mp made
    case unfit | noDecoder => contradiction
    rename_i fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    cases (http1_fits_iff aR aM cB hH kK cC _ _ _).mp fits
    case checked =>
      rename_i check
      simp [configFits] at check
      scalar_tac
    all_goals contradiction

def frontSize : Option (Wire B) → Nat
  | none => 0
  | some (.Octets bytes _) => olen bytes + 1
  | some _ => 1

theorem draw_less {item} (past : Public aR aM cB hH kK cC s)
    (run : Http1.give_below aR aM cB hH kK cC s = ok (some item, next)) :
    next.wire.len.val < s.wire.len.val ∨
      (next.wire.len = s.wire.len ∧ frontSize next.front < frontSize s.front) := by
  cases (give_down_iff ..).mp run
  case empty => contradiction
  case octetsSplit bytes _ front len size _ _ lt _ rest _ cut _ eq =>
    subst next
    obtain ⟨_, _, _, run⟩ := past
    obtain ⟨_, _, record⟩ := (Http1Timeout.history_of_run aR aM cB hH kK cC run).trace
    have positive := segment_positive run
    have length := octets_len aR bytes len size
    have shorter := octets_part aR cB bytes _ len (Nat.le_of_lt lt) length.le rest cut
    rw [core.cmp.impls.OrdUsize.min_val, record.settings] at shorter
    refine .inr ⟨rfl, ?_⟩
    simp only [front, frontSize, shorter]
    scalar_tac
  all_goals
    rename_i back _ popped _ eq
    subst next
    have cost := Http1Timeout.pop_cost popped
    by_cases none : back = Option.none
    · rcases lt_or_eq_of_le cost.1 with less | same
      · exact .inl less
      right
      exact ⟨UScalar.eq_of_val_eq same, by simp_all only [frontSize, Nat.zero_lt_succ]⟩
    · exact .inl (cost.2 none)

end Http1EngineOverPipe
