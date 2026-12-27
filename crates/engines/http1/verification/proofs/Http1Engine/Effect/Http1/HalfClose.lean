module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Send
public import Http1Engine.Effect.Rules.HalfClose
import all FictionetEngineHttp1.Groups.rules_Http1_half_close
@[expose] public section

/-! # Effect lemma for `rules.Http1.half_close` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Next read state chosen by `rules.Http1.half_close`. -/
def halfCloseRead (peer_ended : Bool) : Read :=
  if peer_ended then .Ended else .Discard

/-- Exact run relation of `rules.Http1.half_close`. -/
inductive HalfCloseRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | alreadyEnded (hw : s.write = .Ended) (r1 : connection.Rules PENDING)
      (hr1 : connection.Rules.half_close s.rules = ok r1)
      (hs' : s' = { s with read := halfCloseRead s.connection.peer_ended, write := .Ended, rules := r1 })
  | sendFinish (hw : s.write ≠ .Ended) (r1 : connection.Rules PENDING)
      (hr1 : connection.Rules.half_close s.rules = ok r1)
      (hsend : rules.Http1.send aR aM cB hH kK cC
        { s with
          read := halfCloseRead s.connection.peer_ended, write := .Ended, rules := r1
          last_activity := s.now }
        Wire.Finish = ok s')

/-- Two-way effect lemma for `rules.Http1.half_close`. -/
theorem half_close_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.half_close aR aM cB hH kK cC s = ok s' ↔
      HalfCloseRun aR aM cB hH kK cC s s' := by
  have hread : (if s.connection.peer_ended then ok Read.Ended else ok Read.Discard) =
      ok (halfCloseRead s.connection.peer_ended) := by
    unfold halfCloseRead; cases s.connection.peer_ended <;> rfl
  unfold rules.Http1.half_close
  constructor
  · intro h
    cases hw : s.write with
    | Ended =>
      rw [hw] at h; simp only [bind_ok, hread, ↓reduceIte] at h
      ok_simp h; obtain ⟨r1, hr1, hs'⟩ := h
      exact .alreadyEnded hw r1 hr1 hs'.symm
    | Ready | Body _ =>
      rw [hw] at h; simp only [bind_ok, hread, Bool.false_eq_true, ↓reduceIte, active_eq] at h
      ok_simp h; obtain ⟨r1, hr1, hsend⟩ := h
      exact .sendFinish (by rw [hw]; simp) r1 hr1 hsend
  · intro h
    cases h with
    | alreadyEnded hw r1 hr1 hs' =>
      simp [hw, hread, hr1, hs']
    | sendFinish hw r1 hr1 hsend =>
      cases hw' : s.write with
      | Ended => exact absurd hw' hw
      | Ready | Body _ => simp [hread, hr1, active_eq, hsend]

/-- Postcondition of `rules.Http1.half_close`. -/
structure HalfClosePost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  rules : connection.Rules.half_close s.rules = ok s'.rules
  read : s'.read = .Discard ∨ s'.read = .Ended
  write : s'.write = .Ended
  connection : s'.connection = s.connection
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below
  exchanges : s'.exchanges = s.exchanges
  oldest : s'.oldest = s.oldest
  user : s'.user = s.user
  handoff : s'.pending_handoff = s.pending_handoff

theorem half_close_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.half_close aR aM cB hH kK cC s) fun s' => HalfClosePost s s' := by
  intro s' h
  have hre : halfCloseRead s.connection.peer_ended = .Discard ∨
      halfCloseRead s.connection.peer_ended = .Ended := by
    unfold halfCloseRead; cases s.connection.peer_ended <;> simp
  cases (half_close_iff aR aM cB hH kK cC s s').mp h with
  | alreadyEnded _ r1 hr1 hs' =>
    subst hs'
    exact { server := rfl, config := rfl, rules := hr1, read := hre, write := rfl,
            connection := rfl, decoder := rfl, reading := rfl, segment := rfl,
            carry := rfl, below := rfl, exchanges := rfl, oldest := rfl, user := rfl, handoff := rfl }
  | sendFinish _ r1 hr1 hsend =>
    obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC _ _ s' hsend
    exact { server := sc.server, config := sc.config, rules := sc.rules ▸ hr1,
            read := sc.read ▸ hre, write := sc.write, connection := sc.connection,
            decoder := sc.decoder, reading := sc.reading, segment := sc.segment,
            carry := sc.carry, below := sc.below, exchanges := sc.exchanges,
            oldest := sc.oldest, user := hu, handoff := sc.handoff }

end Http1EngineRuns
