module
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Rules.First
public import Http1Engine.Effect.Rules.Pending
public import Http1Engine.Effect.Rules.EndRequests
import all FictionetEngineHttp1.Groups.connection_Rules_impl_first
import all FictionetEngineHttp1.Groups.connection_Rules_impl_pending
import all FictionetEngineHttp1.Groups.rules_Http1_hand_over
@[expose] public section

/-! # Effect lemma for `rules.Http1.hand_over` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok Pushed Benign ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Shared tail of `rules.Http1.hand_over`. -/
structure HandOverTail (s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (hand : Handoff) where
  r : connection.Rules PENDING
  hr : connection.Rules.end_requests s1.rules = ok r
  hemit : rules.Http1.emit aR aM cB hH kK cC
    { s1 with rules := r, handed := true, connection := { s1.connection with live := false } }
    (Event.HandedOff hand.number hand.tunnel) = ok s'

/-- Exact run relation of `rules.Http1.hand_over`. -/
inductive HandOverRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (hand : Handoff) : Prop where
  | server (hsrv : s.server = true) (tail : HandOverTail aR aM cB hH kK cC s s' hand)
  | clientIdle (hsrv : s.server = false) (hp : s.rules.pending = 0#usize)
      (tail : HandOverTail aR aM cB hH kK cC s s' hand)
  | clientPending (hsrv : s.server = false) (hp : s.rules.pending ≠ 0#usize)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hrec : rules.Http1.emit aR aM cB hH kK cC s
        (Event.Recovery s.rules.first
          (core.num.U64.wrapping_add s.rules.first (UScalar.cast .U64 s.rules.pending))
          s.history.pipelined false true) = ok s1)
      (tail : HandOverTail aR aM cB hH kK cC s1 s' hand)

/-- Two-way effect lemma for `rules.Http1.hand_over`. -/
theorem hand_over_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (hand : Handoff) :
    rules.Http1.hand_over aR aM cB hH kK cC s hand = ok s' ↔
      HandOverRun aR aM cB hH kK cC s s' hand := by
  unfold rules.Http1.hand_over
  constructor
  · intro h
    ok_simp h
    obtain ⟨s1, h1, h⟩ := h
    obtain ⟨r, hr, hemit⟩ := h
    have tail : HandOverTail aR aM cB hH kK cC s1 s' hand := { r := r, hr := hr, hemit := hemit }
    cases hsrv : s.server with
    | true =>
      rw [hsrv] at h1; simp only [↓reduceIte, ok_eq_ok] at h1; subst h1
      exact .server hsrv tail
    | false =>
      rw [hsrv] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, Http1EngineRules.rules_pending_eq, bind_ok] at h1
      split at h1
      · rename_i hne
        simp only [Http1EngineRules.rules_first_eq, lift, bind_ok] at h1
        exact .clientPending hsrv (bne_iff_ne.mp hne) s1 h1 tail
      · rename_i hz
        simp only [ok_eq_ok] at h1; subst h1
        exact .clientIdle hsrv (UScalar.eq_of_val_eq (by simpa using hz)) tail
  · intro h
    cases h with
    | server hsrv tail =>
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = a := fun _ _ => by simp [hsrv]
      rw [hite]; simp only [bind_ok]; rw [tail.hr]; simp only [bind_ok]; exact tail.hemit
    | clientIdle hsrv hp tail =>
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = b := fun _ _ => by simp [hsrv]
      rw [hite]; rw [Http1EngineRules.rules_pending_eq]
      simp only [bind_ok, hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [tail.hr]; simp only [bind_ok]; exact tail.hemit
    | clientPending hsrv hp s1 hrec tail =>
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = b := fun _ _ => by simp [hsrv]
      have hbne : (s.rules.pending != 0#usize) = true := bne_iff_ne.mpr hp
      rw [hite]; rw [Http1EngineRules.rules_pending_eq]
      simp only [bind_ok, hbne, ↓reduceIte, Http1EngineRules.rules_first_eq, lift]
      rw [hrec]; simp only [bind_ok]; rw [tail.hr]; simp only [bind_ok]; exact tail.hemit

/-- Postcondition of `rules.Http1.hand_over`. -/
structure HandOverPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  rules : connection.Rules.end_requests s.rules = ok s'.rules
  read : s'.read = s.read
  not_live : s'.connection.live = false
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below
  user_quiet : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e

private theorem hand_over_tail_post {s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {hand : Handoff} (sc1 : SameCore s s1) {es1 : List (Event B)} (hp1 : Pushed s.user s1.user es1)
    (hb1 : ∀ e ∈ es1, QuietEvt e) (tail : HandOverTail aR aM cB hH kK cC s1 s' hand) :
    HandOverPost s s' := by
  obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC _ _ s' tail.hemit
  have hpush : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
    rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
    · refine ⟨es1 ++ [Event.HandedOff hand.number hand.tunnel], hp1.trans hp2, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact hb1 e he
      · simp at he; subst he; simp [QuietEvt, Benign]
    · exact ⟨es1, by simpa using hp1.trans hp2, hb1⟩
  exact {
    server := sc2.server.trans sc1.server
    config := sc2.config.trans sc1.config
    rules := sc2.rules ▸ (sc1.rules ▸ tail.hr)
    read := sc2.read.trans sc1.read
    not_live := by rw [sc2.connection]
    decoder := sc2.decoder.trans sc1.decoder
    reading := sc2.reading.trans sc1.reading
    segment := sc2.segment.trans sc1.segment
    carry := sc2.carry.trans sc1.carry
    below := sc2.below.trans sc1.below
    user_quiet := hpush
  }

theorem hand_over_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (hand : Handoff) :
    Ok (rules.Http1.hand_over aR aM cB hH kK cC s hand) fun s' => HandOverPost s s' := by
  intro s' h
  cases (hand_over_iff aR aM cB hH kK cC s s' hand).mp h with
  | server _ tail | clientIdle _ _ tail =>
    exact hand_over_tail_post aR aM cB hH kK cC (SameCore.refl s) (Pushed.refl _) (by simp) tail
  | clientPending _ _ s1 hrec tail =>
    obtain ⟨sc1, hp1⟩ := emit_core aR aM cB hH kK cC s _ s1 hrec
    rcases hp1 with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact hand_over_tail_post aR aM cB hH kK cC sc1 hp (by simp [QuietEvt, Benign]) tail
    · exact hand_over_tail_post aR aM cB hH kK cC sc1 hp (by simp) tail

end Http1EngineRuns
