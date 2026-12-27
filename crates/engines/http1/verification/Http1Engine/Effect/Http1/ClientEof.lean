module
public import Http1Engine.Effect.Http1.Emit
import all FictionetEngineHttp1.Groups.rules_Http1_client_eof_loop
@[expose] public section

/-! # Effect lemma for `rules.Http1.client_eof` and `rules.Http1.client_eof_loop` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientEofEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Loop invariant for `rules.Http1.client_eof_loop`. -/
theorem client_eof_loop_core (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (num : U64) (left : Usize) :
    Ok (rules.Http1.client_eof_loop aR aM cB hH kK cC s0 num left) fun s1 =>
      SameCore s0 s1 ∧ ∃ es, Pushed s0.user s1.user es ∧
        ∀ e ∈ es, ∃ n, e = Event.Error n fictionet_engine_http1.Error.Incomplete := by
  revert s0 num left
  apply rules.Http1.client_eof_loop.fixpoint_induct
    (motive := fun f => ∀ (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE) (num : U64) (left : Usize),
      Ok (f s0 num left) fun s1 =>
        SameCore s0 s1 ∧ ∃ es, Pushed s0.user s1.user es ∧
          ∀ e ∈ es, ∃ n, e = Event.Error n fictionet_engine_http1.Error.Incomplete)
  · exact Ok.admissible3 (fun (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE) (_ : U64) (_ : Usize)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) =>
      SameCore s0 s1 ∧ ∃ es, Pushed s0.user s1.user es ∧
        ∀ e ∈ es, ∃ n, e = Event.Error n fictionet_engine_http1.Error.Incomplete)
  · intro f ih s0 num left s1 h1
    dsimp only at h1
    split at h1
    · ok_simp h1
      obtain ⟨s_a, ha, h1⟩ := h1
      obtain ⟨num1, -, h1⟩ := h1
      obtain ⟨left1, -, h1⟩ := h1
      obtain ⟨sc_a, hp_a⟩ := emit_core aR aM cB hH kK cC s0 _ s_a ha
      obtain ⟨sc_b, es_b, hp_b, hb_b⟩ := ih s_a num1 left1 s1 h1
      refine ⟨sc_a.trans sc_b, ?_⟩
      rcases hp_a with ⟨-, hp_a⟩ | ⟨-, hp_a⟩
      · refine ⟨[Event.Error num fictionet_engine_http1.Error.Incomplete] ++ es_b,
          hp_a.trans hp_b, fun e he => ?_⟩
        rcases List.mem_append.mp he with h1' | h2'
        · simp at h1'; subst h1'; exact ⟨num, rfl⟩
        · exact hb_b e h2'
      · exact ⟨es_b, by simpa using hp_a.trans hp_b, hb_b⟩
    · ok_simp h1; subst h1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩

/-- Exact witness structure for `rules.Http1.client_eof`. -/
structure ClientEofRun (s0 s_out : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  num : U64
  left : Usize
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hnum : connection.Rules.impl.first s0.rules = ok num
  hleft : connection.Rules.impl.pending s0.rules = ok left
  hloop : rules.Http1.client_eof_loop aR aM cB hH kK cC
    { s0 with connection := { s0.connection with peer_ended := true } } num left = ok s1
  hcl : rules.Http1.close aR aM cB hH kK cC s1 = ok s_out

/-- Exact two-way effect lemma for `rules.Http1.client_eof`. -/
theorem client_eof_iff (s0 s_out : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.client_eof aR aM cB hH kK cC s0 = ok s_out ↔
    Nonempty (ClientEofRun aR aM cB hH kK cC s0 s_out) := by
  constructor
  · intro h
    unfold rules.Http1.client_eof at h
    ok_simp h
    obtain ⟨num, hnum, h⟩ := h
    obtain ⟨left, hleft, h⟩ := h
    obtain ⟨s1, hloop, hcl⟩ := h
    exact ⟨{ num := num, left := left, s1 := s1, hnum := hnum, hleft := hleft, hloop := hloop, hcl := hcl }⟩
  · intro ⟨r⟩
    unfold rules.Http1.client_eof
    rw [r.hnum]; simp only [bind_ok]; rw [r.hleft]; simp only [bind_ok]
    rw [r.hloop]; simp only [bind_ok]; exact r.hcl

/-- Effect lemma for `rules.Http1.client_eof`. -/
structure ClientEofPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  mid : Http1 B H K C HEAD LINES PENDING USER WIRE
  core : SameCore { s with connection := { s.connection with peer_ended := true } } mid
  close : rules.Http1.close aR aM cB hH kK cC mid = ok s'
  user_push : ∃ es, Pushed s.user mid.user es ∧
    ∀ e ∈ es, ∃ n, e = Event.Error n fictionet_engine_http1.Error.Incomplete

theorem client_eof_effect (s0 s_out : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (heof : rules.Http1.client_eof aR aM cB hH kK cC s0 = ok s_out) :
    Nonempty (ClientEofPost aR aM cB hH kK cC s0 s_out) := by
  obtain ⟨r⟩ := (client_eof_iff aR aM cB hH kK cC s0 s_out).mp heof
  obtain ⟨sc1, hpush1⟩ := client_eof_loop_core aR aM cB hH kK cC
    { s0 with connection := { s0.connection with peer_ended := true } } r.num r.left r.s1 r.hloop
  exact ⟨{ mid := r.s1, core := sc1, close := r.hcl, user_push := hpush1 }⟩

end ClientEofEffect

end Http1EngineRuns
