module
public import Http1Engine.Effect.Http1.Shared
public import Http1Engine.Effect.Rules.First
public import Http1Engine.Effect.Rules.Pending
import all FictionetEngineHttp1.Groups.connection_Rules_impl_first
import all FictionetEngineHttp1.Groups.connection_Rules_impl_pending
import all FictionetEngineHttp1.Groups.rules_Http1_drop_oldest
@[expose] public section

/-! # Effect lemma for `rules.Http1.drop_oldest` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.drop_oldest`. -/
inductive DropOldestRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | empty (r : Option (U64 × Exchange H)) (t1 : fictionet_core.table.Table U64 (Exchange H) PENDING)
      (hrem : fictionet_core.table.Table.remove s.exchanges s.oldest = ok (r, t1))
      (hp : s.rules.pending = 0#usize)
      (hs' : s' = { s with exchanges := t1, oldest := 0#usize })
  | nonEmpty (r : Option (U64 × Exchange H)) (t1 : fictionet_core.table.Table U64 (Exchange H) PENDING)
      (hrem : fictionet_core.table.Table.remove s.exchanges s.oldest = ok (r, t1))
      (hp : s.rules.pending ≠ 0#usize) (o : Option Usize)
      (hfind : fictionet_core.table.Table.find Is.Insts.Fictionet_coreTableMatchesU64 t1 s.rules.first = ok o)
      (hs' : s' = { s with exchanges := t1, oldest := o.getD 0#usize })

/-- Two-way effect lemma for `rules.Http1.drop_oldest`. -/
theorem drop_oldest_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.drop_oldest aR aM cB hH kK cC s = ok s' ↔ DropOldestRun s s' := by
  unfold rules.Http1.drop_oldest
  constructor
  · intro h
    ok_simp h
    obtain ⟨r, h⟩ := h
    obtain ⟨t1, ht1, h⟩ := h
    obtain ⟨i, hi, h⟩ := h
    rw [Http1EngineRules.rules_pending_eq, ok_eq_ok] at hi
    subst hi
    split at h
    · rename_i hne0
      have hne : s.rules.pending ≠ 0#usize := by simpa using hne0
      ok_simp h
      obtain ⟨i1, hi1, h⟩ := h
      rw [Http1EngineRules.rules_first_eq, ok_eq_ok] at hi1
      subst hi1
      obtain ⟨o, ho, h⟩ := h
      cases o with
      | none => exact .nonEmpty r t1 ht1 hne none ho (ok_eq_ok.mp h).symm
      | some row => exact .nonEmpty r t1 ht1 hne (some row) ho (ok_eq_ok.mp h).symm
    · rename_i heq0
      have heq : s.rules.pending = 0#usize := UScalar.eq_of_val_eq (by simpa using heq0)
      exact .empty r t1 ht1 heq (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | empty r t1 hrem hp hs' =>
      rw [hrem]; simp only [bind_ok, Http1EngineRules.rules_pending_eq]; simp [hp, hs']
    | nonEmpty r t1 hrem hp o hfind hs' =>
      have hp' : s.rules.pending.val ≠ 0 := fun h0 => hp (UScalar.eq_of_val_eq h0)
      cases o <;> simp [hrem, Http1EngineRules.rules_pending_eq, hp', Http1EngineRules.rules_first_eq,
        hfind, hs']

theorem drop_oldest_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok s') :
    ∃ r t1,
      fictionet_core.table.Table.remove s.exchanges s.oldest = ok (r, t1) ∧
      ((s.rules.pending = 0#usize ∧ s' = { s with exchanges := t1, oldest := 0#usize }) ∨
       (s.rules.pending ≠ 0#usize ∧ ∃ o,
         fictionet_core.table.Table.find Is.Insts.Fictionet_coreTableMatchesU64 t1 s.rules.first =
           ok o ∧
         s' = { s with exchanges := t1, oldest := o.getD 0#usize })) := by
  cases (drop_oldest_iff aR aM cB hH kK cC s s').mp hdrop with
  | empty r t1 hrem hp hs' => exact ⟨r, t1, hrem, Or.inl ⟨hp, hs'⟩⟩
  | nonEmpty r t1 hrem hp o hfind hs' => exact ⟨r, t1, hrem, Or.inr ⟨hp, o, hfind, hs'⟩⟩

/-- Fields preserved unconditionally by `rules.Http1.drop_oldest`. -/
structure DropOldestMeta (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  rules : s'.rules = s.rules
  read : s'.read = s.read
  write : s'.write = s.write
  connection : s'.connection = s.connection
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below
  user : s'.user = s.user
  handoff : s'.pending_handoff = s.pending_handoff

theorem drop_oldest_meta (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok s') :
    DropOldestMeta s s' := by
  cases (drop_oldest_iff aR aM cB hH kK cC s s').mp hdrop with
  | empty _ _ _ _ hs' | nonEmpty _ _ _ _ _ _ hs' =>
    subst hs'
    exact { server := rfl, config := rfl, rules := rfl, read := rfl, write := rfl,
            connection := rfl, decoder := rfl, reading := rfl, segment := rfl,
            carry := rfl, below := rfl, user := rfl, handoff := rfl }

end Http1EngineRuns
