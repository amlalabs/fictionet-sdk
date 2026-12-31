module
public import Http1Engine.Effect.Http1.Shared
public import Http1Engine.Effect.Rules.Pending
import all FictionetEngineHttp1.Groups.connection_Rules_impl_pending
import all FictionetEngineHttp1.Groups.rules_Http1_insert
import all FictionetEngineHttp1.Groups.Http1_octets
@[expose] public section

/-! # Effect lemma for `rules.Http1.insert` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Characterization of the initial exchange record created by `rules.Http1.insert`. -/
structure FreshExchangePost (head : Option H) (ex : Exchange H) : Prop where
  head_eq : ex.head = head
  method_eq : ex.request.method = alloc.vec.Vec.new U8
  version_eq : ex.request.version = fictionet_proto_http1.http1.start.Version.HTTP_11
  te_eq : ex.request.te = none
  upgrade_eq : ex.request.upgrade = none

/-- Exact run relation of `rules.Http1.insert`. -/
inductive InsertRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (head : Option H) (o : Option Usize) : Prop where
  | inserted (ex : Exchange H) (hex : FreshExchangePost head ex)
      (row : Usize) (t' : fictionet_core.table.Table U64 (Exchange H) PENDING)
      (hins : fictionet_core.table.Table.insert s.exchanges number ex = ok (.Ok row, t'))
      (ho : o = some row)
      (hs' : s' = { s with exchanges := t',
                           oldest := if s.rules.pending = 1#usize then row else s.oldest })
  | overrun (ex : Exchange H) (hex : FreshExchangePost head ex)
      (err : U64 × Exchange H)
      (t' : fictionet_core.table.Table U64 (Exchange H) PENDING)
      (hins : fictionet_core.table.Table.insert s.exchanges number ex = ok (.Err err, t'))
      (ho : o = none)
      (hs' : s' = { s with exchanges := t', overrun := true })

/-- Two-way effect lemma for `rules.Http1.insert`. -/
theorem http1_insert_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (head : Option H) (o : Option Usize) :
    rules.Http1.insert aR aM cB hH kK cC s number head = ok (o, s') ↔
      InsertRun s s' number head o := by
  unfold rules.Http1.insert
  constructor
  · intro h
    ok_simp h
    obtain ⟨res, h⟩ := h
    obtain ⟨t', ht', h⟩ := h
    cases res with
    | Ok row =>
      simp only [Http1EngineRules.rules_pending_eq, bind_ok] at h
      split at h
      · rename_i hp1
        ok_simp h; obtain ⟨rfl, rfl⟩ := h
        exact .inserted _
          { head_eq := rfl, method_eq := rfl, version_eq := rfl, te_eq := rfl, upgrade_eq := rfl }
          row t' ht' rfl (by simp [hp1])
      · rename_i hnp1
        ok_simp h; obtain ⟨rfl, rfl⟩ := h
        exact .inserted _
          { head_eq := rfl, method_eq := rfl, version_eq := rfl, te_eq := rfl, upgrade_eq := rfl }
          row t' ht' rfl (by simp [hnp1])
    | Err err =>
      ok_simp h; obtain ⟨rfl, rfl⟩ := h
      exact .overrun _
        { head_eq := rfl, method_eq := rfl, version_eq := rfl, te_eq := rfl, upgrade_eq := rfl }
        err t' ht' rfl rfl
  · intro h
    cases h with
    | inserted ex hex row t' hins ho hs' =>
      cases ex; cases ‹RequestFacts›
      have hh := hex.head_eq; have hm := hex.method_eq; have hv := hex.version_eq
      have hte := hex.te_eq; have hup := hex.upgrade_eq
      simp only at hh hm hv hte hup; subst hh hm hv hte hup
      rw [hins]; simp only [bind_ok, Http1EngineRules.rules_pending_eq]
      by_cases hp1 : s.rules.pending = 1#usize
      · simp [hp1, ho, hs']
      · simp [hp1, ho, hs']
    | overrun ex hex err t' hins ho hs' =>
      cases ex; cases ‹RequestFacts›
      have hh := hex.head_eq; have hm := hex.method_eq; have hv := hex.version_eq
      have hte := hex.te_eq; have hup := hex.upgrade_eq
      simp only at hh hm hv hte hup; subst hh hm hv hte hup
      rw [hins]; simp [ho, hs']

/-- Pure operational outcome of `rules.Http1.insert`. -/
inductive InsertOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (head : Option H) (o : Option Usize) : Prop where
  | inserted (ex : Exchange H) (row : Usize) (t' : fictionet_core.table.Table U64 (Exchange H) PENDING)
      (hhead : ex.head = head)
      (hins : fictionet_core.table.Table.insert s.exchanges number ex = ok (.Ok row, t'))
      (ho : o = some row)
      (hs' : s' = { s with exchanges := t',
                           oldest := if s.rules.pending = 1#usize then row else s.oldest })
  | overrun (ex : Exchange H) (err : U64 × Exchange H)
      (t' : fictionet_core.table.Table U64 (Exchange H) PENDING)
      (hhead : ex.head = head)
      (hins : fictionet_core.table.Table.insert s.exchanges number ex = ok (.Err err, t'))
      (ho : o = none)
      (hs' : s' = { s with exchanges := t', overrun := true })

theorem http1_insert_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (head : Option H) (o : Option Usize)
    (hins : rules.Http1.insert aR aM cB hH kK cC s number head = ok (o, s')) :
    InsertOutcome s s' number head o := by
  cases (http1_insert_iff aR aM cB hH kK cC s s' number head o).mp hins with
  | inserted ex hex row t' ht' ho hs' => exact .inserted ex row t' hex.head_eq ht' ho hs'
  | overrun ex hex err t' ht' ho hs' => exact .overrun ex err t' hex.head_eq ht' ho hs'

theorem http1_insert_sameCore (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (head : Option H) (o : Option Usize)
    (hins : rules.Http1.insert aR aM cB hH kK cC s number head = ok (o, s')) :
    SameCore { s with exchanges := s'.exchanges, oldest := s'.oldest } s' ∧ s'.user = s.user := by
  cases (http1_insert_iff aR aM cB hH kK cC s s' number head o).mp hins with
  | inserted _ _ _ _ _ _ hs' => subst hs'; exact ⟨SameCore.refl _, rfl⟩
  | overrun _ _ _ _ _ _ hs' => subst hs'; exact ⟨SameCore.of_rfl, rfl⟩

/-- `insert` leaves the octets of the last head as they are. -/
theorem http1_insert_octets {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {ring : connection.Rules PENDING} {number : U64} {head : Option H} {o : Option Usize}
    (run : rules.Http1.insert aR aM cB hH kK cC { s with rules := ring } number head = ok (o, s')) :
    Http1.octets aR aM cB hH kK cC s' = Http1.octets aR aM cB hH kK cC s := by
  cases (http1_insert_iff ..).mp run with
  | inserted _ _ _ _ _ _ eq | overrun _ _ _ _ _ _ eq => subst eq; rfl

/-- `insert` leaves the rule state as it is. -/
theorem insert_rules (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (head : Option H) :
    Ok (rules.Http1.insert aR aM cB hH kK cC s number head) fun p => p.2.rules = s.rules := fun p h =>
  (http1_insert_sameCore aR aM cB hH kK cC s p.2 number head p.1 h).1.rules

end Http1EngineRuns
