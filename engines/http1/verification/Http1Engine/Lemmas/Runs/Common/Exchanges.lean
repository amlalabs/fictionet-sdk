import Http1Engine.Lemmas.Rules.Server
import Http1Engine.Lemmas.LengthBody.Basics
import Http1Engine.Effect.Http1.Insert
import Http1Engine.Effect.Http1.DropOldest
import Table

/-! # The exchange table invariant

`ExchangesOk`: the exchange table holds one distinct row for each pending
request in `rules`, and `oldest` points to `rules.first` whenever a request is
pending. Guarantees `Http1::insert` never overruns when `rules.pending < PENDING`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section Exchanges

variable {H : Type} {P : Usize}

/-- The exchange table holds one distinct row for each pending request in
`rules`, and `oldest` points to `rules.first` whenever a request is pending. -/
structure ExchangesOk (t : fictionet_core.table.Table U64 (Exchange H) P) (oldest : Usize)
    (r : connection.Rules P) : Prop where
  distinct : TableProofs.Distinct t.rows.val
  keys : ∀ k : U64,
    (∃ i < P.val, t.rows.val[i]?.bind TableProofs.keyOf = some k) ↔
    Http1EngineRules.offOf r k < r.pending.val
  oldest_hit : 0 < r.pending.val → oldest.val < P.val ∧
    t.rows.val[oldest.val]?.bind TableProofs.keyOf = some r.first

theorem exchanges_new (t : fictionet_core.table.Table U64 (Exchange H) P)
    (ht : t.rows.val = List.replicate P.val none) (r : connection.Rules P)
    (hp : r.pending.val = 0) : ExchangesOk t 0#usize r := by
  refine { distinct := ?_, keys := ?_, oldest_hit := fun h => by omega }
  · intro i j hi _ k hk
    have hnone : t.rows.val[i] = none := by
      have : t.rows.val[i]? = some none := by rw [ht]; simp [show i < P.val by rw [← t.rows.property]; exact hi]
      rw [List.getElem?_eq_getElem hi] at this
      exact Option.some.inj this
    rw [hnone] at hk
    simp [TableProofs.keyOf] at hk
  · intro k
    rw [hp]
    constructor
    · rintro ⟨i, hi, hk⟩
      rw [ht] at hk
      simp [hi, TableProofs.keyOf] at hk
    · intro h; omega

theorem offOf_inj {r : connection.Rules P} {a b : U64}
    (h : Http1EngineRules.offOf r a = Http1EngineRules.offOf r b) : a = b := by
  unfold Http1EngineRules.offOf at h
  apply UScalar.eq_of_val_eq
  have ha := Http1EngineRules.u64_lt a
  have hb := Http1EngineRules.u64_lt b
  have hf := Http1EngineRules.u64_lt r.first
  omega

/-- A list of distinct naturals all below `n` has length at most `n`. -/
theorem nodup_lt_length : ∀ (n : Nat) (l : List Nat),
    l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => simp
    | cons x _ => exact absurd (hlt x (by simp)) (by omega)
  | succ n ih =>
    intro l hnd hlt
    let l' := l.filter (fun x => decide (x < n))
    have hnd' : l'.Nodup := hnd.filter _
    have hlt' : ∀ x ∈ l', x < n := by
      intro x hx
      simpa [l'] using (List.mem_filter.mp hx).2
    have hle' := ih l' hnd' hlt'
    let eqs := l.filter (fun x => decide (x = n))
    have hnd_e : eqs.Nodup := hnd.filter _
    have hlen_e : eqs.length ≤ 1 := by
      cases he : eqs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b _ =>
          have ha : a = n := by
            have : a ∈ eqs := by rw [he]; simp
            simpa [eqs] using (List.mem_filter.mp this).2
          have hb : b = n := by
            have : b ∈ eqs := by rw [he]; simp
            simpa [eqs] using (List.mem_filter.mp this).2
          rw [he, List.nodup_cons] at hnd_e
          exact absurd (by rw [ha, hb]; simp) hnd_e.1
    have hsum : ∀ (xs : List Nat), (∀ x ∈ xs, x < n + 1) →
        xs.length = (xs.filter (fun x => decide (x < n))).length +
          (xs.filter (fun x => decide (x = n))).length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        have hx := hxs x (by simp)
        have htail := ihx (fun y hy => hxs y (by simp [hy]))
        by_cases hxn : x < n
        · have hne : x ≠ n := by omega
          simp [hxn, hne, htail]; omega
        · have hxe : x = n := by omega
          simp [hxe, htail]; omega
    have := hsum l hlt
    dsimp only [l', eqs] at hle' hlen_e
    omega

/-- When `r.pending < P`, the exchange table has at least one vacant row. -/
theorem exchanges_has_vacant {t : fictionet_core.table.Table U64 (Exchange H) P} {oldest : Usize}
    {r : connection.Rules P} (hE : ExchangesOk t oldest r) (hlt : r.pending.val < P.val) :
    ∃ j, t.rows.val.findIdx? Option.isNone = some j := by
  cases hf : t.rows.val.findIdx? Option.isNone with
  | some j => exact ⟨j, rfl⟩
  | none =>
    exfalso
    rw [List.findIdx?_eq_none_iff] at hf
    have hall : ∀ i (hi : i < t.rows.val.length), ∃ kv, t.rows.val[i] = some kv := by
      intro i hi
      cases hx : t.rows.val[i] with
      | none =>
        have := hf t.rows.val[i] (List.getElem_mem hi)
        rw [hx] at this; simp at this
      | some kv => exact ⟨kv, rfl⟩
    let f : Nat → Nat := fun i =>
      match t.rows.val[i]? with
      | some (some kv) => Http1EngineRules.offOf r kv.1
      | _ => 0
    let offs := (List.range P.val).map f
    have hlen : t.rows.val.length = P.val := t.rows.property
    have hnd : offs.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      obtain ⟨kva, hka⟩ := hall a (by omega)
      obtain ⟨kvb, hkb⟩ := hall b (by omega)
      have fa : f a = Http1EngineRules.offOf r kva.1 := by
        simp [f, List.getElem?_eq_getElem (by omega : a < t.rows.val.length), hka]
      have fb : f b = Http1EngineRules.offOf r kvb.1 := by
        simp [f, List.getElem?_eq_getElem (by omega : b < t.rows.val.length), hkb]
      rw [fa, fb] at hab
      have keq := offOf_inj hab
      exact hE.distinct a b (by omega) (by omega) kva.1
        (by rw [hka]; rfl) (by rw [hkb, keq]; rfl)
    have hlt_all : ∀ x ∈ offs, x < r.pending.val := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hi
      obtain ⟨kv, hkv⟩ := hall i (by omega)
      have fi : f i = Http1EngineRules.offOf r kv.1 := by
        simp [f, List.getElem?_eq_getElem (by omega : i < t.rows.val.length), hkv]
      rw [fi]
      exact (hE.keys kv.1).mp ⟨i, hi, by
        rw [List.getElem?_eq_getElem (by omega : i < t.rows.val.length), hkv]; rfl⟩
    have := nodup_lt_length r.pending.val offs hnd hlt_all
    simp only [offs, List.length_map, List.length_range] at this
    omega

theorem offOf_next {r : connection.Rules P}
    (hnext : r.next_number.val = (r.first.val + r.pending.val) % 2 ^ 64)
    (hp : r.pending.val < 2 ^ 64) :
    Http1EngineRules.offOf r r.next_number = r.pending.val := by
  unfold Http1EngineRules.offOf
  have hf := Http1EngineRules.u64_lt r.first
  rw [hnext]
  omega

/-- Postcondition of inserting the next request into the exchange table. -/
structure ExchangesInsertPost (t' : fictionet_core.table.Table U64 (Exchange H) P)
    (oldest' : Usize) (r' : connection.Rules P)
    (res : core.result.Result Usize (U64 × Exchange H)) (row : Usize) : Prop where
  ok_eq : res = .Ok row
  row_lt : row.val < P.val
  exchanges : ExchangesOk t' oldest' r'

theorem exchanges_insert_ok {t t' : fictionet_core.table.Table U64 (Exchange H) P}
    {oldest oldest' : Usize} {r r' : connection.Rules P} {ex : Exchange H}
    {res : core.result.Result Usize (U64 × Exchange H)}
    (hE : ExchangesOk t oldest r)
    (hroom : r.pending.val < P.val)
    (hfirst : r'.first = r.first)
    (hpend : r'.pending.val = r.pending.val + 1)
    (hnext : r.next_number.val = (r.first.val + r.pending.val) % 2 ^ 64)
    (hins : fictionet_core.table.Table.insert t r.next_number ex = ok (res, t'))
    (holdest : oldest' = if r'.pending = 1#usize then
        (match res with | .Ok row => row | .Err _ => oldest) else oldest) :
    ∃ row : Usize, ExchangesInsertPost t' oldest' r' res row := by
  obtain ⟨r0, t0, hspec, hmatch⟩ := TableProofs.insert_spec t r.next_number ex
  rw [hspec] at hins
  simp only [ok_eq_ok, Prod.mk.injEq] at hins
  obtain ⟨rfl, rfl⟩ := hins
  obtain ⟨j, hj⟩ := exchanges_has_vacant hE hroom
  rw [hj] at hmatch
  obtain ⟨row, rfl, rfl, hrows⟩ := hmatch
  have hj_lt : row.val < P.val := by
    have := (List.findIdx?_eq_some_iff_getElem.mp hj).1
    rw [t.rows.property] at this
    exact this
  have hj_none : t.rows.val[row.val]? = some none := by
    have hget := (List.findIdx?_eq_some_iff_getElem.mp hj).2.1
    rw [List.getElem?_eq_getElem (by rw [t.rows.property]; exact hj_lt)]
    cases hx : t.rows.val[row.val]'(by rw [t.rows.property]; exact hj_lt) with
    | none => rfl
    | some _ => rw [hx] at hget; simp at hget
  have hoff_next : Http1EngineRules.offOf r r.next_number = r.pending.val :=
    offOf_next hnext (Http1EngineRules.usize_lt r.pending)
  have habsent : t.rows.val.findIdx?
      (TableProofs.hit fun k' => decide (k' = r.next_number)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    cases hx' : t.rows.val[i] with
    | none => rfl
    | some kv =>
      simp only [TableProofs.hit, decide_eq_false_iff_not]
      intro heq
      have hlt := (hE.keys kv.1).mp ⟨i, by rw [← t.rows.property]; exact hi, by
        rw [List.getElem?_eq_getElem hi, hx']; rfl⟩
      rw [heq, hoff_next] at hlt
      omega
  have hoff_eq : ∀ k : U64, Http1EngineRules.offOf r' k = Http1EngineRules.offOf r k := by
    intro k; unfold Http1EngineRules.offOf; rw [hfirst]
  refine ⟨row, { ok_eq := rfl, row_lt := hj_lt, exchanges := { distinct := ?_, keys := ?_, oldest_hit := ?_ } }⟩
  · rw [hrows]
    exact TableProofs.distinct_insert t.rows.val hE.distinct r.next_number ex habsent row.val
  · intro k
    rw [hoff_eq, hpend, hrows]
    constructor
    · rintro ⟨i, hi, hk⟩
      by_cases e : i = row.val
      · subst e
        rw [List.getElem?_set_self (by rw [t.rows.property]; exact hj_lt)] at hk
        simp only [Option.bind_some, TableProofs.keyOf, Option.some.injEq] at hk
        subst hk
        omega
      · rw [List.getElem?_set_ne (Ne.symm e)] at hk
        have := (hE.keys k).mp ⟨i, hi, hk⟩
        omega
    · intro hk
      by_cases e : Http1EngineRules.offOf r k = r.pending.val
      · have keq : k = r.next_number := @offOf_inj _ r k r.next_number (by rw [hoff_next]; exact e)
        subst keq
        refine ⟨row.val, hj_lt, ?_⟩
        rw [List.getElem?_set_self (by rw [t.rows.property]; exact hj_lt)]
        rfl
      · obtain ⟨i, hi, hki⟩ := (hE.keys k).mpr (by omega)
        have hne : i ≠ row.val := by
          intro h; subst h; rw [hj_none] at hki; simp [TableProofs.keyOf] at hki
        exact ⟨i, hi, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hki⟩
  · intro _
    rw [holdest, hrows, hfirst]
    by_cases hp0 : r.pending.val = 0
    · have h1 : r'.pending = 1#usize := UScalar.eq_of_val_eq (by simp; omega)
      simp only [h1, ↓reduceIte]
      have hfn : r.next_number = r.first := by
        apply UScalar.eq_of_val_eq
        have hf := Http1EngineRules.u64_lt r.first
        rw [hnext, hp0, Nat.add_zero, Nat.mod_eq_of_lt hf]
      refine ⟨hj_lt, ?_⟩
      rw [List.getElem?_set_self (by rw [t.rows.property]; exact hj_lt), hfn]
      rfl
    · have h1 : ¬ r'.pending = 1#usize := by
        intro h; have := congrArg UScalar.val h; simp at this; omega
      simp only [h1, ↓reduceIte]
      obtain ⟨ho_lt, ho_hit⟩ := hE.oldest_hit (by omega)
      have hne : oldest.val ≠ row.val := by
        intro h; rw [h, hj_none] at ho_hit; simp [TableProofs.keyOf] at ho_hit
      refine ⟨ho_lt, ?_⟩
      rw [List.getElem?_set_ne (Ne.symm hne)]
      exact ho_hit

theorem exchanges_get_mut {t : fictionet_core.table.Table U64 (Exchange H) P} {oldest : Usize}
    {r : connection.Rules P} (hE : ExchangesOk t oldest r) (i : Usize)
    (v : Option (Exchange H)) (back : Option (Exchange H) → fictionet_core.table.Table U64 (Exchange H) P)
    (hgm : fictionet_core.table.Table.get_mut t i = ok (v, back)) (x : Option (Exchange H)) :
    ExchangesOk (back x) oldest r := by
  obtain ⟨back', hgm', hmod⟩ := TableProofs.get_mut_spec t i
  rw [hgm'] at hgm
  simp only [ok_eq_ok, Prod.mk.injEq] at hgm
  obtain ⟨-, rfl⟩ := hgm
  have hkeys : ∀ j : Nat, (back' x).rows.val[j]?.bind TableProofs.keyOf =
      t.rows.val[j]?.bind TableProofs.keyOf := by
    intro j
    rw [hmod x, List.getElem?_modify]
    by_cases hji : i.val = j
    · subst hji
      cases hrow : t.rows.val[i.val]? with
      | none => simp
      | some o => simp [TableProofs.keyOf_putValue]
    · simp [hji]
  exact {
    distinct := by rw [hmod x]; exact TableProofs.distinct_modify t.rows.val hE.distinct i.val x
    keys := fun k => by simp only [hkeys]; exact hE.keys k
    oldest_hit := fun hp => by rw [hkeys]; exact hE.oldest_hit hp
  }

theorem ExchangesOk.of_rules_eq {t : fictionet_core.table.Table U64 (Exchange H) P} {oldest : Usize}
    {r r' : connection.Rules P} (h : ExchangesOk t oldest r)
    (hf : r'.first = r.first) (hp : r'.pending = r.pending) :
    ExchangesOk t oldest r' where
  distinct := h.distinct
  keys k := by unfold Http1EngineRules.offOf; rw [hf, hp]; exact h.keys k
  oldest_hit hpos := by rw [hf]; exact h.oldest_hit (hp ▸ hpos)

theorem offOf_step_first {r r' : connection.Rules P}
    (hfirst : r'.first.val = (r.first.val + 1) % 2 ^ 64) (k : U64) :
    (k = r.first ∧ Http1EngineRules.offOf r k = 0) ∨
    (k ≠ r.first ∧ Http1EngineRules.offOf r k = Http1EngineRules.offOf r' k + 1) := by
  unfold Http1EngineRules.offOf
  have hk := Http1EngineRules.u64_lt k
  have hf := Http1EngineRules.u64_lt r.first
  by_cases e : k = r.first
  · left; subst e; exact ⟨rfl, by omega⟩
  · right
    have hne : k.val ≠ r.first.val := fun h => e (UScalar.eq_of_val_eq h)
    refine ⟨e, ?_⟩
    rw [hfirst]
    omega

/-- Postcondition of `rules.Http1.drop_oldest` preserving `ExchangesOk`. -/
structure DropOldestPost {B H K C : Type} {HEAD LINES P USER WIRE : Usize}
    (s s' : Http1 B H K C HEAD LINES P USER WIRE) : Prop where
  exchanges : ExchangesOk s'.exchanges s'.oldest s.rules
  rules : s'.rules = s.rules
  read : s'.read = s.read
  write : s'.write = s.write
  connection : s'.connection = s.connection
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  user : s'.user = s.user
  server : s'.server = s.server
  config : s'.config = s.config
  handoff : s'.pending_handoff = s.pending_handoff

theorem exchanges_drop_oldest {B H K C : Type} {HEAD LINES P USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s : Http1 B H K C HEAD LINES P USER WIRE) (r_old : connection.Rules P)
    (hE : ExchangesOk s.exchanges s.oldest r_old)
    (hpos : 0 < r_old.pending.val)
    (hpend : s.rules.pending.val = r_old.pending.val - 1)
    (hfirst : s.rules.first.val = (r_old.first.val + 1) % 2 ^ 64) :
    Http1EngineLengthBody.Ok (rules.Http1.drop_oldest aR aM cB hH kK cC s) fun s' =>
      DropOldestPost s s' := by
  intro s' h
  obtain ⟨r0, t1, hrem0, hbranch⟩ := drop_oldest_effect aR aM cB hH kK cC s s' h
  obtain ⟨t1', hrem, ht1'⟩ := TableProofs.remove_spec s.exchanges s.oldest
  rw [hrem] at hrem0
  simp only [ok_eq_ok, Prod.mk.injEq] at hrem0
  obtain ⟨-, ht1_eq⟩ := hrem0
  subst ht1_eq
  obtain ⟨ho_lt, ho_hit⟩ := hE.oldest_hit hpos
  have hdist1 : TableProofs.Distinct t1'.rows.val := by
    rw [ht1']; exact TableProofs.distinct_remove s.exchanges.rows.val hE.distinct s.oldest.val
  have hkeys1 : ∀ k : U64,
      (∃ i < P.val, t1'.rows.val[i]?.bind TableProofs.keyOf = some k) ↔
      Http1EngineRules.offOf s.rules k < s.rules.pending.val := by
    intro k
    rw [ht1']
    constructor
    · rintro ⟨i, hi, hk⟩
      by_cases e : i = s.oldest.val
      · subst e
        rw [List.getElem?_set_self (by rw [s.exchanges.rows.property]; exact ho_lt)] at hk
        simp [TableProofs.keyOf] at hk
      · rw [List.getElem?_set_ne (Ne.symm e)] at hk
        have hlt := (hE.keys k).mp ⟨i, hi, hk⟩
        rcases offOf_step_first hfirst k with ⟨rfl, -⟩ | ⟨-, hstep⟩
        · exfalso
          have h1 : TableProofs.keyOf (s.exchanges.rows.val[i]'(by rw [s.exchanges.rows.property]; exact hi)) = some r_old.first := by
            rw [List.getElem?_eq_getElem (by rw [s.exchanges.rows.property]; exact hi)] at hk
            simpa using hk
          have h2 : TableProofs.keyOf (s.exchanges.rows.val[s.oldest.val]'(by rw [s.exchanges.rows.property]; exact ho_lt)) = some r_old.first := by
            rw [List.getElem?_eq_getElem (by rw [s.exchanges.rows.property]; exact ho_lt)] at ho_hit
            simpa using ho_hit
          exact e (hE.distinct i s.oldest.val _ _ r_old.first h1 h2)
        · omega
    · intro hlt
      rcases offOf_step_first hfirst k with ⟨rfl, -⟩ | ⟨hne, hstep⟩
      · exfalso
        have h0 : Http1EngineRules.offOf s.rules r_old.first = 2 ^ 64 - 1 := by
          unfold Http1EngineRules.offOf
          have hf := Http1EngineRules.u64_lt r_old.first
          rw [hfirst]
          omega
        have := Http1EngineRules.usize_lt s.rules.pending
        have := Http1EngineRules.usize_lt r_old.pending
        omega
      · obtain ⟨i, hi, hk⟩ := (hE.keys k).mpr (by omega)
        have hne_i : i ≠ s.oldest.val := by
          intro e; subst e; rw [ho_hit] at hk; exact hne (Option.some.inj hk).symm
        exact ⟨i, hi, by rw [List.getElem?_set_ne (Ne.symm hne_i)]; exact hk⟩
  rcases hbranch with ⟨heq0, hs'⟩ | ⟨hne0, o, hfind0, hs'⟩
  · have hp0 : s.rules.pending.val = 0 := by simpa using congrArg UScalar.val heq0
    subst hs'
    exact {
      exchanges := { distinct := hdist1, keys := hkeys1, oldest_hit := fun h => by omega }
      rules := rfl, read := rfl, write := rfl, connection := rfl, decoder := rfl
      reading := rfl, segment := rfl, user := rfl, server := rfl, config := rfl, handoff := rfl
    }
  · have hp1 : 0 < s.rules.pending.val := by
      by_contra h0
      apply hne0
      exact UScalar.eq_of_val_eq (by simp; omega)
    have hpure : TableProofs.Pure Is.Insts.Fictionet_coreTableMatchesU64 s.rules.first
        (fun k => decide (k = s.rules.first)) := fun k => rfl
    obtain ⟨res, hfind, hrv⟩ := TableProofs.find_spec
      Is.Insts.Fictionet_coreTableMatchesU64 t1' s.rules.first _ hpure
    rw [hfind, ok_eq_ok] at hfind0
    subst hfind0
    have h0 : Http1EngineRules.offOf s.rules s.rules.first = 0 := by
      unfold Http1EngineRules.offOf
      have hf := Http1EngineRules.u64_lt s.rules.first
      omega
    obtain ⟨i0, hi0, hk0⟩ := (hkeys1 s.rules.first).mpr (by omega)
    have hlen1 : i0 < t1'.rows.val.length := by rw [t1'.rows.property]; exact hi0
    have hkey0 : TableProofs.keyOf (t1'.rows.val[i0]'hlen1) = some s.rules.first := by
      rw [List.getElem?_eq_getElem hlen1] at hk0
      simpa using hk0
    have hidx := TableProofs.find_distinct t1'.rows.val hdist1 s.rules.first i0 hlen1 hkey0
    rw [hidx] at hrv
    cases res with
    | none => simp at hrv
    | some row =>
      simp only [Option.map_some, Option.some.injEq] at hrv
      subst hs'
      exact {
        exchanges := {
          distinct := hdist1, keys := hkeys1,
          oldest_hit := fun _ => ⟨by dsimp only [Option.getD]; omega, by dsimp only [Option.getD]; rw [hrv]; exact hk0⟩
        }
        rules := rfl, read := rfl, write := rfl, connection := rfl, decoder := rfl
        reading := rfl, segment := rfl, user := rfl, server := rfl, config := rfl, handoff := rfl
      }

/-- Postcondition of `rules.Http1.insert` preserving `ExchangesOk`. -/
structure Http1InsertPost {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (o : Option Usize) : Prop where
  is_some : o ≠ none
  exchanges : ExchangesOk s'.exchanges s'.oldest s.rules
  server : s'.server = s.server
  config : s'.config = s.config
  rules : s'.rules = s.rules
  read : s'.read = s.read
  write : s'.write = s.write
  connection : s'.connection = s.connection
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  user : s'.user = s.user
  handoff : s'.pending_handoff = s.pending_handoff

theorem http1_insert_ok {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {r_old : connection.Rules PENDING} {o : Option Usize} {head : Option H}
    (hE : ExchangesOk s.exchanges s.oldest r_old)
    (hroom : r_old.pending.val < PENDING.val)
    (hfirst : s.rules.first = r_old.first)
    (hpend : s.rules.pending.val = r_old.pending.val + 1)
    (hnext : r_old.next_number.val = (r_old.first.val + r_old.pending.val) % 2 ^ 64)
    (hins : rules.Http1.insert aR aM cB hH kK cC s r_old.next_number head = ok (o, s')) :
    Http1InsertPost s s' o := by
  cases http1_insert_effect aR aM cB hH kK cC s s' r_old.next_number head o hins with
  | inserted _ row' t' _ ht' ho_eq hs'_eq =>
    obtain ⟨row, hip⟩ := exchanges_insert_ok hE hroom hfirst hpend hnext ht' rfl
    have hres := hip.ok_eq
    cases hres
    subst ho_eq; subst hs'_eq
    exact { is_some := by simp, exchanges := hip.exchanges, server := rfl, config := rfl, rules := rfl,
            read := rfl, write := rfl, connection := rfl, decoder := rfl, reading := rfl,
            segment := rfl, user := rfl, handoff := rfl }
  | overrun _ err t' _ ht' _ _ =>
    obtain ⟨row, hip⟩ := exchanges_insert_ok hE hroom hfirst hpend hnext ht' rfl
    have hres := hip.ok_eq
    cases hres

end Exchanges

end Http1EngineRuns
