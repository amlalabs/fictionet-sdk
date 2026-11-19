import DhcpServerParameters
import DhcpClientConfigure

/-! # The parameters of a reply

`selectParameters` (RFC 2131 section 4.3.1) folds `firstParameters` over
five lists and filters twice. The Rust in `engines/dhcp/src/server/reply.rs`
makes one pass over each list, deciding each parameter with a set of taken
codes. This file shows the two agree.

* Spec side (no translation import): `fresh T L`, the first parameter of
  each code of `L` whose code `T` does not hold. `firstParameters_fresh`
  (`firstParameters X L = X ++ fresh (codes of X) L`), its filter, append
  and composition laws, and `select_fresh`: `selectParameters` is the
  requested values' `fresh` followed by one `fresh` over the existing
  binding's (less the pool's Host Requirements defaults), the client's,
  the class's and the subnet's parameters, every requested or non
  configuration code taken.
* Rust side: `explicit_default_loop_spec`, `requested_value_spec`,
  `take_code_spec` (each distinct requested code looked up once),
  `take_one_spec`, `take_requested_loop_spec`,
  `take_first_loop_spec`, the three table lookups and
  `select_parameters_spec`: `select_parameters` is `selectParameters`
  under `Corresponds`.
* `select_nodup`: the selection's codes are distinct; with it,
  `option_order_spec`: `option_order` is `optionOrder` (RFC 2132 sections
  3.3 and 9.8, the subnet mask before the router option). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w8 w32 octs value parameter has has_add has_none configuration_code_spec)

namespace DhcpServer

/-! ## First of each code, in the spec -/

section Fresh

open DhcpEngineSpec (firstParameters)

/-- The first parameter of each code of the list whose code `T` does not
hold, in list order. -/
def fresh (T : UInt8 → Bool) : List DhcpEngineSpec.Parameter → List DhcpEngineSpec.Parameter
  | [] => []
  | p :: L => if T p.code then fresh T L else p :: fresh (fun k => T k || p.code == k) L

theorem fresh_nil (T : UInt8 → Bool) : fresh T [] = [] := rfl

theorem fresh_cons (T : UInt8 → Bool) (p : DhcpEngineSpec.Parameter) (L : List DhcpEngineSpec.Parameter) :
    fresh T (p :: L) =
      if T p.code then fresh T L else p :: fresh (fun k => T k || p.code == k) L := rfl

theorem firstParameters_cons (X : List DhcpEngineSpec.Parameter) (p : DhcpEngineSpec.Parameter) (L : List DhcpEngineSpec.Parameter) :
    firstParameters X (p :: L) =
      firstParameters (if X.any (fun q => q.code == p.code) then X else X ++ [p]) L := rfl

theorem firstParameters_append (X L₁ L₂ : List DhcpEngineSpec.Parameter) :
    firstParameters X (L₁ ++ L₂) = firstParameters (firstParameters X L₁) L₂ := by
  unfold firstParameters; rw [List.foldl_append]

/-- `firstParameters X L` keeps `X` and appends the first parameter of each
code of `L` that `X` does not have. -/
theorem firstParameters_fresh (X L : List DhcpEngineSpec.Parameter) :
    firstParameters X L = X ++ fresh (fun k => X.any (fun q => q.code == k)) L := by
  induction L generalizing X with
  | nil => simp [firstParameters, fresh]
  | cons p L ih =>
    rw [firstParameters_cons, fresh_cons]
    cases h : X.any (fun q => q.code == p.code)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      have e : (fun k => (X ++ [p]).any (fun q => q.code == k)) =
          (fun k => X.any (fun q => q.code == k) || p.code == k) := by
        funext k; simp [List.any_append]
      rw [e]; simp
    · simp only [↓reduceIte]
      exact ih X

/-- Filtering the result by a test of codes is taking every failing code. -/
theorem fresh_filter (Q : UInt8 → Bool) (T : UInt8 → Bool) (L : List DhcpEngineSpec.Parameter) :
    (fresh T L).filter (fun p => Q p.code) = fresh (fun k => T k || !Q k) L := by
  induction L generalizing T with
  | nil => rfl
  | cons p L ih =>
    rw [fresh_cons, fresh_cons]
    cases ht : T p.code
    · cases hq : Q p.code
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hq, Bool.false_or,
          Bool.not_false]
        rw [ih]
        congr 1
        funext k
        by_cases hk : p.code = k
        · subst hk; simp [hq]
        · simp [beq_eq_false_iff_ne.mpr hk]
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hq, Bool.false_or,
          Bool.not_true]
        rw [ih]
        congr 2
        funext k
        cases T k <;> cases Q k <;> simp
    · simp only [↓reduceIte, Bool.true_or]
      exact ih T

/-- Filtering the list by a test of codes is taking every failing code. -/
theorem fresh_of_filter (Q : UInt8 → Bool) (T : UInt8 → Bool) (L : List DhcpEngineSpec.Parameter) :
    fresh T (L.filter (fun p => Q p.code)) = fresh (fun k => T k || !Q k) L := by
  induction L generalizing T with
  | nil => rfl
  | cons p L ih =>
    rw [fresh_cons (fun k => T k || !Q k)]
    cases hq : Q p.code
    · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.or_true]
      exact ih T
    · simp only [List.filter_cons, hq, ↓reduceIte, Bool.not_true, Bool.or_false]
      rw [fresh_cons]
      cases ht : T p.code
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        congr 2
        funext k
        cases T k <;> cases Q k <;> simp
      · simp only [↓reduceIte]
        exact ih T

/-- `fresh` of a `fresh` takes both sets. -/
theorem fresh_fresh (S T : UInt8 → Bool) (L : List DhcpEngineSpec.Parameter) :
    fresh T (fresh S L) = fresh (fun k => S k || T k) L := by
  induction L generalizing S T with
  | nil => rfl
  | cons p L ih =>
    rw [fresh_cons S, fresh_cons (fun k => S k || T k)]
    cases hs : S p.code
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      rw [fresh_cons]
      cases ht : T p.code
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        congr 2
        funext k
        cases S k <;> cases T k <;> simp
      · simp only [↓reduceIte]
        rw [ih]
        congr 1
        funext k
        by_cases hk : p.code = k
        · subst hk; simp [ht]
        · simp [beq_eq_false_iff_ne.mpr hk]
    · simp only [↓reduceIte, Bool.true_or]
      rw [ih]

/-- The codes `fresh T L` takes: `T`'s and its own. -/
def takes (T : UInt8 → Bool) (L : List DhcpEngineSpec.Parameter) : UInt8 → Bool :=
  fun k => T k || (fresh T L).any (fun q => q.code == k)

theorem fresh_append (T : UInt8 → Bool) (L₁ L₂ : List DhcpEngineSpec.Parameter) :
    fresh T (L₁ ++ L₂) = fresh T L₁ ++ fresh (takes T L₁) L₂ := by
  induction L₁ generalizing T with
  | nil =>
    have e : takes T [] = T := by funext k; simp [takes, fresh]
    rw [e]; rfl
  | cons p L ih =>
    rw [List.cons_append, fresh_cons, fresh_cons]
    cases ht : T p.code
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
      rw [ih]
      have e : takes T (p :: L) = takes (fun k => T k || p.code == k) L := by
        funext k
        simp only [takes, fresh_cons, ht, Bool.false_eq_true, ↓reduceIte, List.any_cons]
        cases T k <;> cases (p.code == k) <;> simp
      rw [e]
    · simp only [↓reduceIte]
      rw [ih]
      have e : takes T (p :: L) = takes T L := by
        funext k
        simp only [takes, fresh_cons, ht, ↓reduceIte]
      rw [e]

theorem takes_append (T : UInt8 → Bool) (L₁ L₂ : List DhcpEngineSpec.Parameter) :
    takes T (L₁ ++ L₂) = takes (takes T L₁) L₂ := by
  funext k
  simp only [takes, fresh_append, List.any_append]
  cases T k <;> simp

theorem mem_fresh {T : UInt8 → Bool} {L : List DhcpEngineSpec.Parameter} {q : DhcpEngineSpec.Parameter}
    (h : q ∈ fresh T L) : q ∈ L ∧ T q.code = false := by
  induction L generalizing T with
  | nil => simp [fresh] at h
  | cons p L ih =>
    rw [fresh_cons] at h
    cases ht : T p.code
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with h | h
      · subst h; exact ⟨List.mem_cons_self, ht⟩
      · obtain ⟨hm, hq⟩ := ih h
        simp only [Bool.or_eq_false_iff] at hq
        exact ⟨List.mem_cons_of_mem _ hm, hq.1⟩
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨hm, hq⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hq⟩

/-- The codes of `fresh T L` are distinct. -/
theorem fresh_nodup (T : UInt8 → Bool) (L : List DhcpEngineSpec.Parameter) :
    ((fresh T L).map (·.code)).Nodup := by
  induction L generalizing T with
  | nil => simp [fresh]
  | cons p L ih =>
    rw [fresh_cons]
    cases ht : T p.code
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih _⟩
      intro hm
      obtain ⟨q, hq, hqc⟩ := List.mem_map.mp hm
      have := (mem_fresh hq).2
      simp [hqc] at this
    · simp only [↓reduceIte]
      exact ih T

/-- `selectParameters` in two `fresh` passes: the requested values, then
the existing binding's parameters (less the pool's Host Requirements
defaults), the client's, the class's and the subnet's, with every
requested and every non configuration code taken. -/
theorem select_fresh (c : DhcpEngineSpec.ServerConfig) (existing : List DhcpEngineSpec.Parameter)
    (m : DhcpEngineSpec.Message) (pool : Nat) :
    DhcpEngineSpec.selectParameters c existing m pool =
      fresh (fun k => !DhcpEngineSpec.configurationCode k)
          ((m.prl.getD []).filterMap (fun code =>
            (c.explicitDefaults.find? (fun p => p.code == code)).orElse
              (fun _ => (c.hostDefaults pool).find? (fun p => p.code == code)))) ++
        fresh (fun k => (m.prl.getD []).contains k || !DhcpEngineSpec.configurationCode k)
          (existing.filter (fun p => !((c.hostDefaults pool).any (fun d => d == p))) ++
            DhcpEngineSpec.lookupParameters c.clientParameters (DhcpEngineSpec.clientKey m) ++
            m.vendorClass.toList.flatMap (DhcpEngineSpec.lookupParameters c.classParameters) ++
            DhcpEngineSpec.lookupParameters c.subnetParameters pool) := by
  dsimp only [DhcpEngineSpec.selectParameters]
  generalize m.prl.getD [] = R
  generalize hV : R.filterMap (fun code =>
    (c.explicitDefaults.find? (fun p => p.code == code)).orElse
      (fun _ => (c.hostDefaults pool).find? (fun p => p.code == code))) = V
  generalize existing.filter (fun p => !((c.hostDefaults pool).any (fun d => d == p))) = E
  generalize DhcpEngineSpec.lookupParameters c.clientParameters (DhcpEngineSpec.clientKey m) = C
  generalize m.vendorClass.toList.flatMap (DhcpEngineSpec.lookupParameters c.classParameters) = K
  generalize DhcpEngineSpec.lookupParameters c.subnetParameters pool = S
  have hV' : ∀ q ∈ V, R.contains q.code = true := by
    intro q hq
    rw [← hV, List.mem_filterMap] at hq
    obtain ⟨code, hc, hq⟩ := hq
    have hcode : q.code = code := by
      cases h1 : c.explicitDefaults.find? (fun p => p.code == code) with
      | some p =>
        rw [h1] at hq
        simp only [Option.orElse_some, Option.some.injEq] at hq
        subst hq
        exact beq_iff_eq.mp (List.find?_eq_some_iff_append.mp h1).1
      | none =>
        rw [h1] at hq
        simp only [Option.orElse_none] at hq
        exact beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hq).1
    rw [hcode]
    exact List.elem_iff.mpr hc
  have hps : List.foldl firstParameters [] [E, C, K, S] = fresh (fun _ => false) (E ++ C ++ K ++ S) := by
    have e : firstParameters [] (E ++ C ++ K ++ S) = List.foldl firstParameters [] [E, C, K, S] := by
      simp only [firstParameters_append, List.foldl_cons, List.foldl_nil]
    rw [← e, firstParameters_fresh]
    simp
  have hA : firstParameters [] V = fresh (fun _ => false) V := by
    rw [firstParameters_fresh]
    simp
  rw [hps, hA]
  rw [firstParameters_fresh, List.filter_append, fresh_filter, fresh_filter,
    show (fun p : DhcpEngineSpec.Parameter => !R.contains p.code) = (fun p => (fun k => !R.contains k) p.code)
      from rfl, fresh_filter (fun k => !R.contains k), fresh_fresh]
  have hT : (fun k => (!!R.contains k) ||
      (((fresh (fun _ => false) V).any (fun q => q.code == k)) ||
        !DhcpEngineSpec.configurationCode k)) =
      (fun k => R.contains k || !DhcpEngineSpec.configurationCode k) := by
    funext k
    cases hk : R.contains k
    · have hA : ((fresh (fun _ => false) V).any (fun q => q.code == k)) = false := by
        rw [List.any_eq_false]
        intro q hq e
        have := hV' q (mem_fresh hq).1
        rw [beq_iff_eq.mp e, hk] at this
        exact Bool.false_ne_true this
      simp [hA]
    · simp
  have hT' : (fun k => false || !DhcpEngineSpec.configurationCode k) =
      (fun k => !DhcpEngineSpec.configurationCode k) := by
    funext k; simp
  rw [hT']
  simp only [Bool.false_or]
  rw [hT]

end Fresh

/-! ## The selection, in Rust -/

section Rust

open DhcpEngineSpec (configurationCode)

/-- The value `selectParameters` gives a requested code. -/
def requestedValue (c : DhcpEngineSpec.ServerConfig) (pool : Nat) (code : UInt8) :
    Option DhcpEngineSpec.Parameter :=
  (c.explicitDefaults.find? (fun p => p.code == code)).orElse
    (fun _ => (c.hostDefaults pool).find? (fun p => p.code == code))

/-- Which parameters of a list may join the selection, whatever is taken:
configuration codes, less the pool's Host Requirements defaults when they
are dropped. -/
def keep (c : DhcpEngineSpec.ServerConfig) (pool : Nat) :
    server.reply.Defaults → DhcpEngineSpec.Parameter → Bool
  | .Kept, q => configurationCode q.code
  | .Dropped, q => configurationCode q.code && !((c.hostDefaults pool).any (· == q))

/-- A selection so far: distinct codes, each taken. -/
structure Good (out : List DhcpEngineSpec.Parameter) (T : UInt8 → Bool) : Prop where
  nodup : (out.map (·.code)).Nodup
  taken : ∀ q ∈ out, T q.code = true

theorem codes_length (l : List UInt8) (h : l.Nodup) : l.length ≤ 256 := by
  have h2 : (l.map UInt8.toNat).Nodup := h.map (fun a b e => UInt8.toNat_inj.mp e)
  have hsub : (l.map UInt8.toNat).toFinset ⊆ Finset.range 256 := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact Finset.mem_range.mpr a.toNat_lt
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h2, Finset.card_range, List.length_map] at this
  exact this

theorem Good.length {out : List DhcpEngineSpec.Parameter} {T : UInt8 → Bool} (h : Good out T) :
    out.length < Usize.max := by
  have := codes_length _ h.nodup
  rw [List.length_map] at this
  have : 256 < Usize.max := by scalar_tac
  omega

theorem Good.push {out : List DhcpEngineSpec.Parameter} {T : UInt8 → Bool}
    {q : DhcpEngineSpec.Parameter} (h : Good out T) (hq : T q.code = false) :
    Good (out ++ [q]) (fun k => T k || q.code == k) where
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have := h.taken r hr
    rw [e, hb, hq] at this
    exact Bool.false_ne_true this
  taken := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · simp [h.taken r hr]
    · simp only [List.mem_singleton] at hr
      subst hr; simp

theorem Good.mono {out : List DhcpEngineSpec.Parameter} {T T' : UInt8 → Bool} (h : Good out T)
    (hT : ∀ k, T k = true → T' k = true) : Good out T' :=
  ⟨h.nodup, fun q hq => hT _ (h.taken q hq)⟩

theorem fresh_single (T : UInt8 → Bool) (q : DhcpEngineSpec.Parameter) :
    fresh T [q] = if T q.code then [] else [q] := by
  rw [fresh_cons]; cases T q.code <;> rfl

theorem has_add_eq (codes : Codes) (code : U8) (c' : Codes)
    (h : ∀ y, has c' y = (has codes y || y == w8 code)) :
    has c' = fun k => has codes k || w8 code == k := by
  funext k
  rw [h k]
  congr 1
  exact Bool.beq_comm

/-! ### Explicit defaults -/

theorem explicit_default_loop_spec (d : Slice Parameter) (code : U8) :
    ∀ (n : Nat) (i : Usize), d.val.length - i.val ≤ n → i.val ≤ d.val.length →
      ∃ r, server.reply.explicit_default_loop d code i = ok r ∧
        r.map parameter = ((d.val.drop i.val).map parameter).find? (fun q => q.code == w8 code) := by
  have hlen : (Slice.len d).val = d.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len d := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨none, ?_, ?_⟩
    · rw [server.reply.explicit_default_loop]; simp only [hge, ↓reduceIte]
    · have : d.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < d.val.length
    · have hlt : i < Slice.len d := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec d i hi)
      have hdrop : d.val.drop i.val = y :: d.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      by_cases hs : y.code = code
      · refine ⟨some y, ?_, ?_⟩
        · rw [server.reply.explicit_default_loop]
          simp only [hlt, ↓reduceIte, hy, bind_ok, hs, parameter_clone]
        · rw [hdrop, List.map_cons, List.find?_cons]
          have e : ((parameter y).code == w8 code) = true := by simp [parameter, hs]
          simp [e]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨r, hr, hrv⟩ := ih i2 (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [server.reply.explicit_default_loop]
          simp only [hlt, ↓reduceIte, hy, bind_ok, hs, hi2]
          exact hr
        · rw [hrv, hdrop, List.map_cons, List.find?_cons, hi2']
          have e : ((parameter y).code == w8 code) = false := by
            simp only [parameter, beq_eq_false_iff_ne, ne_eq, w8_eq_iff]; exact hs
          simp [e]
    · have hge : ¬ i < Slice.len d := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨none, ?_, ?_⟩
      · rw [server.reply.explicit_default_loop]; simp only [hge, ↓reduceIte]
      · have : d.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this]

/-- `requested_value` is `requestedValue`, under the configuration a Rust
one stands for. -/
theorem requested_value_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (pool : Usize) (code : U8) :
    ∃ r, server.reply.requested_value cfg pool code = ok r ∧
      r.map parameter = requestedValue c pool.val (w8 code) := by
  obtain ⟨r, hr, hrv⟩ := explicit_default_loop_spec (alloc.vec.Vec.deref cfg.explicit_defaults)
    code _ 0#usize (Nat.le_refl _) (by simp)
  have hrv' : r.map parameter = c.explicitDefaults.find? (fun q => q.code == w8 code) := by
    rw [hrv, hc.explicitDefaults]; simp [alloc.vec.Vec.deref]
  unfold server.reply.requested_value server.reply.explicit_default
  simp only [hr, bind_ok]
  cases r with
  | some p =>
    refine ⟨some p, rfl, ?_⟩
    unfold requestedValue
    rw [← hrv']; rfl
  | none =>
    obtain ⟨v, hv, hvv⟩ := host_default_spec hc pool code
    simp only [hv, bind_ok]
    unfold requestedValue
    rw [← hrv', Option.map_none, Option.orElse_none, ← hvv]
    cases v with
    | none => exact ⟨none, rfl, rfl⟩
    | some x => exact ⟨some ⟨code, x⟩, rfl, rfl⟩

/-- A requested value has the requested code. -/
theorem requestedValue_code {c : DhcpEngineSpec.ServerConfig} {pool : Nat} {code : UInt8}
    {q : DhcpEngineSpec.Parameter} (h : requestedValue c pool code = some q) : q.code = code := by
  unfold requestedValue at h
  cases h1 : c.explicitDefaults.find? (fun p => p.code == code) with
  | some p =>
    rw [h1] at h
    simp only [Option.orElse_some, Option.some.injEq] at h
    subst h
    exact beq_iff_eq.mp (List.find?_eq_some_iff_append.mp h1).1
  | none =>
    rw [h1] at h
    simp only [Option.orElse_none] at h
    exact beq_iff_eq.mp (List.find?_eq_some_iff_append.mp h).1

/-! ### One requested code, one listed parameter -/

/-- The parameters a requested code offers the selection. -/
def offered (c : DhcpEngineSpec.ServerConfig) (pool : Nat) (code : UInt8) :
    List DhcpEngineSpec.Parameter :=
  (requestedValue c pool code).toList.filter (fun q => configurationCode q.code)

/-- A requested code offers at most its own value. -/
theorem offered_cases (c : DhcpEngineSpec.ServerConfig) (pool : Nat) (code : UInt8) :
    offered c pool code = [] ∨ ∃ q, offered c pool code = [q] ∧ q.code = code := by
  unfold offered
  cases hq : requestedValue c pool code with
  | none => exact Or.inl rfl
  | some q =>
    have hc := requestedValue_code hq
    cases h : configurationCode q.code
    · left; simp [h]
    · right; exact ⟨q, by simp [h], hc⟩

theorem offered_code {c : DhcpEngineSpec.ServerConfig} {pool : Nat} {code : UInt8}
    {q : DhcpEngineSpec.Parameter} (h : q ∈ offered c pool code) : q.code = code := by
  rcases offered_cases c pool code with e | ⟨r, e, hr⟩
  · rw [e] at h; simp at h
  · rw [e, List.mem_singleton] at h; rw [h, hr]

theorem takes_nil (T : UInt8 → Bool) : takes T [] = T := by
  funext k; simp [takes, fresh]

theorem takes_single (T : UInt8 → Bool) (q : DhcpEngineSpec.Parameter) :
    takes T [q] = if T q.code then T else fun k => T k || q.code == k := by
  funext k
  unfold takes
  rw [fresh_single]
  cases h : T q.code <;> simp

/-- Over the requested values, a set of taken codes can grow by codes with
nothing to offer without changing `fresh`. -/
theorem fresh_offered_eq (c : DhcpEngineSpec.ServerConfig) (pool : Nat) (R : List UInt8) :
    ∀ (T A : UInt8 → Bool), (∀ k, T k = true → A k = true) →
      (∀ k, A k = true → T k = false → offered c pool k = []) →
      fresh T (R.flatMap (offered c pool)) = fresh A (R.flatMap (offered c pool)) := by
  induction R with
  | nil => intros; rfl
  | cons y R ih =>
    intro T A hTA hd
    rw [List.flatMap_cons, fresh_append, fresh_append]
    rcases offered_cases c pool y with h | ⟨q, h, hq⟩
    · rw [h, takes_nil, takes_nil, fresh_nil, fresh_nil, ih T A hTA hd]
    · rw [h, takes_single, takes_single, fresh_single, fresh_single, hq]
      cases hA : A y
      · have hT : T y = false := by
          cases hT : T y
          · rfl
          · have := hTA y hT; rw [hA] at this; exact absurd this Bool.false_ne_true
        simp only [hT, Bool.false_eq_true, ↓reduceIte]
        congr 1
        apply ih
        · intro k hk
          simp only [Bool.or_eq_true, beq_iff_eq] at hk ⊢
          rcases hk with hk | hk
          · exact Or.inl (hTA k hk)
          · exact Or.inr hk
        · intro k hk hk'
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk hk'
          exact hd k (hk.resolve_right hk'.2) hk'.1
      · cases hT : T y
        · have := hd y hA hT; rw [h] at this; exact absurd this (List.cons_ne_nil _ _)
        · simp only [↓reduceIte, List.nil_append]
          exact ih T A hTA hd

/-- `take_code`: the first request of a code takes it, and its value joins
the selection when it has one and is a configuration code; a repeated code
changes nothing. -/
theorem take_code_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (pool : Usize) (code : U8)
    (out : alloc.vec.Vec Parameter) (asked : Codes)
    (hg : Good (out.val.map parameter) (has asked)) :
    ∃ out' asked', server.reply.take_code cfg pool code out asked = ok (out', asked') ∧
      out'.val.map parameter =
        out.val.map parameter ++ fresh (has asked) (offered c pool.val (w8 code)) ∧
      (∀ k, has asked' k = (has asked k || k == w8 code)) ∧
      Good (out'.val.map parameter) (has asked') := by
  unfold server.reply.take_code
  rw [has_spec, bind_ok]
  cases hb : has asked (w8 code)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨a1, ha1, ha1v⟩ := has_add asked code
    simp only [ha1, bind_ok, configuration_code_spec]
    have hg1 : Good (out.val.map parameter) (has a1) :=
      hg.mono (fun k hk => by rw [ha1v k, hk]; rfl)
    cases hcc : configurationCode (w8 code)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨out, a1, rfl, ?_, ha1v, hg1⟩
      have : fresh (has asked) (offered c pool.val (w8 code)) = [] := by
        unfold offered
        cases hq : requestedValue c pool.val (w8 code) with
        | none => rfl
        | some q => simp [requestedValue_code hq, hcc, fresh]
      rw [this, List.append_nil]
    · simp only [↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := requested_value_spec hc pool code
      rw [hr, bind_ok]
      cases r with
      | none =>
        have hq : requestedValue c pool.val (w8 code) = none := by rw [← hrv]; rfl
        refine ⟨out, a1, rfl, ?_, ha1v, hg1⟩
        simp [offered, hq, fresh]
      | some p =>
        have hp : requestedValue c pool.val (w8 code) = some (parameter p) := by rw [← hrv]; rfl
        have hpc : (parameter p).code = w8 code := requestedValue_code hp
        obtain ⟨o', ho', ho'v⟩ := ok_of_spec (alloc.vec.Vec.push_spec out p (by
          have := hg.length; simpa using this))
        have hoff : offered c pool.val (w8 code) = [parameter p] := by
          simp [offered, hp, hpc, hcc]
        refine ⟨o', a1, by simp only [ho', bind_ok], ?_, ha1v, ?_⟩
        · rw [ho'v, hoff, fresh_single, hpc, hb, List.map_append]; rfl
        · rw [ho'v, List.map_append, List.map_singleton, has_add_eq _ _ _ ha1v, ← hpc]
          exact hg.push (by rw [hpc]; exact hb)
  · simp only [↓reduceIte]
    refine ⟨out, asked, rfl, ?_, ?_, hg⟩
    · unfold offered
      cases hq : requestedValue c pool.val (w8 code) with
      | none => simp [fresh]
      | some q =>
        have := requestedValue_code hq
        cases hcq : configurationCode (w8 code) <;> simp [this, hcq, fresh_single, hb, fresh_nil]
    · intro k
      by_cases e : k = w8 code
      · subst e; simp [hb]
      · simp [e]

theorem wanted_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (pool : Usize)
    (d : server.reply.Defaults) (taken : Codes) (p : Parameter) :
    server.reply.wanted cfg pool d taken p =
      ok (!has taken (w8 p.code) && keep c pool.val d (parameter p)) := by
  unfold server.reply.wanted
  rw [has_spec, bind_ok]
  cases has taken (w8 p.code)
  · simp only [Bool.false_eq_true, ↓reduceIte, configuration_code_spec, bind_ok, Bool.not_false,
      Bool.true_and]
    have hcode : (parameter p).code = w8 p.code := rfl
    cases hcc : configurationCode (w8 p.code)
    · cases d <;> simp [keep, hcode, hcc]
    · cases d with
      | Kept => simp [keep, hcode, hcc]
      | Dropped =>
        simp only [↓reduceIte, is_host_default_spec hc, bind_ok, keep, hcode, hcc, Bool.true_and]
        cases (c.hostDefaults pool.val).any (· == parameter p) <;> rfl
  · simp

theorem take_one_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (pool : Usize)
    (d : server.reply.Defaults) (p : Parameter) (out : alloc.vec.Vec Parameter) (taken : Codes)
    (hg : Good (out.val.map parameter) (has taken)) :
    ∃ out' taken', server.reply.take_one cfg pool d p out taken = ok (out', taken') ∧
      out'.val.map parameter =
        out.val.map parameter ++ fresh (has taken) ([parameter p].filter (keep c pool.val d)) ∧
      has taken' = takes (has taken) ([parameter p].filter (keep c pool.val d)) ∧
      Good (out'.val.map parameter) (has taken') := by
  have hcode : (parameter p).code = w8 p.code := rfl
  unfold server.reply.take_one
  rw [wanted_spec hc, bind_ok]
  cases hw : (!has taken (w8 p.code) && keep c pool.val d (parameter p))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hf : fresh (has taken) ([parameter p].filter (keep c pool.val d)) = [] := by
      cases hk : keep c pool.val d (parameter p)
      · simp [hk, fresh]
      · have ht : has taken (w8 p.code) = true := by simpa [hk] using hw
        simp [hk, fresh, hcode, ht]
    refine ⟨out, taken, rfl, by rw [hf, List.append_nil], ?_, hg⟩
    funext k; simp [takes, hf]
  · simp only [↓reduceIte]
    have ht : has taken (w8 p.code) = false := by simpa using (Bool.and_eq_true _ _).mp hw |>.1
    have hk : keep c pool.val d (parameter p) = true := ((Bool.and_eq_true _ _).mp hw).2
    obtain ⟨t', ht', ht'v⟩ := has_add taken p.code
    obtain ⟨o', ho', ho'v⟩ := ok_of_spec (alloc.vec.Vec.push_spec out p (by
      have := hg.length; simpa using this))
    have hfresh : fresh (has taken) ([parameter p].filter (keep c pool.val d)) = [parameter p] := by
      simp [hk, fresh_single, hcode, ht]
    have hset : has t' = takes (has taken) ([parameter p].filter (keep c pool.val d)) := by
      rw [has_add_eq _ _ _ ht'v]
      funext k
      simp [takes, hfresh, hcode]
    refine ⟨o', t', by simp only [ht', parameter_clone, ho', bind_ok], ?_, hset, ?_⟩
    · rw [ho'v, hfresh, List.map_append]; rfl
    · rw [ho'v, List.map_append, List.map_singleton, has_add_eq _ _ _ ht'v, ← hcode]
      exact hg.push (by rw [hcode]; exact ht)

/-! ### The two loops -/

theorem take_first_loop_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (pool : Usize)
    (d : server.reply.Defaults) (list : Slice Parameter) :
    ∀ (n : Nat) (i : Usize) (out : alloc.vec.Vec Parameter) (taken : Codes),
      list.val.length - i.val ≤ n → i.val ≤ list.val.length →
      Good (out.val.map parameter) (has taken) →
      ∃ out' taken', server.reply.take_first_loop cfg pool d list out taken i = ok (out', taken') ∧
        out'.val.map parameter = out.val.map parameter ++
          fresh (has taken) (((list.val.drop i.val).map parameter).filter (keep c pool.val d)) ∧
        has taken' = takes (has taken) (((list.val.drop i.val).map parameter).filter (keep c pool.val d)) ∧
        Good (out'.val.map parameter) (has taken') := by
  have hlen : (Slice.len list).val = list.val.length := by simp
  have hend : ∀ (i : Usize) (out : alloc.vec.Vec Parameter) (taken : Codes),
      list.val.length ≤ i.val → Good (out.val.map parameter) (has taken) →
      ∃ out' taken', server.reply.take_first_loop cfg pool d list out taken i = ok (out', taken') ∧
        out'.val.map parameter = out.val.map parameter ++
          fresh (has taken) (((list.val.drop i.val).map parameter).filter (keep c pool.val d)) ∧
        has taken' = takes (has taken) (((list.val.drop i.val).map parameter).filter (keep c pool.val d)) ∧
        Good (out'.val.map parameter) (has taken') := by
    intro i out taken hge hg
    have hge' : ¬ i < Slice.len list := by rw [UScalar.lt_equiv, hlen]; omega
    have hd : list.val.drop i.val = [] := List.drop_eq_nil_of_le hge
    refine ⟨out, taken, ?_, ?_, ?_, hg⟩
    · rw [server.reply.take_first_loop]; simp only [hge', ↓reduceIte]
    · simp [hd, fresh_nil]
    · funext k; simp [hd, takes, fresh_nil]
  intro n
  induction n with
  | zero => intro i out taken hk _ hg; exact hend i out taken (by omega) hg
  | succ n ih =>
    intro i out taken hk hle hg
    by_cases hi : i.val < list.val.length
    · have hlt : i < Slice.len list := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec list i hi)
      have hdrop : list.val.drop i.val = [y] ++ list.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]; rfl
      obtain ⟨o1, t1, h1, h1o, h1t, h1g⟩ := take_one_spec hc pool d y out taken hg
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      obtain ⟨o2, t2, h2, h2o, h2t, h2g⟩ := ih i2 o1 t1 (by omega) (by omega) h1g
      refine ⟨o2, t2, ?_, ?_, ?_, h2g⟩
      · rw [server.reply.take_first_loop]
        simp only [hlt, ↓reduceIte, hy, bind_ok, h1, hi2]
        exact h2
      · rw [h2o, h1o, hdrop, List.map_append, List.filter_append, fresh_append, h1t, hi2',
          List.append_assoc]
        rfl
      · rw [h2t, h1t, hdrop, List.map_append, List.filter_append, takes_append, hi2']
        rfl
    · exact hend i out taken (by omega) hg

theorem take_requested_loop_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (pool : Usize)
    (requested : Slice U8) :
    ∀ (n : Nat) (i : Usize) (out : alloc.vec.Vec Parameter) (asked : Codes),
      requested.val.length - i.val ≤ n → i.val ≤ requested.val.length →
      Good (out.val.map parameter) (has asked) →
      ∃ out' asked',
        server.reply.take_requested_loop cfg pool requested out asked i = ok (out', asked') ∧
        out'.val.map parameter = out.val.map parameter ++
          fresh (has asked) (((requested.val.drop i.val).map w8).flatMap (offered c pool.val)) ∧
        ((out'.val.map parameter).map (·.code)).Nodup ∧
        ∀ k, has asked' k = (has asked k || ((requested.val.drop i.val).map w8).contains k) := by
  have hlen : (Slice.len requested).val = requested.val.length := by simp
  have hend : ∀ (i : Usize) (out : alloc.vec.Vec Parameter) (asked : Codes),
      requested.val.length ≤ i.val → Good (out.val.map parameter) (has asked) →
      ∃ out' asked',
        server.reply.take_requested_loop cfg pool requested out asked i = ok (out', asked') ∧
        out'.val.map parameter = out.val.map parameter ++
          fresh (has asked) (((requested.val.drop i.val).map w8).flatMap (offered c pool.val)) ∧
        ((out'.val.map parameter).map (·.code)).Nodup ∧
        ∀ k, has asked' k = (has asked k || ((requested.val.drop i.val).map w8).contains k) := by
    intro i out asked hge hg
    have hge' : ¬ i < Slice.len requested := by rw [UScalar.lt_equiv, hlen]; omega
    have hd : requested.val.drop i.val = [] := List.drop_eq_nil_of_le hge
    refine ⟨out, asked, ?_, ?_, hg.nodup, ?_⟩
    · rw [server.reply.take_requested_loop]; simp only [hge', ↓reduceIte]
    · simp [hd, fresh_nil]
    · intro k; simp [hd]
  intro n
  induction n with
  | zero => intro i out asked hk _ hg; exact hend i out asked (by omega) hg
  | succ n ih =>
    intro i out asked hk hle hg
    by_cases hi : i.val < requested.val.length
    · have hlt : i < Slice.len requested := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec requested i hi)
      have hdrop : requested.val.drop i.val = y :: requested.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      obtain ⟨o1, a1, h1, h1o, h1a, h1g⟩ := take_code_spec hc pool y out asked hg
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      obtain ⟨o2, a2, h2, h2o, h2n, h2a⟩ := ih i2 o1 a1 (by omega) (by omega) h1g
      -- The rest is decided alike whether the code of this request is
      -- taken as asked or only as chosen: an asked code with no value has
      -- nothing further to offer.
      have hrest : fresh (has a1) (((requested.val.drop (i.val + 1)).map w8).flatMap
            (offered c pool.val)) =
          fresh (takes (has asked) (offered c pool.val (w8 y)))
            (((requested.val.drop (i.val + 1)).map w8).flatMap (offered c pool.val)) := by
        refine (fresh_offered_eq c pool.val _ _ _ ?_ ?_).symm
        · intro k hk
          rw [h1a k]
          unfold takes at hk
          rcases Bool.or_eq_true_iff.mp hk with hk | hk
          · rw [hk]; rfl
          · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hk
            have hqc : q.code = w8 y := offered_code (mem_fresh hq).1
            rw [← beq_iff_eq.mp e, hqc]; simp
        · intro k hk hk'
          rw [h1a k] at hk
          unfold takes at hk'
          rw [Bool.or_eq_false_iff] at hk'
          rcases Bool.or_eq_true_iff.mp hk with hk | hk
          · rw [hk'.1] at hk; exact absurd hk Bool.false_ne_true
          · have e : k = w8 y := beq_iff_eq.mp hk
            subst e
            rcases offered_cases c pool.val (w8 y) with h | ⟨q, h, hq⟩
            · exact h
            · exfalso
              rw [h, fresh_single, hq] at hk'
              cases hka : has asked (w8 y)
              · simp [hka, hq] at hk'
              · simp [hka] at hk'
      refine ⟨o2, a2, ?_, ?_, h2n, ?_⟩
      · rw [server.reply.take_requested_loop]
        simp only [hlt, ↓reduceIte, hy, bind_ok, h1, hi2]
        exact h2
      · rw [h2o, h1o, hdrop, List.map_cons, List.flatMap_cons, fresh_append, hi2', hrest,
          List.append_assoc]
      · intro k
        rw [h2a, h1a, hdrop, hi2', List.map_cons, List.contains_cons]
        cases has asked k <;> cases (k == w8 y) <;> simp
    · exact hend i out asked (by omega) hg

/-- The requested values of `selectParameters`, filtered by configuration
code, are the `offered` parameters of each requested code. -/
theorem flatMap_offered (c : DhcpEngineSpec.ServerConfig) (pool : Nat) (R : List UInt8) :
    R.flatMap (offered c pool) =
      (R.filterMap (requestedValue c pool)).filter (fun q => configurationCode q.code) := by
  induction R with
  | nil => rfl
  | cons code R ih =>
    rw [List.flatMap_cons, ih, List.filterMap_cons]
    unfold offered
    cases requestedValue c pool code with
    | none => rfl
    | some q => cases h : configurationCode q.code <;> simp [h]

/-! ### The tables -/

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem empty_val : (Std.Array.empty Parameter).val = [] := rfl

theorem client_parameters_loop_spec (rows : Slice (server.ClientKey × alloc.vec.Vec Parameter))
    (k : server.ClientKey) :
    ∀ (n : Nat) (i : Usize), rows.val.length - i.val ≤ n → i.val ≤ rows.val.length →
      ∃ s, server.reply.client_parameters_loop rows k i = ok s ∧
        s.val.map parameter = DhcpEngineSpec.lookupParameters
          ((rows.val.drop i.val).map fun e => (key e.1, e.2.val.map parameter)) (key k) := by
  have hlen : (Slice.len rows).val = rows.val.length := by simp
  have hend : ∀ (i : Usize), rows.val.length ≤ i.val →
      ∃ s, server.reply.client_parameters_loop rows k i = ok s ∧
        s.val.map parameter = DhcpEngineSpec.lookupParameters
          ((rows.val.drop i.val).map fun e => (key e.1, e.2.val.map parameter)) (key k) := by
    intro i hge
    have hge' : ¬ i < Slice.len rows := by rw [UScalar.lt_equiv, hlen]; omega
    have hd : rows.val.drop i.val = [] := List.drop_eq_nil_of_le hge
    refine ⟨Array.to_slice (Std.Array.empty Parameter), ?_, ?_⟩
    · rw [server.reply.client_parameters_loop]; simp only [hge', ↓reduceIte]; rfl
    · simp [hd, DhcpEngineSpec.lookupParameters, empty_val]
  intro n
  induction n with
  | zero => intro i hk _; exact hend i (by omega)
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < rows.val.length
    · have hlt : i < Slice.len rows := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec rows i hi)
      have hdrop : rows.val.drop i.val = y :: rows.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      by_cases hs : (key y.1 == key k) = true
      · refine ⟨alloc.vec.Vec.deref y.2, ?_, ?_⟩
        · rw [server.reply.client_parameters_loop]
          rcases y with ⟨y1, y2⟩
          have he : key y1 = key k := by simpa using hs
          simp [hlt, hy, same_key_spec, he]
        · rw [hdrop]
          simp [DhcpEngineSpec.lookupParameters, hs, alloc.vec.Vec.deref]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨s, hs2, hsv⟩ := ih i2 (by omega) (by omega)
        have hs' : (key y.1 == key k) = false := by simpa using hs
        refine ⟨s, ?_, ?_⟩
        · rw [server.reply.client_parameters_loop]
          rcases y with ⟨y1, y2⟩; simp only [hlt, ↓reduceIte, hy, bind_ok]
          have hne : key y1 ≠ key k := by simpa using hs'
          simpa [same_key_spec, hne, hi2] using hs2
        · rw [hsv, hdrop, hi2']
          simp [DhcpEngineSpec.lookupParameters, hs']
    · exact hend i (by omega)

theorem class_parameters_loop_spec
    (rows : Slice (alloc.vec.Vec U8 × alloc.vec.Vec Parameter)) (cl : Slice U8) :
    ∀ (n : Nat) (i : Usize), rows.val.length - i.val ≤ n → i.val ≤ rows.val.length →
      ∃ s, server.reply.class_parameters_loop rows cl i = ok s ∧
        s.val.map parameter = DhcpEngineSpec.lookupParameters
          ((rows.val.drop i.val).map fun e => (octs e.1, e.2.val.map parameter)) (cl.val.map w8) := by
  have hlen : (Slice.len rows).val = rows.val.length := by simp
  have hend : ∀ (i : Usize), rows.val.length ≤ i.val →
      ∃ s, server.reply.class_parameters_loop rows cl i = ok s ∧
        s.val.map parameter = DhcpEngineSpec.lookupParameters
          ((rows.val.drop i.val).map fun e => (octs e.1, e.2.val.map parameter)) (cl.val.map w8) := by
    intro i hge
    have hge' : ¬ i < Slice.len rows := by rw [UScalar.lt_equiv, hlen]; omega
    have hd : rows.val.drop i.val = [] := List.drop_eq_nil_of_le hge
    refine ⟨Array.to_slice (Std.Array.empty Parameter), ?_, ?_⟩
    · rw [server.reply.class_parameters_loop]; simp only [hge', ↓reduceIte]; rfl
    · simp [hd, DhcpEngineSpec.lookupParameters, empty_val]
  intro n
  induction n with
  | zero => intro i hk _; exact hend i (by omega)
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < rows.val.length
    · have hlt : i < Slice.len rows := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec rows i hi)
      have hdrop : rows.val.drop i.val = y :: rows.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      have hsame : (octs y.1 == cl.val.map w8) = decide (y.1.val = cl.val) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
        exact DhcpClient.octets_eq_iff _ _
      by_cases hs : y.1.val = cl.val
      · refine ⟨alloc.vec.Vec.deref y.2, ?_, ?_⟩
        · rw [server.reply.class_parameters_loop]
          rcases y with ⟨y1, y2⟩
          have he : y1.val = cl.val := hs
          simp [hlt, hy, DhcpClient.same_spec, deref_val, he]
        · rw [hdrop]
          simp [DhcpEngineSpec.lookupParameters, hsame, hs, alloc.vec.Vec.deref]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨s, hs2, hsv⟩ := ih i2 (by omega) (by omega)
        refine ⟨s, ?_, ?_⟩
        · rw [server.reply.class_parameters_loop]
          rcases y with ⟨y1, y2⟩; simp only [hlt, ↓reduceIte, hy, bind_ok]
          simpa [DhcpClient.same_spec, deref_val, hs, hi2] using hs2
        · rw [hsv, hdrop, hi2']
          simp [DhcpEngineSpec.lookupParameters, hsame, hs]
    · exact hend i (by omega)

theorem subnet_parameters_loop_spec (rows : Slice (Usize × alloc.vec.Vec Parameter))
    (pool : Usize) :
    ∀ (n : Nat) (i : Usize), rows.val.length - i.val ≤ n → i.val ≤ rows.val.length →
      ∃ s, server.reply.subnet_parameters_loop rows pool i = ok s ∧
        s.val.map parameter = DhcpEngineSpec.lookupParameters
          ((rows.val.drop i.val).map fun e => (e.1.val, e.2.val.map parameter)) pool.val := by
  have hlen : (Slice.len rows).val = rows.val.length := by simp
  have hend : ∀ (i : Usize), rows.val.length ≤ i.val →
      ∃ s, server.reply.subnet_parameters_loop rows pool i = ok s ∧
        s.val.map parameter = DhcpEngineSpec.lookupParameters
          ((rows.val.drop i.val).map fun e => (e.1.val, e.2.val.map parameter)) pool.val := by
    intro i hge
    have hge' : ¬ i < Slice.len rows := by rw [UScalar.lt_equiv, hlen]; omega
    have hd : rows.val.drop i.val = [] := List.drop_eq_nil_of_le hge
    refine ⟨Array.to_slice (Std.Array.empty Parameter), ?_, ?_⟩
    · rw [server.reply.subnet_parameters_loop]; simp only [hge', ↓reduceIte]; rfl
    · simp [hd, DhcpEngineSpec.lookupParameters, empty_val]
  intro n
  induction n with
  | zero => intro i hk _; exact hend i (by omega)
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < rows.val.length
    · have hlt : i < Slice.len rows := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec rows i hi)
      have hdrop : rows.val.drop i.val = y :: rows.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      by_cases hs : y.1 = pool
      · refine ⟨alloc.vec.Vec.deref y.2, ?_, ?_⟩
        · rw [server.reply.subnet_parameters_loop]
          rcases y with ⟨y1, y2⟩
          simp only at hs
          simp [hlt, hy, hs]
        · rw [hdrop]
          simp [DhcpEngineSpec.lookupParameters, hs, alloc.vec.Vec.deref]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨s, hs2, hsv⟩ := ih i2 (by omega) (by omega)
        have hv : y.1.val ≠ pool.val := fun e => hs (UScalar.val_eq_imp _ _ e)
        refine ⟨s, ?_, ?_⟩
        · rw [server.reply.subnet_parameters_loop]
          rcases y with ⟨y1, y2⟩; simp only [hlt, ↓reduceIte, hy, bind_ok]
          simpa [hs, hi2] using hs2
        · rw [hsv, hdrop, hi2']
          simp [DhcpEngineSpec.lookupParameters, hv]
    · exact hend i (by omega)

/-! ### The selection -/

/-- `select_parameters` is `selectParameters` under the configuration a
Rust one stands for, given the request list (empty without one), the
vendor class and the client key of the message. -/
theorem select_parameters_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (existing : Slice Parameter)
    (requested : Slice U8) (cl : Option (Slice U8)) (k : server.ClientKey) (pool : Usize)
    (m : DhcpEngineSpec.Message) (hprl : m.prl.getD [] = requested.val.map w8)
    (hclass : m.vendorClass = cl.map (·.val.map w8)) (hkey : DhcpEngineSpec.clientKey m = key k) :
    ∃ v, server.reply.select_parameters cfg existing requested cl k pool = ok v ∧
      v.val.map parameter = DhcpEngineSpec.selectParameters c (existing.val.map parameter) m pool.val := by
  have hnone : Good ([] : List DhcpEngineSpec.Parameter) (has Codes.NONE) :=
    ⟨by simp, by simp⟩
  obtain ⟨o0, a0, h0, h0o, h0n, h0a⟩ := take_requested_loop_spec hc pool requested _ 0#usize
    (alloc.vec.Vec.new Parameter) Codes.NONE (Nat.le_refl _) (by simp) (by simpa using hnone)
  have hR : ∀ q ∈ o0.val.map parameter, has a0 q.code = true := by
    intro q hq
    rw [h0o] at hq
    simp only [alloc.vec.Vec.new] at hq
    obtain ⟨hq1, -⟩ := mem_fresh hq
    simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hq1
    rw [flatMap_offered, List.mem_filter, List.mem_filterMap] at hq1
    obtain ⟨⟨code, hcode, hv⟩, -⟩ := hq1
    rw [h0a, requestedValue_code hv, has_none]
    simpa using List.elem_iff.mpr hcode
  have hg0 : Good (o0.val.map parameter) (has a0) := ⟨h0n, hR⟩
  -- the existing binding's parameters
  obtain ⟨o1, t1, h1, h1o, h1t, h1g⟩ := take_first_loop_spec hc pool .Dropped existing _ 0#usize
    o0 a0 (Nat.le_refl _) (by simp) hg0
  -- the client's
  obtain ⟨cs, hcs, hcsv⟩ := client_parameters_loop_spec
    (alloc.vec.Vec.deref cfg.client_parameters) k _ 0#usize (Nat.le_refl _) (by simp)
  obtain ⟨o2, t2, h2, h2o, h2t, h2g⟩ := take_first_loop_spec hc pool .Kept cs _ 0#usize
    o1 t1 (Nat.le_refl _) (by simp) h1g
  -- the class's
  have hclassv : ∃ ks, server.reply.class_parameters (alloc.vec.Vec.deref cfg.class_parameters) cl =
      ok ks ∧ ks.val.map parameter =
        m.vendorClass.toList.flatMap (DhcpEngineSpec.lookupParameters c.classParameters) := by
    rw [hclass]
    cases cl with
    | none => exact ⟨_, rfl, by simp [empty_val]⟩
    | some v =>
      obtain ⟨ks, hks, hksv⟩ := class_parameters_loop_spec
        (alloc.vec.Vec.deref cfg.class_parameters) v _ 0#usize (Nat.le_refl _) (by simp)
      refine ⟨ks, hks, ?_⟩
      rw [hksv, hc.classParameters]
      simp [alloc.vec.Vec.deref]
  obtain ⟨ks, hks, hksv⟩ := hclassv
  obtain ⟨o3, t3, h3, h3o, h3t, h3g⟩ := take_first_loop_spec hc pool .Kept ks _ 0#usize
    o2 t2 (Nat.le_refl _) (by simp) h2g
  -- the subnet's
  obtain ⟨ss, hss, hssv⟩ := subnet_parameters_loop_spec
    (alloc.vec.Vec.deref cfg.subnet_parameters) pool _ 0#usize (Nat.le_refl _) (by simp)
  obtain ⟨o4, t4, h4, h4o, -, -⟩ := take_first_loop_spec hc pool .Kept ss _ 0#usize
    o3 t3 (Nat.le_refl _) (by simp) h3g
  refine ⟨o4, ?_, ?_⟩
  · unfold server.reply.select_parameters server.reply.take_requested server.reply.take_first
      server.reply.client_parameters server.reply.subnet_parameters
    simp [h0, h1, hcs, h2, hks, h3, hss, h4]
  · have h00 : (0#usize : Usize).val = 0 := rfl
    simp only [h00, List.drop_zero] at h0o h0a h1o h1t h2o h2t h3o h3t h4o hcsv hssv
    have hclient : cs.val.map parameter =
        DhcpEngineSpec.lookupParameters c.clientParameters (DhcpEngineSpec.clientKey m) := by
      rw [hcsv, hc.clientParameters, hkey, deref_val]
    have hsubnet : ss.val.map parameter =
        DhcpEngineSpec.lookupParameters c.subnetParameters pool.val := by
      rw [hssv, hc.subnetParameters, deref_val]
    have ha0 : has a0 = fun x => (m.prl.getD []).contains x := by
      funext x; rw [h0a, has_none, hprl]; simp
    have hnone' : has Codes.NONE = fun _ => false := by funext x; exact has_none x
    have hfirst : o0.val.map parameter =
        fresh (fun k => !configurationCode k) ((m.prl.getD []).filterMap (requestedValue c pool.val)) := by
      rw [h0o, hnone', hprl, flatMap_offered, fresh_of_filter]
      simp [alloc.vec.Vec.new]
    have hdrop : (existing.val.map parameter).filter (keep c pool.val .Dropped) =
        ((existing.val.map parameter).filter
          (fun p => !((c.hostDefaults pool.val).any (fun d => d == p)))).filter
          (fun q => configurationCode q.code) := by
      rw [List.filter_filter]
      congr 1
    have hkept : ∀ L : List DhcpEngineSpec.Parameter,
        L.filter (keep c pool.val .Kept) = L.filter (fun q => configurationCode q.code) := by
      intro L; rfl
    have hall : o4.val.map parameter = o0.val.map parameter ++ fresh (has a0)
        ((existing.val.map parameter).filter (keep c pool.val .Dropped) ++
          (cs.val.map parameter).filter (keep c pool.val .Kept) ++
          (ks.val.map parameter).filter (keep c pool.val .Kept) ++
          (ss.val.map parameter).filter (keep c pool.val .Kept)) := by
      rw [fresh_append, fresh_append, fresh_append, takes_append, takes_append, takes_append, h4o, h3o, h3t,
        h2o, h2t, h1o, h1t]
      simp only [List.append_assoc]
    rw [hall, hfirst, select_fresh, hdrop, hkept, hkept, hkept, hclient, hksv, hsubnet,
      ← List.filter_append, ← List.filter_append, ← List.filter_append, fresh_of_filter, ha0]
    rfl

/-! ### The selection's codes are distinct -/

/-- The codes of `selectParameters` are distinct: the requested values'
codes are requested, the others' are not, and each pass keeps the first
of each code. -/
theorem select_nodup (c : DhcpEngineSpec.ServerConfig) (existing : List DhcpEngineSpec.Parameter)
    (m : DhcpEngineSpec.Message) (pool : Nat) :
    ((DhcpEngineSpec.selectParameters c existing m pool).map (·.code)).Nodup := by
  rw [select_fresh, List.map_append, List.nodup_append]
  refine ⟨fresh_nodup _ _, fresh_nodup _ _, ?_⟩
  intro a ha b hb e
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  have h1 := (mem_fresh hq).1
  have h2 := (mem_fresh hr).2
  rw [List.mem_filterMap] at h1
  obtain ⟨code, hcode, hv⟩ := h1
  have hqc : q.code = code := requestedValue_code (c := c) (pool := pool) hv
  rw [← e, hqc, Bool.or_eq_false_iff] at h2
  have : (m.prl.getD []).contains code = true := List.elem_iff.mpr hcode
  rw [h2.1] at this
  exact Bool.false_ne_true this

/-! ### Option order -/

theorem has_code_loop_spec (ps : Slice Parameter) (code : U8) :
    ∀ (n : Nat) (i : Usize), ps.val.length - i.val ≤ n → i.val ≤ ps.val.length →
      server.reply.has_code_loop ps code i =
        ok (((ps.val.drop i.val).map parameter).any (fun q => q.code == w8 code)) := by
  have hlen : (Slice.len ps).val = ps.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len ps := by rw [UScalar.lt_equiv, hlen]; omega
    have : ps.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [server.reply.has_code_loop]; simp [hge, this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < ps.val.length
    · have hlt : i < Slice.len ps := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec ps i hi)
      have hdrop : ps.val.drop i.val = y :: ps.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [server.reply.has_code_loop, hdrop]
      by_cases hs : y.code = code
      · have e : ((parameter y).code == w8 code) = true := by simp [parameter, hs]
        simp [hlt, hy, hs, e]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        have e : ((parameter y).code == w8 code) = false := by
          simp only [parameter, beq_eq_false_iff_ne, ne_eq, w8_eq_iff]; exact hs
        simp only [hlt, ↓reduceIte, hy, bind_ok, hs, hi2, List.map_cons, List.any_cons, e,
          Bool.false_or]
        rw [ih i2 (by omega) (by omega), hi2']
    · have hge : ¬ i < Slice.len ps := by rw [UScalar.lt_equiv, hlen]; omega
      have : ps.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [server.reply.has_code_loop]; simp [hge, this]

/-- Where `position` finds a code: nowhere from `i` on, or at an index
from `i` on with that code. -/
def Found (ps : Slice Parameter) (code : U8) (i : Nat) : Option Usize → Prop
  | none => ∀ q ∈ ps.val.drop i, q.code ≠ code
  | some j => i ≤ j.val ∧ ∃ h : j.val < ps.val.length, (ps.val[j.val]'h).code = code

theorem position_loop_spec (ps : Slice Parameter) (code : U8) :
    ∀ (n : Nat) (i : Usize), ps.val.length - i.val ≤ n → i.val ≤ ps.val.length →
      ∃ r, server.reply.position_loop ps code i = ok r ∧ Found ps code i.val r := by
  have hlen : (Slice.len ps).val = ps.val.length := by simp
  have hend : ∀ i : Usize, ps.val.length ≤ i.val →
      ∃ r, server.reply.position_loop ps code i = ok r ∧ Found ps code i.val r := by
    intro i hge
    have hge' : ¬ i < Slice.len ps := by rw [UScalar.lt_equiv, hlen]; omega
    have : ps.val.drop i.val = [] := List.drop_eq_nil_of_le hge
    refine ⟨none, ?_, ?_⟩
    · rw [server.reply.position_loop]; simp only [hge', ↓reduceIte]
    · simp [Found, this]
  intro n
  induction n with
  | zero => intro i hk _; exact hend i (by omega)
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < ps.val.length
    · have hlt : i < Slice.len ps := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec ps i hi)
      by_cases hs : y.code = code
      · refine ⟨some i, ?_, Nat.le_refl _, hi, ?_⟩
        · rw [server.reply.position_loop]; simp [hlt, hy, hs]
        · rw [← hyv]; exact hs
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨r, hr, hf⟩ := ih i2 (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [server.reply.position_loop]
          simp only [hlt, ↓reduceIte, hy, bind_ok, hs, hi2]
          exact hr
        · have hdrop : ps.val.drop i.val = y :: ps.val.drop (i.val + 1) := by
            rw [List.drop_eq_getElem_cons hi, ← hyv]
          cases r with
          | none =>
            intro q hq
            rw [hdrop] at hq
            rcases List.mem_cons.mp hq with hq | hq
            · rw [hq]; exact hs
            · rw [hi2'] at hf; exact hf q hq
          | some j =>
            obtain ⟨h1, h2⟩ := hf
            exact ⟨by omega, h2⟩
    · exact hend i (by omega)

theorem set_swap {α : Type} (A B : List α) (a x : α) :
    ((A ++ a :: x :: B).set A.length x).set (A.length + 1) a = A ++ x :: a :: B := by
  simp [List.set_append_right]

/-- `to_front` from `j`: the element after the first `j` moves to the
front. -/
theorem to_front_loop_spec :
    ∀ (n : Nat) (j : Usize) (s : Slice Parameter) (A B : List Parameter) (x : Parameter),
      j.val = n → s.val = A ++ x :: B → A.length = j.val →
      ∃ s', server.reply.to_front_loop s j = ok s' ∧ s'.val = x :: A ++ B := by
  intro n
  induction n with
  | zero =>
    intro j s A B x hj hs hA
    have hA0 : A = [] := List.length_eq_zero_iff.mp (by omega)
    have hj0 : ¬ j > 0#usize := by
      rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    refine ⟨s, ?_, ?_⟩
    · rw [server.reply.to_front_loop]; simp only [hj0, ↓reduceIte]
    · rw [hs, hA0]; rfl
  | succ n ih =>
    intro j s A B x hj hs hA
    have hpos : j > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    obtain ⟨A', a, rfl⟩ : ∃ A' a, A = A' ++ [a] := by
      cases A using List.reverseRecOn with
      | nil => simp at hA; omega
      | append_singleton A' a _ => exact ⟨A', a, rfl⟩
    have hA' : A'.length = n := by simp at hA; omega
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := j) (y := 1#usize) (by simp; omega))
    have hi' : i.val = n := by rw [hiv.1]; simp; omega
    have hsv : s.val = A' ++ a :: x :: B := by rw [hs]; simp
    have hlt1 : i.val < s.val.length := by rw [hsv]; simp; omega
    have hlt2 : j.val < s.val.length := by rw [hsv]; simp; omega
    obtain ⟨av, hav, havv⟩ := ok_of_spec (Slice.index_usize_spec s i hlt1)
    obtain ⟨bv, hbv, hbvv⟩ := ok_of_spec (Slice.index_usize_spec s j hlt2)
    have hav' : av = a := by
      rw [havv]; simp only [hsv, hi']
      rw [List.getElem_append_right (by omega)]; simp [hA']
    have hbv' : bv = x := by
      rw [hbvv]; simp only [hsv, hj]
      rw [List.getElem_append_right (by omega)]; simp [hA']
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (Slice.update_spec s i bv hlt1)
    have hlt3 : j.val < s1.length := by
      rw [hs1v, Slice.set_length]; exact hlt2
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (Slice.update_spec s1 j av hlt3)
    have hs2val : s2.val = A' ++ x :: (a :: B) := by
      rw [hs2v, Slice.set_val_eq, hs1v, Slice.set_val_eq, hsv, hav', hbv', hi', hj, ← hA',
        set_swap]
    obtain ⟨s', hs', hs'v⟩ := ih i s2 A' (a :: B) x hi' hs2val (by omega)
    refine ⟨s', ?_, ?_⟩
    · rw [server.reply.to_front_loop]
      simp [hpos, hi, core.slice.Slice.swap, hav, hbv, hs1, hs2, hs']
    · rw [hs'v]; simp

/-- `option_order` is `optionOrder` on a selection with distinct codes
(`select_nodup`). -/
theorem option_order_spec (ps : Slice Parameter)
    (hnd : ((ps.val.map parameter).map (·.code)).Nodup) :
    ∃ s', server.reply.option_order ps = ok s' ∧
      s'.val.map parameter = DhcpEngineSpec.optionOrder (ps.val.map parameter) := by
  have h3 := has_code_loop_spec ps 3#u8 _ 0#usize (Nat.le_refl _) (by simp)
  have h00 : (0#usize : Usize).val = 0 := rfl
  rw [h00, List.drop_zero] at h3
  have hw3 : w8 3#u8 = 3 := rfl
  have hw1 : w8 1#u8 = 1 := rfl
  rw [hw3] at h3
  unfold server.reply.option_order server.reply.has_code server.reply.position
    server.reply.to_front DhcpEngineSpec.optionOrder
  rw [h3, bind_ok]
  cases hb : (ps.val.map parameter).any (fun q => q.code == 3)
  · exact ⟨ps, by simp, by simp⟩
  · obtain ⟨r, hr, hf⟩ := position_loop_spec ps 1#u8 _ 0#usize (Nat.le_refl _) (by simp)
    simp only [↓reduceIte, hr, bind_ok]
    cases r with
    | none =>
      refine ⟨ps, rfl, ?_⟩
      have hno : ∀ q ∈ ps.val.map parameter, (q.code == 1) = false := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := hf p (by rw [h00, List.drop_zero]; exact hp)
        simp only [parameter, beq_eq_false_iff_ne, ne_eq, ← hw1, w8_eq_iff]
        exact this
      rw [List.filter_eq_nil_iff.mpr (fun q hq => by have := hno q hq; simpa using this),
        List.filter_eq_self.mpr (fun q hq => by have := hno q hq; simpa using this)]
      rfl
    | some j =>
      obtain ⟨-, hj, hjc⟩ := hf
      set x := ps.val[j.val]'hj
      have hsplit : ps.val = ps.val.take j.val ++ x :: ps.val.drop (j.val + 1) := by
        conv_lhs => rw [← List.take_append_drop j.val ps.val]
        rw [List.drop_eq_getElem_cons hj]
      obtain ⟨s', hs', hs'v⟩ := to_front_loop_spec j.val j ps (ps.val.take j.val)
        (ps.val.drop (j.val + 1)) x rfl hsplit (by simp; omega)
      refine ⟨s', hs', ?_⟩
      have hx : (parameter x).code = 1 := by simp [parameter, hjc, hw1]
      have hothers : ∀ q ∈ (ps.val.take j.val ++ ps.val.drop (j.val + 1)).map parameter,
          q.code ≠ 1 := by
        intro q hq e
        rw [hsplit, List.map_append, List.map_cons, List.map_append, List.map_cons] at hnd
        rw [List.nodup_middle] at hnd
        apply (List.nodup_cons.mp hnd).1
        rw [hx, ← e, ← List.map_append]
        exact List.mem_map_of_mem (by simpa [List.map_append] using hq)
      have hneq : ∀ L, L ⊆ (ps.val.take j.val ++ ps.val.drop (j.val + 1)).map parameter →
          L.filter (fun p => p.code == 1) = [] ∧ L.filter (fun p => p.code != 1) = L := by
        intro L hL
        refine ⟨List.filter_eq_nil_iff.mpr (fun q hq => ?_),
          List.filter_eq_self.mpr (fun q hq => ?_)⟩
        · simpa using hothers q (hL hq)
        · simpa using hothers q (hL hq)
      have hT := hneq ((ps.val.take j.val).map parameter) (by
        intro q hq; rw [List.map_append]; exact List.mem_append_left _ hq)
      have hD := hneq ((ps.val.drop (j.val + 1)).map parameter) (by
        intro q hq; rw [List.map_append]; exact List.mem_append_right _ hq)
      rw [hs'v]
      conv_rhs => rw [hsplit]
      simp only [List.map_cons, List.map_append, List.filter_append, List.filter_cons, hx,
        beq_self_eq_true, ↓reduceIte, hT.1, hT.2, hD.1, hD.2, List.nil_append]
      simp

end Rust

#print axioms select_nodup
#print axioms has_code_loop_spec
#print axioms position_loop_spec
#print axioms to_front_loop_spec
#print axioms option_order_spec
#print axioms select_fresh
#print axioms requested_value_spec
#print axioms take_code_spec
#print axioms take_one_spec
#print axioms take_first_loop_spec
#print axioms take_requested_loop_spec
#print axioms client_parameters_loop_spec
#print axioms class_parameters_loop_spec
#print axioms subnet_parameters_loop_spec
#print axioms select_parameters_spec

end DhcpServer
