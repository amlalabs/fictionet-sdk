import HostIndexProofs

/-! Not built yet: the new index, the path walk and the memory theorem, added after
the last full build when proof work stopped (2026-11-21). Kept out of the default
build until it is finished. It was cut from the end of HostIndexProofs, inside its
`section Rust`, whose variables it still needs. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

/-! ## A new index -/

/-- `Index::new` over buckets that are all empty is an index with the given
keys, or `none` exactly when the number of buckets is not a power of two;
over any pool none of whose records is indexed or on a path, it holds the
invariant and nothing is in it. -/
theorem new_spec (lw : PoolProofs.Lawful ar am) (buckets : X) (k0 k1 : U64)
    (hempty : ∀ bk ∈ (lw.view buckets).val, bk.keys = none ∧ bk.paths = none) :
    ∃ o, host.index.Index.new cp ar am buckets k0 k1 = ok o ∧
      (o = none ↔ ¬ (lw.view buckets).val.length.isPowerOfTwo) ∧
      ∀ ix, o = some ix → ix.k0 = k0 ∧ ix.k1 = k1 ∧ ix.buckets = buckets ∧
        ∀ (model : P → H → Option (host.rows.Row C H)) (p : P),
          (∀ h r, model p h = some r → r.indexed = false ∧ r.on_path = false) →
          Inv lw model ix p ∧ ∀ h k, ¬ IndexedAs (model p) h k := by
  by_cases hpow : (lw.view buckets).val.length.isPowerOfTwo
  · refine ⟨some { k0 := k0, k1 := k1, buckets := buckets, marker := () }, ?_,
      by simp [hpow], ?_⟩
    · unfold host.index.Index.new
      simp [lw.as_ref, core.num.Usize.is_power_of_two, UScalar.is_power_of_two, Slice.len_val,
        hpow]
    · rintro ix hix
      cases hix
      refine ⟨rfl, rfl, rfl, fun model p hn => ⟨⟨⟨fun _ => [], fun _ => []⟩, ?_⟩, ?_⟩⟩
      · have hnot : ∀ h r, model p h = some r → r.indexed = false := fun h r hr => (hn h r hr).1
        constructor
        · simp [Slice.len_val]
        · simp only [Slice.len_val]
          exact Nat.pos_of_isPowerOfTwo hpow
        · intro b bk hb
          obtain ⟨_, hbe⟩ := List.getElem?_eq_some_iff.mp hb
          exact (hempty bk (hbe ▸ List.getElem_mem _)).1
        · intro b bk hb
          obtain ⟨_, hbe⟩ := List.getElem?_eq_some_iff.mp hb
          exact (hempty bk (hbe ▸ List.getElem_mem _)).2
        · intro b; trivial
        · intro b; trivial
        · intro b; exact List.nodup_nil
        · intro b; exact List.nodup_nil
        · intro b h
          simp only [List.not_mem_nil, false_iff]
          rintro ⟨r, hr, hi, -⟩
          rw [hnot h r hr] at hi
          cases hi
        · intro b h
          simp only [List.not_mem_nil, false_iff]
          rintro ⟨r, hr, hi, -⟩
          rw [hnot h r hr] at hi
          cases hi
        · intro h r hr
          rw [(hn h r hr).1, (hn h r hr).2]
          rfl
        · rintro h1 h2 q ⟨r, hr, hi, -⟩
          rw [(hn h1 r hr).1] at hi
          cases hi
      · rintro h k ⟨r, hr, hi, -⟩
        rw [(hn h r hr).1] at hi
        cases hi
  · refine ⟨none, ?_, by simp [hpow], by simp⟩
    unfold host.index.Index.new
    simp [lw.as_ref, core.num.Usize.is_power_of_two, UScalar.is_power_of_two, Slice.len_val,
      hpow]

/-! ## Walking a path -/

/-- The records the walk of `path_mtu` visits from `at`: `on_path_from`
gave `at`; from each record, `path_after` and then `on_path_from` give the
next. -/
inductive Walk (cp : core.marker.Copy H) (ar : core.convert.AsRef X (Slice (host.index.Bucket H)))
    (am : core.convert.AsMut X (Slice (host.index.Bucket H)))
    (pl : pool.Pool P (host.rows.Row C H) H) (p : P) (lo re : fictionet_core.addresses.Address) :
    Option H → List H → Prop
  | done : Walk cp ar am pl p lo re none []
  | step {h : H} {rest : List H} {a o : Option H} :
      host.index.Index.path_after cp ar am pl p h = ok a →
      host.index.Index.on_path_from cp ar am pl p lo re a = ok o →
      Walk cp ar am pl p lo re o rest → Walk cp ar am pl p lo re (some h) (h :: rest)

/-- The path of a record. -/
def pathOfRow (rows : H → Option (host.rows.Row C H)) (h : H) :
    Option (fictionet_core.addresses.Address × fictionet_core.addresses.Address) :=
  ((rows h).map (·.key)).bind pathOfKey

theorem on_path_from_loop_spec (hl : PoolProofs.Laws pl inv model issued) {p : P}
    (hp : inv p) (lo re : fictionet_core.addresses.Address) :
    ∀ (L : List H) (prev : Option H), Linked (pathOf (model p)) prev L →
      host.index.Index.on_path_from_loop pl L.head? p lo re =
        ok (L.find? (fun h => decide (pathOfRow (model p) h = some (lo, re))))
  | [], _, _ => by
    unfold host.index.Index.on_path_from_loop
    simp
  | x :: t, _, ⟨l, hfx, _, hn, ht⟩ => by
    unfold host.index.Index.on_path_from_loop
    simp only [pathOf] at hfx
    cases hx : model p x with
    | none => rw [hx] at hfx; simp at hfx
    | some row =>
      rw [hx] at hfx
      simp only [Option.map_some, Option.some.injEq] at hfx
      simp only [List.head?_cons, hl.get p x hp, hx, bind_ok, is_on_spec, List.find?_cons,
        pathOfRow, Option.map_some, Option.bind_some]
      by_cases hk : pathOfKey row.key = some (lo, re)
      · simp [hk]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfx, hn]
        exact on_path_from_loop_spec hl hp lo re t (some x) ht

theorem Linked.drop {f : H → Option (host.rows.Links H)} {D : List H} :
    ∀ {A : List H} {prev : Option H}, Linked f prev (A ++ D) → Linked f (A.getLast?.or prev) D
  | [], prev, h => by simpa using h
  | y :: A, prev, ⟨_, _, _, _, hr⟩ => by
    have := Linked.drop (A := A) hr
    rw [getLast?_cons_or, or_some_or]
    exact this

/-- `path_head`, then `on_path_from` and `path_after` in turn, as
`path_mtu` uses them, visit exactly the indexed connections on the path
from `lo` to `re`, each once. -/
theorem walk_spec (hl : PoolProofs.Laws pl inv model issued) (lw : PoolProofs.Lawful ar am)
    (ix : host.index.Index H X) (p : P) (hp : inv p) (hI : Inv lw model ix p)
    (lo re : fictionet_core.addresses.Address) :
    ∃ hd o W, host.index.Index.path_head cp ar am ix lo re = ok hd ∧
      host.index.Index.on_path_from cp ar am pl p lo re hd = ok o ∧
      Walk cp ar am pl p lo re o W ∧ W.Nodup ∧
      ∀ h, h ∈ W ↔ ∃ r q, model p h = some r ∧ r.indexed = true ∧ r.key = .Pair q ∧
        q.«local».address = lo ∧ q.remote.address = re := by
  obtain ⟨s, hH⟩ := hI
  obtain ⟨cb, bk, hPB, hcv, hbk, -, hbkp⟩ := path_slot lw hH lo re
  have hL := hH.pathsLinked (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) lo re)
  have hwalk : ∀ (D A : List H),
      s.paths (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) lo re) = A ++ D →
      Walk cp ar am pl p lo re
        (D.find? (fun h => decide (pathOfRow (model p) h = some (lo, re))))
        (D.filter (fun h => decide (pathOfRow (model p) h = some (lo, re)))) := by
    intro D
    induction D with
    | nil => intro A _; exact Walk.done
    | cons y D ih =>
      intro A hA
      have hLA := hL
      rw [hA] at hLA
      obtain ⟨ly, hly, -, hlyn⟩ := Linked.split hLA
      have hLD := Linked.drop (A := A ++ [y]) (by simpa using hLA)
      have hnext := ih (A ++ [y]) (by rw [hA]; simp)
      have hafter : host.index.Index.path_after cp ar am pl p y = ok D.head? := by
        unfold host.index.Index.path_after
        simp only [pathOf] at hly
        cases hy : model p y with
        | none => rw [hy] at hly; cases hly
        | some x =>
          rw [hy] at hly
          simp only [Option.map_some, Option.some.injEq] at hly
          simp only [hl.get p y hp, hy, bind_ok]
          rw [hly, hlyn]
      have hfrom : host.index.Index.on_path_from cp ar am pl p lo re D.head? =
          ok (D.find? (fun h => decide (pathOfRow (model p) h = some (lo, re)))) :=
        on_path_from_loop_spec hl hp lo re D _ hLD
      by_cases hy : pathOfRow (model p) y = some (lo, re)
      · simp only [List.find?_cons, List.filter_cons, hy, decide_true]
        exact Walk.step hafter hfrom hnext
      · simp only [List.find?_cons, List.filter_cons, hy, decide_false]
        exact hnext
  refine ⟨_, _, _, ?_, on_path_from_loop_spec hl hp lo re _ none hL,
    hwalk _ [] rfl, (hH.pathsNodup _).filter _, ?_⟩
  · unfold host.index.Index.path_head
    rw [path_bucket_eq lw, hPB, bind_ok, head_eq lw, hbk]
    simp only [Option.bind_some, getCh, hbkp]
  · intro h
    rw [List.mem_filter, hH.pathsMem]
    constructor
    · rintro ⟨⟨r, hr, hi, -⟩, hpath⟩
      have hpath' : pathOfRow (model p) h = some (lo, re) := by simpa using hpath
      simp only [pathOfRow, hr, Option.map_some, Option.bind_some] at hpath'
      cases hk : r.key with
      | Pair q =>
        rw [hk] at hpath'
        simp only [pathOfKey, Option.some.injEq, Prod.mk.injEq] at hpath'
        exact ⟨r, q, hr, hi, hk, hpath'.1, hpath'.2⟩
      | Listen l =>
        rw [hk] at hpath'
        cases hpath'
    · rintro ⟨r, q, hr, hi, hk, hlo, hre⟩
      refine ⟨⟨r, hr, hi, ?_⟩, ?_⟩
      · rw [hk]
        simp [ptOf, pathOfKey, hlo, hre]
      · simp [pathOfRow, hr, hk, pathOfKey, hlo, hre]

/-! ## The index holds nothing outside the pool -/

/-- Every handle the index reaches names a record the pool holds, which it
gave out: the heads of the buckets, and the links of each record in a chain
(key links of indexed records, path links of records on a path). -/
theorem reaches_live (hl : PoolProofs.Laws pl inv model issued) (lw : PoolProofs.Lawful ar am)
    (ix : host.index.Index H X) (p : P) (hp : inv p) (hI : Inv lw model ix p) :
    (∀ b bk h, (lw.view ix.buckets).val[b]? = some bk → (bk.keys = some h ∨ bk.paths = some h) →
      (∃ v, model p h = some v) ∧ issued p h) ∧
    (∀ h r h', model p h = some r → r.indexed = true →
      (r.chain.prev = some h' ∨ r.chain.next = some h') → (∃ v, model p h' = some v) ∧ issued p h') ∧
    (∀ h r h', model p h = some r → r.on_path = true →
      (r.path.prev = some h' ∨ r.path.next = some h') → (∃ v, model p h' = some v) ∧ issued p h') := by
  obtain ⟨s, hH⟩ := hI
  have live : ∀ h, (∃ v, model p h = some v) → (∃ v, model p h = some v) ∧ issued p h :=
    fun h ⟨v, hv⟩ => ⟨⟨v, hv⟩, hl.live p h v hp hv⟩
  have inK : ∀ b h, h ∈ s.keys b → ∃ v, model p h = some v := by
    intro b h hm
    obtain ⟨v, hv, -⟩ := (hH.keysMem b h).mp hm
    exact ⟨v, hv⟩
  have inP : ∀ b h, h ∈ s.paths b → ∃ v, model p h = some v := by
    intro b h hm
    obtain ⟨v, hv, -⟩ := (hH.pathsMem b h).mp hm
    exact ⟨v, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro b bk h hb (hk | hk)
    · rw [hH.keysHead b bk hb] at hk
      exact live h (inK b h (mem_of_head? hk))
    · rw [hH.pathsHead b bk hb] at hk
      exact live h (inP b h (mem_of_head? hk))
  · intro h r h' hr hi hn
    have hm : h ∈ s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key) :=
      (hH.keysMem _ h).mpr ⟨r, hr, hi, rfl⟩
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hm
    have hL := hH.keysLinked (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)
    rw [hAB] at hL
    obtain ⟨l, hl0, hlp, hln⟩ := Linked.split hL
    simp only [chainOf, hr, Option.map_some, Option.some.injEq] at hl0
    subst hl0
    apply live
    rcases hn with hn | hn
    · rw [hlp] at hn
      cases hA : A.getLast? with
      | none => rw [hA] at hn; cases hn
      | some a =>
        rw [hA] at hn
        cases hn
        exact inK _ a (by rw [hAB]; simp [mem_of_getLast? hA])
    · rw [hln] at hn
      exact inK _ h' (by rw [hAB]; simp [mem_of_head? hn])
  · intro h r h' hr hon hn
    have hi : r.indexed = true := by
      have := hH.onPath h r hr
      rw [hon] at this
      cases hr' : r.indexed
      · rw [hr'] at this; cases this
      · rfl
    have hpt : (pathOfKey r.key).isSome = true := by
      have := hH.onPath h r hr
      rw [hon, hi] at this
      simpa using this.symm
    obtain ⟨c, hc⟩ : ∃ c, ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = some c := by
      cases hk : pathOfKey r.key with
      | none => rw [hk] at hpt; cases hpt
      | some x => exact ⟨_, by simp [ptOf, hk]⟩
    have hm : h ∈ s.paths c := (hH.pathsMem c h).mpr ⟨r, hr, hi, hc⟩
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hm
    have hL := hH.pathsLinked c
    rw [hAB] at hL
    obtain ⟨l, hl0, hlp, hln⟩ := Linked.split hL
    simp only [pathOf, hr, Option.map_some, Option.some.injEq] at hl0
    subst hl0
    apply live
    rcases hn with hn | hn
    · rw [hlp] at hn
      cases hA : A.getLast? with
      | none => rw [hA] at hn; cases hn
      | some a =>
        rw [hA] at hn
        cases hn
        exact inP c a (by rw [hAB]; simp [mem_of_getLast? hA])
    · rw [hln] at hn
      exact inP c h' (by rw [hAB]; simp [mem_of_head? hn])

end Rust

end TcpHostProofs
