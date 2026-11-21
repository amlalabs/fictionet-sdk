import HostIndex

/-! # The TCP host's index refines a finite map

Proved over the translated Rust (`host.index.Index`), for any pool with
the laws (`PoolProofs.Laws`) and any bucket memory read through a lawful
`AsRef`/`AsMut` (`PoolProofs.Lawful`).

`Inv lw model ix p` is `Holds` (`HostIndex`) of the index `ix`'s buckets
and keys and the pool `p`'s model. Over it:

* `new_spec`: `Index::new` over empty buckets is an index that holds
  nothing, over any pool none of whose records is indexed.
* `find_pair_spec`: `find_pair` returns the indexed record whose key is
  `Pair pair`, and `none` when there is none.
* `find_listening_spec`: `find_listening` returns an indexed record whose key
  is exactly `Listen l` when there is one, else `none`.
* `link_spec`: `link` of an unindexed live record adds exactly it and keeps
  every other record's fields but its links; given that no indexed record
  has its pair, the invariant holds after. `link_needs_unique`: without
  that, it does not.
* `unlink_spec`: `unlink` of an indexed record removes exactly it, keeps
  every other record's fields but its links, and keeps the invariant.
* `walk_spec`: `path_head`, then `on_path_from` and `path_after` in turn,
  visit exactly the indexed connections on a path, each once.
* `reaches_live`: every handle the index reaches, from a bucket or from an
  indexed record's links, names a record the pool holds.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

open TableProofs (ok_of_spec)

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

section Rust

variable {H X C P : Type} {cp : core.marker.Copy H}
  {ar : core.convert.AsRef X (Slice (host.index.Bucket H))}
  {am : core.convert.AsMut X (Slice (host.index.Bucket H))}
  {pl : pool.Pool P (host.rows.Row C H) H}
  {inv : P → Prop} {model : P → H → Option (host.rows.Row C H)} {issued : P → H → Prop}

/-- The invariant of the index `ix` over the pool `p`. -/
def Inv (lw : PoolProofs.Lawful ar am) (model : P → H → Option (host.rows.Row C H))
    (ix : host.index.Index H X) (p : P) : Prop :=
  ∃ s, Holds ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (lw.view ix.buckets).val (model p) s

/-! ## The pieces of the index -/

theorem key_bucket_eq (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X)
    (key : host.rows.Key) :
    host.index.Index.key_bucket cp ar am ix key =
      KB ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) key := by
  cases key <;> simp only [host.index.Index.key_bucket, host.index.Index.bucket, KB, slotOf,
    keyWords, lw.as_ref, bind_ok]

theorem path_bucket_eq (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X)
    (lo re : net.header.Address) :
    host.index.Index.path_bucket cp ar am ix lo re =
      PB ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) lo re := by
  simp only [host.index.Index.path_bucket, host.index.Index.bucket, PB, slotOf, lw.as_ref, bind_ok]

/-- The head of one of a bucket's chains. -/
def getCh : host.index.Chain → host.index.Bucket H → Option H
  | .Keys, b => b.keys
  | .Paths, b => b.paths

/-- A bucket with the head of one chain replaced. -/
def setCh : host.index.Chain → host.index.Bucket H → Option H → host.index.Bucket H
  | .Keys, b, h => { b with keys := h }
  | .Paths, b, h => { b with paths := h }

theorem head_eq (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X) (b : Usize)
    (ch : host.index.Chain) :
    host.index.Index.head cp ar am ix b ch =
      ok (((lw.view ix.buckets).val[b.val]?).bind (getCh ch)) := by
  unfold host.index.Index.head
  simp only [lw.as_ref, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq]
  cases (lw.view ix.buckets).val[b.val]? with
  | none => rfl
  | some bk => cases ch <;> rfl

theorem set_head_spec (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X) (b : Usize)
    (ch : host.index.Chain) (hd : Option H) {bk : host.index.Bucket H}
    (hbk : (lw.view ix.buckets).val[b.val]? = some bk) :
    ∃ ix', host.index.Index.set_head cp ar am ix b ch hd = ok ix' ∧ ix'.k0 = ix.k0 ∧
      ix'.k1 = ix.k1 ∧
      (lw.view ix'.buckets).val = (lw.view ix.buckets).val.set b.val (setCh ch bk hd) := by
  obtain ⟨back, hm, hb⟩ := lw.as_mut ix.buckets
  have hv : ∀ x, (lw.view (back ((lw.view ix.buckets).set_opt b (some x)))).val =
      (lw.view ix.buckets).val.set b.val x := by
    intro x
    rw [hb _ (by simp [Slice.set_opt, List.length_set_opt])]
    simp [Slice.set_opt, PoolProofs.set_opt_some]
  cases ch
  · refine ⟨{ ix with buckets := back ((lw.view ix.buckets).set_opt b (some { bk with keys := hd })) },
      ?_, rfl, rfl, hv _⟩
    unfold host.index.Index.set_head
    simp [hm, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, hbk]
  · refine ⟨{ ix with buckets := back ((lw.view ix.buckets).set_opt b (some { bk with paths := hd })) },
      ?_, rfl, rfl, hv _⟩
    unfold host.index.Index.set_head
    simp [hm, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, hbk]

theorem set_length {α : Type} (L : List α) (i : Nat) (a : α) : (L.set i a).length = L.length :=
  List.length_set

/-! ## The pool, through its laws -/

open Classical in
/-- `m` with `h` mapped to `v`. -/
noncomputable def upd {T : Type} (m : H → Option T) (h : H) (v : Option T) : H → Option T :=
  fun h' => if h' = h then v else m h'

/-- `get_mut` of a live record, written back: the model changes at that
record only. -/
theorem gm_some (hl : PoolProofs.Laws pl inv model issued) {p : P} (hp : inv p) {h : H}
    {u : host.rows.Row C H} (hu : model p h = some u) :
    ∃ back, pl.get_mut p h = ok (some u, back) ∧
      ∀ v, inv (back (some v)) ∧ model (back (some v)) = upd (model p) h (some v) := by
  obtain ⟨back, hg, hb⟩ := hl.get_mut p h hp
  refine ⟨back, by rw [hg, hu], fun v => ?_⟩
  obtain ⟨hi, -, hm⟩ := hb (some v)
  simp only [hu] at hm
  obtain ⟨hself, hoth⟩ := hm
  refine ⟨hi, funext fun h' => ?_⟩
  by_cases e : h' = h
  · subst e
    simp [upd, hself]
  · simp [upd, e, hoth h' e]

/-! ## Finding a record -/

/-- The key of a record. -/
def keyOf (rows : H → Option (host.rows.Row C H)) (h : H) : Option host.rows.Key :=
  (rows h).map (·.key)

theorem find_pair_loop_spec (hl : PoolProofs.Laws pl inv model issued) {p : P} (hp : inv p)
    (pair : host.rows.SocketPair) :
    ∀ (L : List H) (prev : Option H), Linked (chainOf (model p)) prev L →
      host.index.Index.find_pair_loop pl L.head? p pair =
        ok (L.find? (fun h => decide (keyOf (model p) h = some (.Pair pair))))
  | [], _, _ => by
    unfold host.index.Index.find_pair_loop
    simp
  | x :: t, _, ⟨l, hfx, _, hn, ht⟩ => by
    unfold host.index.Index.find_pair_loop
    simp only [chainOf] at hfx
    cases hx : model p x with
    | none => rw [hx] at hfx; simp at hfx
    | some row =>
      rw [hx] at hfx
      simp only [Option.map_some, Option.some.injEq] at hfx
      simp only [List.head?_cons, hl.get p x hp, hx, bind_ok, is_pair_spec, List.find?_cons,
        keyOf, Option.map_some, Option.some.injEq]
      by_cases hk : row.key = .Pair pair
      · simp [hk]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfx, hn]
        exact find_pair_loop_spec hl hp pair t (some x) ht

theorem find_listening_loop_spec (hl : PoolProofs.Laws pl inv model issued) {p : P}
    (hp : inv p) (lis : host.rows.Listening) :
    ∀ (L : List H) (prev : Option H), Linked (chainOf (model p)) prev L →
      host.index.Index.find_listening_loop pl L.head? p lis =
        ok (L.find? (fun h => decide (keyOf (model p) h = some (.Listen lis))))
  | [], _, _ => by
    unfold host.index.Index.find_listening_loop
    simp
  | x :: t, _, ⟨l, hfx, _, hn, ht⟩ => by
    unfold host.index.Index.find_listening_loop
    simp only [chainOf] at hfx
    cases hx : model p x with
    | none => rw [hx] at hfx; simp at hfx
    | some row =>
      rw [hx] at hfx
      simp only [Option.map_some, Option.some.injEq] at hfx
      simp only [List.head?_cons, hl.get p x hp, hx, bind_ok, is_listening_spec,
        List.find?_cons, keyOf, Option.map_some, Option.some.injEq]
      by_cases hk : row.key = .Listen lis
      · simp [hk]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfx, hn]
        exact find_listening_loop_spec hl hp lis t (some x) ht

/-- The key chain a key's record is in, read through the Rust. -/
theorem key_chain (lw : PoolProofs.Lawful ar am) {ix : host.index.Index H X}
    {rows : H → Option (host.rows.Row C H)} {s : Shape H}
    (hH : Holds ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (lw.view ix.buckets).val rows s)
    (key : host.rows.Key) :
    ∃ b : Usize, host.index.Index.key_bucket cp ar am ix key = ok b ∧
      b.val = kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) key ∧
      host.index.Index.head cp ar am ix b .Keys =
        ok (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) key)).head? := by
  obtain ⟨b, hKB, hbv, hblt⟩ := KB_kbN (k0 := ix.k0) (k1 := ix.k1) (key := key) hH.pos
  have hbl : b.val < (lw.view ix.buckets).val.length := by rw [hH.len]; exact hblt
  obtain ⟨bk, hbk⟩ : ∃ bk, (lw.view ix.buckets).val[b.val]? = some bk :=
    ⟨_, List.getElem?_eq_getElem hbl⟩
  have hhead := hH.keysHead (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) key) bk
    (by rw [← hbv]; exact hbk)
  refine ⟨b, by rw [key_bucket_eq lw, hKB], hbv, ?_⟩
  rw [head_eq lw, hbk]
  simp only [Option.bind_some, getCh, hhead]

/-- `find_pair` returns the indexed record whose key is `Pair pair`, and
`none` when there is none. -/
theorem find_pair_spec (hl : PoolProofs.Laws pl inv model issued)
    (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X) (p : P) (hp : inv p)
    (hI : Inv lw model ix p) (pair : host.rows.SocketPair) :
    ∃ o, host.index.Index.find_pair cp ar am pl ix p pair = ok o ∧
      ∀ h, o = some h ↔ IndexedAs (model p) h (.Pair pair) := by
  obtain ⟨s, hH⟩ := hI
  obtain ⟨b, hkb, -, hhd⟩ := key_chain (cp := cp) lw hH (.Pair pair)
  have hloop := find_pair_loop_spec hl hp pair _ none (hH.keysLinked
    (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (.Pair pair)))
  have heq : host.index.Index.find_pair cp ar am pl ix p pair =
      ok ((s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (.Pair pair))).find?
        (fun h => decide (keyOf (model p) h = some (.Pair pair)))) := by
    unfold host.index.Index.find_pair
    rw [hkb, bind_ok, hhd, bind_ok]
    exact hloop
  refine ⟨_, heq, ?_⟩
  · have fwd : ∀ h, (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (.Pair pair))).find?
        (fun h => decide (keyOf (model p) h = some (.Pair pair))) = some h →
        IndexedAs (model p) h (.Pair pair) := by
      intro h e
      have hm := List.mem_of_find?_eq_some e
      have hpred : keyOf (model p) h = some (.Pair pair) := by
        have := List.find?_some e
        simpa using this
      obtain ⟨x, hx, hi, -⟩ := (hH.keysMem _ h).mp hm
      simp only [keyOf, hx, Option.map_some, Option.some.injEq] at hpred
      exact ⟨x, hx, hi, hpred⟩
    intro h
    refine ⟨fwd h, ?_⟩
    rintro ⟨x, hx, hi, hk⟩
    have hm := (hH.keysMem (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (.Pair pair)) h).mpr
      ⟨x, hx, hi, by rw [hk]⟩
    cases hf : (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (.Pair pair))).find?
        (fun h => decide (keyOf (model p) h = some (.Pair pair))) with
    | none =>
      exact absurd (by simp [keyOf, hx, hk]) (List.find?_eq_none.mp hf h hm)
    | some h' =>
      rw [hH.unique h' h pair (fwd h' hf) ⟨x, hx, hi, hk⟩]

/-- `find_listening` returns an indexed record whose key is exactly
`Listen lis` when there is one, else `none`. -/
theorem find_listening_spec (hl : PoolProofs.Laws pl inv model issued)
    (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X) (p : P) (hp : inv p)
    (hI : Inv lw model ix p) (lis : host.rows.Listening) :
    ∃ o, host.index.Index.find_listening cp ar am pl ix p lis = ok o ∧
      (∀ h, o = some h → IndexedAs (model p) h (.Listen lis)) ∧
      (o = none → ∀ h, ¬ IndexedAs (model p) h (.Listen lis)) := by
  obtain ⟨s, hH⟩ := hI
  obtain ⟨b, hkb, -, hhd⟩ := key_chain (cp := cp) lw hH (.Listen lis)
  have hloop := find_listening_loop_spec hl hp lis _ none (hH.keysLinked
    (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (.Listen lis)))
  have heq : host.index.Index.find_listening cp ar am pl ix p lis =
      ok ((s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (.Listen lis))).find?
        (fun h => decide (keyOf (model p) h = some (.Listen lis)))) := by
    unfold host.index.Index.find_listening
    rw [hkb, bind_ok, hhd, bind_ok]
    exact hloop
  refine ⟨_, heq, ?_, ?_⟩
  · intro h e
    have hm := List.mem_of_find?_eq_some e
    have hpred : keyOf (model p) h = some (.Listen lis) := by
      have := List.find?_some e
      simpa using this
    obtain ⟨x, hx, hi, -⟩ := (hH.keysMem _ h).mp hm
    simp only [keyOf, hx, Option.map_some, Option.some.injEq] at hpred
    exact ⟨x, hx, hi, hpred⟩
  · rintro hf h ⟨x, hx, hi, hk⟩
    have hm := (hH.keysMem (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (.Listen lis)) h).mpr
      ⟨x, hx, hi, by rw [hk]⟩
    exact absurd (by simp [keyOf, hx, hk]) (List.find?_eq_none.mp hf h hm)

/-! ## Linking a record -/

/-- The bucket of a key, and what it holds. -/
theorem key_slot (lw : PoolProofs.Lawful ar am) {ix : host.index.Index H X}
    {rows : H → Option (host.rows.Row C H)} {s : Shape H}
    (hH : Holds ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (lw.view ix.buckets).val rows s)
    (key : host.rows.Key) :
    ∃ (b : Usize) (bk : host.index.Bucket H),
      host.index.Index.key_bucket cp ar am ix key = ok b ∧
      b.val = kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) key ∧
      (lw.view ix.buckets).val[b.val]? = some bk ∧
      bk.keys = (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) key)).head? ∧
      bk.paths = (s.paths b.val).head? := by
  obtain ⟨b, hKB, hbv, hblt⟩ := KB_kbN (k0 := ix.k0) (k1 := ix.k1) (key := key) hH.pos
  have hbl : b.val < (lw.view ix.buckets).val.length := by rw [hH.len]; exact hblt
  obtain ⟨bk, hbk⟩ : ∃ bk, (lw.view ix.buckets).val[b.val]? = some bk :=
    ⟨_, List.getElem?_eq_getElem hbl⟩
  have hhead := hH.keysHead (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) key) bk
    (by rw [← hbv]; exact hbk)
  exact ⟨b, bk, by rw [key_bucket_eq lw, hKB], hbv, hbk, hhead, hH.pathsHead _ bk hbk⟩

/-- The bucket of a path, and what it holds. -/
theorem path_slot (lw : PoolProofs.Lawful ar am) {ix : host.index.Index H X}
    {rows : H → Option (host.rows.Row C H)} {s : Shape H}
    (hH : Holds ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (lw.view ix.buckets).val rows s)
    (lo re : net.header.Address) :
    ∃ (c : Usize) (bk : host.index.Bucket H),
      PB ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) lo re = ok c ∧
      c.val = pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) lo re ∧
      (lw.view ix.buckets).val[c.val]? = some bk ∧
      bk.keys = (s.keys c.val).head? ∧
      bk.paths = (s.paths (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) lo re)).head? := by
  obtain ⟨c, hPB, hcv, hclt⟩ := PB_pbN (k0 := ix.k0) (k1 := ix.k1) (lo := lo) (re := re) hH.pos
  have hcl : c.val < (lw.view ix.buckets).val.length := by rw [hH.len]; exact hclt
  obtain ⟨bk, hbk⟩ : ∃ bk, (lw.view ix.buckets).val[c.val]? = some bk :=
    ⟨_, List.getElem?_eq_getElem hcl⟩
  have hhead := hH.pathsHead (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) lo re) bk
    (by rw [← hcv]; exact hbk)
  exact ⟨c, bk, hPB, hcv, hbk, hH.keysHead _ bk hbk, hhead⟩

open Classical in
theorem link_path_spec (hl : PoolProofs.Laws pl inv model issued)
    (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X) (p : P) (hp : inv p) {id : H}
    {r1 : host.rows.Row C H} (hr1 : model p id = some r1) (pair : host.rows.SocketPair)
    {cb : Usize}
    (hcb : PB ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) pair.«local».address
      pair.remote.address = ok cb)
    {bk : host.index.Bucket H} (hbk : (lw.view ix.buckets).val[cb.val]? = some bk)
    (hlive : ∀ f, bk.paths = some f → f ≠ id ∧ ∃ u, model p f = some u) :
    ∃ ix' p', host.index.Index.link_path cp ar am pl ix p id pair = ok (ix', p') ∧ inv p' ∧
      ix'.k0 = ix.k0 ∧ ix'.k1 = ix.k1 ∧
      (lw.view ix'.buckets).val = (lw.view ix.buckets).val.set cb.val { bk with paths := some id } ∧
      ∀ h, model p' h = if h = id then some { r1 with on_path := true, path := ⟨none, bk.paths⟩ }
        else if bk.paths = some h then
          (model p h).map (fun x => { x with path := { x.path with prev := some id } })
        else model p h := by
  obtain ⟨ix', hs, hk0, hk1, hv⟩ := set_head_spec (cp := cp) lw ix cb .Paths (some id) hbk
  obtain ⟨back1, hg1, hb1⟩ := gm_some hl hp hr1
  cases hph : bk.paths with
  | none =>
    obtain ⟨hi1, hm1⟩ := hb1 { r1 with on_path := true, path := ⟨none, none⟩ }
    refine ⟨ix', _, ?_, hi1, hk0, hk1, by rw [hv]; rfl, fun h => ?_⟩
    · unfold host.index.Index.link_path
      simp [path_bucket_eq lw, hcb, head_eq lw, hbk, getCh, hph, hg1, hs]
    · rw [hm1]
      by_cases e : h = id <;> simp [upd, e]
  | some f =>
    obtain ⟨hfne, u, hu⟩ := hlive f hph
    obtain ⟨hi1, hm1⟩ := hb1 { r1 with on_path := true, path := ⟨none, some f⟩ }
    have hu1 : model (back1 (some { r1 with on_path := true, path := ⟨none, some f⟩ })) f =
        some u := by
      rw [hm1]
      simp [upd, hfne, hu]
    obtain ⟨back2, hg2, hb2⟩ := gm_some hl hi1 hu1
    obtain ⟨hi2, hm2⟩ := hb2 { u with path := { u.path with prev := some id } }
    refine ⟨ix', _, ?_, hi2, hk0, hk1, by rw [hv]; rfl, fun h => ?_⟩
    · unfold host.index.Index.link_path
      simp [path_bucket_eq lw, hcb, head_eq lw, hbk, getCh, hph, hg1, hg2, hs]
    · rw [hm2, hm1]
      by_cases e1 : h = f
      · subst e1
        simp [upd, hfne, hu]
      · by_cases e2 : h = id
        · subst e2
          simp [upd, e1]
        · simp [upd, e1, e2, Ne.symm e1]

/-- A record's fields but its links. -/
def body (x : host.rows.Row C H) : host.rows.Row C H :=
  { x with chain := ⟨none, none⟩, path := ⟨none, none⟩ }

/-- What `link` of the unindexed live record `id` (the record `r`) does,
from the index `ix` over the pool `p` to `ix'` over `p'`: the same keys and
number of buckets; exactly `id` added to the index under its key; every other
record's fields but its links kept, and `id`'s too but `indexed` and
`on_path`; and the invariant kept when no indexed record has `id`'s pair. -/
def LinkPost (lw : PoolProofs.Lawful ar am) (model : P → H → Option (host.rows.Row C H))
    (ix : host.index.Index H X) (p : P) (id : H) (r : host.rows.Row C H)
    (ix' : host.index.Index H X) (p' : P) : Prop :=
  ix'.k0 = ix.k0 ∧ ix'.k1 = ix.k1 ∧
  (lw.view ix'.buckets).val.length = (lw.view ix.buckets).val.length ∧
  (∀ h k, IndexedAs (model p') h k ↔ IndexedAs (model p) h k ∨ (h = id ∧ k = r.key)) ∧
  (∀ h, h ≠ id → (model p' h).map body = (model p h).map body) ∧
  (model p' id).map body =
    some (body { r with indexed := true, on_path := (pathOfKey r.key).isSome }) ∧
  ((∀ q, r.key = .Pair q → ∀ h, ¬ IndexedAs (model p) h (.Pair q)) → Inv lw model ix' p')

theorem len_eq {α : Type} {a b : Slice α} (h : a.val.length = b.val.length) :
    Slice.len a = Slice.len b := by
  apply UScalar.eq_of_val_eq
  simp only [Slice.len_val]
  exact h

/-- The link post-condition from the record and bucket effects. -/
theorem link_finish (lw : PoolProofs.Lawful ar am) {ix ix' : host.index.Index H X} {p p' : P}
    {s : Shape H}
    (hH : Holds ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (lw.view ix.buckets).val (model p) s)
    {id : H} {r : host.rows.Row C H} (hr : model p id = some r) (hu : r.indexed = false)
    (hk0 : ix'.k0 = ix.k0) (hk1 : ix'.k1 = ix.k1)
    (hlen : (lw.view ix'.buckets).val.length = (lw.view ix.buckets).val.length)
    (hid : model p' id = some { r with
      indexed := true
      chain := ⟨none, (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)).head?⟩
      on_path := (ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key).isSome
      path := match ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key with
        | some c => ⟨none, (s.paths c).head?⟩
        | none => r.path })
    (hother : ∀ h, h ≠ id → model p' h = (model p h).map (adjust id
      (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)).head?
      ((ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key).bind (fun c => (s.paths c).head?))
      h))
    (hBk : ∀ c, ((lw.view ix'.buckets).val[c]?).map (·.keys) =
      if c = kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key then some (some id)
      else ((lw.view ix.buckets).val[c]?).map (·.keys))
    (hBp : ∀ c, ((lw.view ix'.buckets).val[c]?).map (·.paths) =
      if ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = some c then some (some id)
      else ((lw.view ix.buckets).val[c]?).map (·.paths)) :
    LinkPost lw model ix p id r ix' p' := by
  refine ⟨hk0, hk1, hlen, fun h k => link_indexed hr hu ?_ ⟨_, hid⟩ hother h k, ?_, ?_, ?_⟩
  · intro x hx
    rw [hid] at hx
    cases hx
    exact ⟨rfl, rfl⟩
  · intro h hne
    rw [hother h hne]
    cases model p h <;> simp [body, adjust]
  · rw [hid]
    simp [body, ptOf]
  · intro hq
    refine ⟨linkShape s id (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)
      (ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key), ?_⟩
    rw [hk0, hk1, len_eq hlen]
    exact hH.link hr hu hq hid hother hlen hBk hBp

theorem lt_of_getElem? {α : Type} {V : List α} {b : Nat} {x : α} (h : V[b]? = some x) :
    b < V.length := by
  by_contra hc
  rw [List.getElem?_eq_none_iff.mpr (by omega)] at h
  cases h

/-- The buckets after `link` of a connection: its key bucket `b` and its path
bucket `cb` point to it. -/
theorem buckets_two {V : List (host.index.Bucket H)} {b cb : Nat} {kv pv : Option H}
    {bk bk' : host.index.Bucket H} (hb : V[b]? = some bk) (hcb : cb < V.length)
    (hbk' : (V.set b { bk with keys := kv })[cb]? = some bk') (c : Nat) :
    (((V.set b { bk with keys := kv }).set cb { bk' with paths := pv })[c]?).map
        (·.keys) = (if c = b then some kv else (V[c]?).map (·.keys)) ∧
    (((V.set b { bk with keys := kv }).set cb { bk' with paths := pv })[c]?).map
        (·.paths) = (if cb = c then some pv else (V[c]?).map (·.paths)) := by
  have hbl := lt_of_getElem? hb
  constructor
  · rw [List.getElem?_set, List.length_set]
    by_cases e1 : cb = c
    · subst e1
      rw [ite_t rfl, ite_t hcb]
      simp only [Option.map_some]
      rw [List.getElem?_set] at hbk'
      by_cases e2 : b = cb
      · subst e2
        rw [ite_t rfl, ite_t hbl] at hbk'
        cases hbk'
        simp
      · rw [ite_f e2] at hbk'
        rw [ite_f (fun h => e2 h.symm), hbk']
        rfl
    · rw [ite_f e1, List.getElem?_set]
      by_cases e2 : b = c
      · subst e2
        simp [hbl]
      · rw [ite_f e2, ite_f (fun h => e2 h.symm)]
  · rw [List.getElem?_set, List.length_set]
    by_cases e1 : cb = c
    · subst e1
      simp [hcb]
    · rw [ite_f e1, ite_f e1, List.getElem?_set]
      by_cases e2 : b = c
      · subst e2
        obtain ⟨_, hbe⟩ := List.getElem?_eq_some_iff.mp hb
        simp [hbl, hbe]
      · rw [ite_f e2]

/-- The buckets after `link` of a record in LISTEN: its key bucket `b`
points to it. -/
theorem buckets_one {V : List (host.index.Bucket H)} {b : Nat} {kv : Option H}
    {bk : host.index.Bucket H} (hb : V[b]? = some bk) (c : Nat) :
    ((V.set b { bk with keys := kv })[c]?).map (·.keys) =
        (if c = b then some kv else (V[c]?).map (·.keys)) ∧
    ((V.set b { bk with keys := kv })[c]?).map (·.paths) = (V[c]?).map (·.paths) := by
  have hbl := lt_of_getElem? hb
  rw [List.getElem?_set]
  by_cases e : c = b
  · subst e
    obtain ⟨_, hbe⟩ := List.getElem?_eq_some_iff.mp hb
    simp [hbl, hbe]
  · have e' : ¬ b = c := fun h => e h.symm
    simp [e, e']

open Classical in
/-- `link` of an unindexed live record: see `LinkPost`. -/
theorem link_spec (hl : PoolProofs.Laws pl inv model issued) (lw : PoolProofs.Lawful ar am)
    (ix : host.index.Index H X) (p : P) (hp : inv p) (hI : Inv lw model ix p) {id : H}
    {r : host.rows.Row C H} (hr : model p id = some r) (hu : r.indexed = false) :
    ∃ ix' p', host.index.Index.link cp ar am pl ix p id = ok (ix', p') ∧ inv p' ∧
      LinkPost lw model ix p id r ix' p' := by
  obtain ⟨s, hH⟩ := hI
  have hon : r.on_path = false := by
    have := hH.onPath id r hr
    rw [hu] at this
    simpa using this
  have hidk := hH.notIndexed_keys hr hu
  have hidp := hH.notIndexed_paths hr hu
  obtain ⟨b, bk, hkb, hbv, hbk, hbkk, -⟩ := key_slot (cp := cp) lw hH r.key
  obtain ⟨ix1, hs1, hk01, hk11, hv1⟩ := set_head_spec (cp := cp) lw ix b .Keys (some id) hbk
  have hlen1 : (lw.view ix1.buckets).val.length = (lw.view ix.buckets).val.length := by
    rw [hv1, List.length_set]
  have hn1 : Slice.len (lw.view ix1.buckets) = Slice.len (lw.view ix.buckets) := len_eq hlen1
  obtain ⟨back1, hg1, hb1⟩ := gm_some hl hp hr
  have hlivek : ∀ f, (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)).head? =
      some f → f ≠ id ∧ ∃ u, model p f = some u := by
    intro f hf
    have hm := mem_of_head? hf
    refine ⟨fun e => hidk _ (e ▸ hm), ?_⟩
    obtain ⟨u, hu', -⟩ := (hH.keysMem _ f).mp hm
    exact ⟨u, hu'⟩
  -- The key chain: the record's own write, then the old head's.
  have key_part : ∀ (kh : Option H),
      (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)).head? = kh →
      ∃ p2, inv p2 ∧ (∀ h, model p2 h = if h = id then
          some { r with indexed := true, chain := ⟨none, kh⟩ }
        else if kh = some h then
          (model p h).map (fun x => { x with chain := { x.chain with prev := some id } })
        else model p h) ∧
        (∀ q, r.key = .Pair q → host.index.Index.link cp ar am pl ix p id =
          host.index.Index.link_path cp ar am pl ix1 p2 id q) ∧
        (∀ l, r.key = .Listen l → host.index.Index.link cp ar am pl ix p id = ok (ix1, p2)) := by
    intro kh hkh
    obtain ⟨hi1, hm1⟩ := hb1 { r with indexed := true, chain := ⟨none, kh⟩ }
    cases kh with
    | none =>
      refine ⟨_, hi1, fun h => ?_, fun q hq => ?_, fun l hq => ?_⟩
      · rw [hm1]
        by_cases e : h = id <;> simp [upd, e]
      all_goals
        unfold host.index.Index.link
        simp [hl.get p id hp, hr, hu, hkb, head_eq lw, hbk, getCh, hbkk, hkh, hg1, hs1]
        simp [hq]
    | some f =>
      obtain ⟨hfne, u, hu'⟩ := hlivek f hkh
      have hu1 : model (back1 (some { r with indexed := true, chain := ⟨none, some f⟩ })) f =
          some u := by
        rw [hm1]
        simp [upd, hfne, hu']
      obtain ⟨back2, hg2, hb2⟩ := gm_some hl hi1 hu1
      obtain ⟨hi2, hm2⟩ := hb2 { u with chain := { u.chain with prev := some id } }
      refine ⟨_, hi2, fun h => ?_, fun q hq => ?_, fun l hq => ?_⟩
      · rw [hm2, hm1]
        by_cases e1 : h = f
        · subst e1
          simp [upd, hfne, hu']
        · by_cases e2 : h = id
          · subst e2
            simp [upd, e1]
          · simp [upd, e1, e2, Ne.symm e1]
      all_goals
        unfold host.index.Index.link
        simp [hl.get p id hp, hr, hu, hkb, head_eq lw, hbk, getCh, hbkk, hkh, hg1, hg2, hs1]
        simp [hq]
  obtain ⟨p2, hi2, hm2, hlinkP, hlinkL⟩ := key_part _ rfl
  have hp2id : model p2 id = some { r with
      indexed := true
      chain := ⟨none, (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)).head?⟩ } := by
    rw [hm2]
    simp
  have hm2o : ∀ h, h ≠ id → model p2 h =
      (model p h).map (adjust id
        (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)).head? none h) := by
    intro h hne
    rw [hm2]
    by_cases e : (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)).head? = some h
    · rw [ite_f hne, ite_t e]
      cases model p h <;> simp [adjust, e]
    · rw [ite_f hne, ite_f e]
      cases model p h <;> simp [adjust, e]
  rw [hbv] at hbk hv1
  cases hkey : r.key with
  | Listen l =>
    have hpt : ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = none := by
      rw [hkey]; rfl
    refine ⟨ix1, p2, hlinkL l hkey, hi2, ?_⟩
    apply link_finish lw hH hr hu hk01 hk11 hlen1
    · rw [hp2id, hpt]
      simp [hon]
    · intro h hne
      rw [hm2o h hne, hpt]
      rfl
    · intro c
      rw [hv1]
      exact (buckets_one hbk c).1
    · intro c
      rw [hv1, hpt]
      exact (buckets_one hbk c).2
  | Pair q =>
    obtain ⟨cb, bk2, hPB, hcv, hbk2, -, hbk2p⟩ := path_slot lw hH q.«local».address q.remote.address
    have hpt : ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key =
        some (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) q.«local».address q.remote.address) := by
      rw [hkey]; rfl
    have hcbl : cb.val < (lw.view ix.buckets).val.length := lt_of_getElem? hbk2
    obtain ⟨bk', hbk'⟩ : ∃ bk', (lw.view ix1.buckets).val[cb.val]? = some bk' :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlen1]; exact hcbl)⟩
    have hbk'0 := hbk'
    rw [hv1] at hbk'0
    have hbk'p : bk'.paths = bk2.paths := by
      have h1 := hbk'0
      rw [List.getElem?_set] at h1
      by_cases e : kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = cb.val
      · rw [ite_t e, ite_t (by rw [e]; exact hcbl)] at h1
        have h2 := hbk
        rw [e, hbk2] at h2
        cases h2
        cases h1
        rfl
      · rw [ite_f e, hbk2] at h1
        cases h1
        rfl
    have hlivep : ∀ g, bk'.paths = some g → g ≠ id ∧ ∃ u, model p2 g = some u := by
      intro g hg
      rw [hbk'p, hbk2p] at hg
      have hm := mem_of_head? hg
      have hgne : g ≠ id := fun e => hidp _ (e ▸ hm)
      obtain ⟨u, hu', -⟩ := (hH.pathsMem _ g).mp hm
      refine ⟨hgne, adjust id (s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)).head?
        none g u, ?_⟩
      rw [hm2o g hgne, hu']
      rfl
    have hPB1 : PB ix1.k0 ix1.k1 (Slice.len (lw.view ix1.buckets)) q.«local».address
        q.remote.address = ok cb := by
      rw [hk01, hk11, hn1]
      exact hPB
    obtain ⟨ix', p', hlp, hi', hk0', hk1', hv', hm'⟩ :=
      link_path_spec (cp := cp) hl lw ix1 p2 hi2 hp2id q hPB1 hbk' hlivep
    refine ⟨ix', p', by rw [hlinkP q hkey, hlp], hi', ?_⟩
    apply link_finish lw hH hr hu (by rw [hk0', hk01]) (by rw [hk1', hk11])
      (by rw [hv', List.length_set, hlen1])
    · rw [hm', ite_t rfl, hbk'p, hbk2p, hpt]
      simp
    · intro h hne
      rw [hm', ite_f hne, hpt, Option.bind_some, hbk'p, hbk2p]
      by_cases e : (s.paths (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) q.«local».address
          q.remote.address)).head? = some h
      · rw [ite_t e, hm2o h hne]
        cases model p h <;> simp [adjust, e]
      · rw [ite_f e, hm2o h hne]
        cases model p h <;> simp [adjust, e]
    · intro c
      rw [hv', hv1]
      exact (buckets_two hbk hcbl hbk'0 c).1
    · intro c
      rw [hv', hv1, hpt]
      simp only [setCh]
      rw [(buckets_two hbk hcbl hbk'0 c).2, ← hcv]
      simp only [Option.some.injEq]

/-- `link` without the uniqueness of pairs breaks the invariant: if an
indexed record already has the pair of the record linked, the index after it
holds two records with that pair. -/
theorem link_needs_unique (hl : PoolProofs.Laws pl inv model issued)
    (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X) (p : P) (hp : inv p)
    (hI : Inv lw model ix p) {id : H} {r : host.rows.Row C H} (hr : model p id = some r)
    (hu : r.indexed = false) {q : host.rows.SocketPair} (hq : r.key = .Pair q) {h : H}
    (hh : IndexedAs (model p) h (.Pair q)) :
    ∃ ix' p', host.index.Index.link cp ar am pl ix p id = ok (ix', p') ∧
      ¬ Inv lw model ix' p' := by
  obtain ⟨ix', p', he, -, -, -, -, hind, -⟩ := link_spec (cp := cp) hl lw ix p hp hI hr hu
  refine ⟨ix', p', he, ?_⟩
  rintro ⟨s', hH'⟩
  have h1 := (hind h (.Pair q)).mpr (Or.inl hh)
  have h2 := (hind id (.Pair q)).mpr (Or.inr ⟨rfl, hq.symm⟩)
  have := hH'.unique h id q h1 h2
  subst this
  obtain ⟨x, hx, hxi, -⟩ := hh
  rw [hr] at hx
  cases hx
  rw [hu] at hxi
  cases hxi

/-- `link` of a record that is not live, or is indexed already, changes
nothing. -/
theorem link_noop (hl : PoolProofs.Laws pl inv model issued) (ix : host.index.Index H X)
    (p : P) (hp : inv p) (id : H) (hn : ∀ r, model p id = some r → r.indexed = true) :
    host.index.Index.link cp ar am pl ix p id = ok (ix, p) := by
  unfold host.index.Index.link
  cases hr : model p id with
  | none => simp only [hl.get p id hp, hr, bind_ok]
  | some r => simp only [hl.get p id hp, hr, bind_ok, hn r hr, ↓reduceIte]

/-! ## Unlinking a record -/

open Classical in
theorem unlink_path_spec (hl : PoolProofs.Laws pl inv model issued)
    (lw : PoolProofs.Lawful ar am) (ix : host.index.Index H X) (p : P) (hp : inv p)
    (pair : host.rows.SocketPair) (links : host.rows.Links H) {cb : Usize}
    (hcb : PB ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) pair.«local».address
      pair.remote.address = ok cb)
    {bk : host.index.Bucket H} (hbk : (lw.view ix.buckets).val[cb.val]? = some bk)
    (nh : Option H) (hnh0 : links.prev = none → nh = links.next)
    (hnh1 : ∀ a, links.prev = some a → bk.paths = nh)
    (hprev : ∀ a, links.prev = some a → ∃ u, model p a = some u)
    (hnext : ∀ c, links.next = some c → ∃ u, model p c = some u)
    (hdiff : ∀ a, links.prev = some a → links.next ≠ some a) :
    ∃ ix' p', host.index.Index.unlink_path cp ar am pl ix p pair links = ok (ix', p') ∧
      inv p' ∧ ix'.k0 = ix.k0 ∧ ix'.k1 = ix.k1 ∧
      (lw.view ix'.buckets).val = (lw.view ix.buckets).val.set cb.val { bk with paths := nh } ∧
      ∀ h, model p' h = if links.prev = some h then
          (model p h).map (fun x => { x with path := { x.path with next := links.next } })
        else if links.next = some h then
          (model p h).map (fun x => { x with path := { x.path with prev := links.prev } })
        else model p h := by
  obtain ⟨lp, ln⟩ := links
  cases lp with
  | none =>
    have hnh : nh = ln := hnh0 rfl
    subst nh
    cases ln with
    | none =>
      obtain ⟨ix', hs, hk0, hk1, hv⟩ := set_head_spec (cp := cp) lw ix cb .Paths none hbk
      refine ⟨ix', p, ?_, hp, hk0, hk1, by rw [hv]; rfl, fun h => by simp⟩
      unfold host.index.Index.unlink_path
      simp [path_bucket_eq lw, hcb, hs]
    | some c =>
      obtain ⟨ix', hs, hk0, hk1, hv⟩ := set_head_spec (cp := cp) lw ix cb .Paths (some c) hbk
      obtain ⟨u, hu⟩ := hnext c rfl
      obtain ⟨back, hg, hb⟩ := gm_some hl hp hu
      obtain ⟨hi, hm⟩ := hb { u with path := { u.path with prev := none } }
      refine ⟨ix', _, ?_, hi, hk0, hk1, by rw [hv]; rfl, fun h => ?_⟩
      · unfold host.index.Index.unlink_path
        simp [path_bucket_eq lw, hcb, hs, hg]
      · rw [hm]
        by_cases e : h = c
        · subst e
          simp [upd, hu]
        · simp [upd, e, Ne.symm e]
  | some a =>
    have hnh := hnh1 a rfl
    have hvsame : (lw.view ix.buckets).val.set cb.val { bk with paths := nh } =
        (lw.view ix.buckets).val := by
      rw [← hnh]
      exact PoolProofs.set_same hbk
    obtain ⟨u, hu⟩ := hprev a rfl
    obtain ⟨back, hg, hb⟩ := gm_some hl hp hu
    obtain ⟨hi, hm⟩ := hb { u with path := { u.path with next := ln } }
    cases ln with
    | none =>
      refine ⟨ix, _, ?_, hi, rfl, rfl, hvsame.symm, fun h => ?_⟩
      · unfold host.index.Index.unlink_path
        simp [hg]
      · rw [hm]
        by_cases e : h = a
        · subst e
          simp [upd, hu]
        · simp [upd, e, Ne.symm e]
    | some c =>
      have hca : c ≠ a := fun e => hdiff a rfl (by rw [e])
      obtain ⟨w, hw⟩ := hnext c rfl
      have hw1 : model (back (some { u with path := { u.path with next := some c } })) c =
          some w := by
        rw [hm]
        simp [upd, hca, hw]
      obtain ⟨back2, hg2, hb2⟩ := gm_some hl hi hw1
      obtain ⟨hi2, hm2⟩ := hb2 { w with path := { w.path with prev := some a } }
      refine ⟨ix, _, ?_, hi2, rfl, rfl, hvsame.symm, fun h => ?_⟩
      · unfold host.index.Index.unlink_path
        simp [hg, hg2]
      · rw [hm2, hm]
        by_cases e1 : h = c
        · subst e1
          simp [upd, Ne.symm hca, hw]
        · by_cases e2 : h = a
          · subst e2
            simp [upd, e1, hu]
          · simp [upd, e1, e2, Ne.symm e1, Ne.symm e2]

/-- What `unlink` of the indexed record `id` (the record `r`) does, from the
index `ix` over the pool `p` to `ix'` over `p'`: the same keys and number of
buckets; exactly `id` taken out of the index; every other record's fields
but its links kept; `id` left with no links and not indexed; and the
invariant kept. -/
def UnlinkPost (lw : PoolProofs.Lawful ar am) (model : P → H → Option (host.rows.Row C H))
    (ix : host.index.Index H X) (p : P) (id : H) (r : host.rows.Row C H)
    (ix' : host.index.Index H X) (p' : P) : Prop :=
  ix'.k0 = ix.k0 ∧ ix'.k1 = ix.k1 ∧
  (lw.view ix'.buckets).val.length = (lw.view ix.buckets).val.length ∧
  (∀ h k, IndexedAs (model p') h k ↔ IndexedAs (model p) h k ∧ h ≠ id) ∧
  (∀ h, h ≠ id → (model p' h).map body = (model p h).map body) ∧
  model p' id = some { r with
    indexed := false, chain := ⟨none, none⟩, on_path := false, path := ⟨none, none⟩ } ∧
  Inv lw model ix' p'

/-- The unlink post-condition from the record and bucket effects. -/
theorem unlink_finish (lw : PoolProofs.Lawful ar am) {ix ix' : host.index.Index H X}
    {p p' : P} {s : Shape H}
    (hH : Holds ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) (lw.view ix.buckets).val (model p) s)
    {id : H} {r : host.rows.Row C H} (hr : model p id = some r) {A Bk Ap Bp : List H}
    (hk : s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key) = A ++ id :: Bk)
    (hp : ∀ c, ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = some c →
      s.paths c = Ap ++ id :: Bp)
    (hpn : ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = none → Ap = [] ∧ Bp = [])
    (hk0 : ix'.k0 = ix.k0) (hk1 : ix'.k1 = ix.k1)
    (hlen : (lw.view ix'.buckets).val.length = (lw.view ix.buckets).val.length)
    (hid : model p' id = some { r with
      indexed := false, chain := ⟨none, none⟩, on_path := false, path := ⟨none, none⟩ })
    (hother : ∀ h, h ≠ id →
      model p' h = (model p h).map (detach A.getLast? Bk.head? Ap.getLast? Bp.head? h))
    (hBk : ∀ c, ((lw.view ix'.buckets).val[c]?).map (·.keys) =
      if c = kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key then some (A ++ Bk).head?
      else ((lw.view ix.buckets).val[c]?).map (·.keys))
    (hBp : ∀ c, ((lw.view ix'.buckets).val[c]?).map (·.paths) =
      if ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = some c then
        some (Ap ++ Bp).head?
      else ((lw.view ix.buckets).val[c]?).map (·.paths)) :
    UnlinkPost lw model ix p id r ix' p' := by
  refine ⟨hk0, hk1, hlen, fun h k => unlink_indexed ?_ hother h k, ?_, hid, ?_⟩
  · intro x hx
    rw [hid] at hx
    cases hx
    rfl
  · intro h hne
    rw [hother h hne]
    cases model p h <;> simp [body, detach]
  · refine ⟨unlinkShape s (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)
      (ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key) (A ++ Bk) (Ap ++ Bp), ?_⟩
    rw [hk0, hk1, len_eq hlen]
    exact hH.unlink hr hk hp hpn hid hother hlen hBk hBp

theorem head_append_cons {A B : List H} {x : H} (h : A ≠ []) :
    (A ++ x :: B).head? = (A ++ B).head? := by
  cases A with
  | nil => exact absurd rfl h
  | cons a A => rfl

theorem ne_nil_of_getLast? {A : List H} {a : H} (h : A.getLast? = some a) : A ≠ [] := by
  rintro rfl
  simp at h

open Classical in
/-- `unlink` of an indexed record: see `UnlinkPost`. -/
theorem unlink_spec (hl : PoolProofs.Laws pl inv model issued) (lw : PoolProofs.Lawful ar am)
    (ix : host.index.Index H X) (p : P) (hp : inv p) (hI : Inv lw model ix p) {id : H}
    {r : host.rows.Row C H} (hr : model p id = some r) (hi : r.indexed = true) :
    ∃ ix' p', host.index.Index.unlink cp ar am pl ix p id = ok (ix', p') ∧ inv p' ∧
      UnlinkPost lw model ix p id r ix' p' := by
  obtain ⟨s, hH⟩ := hI
  obtain ⟨b, bk, hkb, hbv, hbk, hbkk, -⟩ := key_slot (cp := cp) lw hH r.key
  have hmem : id ∈ s.keys (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key) :=
    (hH.keysMem _ id).mpr ⟨r, hr, hi, rfl⟩
  obtain ⟨A, Bk, hk⟩ := List.append_of_mem hmem
  have hL := hH.keysLinked (kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key)
  rw [hk] at hL
  obtain ⟨l, hl0, hlp, hln⟩ := Linked.split hL
  simp only [chainOf, hr, Option.map_some, Option.some.injEq] at hl0
  subst hl0
  have hlp' : r.chain.prev = A.getLast? := by
    rw [hlp]
    cases A.getLast? <;> rfl
  have hndk : (A ++ id :: Bk).Nodup := hk ▸ hH.keysNodup _
  have hidB : id ∉ Bk := (List.nodup_cons.mp (List.nodup_append.mp hndk).2.1).1
  have hliveL : ∀ a ∈ A ++ id :: Bk, ∃ u, model p a = some u := by
    intro a ha
    obtain ⟨x, hx⟩ := Linked.mem hL a ha
    simp only [chainOf] at hx
    cases hpa : model p a with
    | none => rw [hpa] at hx; cases hx
    | some u => exact ⟨u, rfl⟩
  have hAid : ∀ a ∈ A, a ≠ id := fun a ha => (List.nodup_append.mp hndk).2.2 a ha id (by simp)
  have hBid : ∀ a ∈ Bk, a ≠ id := fun a ha e => hidB (e ▸ ha)
  have hAB : ∀ a, A.getLast? = some a → Bk.head? ≠ some a := by
    intro a ha hb
    exact (List.nodup_append.mp hndk).2.2 a (mem_of_getLast? ha) a
      (List.mem_cons_of_mem _ (mem_of_head? hb)) rfl
  have hon_pair : ∀ q, r.key = .Pair q → r.on_path = true := by
    intro q hq
    rw [hH.onPath id r hr, hi, hq]
    rfl
  have hon_listen : ∀ l, r.key = .Listen l → r.on_path = false := by
    intro l hq
    rw [hH.onPath id r hr, hi, hq]
    rfl
  obtain ⟨back0, hg0, hb0⟩ := gm_some hl hp hr
  obtain ⟨hi0, hm0⟩ := hb0 { r with
    indexed := false, chain := ⟨none, none⟩, on_path := false, path := ⟨none, none⟩ }
  have key_part : ∃ ix1 p2, inv p2 ∧ ix1.k0 = ix.k0 ∧ ix1.k1 = ix.k1 ∧
      (lw.view ix1.buckets).val =
        (lw.view ix.buckets).val.set b.val { bk with keys := (A ++ Bk).head? } ∧
      (∀ h, model p2 h = if h = id then some { r with
          indexed := false, chain := ⟨none, none⟩, on_path := false, path := ⟨none, none⟩ }
        else if A.getLast? = some h then
          (model p h).map (fun x => { x with chain := { x.chain with next := Bk.head? } })
        else if Bk.head? = some h then
          (model p h).map (fun x => { x with chain := { x.chain with prev := A.getLast? } })
        else model p h) ∧
      (∀ q, r.key = .Pair q → host.index.Index.unlink cp ar am pl ix p id =
        host.index.Index.unlink_path cp ar am pl ix1 p2 q r.path) ∧
      (∀ l, r.key = .Listen l → host.index.Index.unlink cp ar am pl ix p id = ok (ix1, p2)) := by
    cases hA : A.getLast? with
    | none =>
      have hA0 : A = [] := List.getLast?_eq_none_iff.mp hA
      subst hA0
      cases hB : Bk.head? with
      | none =>
        obtain ⟨ix1, hs, hk0, hk1, hv⟩ := set_head_spec (cp := cp) lw ix b .Keys none hbk
        refine ⟨ix1, _, hi0, hk0, hk1, by rw [hv]; simp [setCh, hB], fun h => ?_,
          fun q hq => ?_, fun l hq => ?_⟩
        · rw [hm0]
          by_cases e : h = id <;> simp [upd, e]
        · unfold host.index.Index.unlink
          simp [hg0, hi, hlp', hln, hB, hkb, hs, host.rows.Links.unlinked]
          simp [hq, hon_pair q hq]
        · unfold host.index.Index.unlink
          simp [hg0, hi, hlp', hln, hB, hkb, hs, host.rows.Links.unlinked]
          simp [hon_listen l hq]
      | some c =>
        obtain ⟨ix1, hs, hk0, hk1, hv⟩ := set_head_spec (cp := cp) lw ix b .Keys (some c) hbk
        have hcm : c ∈ Bk := mem_of_head? hB
        have hcne := hBid c hcm
        obtain ⟨w, hw⟩ := hliveL c (by simp [hcm])
        have hw1 : model (back0 (some { r with
            indexed := false, chain := ⟨none, none⟩, on_path := false,
            path := ⟨none, none⟩ })) c = some w := by
          rw [hm0]
          simp [upd, hcne, hw]
        obtain ⟨back1, hg1, hb1⟩ := gm_some hl hi0 hw1
        obtain ⟨hi1, hm1⟩ := hb1 { w with chain := { w.chain with prev := none } }
        refine ⟨ix1, _, hi1, hk0, hk1, by rw [hv]; simp [setCh, hB], fun h => ?_,
          fun q hq => ?_, fun l hq => ?_⟩
        · rw [hm1, hm0]
          by_cases e1 : h = c
          · subst e1
            simp [upd, hcne, hw]
          · by_cases e2 : h = id
            · subst e2
              simp [upd, e1]
            · simp [upd, e1, e2, Ne.symm e1]
        · unfold host.index.Index.unlink
          simp [hg0, hi, hlp', hln, hB, hkb, hs, host.rows.Links.unlinked, hg1]
          simp [hq, hon_pair q hq]
        · unfold host.index.Index.unlink
          simp [hg0, hi, hlp', hln, hB, hkb, hs, host.rows.Links.unlinked, hg1]
          simp [hon_listen l hq]
    | some a =>
      have hAne := ne_nil_of_getLast? hA
      have hbkk' : bk.keys = (A ++ Bk).head? := by
        rw [hbkk, hk, head_append_cons hAne]
      have hsame : (lw.view ix.buckets).val.set b.val { bk with keys := (A ++ Bk).head? } =
          (lw.view ix.buckets).val := by
        rw [← hbkk']
        exact PoolProofs.set_same hbk
      have ham : a ∈ A := mem_of_getLast? hA
      have hane := hAid a ham
      obtain ⟨u, hu⟩ := hliveL a (by simp [ham])
      have hu1 : model (back0 (some { r with
          indexed := false, chain := ⟨none, none⟩, on_path := false,
          path := ⟨none, none⟩ })) a = some u := by
        rw [hm0]
        simp [upd, hane, hu]
      obtain ⟨back1, hg1, hb1⟩ := gm_some hl hi0 hu1
      obtain ⟨hi1, hm1⟩ := hb1 { u with chain := { u.chain with next := Bk.head? } }
      cases hB : Bk.head? with
      | none =>
        refine ⟨ix, _, hi1, rfl, rfl, hsame.symm, fun h => ?_, fun q hq => ?_, fun l hq => ?_⟩
        · rw [hm1, hm0]
          by_cases e1 : h = a
          · subst e1
            simp [upd, hane, hu, hB]
          · by_cases e2 : h = id
            · subst e2
              simp [upd, e1]
            · simp [upd, e1, e2, Ne.symm e1]
        · unfold host.index.Index.unlink
          simp [hg0, hi, hlp', hA, hln, hB, host.rows.Links.unlinked, hg1]
          simp [hq, hon_pair q hq]
        · unfold host.index.Index.unlink
          simp [hg0, hi, hlp', hA, hln, hB, host.rows.Links.unlinked, hg1]
          simp [hon_listen l hq]
      | some c =>
        have hcm : c ∈ Bk := mem_of_head? hB
        have hcne := hBid c hcm
        have hca : c ≠ a := fun e => hAB a hA (by rw [hB, e])
        obtain ⟨w, hw⟩ := hliveL c (by simp [hcm])
        simp only [hB] at hi1 hm1
        have hw1 : model (back1 (some { u with chain := { u.chain with next := some c } })) c =
            some w := by
          rw [hm1, hm0]
          simp [upd, hcne, hca, hw]
        obtain ⟨back2, hg2, hb2⟩ := gm_some hl hi1 hw1
        obtain ⟨hi2, hm2⟩ := hb2 { w with chain := { w.chain with prev := some a } }
        refine ⟨ix, _, hi2, rfl, rfl, hsame.symm, fun h => ?_, fun q hq => ?_, fun l hq => ?_⟩
        · rw [hm2, hm1, hm0]
          by_cases e1 : h = c
          · subst e1
            simp [upd, hcne, Ne.symm hca, hw]
          · by_cases e3 : h = a
            · subst e3
              simp [upd, e1, hane, hu]
            · by_cases e2 : h = id
              · subst e2
                simp [upd, e1, e3]
              · simp [upd, e1, e2, e3, Ne.symm e1, Ne.symm e3]
        · unfold host.index.Index.unlink
          simp [hg0, hi, hlp', hA, hln, hB, host.rows.Links.unlinked, hg1, hg2]
          simp [hq, hon_pair q hq]
        · unfold host.index.Index.unlink
          simp [hg0, hi, hlp', hA, hln, hB, host.rows.Links.unlinked, hg1, hg2]
          simp [hon_listen l hq]
  obtain ⟨ix1, p2, hi2, hk01, hk11, hv1, hm2, hunP, hunL⟩ := key_part
  have hlen1 : (lw.view ix1.buckets).val.length = (lw.view ix.buckets).val.length := by
    rw [hv1, List.length_set]
  have hn1 : Slice.len (lw.view ix1.buckets) = Slice.len (lw.view ix.buckets) := len_eq hlen1
  have hm2id : model p2 id = some { r with
      indexed := false, chain := ⟨none, none⟩, on_path := false, path := ⟨none, none⟩ } := by
    rw [hm2]
    simp
  have hm2o : ∀ h, h ≠ id → model p2 h =
      (model p h).map (detach A.getLast? Bk.head? none none h) := by
    intro h hne
    rw [hm2, ite_f hne]
    by_cases e1 : A.getLast? = some h
    · rw [ite_t e1]
      cases model p h <;> simp [detach, e1]
    · rw [ite_f e1]
      by_cases e2 : Bk.head? = some h
      · rw [ite_t e2]
        cases model p h <;> simp [detach, e1, e2]
      · rw [ite_f e2]
        cases model p h <;> simp [detach, e1, e2]
  rw [hbv] at hbk hv1
  cases hkey : r.key with
  | Listen l =>
    have hpt : ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = none := by
      rw [hkey]; rfl
    refine ⟨ix1, p2, hunL l hkey, hi2, ?_⟩
    apply unlink_finish lw hH hr (Ap := []) (Bp := []) hk (by rw [hpt]; simp)
      (fun _ => ⟨rfl, rfl⟩) hk01 hk11 hlen1 hm2id
    · intro h hne
      rw [hm2o h hne]
      rfl
    · intro c
      rw [hv1]
      exact (buckets_one hbk c).1
    · intro c
      rw [hv1, hpt]
      exact (buckets_one hbk c).2
  | Pair q =>
    have hpt : ptOf ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key =
        some (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) q.«local».address
          q.remote.address) := by
      rw [hkey]; rfl
    have hmemp : id ∈ s.paths (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets))
        q.«local».address q.remote.address) := (hH.pathsMem _ id).mpr ⟨r, hr, hi, hpt⟩
    obtain ⟨Ap, Bp, hkp⟩ := List.append_of_mem hmemp
    have hLp := hH.pathsLinked (pbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets))
      q.«local».address q.remote.address)
    rw [hkp] at hLp
    obtain ⟨lp, hlp0, hlpp, hlpn⟩ := Linked.split hLp
    simp only [pathOf, hr, Option.map_some, Option.some.injEq] at hlp0
    subst hlp0
    have hlpp' : r.path.prev = Ap.getLast? := by
      rw [hlpp]
      cases Ap.getLast? <;> rfl
    have hndp : (Ap ++ id :: Bp).Nodup := hkp ▸ hH.pathsNodup _
    have hidBp : id ∉ Bp := (List.nodup_cons.mp (List.nodup_append.mp hndp).2.1).1
    have hlivep : ∀ a ∈ Ap ++ id :: Bp, ∃ u, model p a = some u := by
      intro a ha
      obtain ⟨x, hx⟩ := Linked.mem hLp a ha
      simp only [pathOf] at hx
      cases hpa : model p a with
      | none => rw [hpa] at hx; cases hx
      | some u => exact ⟨u, rfl⟩
    have hApid : ∀ a ∈ Ap, a ≠ id := fun a ha =>
      (List.nodup_append.mp hndp).2.2 a ha id (by simp)
    have hBpid : ∀ a ∈ Bp, a ≠ id := fun a ha e => hidBp (e ▸ ha)
    have hlive2 : ∀ a ∈ Ap ++ id :: Bp, a ≠ id → ∃ u, model p2 a = some u := by
      intro a ha hne
      obtain ⟨u, hu⟩ := hlivep a ha
      exact ⟨_, by rw [hm2o a hne, hu]; rfl⟩
    obtain ⟨cb, bk2, hPB, hcv, hbk2, -, hbk2p⟩ :=
      path_slot lw hH q.«local».address q.remote.address
    have hcbl : cb.val < (lw.view ix.buckets).val.length := lt_of_getElem? hbk2
    obtain ⟨bk', hbk'⟩ : ∃ bk', (lw.view ix1.buckets).val[cb.val]? = some bk' :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlen1]; exact hcbl)⟩
    have hbk'0 := hbk'
    rw [hv1] at hbk'0
    have hbk'p : bk'.paths = bk2.paths := by
      have h1 := hbk'0
      rw [List.getElem?_set] at h1
      by_cases e : kbN ix.k0 ix.k1 (Slice.len (lw.view ix.buckets)) r.key = cb.val
      · rw [ite_t e, ite_t (by rw [e]; exact hcbl)] at h1
        have h2 := hbk
        rw [e, hbk2] at h2
        cases h2
        cases h1
        rfl
      · rw [ite_f e, hbk2] at h1
        cases h1
        rfl
    have hPB1 : PB ix1.k0 ix1.k1 (Slice.len (lw.view ix1.buckets)) q.«local».address
        q.remote.address = ok cb := by
      rw [hk01, hk11, hn1]
      exact hPB
    obtain ⟨ix', p', hup, hi', hk0', hk1', hv', hm'⟩ :=
      unlink_path_spec (cp := cp) hl lw ix1 p2 hi2 q r.path hPB1 hbk' (Ap ++ Bp).head?
        (fun h0 => by
          rw [hlpp'] at h0
          rw [List.getLast?_eq_none_iff.mp h0, hlpn]
          rfl)
        (fun a ha => by
          rw [hlpp'] at ha
          rw [hbk'p, hbk2p, hkp, head_append_cons (ne_nil_of_getLast? ha)])
        (fun a ha => by
          rw [hlpp'] at ha
          have ham := mem_of_getLast? ha
          exact hlive2 a (by simp [ham]) (hApid a ham))
        (fun c hc => by
          rw [hlpn] at hc
          have hcm := mem_of_head? hc
          exact hlive2 c (by simp [hcm]) (hBpid c hcm))
        (fun a ha hc => by
          rw [hlpp'] at ha
          rw [hlpn] at hc
          exact (List.nodup_append.mp hndp).2.2 a (mem_of_getLast? ha) a
            (List.mem_cons_of_mem _ (mem_of_head? hc)) rfl)
    refine ⟨ix', p', by rw [hunP q hkey, hup], hi', ?_⟩
    apply unlink_finish lw hH hr hk
      (fun c hc => by rw [hpt] at hc; cases hc; exact hkp)
      (fun h0 => by rw [hpt] at h0; cases h0)
      (by rw [hk0', hk01]) (by rw [hk1', hk11]) (by rw [hv', List.length_set, hlen1])
    · rw [hm', hlpp', hlpn]
      have h1 : Ap.getLast? ≠ some id := fun e => hApid id (mem_of_getLast? e) rfl
      have h2 : Bp.head? ≠ some id := fun e => hidBp (mem_of_head? e)
      rw [ite_f h1, ite_f h2, hm2id]
    · intro h hne
      rw [hm', hlpp', hlpn]
      by_cases e1 : Ap.getLast? = some h
      · rw [ite_t e1, hm2o h hne]
        cases model p h <;> simp [detach, e1]
      · rw [ite_f e1]
        by_cases e2 : Bp.head? = some h
        · rw [ite_t e2, hm2o h hne]
          cases model p h <;> simp [detach, e1, e2]
        · rw [ite_f e2, hm2o h hne]
          cases model p h <;> simp [detach, e1, e2]
    · intro c
      rw [hv', hv1]
      exact (buckets_two hbk hcbl hbk'0 c).1
    · intro c
      rw [hv', hv1, hpt]
      rw [(buckets_two hbk hcbl hbk'0 c).2, ← hcv]
      simp only [Option.some.injEq]

/-- `unlink` of a record that is not live, or not indexed, changes nothing. -/
theorem unlink_noop (hl : PoolProofs.Laws pl inv model issued) (ix : host.index.Index H X)
    (p : P) (hp : inv p) (id : H) (hn : ∀ r, model p id = some r → r.indexed = false) :
    ∃ p', host.index.Index.unlink cp ar am pl ix p id = ok (ix, p') ∧ inv p' ∧
      model p' = model p := by
  cases hr : model p id with
  | none =>
    obtain ⟨back, hg, hb⟩ := hl.get_mut p id hp
    obtain ⟨hi, -, hm⟩ := hb none
    simp only [hr] at hm
    refine ⟨back none, ?_, hi, funext hm⟩
    unfold host.index.Index.unlink
    simp [hg, hr]
  | some r =>
    obtain ⟨back, hg, hb⟩ := gm_some hl hp hr
    obtain ⟨hi, hm⟩ := hb r
    refine ⟨back (some r), ?_, hi, ?_⟩
    · unfold host.index.Index.unlink
      simp [hg, hn r hr]
    · rw [hm]
      funext h
      by_cases e : h = id
      · subst e
        simp [upd, hr]
      · simp [upd, e]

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
    (pl : pool.Pool P (host.rows.Row C H) H) (p : P) (lo re : net.header.Address) :
    Option H → List H → Prop
  | done : Walk cp ar am pl p lo re none []
  | step {h : H} {rest : List H} {a o : Option H} :
      host.index.Index.path_after cp ar am pl p h = ok a →
      host.index.Index.on_path_from cp ar am pl p lo re a = ok o →
      Walk cp ar am pl p lo re o rest → Walk cp ar am pl p lo re (some h) (h :: rest)

/-- The path of a record. -/
def pathOfRow (rows : H → Option (host.rows.Row C H)) (h : H) :
    Option (net.header.Address × net.header.Address) :=
  ((rows h).map (·.key)).bind pathOfKey

theorem on_path_from_loop_spec (hl : PoolProofs.Laws pl inv model issued) {p : P}
    (hp : inv p) (lo re : net.header.Address) :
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
    (lo re : net.header.Address) :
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
