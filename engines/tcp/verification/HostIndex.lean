import FictionetEngineTcp.Groups.host_Tcp_indexed_on
import FictionetEngineTcp.Groups.host_index_Index_link_path
import FictionetEngineTcp.Groups.host_index_Index_unlink_path
import FictionetEngineTcp.Groups.host_index_Index_new
import FictionetEngineTcp.Groups.host_index_Index_path_head
import FictionetEngineTcp.Groups.host_index_Index_on_path_from_loop
import FictionetEngineTcp.Groups.host_index_Index_path_after
import FictionetEngineTcp.Groups.host_Tcp_listener_for_loop
import Pool
import Endpoints
import Table

/-! # The TCP host's index: its invariant

The host (`engines/tcp/src/host`) keeps every record, LISTEN records
included, in the caller's pool, and finds them through `host.index.Index`:
a keyed SipHash over the caller's buckets, each bucket heading two doubly
linked chains threaded through the records, `Row::chain` for the record's
`Key` and `Row::path` for connections by their path.

This file states what the index holds and the facts about chains that the
proofs in `HostIndexProofs` use.

* Keys are compared as the Rust compares them: `Socket::same`,
  `SocketPair::same`, `Listening::same` and `is_pair`, `is_listening`,
  `is_on` are equality (`pair_same_spec`, ...).
* The bucket of a key (`KB`) and of a path (`PB`) always exists and is below
  the number of buckets, for any secret keys (`KB_spec`, `PB_spec`): the
  hash returns for every input.
* `Linked f prev L`: the list `L` is a doubly linked chain under the links
  `f` reads from each record, its first record pointing back to `prev`.
* `Holds k0 k1 n B rows s`: the invariant. The chains of the `n` buckets `B`
  are the lists `s.keys b` and `s.paths b`, each well formed, doubly linked
  and without repeats; a record is in the key chain of bucket `b` exactly
  when it is indexed and its key hashes to `b`, and in the path chain of `b`
  exactly when it is an indexed connection whose path hashes to `b`;
  `on_path` is set exactly on indexed connections; and no two indexed
  records have the same `Pair` key.
* `Linked.push` and `Linked.remove`: what `link` and `unlink` do to one chain.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

open TableProofs (ok_of_spec)

/-! ## Keys compared as the Rust compares them -/

deriving instance DecidableEq for host.rows.Socket
deriving instance DecidableEq for host.rows.SocketPair
deriving instance DecidableEq for host.rows.Listening
deriving instance DecidableEq for host.rows.Key

theorem socket_same_spec (a b : host.rows.Socket) :
    host.rows.Socket.same a b = ok (decide (a = b)) := by
  obtain ⟨aa, ap⟩ := a
  obtain ⟨ba, bp⟩ := b
  simp only [host.rows.Socket.same, EndpointsProofs.same_spec, bind_ok, ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, host.rows.Socket.mk.injEq]
  tauto

theorem pair_same_spec (a b : host.rows.SocketPair) :
    host.rows.SocketPair.same a b = ok (decide (a = b)) := by
  obtain ⟨al, ar⟩ := a
  obtain ⟨bl, br⟩ := b
  simp only [host.rows.SocketPair.same, socket_same_spec, bind_ok, ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, host.rows.SocketPair.mk.injEq]

theorem same_address_spec (a b : Option fictionet_core.addresses.Address) :
    host.rows.same_address a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [host.rows.same_address, EndpointsProofs.same_spec]

theorem same_socket_spec (a b : Option host.rows.Socket) :
    host.rows.same_socket a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [host.rows.same_socket, socket_same_spec]

theorem listening_same_spec (a b : host.rows.Listening) :
    host.rows.Listening.same a b = ok (decide (a = b)) := by
  obtain ⟨aa, ap, ar⟩ := a
  obtain ⟨ba, bp, br⟩ := b
  simp only [host.rows.Listening.same, same_address_spec, same_socket_spec, bind_ok, ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, host.rows.Listening.mk.injEq]
  tauto

theorem is_pair_spec (key : host.rows.Key) (pair : host.rows.SocketPair) :
    host.index.is_pair key pair = ok (decide (key = .Pair pair)) := by
  cases key <;> simp [host.index.is_pair, pair_same_spec]

theorem is_listening_spec (key : host.rows.Key) (l : host.rows.Listening) :
    host.index.is_listening key l = ok (decide (key = .Listen l)) := by
  cases key <;> simp [host.index.is_listening, listening_same_spec]

/-- The path of a key: its two addresses, for a connection. -/
def pathOfKey : host.rows.Key → Option (fictionet_core.addresses.Address × fictionet_core.addresses.Address)
  | .Pair q => some (q.«local».address, q.remote.address)
  | .Listen _ => none

theorem is_on_spec (key : host.rows.Key) (lo re : fictionet_core.addresses.Address) :
    host.index.is_on key lo re = ok (decide (pathOfKey key = some (lo, re))) := by
  cases key with
  | Pair q =>
    simp only [host.index.is_on, pathOfKey, EndpointsProofs.same_spec, bind_ok, ok.injEq]
    rw [Bool.eq_iff_iff]
    simp
  | Listen l => simp [host.index.is_on, pathOfKey]

/-! ## The hash returns, and its bucket is in range -/

@[step]
theorem round_spec (v : Array U64 4#usize) : host.index.round v ⦃ _ => True ⦄ := by
  unfold host.index.round
  simp only [lift]
  step*

@[step]
theorem sip_loop_spec (message : Array U64 5#usize) (v : Array U64 4#usize) (word : Usize) :
    host.index.sip_loop message v word ⦃ _ => True ⦄ := by
  suffices h : ∀ (k : Nat) (v : Array U64 4#usize) (word : Usize), 5 - word.val = k →
      host.index.sip_loop message v word ⦃ _ => True ⦄ from h _ v word rfl
  intro k
  induction k with
  | zero =>
    intro v word hk
    unfold host.index.sip_loop
    have hw : ¬ (word < 5#usize) := by scalar_tac
    simp [hw]
  | succ k ih =>
    intro v word hk
    unfold host.index.sip_loop
    have hw : word < 5#usize := by scalar_tac
    simp only [hw, ↓reduceIte, lift]
    step*

@[step]
theorem sip_spec (k0 k1 : U64) (message : Array U64 5#usize) :
    host.index.sip k0 k1 message ⦃ _ => True ⦄ := by
  unfold host.index.sip
  simp only [lift]
  step*

@[step]
theorem words_spec (a : fictionet_core.addresses.Address) : host.index.words a ⦃ _ => True ⦄ := by
  cases a <;> simp only [host.index.words, lift, bind_ok] <;> step*

@[step]
theorem pair_words_spec (p : host.rows.SocketPair) : host.index.pair_words p ⦃ _ => True ⦄ := by
  unfold host.index.pair_words
  simp only [lift]
  step*

@[step]
theorem listening_words_spec (l : host.rows.Listening) :
    host.index.listening_words l ⦃ _ => True ⦄ := by
  obtain ⟨addr, port, remote⟩ := l
  cases addr with
  | none =>
    cases remote with
    | none => simp only [host.index.listening_words, lift, bind_ok]; step*
    | some s =>
      obtain ⟨⟨h, l, f⟩, hw, -⟩ := ok_of_spec (words_spec s.address)
      simp only [host.index.listening_words, lift, bind_ok, hw]
      step*
  | some a =>
    obtain ⟨⟨h, l, f⟩, hw, -⟩ := ok_of_spec (words_spec a)
    cases remote with
    | none => simp only [host.index.listening_words, lift, bind_ok, hw]; step*
    | some s =>
      obtain ⟨⟨h', l', f'⟩, hw', -⟩ := ok_of_spec (words_spec s.address)
      simp only [host.index.listening_words, lift, bind_ok, hw, hw']
      step*

@[step]
theorem path_words_spec (lo re : fictionet_core.addresses.Address) :
    host.index.path_words lo re ⦃ _ => True ⦄ := by
  unfold host.index.path_words
  simp only [lift]
  step*

/-- `Index::bucket`: the bucket a hash falls in among `n` buckets. -/
def slotOf (hash : U64) (n : Usize) : Result Usize := do
  let i ← lift (UScalar.cast .Usize hash)
  let m ← n - 1#usize
  ok (i &&& m)

theorem slotOf_spec (hash : U64) (n : Usize) (hn : 0 < n.val) :
    ∃ b, slotOf hash n = ok b ∧ b.val < n.val := by
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (show (n - 1#usize) ⦃ m => m.val = n.val - 1 ⦄ by
    step*)
  refine ⟨UScalar.cast .Usize hash &&& m, by simp only [slotOf, lift, bind_ok, hm], ?_⟩
  rw [UScalar.val_and, hmv]
  have := Nat.and_le_right (n := (UScalar.cast .Usize hash).val) (m := n.val - 1)
  omega

/-- The words a key is hashed from. -/
def keyWords : host.rows.Key → Result (Array U64 5#usize)
  | .Pair p => host.index.pair_words p
  | .Listen l => host.index.listening_words l

/-- `Index::key_bucket` over `n` buckets under the keys `k0`, `k1`. -/
def KB (k0 k1 : U64) (n : Usize) (key : host.rows.Key) : Result Usize := do
  let m ← keyWords key
  let h ← host.index.sip k0 k1 m
  slotOf h n

/-- `Index::path_bucket` over `n` buckets under the keys `k0`, `k1`. -/
def PB (k0 k1 : U64) (n : Usize) (lo re : fictionet_core.addresses.Address) : Result Usize := do
  let m ← host.index.path_words lo re
  let h ← host.index.sip k0 k1 m
  slotOf h n

theorem KB_spec (k0 k1 : U64) (n : Usize) (key : host.rows.Key) (hn : 0 < n.val) :
    ∃ b, KB k0 k1 n key = ok b ∧ b.val < n.val := by
  obtain ⟨m, hm, -⟩ := ok_of_spec (show keyWords key ⦃ _ => True ⦄ by
    cases key <;> simp only [keyWords] <;> step*)
  obtain ⟨h, hh, -⟩ := ok_of_spec (sip_spec k0 k1 m)
  obtain ⟨b, hb, hlt⟩ := slotOf_spec h n hn
  exact ⟨b, by simp only [KB, hm, hh, bind_ok, hb], hlt⟩

theorem PB_spec (k0 k1 : U64) (n : Usize) (lo re : fictionet_core.addresses.Address) (hn : 0 < n.val) :
    ∃ b, PB k0 k1 n lo re = ok b ∧ b.val < n.val := by
  obtain ⟨m, hm, -⟩ := ok_of_spec (path_words_spec lo re)
  obtain ⟨h, hh, -⟩ := ok_of_spec (sip_spec k0 k1 m)
  obtain ⟨b, hb, hlt⟩ := slotOf_spec h n hn
  exact ⟨b, by simp only [PB, hm, hh, bind_ok, hb], hlt⟩

open Classical in
/-- The bucket of a key, as a number. -/
noncomputable def kbN (k0 k1 : U64) (n : Usize) (key : host.rows.Key) : Nat :=
  if h : ∃ b, KB k0 k1 n key = ok b then (Classical.choose h).val else 0

open Classical in
/-- The bucket of a path, as a number. -/
noncomputable def pbN (k0 k1 : U64) (n : Usize) (lo re : fictionet_core.addresses.Address) : Nat :=
  if h : ∃ b, PB k0 k1 n lo re = ok b then (Classical.choose h).val else 0

theorem KB_kbN {k0 k1 : U64} {n : Usize} {key : host.rows.Key} (hn : 0 < n.val) :
    ∃ b, KB k0 k1 n key = ok b ∧ b.val = kbN k0 k1 n key ∧ b.val < n.val := by
  obtain ⟨b, hb, hlt⟩ := KB_spec k0 k1 n key hn
  have he : ∃ b, KB k0 k1 n key = ok b := ⟨b, hb⟩
  have hc := Classical.choose_spec he
  have hc' : b = Classical.choose he := by
    have h2 : (ok b : Result Usize) = ok (Classical.choose he) := hb.symm.trans hc
    simpa using h2
  refine ⟨b, hb, ?_, hlt⟩
  unfold kbN
  split
  · exact congrArg UScalar.val hc'
  · exact absurd he ‹_›

theorem PB_pbN {k0 k1 : U64} {n : Usize} {lo re : fictionet_core.addresses.Address} (hn : 0 < n.val) :
    ∃ b, PB k0 k1 n lo re = ok b ∧ b.val = pbN k0 k1 n lo re ∧ b.val < n.val := by
  obtain ⟨b, hb, hlt⟩ := PB_spec k0 k1 n lo re hn
  have he : ∃ b, PB k0 k1 n lo re = ok b := ⟨b, hb⟩
  have hc := Classical.choose_spec he
  have hc' : b = Classical.choose he := by
    have h2 : (ok b : Result Usize) = ok (Classical.choose he) := hb.symm.trans hc
    simpa using h2
  refine ⟨b, hb, ?_, hlt⟩
  unfold pbN
  split
  · exact congrArg UScalar.val hc'
  · exact absurd he ‹_›

theorem kbN_lt {k0 k1 : U64} {n : Usize} (key : host.rows.Key) (hn : 0 < n.val) :
    kbN k0 k1 n key < n.val := by
  obtain ⟨b, -, hb, hlt⟩ := KB_kbN (k0 := k0) (k1 := k1) (key := key) hn
  omega

theorem pbN_lt {k0 k1 : U64} {n : Usize} (lo re : fictionet_core.addresses.Address) (hn : 0 < n.val) :
    pbN k0 k1 n lo re < n.val := by
  obtain ⟨b, -, hb, hlt⟩ := PB_pbN (k0 := k0) (k1 := k1) (lo := lo) (re := re) hn
  omega

/-! ## Chains -/

section Chains

variable {H : Type}

/-- `L` is a doubly linked chain under the links `f` reads from each record:
each record of `L` is there, points back to the one before it (`prev` for
the first) and on to the one after it (none for the last). -/
def Linked (f : H → Option (host.rows.Links H)) : Option H → List H → Prop
  | _, [] => True
  | prev, x :: rest => ∃ l, f x = some l ∧ l.prev = prev ∧ l.next = rest.head? ∧
      Linked f (some x) rest

theorem Linked.frame {f g : H → Option (host.rows.Links H)} :
    ∀ {L : List H} {prev : Option H}, Linked f prev L → (∀ x ∈ L, g x = f x) →
      Linked g prev L
  | [], _, _, _ => trivial
  | x :: rest, _, ⟨l, hf, hp, hn, hr⟩, hg =>
    ⟨l, by rw [hg x (by simp), hf], hp, hn,
      Linked.frame hr (fun y hy => hg y (List.mem_cons_of_mem _ hy))⟩

theorem Linked.mem {f : H → Option (host.rows.Links H)} :
    ∀ {L : List H} {prev : Option H}, Linked f prev L → ∀ x ∈ L, ∃ l, f x = some l
  | [], _, _, x, hx => by simp at hx
  | y :: rest, _, ⟨l, hf, _, _, hr⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨l, hf⟩
    · exact Linked.mem hr x hx

theorem mem_of_getLast? : ∀ {A : List H} {a : H}, A.getLast? = some a → a ∈ A
  | [], _, h => by simp at h
  | [y], a, h => by simp at h; simp [h]
  | y :: z :: A, a, h => by
    rw [List.getLast?_cons_cons] at h
    exact List.mem_cons_of_mem _ (mem_of_getLast? h)

theorem mem_of_head? : ∀ {A : List H} {a : H}, A.head? = some a → a ∈ A
  | [], _, h => by simp at h
  | y :: _, a, h => by simp at h; simp [h]

theorem getLast?_cons_or (y : H) (A : List H) : (y :: A).getLast? = A.getLast?.or (some y) := by
  cases A with
  | nil => rfl
  | cons z A =>
    rw [List.getLast?_cons_cons]
    cases h : (z :: A).getLast? with
    | none => simp at h
    | some w => rfl

theorem or_some_or (o : Option H) (y : H) (p : Option H) :
    (o.or (some y)).or p = o.or (some y) := by
  cases o <;> rfl

/-- The links of a record in a chain: back to the one before, on to the one
after. -/
theorem Linked.split {f : H → Option (host.rows.Links H)} {x : H} {B : List H} :
    ∀ {A : List H} {prev : Option H}, Linked f prev (A ++ x :: B) →
      ∃ l, f x = some l ∧ l.prev = A.getLast?.or prev ∧ l.next = B.head?
  | [], prev, ⟨l, hf, hp, hn, _⟩ => ⟨l, hf, by simp [hp], hn⟩
  | y :: A, prev, ⟨_, _, _, _, hr⟩ => by
    obtain ⟨l, hf, hp, hn⟩ := Linked.split hr
    refine ⟨l, hf, ?_, hn⟩
    rw [hp, getLast?_cons_or, or_some_or]

/-- What `link` does to a chain: the record `id`, in no chain, goes first,
and the old first record points back to it. -/
theorem Linked.push {f g : H → Option (host.rows.Links H)} {L : List H} {id : H}
    (hL : Linked f none L) (hnd : L.Nodup)
    (hid : g id = some ⟨none, L.head?⟩)
    (hhead : ∀ y, L.head? = some y → g y = (f y).map (fun l => { l with prev := some id }))
    (hrest : ∀ x ∈ L, L.head? ≠ some x → g x = f x) :
    Linked g none (id :: L) := by
  refine ⟨_, hid, rfl, rfl, ?_⟩
  cases L with
  | nil => trivial
  | cons y t =>
    obtain ⟨l, hf, _, hn, ht⟩ := hL
    have hy := hhead y rfl
    rw [hf] at hy
    refine ⟨_, hy, rfl, hn, Linked.frame ht (fun x hx => hrest x (List.mem_cons_of_mem _ hx) ?_)⟩
    intro e
    simp only [List.head?_cons, Option.some.injEq] at e
    subst e
    exact (List.nodup_cons.mp hnd).1 hx

/-- What `unlink` does to a chain: the record `x` goes, the one before it
points on to the one after it, and that one back to the one before. -/
theorem Linked.remove {f g : H → Option (host.rows.Links H)} {x : H} {B : List H} :
    ∀ {A : List H} {prev : Option H}, Linked f prev (A ++ x :: B) → (A ++ x :: B).Nodup →
      (∀ a, A.getLast? = some a → g a = (f a).map (fun l => { l with next := B.head? })) →
      (∀ c, B.head? = some c → g c = (f c).map (fun l => { l with prev := A.getLast?.or prev })) →
      (∀ y ∈ A ++ B, A.getLast? ≠ some y → B.head? ≠ some y → g y = f y) →
      Linked g prev (A ++ B)
  | [], prev, ⟨_, _, _, _, hB⟩, hnd, _, hc, hy => by
    cases B with
    | nil => trivial
    | cons c t =>
      obtain ⟨lc, hfc, _, hnc, ht⟩ := hB
      have hg := hc c rfl
      rw [hfc] at hg
      have hnd1 : (x :: c :: t).Nodup := by simpa using hnd
      have hct : c ∉ t := (List.nodup_cons.mp (List.nodup_cons.mp hnd1).2).1
      refine ⟨_, hg, by simp, hnc, Linked.frame ht (fun z hz => hy z (by simp [hz]) (by simp) ?_)⟩
      intro e
      simp only [List.head?_cons, Option.some.injEq] at e
      exact hct (by rw [e]; exact hz)
  | y :: A, prev, ⟨ly, hfy, hpy, hny, hrest⟩, hnd, ha, hc, hy => by
    have hnd0 : (y :: (A ++ x :: B)).Nodup := by simpa using hnd
    have hnd' : (A ++ x :: B).Nodup := (List.nodup_cons.mp hnd0).2
    have hyn : y ∉ A ++ x :: B := (List.nodup_cons.mp hnd0).1
    have hlast : (y :: A).getLast? = A.getLast?.or (some y) := getLast?_cons_or y A
    have ih := Linked.remove (A := A) (prev := some y) hrest hnd'
      (fun a h => ha a (by simp [hlast, h]))
      (fun c h => by rw [hc c h, hlast, or_some_or])
      (fun z hz h1 h2 => by
        apply hy z (List.mem_cons_of_mem _ hz) _ h2
        rw [hlast]
        cases hA : A.getLast? with
        | none =>
          intro e
          simp only [Option.or, Option.some.injEq] at e
          subst e
          have hA' : A = [] := List.getLast?_eq_none_iff.mp hA
          subst hA'
          exact hyn (by simp at hz; simp [hz])
        | some w => rw [hA] at h1; exact h1)
    cases A with
    | nil =>
      have hg := ha y rfl
      rw [hfy] at hg
      exact ⟨_, hg, hpy, by simp, ih⟩
    | cons a A' =>
      have hgy : g y = f y := by
        apply hy y (by simp) _ _
        · rw [hlast]
          intro e
          cases hw' : (a :: A').getLast? with
          | none => simp at hw'
          | some w =>
            rw [hw'] at e
            simp only [Option.or, Option.some.injEq] at e
            subst e
            exact hyn (List.mem_append_left _ (mem_of_getLast? hw'))
        · intro e
          exact hyn (List.mem_append_right _ (List.mem_cons_of_mem _ (mem_of_head? e)))
      exact ⟨ly, hgy.trans hfy, hpy, by rw [hny]; rfl, ih⟩

end Chains

/-! ## The invariant -/

section Invariant

variable {C H : Type}

/-- A record's links in the chain of its key. -/
def chainOf (rows : H → Option (host.rows.Row C H)) (h : H) : Option (host.rows.Links H) :=
  (rows h).map (·.chain)

/-- A record's links in the chain of its path. -/
def pathOf (rows : H → Option (host.rows.Row C H)) (h : H) : Option (host.rows.Links H) :=
  (rows h).map (·.path)

/-- `h` names a record in the index under `key`. -/
def IndexedAs (rows : H → Option (host.rows.Row C H)) (h : H) (key : host.rows.Key) : Prop :=
  ∃ r, rows h = some r ∧ r.indexed = true ∧ r.key = key

/-- The bucket of a key's path, for a connection. -/
noncomputable def ptOf (k0 k1 : U64) (n : Usize) (key : host.rows.Key) : Option Nat :=
  (pathOfKey key).map (fun x => pbN k0 k1 n x.1 x.2)

/-- The chains of every bucket, as lists: `keys b` from bucket `b`'s head of
keys, `paths b` from its head of paths. -/
structure Shape (H : Type) where
  keys : Nat → List H
  paths : Nat → List H

/-- The invariant of the index over `n` buckets `B` under the keys `k0`,
`k1`, with the records `rows` (the pool's model), the chains being `s`. -/
structure Holds (k0 k1 : U64) (n : Usize) (B : List (host.index.Bucket H))
    (rows : H → Option (host.rows.Row C H)) (s : Shape H) : Prop where
  /-- There are `n` buckets, at least one. -/
  len : B.length = n.val
  pos : 0 < n.val
  /-- Each bucket heads its two chains. -/
  keysHead : ∀ b bk, B[b]? = some bk → bk.keys = (s.keys b).head?
  pathsHead : ∀ b bk, B[b]? = some bk → bk.paths = (s.paths b).head?
  /-- Each chain is doubly linked through records the pool holds. -/
  keysLinked : ∀ b, Linked (chainOf rows) none (s.keys b)
  pathsLinked : ∀ b, Linked (pathOf rows) none (s.paths b)
  /-- Each record is in a chain at most once. -/
  keysNodup : ∀ b, (s.keys b).Nodup
  pathsNodup : ∀ b, (s.paths b).Nodup
  /-- A record is in the key chain of `b` exactly when it is indexed and its
  key hashes to `b`. -/
  keysMem : ∀ b h, h ∈ s.keys b ↔ ∃ r, rows h = some r ∧ r.indexed = true ∧ kbN k0 k1 n r.key = b
  /-- A record is in the path chain of `b` exactly when it is an indexed
  connection whose path hashes to `b`. -/
  pathsMem : ∀ b h, h ∈ s.paths b ↔
    ∃ r, rows h = some r ∧ r.indexed = true ∧ ptOf k0 k1 n r.key = some b
  /-- `on_path` is set exactly on the indexed connections. -/
  onPath : ∀ h r, rows h = some r → r.on_path = (r.indexed && (pathOfKey r.key).isSome)
  /-- RFC 9293 §3.3.1: "A pair of sockets uniquely identifies each
  connection": no two indexed records have the same pair. -/
  unique : ∀ h1 h2 q, IndexedAs rows h1 (.Pair q) → IndexedAs rows h2 (.Pair q) → h1 = h2

theorem Holds.notIndexed_keys {k0 k1 n B rows s} (hH : Holds (C := C) k0 k1 n B rows s)
    {id : H} {r : host.rows.Row C H} (hr : rows id = some r) (hu : r.indexed = false) (c : Nat) :
    id ∉ s.keys c := by
  intro hm
  obtain ⟨x, hx, hi, _⟩ := (hH.keysMem c id).mp hm
  rw [hr] at hx
  cases hx
  rw [hu] at hi
  cases hi

theorem Holds.notIndexed_paths {k0 k1 n B rows s} (hH : Holds (C := C) k0 k1 n B rows s)
    {id : H} {r : host.rows.Row C H} (hr : rows id = some r) (hu : r.indexed = false) (c : Nat) :
    id ∉ s.paths c := by
  intro hm
  obtain ⟨x, hx, hi, _⟩ := (hH.pathsMem c id).mp hm
  rw [hr] at hx
  cases hx
  rw [hu] at hi
  cases hi

/-- Two key chains share no record. -/
theorem Holds.keys_bucket {k0 k1 n B rows s} (hH : Holds (C := C) k0 k1 n B rows s)
    {x : H} {c c' : Nat} (h1 : x ∈ s.keys c) (h2 : x ∈ s.keys c') : c = c' := by
  obtain ⟨r1, hx1, _, hb1⟩ := (hH.keysMem c x).mp h1
  obtain ⟨r2, hx2, _, hb2⟩ := (hH.keysMem c' x).mp h2
  rw [hx1] at hx2
  cases hx2
  rw [← hb1, ← hb2]

/-- Two path chains share no record. -/
theorem Holds.paths_bucket {k0 k1 n B rows s} (hH : Holds (C := C) k0 k1 n B rows s)
    {x : H} {c c' : Nat} (h1 : x ∈ s.paths c) (h2 : x ∈ s.paths c') : c = c' := by
  obtain ⟨r1, hx1, _, hb1⟩ := (hH.pathsMem c x).mp h1
  obtain ⟨r2, hx2, _, hb2⟩ := (hH.pathsMem c' x).mp h2
  rw [hx1] at hx2
  cases hx2
  rw [hb1] at hb2
  cases hb2
  rfl

/-! ### What `link` does -/

open Classical in
/-- A record other than the one `link` adds, after it: the old first record
of its key's chain (`kh`) and of its path's chain (`ph`) points back to `id`. -/
noncomputable def adjust (id : H) (kh ph : Option H) (h : H) (x : host.rows.Row C H) : host.rows.Row C H :=
  { x with
    chain := if kh = some h then { x.chain with prev := some id } else x.chain
    path := if ph = some h then { x.path with prev := some id } else x.path }

/-- The chains after `link` puts `id` first in bucket `kb`'s key chain and,
for a connection, first in bucket `pt`'s path chain. -/
def linkShape (s : Shape H) (id : H) (kb : Nat) (pt : Option Nat) : Shape H where
  keys c := if c = kb then id :: s.keys c else s.keys c
  paths c := if pt = some c then id :: s.paths c else s.paths c

theorem link_other {rows rows' : H → Option (host.rows.Row C H)} {id : H} {kh ph : Option H}
    (hother : ∀ h, h ≠ id → rows' h = (rows h).map (adjust id kh ph h)) {h : H} (hne : h ≠ id)
    (P : Bool → host.rows.Key → Bool → Prop) :
    (∃ x, rows' h = some x ∧ P x.indexed x.key x.on_path) ↔
      ∃ x, rows h = some x ∧ P x.indexed x.key x.on_path := by
  rw [hother h hne]
  cases rows h with
  | none => simp
  | some x => simp [adjust]

/-- `link` keeps the invariant, given that no indexed record has the pair of
the one it adds. -/
theorem Holds.link {k0 k1 : U64} {n : Usize} {B B' : List (host.index.Bucket H)}
    {rows rows' : H → Option (host.rows.Row C H)} {s : Shape H} (hH : Holds k0 k1 n B rows s)
    {id : H} {r : host.rows.Row C H} (hr : rows id = some r) (hu : r.indexed = false)
    (hq : ∀ q, r.key = .Pair q → ∀ h, ¬ IndexedAs rows h (.Pair q))
    (hid : rows' id = some { r with
      indexed := true
      chain := ⟨none, (s.keys (kbN k0 k1 n r.key)).head?⟩
      on_path := (ptOf k0 k1 n r.key).isSome
      path := match ptOf k0 k1 n r.key with
        | some c => ⟨none, (s.paths c).head?⟩
        | none => r.path })
    (hother : ∀ h, h ≠ id → rows' h = (rows h).map (adjust id (s.keys (kbN k0 k1 n r.key)).head?
      ((ptOf k0 k1 n r.key).bind (fun c => (s.paths c).head?)) h))
    (hlen : B'.length = B.length)
    (hBk : ∀ c, (B'[c]?).map (·.keys) =
      if c = kbN k0 k1 n r.key then some (some id) else (B[c]?).map (·.keys))
    (hBp : ∀ c, (B'[c]?).map (·.paths) =
      if ptOf k0 k1 n r.key = some c then some (some id) else (B[c]?).map (·.paths)) :
    Holds k0 k1 n B' rows' (linkShape s id (kbN k0 k1 n r.key) (ptOf k0 k1 n r.key)) := by
  have hidk := hH.notIndexed_keys hr hu
  have hidp := hH.notIndexed_paths hr hu
  constructor
  · rw [hlen, hH.len]
  · exact hH.pos
  · intro c bk' hc
    have h := hBk c
    rw [hc] at h
    simp only [linkShape]
    split_ifs at h ⊢ with hcb
    · simp only [Option.map_some, Option.some.injEq] at h
      rw [h]
      rfl
    · cases hB : B[c]? with
      | none => rw [hB] at h; simp at h
      | some bk =>
        rw [hB] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [h]
        exact hH.keysHead c bk hB
  · intro c bk' hc
    have h := hBp c
    rw [hc] at h
    simp only [linkShape]
    split_ifs at h ⊢ with hcb
    · simp only [Option.map_some, Option.some.injEq] at h
      rw [h]
      rfl
    · cases hB : B[c]? with
      | none => rw [hB] at h; simp at h
      | some bk =>
        rw [hB] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [h]
        exact hH.pathsHead c bk hB
  · intro c
    simp only [linkShape]
    split_ifs with hcb
    · subst hcb
      apply Linked.push (hH.keysLinked _) (hH.keysNodup _)
      · simp [chainOf, hid]
      · intro y hy
        have hyne : y ≠ id := fun e => hidk _ (e ▸ mem_of_head? hy)
        simp only [chainOf, hother y hyne]
        cases rows y <;> simp [adjust, hy]
      · intro x hx hne
        have hxne : x ≠ id := fun e => hidk _ (e ▸ hx)
        simp only [chainOf, hother x hxne]
        cases rows x <;> simp [adjust, hne]
    · apply Linked.frame (hH.keysLinked c)
      intro x hx
      have hxne : x ≠ id := fun e => hidk _ (e ▸ hx)
      have hne : (s.keys (kbN k0 k1 n r.key)).head? ≠ some x := fun e =>
        hcb (hH.keys_bucket hx (mem_of_head? e))
      simp only [chainOf, hother x hxne]
      cases rows x <;> simp [adjust, hne]
  · intro c
    simp only [linkShape]
    split_ifs with hcp
    · apply Linked.push (hH.pathsLinked _) (hH.pathsNodup _)
      · simp [pathOf, hid, hcp]
      · intro y hy
        have hyne : y ≠ id := fun e => hidp _ (e ▸ mem_of_head? hy)
        simp only [pathOf, hother y hyne]
        cases rows y <;> simp [adjust, hy, hcp]
      · intro x hx hne
        have hxne : x ≠ id := fun e => hidp _ (e ▸ hx)
        simp only [pathOf, hother x hxne]
        cases rows x <;> simp [adjust, hne, hcp]
    · apply Linked.frame (hH.pathsLinked c)
      intro x hx
      have hxne : x ≠ id := fun e => hidp _ (e ▸ hx)
      have hne : (ptOf k0 k1 n r.key).bind (fun c => (s.paths c).head?) ≠ some x := by
        intro e
        cases hpt : ptOf k0 k1 n r.key with
        | none => rw [hpt] at e; simp at e
        | some c' =>
          rw [hpt] at e
          simp only [Option.bind_some] at e
          exact hcp (by rw [hpt, hH.paths_bucket (mem_of_head? e) hx])
      simp only [pathOf, hother x hxne]
      cases rows x <;> simp [adjust, hne]
  · intro c
    simp only [linkShape]
    split_ifs with hcb
    · exact List.nodup_cons.mpr ⟨hidk _, hH.keysNodup _⟩
    · exact hH.keysNodup c
  · intro c
    simp only [linkShape]
    split_ifs with hcp
    · exact List.nodup_cons.mpr ⟨hidp _, hH.pathsNodup _⟩
    · exact hH.pathsNodup c
  · intro c h
    by_cases hh : h = id
    · subst hh
      rw [hid]
      simp only [linkShape]
      split_ifs with hcb
      · subst hcb
        simp
      · simp only [hidk c, false_iff]
        rintro ⟨x, hx, -, hb⟩
        cases hx
        exact hcb hb.symm
    · rw [link_other hother hh (fun i k _ => i = true ∧ kbN k0 k1 n k = c), ← hH.keysMem c h]
      simp only [linkShape]
      split_ifs with hcb
      · subst hcb
        simp [hh]
      · rfl
  · intro c h
    by_cases hh : h = id
    · subst hh
      rw [hid]
      simp only [linkShape]
      split_ifs with hcp
      · simp [hcp]
      · simp only [hidp c, false_iff]
        rintro ⟨x, hx, -, hb⟩
        cases hx
        exact hcp hb
    · rw [link_other hother hh (fun i k _ => i = true ∧ ptOf k0 k1 n k = some c),
        ← hH.pathsMem c h]
      simp only [linkShape]
      split_ifs with hcp
      · simp [hh]
      · rfl
  · intro h x hx
    by_cases hh : h = id
    · subst hh
      rw [hid] at hx
      cases hx
      simp [ptOf]
    · rw [hother h hh] at hx
      cases hrh : rows h with
      | none => rw [hrh] at hx; simp at hx
      | some y =>
        rw [hrh] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        subst hx
        simpa [adjust] using hH.onPath h y hrh
  · have hind : ∀ h q, h ≠ id → IndexedAs rows' h (.Pair q) → IndexedAs rows h (.Pair q) := by
      intro h q hne hi
      obtain ⟨x, hx, hxi, hxk⟩ := (link_other hother hne (fun i k _ => i = true ∧ k = .Pair q)).mp
        (by obtain ⟨x, hx, hi, hk⟩ := hi; exact ⟨x, hx, hi, hk⟩)
      exact ⟨x, hx, hxi, hxk⟩
    have hkey : ∀ q, IndexedAs rows' id (.Pair q) → r.key = .Pair q := by
      rintro q ⟨x, hx, -, hk⟩
      rw [hid] at hx
      cases hx
      exact hk
    intro h1 h2 q hi1 hi2
    by_cases e1 : h1 = id <;> by_cases e2 : h2 = id
    · rw [e1, e2]
    · subst e1
      exact absurd (hind h2 q e2 hi2) (hq q (hkey q hi1) h2)
    · subst e2
      exact absurd (hind h1 q e1 hi1) (hq q (hkey q hi2) h1)
    · exact hH.unique h1 h2 q (hind h1 q e1 hi1) (hind h2 q e2 hi2)

/-- `link` adds exactly the record `id` under its key. -/
theorem link_indexed {rows rows' : H → Option (host.rows.Row C H)} {id : H}
    {r : host.rows.Row C H} {kh ph : Option H} (hr : rows id = some r) (hu : r.indexed = false)
    (hid : ∀ x, rows' id = some x → x.indexed = true ∧ x.key = r.key)
    (hlive : ∃ x, rows' id = some x)
    (hother : ∀ h, h ≠ id → rows' h = (rows h).map (adjust id kh ph h)) (h : H)
    (k : host.rows.Key) :
    IndexedAs rows' h k ↔ IndexedAs rows h k ∨ (h = id ∧ k = r.key) := by
  by_cases hh : h = id
  · subst hh
    obtain ⟨x, hx⟩ := hlive
    obtain ⟨hi, hk⟩ := hid x hx
    constructor
    · rintro ⟨y, hy, -, hyk⟩
      rw [hx] at hy
      cases hy
      exact Or.inr ⟨rfl, hyk.symm.trans hk⟩
    · rintro (⟨y, hy, hyi, -⟩ | ⟨-, hk'⟩)
      · rw [hr] at hy; cases hy; rw [hu] at hyi; cases hyi
      · exact ⟨x, hx, hi, hk.trans hk'.symm⟩
  · have := link_other hother hh (fun i key _ => i = true ∧ key = k)
    simp only [IndexedAs, hh, false_and, or_false]
    exact this

/-! ### What `unlink` does -/

open Classical in
/-- A record other than the one `unlink` takes out, after it: the record
before `id` in a chain (`pk`, `pp`) points on to the one after it (`nk`,
`np`), and that one back to the one before. -/
noncomputable def detach (pk nk pp np : Option H) (h : H) (x : host.rows.Row C H) : host.rows.Row C H :=
  { x with
    chain := if pk = some h then { x.chain with next := nk }
      else if nk = some h then { x.chain with prev := pk } else x.chain
    path := if pp = some h then { x.path with next := np }
      else if np = some h then { x.path with prev := pp } else x.path }

/-- The chains after `unlink` takes a record out of bucket `kb`'s key chain,
leaving `K`, and out of bucket `pt`'s path chain, leaving `P`. -/
def unlinkShape (s : Shape H) (kb : Nat) (pt : Option Nat) (K P : List H) : Shape H where
  keys c := if c = kb then K else s.keys c
  paths c := if pt = some c then P else s.paths c

theorem unlink_other {rows rows' : H → Option (host.rows.Row C H)} {id : H}
    {pk nk pp np : Option H}
    (hother : ∀ h, h ≠ id → rows' h = (rows h).map (detach pk nk pp np h)) {h : H}
    (hne : h ≠ id) (P : Bool → host.rows.Key → Bool → Prop) :
    (∃ x, rows' h = some x ∧ P x.indexed x.key x.on_path) ↔
      ∃ x, rows h = some x ∧ P x.indexed x.key x.on_path := by
  rw [hother h hne]
  cases rows h with
  | none => simp
  | some x => simp [detach]

theorem nodup_remove {A B : List H} {x : H} (h : (A ++ x :: B).Nodup) : (A ++ B).Nodup :=
  List.Nodup.sublist (List.Sublist.append_left (List.sublist_cons_self x B) A) h

theorem mem_remove {A B : List H} {x y : H} (hne : y ≠ x) : y ∈ A ++ B ↔ y ∈ A ++ x :: B := by
  simp [hne]

/-- `unlink` keeps the invariant. -/
theorem Holds.unlink {k0 k1 : U64} {n : Usize} {B B' : List (host.index.Bucket H)}
    {rows rows' : H → Option (host.rows.Row C H)} {s : Shape H} (hH : Holds k0 k1 n B rows s)
    {id : H} {r : host.rows.Row C H} (hr : rows id = some r)
    {A Bk Ap Bp : List H} (hk : s.keys (kbN k0 k1 n r.key) = A ++ id :: Bk)
    (hp : ∀ c, ptOf k0 k1 n r.key = some c → s.paths c = Ap ++ id :: Bp)
    (hpn : ptOf k0 k1 n r.key = none → Ap = [] ∧ Bp = [])
    (hid : rows' id = some { r with
      indexed := false, chain := ⟨none, none⟩, on_path := false, path := ⟨none, none⟩ })
    (hother : ∀ h, h ≠ id → rows' h = (rows h).map (detach A.getLast? Bk.head? Ap.getLast? Bp.head? h))
    (hlen : B'.length = B.length)
    (hBk : ∀ c, (B'[c]?).map (·.keys) =
      if c = kbN k0 k1 n r.key then some (A ++ Bk).head? else (B[c]?).map (·.keys))
    (hBp : ∀ c, (B'[c]?).map (·.paths) =
      if ptOf k0 k1 n r.key = some c then some (Ap ++ Bp).head? else (B[c]?).map (·.paths)) :
    Holds k0 k1 n B' rows'
      (unlinkShape s (kbN k0 k1 n r.key) (ptOf k0 k1 n r.key) (A ++ Bk) (Ap ++ Bp)) := by
  have hndk : (A ++ id :: Bk).Nodup := hk ▸ hH.keysNodup _
  have hidk : ∀ c, c ≠ kbN k0 k1 n r.key → id ∉ s.keys c := fun c hc hm =>
    hc (hH.keys_bucket hm (by rw [hk]; simp))
  have hidp : ∀ c, ptOf k0 k1 n r.key ≠ some c → id ∉ s.paths c := by
    intro c hc hm
    obtain ⟨x, hx, -, hb⟩ := (hH.pathsMem c id).mp hm
    rw [hr] at hx
    cases hx
    exact hc hb
  have hAk : ∀ a ∈ A, a ∈ s.keys (kbN k0 k1 n r.key) := fun a ha => by rw [hk]; simp [ha]
  have hBkk : ∀ a ∈ Bk, a ∈ s.keys (kbN k0 k1 n r.key) := fun a ha => by rw [hk]; simp [ha]
  have hApp : ∀ a ∈ Ap, ∃ c, ptOf k0 k1 n r.key = some c ∧ a ∈ s.paths c := by
    intro a ha
    cases hpt : ptOf k0 k1 n r.key with
    | none => rw [(hpn hpt).1] at ha; cases ha
    | some c => exact ⟨c, rfl, by rw [hp c hpt]; simp [ha]⟩
  have hBpp : ∀ a ∈ Bp, ∃ c, ptOf k0 k1 n r.key = some c ∧ a ∈ s.paths c := by
    intro a ha
    cases hpt : ptOf k0 k1 n r.key with
    | none => rw [(hpn hpt).2] at ha; cases ha
    | some c => exact ⟨c, rfl, by rw [hp c hpt]; simp [ha]⟩
  constructor
  · rw [hlen, hH.len]
  · exact hH.pos
  · intro c bk' hc
    have h := hBk c
    rw [hc] at h
    simp only [unlinkShape]
    split_ifs at h ⊢ with hcb
    · simp only [Option.map_some, Option.some.injEq] at h
      exact h
    · cases hB : B[c]? with
      | none => rw [hB] at h; simp at h
      | some bk =>
        rw [hB] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [h]
        exact hH.keysHead c bk hB
  · intro c bk' hc
    have h := hBp c
    rw [hc] at h
    simp only [unlinkShape]
    split_ifs at h ⊢ with hcb
    · simp only [Option.map_some, Option.some.injEq] at h
      exact h
    · cases hB : B[c]? with
      | none => rw [hB] at h; simp at h
      | some bk =>
        rw [hB] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [h]
        exact hH.pathsHead c bk hB
  · intro c
    simp only [unlinkShape]
    split_ifs with hcb
    · have hL := hH.keysLinked (kbN k0 k1 n r.key)
      rw [hk] at hL
      apply Linked.remove hL hndk
      · intro a ha
        have hane : a ≠ id := by
          intro e; subst e
          have := List.nodup_append.mp hndk
          exact this.2.2 a (mem_of_getLast? ha) a (by simp) rfl
        simp only [chainOf, hother a hane]
        cases rows a <;> simp [detach, ha]
      · intro c' hc'
        have hcne : c' ≠ id := by
          intro e; subst e
          exact (List.nodup_cons.mp (List.nodup_append.mp hndk).2.1).1 (mem_of_head? hc')
        have hnl : A.getLast? ≠ some c' := by
          intro e
          exact (List.nodup_append.mp hndk).2.2 c' (mem_of_getLast? e) c'
            (List.mem_cons_of_mem _ (mem_of_head? hc')) rfl
        simp only [chainOf, hother c' hcne]
        cases rows c' <;> simp [detach, hc', hnl]
      · intro y hy h1 h2
        have hyne : y ≠ id := by
          intro e; subst e
          rcases List.mem_append.mp hy with hy | hy
          · exact (List.nodup_append.mp hndk).2.2 y hy y (by simp) rfl
          · exact (List.nodup_cons.mp (List.nodup_append.mp hndk).2.1).1 hy
        simp only [chainOf, hother y hyne]
        cases rows y <;> simp [detach, h1, h2]
    · apply Linked.frame (hH.keysLinked c)
      intro x hx
      have hxne : x ≠ id := fun e => hidk c hcb (e ▸ hx)
      have h1 : A.getLast? ≠ some x := fun e =>
        hcb (hH.keys_bucket hx (hAk x (mem_of_getLast? e)))
      have h2 : Bk.head? ≠ some x := fun e =>
        hcb (hH.keys_bucket hx (hBkk x (mem_of_head? e)))
      simp only [chainOf, hother x hxne]
      cases rows x <;> simp [detach, h1, h2]
  · intro c
    simp only [unlinkShape]
    split_ifs with hcp
    · have hL := hH.pathsLinked c
      rw [hp c hcp] at hL
      have hndp : (Ap ++ id :: Bp).Nodup := hp c hcp ▸ hH.pathsNodup c
      apply Linked.remove hL hndp
      · intro a ha
        have hane : a ≠ id := by
          intro e; subst e
          exact (List.nodup_append.mp hndp).2.2 a (mem_of_getLast? ha) a (by simp) rfl
        simp only [pathOf, hother a hane]
        cases rows a <;> simp [detach, ha]
      · intro c' hc'
        have hcne : c' ≠ id := by
          intro e; subst e
          exact (List.nodup_cons.mp (List.nodup_append.mp hndp).2.1).1 (mem_of_head? hc')
        have hnl : Ap.getLast? ≠ some c' := by
          intro e
          exact (List.nodup_append.mp hndp).2.2 c' (mem_of_getLast? e) c'
            (List.mem_cons_of_mem _ (mem_of_head? hc')) rfl
        simp only [pathOf, hother c' hcne]
        cases rows c' <;> simp [detach, hc', hnl]
      · intro y hy h1 h2
        have hyne : y ≠ id := by
          intro e; subst e
          rcases List.mem_append.mp hy with hy | hy
          · exact (List.nodup_append.mp hndp).2.2 y hy y (by simp) rfl
          · exact (List.nodup_cons.mp (List.nodup_append.mp hndp).2.1).1 hy
        simp only [pathOf, hother y hyne]
        cases rows y <;> simp [detach, h1, h2]
    · apply Linked.frame (hH.pathsLinked c)
      intro x hx
      have hxne : x ≠ id := fun e => hidp c hcp (e ▸ hx)
      have h1 : Ap.getLast? ≠ some x := by
        intro e
        obtain ⟨c', hc', hm⟩ := hApp x (mem_of_getLast? e)
        exact hcp (by rw [hc', hH.paths_bucket hm hx])
      have h2 : Bp.head? ≠ some x := by
        intro e
        obtain ⟨c', hc', hm⟩ := hBpp x (mem_of_head? e)
        exact hcp (by rw [hc', hH.paths_bucket hm hx])
      simp only [pathOf, hother x hxne]
      cases rows x <;> simp [detach, h1, h2]
  · intro c
    simp only [unlinkShape]
    split_ifs with hcb
    · exact nodup_remove hndk
    · exact hH.keysNodup c
  · intro c
    simp only [unlinkShape]
    split_ifs with hcp
    · exact nodup_remove (hp c hcp ▸ hH.pathsNodup c)
    · exact hH.pathsNodup c
  · intro c h
    by_cases hh : h = id
    · subst hh
      rw [hid]
      simp only [unlinkShape, Option.some.injEq, exists_eq_left', Bool.false_eq_true,
        false_and, iff_false]
      split_ifs with hcb
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact (List.nodup_append.mp hndk).2.2 h hm h (by simp) rfl
        · exact (List.nodup_cons.mp (List.nodup_append.mp hndk).2.1).1 hm
      · exact hidk c hcb
    · rw [unlink_other hother hh (fun i k _ => i = true ∧ kbN k0 k1 n k = c), ← hH.keysMem c h]
      simp only [unlinkShape]
      split_ifs with hcb
      · subst hcb
        rw [hk]
        exact mem_remove hh
      · rfl
  · intro c h
    by_cases hh : h = id
    · subst hh
      rw [hid]
      simp only [unlinkShape, Option.some.injEq, exists_eq_left', Bool.false_eq_true,
        false_and, iff_false]
      split_ifs with hcp
      · have hndp : (Ap ++ h :: Bp).Nodup := hp c hcp ▸ hH.pathsNodup c
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact (List.nodup_append.mp hndp).2.2 h hm h (by simp) rfl
        · exact (List.nodup_cons.mp (List.nodup_append.mp hndp).2.1).1 hm
      · exact hidp c hcp
    · rw [unlink_other hother hh (fun i k _ => i = true ∧ ptOf k0 k1 n k = some c),
        ← hH.pathsMem c h]
      simp only [unlinkShape]
      split_ifs with hcp
      · rw [hp c hcp]
        exact mem_remove hh
      · rfl
  · intro h x hx
    by_cases hh : h = id
    · subst hh
      rw [hid] at hx
      cases hx
      simp
    · rw [hother h hh] at hx
      cases hrh : rows h with
      | none => rw [hrh] at hx; simp at hx
      | some y =>
        rw [hrh] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        subst hx
        simpa [detach] using hH.onPath h y hrh
  · have hind : ∀ h q, IndexedAs rows' h (.Pair q) → IndexedAs rows h (.Pair q) := by
      intro h q hi
      by_cases hh : h = id
      · subst hh
        obtain ⟨x, hx, hxi, -⟩ := hi
        rw [hid] at hx
        cases hx
        cases hxi
      · obtain ⟨x, hx, hxi, hxk⟩ :=
          (unlink_other hother hh (fun i k _ => i = true ∧ k = .Pair q)).mp
            (by obtain ⟨x, hx, hi, hk⟩ := hi; exact ⟨x, hx, hi, hk⟩)
        exact ⟨x, hx, hxi, hxk⟩
    intro h1 h2 q hi1 hi2
    exact hH.unique h1 h2 q (hind h1 q hi1) (hind h2 q hi2)

/-- `unlink` takes out exactly the record `id`. -/
theorem unlink_indexed {rows rows' : H → Option (host.rows.Row C H)} {id : H}
    {pk nk pp np : Option H}
    (hid : ∀ x, rows' id = some x → x.indexed = false)
    (hother : ∀ h, h ≠ id → rows' h = (rows h).map (detach pk nk pp np h)) (h : H)
    (k : host.rows.Key) :
    IndexedAs rows' h k ↔ IndexedAs rows h k ∧ h ≠ id := by
  by_cases hh : h = id
  · subst hh
    simp only [ne_eq, not_true_eq_false, and_false, iff_false]
    rintro ⟨x, hx, hxi, -⟩
    rw [hid x hx] at hxi
    cases hxi
  · have := unlink_other hother hh (fun i key _ => i = true ∧ key = k)
    simp only [IndexedAs, ne_eq, hh, not_false_eq_true, and_true]
    exact this

end Invariant

end TcpHostProofs
