module

public import HostIndex
import all Init.Data.Nat.Power2.Basic

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

open TableProofs (ok_of_spec)

theorem array_read {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by simpa using hi)) := by
  have hl : i.val < a.val.length := by simpa using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

theorem array_write {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) : Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by simpa using hi
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hl]

/-- All accesses in a SipHash round are inside its four words. -/
theorem hash_round_total (v : Array U64 4#usize) :
    ∃ v', host.index.round v = ok v' := by
  unfold host.index.round
  simp only [array_read (n := 4#usize) _ 0#usize (by simp),
    array_read (n := 4#usize) _ 1#usize (by simp),
    array_read (n := 4#usize) _ 2#usize (by simp),
    array_read (n := 4#usize) _ 3#usize (by simp),
    array_write (n := 4#usize) _ 0#usize _ (by simp),
    array_write (n := 4#usize) _ 1#usize _ (by simp),
    array_write (n := 4#usize) _ 2#usize _ (by simp),
    array_write (n := 4#usize) _ 3#usize _ (by simp), lift, bind_ok]
  exact ⟨_, rfl⟩

/-- The message loop terminates after its remaining words. -/
theorem hash_loop_total (message : Array U64 5#usize) :
    ∀ (left : Nat) (v : Array U64 4#usize) (word : Usize),
      word.val + left = 5 → ∃ v', host.index.hash_loop message v word = ok v' := by
  intro left
  induction left with
  | zero =>
    intro v word hw
    have hn : ¬ word < 5#usize := by rw [UScalar.lt_equiv]; simp; omega
    refine ⟨v, ?_⟩
    rw [host.index.hash_loop.eq_def]
    simp [hn]
  | succ left ih =>
    intro v word hw
    have hy : word < 5#usize := by rw [UScalar.lt_equiv]; simp; omega
    have hb : word.val < (5#usize).val := by simp; omega
    obtain ⟨word', he, hv⟩ := ok_of_spec (Usize.add_spec (x := word) (y := 1#usize)
      (by scalar_tac))
    have hm : word.val < message.val.length := by simpa using hb
    let v₁ := v.set 3#usize (v.val[3] ^^^ message.val[word.val])
    obtain ⟨v₂, hr⟩ := hash_round_total v₁
    let v₃ := v₂.set 0#usize (v₂.val[0] ^^^ message.val[word.val])
    obtain ⟨v', ht⟩ := ih v₃ word' (by simp at hv; omega)
    refine ⟨v', ?_⟩
    rw [host.index.hash_loop.eq_def]
    simp only [hy, ↓reduceIte, array_read _ _ hb,
      array_read (n := 4#usize) _ 3#usize (by simp),
      array_read (n := 4#usize) _ 0#usize (by simp),
      array_write (n := 4#usize) _ 3#usize _ (by simp),
      array_write (n := 4#usize) _ 0#usize _ (by simp), lift, bind_ok]
    change (do let v₂ ← host.index.round v₁
               let word' ← word + 1#usize
               host.index.hash_loop message
                 (v₂.set 0#usize (v₂.val[0] ^^^ message.val[word.val])) word') = ok v'
    rw [hr, bind_ok, he, bind_ok]
    exact ht

theorem shift_left_total {ty : UScalarTy} (x : UScalar ty) (n : I32)
    (hn : 0 ≤ n.val ∧ n.val < ty.numBits) :
    x <<< n = ok ⟨x.bv.shiftLeft n.toNat⟩ := by
  change UScalar.shiftLeft_IScalar x n = _
  have hb : n.toNat < ty.numBits := by scalar_tac
  simp only [UScalar.shiftLeft_IScalar, hn.1, ↓reduceIte, UScalar.shiftLeft, hb]

theorem hash_words_total (a : net.header.Address) :
    ∃ words, host.index.words a = ok words := by
  cases a with
  | V4 a => simp only [host.index.words, lift, bind_ok]; exact ⟨_, rfl⟩
  | V6 a =>
    simp only [host.index.words]
    obtain ⟨v, hs, _⟩ := ok_of_spec (U128.ShiftRight_IScalar_spec a 64#i32 (by decide) (by decide))
    simp only [hs, bind_ok, lift]
    exact ⟨_, rfl⟩

/-- Hash values are unrestricted; only successful evaluation is needed. -/
theorem hash_total (k0 k1 : U64) (p : host.SocketPair) :
    ∃ value, host.index.hash k0 k1 p = ok value := by
  obtain ⟨⟨lh, ll, lf⟩, hl⟩ := hash_words_total p.local.address
  obtain ⟨⟨rh, rl, rf⟩, hr⟩ := hash_words_total p.remote.address
  have s16 (x : U64) : x <<< 16#i32 = ok ⟨x.bv.shiftLeft 16⟩ :=
    shift_left_total x 16#i32 (by decide)
  have s32 (x : U64) : x <<< 32#i32 = ok ⟨x.bv.shiftLeft 32⟩ :=
    shift_left_total x 32#i32 (by decide)
  have s33 (x : U64) : x <<< 33#i32 = ok ⟨x.bv.shiftLeft 33⟩ :=
    shift_left_total x 33#i32 (by decide)
  have s56 (x : U64) : x <<< 56#i32 = ok ⟨x.bv.shiftLeft 56⟩ :=
    shift_left_total x 56#i32 (by decide)
  let first := core.convert.num.FromU64U16.from p.local.port |||
    (⟨(core.convert.num.FromU64U16.from p.remote.port).bv.shiftLeft 16⟩ : U64) |||
    (⟨lf.bv.shiftLeft 32⟩ : U64) ||| (⟨rf.bv.shiftLeft 33⟩ : U64)
  let message := Array.make 5#usize [first, lh, ll, rh, rl]
  let initial := Array.make 4#usize [k0 ^^^ 8317987319222330741#u64,
    k1 ^^^ 7237128888997146477#u64, k0 ^^^ 7816392313619706465#u64,
    k1 ^^^ 8387220255154660723#u64]
  let last : U64 := ⟨(40#u64).bv.shiftLeft 56⟩
  obtain ⟨v, hv⟩ := hash_loop_total message 5 initial 0#usize (by simp)
  simp only [host.index.hash, hl, hr, lift, bind_ok, s16, s32, s33, s56, Aeneas.Std.uncurry]
  rw [hv, bind_ok]
  simp only [array_read (n := 4#usize) _ 3#usize (by simp),
    array_write (n := 4#usize) _ 3#usize _ (by simp), bind_ok]
  obtain ⟨v₂, h₂⟩ := hash_round_total (v.set 3#usize (v.val[(3#usize).val] ^^^ last))
  rw [h₂, bind_ok]
  simp only [array_read (n := 4#usize) _ 0#usize (by simp),
    array_read (n := 4#usize) _ 2#usize (by simp),
    array_write (n := 4#usize) _ 0#usize _ (by simp),
    array_write (n := 4#usize) _ 2#usize _ (by simp), bind_ok]
  let v₃ := v₂.set 0#usize (v₂.val[(0#usize).val] ^^^ last)
  obtain ⟨v₅, h₅⟩ := hash_round_total (v₃.set 2#usize (v₃.val[(2#usize).val] ^^^ 255#u64))
  rw [h₅, bind_ok]
  obtain ⟨v₆, h₆⟩ := hash_round_total v₅
  rw [h₆, bind_ok]
  obtain ⟨v₇, h₇⟩ := hash_round_total v₆
  rw [h₇, bind_ok]
  simp only [array_read (n := 4#usize) _ 1#usize (by simp), bind_ok]
  exact ⟨_, rfl⟩

/-- The hash is used only as an arbitrary, total function of its inputs. -/
noncomputable def hashValue (k0 k1 : U64) (p : host.SocketPair) : U64 :=
  Classical.choose (hash_total k0 k1 p)

theorem hashValue_spec (k0 k1 : U64) (p : host.SocketPair) :
    host.index.hash k0 k1 p = ok (hashValue k0 k1 p) :=
  Classical.choose_spec (hash_total k0 k1 p)

/-- Forward cyclic distance in the slot array. -/
def probeDistance (n start stop : Nat) : Nat :=
  if start ≤ stop then stop - start else n + stop - start

theorem probeDistance_lt {n start stop : Nat} (hs : start < n) (ht : stop < n) :
    probeDistance n start stop < n := by
  unfold probeDistance
  split <;> omega

@[simp] theorem probeDistance_self (n start : Nat) : probeDistance n start start = 0 := by
  simp [probeDistance]

theorem probeDistance_eq_zero {n start stop : Nat} (hs : start < n) (_ht : stop < n) :
    probeDistance n start stop = 0 ↔ start = stop := by
  unfold probeDistance
  split <;> omega

/-- Starting one slot later removes one remaining step, except at the home. -/
theorem probeDistance_step {n start stop : Nat} (hs : start < n) (ht : stop < n)
    (hne : start ≠ stop) :
    probeDistance n ((start + 1) % n) stop + 1 = probeDistance n start stop := by
  have hp : 0 < n := by omega
  have hw : (start + 1) % n = if start + 1 = n then 0 else start + 1 := by
    split
    · simp_all
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hw]
  unfold probeDistance
  split <;> split <;> split <;> omega

theorem probePath_step {n start stop i : Nat} (hs : start < n) (ht : stop < n)
    (hi : i < n) (hne : start ≠ stop)
    (hp : probeDistance n ((start + 1) % n) i <
      probeDistance n ((start + 1) % n) stop) :
    probeDistance n start i < probeDistance n start stop := by
  have hw : (start + 1) % n = if start + 1 = n then 0 else start + 1 := by
    split
    · simp_all
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hw] at hp
  unfold probeDistance at hp ⊢
  split at hp <;> split at hp <;> split at hp <;>
    split <;> split <;> omega

/-- The entries held by the slots, in physical slot order. -/
def held {H : Usize} (s : host.index.Hashed H) : Map := s.slots.val.filterMap id

/-- The home slot under this index's fixed key. -/
noncomputable def homeSlot {H : Usize} (s : host.index.Hashed H)
    (p : host.SocketPair) : Nat :=
  (UScalar.cast .Usize (hashValue s.k0 s.k1 p)).val % H.val

/-- Every slot before a held entry on its probe path is held. -/
def ProbeInvariant {H : Usize} (s : host.index.Hashed H) : Prop :=
  ∀ (j : Nat) (hj : j < H.val) (p : host.SocketPair) (r : Usize),
    (s.slots.val[j]'(by simpa using hj)) = some (p, r) →
    ∀ (i : Nat) (hi : i < H.val),
      probeDistance H.val (homeSlot s p) i < probeDistance H.val (homeSlot s p) j →
      (s.slots.val[i]'(by simpa using hi)) ≠ none

/-- Physical entries represent the map without prescribing their positions.
The key belongs to the index and is preserved by its operations. -/
structure HashedRel (H : Usize) (s : host.index.Hashed H) (m : Map) : Prop where
  entries : (held s).Perm m
  distinct : m.pairs.Nodup
  capacity : m.length ≤ H.val / 2
  probing : ProbeInvariant s

theorem slot_mask (H : Usize) (pow : ∃ k, H.val = 2 ^ k) :
    ∃ mask, H - 1#usize = ok mask ∧
      ∀ x : Usize, (x &&& mask).val = x.val % H.val := by
  have hp : 0 < H.val := Nat.pos_of_isPowerOfTwo (by simpa only [Nat.isPowerOfTwo] using pow)
  obtain ⟨mask, hm, hv⟩ := ok_of_spec (Usize.sub_spec (x := H) (y := 1#usize)
    (by simp; omega))
  refine ⟨mask, hm, ?_⟩
  intro x
  obtain ⟨k, hk⟩ := pow
  simp only [UScalar.val_and, hv]
  simp [hk, Nat.and_two_pow_sub_one_eq_mod]

theorem home_slot_spec {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (p : host.SocketPair) :
    ∃ pos, host.index.Hashed.home s p = ok pos ∧
      pos.val = homeSlot s p ∧ pos.val < H.val := by
  obtain ⟨mask, hm, hv⟩ := slot_mask H pow
  refine ⟨UScalar.cast .Usize (hashValue s.k0 s.k1 p) &&& mask, ?_, ?_, ?_⟩
  · simp only [host.index.Hashed.home, hashValue_spec, hm, lift, bind_ok]
  · exact hv _
  · rw [hv]
    exact Nat.mod_lt _ (Nat.pos_of_isPowerOfTwo (by simpa only [Nat.isPowerOfTwo] using pow))

theorem after_slot_spec (H : Usize) (pow : ∃ k, H.val = 2 ^ k)
    (pos : Usize) (ha : pos.val < H.val) :
    ∃ next, host.index.Hashed.after H pos = ok next ∧
      next.val = (pos.val + 1) % H.val ∧ next.val < H.val := by
  obtain ⟨mask, hm, hv⟩ := slot_mask H pow
  obtain ⟨next, hn, hnv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
    (by scalar_tac))
  refine ⟨next &&& mask, ?_, ?_, ?_⟩
  · simp [host.index.Hashed.after, hn, hm]
  · simp [hv, hnv]
  · rw [hv]
    exact Nat.mod_lt _ (Nat.pos_of_isPowerOfTwo (by simpa only [Nat.isPowerOfTwo] using pow))

theorem hashed_empty (H : Usize) (pow : ∃ k, H.val = 2 ^ k)
    (rows : Usize) (k0 k1 : U64) (hr : rows.val ≤ H.val / 2) :
    ∃ s, host.index.Hashed.empty H rows k0 k1 = ok (some s) ∧ HashedRel H s [] := by
  obtain ⟨half, hd, hv⟩ := ok_of_spec (Usize.div_spec (x := H) (y := 2#usize) (by simp))
  have hn : ¬ half < rows := by rw [UScalar.lt_equiv]; simp at hv; omega
  have init := core.array.from_fn.spec H
    (host.index.Hashed.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPairSocketPairUsize H) ()
    (fun _ _ => True) (fun _ (o : Option (host.SocketPair × Usize)) => o = none) trivial
    (fun i g _ _ => by
      simp [host.index.Hashed.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPairSocketPairUsize.call_mut])
  obtain ⟨a, ha, hav⟩ := ok_of_spec init
  have empty : a.val = List.replicate H.val none := by
    apply List.ext_getElem
    · simp [a.property]
    · intro j hj _
      simp [hav j hj]
  have same : a = Array.repeat H none := by
    rw [Array.eq_iff]
    simpa [Array.repeat] using empty
  rw [same] at ha
  let s : host.index.Hashed H := ⟨k0, k1, Array.repeat H none⟩
  refine ⟨s, ?_, ?_⟩
  · simp [host.index.Hashed.empty, core.num.Usize.is_power_of_two,
      UScalar.is_power_of_two, show H.val.isPowerOfTwo by simpa only [Nat.isPowerOfTwo] using pow,
      hd, show ¬ half.val < rows.val by simpa only [UScalar.lt_equiv] using hn, s, ha]
  · constructor
    · simp [held, s, Array.repeat]
    · simp [Map.pairs]
    · simp
    · intro j hj p r he
      simp [s, Array.repeat] at he

/-- A search either returns a slot holding the pair, or establishes absence. -/
def SearchResult {H : Usize} (s : host.index.Hashed H) (p : host.SocketPair) :
    Option Usize → Prop
  | none => ∀ (j : Nat) (hj : j < H.val) (r : Usize),
      (s.slots.val[j]'(by simpa using hj)) ≠ some (p, r)
  | some pos => ∃ hp : pos.val < H.val, ∃ r,
      s.slots.val[pos.val]'(by simpa using hp) = some (p, r)

/-- Every possible match lies on the remaining occupied probe path. -/
def SearchPath {H : Usize} (s : host.index.Hashed H) (p : host.SocketPair)
    (pos : Usize) (left : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < H.val) (r : Usize),
    (s.slots.val[j]'(by simpa using hj)) = some (p, r) →
      probeDistance H.val pos.val j < left ∧
      ∀ (i : Nat) (hi : i < H.val),
        probeDistance H.val pos.val i < probeDistance H.val pos.val j →
        (s.slots.val[i]'(by simpa using hi)) ≠ none

theorem slot_search_loop {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (p : host.SocketPair) :
    ∀ (left : Nat) (pos tries : Usize), pos.val < H.val →
      tries.val + left = H.val → SearchPath s p pos left →
      ∃ found, host.index.Hashed.slot_of_loop s p pos tries = ok found ∧
        SearchResult s p found := by
  intro left
  induction left with
  | zero =>
    intro pos tries hp ht path
    have hn : ¬ tries < H := by rw [UScalar.lt_equiv]; omega
    refine ⟨none, ?_, ?_⟩
    · rw [host.index.Hashed.slot_of_loop.eq_def]
      simp [hn]
    · intro j hj r he
      have := (path j hj r he).1
      omega
  | succ left ih =>
    intro pos tries hp ht path
    have hy : tries < H := by rw [UScalar.lt_equiv]; omega
    have hl : pos.val < s.slots.val.length := by simpa using hp
    cases he : s.slots.val[pos.val] with
    | none =>
      refine ⟨none, ?_, ?_⟩
      · rw [host.index.Hashed.slot_of_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, he, bind_ok]
      · intro j hj r hjr
        obtain ⟨_, path'⟩ := path j hj r hjr
        by_cases eq : pos.val = j
        · subst j
          rw [he] at hjr
          cases hjr
        · exact path' pos.val hp (by
            have hd := probeDistance_eq_zero hp hj
            have hd' : probeDistance H.val pos.val j ≠ 0 := by
              intro hz; exact eq (hd.mp hz)
            simp only [probeDistance_self]; omega) he
    | some entry =>
      obtain ⟨key, row⟩ := entry
      by_cases eq : key = p
      · subst key
        refine ⟨some pos, ?_, hp, row, he⟩
        rw [host.index.Hashed.slot_of_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, he, bind_ok,
          Aeneas.Std.uncurry, socket_pair_same_spec, decide_true]
      · obtain ⟨next, hn, hnv, hnb⟩ := after_slot_spec H pow pos hp
        obtain ⟨tries', htr, htv⟩ := ok_of_spec (Usize.add_spec
          (x := tries) (y := 1#usize) (by scalar_tac))
        have nextPath : SearchPath s p next left := by
          intro j hj r hjr
          have hne : pos.val ≠ j := by
            intro hjp
            subst j
            rw [he] at hjr
            exact eq (congrArg Prod.fst (Option.some.inj hjr))
          obtain ⟨hd, paths⟩ := path j hj r hjr
          have step := probeDistance_step hp hj hne
          refine ⟨by rw [hnv]; omega, ?_⟩
          intro i hi hpath
          apply paths i hi
          apply probePath_step hp hj hi hne
          simpa only [hnv] using hpath
        obtain ⟨found, hf, hs⟩ := ih next tries' hnb (by simp at htv; omega) nextPath
        refine ⟨found, ?_, hs⟩
        rw [host.index.Hashed.slot_of_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, he, bind_ok,
          Aeneas.Std.uncurry, socket_pair_same_spec, eq, decide_false, Bool.false_eq_true, hn, htr]
        exact hf

/-- Slot membership is exactly membership in the abstract map. -/
theorem held_mem_iff {H : Usize} (s : host.index.Hashed H) (e : host.SocketPair × Usize) :
    e ∈ held s ↔ ∃ (j : Nat) (hj : j < H.val),
      (s.slots.val[j]'(by simpa using hj)) = some e := by
  simp only [held, List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, he⟩
    obtain ⟨j, hj, hjo⟩ := List.getElem_of_mem ho
    refine ⟨j, by simpa using hj, ?_⟩
    simpa only [hjo, id_eq] using he
  · rintro ⟨j, hj, he⟩
    exact ⟨some e, he ▸ List.getElem_mem (by simpa using hj), rfl⟩

theorem map_row_of_mem {m : Map} (hd : m.pairs.Nodup) {p : host.SocketPair} {r : Usize}
    (hm : (p, r) ∈ m) : m.row p = some r := by
  induction m with
  | nil => cases hm
  | cons e m ih =>
    obtain ⟨q, v⟩ := e
    simp only [Map.pairs, List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      simp [Map.row]
    · have hne : p ≠ q := by
        intro h
        apply hd.1
        exact List.mem_map.mpr ⟨(p, r), hm, h⟩
      simp only [Map.row, List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      exact ih hd.2 hm

theorem map_row_none {m : Map} {p : host.SocketPair}
    (hm : ∀ r, (p, r) ∉ m) : m.row p = none := by
  apply List.lookup_eq_none_iff.mpr
  intro e he
  apply bne_iff_ne.mpr
  intro hp
  obtain ⟨q, r⟩ := e
  change p = q at hp
  subst q
  exact hm r he

theorem slot_search {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (hprobe : ProbeInvariant s) (p : host.SocketPair) :
    ∃ found, host.index.Hashed.slot_of s p = ok found ∧ SearchResult s p found := by
  obtain ⟨pos, hp, hpv, hpb⟩ := home_slot_spec pow s p
  have path : SearchPath s p pos H.val := by
    intro j hj r he
    refine ⟨probeDistance_lt hpb hj, ?_⟩
    intro i hi hd
    apply hprobe j hj p r he i hi
    simpa only [hpv] using hd
  obtain ⟨found, hf, hs⟩ := slot_search_loop pow s p H.val pos 0#usize hpb (by simp) path
  exact ⟨found, by simp only [host.index.Hashed.slot_of, hp, bind_ok, hf], hs⟩

theorem hashed_find {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (m : Map) (rel : HashedRel H s m) (p : host.SocketPair) :
    host.index.Hashed.find s p = ok (m.row p) := by
  obtain ⟨found, hf, hs⟩ := slot_search pow s rel.probing p
  cases found with
  | none =>
    have hm : m.row p = none := map_row_none (by
      intro r he
      obtain ⟨j, hj, he⟩ := (held_mem_iff s (p, r)).mp (rel.entries.mem_iff.mpr he)
      exact hs j hj r he)
    simp only [host.index.Hashed.find, hf, bind_ok, hm]
  | some pos =>
    obtain ⟨hp, r, he⟩ := hs
    have hm : m.row p = some r := map_row_of_mem rel.distinct
      (rel.entries.mem_iff.mp ((held_mem_iff s (p, r)).mpr ⟨pos.val, hp, he⟩))
    simp only [host.index.Hashed.find, hf, bind_ok, array_read _ _ hp, he,
      Aeneas.Std.uncurry, hm]

/-- Insertion stops at an empty slot on the remaining probe path. -/
theorem slot_insert_loop {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (p : host.SocketPair) (r : Usize) :
    ∀ (left : Nat) (pos tries : Usize), pos.val < H.val →
      tries.val + left = H.val →
      (∃ (j : Nat) (hj : j < H.val),
        (s.slots.val[j]'(by simpa using hj)) = none ∧
        probeDistance H.val pos.val j < left) →
      ∃ (dest : Usize) (hd : dest.val < H.val),
        (s.slots.val[dest.val]'(by simpa using hd)) = none ∧
        probeDistance H.val pos.val dest.val < left ∧
        (∀ (i : Nat) (hi : i < H.val),
          probeDistance H.val pos.val i < probeDistance H.val pos.val dest.val →
          (s.slots.val[i]'(by simpa using hi)) ≠ none) ∧
        host.index.Hashed.insert_loop s p r pos tries =
          ok (true, { s with slots := s.slots.set dest (some (p, r)) }) := by
  intro left
  induction left with
  | zero =>
    intro pos tries hp ht witness
    obtain ⟨j, hj, he, hd⟩ := witness
    omega
  | succ left ih =>
    intro pos tries hp ht witness
    have hy : tries < H := by rw [UScalar.lt_equiv]; omega
    have hl : pos.val < s.slots.val.length := by simpa using hp
    cases he : s.slots.val[pos.val] with
    | none =>
      refine ⟨pos, hp, he, by simp, ?_, ?_⟩
      · intro i hi hd
        simp only [probeDistance_self] at hd
        omega
      · rw [host.index.Hashed.insert_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, he, bind_ok,
          core.option.Option.is_none, Option.isNone, array_write _ _ _ hp]
    | some e =>
      obtain ⟨next, hn, hnv, hnb⟩ := after_slot_spec H pow pos hp
      obtain ⟨tries', htr, htv⟩ := ok_of_spec (Usize.add_spec
        (x := tries) (y := 1#usize) (by scalar_tac))
      obtain ⟨j, hj, he', hd⟩ := witness
      have hne : pos.val ≠ j := by
        intro h; subst j; rw [he] at he'; cases he'
      have hstep := probeDistance_step hp hj hne
      obtain ⟨dest, hdest, hempty, hdist, path, hcall⟩ := ih next tries' hnb
        (by simp at htv; omega) ⟨j, hj, he', by rw [hnv]; omega⟩
      have hdne : pos.val ≠ dest.val := by
        intro h
        have : some e = (none : Option (host.SocketPair × Usize)) := by
          simpa only [← h, he] using hempty
        cases this
      have hdstep := probeDistance_step hp hdest hdne
      refine ⟨dest, hdest, hempty, by rw [hnv] at hdist; omega, ?_, ?_⟩
      · intro i hi hpath
        by_cases hpi : pos.val = i
        · subst i
          simp only [he, ne_eq, reduceCtorEq, not_false_eq_true]
        · apply path i hi
          have histep := probeDistance_step hp hi hpi
          rw [hnv]
          rw [hnv] at hdist
          omega
      · rw [host.index.Hashed.insert_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, he, bind_ok,
          core.option.Option.is_none, Option.isNone, hn, htr]
        exact hcall

theorem fill_permutation {α : Type} (slots : List (Option α)) (j : Nat)
    (hj : j < slots.length) (empty : slots[j] = none) (e : α) :
    ((slots.set j (some e)).filterMap id).Perm (e :: slots.filterMap id) := by
  induction slots generalizing j with
  | nil => simp at hj
  | cons o slots ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at empty
      subst o
      simp
    | succ j =>
      have hjs : j < slots.length := by simpa using hj
      have he : slots[j] = none := by simpa using empty
      have hperm := ih j hjs he
      cases o with
      | none => simpa using hperm
      | some x =>
        simpa using (List.Perm.cons x hperm).trans (List.Perm.swap e x _)

theorem vacant_slot {H : Usize} (s : host.index.Hashed H)
    (small : (held s).length < H.val) :
    ∃ (j : Nat) (hj : j < H.val), (s.slots.val[j]'(by simpa using hj)) = none := by
  by_contra hn
  have full : ∀ o ∈ s.slots.val, (id o).isSome := by
    intro o ho
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem ho
    cases o with
    | none => exact False.elim (hn ⟨j, by simpa using hj, he⟩)
    | some e => rfl
  have hlen := List.filterMap_length_eq_length.mpr full
  have hs : s.slots.val.length = H.val := s.slots.property
  change (s.slots.val.filterMap id).length < H.val at small
  omega

theorem fill_relation {H : Usize} (s : host.index.Hashed H) (m : Map)
    (rel : HashedRel H s m) (p : host.SocketPair) (r : Usize) (fresh : p ∉ m.pairs)
    (room : m.length < H.val / 2) (dest : Usize) (hd : dest.val < H.val)
    (empty : (s.slots.val[dest.val]'(by simpa using hd)) = none)
    (path : ∀ (i : Nat) (hi : i < H.val),
      probeDistance H.val (homeSlot s p) i < probeDistance H.val (homeSlot s p) dest.val →
      (s.slots.val[i]'(by simpa using hi)) ≠ none) :
    HashedRel H { s with slots := s.slots.set dest (some (p, r)) } ((p, r) :: m) := by
  let s' : host.index.Hashed H := { s with slots := s.slots.set dest (some (p, r)) }
  have hkeys (q : host.SocketPair) : homeSlot s' q = homeSlot s q := rfl
  refine ⟨?_, ?_, by simp; omega, ?_⟩
  · simpa only [held, Aeneas.Std.Array.set_val_eq] using
      (fill_permutation s.slots.val dest.val (by simpa using hd) empty (p, r)).trans
        (List.Perm.cons (p, r) rel.entries)
  · simpa only [Map.pairs, List.map_cons, List.nodup_cons] using And.intro fresh rel.distinct
  · intro j hj q v he i hi hpath
    change s'.slots.val[j]'(by simpa using hj) = some (q, v) at he
    change s'.slots.val[i]'(by simpa using hi) ≠ none
    rw [hkeys] at hpath
    have hi' : i < s.slots.val.length := by simpa using hi
    have hj' : j < s.slots.val.length := by simpa using hj
    change (s.slots.set dest (some (p, r))).val[j]'(by simpa using hj) = some (q, v) at he
    change (s.slots.set dest (some (p, r))).val[i]'(by simpa using hi) ≠ none
    simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set] at he ⊢
    by_cases hid : dest.val = i
    · simp [hid]
    · simp only [hid, ↓reduceIte]
      by_cases hjd : dest.val = j
      · simp only [hjd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        apply path i hi
        simpa only [← hjd] using hpath
      · simp only [hjd, ↓reduceIte] at he
        exact rel.probing j hj q v he i hi hpath

theorem hashed_insert {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (m : Map) (rel : HashedRel H s m)
    (p : host.SocketPair) (r : Usize) (fresh : p ∉ m.pairs) (room : m.length < H.val / 2) :
    ∃ s', host.index.Hashed.insert s p r = ok (true, s') ∧
      HashedRel H s' ((p, r) :: m) := by
  obtain ⟨pos, hp, hpv, hpb⟩ := home_slot_spec pow s p
  have small : (held s).length < H.val := by
    rw [rel.entries.length_eq]
    omega
  obtain ⟨j, hj, hempty⟩ := vacant_slot s small
  obtain ⟨dest, hd, hdempty, _, path, hcall⟩ := slot_insert_loop pow s p r H.val pos 0#usize hpb
    (by simp) ⟨j, hj, hempty, probeDistance_lt hpb hj⟩
  refine ⟨{ s with slots := s.slots.set dest (some (p, r)) }, ?_, ?_⟩
  · simp only [host.index.Hashed.insert, hp, bind_ok, hcall]
  · apply fill_relation s m rel p r fresh room dest hd hdempty
    simpa only [hpv] using path

/-- A total observation of a slot, vacant outside the array. -/
def slot {H : Usize} (s : host.index.Hashed H) (i : Nat) : Option (host.SocketPair × Usize) :=
  s.slots.val.getD i none

theorem slot_read {H : Usize} (s : host.index.Hashed H) (i : Nat) (hi : i < H.val) :
    slot s i = (s.slots.val[i]'(by simpa using hi)) := by
  simp [slot, List.getElem?_eq_getElem (by simpa using hi : i < s.slots.val.length)]

theorem slot_write {H : Usize} (s : host.index.Hashed H) (pos : Usize)
    (value : Option (host.SocketPair × Usize)) (i : Nat) (hi : i < H.val) :
    slot { s with slots := s.slots.set pos value } i =
      if pos.val = i then value else slot s i := by
  rw [slot_read _ i hi, slot_read s i hi]
  simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set]

theorem probeDistance_injective {n base i j : Nat} (hb : base < n) (hi : i < n) (hj : j < n) :
    probeDistance n base i = probeDistance n base j ↔ i = j := by
  unfold probeDistance
  split <;> split <;> omega

theorem probeDistance_rotate {n base pos : Nat} (hb : base < n) (hp : pos < n) :
    probeDistance n base ((pos + 1) % n) = (probeDistance n base pos + 1) % n := by
  have hn : 0 < n := by omega
  have hpos : (pos + 1) % n = if pos + 1 = n then 0 else pos + 1 := by
    split
    · simp_all
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hr := probeDistance_lt hb hp
  have hdist : (probeDistance n base pos + 1) % n =
      if probeDistance n base pos + 1 = n then 0 else probeDistance n base pos + 1 := by
    split
    · simp_all
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hpos, hdist]
  unfold probeDistance
  split <;> split <;> split <;> split <;> omega

/-- A path avoiding the empty base does not wrap in the order from that base. -/
theorem probeDistance_avoids {n base home j : Nat} (hb : base < n)
    (hh : home < n) (_hj : j < n) (hne : base ≠ j)
    (avoid : ¬ probeDistance n home base < probeDistance n home j) :
    0 < probeDistance n base home ∧
      probeDistance n base home ≤ probeDistance n base j := by
  unfold probeDistance at *
  split at avoid <;> split at avoid <;> split <;> split <;> omega

theorem probeDistance_order {n base home j i : Nat} (hb : base < n)
    (hh : home < n) (hj : j < n) (hi : i < n)
    (ordered : probeDistance n base home ≤ probeDistance n base j) :
    probeDistance n home i < probeDistance n home j ↔
      probeDistance n base home ≤ probeDistance n base i ∧
      probeDistance n base i < probeDistance n base j := by
  unfold probeDistance at *
  split at ordered <;> split at ordered <;>
    split <;> split <;> split <;> omega

theorem probeDistance_gap {n base home hole pos : Nat} (hb : base < n)
    (hh : home < n) (hhol : hole < n) (hp : pos < n)
    (ordered : probeDistance n base home ≤ probeDistance n base pos)
    (before : probeDistance n base hole < probeDistance n base pos) :
    probeDistance n hole pos ≤ probeDistance n home pos ↔
      probeDistance n base home ≤ probeDistance n base hole := by
  unfold probeDistance at *
  split at ordered <;> split at ordered <;>
    split at before <;> split <;> split <;> omega

/-- Masked machine subtraction is the forward cyclic distance. -/
theorem masked_distance (H : Usize) (pow : ∃ k, H.val = 2 ^ k)
    (mask : Usize) (mask_value : ∀ x : Usize, (x &&& mask).val = x.val % H.val)
    (pos start : Usize) (hp : pos.val < H.val) (hs : start.val < H.val) :
    (core.num.Usize.wrapping_sub pos start &&& mask).val =
      probeDistance H.val start.val pos.val := by
  have hbound := UScalar.hBounds H
  obtain ⟨k, hk⟩ := pow
  have hbits : k < UScalarTy.Usize.numBits :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa only [hk] using hbound)
  have dvd : H.val ∣ UScalar.size .Usize := by
    rw [hk, UScalar.size_def]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hsize : H.val ≤ UScalar.size .Usize := by
    rw [UScalar.size_def]
    omega
  have hz : UScalar.size .Usize % H.val = 0 := Nat.mod_eq_zero_of_dvd dvd
  have hz' : (UScalar.size .Usize - H.val) % H.val = 0 := by
    rw [← Nat.mod_eq_sub_mod hsize]
    exact hz
  rw [mask_value, core.num.Usize.wrapping_sub_val_eq, Nat.mod_mod_of_dvd _ dvd]
  unfold probeDistance
  split
  · have he : pos.val + (UScalar.size .Usize - start.val) =
        UScalar.size .Usize + (pos.val - start.val) := by omega
    rw [he, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  · have he : pos.val + (UScalar.size .Usize - start.val) =
        (UScalar.size .Usize - H.val) + (H.val + pos.val - start.val) := by omega
    rw [he, Nat.add_mod, hz', Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem home_slot_bound {H : Usize} (s : host.index.Hashed H) (p : host.SocketPair)
    (positive : 0 < H.val) : homeSlot s p < H.val := Nat.mod_lt _ positive

theorem ordered_probe {H : Usize} (s : host.index.Hashed H) (probe : ProbeInvariant s)
    (base : Nat) (hb : base < H.val) (empty : slot s base = none)
    (j : Nat) (hj : j < H.val) (p : host.SocketPair) (r : Usize)
    (entry : slot s j = some (p, r)) :
    0 < probeDistance H.val base (homeSlot s p) ∧
      probeDistance H.val base (homeSlot s p) ≤ probeDistance H.val base j ∧
      ∀ (i : Nat) (_hi : i < H.val),
        probeDistance H.val base (homeSlot s p) ≤ probeDistance H.val base i →
        probeDistance H.val base i < probeDistance H.val base j → slot s i ≠ none := by
  have hh := home_slot_bound s p (by omega)
  have hne : base ≠ j := by intro h; subst j; rw [empty] at entry; cases entry
  have avoid : ¬ probeDistance H.val (homeSlot s p) base <
      probeDistance H.val (homeSlot s p) j := by
    intro h
    apply probe j hj p r ((slot_read s j hj) ▸ entry) base hb h
    exact (slot_read s base hb) ▸ empty
  obtain ⟨positive, order⟩ := probeDistance_avoids hb hh hj hne avoid
  refine ⟨positive, order, ?_⟩
  intro i hi hlo hhi he
  apply probe j hj p r ((slot_read s j hj) ▸ entry) i hi
    ((probeDistance_order hb hh hj hi order).mpr ⟨hlo, hhi⟩)
  exact (slot_read s i hi) ▸ he

/-- Only the hole can interrupt a probe path, and only for entries still ahead. -/
structure RepairInvariant {H : Usize} (s : host.index.Hashed H)
    (base : Nat) (hole : Usize) (scan : Nat) : Prop where
  base_bound : base < H.val
  hole_bound : hole.val < H.val
  base_empty : slot s base = none
  hole_empty : slot s hole.val = none
  hole_before : probeDistance H.val base hole.val < scan
  scan_bound : scan ≤ H.val
  paths : ∀ (j : Nat) (_hj : j < H.val) (p : host.SocketPair) (r : Usize),
    slot s j = some (p, r) →
      0 < probeDistance H.val base (homeSlot s p) ∧
      probeDistance H.val base (homeSlot s p) ≤ probeDistance H.val base j ∧
      ∀ (i : Nat) (_hi : i < H.val),
        probeDistance H.val base (homeSlot s p) ≤ probeDistance H.val base i →
        probeDistance H.val base i < probeDistance H.val base j →
        slot s i ≠ none ∨ (i = hole.val ∧ scan ≤ probeDistance H.val base j)

theorem repair_finished {H : Usize} (s : host.index.Hashed H) (base : Nat)
    (hole : Usize) (scan : Nat) (repair : RepairInvariant s base hole scan)
    (pos : Usize) (hp : pos.val < H.val)
    (rank : probeDistance H.val base pos.val = scan % H.val) (empty : slot s pos.val = none) :
    ProbeInvariant s := by
  intro j hj p r entry i hi hpath
  have entry' : slot s j = some (p, r) := (slot_read s j hj).symm ▸ entry
  obtain ⟨_, order, paths⟩ := repair.paths j hj p r entry'
  have hh := home_slot_bound s p (by have := repair.base_bound; omega)
  obtain ⟨hlo, hhi⟩ := (probeDistance_order repair.base_bound hh hj hi order).mp hpath
  rcases paths i hi hlo hhi with filled | ⟨rfl, ahead⟩
  · simpa only [← slot_read s i hi] using filled
  · have hjrank := probeDistance_lt repair.base_bound hj
    have hscan : scan < H.val := by omega
    rw [Nat.mod_eq_of_lt hscan] at rank
    have hstart : probeDistance H.val base (homeSlot s p) ≤
        probeDistance H.val base pos.val := by have := repair.hole_before; omega
    by_cases eq : scan = probeDistance H.val base j
    · have heq : pos.val = j :=
        (probeDistance_injective repair.base_bound hp hj).mp (by omega)
      have : slot s pos.val = some (p, r) := by simpa only [heq] using entry'
      rw [empty] at this
      cases this
    · rcases paths pos.val hp hstart (by omega) with filled | ⟨same, _⟩
      · exact False.elim (filled empty)
      · have hrank : probeDistance H.val base pos.val =
            probeDistance H.val base hole.val := by rw [same]
        have := repair.hole_before
        omega

theorem repair_start {H : Usize} (s : host.index.Hashed H) (probe : ProbeInvariant s)
    (base : Nat) (hb : base < H.val) (empty : slot s base = none)
    (found : Usize) (hf : found.val < H.val) (p : host.SocketPair) (r : Usize)
    (entry : slot s found.val = some (p, r)) :
    RepairInvariant { s with slots := s.slots.set found none } base found
      (probeDistance H.val base found.val + 1) := by
  have hbase : found.val ≠ base := by intro h; rw [h, empty] at entry; cases entry
  refine ⟨hb, hf, ?_, ?_, by omega, ?_, ?_⟩
  · simpa only [slot_write _ _ _ _ hb, hbase, ↓reduceIte] using empty
  · simp only [slot_write _ _ _ _ hf, ↓reduceIte]
  · have := probeDistance_lt hb hf
    omega
  · intro j hj q v he
    rw [slot_write _ _ _ _ hj] at he
    by_cases hfj : found.val = j
    · simp only [hfj, ↓reduceIte] at he
      cases he
    · simp only [hfj, ↓reduceIte] at he
      obtain ⟨hpositive, horder, paths⟩ := ordered_probe s probe base hb empty j hj q v he
      refine ⟨hpositive, horder, ?_⟩
      intro i hi hlo hhi
      rw [slot_write _ _ _ _ hi]
      by_cases hfi : found.val = i
      · subst i
        exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl (by simpa only [hfi, ↓reduceIte] using paths i hi hlo hhi)

theorem repair_skip {H : Usize} (s : host.index.Hashed H) (base : Nat)
    (hole : Usize) (scan : Nat) (repair : RepairInvariant s base hole scan)
    (pos : Usize) (hp : pos.val < H.val) (rank : probeDistance H.val base pos.val = scan)
    (scan_bound : scan < H.val) (p : host.SocketPair) (r : Usize)
    (entry : slot s pos.val = some (p, r))
    (skip : probeDistance H.val base hole.val < probeDistance H.val base (homeSlot s p)) :
    RepairInvariant s base hole (scan + 1) := by
  refine { repair with
    hole_before := by have := repair.hole_before; omega
    scan_bound := by omega
    paths := ?_ }
  intro j hj q v he
  obtain ⟨positive, order, paths⟩ := repair.paths j hj q v he
  refine ⟨positive, order, ?_⟩
  intro i hi hlo hhi
  rcases paths i hi hlo hhi with filled | ⟨rfl, ahead⟩
  · exact Or.inl filled
  · refine Or.inr ⟨rfl, ?_⟩
    by_cases eq : probeDistance H.val base j = scan
    · have same : j = pos.val :=
        (probeDistance_injective repair.base_bound hj hp).mp (by omega)
      rw [same, entry] at he
      have keys : p = q := congrArg Prod.fst (Option.some.inj he)
      subst q
      omega
    · omega

theorem repair_move {H : Usize} (s : host.index.Hashed H) (base : Nat)
    (hole : Usize) (scan : Nat) (repair : RepairInvariant s base hole scan)
    (pos : Usize) (hp : pos.val < H.val) (rank : probeDistance H.val base pos.val = scan)
    (scan_bound : scan < H.val) (p : host.SocketPair) (r : Usize)
    (entry : slot s pos.val = some (p, r))
    (move : probeDistance H.val base (homeSlot s p) ≤ probeDistance H.val base hole.val) :
    RepairInvariant
      { s with slots := (s.slots.set pos none).set hole (some (p, r)) }
      base pos (scan + 1) := by
  let s' : host.index.Hashed H :=
    { s with slots := (s.slots.set pos none).set hole (some (p, r)) }
  have hb := repair.base_bound
  have hh := repair.hole_bound
  have before := repair.hole_before
  have hne : hole.val ≠ pos.val := by intro h; rw [h] at before; omega
  have ehome := (repair.paths pos.val hp p r entry).1
  have hholebase : hole.val ≠ base := by
    intro h
    rw [h, probeDistance_self] at move
    omega
  have hposbase : pos.val ≠ base := by
    intro h
    rw [h, repair.base_empty] at entry
    cases entry
  have writes (i : Nat) (hi : i < H.val) : slot s' i =
      if hole.val = i then some (p, r) else if pos.val = i then none else slot s i := by
    change slot { { s with slots := s.slots.set pos none } with
      slots := (s.slots.set pos none).set hole (some (p, r)) } i = _
    rw [slot_write _ _ _ _ hi, slot_write _ _ _ _ hi]
  have homes (q : host.SocketPair) : homeSlot s' q = homeSlot s q := rfl
  refine ⟨hb, hp, ?_, ?_, by omega, by omega, ?_⟩
  · change slot s' base = none
    simp only [writes base hb, hholebase, hposbase, ↓reduceIte, repair.base_empty]
  · change slot s' pos.val = none
    simp only [writes pos.val hp, hne, ↓reduceIte]
  · intro j hj q v he
    change slot s' j = some (q, v) at he
    change 0 < probeDistance H.val base (homeSlot s' q) ∧
      probeDistance H.val base (homeSlot s' q) ≤ probeDistance H.val base j ∧ _
    rw [homes]
    rw [writes j hj] at he
    by_cases holej : hole.val = j
    · simp only [holej, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨ehome, by simpa only [← holej] using move, ?_⟩
      intro i hi hlo hhi
      change slot s' i ≠ none ∨ _
      have holei : hole.val ≠ i := by intro h; rw [← h, ← holej] at hhi; omega
      have posi : pos.val ≠ i := by
        intro h
        rw [← h, ← holej] at hhi
        omega
      have ipos : probeDistance H.val base i < probeDistance H.val base pos.val := by
        rw [← holej] at hhi
        omega
      rcases (repair.paths pos.val hp p r entry).2.2 i hi hlo ipos with filled | ⟨same, _⟩
      · exact Or.inl (by simpa only [writes i hi, holei, posi, ↓reduceIte] using filled)
      · exact False.elim (holei same.symm)
    · simp only [holej, ↓reduceIte] at he
      by_cases posj : pos.val = j
      · simp only [posj, ↓reduceIte] at he
        cases he
      · simp only [posj, ↓reduceIte] at he
        obtain ⟨positive, order, paths⟩ := repair.paths j hj q v he
        refine ⟨positive, order, ?_⟩
        intro i hi hlo hhi
        change slot s' i ≠ none ∨ _
        by_cases holei : hole.val = i
        · exact Or.inl (by simp only [writes i hi, holei, ↓reduceIte, ne_eq,
            reduceCtorEq, not_false_eq_true])
        · by_cases posi : pos.val = i
          · exact Or.inr ⟨posi.symm, by rw [← posi] at hhi; omega⟩
          · rcases paths i hi hlo hhi with filled | ⟨same, _⟩
            · exact Or.inl (by simpa only [writes i hi, holei, posi, ↓reduceIte] using filled)
            · exact False.elim (holei same.symm)

theorem clear_permutation {α : Type} (slots : List (Option α)) (j : Nat) (e : α)
    (hj : j < slots.length) (entry : slots[j] = some e) :
    (e :: (slots.set j none).filterMap id).Perm (slots.filterMap id) := by
  induction slots generalizing j with
  | nil => simp at hj
  | cons o slots ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at entry
      subst o
      simp
    | succ j =>
      have hjs : j < slots.length := by simpa using hj
      have he : slots[j] = some e := by simpa using entry
      have hperm := ih j hjs he
      cases o with
      | none => simpa using hperm
      | some x =>
        simpa using (List.Perm.swap x e ((slots.set j none).filterMap id)).trans
          (List.Perm.cons x hperm)

theorem shift_permutation {H : Usize} (s : host.index.Hashed H) (hole pos : Usize)
    (hh : hole.val < H.val) (hp : pos.val < H.val) (hne : hole.val ≠ pos.val)
    (empty : slot s hole.val = none) (entry : slot s pos.val = some (p, r)) :
    (held { s with slots := (s.slots.set pos none).set hole (some (p, r)) }).Perm (held s) := by
  let s₁ : host.index.Hashed H := { s with slots := s.slots.set pos none }
  have hempty : slot s₁ hole.val = none := by
    simpa only [s₁, slot_write _ _ _ _ hh, Ne.symm hne, ↓reduceIte] using empty
  have fill := fill_permutation s₁.slots.val hole.val (by simpa using hh)
    ((slot_read s₁ hole.val hh) ▸ hempty) (p, r)
  have clear := clear_permutation s.slots.val pos.val (p, r) (by simpa using hp)
    ((slot_read s pos.val hp) ▸ entry)
  simp only [s₁, Aeneas.Std.Array.set_val_eq] at fill
  simpa only [held, Aeneas.Std.Array.set_val_eq] using fill.trans clear

theorem array_borrow {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by simpa using hi), fun x => a.set i x) := by
  simp only [Array.index_mut_usize, Bind.bind, array_read a i hi, bind_ok]

theorem bounded_increment (H x : Usize) (hx : x.val < H.val) :
    ∃ y, x + 1#usize = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨y, hy, hv⟩ := ok_of_spec (Usize.add_spec (x := x) (y := 1#usize) (by scalar_tac))
  exact ⟨y, hy, by simpa using hv⟩

/-- Backward shifting preserves all entries and restores every probe path. -/
theorem slot_remove_loop {H : Usize} (pow : ∃ k, H.val = 2 ^ k) :
    ∀ (left : Nat) (s : host.index.Hashed H) (hole pos moved : Usize) (base scan : Nat),
      RepairInvariant s base hole scan → pos.val < H.val →
      probeDistance H.val base pos.val = scan % H.val → moved.val < scan →
      moved.val + left = H.val →
      ∃ a, host.index.Hashed.remove_loop s.k0 s.k1 s.slots hole pos moved = ok a ∧
        (held { s with slots := a }).Perm (held s) ∧
        ProbeInvariant { s with slots := a } := by
  intro left
  induction left with
  | zero =>
    intro s hole pos moved base scan repair hp rank hm ht
    have := repair.scan_bound
    omega
  | succ left ih =>
    intro s hole pos moved base scan repair hp rank hm ht
    have hy : moved < H := by rw [UScalar.lt_equiv]; omega
    cases entry : slot s pos.val with
    | none =>
      refine ⟨s.slots, ?_, List.Perm.refl _, ?_⟩
      · rw [host.index.Hashed.remove_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, ← slot_read s pos.val hp, entry, bind_ok]
      · exact repair_finished s base hole scan repair pos hp rank entry
    | some e =>
      obtain ⟨p, r⟩ := e
      have hb := repair.base_bound
      have hh := repair.hole_bound
      have hs : scan < H.val := by
        by_contra hnot
        have eq : scan = H.val := by have := repair.scan_bound; omega
        have hz : probeDistance H.val base pos.val = 0 := by simpa only [eq, Nat.mod_self] using rank
        have same : base = pos.val := (probeDistance_eq_zero hb hp).mp hz
        have : slot s pos.val = none := by simpa only [same] using repair.base_empty
        rw [this] at entry
        cases entry
      have rank' : probeDistance H.val base pos.val = scan := by
        simpa only [Nat.mod_eq_of_lt hs] using rank
      obtain ⟨start, hhome, hstart, hsb⟩ := home_slot_spec pow s p
      obtain ⟨mask, hmask, maskval⟩ := slot_mask H pow
      let distance := core.num.Usize.wrapping_sub pos start &&& mask
      let gap := core.num.Usize.wrapping_sub pos hole &&& mask
      have hdistance : distance.val = probeDistance H.val (homeSlot s p) pos.val := by
        simpa only [distance, hstart] using masked_distance H pow mask maskval pos start hp hsb
      have hgap : gap.val = probeDistance H.val hole.val pos.val :=
        masked_distance H pow mask maskval pos hole hp hh
      have order := (repair.paths pos.val hp p r entry).2.1
      have hhomebound := home_slot_bound s p (by omega)
      have before : probeDistance H.val base hole.val < probeDistance H.val base pos.val := by
        have := repair.hole_before
        omega
      have condition : gap ≤ distance ↔
          probeDistance H.val base (homeSlot s p) ≤ probeDistance H.val base hole.val := by
        rw [UScalar.le_equiv, hgap, hdistance]
        exact probeDistance_gap hb hhomebound hh hp order before
      obtain ⟨next, hnext, hnval, hnb⟩ := after_slot_spec H pow pos hp
      obtain ⟨moved', hmoved, hmval⟩ := bounded_increment H moved ((UScalar.lt_equiv _ _).mp hy)
      have nextRank : probeDistance H.val base next.val = (scan + 1) % H.val := by
        rw [hnval, probeDistance_rotate hb hp, rank']
      have nextMoved : moved'.val < scan + 1 := by omega
      have nextTries : moved'.val + left = H.val := by omega
      by_cases move : probeDistance H.val base (homeSlot s p) ≤ probeDistance H.val base hole.val
      · let shifted : host.index.Hashed H :=
          { s with slots := (s.slots.set pos none).set hole (some (p, r)) }
        have hrepair : RepairInvariant shifted base pos (scan + 1) :=
          repair_move s base hole scan repair pos hp rank' hs p r entry move
        obtain ⟨a, hcall, hperm, hprobe⟩ := ih shifted pos next moved' base (scan + 1)
          hrepair hnb nextRank nextMoved nextTries
        have hne : hole.val ≠ pos.val := by intro h; rw [h] at before; omega
        refine ⟨a, ?_, hperm.trans (shift_permutation s hole pos hh hp hne repair.hole_empty entry), hprobe⟩
        rw [host.index.Hashed.remove_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, ← slot_read s pos.val hp, entry,
          bind_ok, Aeneas.Std.uncurry, hhome, lift, hmask]
        have cond : gap ≤ distance := condition.mpr move
        simp only [gap, distance] at cond
        simp only [cond, ↓reduceIte, array_borrow _ _ hp, ← slot_read s pos.val hp,
          entry, bind_ok, Aeneas.Std.uncurry, core.option.Option.take,
          array_write _ _ _ hh, hnext, hmoved]
        exact hcall
      · have hrepair := repair_skip s base hole scan repair pos hp rank' hs p r entry (by omega)
        obtain ⟨a, hcall, hperm, hprobe⟩ := ih s hole next moved' base (scan + 1)
          hrepair hnb nextRank nextMoved nextTries
        refine ⟨a, ?_, hperm, hprobe⟩
        rw [host.index.Hashed.remove_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, ← slot_read s pos.val hp, entry,
          bind_ok, Aeneas.Std.uncurry, hhome, lift, hmask]
        have cond : ¬ gap ≤ distance := fun h => move (condition.mp h)
        simp only [gap, distance] at cond
        simp only [cond, ↓reduceIte, hnext, hmoved, bind_ok]
        exact hcall

theorem map_filter_distinct {m : Map} (distinct : m.pairs.Nodup) (p : host.SocketPair) :
    (Map.pairs (m.filter (fun e => e.1 ≠ p))).Nodup := by
  exact List.Nodup.sublist ((List.filter_sublist).map _) distinct

theorem map_mem_of_row {m : Map} {p : host.SocketPair} {r : Usize}
    (row : m.row p = some r) : (p, r) ∈ m := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp row
  rw [eq]
  simp

theorem map_filter_row (m : Map) (distinct : m.pairs.Nodup) (p q : host.SocketPair) :
    Map.row (m.filter (fun e => e.1 ≠ p)) q = if q = p then none else m.row q := by
  have nd := map_filter_distinct distinct p
  by_cases hqp : q = p
  · subst q
    rw [ite_eq_left rfl]
    apply map_row_none
    intro r hr
    have := (List.mem_filter.mp hr).2
    simp at this
  · rw [ite_eq_right hqp]
    cases row : m.row q with
    | none =>
      apply map_row_none
      intro r hr
      have hmem := (List.mem_filter.mp hr).1
      have hs := map_row_of_mem distinct hmem
      rw [row] at hs
      cases hs
    | some r =>
      apply map_row_of_mem nd
      exact List.mem_filter.mpr ⟨map_mem_of_row row, by simpa using hqp⟩

theorem deletion_entries {H : Usize} (s : host.index.Hashed H) (m : Map)
    (rel : HashedRel H s m) (found : Usize) (hf : found.val < H.val)
    (p : host.SocketPair) (r : Usize) (entry : slot s found.val = some (p, r)) :
    (held { s with slots := s.slots.set found none }).Perm
      (m.filter (fun e => e.1 ≠ p)) := by
  let cleared : host.index.Hashed H := { s with slots := s.slots.set found none }
  have hclear : ((p, r) :: held cleared).Perm m := by
    have perm := clear_permutation s.slots.val found.val (p, r) (by simpa using hf)
      ((slot_read s found.val hf) ▸ entry)
    have pc : ((p, r) :: held cleared).Perm (held s) := by
      simpa only [held, cleared, Aeneas.Std.Array.set_val_eq] using perm
    exact pc.trans rel.entries
  have nd : (((p, r) :: held cleared).map Prod.fst).Nodup :=
    (hclear.map Prod.fst).nodup_iff.mpr rel.distinct
  have absent : p ∉ (held cleared).pairs := (List.nodup_cons.mp nd).1
  have hfilter : (held cleared).filter (fun e => e.1 ≠ p) = held cleared := by
    apply List.filter_eq_self.mpr
    intro e he
    apply decide_eq_true
    intro eq
    exact absent (List.mem_map.mpr ⟨e, he, eq⟩)
  have filtered := hclear.filter (fun e => decide (e.1 ≠ p))
  simpa only [List.filter_cons, ne_self_iff_false, decide_false, Bool.false_eq_true,
    ↓reduceIte, hfilter] using filtered

theorem hashed_remove {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (m : Map) (rel : HashedRel H s m) (p : host.SocketPair) :
    ∃ s' m', host.index.Hashed.remove s p = ok s' ∧ HashedRel H s' m' ∧
      m'.pairs.Nodup ∧ (∀ q, m'.row q = if q = p then none else m.row q) ∧
      m'.length = (m.filter (fun e => e.1 ≠ p)).length := by
  obtain ⟨found, hf, search⟩ := slot_search pow s rel.probing p
  have nd := map_filter_distinct rel.distinct p
  have rows := map_filter_row m rel.distinct p
  cases found with
  | none =>
    have hfilter : m.filter (fun e => e.1 ≠ p) = m := by
      apply List.filter_eq_self.mpr
      intro e he
      apply decide_eq_true
      intro eq
      obtain ⟨q, r⟩ := e
      change q = p at eq
      subst q
      obtain ⟨j, hj, entry⟩ := (held_mem_iff s (p, r)).mp (rel.entries.mem_iff.mpr he)
      exact search j hj r entry
    refine ⟨s, m.filter (fun e => e.1 ≠ p), ?_, hfilter.symm ▸ rel, nd, rows, rfl⟩
    simp only [host.index.Hashed.remove, hf, bind_ok]
  | some found =>
    obtain ⟨hfound, r, entry⟩ := search
    have entry' : slot s found.val = some (p, r) := (slot_read s found.val hfound).symm ▸ entry
    have positive : 0 < H.val := by obtain ⟨k, hk⟩ := pow; rw [hk]; positivity
    have small : (held s).length < H.val := by
      rw [rel.entries.length_eq]
      have := rel.capacity
      omega
    obtain ⟨base, hb, hbase⟩ := vacant_slot s small
    have hbase' : slot s base = none := (slot_read s base hb).symm ▸ hbase
    let cleared : host.index.Hashed H := { s with slots := s.slots.set found none }
    have repair := repair_start s rel.probing base hb hbase' found hfound p r entry'
    obtain ⟨pos, hpos, hpval, hpb⟩ := after_slot_spec H pow found hfound
    have rank : probeDistance H.val base pos.val =
        (probeDistance H.val base found.val + 1) % H.val := by
      rw [hpval, probeDistance_rotate hb hfound]
    obtain ⟨a, hcall, hperm, hprobe⟩ := slot_remove_loop pow H.val cleared found pos 0#usize base
      (probeDistance H.val base found.val + 1) repair hpb rank (by simp) (by simp)
    let result : host.index.Hashed H := { s with slots := a }
    refine ⟨result, m.filter (fun e => e.1 ≠ p), ?_, ?_, nd, rows, rfl⟩
    · simp only [host.index.Hashed.remove, hf, bind_ok, array_borrow _ _ hfound,
        Aeneas.Std.uncurry, core.option.Option.take, hpos]
      rw [hcall, bind_ok]
    · refine ⟨hperm.trans (deletion_entries s m rel found hfound p r entry'), nd, ?_, hprobe⟩
      exact (List.length_filter_le _ _).trans rel.capacity

/-- The host index implements the finite map through all four operations. -/
theorem hashed_refines (H : Usize) (pow : ∃ k, H.val = 2 ^ k) :
    Refines (host.index.Hashed.empty H) host.index.Hashed.find host.index.Hashed.insert
      host.index.Hashed.remove (H.val / 2) (HashedRel H) where
  empty := hashed_empty H pow
  nodup := fun _ _ rel => rel.distinct
  find := fun s m p rel => hashed_find pow s m rel p
  insert := fun s m p r rel fresh room => hashed_insert pow s m rel p r fresh room
  remove := fun s m p rel => hashed_remove pow s m rel p

#print axioms hashed_refines

end TcpHostProofs
