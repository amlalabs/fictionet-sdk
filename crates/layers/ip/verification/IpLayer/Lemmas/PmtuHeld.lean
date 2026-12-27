import IpLayer.Lemmas.Pmtu6Records
import IpLayer.Lemmas.Pmtu4Cache

/-! # The learned path MTUs as they stand at a time

A learned estimate holds until its expiry (`holds4`, `holds6Spec`). The RFC
state keeps the records that hold at the host's clock: `ipv4CacheAt` for IPv4,
`pmtuPaths (held6 …)` for IPv6. When the clock moves on, the records that
expired in between are the ones `Whole.Ev.age` forgets (`keep4At`, `keep6At`). -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerPmtu

/-- The IPv6 entries `t` as they stand at `now` under `expiry`: one that has
expired reads as empty. -/
def held6 (now : Nat) (expiry : U64) (t : List Pmtu6) : List Pmtu6 :=
  t.map fun e => if e.mtu.val ≠ 0 ∧ now - e.too_big_at.val < expiry.val then e else none6

/-- Whether an IPv6 record still holds at `now` under `expiry`. -/
def keep6At (now : Nat) (expiry : U64) (e : PathEntry) : Bool :=
  match e.tooBigAt with
  | some x => decide (now - x < expiry.val)
  | none => true

/-- Whether IPv4 bucket `i` of `entries` still holds at `now` under `expiry`. -/
def keep4At (entries : Slice PathMtu4) (now : Nat) (expiry : U64) (i : Nat) : Bool :=
  match entries.val[i]? with
  | some row => decide (now - row.set_at.val < expiry.val)
  | none => true

theorem ipv4CacheAt_eq_N (entries : Slice PathMtu4) (count : Nat) (now expiry : U64) :
    ipv4CacheAt entries count now expiry = ipv4CacheAtN entries count now.val expiry := rfl

/-- The cache's tagged estimates, without when each last got a Datagram Too Big. -/
def estimates4 (c : Whole.Pmtu4Cache) : Whole.Pmtu4Cache := { c with tooBigAt := fun _ => none }

theorem limit_estimates4 (c : Whole.Pmtu4Cache) (link : Nat) (d : BitVec 32) :
    (estimates4 c).limit link d = c.limit link d := rfl

theorem estimates4_keep (c : Whole.Pmtu4Cache) (keep : Nat → Bool) :
    estimates4 (c.keep keep) = (estimates4 c).keep keep := rfl

/-- `learn` reads no time: learning in a cache with other times gives the same estimates. -/
theorem learn_tooBigAt (c : Whole.Pmtu4Cache) (f : Nat → Option Nat) (link : Nat) (d : BitVec 32)
    (r total header : Nat) :
    ({ c with tooBigAt := f } : Whole.Pmtu4Cache).learn link d r total header =
      { c.learn link d r total header with tooBigAt := f } := by
  let refreshed : Whole.Pmtu4Cache := { c with tooBigAt := f }
  have hlimit : refreshed.limit link d = c.limit link d := rfl
  have hlower (m : Nat) : refreshed.lower link d m = { c.lower link d m with tooBigAt := f } := by
    have hcandidate : refreshed.candidate link d m = c.candidate link d m := rfl
    unfold Whole.Pmtu4Cache.lower
    rw [hlimit, hcandidate]
    change (if _ then _ else refreshed) = { (if _ then _ else c) with tooBigAt := f }
    split <;> rfl
  change refreshed.learn link d r total header = _
  unfold Whole.Pmtu4Cache.learn
  simp only [hlimit]
  split
  · rfl
  · split
    · apply hlower
    · split
      · apply hlower
      · rfl

/-- The estimates `learnAt` leaves are the ones `learn` leaves. -/
theorem estimates4_learnAt (c : Whole.Pmtu4Cache) (link : Nat) (d : BitVec 32) (r total header now : Nat) :
    estimates4 (c.learnAt link d r total header now) = (estimates4 c).learn link d r total header := by
  unfold estimates4
  rw [learn_tooBigAt]
  rfl

/-- When `learnAt` restarts a bucket's time. -/
theorem learnAt_tooBigAt (c : Whole.Pmtu4Cache) (link : Nat) (d : BitVec 32) (r total header now i : Nat) :
    (c.learnAt link d r total header now).tooBigAt i =
      if c.count ≠ 0 ∧ i = c.slot d ∧
          ((c.learnAt link d r total header now).entry i).any (fun e => e.1 == d) = true ∧
          (c.named link d r total header).any (c.reaches link d) = true
      then some now else c.tooBigAt i := rfl

/-- A report naming no MTU restarts no time. -/
theorem learnAt_tooBigAt_of_none {c : Whole.Pmtu4Cache} {link : Nat} {d : BitVec 32}
    {r total header : Nat} (now : Nat) (h : c.named link d r total header = none) :
    (c.learnAt link d r total header now).tooBigAt = c.tooBigAt := by
  funext i
  rw [learnAt_tooBigAt, h]
  simp

/-- Each IPv4 bucket the native entries hold at `aged` got its last Datagram Too Big, as
`cache` records it, at least five minutes before the native entry expires (RFC 1191 3). -/
def Times4 (entries : Slice PathMtu4) (count aged : Nat) (expiry : U64) (cache : Whole.Pmtu4Cache) :
    Prop :=
  ∀ i row, (entries.val.take count)[i]? = some row → row.mtu ≠ 0#u16 →
    aged - row.set_at.val < expiry.val →
    ∃ t, cache.tooBigAt i = some t ∧ t + 300000 ≤ row.set_at.val + expiry.val

/-- With nothing learned, every time record holds. -/
theorem times4_of_unlearned {entries : Slice PathMtu4} {count aged : Nat} {expiry : U64}
    {cache : Whole.Pmtu4Cache} (h : ∀ row ∈ entries.val, row.mtu = 0#u16) :
    Times4 entries count aged expiry cache := by
  intro i row hrow hne
  exact absurd (h row (List.mem_of_mem_take (List.mem_of_getElem? hrow))) hne

/-- Later, the buckets still held are a subset of those held before. -/
theorem times4_later {entries : Slice PathMtu4} {count a b : Nat} {expiry : U64}
    {cache : Whole.Pmtu4Cache} (hab : a ≤ b) (h : Times4 entries count a expiry cache) :
    Times4 entries count b expiry cache :=
  fun i row hrow hne hheld => h i row hrow hne (by omega)

theorem held6_length (now : Nat) (expiry : U64) (t : List Pmtu6) : (held6 now expiry t).length = t.length := by
  simp [held6]

/-- Slot `i` of the entries as they stand at `now`. -/
theorem slot_held6 (now expiry : U64) (t : List Pmtu6) (i : Nat) :
    slot (held6 now.val expiry t) i =
      if holds6Spec (slot t i) now expiry then slot t i else none6 := by
  unfold slot held6
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t[i]? with
  | none => simp [holds6Spec, none6]
  | some e =>
    simp only [Option.map_some, Option.getD_some, holds6Spec]
    exact if_congr Iff.rfl rfl rfl

/-- With nothing learned, the entries read the same at every time. -/
theorem pmtuPathsFrom_held6_of_unlearned {now : Nat} {expiry : U64} :
    ∀ (t : List Pmtu6) (j : Nat), (∀ e ∈ t, e.mtu.val = 0) →
      pmtuPathsFrom j (held6 now expiry t) = pmtuPathsFrom j t
  | [], _, _ => by simp [held6, pmtuPathsFrom]
  | e :: t, j, h => by
    have he : e.mtu.val = 0 := h e (List.mem_cons_self ..)
    have ih := pmtuPathsFrom_held6_of_unlearned (now := now) (expiry := expiry) t (j + 1) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [held6, List.map_cons] at ih ⊢
    have hn : ¬ (e.mtu.val ≠ 0 ∧ now - e.too_big_at.val < expiry.val) := fun hh => hh.1 he
    simp only [pmtuPathsFrom, hn, ↓reduceIte]
    rw [ih]
    simp [entryOf, none6, he]

theorem pmtuPaths_held6_of_unlearned {now : Nat} {expiry : U64} (t : List Pmtu6) (h : ∀ e ∈ t, e.mtu.val = 0) :
    pmtuPaths (held6 now expiry t) = pmtuPaths t :=
  pmtuPathsFrom_held6_of_unlearned t 0 h

/-- A record of `held6` at `a` that holds no longer at a later `b` is the one
`keep6At b` drops, and the records of `held6` at `b` are the rest. -/
theorem pmtuPathsFrom_held6_age {a b : Nat} {expiry : U64} (hab : a ≤ b) :
    ∀ (t : List Pmtu6) (j : Nat),
      pmtuPathsFrom j (held6 b expiry t) = (pmtuPathsFrom j (held6 a expiry t)).filter (keep6At b expiry)
  | [], _ => by simp [held6, pmtuPathsFrom]
  | e :: t, j => by
    have ih := pmtuPathsFrom_held6_age (expiry := expiry) hab t (j + 1)
    simp only [held6, List.map_cons] at ih ⊢
    simp only [pmtuPathsFrom, List.filter_append]
    rw [← ih]
    congr 1
    by_cases hb : e.mtu.val ≠ 0 ∧ b - e.too_big_at.val < expiry.val
    · have ha : e.mtu.val ≠ 0 ∧ a - e.too_big_at.val < expiry.val := ⟨hb.1, by have := hb.2; omega⟩
      simp [ha, hb, entryOf, keep6At]
    · by_cases ha : e.mtu.val ≠ 0 ∧ a - e.too_big_at.val < expiry.val
      · have hlate : ¬ b - e.too_big_at.val < expiry.val := fun h => hb ⟨ha.1, h⟩
        simp [ha, entryOf, keep6At, hlate, none6]
      · simp [ha, hb, entryOf, none6]

theorem pmtuPaths_held6_age {a b : Nat} {expiry : U64} (hab : a ≤ b) (t : List Pmtu6) :
    pmtuPaths (held6 b expiry t) = (pmtuPaths (held6 a expiry t)).filter (keep6At b expiry) :=
  pmtuPathsFrom_held6_age hab t 0

/-- Every record `keep6At b` drops is an IPv6 one whose last Packet Too Big
was at least `expiry` before `b`: with `expiry` at least five minutes, its
path may increase (RFC 8201 4). -/
theorem keep6At_dropped {now : Nat} {expiry : U64} (floor : 300000 ≤ expiry.val) :
    ∀ (t : List Pmtu6) (j : Nat) (e : PathEntry), e ∈ pmtuPathsFrom j t →
      keep6At now expiry e = false →
      e.key.ipv6 = true ∧ Ipv6PmtuIncreaseAllowed now e.tooBigAt := by
  intro t j e he hdrop
  obtain ⟨i, -, -, hx⟩ := mem_pmtuPathsFrom t j he
  unfold entryOf at hx
  split at hx
  · cases hx
  · cases hx
    refine ⟨rfl, ?_⟩
    intro x hxe
    simp only [Option.some.injEq] at hxe
    subst hxe
    simp only [keep6At, decide_eq_false_iff_not, Nat.not_lt] at hdrop
    omega

/-- The IPv4 cache at a later `b` is the cache at `a` with the buckets that
expired in between emptied. -/
theorem ipv4CacheAtN_age {a b : Nat} (hab : a ≤ b) (entries : Slice PathMtu4)
    (count : Nat) (expiry : U64) :
    ipv4CacheAtN entries count b expiry =
      Whole.Pmtu4Cache.keep (ipv4CacheAtN entries count a expiry) (keep4At entries b expiry) := by
  simp only [ipv4CacheAtN, Whole.Pmtu4Cache.keep]
  congr 1 <;> funext i <;> by_cases hi : i < count
  all_goals first
  | rw [List.getElem?_take_of_lt hi]
    cases hrow : entries.val[i]? with
    | none => simp [keep4At, hrow]
    | some row =>
      by_cases hb : b - row.set_at.val < expiry.val
      · have ha : a - row.set_at.val < expiry.val := by omega
        simp [keep4At, hrow, ha, hb]
      · simp [keep4At, hrow, hb]
  | have hnone : (entries.val.take count)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_take]
      omega
    simp [hnone]

/-- Every IPv4 bucket `keep4At b` empties that the cache holds got its last Datagram Too Big
at least five minutes before `b`: its destination may increase (RFC 1191 3). -/
theorem keep4At_dropped {entries : Slice PathMtu4} {count aged now : Nat} {expiry : U64}
    {cache : Whole.Pmtu4Cache}
    (est : estimates4 cache = ipv4CacheAtN entries count aged expiry)
    (times : Times4 entries count aged expiry cache) (i : Nat)
    (hdrop : keep4At entries now expiry i = false) (hsome : (cache.entry i).isSome = true) :
    Ipv4PmtuIncreaseAllowed now (cache.tooBigAt i) none := by
  have hentry : cache.entry i = (ipv4CacheAtN entries count aged expiry).entry i := by
    rw [← est]; rfl
  rw [hentry] at hsome
  simp only [ipv4CacheAtN] at hsome
  cases hrow : (entries.val.take count)[i]? with
  | none => rw [hrow] at hsome; simp at hsome
  | some row =>
    rw [hrow] at hsome
    have hfull : entries.val[i]? = some row := by
      by_cases hi : i < count
      · rwa [List.getElem?_take_of_lt hi] at hrow
      · have hnone : (entries.val.take count)[i]? = none := by
          apply List.getElem?_eq_none
          rw [List.length_take]
          omega
        rw [hnone] at hrow
        cases hrow
    by_cases hlive : row.mtu ≠ 0#u16 ∧ aged - row.set_at.val < expiry.val
    · obtain ⟨t, ht, hle⟩ := times i row hrow hlive.1 hlive.2
      simp only [keep4At, hfull, decide_eq_false_iff_not, Nat.not_lt] at hdrop
      refine ⟨fun x hx => ?_, fun x hx => by cases hx⟩
      rw [ht, Option.some.injEq] at hx
      subst hx
      have := hlive.2
      omega
    · simp at hsome
      exact absurd ⟨fun h => hsome.1 (by simp [h]), hsome.2⟩ hlive

end IpLayerPmtu
