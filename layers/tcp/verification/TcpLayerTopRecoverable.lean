import RfcFormTcpHost
import TcpProtoSpec.ResetProgress

/-! # Recoverability of a TCP host log: the delete step through `HostReads`

The shared recoverability lemma (board 18:06, owned by the `tcp-p4-timers`
unit) finishes a host log by draining the owed resets and reports and then
deleting every live connection (`rfc/tcp` `Progress.never_stuck`). This
module proves the host half of one deletion: appending the deletion entry
`.wire (.closed t cause)` to the last connection log of a record keeps the
host reading (`HostReads`), given what the connection's own rules say of the
extended log (`Inc.Ok`, `IncReopens`), which the endpoint half supplies.

* `hostReads_close`: one record's live connection log, extended by its
  deletion at a time `t` no earlier than any event of the log, is read by
  the same `cs` with that log extended.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.Lookup

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {Message : Type}

/-! ## The deletion entry -/

/-- The deletion of a connection at `t` with `cause`, as a connection event. -/
def closeEv (t : Nat) (cause : CloseCause) : Ev Message := .entry (.wire (.closed t cause))

/-- The deletion as a record's event: it names no pair and opens nothing. -/
def closeTag (t : Nat) (cause : CloseCause) : Tagged Message :=
  { pair := none, opens := none, ev := closeEv t cause }

/-- A connection log with one more event of its own. -/
def extendLast (c : Inc Message) (e : Ev Message) : Inc Message :=
  { c with own := c.own ++ [e] }

/-- How many of the record's own events the logs `cs` hold. -/
def total (cs : List (Inc Message)) : Nat := ((cs.map fun c => c.own).flatten).length

theorem total_nil : total ([] : List (Inc Message)) = 0 := rfl

theorem total_cons (a : Inc Message) (cs : List (Inc Message)) :
    total (a :: cs) = a.own.length + total cs := by
  simp [total]

theorem total_append (xs ys : List (Inc Message)) : total (xs ++ ys) = total xs + total ys := by
  simp [total]

/-! ## Lists of host events -/

theorem names_append (l₁ l₂ : List (HostEv Message)) :
    names (l₁ ++ l₂) = names l₁ ++ names l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [names, ih]

theorem subLog_append (n : Nat) (l₁ l₂ : List (HostEv Message)) :
    subLog n (l₁ ++ l₂) = subLog n l₁ ++ subLog n l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn m x => by_cases h : m = n <;> simp [subLog, h, ih]
    | _ => simp [subLog, ih]

theorem subLog_conn (n nm : Nat) (x : Tagged Message) :
    subLog n [HostEv.conn nm x] = if nm = n then [x] else [] := by
  by_cases h : nm = n <;> simp [subLog, h]

theorem mem_subLog {n : Nat} {y : Tagged Message} :
    ∀ {L : List (HostEv Message)}, y ∈ subLog n L → HostEv.conn n y ∈ L
  | [], h => by simp [subLog] at h
  | e :: rest, h => by
    cases e with
    | conn m x =>
      by_cases hm : m = n
      · subst hm
        simp only [subLog, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_subLog h)
      · simp only [subLog, hm, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (mem_subLog h)
    | _ =>
      simp only [subLog] at h
      exact List.mem_cons_of_mem _ (mem_subLog h)

theorem subLog_of_mem {n : Nat} {y : Tagged Message} :
    ∀ {L : List (HostEv Message)}, HostEv.conn n y ∈ L → y ∈ subLog n L
  | [], h => by cases h
  | e :: rest, h => by
    rcases List.mem_cons.1 h with rfl | hr
    · simp [subLog]
    · cases e with
      | conn m z =>
        by_cases hm : m = n
        · simp only [subLog, hm, ↓reduceIte]; exact List.mem_cons_of_mem _ (subLog_of_mem hr)
        · simp only [subLog, hm, ↓reduceIte]; exact subLog_of_mem hr
      | _ => simp only [subLog]; exact subLog_of_mem hr

theorem subLog_take_length_le (n : Nat) (L : List (HostEv Message)) (i : Nat) :
    (subLog n (L.take i)).length ≤ (subLog n L).length := by
  conv_rhs => rw [← List.take_append_drop i L, subLog_append]
  simp

theorem awaitsAt_close (n nm t : Nat) (cause : CloseCause) (L : List (HostEv Message)) :
    awaitsAt n (L ++ [HostEv.conn nm (closeTag t cause)]) = awaitsAt n L := by
  unfold awaitsAt
  rw [subLog_append, subLog_conn]
  split
  · simp [List.filterMap_append, closeTag, closeEv, Ev.isOpen]
  · simp

/-! ## Connection logs -/

theorem entries_append (a b : List (Ev Message)) : entries (a ++ b) = entries a ++ entries b := by
  induction a with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

theorem proto_extend (c : Inc Message) (t : Nat) (cause : CloseCause) :
    (extendLast c (closeEv t cause)).toConn.proto = c.toConn.proto ++ [.closed t cause] := by
  unfold Conn.proto Conn.log extendLast
  simp [← List.append_assoc, entries_append, entries, closeEv, proj, List.filterMap_append,
    Entry.event?]

theorem ended_extend (c : Inc Message) (t : Nat) (cause : CloseCause) :
    ended (extendLast c (closeEv t cause)).toConn.proto = true := by
  rw [proto_extend, ResetProgress.ended_append]
  simp

theorem incAt_append :
    ∀ (pre rest : List (Inc Message)) (k : Nat),
      incAt (pre ++ rest) k = if k < total pre then incAt pre k else incAt rest (k - total pre)
  | [], rest, k => by simp [total, incAt]
  | a :: pre, rest, k => by
    rw [List.cons_append, total_cons]
    simp only [incAt]
    by_cases h : k < a.own.length
    · have h2 : k < a.own.length + total pre := by omega
      simp [h, h2]
    · simp only [h, ↓reduceIte]
      rw [incAt_append pre rest (k - a.own.length)]
      by_cases h3 : k - a.own.length < total pre
      · have h4 : k < a.own.length + total pre := by omega
        simp [h3, h4]
      · have h4 : ¬ k < a.own.length + total pre := by omega
        have h5 : k - a.own.length - total pre = k - (a.own.length + total pre) := by omega
        simp [h3, h4, h5]

theorem incAt_pair_extend (pre : List (Inc Message)) (c : Inc Message) (e : Ev Message)
    (k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [extendLast c e]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair := by
  rw [incAt_append, incAt_append]
  split
  · rfl
  · have h1 : k - total pre < c.own.length := by omega
    have h2 : k - total pre < (extendLast c e).own.length := by
      simp [extendLast]; omega
    simp [incAt, h1, h2, extendLast]
    try omega

theorem incAt_new (pre : List (Inc Message)) (c : Inc Message) (e : Ev Message) :
    incAt (pre ++ [extendLast c e]) (total pre + c.own.length) = some (extendLast c e) := by
  rw [incAt_append]
  have h : ¬ total pre + c.own.length < total pre := by omega
  simp [h, incAt, extendLast]

/-- What `stateOf` reads of the current connection log. -/
def key (p : Inc Message × List (Ev Message)) : Agreed × Pair Address × List (Ev Message) :=
  (p.1.agreed, p.1.pair, p.2)

theorem current_cons_ne {a : Inc Message} {l : List (Inc Message)} (hl : l ≠ []) (k : Nat) :
    current (a :: l) k =
      if k < a.own.length then some (a, a.carried ++ a.own.take k) else current l (k - a.own.length) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d rest => rfl

theorem current_key_extend (c : Inc Message) (e : Ev Message) :
    ∀ (pre : List (Inc Message)) (k : Nat), k ≤ total pre + c.own.length →
      (current (pre ++ [extendLast c e]) k).map key = (current (pre ++ [c]) k).map key
  | [], k, hk => by
    have hk' : k ≤ c.own.length := by simpa [total] using hk
    simp [current, key, extendLast, List.take_append_of_le_length hk']
  | a :: pre, k, hk => by
    rw [List.cons_append, List.cons_append, current_cons_ne (by simp), current_cons_ne (by simp)]
    split
    · rfl
    · rw [total_cons] at hk
      exact current_key_extend c e pre (k - a.own.length) (by omega)

theorem current_last (c : Inc Message) :
    ∀ (pre : List (Inc Message)),
      current (pre ++ [c]) (total pre + c.own.length) = some (c, c.carried ++ c.own)
  | [] => by simp [current, total]
  | a :: pre => by
    rw [List.cons_append, current_cons_ne (by simp), total_cons]
    have h : ¬ a.own.length + total pre + c.own.length < a.own.length := by omega
    have h2 : a.own.length + total pre + c.own.length - a.own.length = total pre + c.own.length := by
      omega
    simp only [h, ↓reduceIte, h2]
    exact current_last c pre

theorem stateOf_congr {cs₁ cs₂ : List (Inc Message)} {k : Nat} (aw : Option (Awaits Address))
    (h : (current cs₁ k).map key = (current cs₂ k).map key) :
    stateOf cs₁ k aw = stateOf cs₂ k aw := by
  unfold stateOf
  rcases h1 : current cs₁ k with _ | ⟨d₁, l₁⟩ <;> rcases h2 : current cs₂ k with _ | ⟨d₂, l₂⟩
  · rfl
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h
    simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨ha, hp, hl⟩ := h
    simp only [ha, hp, hl]

theorem linked_congr_last (d d' : Conn Message) (hs : d'.start = d.start)
    (hc : d'.carried = d.carried) (ha : d'.agreed = d.agreed) :
    ∀ (b : Option (Conn Message)) (l : List (Conn Message)),
      Linked b (l ++ [d]) → Linked b (l ++ [d'])
  | _, [], _ => by simp [Linked]
  | b, [a], h => by
    simp only [List.cons_append, List.nil_append, Linked, and_true] at h ⊢
    unfold Follows at h ⊢
    rw [hs, hc, ha]
    exact h
  | b, a :: a2 :: l, h => by
    simp only [List.cons_append, Linked] at h ⊢
    exact ⟨h.1, by simpa using linked_congr_last d d' hs hc ha (some a) (a2 :: l) (by simpa using h.2)⟩

theorem pairsLinked_congr_last (d d' : Inc Message) (hp : d'.pair = d.pair)
    (hs : d'.start = d.start) (ho : d'.own ≠ []) :
    ∀ (l : List (Inc Message)), PairsLinked (l ++ [d]) → PairsLinked (l ++ [d'])
  | [], _ => by simp [PairsLinked]
  | [a], h => by
    simp only [List.cons_append, List.nil_append, PairsLinked, and_true] at h ⊢
    rw [hp, hs]
    rcases h with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, ho⟩
  | a :: a2 :: l, h => by
    simp only [List.cons_append, PairsLinked] at h ⊢
    exact ⟨h.1, by simpa using pairsLinked_congr_last d d' hp hs ho (a2 :: l) (by simpa using h.2)⟩

/-! ## `EvOk` reads `cs` only through the records held -/

theorem evOk_congr {cs₁ cs₂ : Nat → List (Inc Message)} {P : List (HostEv Message)}
    (h : ∀ n, recordAt cs₁ P n = recordAt cs₂ P n) (e : HostEv Message) :
    EvOk cs₁ P e ↔ EvOk cs₂ P e := by
  have hf : recordAt cs₁ P = recordAt cs₂ P := funext h
  have hheld : held cs₁ P = held cs₂ P := by unfold held; rw [hf]
  have hholds : Holds cs₁ P = Holds cs₂ P := by
    funext n w
    cases w <;> simp [Holds, hf]
  cases e <;> simp only [EvOk, hheld, hholds]

/-! ## The delete step -/

section Step

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- The record's logs with the last one extended. -/
def csClose (cs : Nat → List (Inc Message)) (nm : Nat) (pre : List (Inc Message)) (c : Inc Message)
    (t : Nat) (cause : CloseCause) : Nat → List (Inc Message) :=
  fun n => if n = nm then pre ++ [extendLast c (closeEv t cause)] else cs n

theorem tagOk_close (p : Pair Address) (t : Nat) (cause : CloseCause) :
    TagOk p (closeTag (Message := Message) t cause) := by
  unfold TagOk Fits
  refine ⟨fun q h => by simp [closeTag] at h, fun h => by simp [closeTag, closeEv, Ev.addressed] at h,
    ?_, ?_⟩
  · intro lp rp la h; simp [closeTag, closeEv, Ev.ends] at h
  · simp [closeTag, closeEv, Ev.openCall, OpensOk]

/-- **The delete step.** Record `nm`'s connection logs are `pre ++ [c]`.
Extending `c` by its deletion at `t` (no earlier than any event of `L`), a
log that meets the connection's rules (`hok`, `hre`), keeps the host
reading. -/
theorem hostReads_close {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} {cause : CloseCause}
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hok : (extendLast c (closeEv t cause)).Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (closeEv t cause)])) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (closeTag t cause)])
      (csClose cs nm pre c t cause) := by
  set c' := extendLast c (closeEv (Message := Message) t cause) with hc'
  set cs' := csClose cs nm pre c t cause with hcs'
  set x : Tagged Message := closeTag t cause with hx
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c'] := by rw [hcs']; unfold csClose; simp only [↓reduceIte, hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csClose, h]
  have hnames : names (L ++ [HostEv.conn nm x]) = names L ++ [nm] := by
    rw [names_append]; rfl
  have hsub : ∀ n, subLog n (L ++ [HostEv.conn nm x]) =
      subLog n L ++ (if nm = n then [x] else []) := fun n => by
    rw [subLog_append, subLog_conn]
  -- the record's events and its logs' own events
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]
    simp [total]
  -- records held at prefixes of `L` are the same under `cs'`
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply stateOf_congr
      apply current_key_extend
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply current_key_extend
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have htakeL : ∀ i, i ≤ L.length → (L ++ [HostEv.conn nm x]).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ [HostEv.conn nm x])[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ [HostEv.conn nm x])[i]? = some e → ¬ i < L.length →
      i = L.length ∧ e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega)] at he
    have : i - L.length < 1 := by
      have := (List.getElem?_eq_some_iff.1 he).1
      simpa using this
    have hi' : i = L.length := by omega
    subst hi'
    simp at he
    exact ⟨rfl, he.symm⟩
  refine ⟨?_, ?_⟩
  · -- every record's events are read by its logs
    intro n hn
    rw [hnames, List.mem_append] at hn
    by_cases hnn : n = nm
    · rw [hnn]
      rw [hsub, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨c', [], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [c'], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        exact linked_congr_last c.toConn c'.toConn rfl rfl rfl none _ hR2
      · exact pairsLinked_congr_last c c' rfl rfl (by simp [c', extendLast]) pre hR3
      · intro d hd _
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd
        unfold nextStart
        rw [proto_extend]
        simp
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [c', extendLast]
        try rfl
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, by simp, ?_⟩
        intro a ha b hb ta tb hta htb
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        have hyL := mem_subLog hy
        have htb' : tb = t := by
          simp [x, closeTag, closeEv, Ev.time, Entry.time, Event.time] at htb
          exact htb.symm
        subst htb'
        exact ht _ hyL ta hta
      · intro k y hk
        by_cases hkl : k < (subLog nm L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_extend pre c (closeEv t cause) k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c']) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog nm L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1
            simpa using this
          have hkk : k = (subLog nm L).length := by omega
          subst hkk
          simp at hk
          subst hk
          refine ⟨c', ?_, tagOk_close _ t cause⟩
          rw [hlen]
          exact incAt_new pre c (closeEv t cause)
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_singleton] at hd
          subst hd
          exact hok
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · simp at hn; exact absurd hn hnn
      rw [hsub, hcs'ne n hnn]
      have hne : ¬ nm = n := fun h => hnn h.symm
      simp only [hne, ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · obtain ⟨hev, hopen, huniq, hact, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · -- `EvOk` of every event after the events before it
      intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i) e]
        exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi
        simp [EvOk, x, closeTag, closeEv]
    · -- MUST-41
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [hgetL j (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        simp [x, closeTag, closeEv] at hla
    · -- MUST-42
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n
        rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk
          subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩
          rw [ha, hp]
          exact hrest
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        cases he'
    · -- distinct records hold distinct TCBs
      intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢
        rw [hrecAt] at hp₁ ⊢
        exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        have hgone : ∀ n, n = nm → (recordAt cs' (L ++ [HostEv.conn nm x]) n).tcbs = [] := by
          intro n hn
          subst hn
          unfold recordAt stateOf
          rw [hcs'nm, hsub]
          simp only [↓reduceIte, List.length_append, List.length_singleton]
          have hk : (subLog n L).length + 1 = total pre + c'.own.length := by
            rw [hlen]; simp [c', extendLast]; omega
          rw [hk, current_last c' pre]
          have hend : ended (proj (entries (c'.carried ++ c'.own))) = true := ended_extend c t cause
          simp [hend]
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_close]
          have hne : ¬ nm = n := fun h => hn h.symm
          simp [hne]
        by_cases h₁ : n₁ = nm
        · rw [hgone n₁ h₁] at hp₁; cases hp₁
        · by_cases h₂ : n₂ = nm
          · rw [hgone n₂ h₂]; simp
          · rw [hsame n₁ h₁] at hp₁
            rw [hsame n₂ h₂]
            have := huniq L.length n₁ n₂ p hne
            rw [List.take_length] at this
            exact this hp₁
    · -- an active OPEN takes no other record's TCB
      intro i n y t0 l b r p he hcall hp n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)] at hp ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r p he hcall ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn
            rw [hcs'nm] at hd
            rw [hcs]
            have hk : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hle := subLog_take_length_le n L i
              have hlt : (subLog n (L.take i)).length < (subLog n L).length := by
                have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                  rw [← subLog_append, List.take_append_drop]
                have hdrop : (L.drop i)[0]? = L[i]? := by simp
                rw [he] at hdrop
                have hmem : HostEv.conn n y ∈ L.drop i := List.mem_of_getElem? hdrop
                have hne : subLog n (L.drop i) ≠ [] := by
                  intro h0
                  have := subLog_of_mem hmem
                  rw [h0] at this; cases this
                rw [hsplit, List.length_append]
                have : 0 < (subLog n (L.drop i)).length := List.length_pos_of_ne_nil hne
                omega
              omega
            have hmap := incAt_pair_extend pre c (closeEv t cause) _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd
            exact ⟨d, hd, hdp⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        simp [x, closeTag, closeEv] at hcall
    · -- host-wide times
      rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb
      subst hb
      have htb' : tb = t := by
        simp [x, closeTag, closeEv, HostEv.time, Ev.time, Entry.time, Event.time] at htb
        exact htb.symm
      subst htb'
      exact ht a ha ta hta

end Step

end TcpLayerTopRecoverable
