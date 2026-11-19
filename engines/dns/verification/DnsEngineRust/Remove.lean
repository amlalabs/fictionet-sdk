import DnsEngineRust.Retry

/-! # A failed server removed (step 4)

`remove_server_spec`: `retry::Dns::remove_server` on a live lookup and one
of its servers is the spec's `removeServer` of it at that server, with the
`immediate` choice (RFC 1035 section 7.2 allows sending to another server
at once). With no other live server the lookup finishes with `noServers`;
otherwise the server is removed (its mask bit), leaves the round, the round
starts again when every other live server was tried, the lookup is due now
and one unit of work is spent.

* `others_live_rows`, `others_tried_rows`: the two tests by index.
* `othersLive_view`, `othersTried_view`: the index tests are the spec's
  `remaining.isEmpty` and `remaining.all (· ∈ tried)`.
* `leave_round_spec`, `leaveRound_view`: the round without the server.
* `removedView_mark`: the new mask is the spec's `removed`.

`remove_server_cases` also says which way the removal went, and
`server_fault_spec` composes it with `consume_attempt_spec`:
`retry::Dns::server_fault` is the spec's `consumeAttempt` after
`removeServer`, the `serverFault` rewrite of a reply. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## The two tests, by index -/

/-- Server `i` is removed: bit `i` of the mask, for the first 64. -/
def removedAt (p : Pending S A) (i : Nat) : Bool := decide (i < 64 ∧ p.removed.val.testBit i = true)

/-- Server `i` is another server than `k` and is not removed. -/
def otherLive (p : Pending S A) (k i : Nat) : Bool := decide (i ≠ k) && !removedAt p i

theorem others_live_loop_spec (p : Pending S A) (server count : Usize) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      lookup.others_live_loop p.request p.current p.attempts p.attempt_count p.removed p.round
        p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.remaining p.tcp p.edns
        p.udp_size p.middle_size_tried p.preferred server count k =
      ok (((List.range count.val).drop k.val).any fun i => otherLive p server.val i) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = count.val := by omega
    have hnot : ¬ k < count := by scalar_tac
    rw [lookup.others_live_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp [he])]
    rfl
  | succ n ih =>
    intro k hn hle
    have hlt : k < count := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hrest := ih k1 (by omega) (by omega)
    rw [hv] at hrest
    rw [lookup.others_live_loop]
    simp only [hlt, ↓reduceIte]
    have hrm : lookup.removed p k = ok (removedAt p k.val) := removed_spec p k
    rw [range_drop_cons (by omega), List.any_cons]
    by_cases hks : k = server
    · subst hks
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, otherLive,
        ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_or]
    · have hkv : k.val ≠ server.val := fun e => hks (UScalar.eq_of_val_eq e)
      have hb : (k != server) = true := bne_iff_ne.mpr hks
      have hol : otherLive p server.val k.val = !removedAt p k.val := by simp [otherLive, hkv]
      simp only [hb, ↓reduceIte]
      rw [hrm, bind_ok, hol]
      cases hr : removedAt p k.val with
      | true =>
        simp only [↓reduceIte, hadd, bind_ok, hrest, Bool.not_true, Bool.false_or]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or]

theorem others_tried_loop_spec (p : Pending S A) (server count : Usize)
    (hc : p.round_count.val ≤ S.val) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      lookup.others_tried_loop p.request p.current p.attempts p.attempt_count p.removed p.round
        p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.remaining p.tcp p.edns
        p.udp_size p.middle_size_tried p.preferred server count k =
      ok (((List.range count.val).drop k.val).all
        fun i => !otherLive p server.val i || inRoundAt p i) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = count.val := by omega
    have hnot : ¬ k < count := by scalar_tac
    rw [lookup.others_tried_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp [he])]
    rfl
  | succ n ih =>
    intro k hn hle
    have hlt : k < count := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hrest := ih k1 (by omega) (by omega)
    rw [hv] at hrest
    rw [lookup.others_tried_loop]
    simp only [hlt, ↓reduceIte]
    have hrm : lookup.removed p k = ok (removedAt p k.val) := removed_spec p k
    have hir : lookup.in_round p k = ok (inRoundAt p k.val) := in_round_spec p k hc
    rw [range_drop_cons (by omega), List.all_cons]
    by_cases hks : k = server
    · subst hks
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, otherLive,
        ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.not_false, Bool.true_or,
        Bool.true_and]
    · have hkv : k.val ≠ server.val := fun e => hks (UScalar.eq_of_val_eq e)
      have hb : (k != server) = true := bne_iff_ne.mpr hks
      have hol : otherLive p server.val k.val = !removedAt p k.val := by simp [otherLive, hkv]
      simp only [hb, ↓reduceIte]
      rw [hrm, bind_ok, hol]
      cases hr : removedAt p k.val with
      | true =>
        simp only [↓reduceIte, hadd, bind_ok, hrest, Bool.not_true, Bool.not_false, Bool.true_or,
          Bool.true_and]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hir, bind_ok, Bool.not_false, Bool.not_true,
          Bool.false_or]
        cases hin : inRoundAt p k.val with
        | false => rfl
        | true => simp only [↓reduceIte, hadd, bind_ok, hrest, Bool.true_and]

theorem others_live_rows (p : Pending S A) (server : Usize) :
    lookup.others_live p server =
      ok ((List.range (serverCount p)).any fun i => otherLive p server.val i) := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  unfold lookup.others_live
  rw [hn, bind_ok, others_live_loop_spec p server n _ 0#usize rfl (by simp)]
  simp [serverCount, hnv]

theorem others_tried_rows (p : Pending S A) (server : Usize) (hc : p.round_count.val ≤ S.val) :
    lookup.others_tried p server =
      ok ((List.range (serverCount p)).all fun i => !otherLive p server.val i || inRoundAt p i) := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  unfold lookup.others_tried
  rw [hn, bind_ok, others_tried_loop_spec p server n hc _ 0#usize rfl (by simp)]
  simp [serverCount, hnv]

/-! ## The tests against the spec -/

/-- The spec's servers `removeServer` keeps: the live ones other than `e`. -/
def keptServers (q : DnsEngine.Pending) (e : Dns.Endpoint) : List Dns.Endpoint :=
  (DnsEngine.liveServers q).filter (· != e)

/-- Every server the spec's lookup holds is an index's. -/
theorem server_index {p : Pending S A} {r : Dns.Endpoint} (hr : r ∈ (pendView p).request.servers) :
    ∃ i, ∃ _ : i < serverCount p, r = epView (serverRow p i) :=
  (mem_serversView p r).mp hr

/-- Server `i` is live and not server `k` in the spec's terms. -/
theorem otherLive_iff {p : Pending S A} (h : RowOk cfg p) (hS : S.val ≤ 64) (k i : Nat)
    (hk : k < serverCount p) (hi : i < serverCount p) :
    otherLive p k i = true ↔
      epView (serverRow p i) ∈ keptServers (pendView p) (epView (serverRow p k)) := by
  have hi' : i < (serversView p).length := (serversView_length p).symm ▸ hi
  have hk' : k < (serversView p).length := (serversView_length p).symm ▸ hk
  have h64 : i < 64 := by have := serverCount_le p; omega
  rw [← serversView_get p i hi', ← serversView_get p k hk']
  have hrem : (serversView p)[i] ∈ (pendView p).removed ↔ p.removed.val.testBit i = true :=
    mem_removedView h.servers p.removed.val i hi'
  have hne : (serversView p)[i] = (serversView p)[k] ↔ i = k :=
    ⟨getElem_inj h.servers hi' hk', fun e => by subst e; rfl⟩
  unfold keptServers DnsEngine.liveServers otherLive removedAt
  simp only [List.mem_filter, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and, hne, hrem]
  have hmem : (serversView p)[i] ∈ (pendView p).request.servers := List.getElem_mem hi'
  constructor
  · rintro ⟨hik, hb⟩
    exact ⟨⟨hmem, fun hb' => hb h64 hb'⟩, hik⟩
  · rintro ⟨⟨_, hb⟩, hik⟩
    exact ⟨hik, fun _ => hb⟩

/-- `others_live` is false exactly when the spec's kept list is empty. -/
theorem othersLive_view {p : Pending S A} (h : RowOk cfg p) (hS : S.val ≤ 64) (k : Nat)
    (hk : k < serverCount p) :
    (List.range (serverCount p)).any (fun i => otherLive p k i) =
      !(keptServers (pendView p) (epView (serverRow p k))).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨i, hi, ho⟩
    exact ⟨_, (otherLive_iff h hS k i hk hi).mp ho⟩
  · rintro ⟨r, hr⟩
    have hrs : r ∈ (pendView p).request.servers := by
      unfold keptServers DnsEngine.liveServers at hr
      exact (List.mem_filter.mp (List.mem_filter.mp hr).1).1
    obtain ⟨i, hi, rfl⟩ := server_index hrs
    exact ⟨i, hi, (otherLive_iff h hS k i hk hi).mpr hr⟩

/-- `others_tried` is the spec's test for a new round: every kept server is
in the round without `e`. -/
theorem othersTried_view {p : Pending S A} (h : RowOk cfg p) (hS : S.val ≤ 64) (k : Nat)
    (hk : k < serverCount p) :
    (List.range (serverCount p)).all (fun i => !otherLive p k i || inRoundAt p i) =
      (keptServers (pendView p) (epView (serverRow p k))).all
        (fun r => decide (r ∈ (pendView p).round.filter (· != epView (serverRow p k)))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_true_eq, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · intro hall r hr
    have hrs : r ∈ (pendView p).request.servers := by
      unfold keptServers DnsEngine.liveServers at hr
      exact (List.mem_filter.mp (List.mem_filter.mp hr).1).1
    obtain ⟨i, hi, rfl⟩ := server_index hrs
    have ho := (otherLive_iff h hS k i hk hi).mpr hr
    rcases hall i hi with hn | hin
    · rw [hn] at ho; cases ho
    · refine ⟨(inRoundAt_iff h i hi).mp hin, ?_⟩
      have := (List.mem_filter.mp hr).2
      simpa using this
  · intro hall i hi
    cases ho : otherLive p k i with
    | false => exact Or.inl rfl
    | true =>
      exact Or.inr ((inRoundAt_iff h i hi).mpr (hall _ ((otherLive_iff h hS k i hk hi).mp ho)).1)

/-! ## The round without the server -/

theorem leave_round_loop_spec {n : Usize} (count : Usize) (hcn : count.val ≤ n.val) :
    ∀ (m : Nat) (a : Array U8 n) (at' : Usize), count.val - at'.val = m + 1 →
      ∃ b, lookup.leave_round_loop a count at' = ok b ∧
        b.val.take (count.val - 1) = a.val.take at'.val ++ (a.val.take count.val).drop (at'.val + 1) := by
  intro m
  induction m with
  | zero =>
    intro a at' hm
    obtain ⟨i, hi, hiv⟩ := add_one_ok at' (by scalar_tac)
    have hnot : ¬ i < count := by scalar_tac
    have hnot' : ¬ i.val < count.val := by scalar_tac
    refine ⟨a, ?_, ?_⟩
    · rw [lookup.leave_round_loop]; simp [hi, hnot, hnot']
    · rw [show count.val - 1 = at'.val by omega, List.drop_eq_nil_of_le (by simp; omega)]
      simp
  | succ m ih =>
    intro a at' hm
    obtain ⟨i, hi, hiv⟩ := add_one_ok at' (by scalar_tac)
    have hlt : i < count := by scalar_tac
    have hiN : i.val < n.val := by omega
    have hatN : at'.val < n.val := by omega
    have hlen : a.val.length = n.val := array_length a
    let x := a.val[i.val]'(by omega)
    obtain ⟨b, hb, hbv⟩ := ih (a.set at' x) i (by omega)
    refine ⟨b, ?_, ?_⟩
    · rw [lookup.leave_round_loop]
      simp only [hi, bind_ok, hlt, ↓reduceIte, index_ok a i hiN, update_ok a at' _ hatN]
      exact hb
    · rw [hbv]
      simp only [Array.set_val_eq]
      have h1 : (a.val.set at'.val x).take i.val = a.val.take at'.val ++ [x] := by
        rw [hiv, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le (by omega)]
        simp
      have h2 : ((a.val.set at'.val x).take count.val).drop (i.val + 1) =
          (a.val.take count.val).drop (at'.val + 2) := by
        rw [List.take_set, List.drop_set, hiv]
        simp only [show at'.val < at'.val + 1 + 1 by omega, ↓reduceIte]
      have h3 : (a.val.take count.val).drop (at'.val + 1) =
          x :: (a.val.take count.val).drop (at'.val + 2) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [x, hiv]
      rw [h1, h2, h3]
      simp

/-- Dropping the entries that name index `k` from a list of distinct
indexes is removing the one at its place, or nothing when none does. -/
theorem filter_ne_place (l : List U8) (hn : l.Nodup) (k : Nat) :
    l.filter (fun x => x.val != k) =
      if l.findIdx (fun x => x.val == k) < l.length then
        l.eraseIdx (l.findIdx fun x => x.val == k)
      else l := by
  split
  · rename_i hlt
    have hval : (l[l.findIdx fun x => x.val == k]'hlt).val = k := by
      have := List.findIdx_getElem (w := hlt)
      simpa using this
    have hnv : (l.map fun x : U8 => x.val).Nodup :=
      hn.map_on (fun x _ y _ he => UScalar.eq_of_val_eq he)
    have := filter_key_eraseIdx (fun x : U8 => x.val) l _ hlt hnv
    rw [hval] at this
    exact this
  · rename_i hge
    apply List.filter_eq_self.mpr
    intro x hx
    have hle : l.findIdx (fun x => x.val == k) ≤ l.length := List.findIdx_le_length
    have heq : l.findIdx (fun x => x.val == k) = l.length := by omega
    have := List.findIdx_eq_length.mp heq x hx
    simpa using this

/-- `lookup::leave_round` on a row whose round count fits: the round
without the entries naming `server`. -/
theorem leave_round_spec (p : Pending S A) (server : Usize) (hc : p.round_count.val ≤ S.val)
    (hnd : (p.round.val.take p.round_count.val).Nodup) :
    ∃ (a : Array U8 S) (c : Usize), lookup.leave_round p server =
        ok { p with round := a, round_count := c } ∧ c.val ≤ S.val ∧
      a.val.take c.val = (p.round.val.take p.round_count.val).filter fun x => x.val != server.val := by
  obtain ⟨place, hplace, hpv⟩ := round_place_spec p server hc
  have hlen : (p.round.val.take p.round_count.val).length = p.round_count.val := by
    simp [array_length]; omega
  rw [filter_ne_place _ hnd]
  by_cases hin : place < p.round_count
  · have hinv : place.val < p.round_count.val := by scalar_tac
    have hpl : (p.round.val.take p.round_count.val).findIdx (fun x => x.val == server.val) <
        (p.round.val.take p.round_count.val).length := by rw [hlen, ← hpv]; exact hinv
    obtain ⟨b, hb, hbv⟩ := leave_round_loop_spec p.round_count hc _ p.round place
      (show p.round_count.val - place.val = (p.round_count.val - place.val - 1) + 1 by omega)
    obtain ⟨c, hcs, hcv⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := p.round_count) (y := 1#usize)
      (by scalar_tac))
    have hcv' : c.val = p.round_count.val - 1 := by simp at hcv; omega
    refine ⟨b, c, ?_, by omega, ?_⟩
    · unfold lookup.leave_round
      simp [hplace, hin, hinv, hb, hcs]
    · simp only [hpl, ↓reduceIte]
      rw [← hpv, hcv', hbv, List.eraseIdx_eq_take_drop_succ, List.take_take]
      rw [show min place.val p.round_count.val = place.val by omega]
  · have hnv : ¬ place.val < p.round_count.val := by scalar_tac
    refine ⟨p.round, p.round_count, ?_, hc, ?_⟩
    · unfold lookup.leave_round
      simp [hplace, hin, hnv]
    · have hnl : ¬ (p.round.val.take p.round_count.val).findIdx (fun x => x.val == server.val) <
          (p.round.val.take p.round_count.val).length := by rw [hlen, ← hpv]; exact hnv
      simp only [hnl, ↓reduceIte]

/-- The round without the server, read through the servers, is the spec's
`tried`. -/
theorem leaveRound_view {p : Pending S A} (h : RowOk cfg p) (k : Nat) (hk : k < serverCount p) :
    (((p.round.val.take p.round_count.val).filter fun x => x.val != k).map
        (serverAt (lookupView p.request).servers)) =
      (pendView p).round.filter (· != epView (serverRow p k)) := by
  have hk' : k < (serversView p).length := (serversView_length p).symm ▸ hk
  simp only [pendView]
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x hx
  have hxl := h.roundIndex x hx
  have := serverAt_eq h.servers x hxl k hk'
  rw [← serversView_get p k hk']
  rw [Function.comp_apply, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq]
  exact not_congr this.symm

/-! ## The removed mask -/

/-- A sublist of a list of distinct elements is the filter of its members. -/
theorem sublist_eq_filter {α : Type} [DecidableEq α] {l sv : List α} (hs : l.Sublist sv) :
    sv.Nodup → l = sv.filter (fun r => decide (r ∈ l)) := by
  induction hs with
  | slnil => intro _; rfl
  | @cons l₁ l₂ a hs ih =>
    intro hn
    have hn' := List.nodup_cons.mp hn
    have ha : a ∉ l₁ := fun hm => hn'.1 (hs.subset hm)
    rw [List.filter_cons_of_neg (by simpa using ha)]
    exact ih hn'.2
  | @cons_cons l₁ l₂ a hs ih =>
    intro hn
    have hn' := List.nodup_cons.mp hn
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    have hcongr : l₂.filter (fun r => decide (r ∈ a :: l₁)) = l₂.filter (fun r => decide (r ∈ l₁)) := by
      apply List.filter_congr
      intro r hr
      have hra : r ≠ a := fun e => hn'.1 (e ▸ hr)
      simp [hra]
    rw [hcongr]
    exact ih hn'.2

theorem filterMap_sublist_snd {α : Type} (q : Nat → Bool) :
    ∀ l : List (Nat × α),
      (l.filterMap fun x => if q x.1 then some x.2 else none).Sublist (l.map Prod.snd)
  | [] => List.Sublist.slnil
  | x :: xs => by
    by_cases hq : q x.1 = true
    · rw [List.filterMap_cons_some (b := x.2) (by simp [hq])]
      exact (filterMap_sublist_snd q xs).cons_cons _
    · rw [List.filterMap_cons_none (by simp [hq])]
      exact (filterMap_sublist_snd q xs).cons _

theorem removedView_sublist (sv : List Dns.Endpoint) (mask : Nat) :
    (removedView sv mask).Sublist sv := by
  have := filterMap_sublist_snd (fun i => mask.testBit i) ((List.range sv.length).zip sv)
  rw [List.map_snd_zip (by simp)] at this
  unfold removedView
  convert this using 2

/-- Setting bit `k` of the mask removes server `k` too: the spec's
`removed` after `removeServer` at server `k`. -/
theorem removedView_mark {sv : List Dns.Endpoint} (hn : sv.Nodup) (mask k : Nat)
    (hk : k < sv.length) :
    removedView sv (mask ||| 2 ^ k) =
      sv.filter (fun r => r == sv[k] || decide (r ∈ removedView sv mask)) := by
  rw [sublist_eq_filter (removedView_sublist sv (mask ||| 2 ^ k)) hn]
  apply List.filter_congr
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  rw [mem_removedView hn _ i hi, mem_removedView hn _ i hi, Nat.testBit_or, Nat.testBit_two_pow]
  have : sv[i] = sv[k] ↔ i = k := ⟨getElem_inj hn hi hk, fun e => by subst e; rfl⟩
  rw [this]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h


/-! ## `remove_server` -/

/-- The row the spec's `removeServer` writes when another server is live,
with the immediate choice. -/
def removedRow (now : Nat) (p : DnsEngine.Pending) (e : Dns.Endpoint) : DnsEngine.Pending :=
  { p with
    removed := p.request.servers.filter (fun r => r == e || r ∈ p.removed)
    preferred := none
    round := if (keptServers p e).all (fun r => decide (r ∈ p.round.filter (· != e))) then []
      else p.round.filter (· != e)
    next := now
    remaining := p.remaining - 1 }

theorem removeServer_finish (s : DnsEngine.State) (p : DnsEngine.Pending) (e : Dns.Endpoint)
    (hk : (keptServers p e).isEmpty = true) :
    DnsEngine.removeServer s p e true = DnsEngine.finish s p (.failed .noServers) := by
  unfold DnsEngine.removeServer
  unfold keptServers at hk
  simp only [hk, ↓reduceIte]

theorem removeServer_row (s : DnsEngine.State) (p : DnsEngine.Pending) (e : Dns.Endpoint)
    (hk : (keptServers p e).isEmpty = false) :
    DnsEngine.removeServer s p e true =
      { s with lookups := s.lookups.map fun x =>
          if x.request.handle = p.request.handle then removedRow s.now p e else x } := by
  unfold DnsEngine.removeServer
  unfold keptServers at hk
  simp only [hk, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem two_pow_lt_u64 (k : Nat) (hk : k < 64) : 2 ^ k < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) hk

/-- `retry::Dns::remove_server` on the live lookup at position `at` (slot
`slot`) and its server `server` is the spec's `removeServer` of it at that
server, sending again at once, and the engine says which way it went: with
no other live server the lookup is gone (one live lookup fewer); otherwise
the lookup table keeps its count and order, and the lookup at `at` is the
rewritten row, for the same request. -/
theorem remove_server_cases {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (server : Usize) (hserver : server.val < serverCount p) :
    ∃ st', retry.Dns.remove_server st at' slot server = ok st' ∧
      Rel cfg st' (DnsEngine.removeServer s (pendView p) (epView (serverRow p server.val)) true) ∧
      (((keptServers (pendView p) (epView (serverRow p server.val))).isEmpty = true ∧
          st'.lookups.count.val + 1 = st.lookups.count.val) ∨
        ((keptServers (pendView p) (epView (serverRow p server.val))).isEmpty = false ∧
          st'.lookups.count = st.lookups.count ∧ st'.lookups.order = st.lookups.order ∧
          ∃ p', (live st'.lookups)[at'.val]? = some p' ∧ p'.request = p.request)) := by
  have hS := h.capS
  have hsc := serverCount_le p
  have h64 : server.val < 64 := by omega
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  have hrow := h.rows p (List.mem_of_getElem? hp)
  have hlive := others_live_rows p server
  rw [othersLive_view hrow hS server.val hserver] at hlive
  cases hk : (keptServers (pendView p) (epView (serverRow p server.val))).isEmpty with
  | true =>
    obtain ⟨p', st', hp', hfin, hrel, hlv, -⟩ := finish_spec h bound at' hat Failure.NoServers
    rw [hp] at hp'
    cases hp'
    refine ⟨st', ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [hk] at hlive
      simp only [retry.Dns.remove_server, index_ok _ _ hslotL, hpe, hlive, bind_ok, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hfin]
    · rw [removeServer_finish _ _ _ hk]
      exact hrel
    · have hl1 := congrArg List.length hlv
      rw [hrel.lookupsOk.live_length, List.length_eraseIdx, h.lookupsOk.live_length] at hl1
      simp only [hat, ↓reduceIte] at hl1
      omega
  | false =>
    rw [hk] at hlive
    have htried := others_tried_rows p server hrow.roundCount
    rw [othersTried_view hrow hS server.val hserver] at htried
    -- The mask with the server's bit set.
    obtain ⟨z, hz, hzv, -⟩ := TableProofs.ok_of_spec (U64.ShiftLeft_spec 1#u64 server (by simpa using h64))
    have hzv' : z.val = 2 ^ server.val := by
      rw [hzv, Nat.shiftLeft_eq, show (1#u64 : U64).val = 1 from rfl, Nat.one_mul]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_eq (two_pow_lt_u64 _ h64) (by simp [U64.size, U64.numBits]))
    let m : U64 := p.removed ||| z
    have hmv : m.val = p.removed.val ||| 2 ^ server.val := by simp [m, hzv']
    let pm : Pending S A := { p with removed := m }
    obtain ⟨a, c, hleave, hcS, hav⟩ := leave_round_spec pm server hrow.roundCount hrow.roundNodup
    obtain ⟨tried, htdef⟩ : ∃ t, t = (keptServers (pendView p) (epView (serverRow p server.val))).all
        (fun r => decide (r ∈ (pendView p).round.filter (· != epView (serverRow p server.val)))) := ⟨_, rfl⟩
    rw [← htdef] at htried
    let rc : Usize := if tried then 0#usize else c
    let p3 : Pending S A := { p with removed := m, round := a, round_count := rc, next := st.now, preferred := none }
    let st3 := withRow st slot p3
    have hpe3 : st3.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p3 := by
      simp [st3, withRow, Array.set_val_eq]
    have hpc : DnsEngine.pendingCredits (pendView p) ≤ st.client_credits.val := by
      rw [h.credits]
      exact pending_le_credits s.lookups _ (by rw [← hsp]; exact List.getElem_mem hlen)
    obtain ⟨r', c', hrun, hr', hc'⟩ := spend_spec st3 slot hslotL hpe3 (by
      unfold DnsEngine.pendingCredits at hpc; exact hpc)
    have hr2 : r'.val = p.remaining.val - 1 := hr'
    have hc2 : c'.val + (2 * p.remaining.val + 1) = st.client_credits.val + (2 * r'.val + 1) := hc'
    let p2 : Pending S A := { p3 with remaining := r' }
    -- The run.
    have hcall : retry.Dns.remove_server st at' slot server = retry.Dns.spend st3 slot := by
      have hl' : lookup.leave_round { p with removed := p.removed ||| z } server =
          ok { pm with round := a, round_count := c } := hleave
      cases htr : tried
      · have ht' : lookup.others_tried p server = ok false := by rw [htried]; exact congrArg ok htr
        simp only [retry.Dns.remove_server, index_ok _ _ hslotL, hpe, hlive, bind_ok, Bool.not_false,
          ↓reduceIte, ht', Array.index_mut_usize, hz, lift, hl', Bool.false_eq_true]
        simp [st3, withRow, p3, rc, htr, hl', pm, m]
      · have ht' : lookup.others_tried p server = ok true := by rw [htried]; exact congrArg ok htr
        simp only [retry.Dns.remove_server, index_ok _ _ hslotL, hpe, hlive, bind_ok, Bool.not_false,
          ↓reduceIte, ht', Array.index_mut_usize, hz, lift, hl']
        simp [st3, withRow, p3, rc, htr, hl', pm, m]
    -- The row keeps its shape.
    have hav' : a.val.take rc.val = if tried then [] else
        (p.round.val.take p.round_count.val).filter fun x => x.val != server.val := by
      cases htr : tried
      · simp only [rc, htr, Bool.false_eq_true, ↓reduceIte]; exact hav
      · simp [rc, htr]
    have hsub : (a.val.take rc.val).Sublist (p.round.val.take p.round_count.val) := by
      rw [hav']
      split
      · exact List.nil_sublist _
      · exact List.filter_sublist
    have hrc : rc.val ≤ S.val := by
      simp only [rc]; split
      · simp
      · exact hcS
    have hrow2 : RowOk cfg p2 :=
      { servers := hrow.servers
        attempts := hrow.attempts
        work := by have := hrow.work; simp only [p2, p3]; omega
        roundCount := hrc
        roundIndex := fun x hx => hrow.roundIndex x (hsub.subset hx)
        roundNodup := hrow.roundNodup.sublist hsub
        sentIndex := hrow.sentIndex
        udpSends := hrow.udpSends
        tcpSends := hrow.tcpSends
        preferredIndex := by simp [p2, p3] }
    have hrel := rel_set_row h at' hat slot hslot hp p2 rfl rfl (List.Sublist.refl _) hrow2 c'
      (by simp only [DnsEngine.pendingCredits, pendView, p2, p3]; omega)
    have hlive2 : (live { st.lookups with rows := st.lookups.rows.set slot p2 })[at'.val]? = some p2 := by
      rw [live_set_at h.lookupsOk at'.val hat slot hslot p2, List.getElem?_set_self]
      rw [h.lookupsOk.live_length]
      exact hat
    refine ⟨{ st with client_credits := c', lookups := { st.lookups with rows := st.lookups.rows.set slot p2 } },
      ?_, ?_, Or.inr ⟨rfl, rfl, rfl, p2, hlive2, rfl⟩⟩
    · rw [hcall, hrun]
      simp only [st3, withRow, set_set_same]
      rfl
    · -- The written row is the spec's.
      have hk' : server.val < (serversView p).length := by rw [serversView_length]; exact hserver
      have hview : pendView p2 = removedRow s.now (pendView p) (epView (serverRow p server.val)) := by
        have hrm : removedView (lookupView p.request).servers m.val =
            (pendView p).request.servers.filter (fun r => r == epView (serverRow p server.val) ||
              decide (r ∈ (pendView p).removed)) := by
          rw [hmv, removedView_mark hrow.servers _ _ hk', serversView_get p server.val hk']
          rfl
        have hround : (a.val.take rc.val).map (serverAt (lookupView p.request).servers) =
            (if tried then [] else (pendView p).round.filter (· != epView (serverRow p server.val))) := by
          rw [hav']
          cases htr : tried
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact leaveRound_view hrow server.val hserver
          · simp only [↓reduceIte, List.map_nil]
        unfold removedRow
        rw [← htdef, ← hround, ← hrm]
        simp only [pendView, p2, p3, h.now, hr2, currentView, Option.map_none]
      rw [removeServer_row _ _ _ hk]
      have hmap := map_handle_set s.lookups at'.val hlen h.handles
        (removedRow s.now (pendView p) (epView (serverRow p server.val)))
      rw [hsp] at hmap
      rw [hmap, ← hview]
      exact hrel

/-- `remove_server_cases` without the case split: the spec's
`removeServer`, sending again at once. -/
theorem remove_server_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (server : Usize) (hserver : server.val < serverCount p) :
    ∃ st', retry.Dns.remove_server st at' slot server = ok st' ∧
      Rel cfg st' (DnsEngine.removeServer s (pendView p) (epView (serverRow p server.val)) true) := by
  obtain ⟨st', hrun, hrel, -⟩ := remove_server_cases h bound at' hat slot hslot hp server hserver
  exact ⟨st', hrun, hrel⟩

/-! ## `consumeAttempt` -/

/-- What `consumeAttempt` keeps of a lookup's transmissions: the ones
another route or ID names. -/
def unanswered (route : DnsEngine.Route) (id : Fin (2^16)) (a : DnsEngine.Attempt) : Bool :=
  !(a.route == route && a.id == id)

/-- `retry::Dns::consume_attempt` on the live lookup at position `at`
(slot `slot`), for a reply on `r` whose ID is `id`: the spec's
`consumeAttempt`. The lookup keeps its other transmissions in order;
nothing else changes, the output queue included. -/
theorem consume_attempt_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (r : Route) (id : U16) (m : Dns.Message) (hid : m.header.id = fin16 id) :
    ∃ st', retry.Dns.consume_attempt st slot r id = ok st' ∧
      Rel cfg st' (DnsEngine.consumeAttempt s (pendView p) (routeView r) m) := by
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  have hrow := h.rows p (List.mem_of_getElem? hp)
  have hcA : p.attempt_count.val ≤ A.val := hrow.attemptsBound h.capA
  obtain ⟨k, rows', hrun, hk, htake⟩ := remove_spec Attempt.Insts.CoreMarkerCopy
    table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt { route := r, id }
    (fun a => decide (fin16 a.id = fin16 id ∧ routeView a.route = routeView r))
    (transmission_test r id) p.attempts p.attempt_count hcA
  let p2 : Pending S A := { p with attempts := rows', attempt_count := k }
  have hatt : (pendView p2).attempts =
      (pendView p).attempts.filter (unanswered (routeView r) m.header.id) := by
    rw [pendView_attempts, pendView_attempts]
    show (rows'.val.take k.val).map (attemptView (currentView p)) = _
    rw [htake, List.filter_map]
    congr 1
    apply List.filter_congr
    intro a _
    simp only [Function.comp, unanswered, attemptView, hid]
    by_cases h1 : routeView a.route = routeView r <;> by_cases h2 : fin16 a.id = fin16 id <;>
      simp [h1, h2]
  have hatt2 : k.val ≤ p2.sent_count.val := by
    have := hrow.attempts
    show k.val ≤ p.sent_count.val
    omega
  have hrow2 : RowOk cfg p2 := { hrow with attempts := hatt2 }
  have hrel := rel_set_row h at' hat slot hslot hp p2 rfl rfl
    (by rw [hatt]; exact List.filter_sublist) hrow2 st.client_credits rfl
  have hmap := map_handle_set_f s.lookups at'.val hlen h.handles
    (fun x => { x with attempts := x.attempts.filter (unanswered (routeView r) m.header.id) })
  rw [hsp] at hmap
  have hview : pendView p2 =
      { pendView p with attempts := (pendView p).attempts.filter (unanswered (routeView r) m.header.id) } := by
    rw [← hatt]
    rfl
  have hspec : DnsEngine.consumeAttempt s (pendView p) (routeView r) m =
      { s with lookups := s.lookups.set at'.val (pendView p2) } := by
    unfold DnsEngine.consumeAttempt
    rw [hview, ← hmap]
    rfl
  refine ⟨_, ?_, hspec ▸ hrel⟩
  simp [retry.Dns.consume_attempt, Array.index_mut_usize, index_ok _ _ hslotL, hpe, hrun, p2]

/-! ## `serverFault`: the removal, then the consumed transmission -/

/-- `consumeAttempt` names its lookup only by the request handle. -/
theorem consumeAttempt_handle (s : DnsEngine.State) {p q : DnsEngine.Pending}
    (hq : q.request.handle = p.request.handle) (r : DnsEngine.Route) (m : Dns.Message) :
    DnsEngine.consumeAttempt s q r m = DnsEngine.consumeAttempt s p r m := by
  unfold DnsEngine.consumeAttempt
  rw [hq]

/-- After `finish`, no lookup has the finished request's handle, so
`consumeAttempt` of it changes nothing. -/
theorem consumeAttempt_finish (s : DnsEngine.State) (p : DnsEngine.Pending) (why : DnsEngine.Result)
    (r : DnsEngine.Route) (m : Dns.Message) :
    DnsEngine.consumeAttempt (DnsEngine.finish s p why) p r m = DnsEngine.finish s p why := by
  unfold DnsEngine.consumeAttempt DnsEngine.finish DnsEngine.enqueue
  congr 1
  rw [List.map_congr_left (g := id) ?_, List.map_id]
  intro x hx
  have hne := (List.mem_filter.mp hx).2
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] at hne
  simp [hne]

/-- `retry::Dns::server_fault` on the live lookup at position `at` (slot
`slot`), its server `server`, and a reply on route `r` with ID `id`, is the
spec's `serverFault` rewrite with the immediate choice: `consumeAttempt`
after `removeServer`. When the removal finished the lookup, the engine
skips the consume and the spec's `consumeAttempt` changes nothing
(`consumeAttempt_finish`); otherwise both consume on the rewritten row. -/
theorem server_fault_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (server : Usize) (hserver : server.val < serverCount p)
    (r : Route) (id : U16) (m : Dns.Message) (hid : m.header.id = fin16 id) :
    ∃ st', retry.Dns.server_fault st at' slot server r id = ok st' ∧
      Rel cfg st' (DnsEngine.consumeAttempt
        (DnsEngine.removeServer s (pendView p) (epView (serverRow p server.val)) true)
        (pendView p) (routeView r) m) := by
  obtain ⟨st1, hrun, hrel1, hcase⟩ := remove_server_cases h bound at' hat slot hslot hp server hserver
  rcases hcase with ⟨hk, hcount⟩ | ⟨hk, hcount, horder, p', hp', hreq⟩
  · have hne : ¬ st1.lookups.count = st.lookups.count := by
      intro he
      rw [he] at hcount
      omega
    refine ⟨st1, ?_, ?_⟩
    · simp only [retry.Dns.server_fault, hrun, bind_ok, hne, ↓reduceIte]
    · rw [removeServer_finish _ _ _ hk, consumeAttempt_finish]
      rw [removeServer_finish _ _ _ hk] at hrel1
      exact hrel1
  · have hat1 : at'.val < st1.lookups.count.val := by rw [hcount]; exact hat
    have hslot1 : slot.val = (st1.lookups.order.val[at'.val]'(by
        rw [array_length]; have := hrel1.lookupsOk.count; omega)).val := by
      rw [hslot]
      congr 2
      rw [horder]
    obtain ⟨st2, hrun2, hrel2⟩ := consume_attempt_spec hrel1 at' hat1 slot hslot1 hp' r id m hid
    refine ⟨st2, ?_, ?_⟩
    · simp only [retry.Dns.server_fault, hrun, bind_ok, hcount, ↓reduceIte, hrun2]
    · have hh : (pendView p').request.handle = (pendView p).request.handle := by
        simp [pendView, hreq]
      rw [← consumeAttempt_handle _ hh]
      exact hrel2

end DnsEngineRust

#print axioms DnsEngineRust.others_live_rows
#print axioms DnsEngineRust.others_tried_rows
#print axioms DnsEngineRust.othersLive_view
#print axioms DnsEngineRust.othersTried_view
#print axioms DnsEngineRust.leave_round_spec
#print axioms DnsEngineRust.leaveRound_view
#print axioms DnsEngineRust.removedView_mark
#print axioms DnsEngineRust.remove_server_spec
#print axioms DnsEngineRust.consume_attempt_spec
#print axioms DnsEngineRust.remove_server_cases
#print axioms DnsEngineRust.server_fault_spec
#print axioms DnsEngineRust.consumeAttempt_finish
