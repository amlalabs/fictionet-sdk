import DnsEngineRust.Tick

/-! # Tick, part 2: the server and source choice of `ServiceOne`

`source_for_spec`: `Config::source_for` returns the first configured
source of the remote's family, and the source count exactly when the spec
has no source of that family (`SameFamily`, RFC 791 section 3.1, RFC 8200
section 3).

The per-server tests of a lookup row against the spec (RFC 1035 sections
4.2.1, 7.1 and 7.2), for a row with `RowOk` and `S ≤ 64`:
* `eligibleAt_iff`, `inRoundAt_iff`, `preferred_iff`: an index is
  eligible, in the round or preferred exactly when the server it names is
  in `eligibleServers`, in the round or preferred.
* `all_in_round_spec`: `all_in_round` is the spec's `all` test
  (`allInSpec`), and `isNextAt_iff`: with it, `is_next` is `NextServer`.
* `has_route_spec_view`: `has_route` is the spec's condition that some
  next server has a source of its family (`resourceFailure`).
* `open_choice_spec`: `open_choice` waits on an open to a next server
  (`waitingOpen`), opens to a next server with no open waiting from a
  source of its family (`open`), or finds that no next server has a source
  of its family. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## Families -/

theorem width_inj {a b : Bool} (h : width a = width b) : a = b := by
  cases a <;> cases b <;> simp_all [width]

/-- Two endpoints are of one family exactly when their widths agree. -/
theorem sameFamily_view (x y : Endpoint) :
    DnsEngine.SameFamily (epView x) (epView y) ↔ x.wide = y.wide := by
  unfold DnsEngine.SameFamily
  simp only [epView, addrView_length]
  exact ⟨width_inj, fun h => by rw [h]⟩

/-! ## `source_for` -/

/-- The sources `source_for` looks at: the first `source_count`. -/
def sourceRows (c : Config P X) : List Endpoint := c.sources.val.take c.source_count.val

theorem source_for_loop_spec (c : Config P X) (remote : Endpoint)
    (hc : c.source_count.val ≤ P.val) :
    ∀ (n : Nat) (k : Usize), c.source_count.val - k.val = n → k.val ≤ c.source_count.val →
      ∃ j : Usize, tick.Config.source_for_loop c remote k = ok j ∧
        j.val = k.val + ((sourceRows c).drop k.val).findIdx (fun e => e.wide == remote.wide) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = c.source_count.val := by omega
    have hnot : ¬ k < c.source_count := by scalar_tac
    refine ⟨c.source_count, ?_, ?_⟩
    · rw [tick.Config.source_for_loop]
      simp only [hnot, ↓reduceIte]
    · have : (sourceRows c).drop k.val = [] := by
        apply List.drop_eq_nil_of_le
        simp [sourceRows, he]
      rw [this]
      simp [he]
  | succ n ih =>
    intro k hn hle
    have hlt : k < c.source_count := by scalar_tac
    have hP : k < P := by scalar_tac
    have hPv : k.val < P.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hlen : k.val < (sourceRows c).length := by simp [sourceRows]; omega
    have hdrop : (sourceRows c).drop k.val =
        c.sources.val[k.val]'(by rw [array_length]; exact hPv) :: (sourceRows c).drop k1.val := by
      rw [List.drop_eq_getElem_cons hlen, hv]
      simp [sourceRows]
    rw [tick.Config.source_for_loop]
    simp only [hlt, hP, ↓reduceIte, index_ok c.sources k hPv, bind_ok]
    by_cases hw : (c.sources.val[k.val]'(by rw [array_length]; exact hPv)).wide = remote.wide
    · refine ⟨k, by simp [hw], ?_⟩
      rw [hdrop, List.findIdx_cons]
      simp [hw]
    · obtain ⟨j, hj, hjv⟩ := ih k1 (by omega) (by omega)
      refine ⟨j, by simp [hw, hadd, hj], ?_⟩
      rw [hjv, hdrop, List.findIdx_cons]
      simp [hw, hv]
      omega

/-- `source_for`: the position of the first source of the remote's width. -/
theorem source_for_rows (c : Config P X) (remote : Endpoint) (hc : c.source_count.val ≤ P.val) :
    ∃ j : Usize, tick.Config.source_for c remote = ok j ∧
      j.val = (sourceRows c).findIdx (fun e => e.wide == remote.wide) := by
  obtain ⟨j, hj, hv⟩ := source_for_loop_spec c remote hc _ 0#usize rfl (by simp)
  exact ⟨j, hj, by simpa using hv⟩

theorem sourceRows_length (c : Config P X) (hc : c.source_count.val ≤ P.val) :
    (sourceRows c).length = c.source_count.val := by
  simp [sourceRows, array_length]; omega

/-- `source_for` against the spec: the result is below the source count
exactly when the spec has a source of the remote's family, and then it
names one. -/
theorem source_for_spec (c : Config P X) (hag : Agrees c cfg) (remote : Endpoint) :
    ∃ j : Usize, tick.Config.source_for c remote = ok j ∧ j.val ≤ c.source_count.val ∧
      (j.val < c.source_count.val ↔
        ∃ l ∈ cfg.sources, DnsEngine.SameFamily l (epView remote)) ∧
      ∀ hj : j.val < (sourceRows c).length,
        epView ((sourceRows c)[j.val]'hj) ∈ cfg.sources ∧
        DnsEngine.SameFamily (epView ((sourceRows c)[j.val]'hj)) (epView remote) ∧
        (sourceRows c)[j.val]'hj = c.sources.val[j.val]'(by
          have := hag.sourceCount; simp [sourceRows] at hj; rw [array_length]; omega) := by
  have hc := hag.sourceCount
  obtain ⟨j, hj, hv⟩ := source_for_rows c remote hc
  have hlen := sourceRows_length c hc
  have hsrc : cfg.sources = (sourceRows c).map epView := hag.sources
  refine ⟨j, hj, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hv, ← hlen]; exact List.findIdx_le_length
  · intro hlt
    rw [hv, ← hlen] at hlt
    have hp := List.findIdx_getElem (w := hlt)
    refine ⟨epView ((sourceRows c)[(sourceRows c).findIdx (fun e => e.wide == remote.wide)]'hlt), ?_, ?_⟩
    · rw [hsrc]; exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩
    · rw [sameFamily_view]; simpa using hp
  · rintro ⟨l, hl, hfam⟩
    rw [hsrc] at hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    rw [sameFamily_view] at hfam
    rw [hv, ← hlen]
    exact List.findIdx_lt_length_of_exists ⟨x, hx, by simp [hfam]⟩
  · intro hjl
    have hjl' : (sourceRows c).findIdx (fun e => e.wide == remote.wide) <
        (sourceRows c).length := by rw [← hv]; exact hjl
    have hp := List.findIdx_getElem (w := hjl')
    refine ⟨?_, ?_, ?_⟩
    · rw [hsrc]; exact List.mem_map.mpr ⟨_, List.getElem_mem hjl, rfl⟩
    · rw [sameFamily_view]
      have : (sourceRows c)[j.val]'hjl = (sourceRows c)[(sourceRows c).findIdx (fun e => e.wide == remote.wide)]'hjl' := by simp [hv]
      rw [this]; simpa using hp
    · simp [sourceRows]

/-! ## Per-server tests on a lookup row -/

theorem cast_u8_usize (i : U8) : (UScalar.cast .Usize i).val = i.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : i.val < 2 ^ 8 := by scalar_tac
  have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide)
    (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
  omega

/-- `removed`: bit `server` of the removed mask, for the first 64 servers. -/
theorem removed_spec (p : Pending S A) (i : Usize) :
    lookup.removed p i = ok (decide (i.val < 64 ∧ p.removed.val.testBit i.val = true)) := by
  unfold lookup.removed
  by_cases h : i ≥ 64#usize
  · have : ¬ i.val < 64 := by scalar_tac
    simp [h, this]
  · have hlt : i.val < 64 := by scalar_tac
    obtain ⟨z, hz, hzv, -⟩ := TableProofs.ok_of_spec (UScalar.ShiftRight_spec p.removed i
      (by simpa using hlt))
    obtain ⟨w, hw, hwv, -⟩ := TableProofs.ok_of_spec (UScalar.and_spec z 1#u64)
    simp only [h, ↓reduceIte, hz, bind_ok, hw]
    congr 1
    have hwv' : w.val = (p.removed.val >>> i.val) % 2 := by
      rw [hwv, UScalar.val_and, hzv]
      simp [Nat.and_one_is_mod]
    have heq : (w = 1#u64) ↔ w.val = 1 := by
      constructor
      · rintro rfl; rfl
      · intro hv; exact UScalar.eq_of_val_eq (by simpa using hv)
    simp only [heq, hwv', hlt, true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    simp

/-- `round_place`'s loop from position `k`: `k` plus the place of server
`i` in the rest of the round. -/
theorem round_place_loop_spec (p : Pending S A) (i : Usize) (hc : p.round_count.val ≤ S.val) :
    ∀ (n : Nat) (k : Usize), p.round_count.val - k.val = n → k.val ≤ p.round_count.val →
      ∃ r, lookup.round_place_loop p i k = ok r ∧ r.val = k.val +
        ((p.round.val.take p.round_count.val).drop k.val).findIdx fun x => x.val == i.val := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = p.round_count.val := by omega
    have hnot : ¬ k < p.round_count := by scalar_tac
    have : (p.round.val.take p.round_count.val).drop k.val = [] := by
      apply List.drop_eq_nil_of_le; simp [he]
    refine ⟨p.round_count, ?_, ?_⟩
    · rw [lookup.round_place_loop]; simp only [hnot, ↓reduceIte]
    · rw [this]; simp [he]
  | succ n ih =>
    intro k hn hle
    have hlt : k < p.round_count := by scalar_tac
    have hS : k < S := by scalar_tac
    have hSv : k.val < S.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hlen : k.val < (p.round.val.take p.round_count.val).length := by simp; omega
    have hdrop : (p.round.val.take p.round_count.val).drop k.val =
        p.round.val[k.val]'(by rw [array_length]; exact hSv) ::
          (p.round.val.take p.round_count.val).drop k1.val := by
      rw [List.drop_eq_getElem_cons hlen, hv]; simp
    rw [lookup.round_place_loop]
    simp only [hlt, hS, ↓reduceIte, index_ok p.round k hSv, bind_ok, lift, hdrop, List.findIdx_cons]
    by_cases hx : UScalar.cast .Usize (p.round.val[k.val]'(by rw [array_length]; exact hSv)) = i
    · have : (p.round.val[k.val]'(by rw [array_length]; exact hSv)).val = i.val := by
        rw [← cast_u8_usize, hx]
      exact ⟨k, by simp [hx], by simp [this]⟩
    · have : (p.round.val[k.val]'(by rw [array_length]; exact hSv)).val ≠ i.val := by
        intro he; apply hx; apply UScalar.eq_of_val_eq; rw [cast_u8_usize, he]
      have hb : ((p.round.val[k.val]'(by rw [array_length]; exact hSv)).val == i.val) = false := by simpa using this
      obtain ⟨r, hr, hrv⟩ := ih k1 (by omega) (by omega)
      refine ⟨r, ?_, ?_⟩
      · simp only [hx, ↓reduceIte, hadd, bind_ok]; exact hr
      · rw [hrv, hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- `round_place`: the place of server `i` in the round, or the round's
length when it is not there. -/
theorem round_place_spec (p : Pending S A) (i : Usize) (hc : p.round_count.val ≤ S.val) :
    ∃ r, lookup.round_place p i = ok r ∧
      r.val = (p.round.val.take p.round_count.val).findIdx fun x => x.val == i.val := by
  obtain ⟨r, hr, hrv⟩ := round_place_loop_spec p i hc _ 0#usize rfl (by simp)
  exact ⟨r, hr, by simpa using hrv⟩

/-- `in_round`: some entry of the round names server `i`. -/
theorem in_round_spec (p : Pending S A) (i : Usize) (hc : p.round_count.val ≤ S.val) :
    lookup.in_round p i =
      ok ((p.round.val.take p.round_count.val).any fun x => x.val == i.val) := by
  obtain ⟨r, hr, hrv⟩ := round_place_spec p i hc
  have hlen : (p.round.val.take p.round_count.val).length = p.round_count.val := by
    simp [array_length]; omega
  unfold lookup.in_round
  simp only [hr, bind_ok, ok.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, List.any_eq_true, ← List.findIdx_lt_length, hlen]
  constructor
  · intro h; scalar_tac
  · intro h; scalar_tac

/-- `sends`: the per-server counter of the lookup's transport. -/
def sendCount (p : Pending S A) (i : Nat) (tcp : Bool) : Nat :=
  if tcp then (p.tcp_sends.val.getD i 0#u32).val else (p.udp_sends.val.getD i 0#u32).val

theorem sends_spec (p : Pending S A) (i : Usize) (tcp : Bool) :
    ∃ v, lookup.sends p i tcp = ok v ∧ v.val = sendCount p i.val tcp := by
  unfold lookup.sends
  by_cases h : i ≥ S
  · refine ⟨0#u32, by simp [h], ?_⟩
    have hv : S.val ≤ i.val := by scalar_tac
    have h1 : p.tcp_sends.val.length ≤ i.val := by rw [array_length]; exact hv
    have h2 : p.udp_sends.val.length ≤ i.val := by rw [array_length]; exact hv
    cases tcp <;>
      simp [sendCount, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
        List.getElem?_eq_none h2]
  · have hv : i.val < S.val := by scalar_tac
    cases tcp with
    | true =>
      refine ⟨_, by simp only [h, ↓reduceIte, Bool.false_eq_true, index_ok _ _ hv]; rfl, ?_⟩
      have hl : i.val < p.tcp_sends.val.length := by rw [array_length]; exact hv
      simp [sendCount, List.getElem?_eq_getElem hl]
    | false =>
      refine ⟨_, by simp only [h, ↓reduceIte, Bool.false_eq_true, index_ok _ _ hv]; rfl, ?_⟩
      have hl : i.val < p.udp_sends.val.length := by rw [array_length]; exact hv
      simp [sendCount, List.getElem?_eq_getElem hl]

/-- `eligible`: not removed and sent to fewer than `retry` times on the
lookup's transport. -/
theorem eligible_spec (p : Pending S A) (i : Usize) (retry : U32) :
    lookup.eligible p i retry = ok (decide (¬ (i.val < 64 ∧ p.removed.val.testBit i.val = true) ∧
      sendCount p i.val p.tcp < retry.val)) := by
  obtain ⟨v, hv, hvv⟩ := sends_spec p i p.tcp
  unfold lookup.eligible
  rw [removed_spec]
  by_cases hr : i.val < 64 ∧ p.removed.val.testBit i.val = true
  · simp [hr]
  · have hr' : decide (i.val < 64 ∧ p.removed.val.testBit i.val = true) = false := by simp [hr]
    simp only [hr', Bool.false_eq_true, ↓reduceIte, hv, bind_ok]
    rw [← hvv]
    simp [hr]

/-! ## The next servers, by index -/

/-- Server `i` is eligible: not removed, and sent to fewer than `retry`
times on the lookup's transport (`eligibleServers`). -/
def eligibleAt (retry : Nat) (p : Pending S A) (i : Nat) : Bool :=
  decide (¬ (i < 64 ∧ p.removed.val.testBit i = true) ∧ sendCount p i p.tcp < retry)

/-- Some entry of the round names server `i`. -/
def inRoundAt (p : Pending S A) (i : Nat) : Bool :=
  (p.round.val.take p.round_count.val).any fun x => x.val == i

/-- Server `i` is next (`NextServer`): eligible, and the preferred server,
or with none preferred not yet in the round unless every eligible server is. -/
def isNextAt (retry : Nat) (p : Pending S A) (allIn : Bool) (i : Nat) : Bool :=
  eligibleAt retry p i &&
    match p.preferred with
    | none => allIn || !inRoundAt p i
    | some j => j.val == i

theorem is_next_spec (p : Pending S A) (i : Usize) (retry : U32) (allIn : Bool)
    (hc : p.round_count.val ≤ S.val) :
    lookup.is_next p i retry allIn = ok (isNextAt retry.val p allIn i.val) := by
  unfold lookup.is_next
  rw [eligible_spec p i retry]
  unfold isNextAt eligibleAt
  generalize decide (¬ (i.val < 64 ∧ p.removed.val.testBit i.val = true) ∧
    sendCount p i.val p.tcp < retry.val) = e
  cases e with
  | false => simp
  | true =>
    simp only [↓reduceIte, bind_ok, Bool.true_and]
    cases hp : p.preferred with
    | none =>
      cases allIn
      · simp only [Bool.false_eq_true, ↓reduceIte, in_round_spec p i hc, bind_ok, Bool.false_or]
        unfold inRoundAt
        cases (List.take p.round_count.val p.round.val).any fun x => x.val == i.val <;> rfl
      · simp
    | some j =>
      simp only [lift, bind_ok]
      congr 1
      have : (UScalar.cast .Usize j = i) ↔ j.val = i.val := by
        constructor
        · intro h; rw [← cast_u8_usize, h]
        · intro h; apply UScalar.eq_of_val_eq; rw [cast_u8_usize, h]
      by_cases hji : j.val = i.val
      · simp [this, hji]
      · simp [this, hji]

/-- The servers a row's request gives, as indices. -/
def serverCount (p : Pending S A) : Nat := min p.request.server_count.val S.val

theorem server_count_spec (l : Lookup S) :
    ∃ n : Usize, lookup.server_count l = ok n ∧ n.val = min l.server_count.val S.val := by
  unfold lookup.server_count
  by_cases h : l.server_count < S
  · exact ⟨l.server_count, by simp [h], by have : l.server_count.val < S.val := by scalar_tac
                                           omega⟩
  · exact ⟨S, by simp [h], by have : ¬ l.server_count.val < S.val := by scalar_tac
                              omega⟩

theorem range_drop_cons {n k : Nat} (h : k < n) :
    (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

/-- A server row of the request, by index. -/
def serverRow (p : Pending S A) (j : Nat) : Endpoint := p.request.servers.val.getD j Endpoint.ZERO

/-- Some next server has a source of its family. -/
def routeAt (c : Config P X) (isNext : Nat → Bool) (p : Pending S A) (j : Nat) : Bool :=
  isNext j && (sourceRows c).any fun e => e.wide == (serverRow p j).wide

theorem has_route_loop_spec (p : Pending S A) (c : Config P X) (allIn : Bool)
    (isNext : Nat → Bool) (hsrc : c.source_count.val ≤ P.val)
    (hnext : ∀ j : Usize, j.val < S.val → lookup.is_next p j c.retry_limit allIn = ok (isNext j.val))
    (count : Usize) (hcount : count.val ≤ S.val) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      tick.has_route_loop p.request p.current p.attempts p.attempt_count p.removed p.round
        p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.remaining p.tcp p.edns
        p.udp_size p.middle_size_tried p.preferred c.work_limit c.max_retained c.max_lookups
        c.udp_receive c.udp_minimum c.no_history c.retry_limit c.tcp_wait c.server_idle c.sources
        c.source_count c.excluded c.excluded_count c.listeners c.listener_count c.unicast c.unicast_count
        c.server_hold_ms c.held_max allIn c.retry_limit count k =
      ok (((List.range count.val).drop k.val).any (routeAt c isNext p)) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = count.val := by omega
    have hnot : ¬ k < count := by scalar_tac
    rw [tick.has_route_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp [he])]
    rfl
  | succ n ih =>
    intro k hn hle
    have hlt : k < count := by scalar_tac
    have hS : k < S := by scalar_tac
    have hSv : k.val < S.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    rw [tick.has_route_loop]
    simp only [hlt, hS, ↓reduceIte]
    rw [hnext k hSv, range_drop_cons (by omega), List.any_cons]
    simp only [bind_ok]
    have hrest := ih k1 (by omega) (by omega)
    rw [hv] at hrest
    cases hk : isNext k.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, routeAt, hk,
        Bool.false_and, Bool.false_or]
    | true =>
      simp only [↓reduceIte, index_ok _ _ hSv, bind_ok]
      obtain ⟨j, hj, hjv⟩ := source_for_rows c (p.request.servers.val[k.val]'(by
        rw [array_length]; exact hSv)) hsrc
      have hrow : serverRow p k.val = p.request.servers.val[k.val]'(by
          rw [array_length]; exact hSv) := by
        rw [serverRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [array_length]; exact hSv)]; rfl
      have hany : (j < c.source_count) ↔
          ((sourceRows c).any fun e => e.wide == (serverRow p k.val).wide) = true := by
        rw [hrow]
        have hl := sourceRows_length c hsrc
        constructor
        · intro h
          have : j.val < (sourceRows c).length := by rw [hl]; scalar_tac
          rw [hjv] at this
          exact List.any_eq_true.mpr ⟨_, List.getElem_mem this, List.findIdx_getElem (w := this)⟩
        · intro h
          have := List.findIdx_lt_length_of_exists (p := fun (e : Endpoint) => e.wide ==
            (p.request.servers.val[k.val]'(by rw [array_length]; exact hSv)).wide)
            (by obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h; exact ⟨x, hx, hpx⟩)
          rw [← hjv, hl] at this
          scalar_tac
      by_cases hjs : j < c.source_count
      · have := hany.mp hjs
        simp only [routeAt, hk, Bool.true_and, this, Bool.true_or]
        have hjs' : j.val < c.source_count.val := by scalar_tac
        simp [hj, hjs, hjs']
      · have hf : ((sourceRows c).any fun e => e.wide == (serverRow p k.val).wide) = false := by
          cases h : ((sourceRows c).any fun e => e.wide == (serverRow p k.val).wide)
          · rfl
          · exact absurd (hany.mpr h) hjs
        simp only [routeAt, hk, Bool.true_and, hf, Bool.false_or]
        have hjs' : ¬ j.val < c.source_count.val := by scalar_tac
        simp [hj, hjs, hjs', hadd, hrest]

/-- `has_route`: some server index below the request's count is next and
has a source of its family. -/
theorem has_route_spec (p : Pending S A) (c : Config P X) (allIn : Bool)
    (isNext : Nat → Bool) (hsrc : c.source_count.val ≤ P.val)
    (hnext : ∀ j : Usize, j.val < S.val → lookup.is_next p j c.retry_limit allIn = ok (isNext j.val)) :
    tick.has_route p c allIn = ok ((List.range (serverCount p)).any (routeAt c isNext p)) := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  unfold tick.has_route
  rw [hn, bind_ok]
  have := has_route_loop_spec p c allIn isNext hsrc hnext n (by omega) _ 0#usize rfl (by simp)
  rw [this]
  simp [serverCount, hnv]

/-- With the row's own `is_next`: `has_route` is true exactly when some
next server index (`isNextAt`) has a source of its family. -/
theorem has_route_rows (p : Pending S A) (c : Config P X) (allIn : Bool)
    (hsrc : c.source_count.val ≤ P.val) (hc : p.round_count.val ≤ S.val) :
    tick.has_route p c allIn =
      ok ((List.range (serverCount p)).any (routeAt c (isNextAt c.retry_limit.val p allIn) p)) :=
  has_route_spec p c allIn _ hsrc (fun j _ => is_next_spec p j c.retry_limit allIn hc)


/-! ## `all_in_round`, by index -/

theorem all_in_round_loop_spec (p : Pending S A) (retry : U32) (count : Usize)
    (hc : p.round_count.val ≤ S.val) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      lookup.all_in_round_loop p.request p.current p.attempts p.attempt_count p.removed p.round
        p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.remaining p.tcp p.edns
        p.udp_size p.middle_size_tried p.preferred retry count k =
      ok (((List.range count.val).drop k.val).all
        fun i => !eligibleAt retry.val p i || inRoundAt p i) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = count.val := by omega
    have hnot : ¬ k < count := by scalar_tac
    rw [lookup.all_in_round_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp [he])]
    rfl
  | succ n ih =>
    intro k hn hle
    have hlt : k < count := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hrest := ih k1 (by omega) (by omega)
    rw [hv] at hrest
    rw [lookup.all_in_round_loop]
    simp only [hlt, ↓reduceIte]
    have hel : lookup.eligible p k retry = ok (eligibleAt retry.val p k.val) := eligible_spec p k retry
    have hir : lookup.in_round p k = ok (inRoundAt p k.val) := in_round_spec p k hc
    rw [hel, range_drop_cons (by omega), List.all_cons]
    simp only [bind_ok]
    cases he : eligibleAt retry.val p k.val with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, Bool.not_false,
        Bool.true_or, Bool.true_and]
    | true =>
      simp only [↓reduceIte, hir, bind_ok, Bool.not_true, Bool.false_or]
      cases hr : inRoundAt p k.val with
      | false => rfl
      | true => simp only [↓reduceIte, hadd, bind_ok, hrest, Bool.true_and]

/-- `all_in_round`: every eligible server index is in the round. -/
theorem all_in_round_rows (p : Pending S A) (retry : U32) (hc : p.round_count.val ≤ S.val) :
    lookup.all_in_round p retry =
      ok ((List.range (serverCount p)).all fun i => !eligibleAt retry.val p i || inRoundAt p i) := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  unfold lookup.all_in_round
  rw [hn, bind_ok]
  rw [all_in_round_loop_spec p retry n hc _ 0#usize rfl (by simp)]
  simp [serverCount, hnv]

/-! ## The next servers against the spec

Under `RowOk` and `S ≤ 64` (`Rel.capS`), each index test is the spec's
test on the server the index names: `eligibleAt_iff` (`eligibleServers`),
`inRoundAt_iff` (the round), `isNextAt_iff` (`NextServer`, with `all_in`
the spec's `all` test, `all_in_round_spec`), and `has_route_spec_view`
(`resourceFailure`'s condition). -/

/-- The row's servers, as the spec's lookup holds them. -/
abbrev serversView (p : Pending S A) : List Dns.Endpoint := (lookupView p.request).servers

/-- The spec's `all` test of `NextServer`: every eligible server is in the
round. -/
def allInSpec (cfg : DnsEngine.Config) (p : Pending S A) : Bool :=
  (DnsEngine.eligibleServers cfg (pendView p)).all fun r => decide (r ∈ (pendView p).round)

theorem serversView_length (p : Pending S A) : (serversView p).length = serverCount p := by
  simp [serversView, lookupView, serverCount, array_length]

theorem serversView_get (p : Pending S A) (i : Nat) (hi : i < (serversView p).length) :
    (serversView p)[i] = epView (serverRow p i) := by
  have hS : i < S.val := by
    rw [serversView_length] at hi; exact lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hl : i < p.request.servers.val.length := by rw [array_length]; exact hS
  simp [serversView, lookupView, serverRow, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl]

theorem mem_serversView (p : Pending S A) (e : Dns.Endpoint) :
    e ∈ serversView p ↔ ∃ i, ∃ _ : i < serverCount p, e = epView (serverRow p i) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (serversView_length p) ▸ hi, serversView_get p i hi⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (serversView p).length := (serversView_length p).symm ▸ hi
    exact ⟨i, hi', serversView_get p i hi'⟩

theorem getElem_inj {sv : List Dns.Endpoint} (h : sv.Nodup) {i j : Nat} (hi : i < sv.length)
    (hj : j < sv.length) (he : sv[i] = sv[j]) : i = j :=
  (List.Nodup.getElem_inj_iff h).mp he

/-- A removed-mask bit names a server exactly (`removedView`). -/
theorem mem_removedView {sv : List Dns.Endpoint} (h : sv.Nodup) (mask : Nat) (i : Nat)
    (hi : i < sv.length) : sv[i] ∈ removedView sv mask ↔ mask.testBit i = true := by
  have hz : ∀ x, x ∈ (List.range sv.length).zip sv ↔ ∃ k, ∃ hk : k < sv.length, x = (k, sv[k]) := by
    intro x
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < sv.length := by simpa using hk
      exact ⟨k, hk', by simp [List.getElem_zip]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, by simpa using hk, by simp [List.getElem_zip]⟩
  unfold removedView
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hsome⟩
    obtain ⟨k, hk, rfl⟩ := (hz x).mp hx
    by_cases hb : mask.testBit k = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at hsome
      rwa [← getElem_inj h hk hi hsome]
    · simp [hb] at hsome
  · intro hb
    exact ⟨(i, sv[i]), (hz _).mpr ⟨i, hi, rfl⟩, by simp [hb]⟩

/-- A send-log entry names server `i` exactly when its index is `i`. -/
theorem serverAt_eq {sv : List Dns.Endpoint} (h : sv.Nodup) (x : U8) (hx : x.val < sv.length)
    (i : Nat) (hi : i < sv.length) : serverAt sv x = sv[i] ↔ x.val = i := by
  have : serverAt sv x = sv[x.val] := by
    simp [serverAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
  rw [this]
  constructor
  · exact getElem_inj h hx hi
  · rintro rfl; rfl

/-- The spec's count of sends to server `i` on transport `tcp` is the log's. -/
theorem sentTo_count {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p) (i : Nat)
    (hi : i < (serversView p).length) (tcp : Bool) :
    ((pendView p).sentTo.filter fun x => x.1 == (serversView p)[i] && x.2 == tcp).length =
      sendsTo (p.sent.val.take p.sent_count.val) i tcp := by
  simp only [pendView, List.filter_map, List.length_map, sendsTo]
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [Function.comp, sentView]
  have hsrv := serverAt_eq h.servers x.server (h.sentIndex x hx) i hi
  by_cases he : x.server.val = i
  · have : serverAt (serversView p) x.server = (serversView p)[i] := hsrv.mpr he
    simp [this, he]
  · have : serverAt (serversView p) x.server ≠ (serversView p)[i] := fun h' => he (hsrv.mp h')
    simp [this, he]

theorem sendCount_view {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p) (i : Nat)
    (hi : i < (serversView p).length) :
    sendCount p i p.tcp =
      ((pendView p).sentTo.filter fun x => x.1 == (serversView p)[i] && x.2 == (pendView p).tcp).length := by
  have hS : i < S.val := by
    rw [serversView_length] at hi; exact lt_of_lt_of_le hi (Nat.min_le_right _ _)
  rw [show (pendView p).tcp = p.tcp from rfl, sentTo_count h i hi]
  unfold sendCount
  cases p.tcp
  · exact h.udpSends i hS
  · exact h.tcpSends i hS

/-- `eligibleAt` is membership in the spec's `eligibleServers`. -/
theorem eligibleAt_iff {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p)
    (hS : S.val ≤ 64) (i : Nat) (hi : i < serverCount p) :
    eligibleAt cfg.retryLimit p i = true ↔
      epView (serverRow p i) ∈ DnsEngine.eligibleServers cfg (pendView p) := by
  have hi' : i < (serversView p).length := (serversView_length p).symm ▸ hi
  have h64 : i < 64 := by
    have : serverCount p ≤ S.val := Nat.min_le_right _ _
    omega
  rw [← serversView_get p i hi']
  unfold DnsEngine.eligibleServers DnsEngine.liveServers eligibleAt
  have hrem : (serversView p)[i] ∈ (pendView p).removed ↔ p.removed.val.testBit i = true :=
    mem_removedView h.servers p.removed.val i hi'
  simp only [List.mem_filter, decide_eq_true_eq]
  rw [← sendCount_view h i hi']
  have hmem : (serversView p)[i] ∈ (pendView p).request.servers := List.getElem_mem hi'
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨⟨hmem, ?_⟩, hc⟩
    rw [hrem]
    exact fun hb => hr ⟨h64, hb⟩
  · rintro ⟨⟨_, hr⟩, hc⟩
    rw [hrem] at hr
    exact ⟨fun hb => hr hb.2, hc⟩

/-- `inRoundAt` is membership in the spec's round. -/
theorem inRoundAt_iff {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p) (i : Nat)
    (hi : i < serverCount p) :
    inRoundAt p i = true ↔ epView (serverRow p i) ∈ (pendView p).round := by
  have hi' : i < (serversView p).length := (serversView_length p).symm ▸ hi
  rw [← serversView_get p i hi']
  unfold inRoundAt
  simp only [pendView, List.mem_map, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, (serverAt_eq h.servers x (h.roundIndex x hx) i hi').mpr he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, (serverAt_eq h.servers x (h.roundIndex x hx) i hi').mp he⟩

/-- The spec's preferred server is server `i` exactly when the row's
preferred index is `i`. An index past the servers names the empty address,
which no server has. -/
theorem preferred_iff {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p) (i : Nat)
    (hi : i < serverCount p) :
    (pendView p).preferred = some (epView (serverRow p i)) ↔ ∃ j, p.preferred = some j ∧ j.val = i := by
  have hi' : i < (serversView p).length := (serversView_length p).symm ▸ hi
  rw [← serversView_get p i hi']
  show p.preferred.map (serverAt (serversView p)) = some (serversView p)[i] ↔ _
  cases hp : p.preferred with
  | none => simp
  | some j =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    by_cases hj : j.val < (serversView p).length
    · exact serverAt_eq h.servers j hj i hi'
    · have hne : j.val ≠ i := by omega
      simp only [hne, iff_false]
      intro he
      have hjn : (serversView p).length ≤ j.val := Nat.le_of_not_lt hj
      have hd : serverAt (serversView p) j = ⟨[], 0⟩ := by
        simp only [serverAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hjn, Option.getD_none]
      rw [hd, serversView_get p i hi'] at he
      have hl := congrArg (fun e : Dns.Endpoint => e.addr.length) he
      simp only [epView, addrView_length, List.length_nil] at hl
      unfold width at hl
      split at hl <;> omega

/-- `isNextAt` with the spec's `all` test is `NextServer`. -/
theorem isNextAt_iff {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p)
    (hS : S.val ≤ 64) (i : Nat) (hi : i < serverCount p) :
    isNextAt cfg.retryLimit p (allInSpec cfg p) i = true ↔
      DnsEngine.NextServer cfg (pendView p) (epView (serverRow p i)) := by
  unfold isNextAt DnsEngine.NextServer
  rw [Bool.and_eq_true, eligibleAt_iff h hS i hi, ← inRoundAt_iff h i hi]
  have hnone : (pendView p).preferred = none ↔ p.preferred = none := by
    show p.preferred.map _ = none ↔ _
    simp
  apply and_congr_right
  intro _
  cases hp : p.preferred with
  | none =>
    have : (pendView p).preferred = none := hnone.mpr hp
    simp only [this, reduceCtorEq, false_or, true_and, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, allInSpec]
    constructor
    · rintro (ha | hr)
      · exact Or.inr ha
      · exact Or.inl (by simp [hr])
    · rintro (hr | ha)
      · exact Or.inr (by simpa using hr)
      · exact Or.inl ha
  | some j =>
    have : (pendView p).preferred ≠ none := fun h' => by rw [hnone] at h'; simp [hp] at h'
    simp only [beq_iff_eq, this, false_and, or_false]
    constructor
    · intro hj
      exact (preferred_iff h i hi).mpr ⟨j, hp, hj⟩
    · intro hpref
      obtain ⟨j', hj', hv⟩ := (preferred_iff h i hi).mp hpref
      rw [hp] at hj'
      cases hj'
      exact hv

/-- Every server the spec's lookup holds is an index's. -/
theorem eligible_index {cfg : DnsEngine.Config} {p : Pending S A} {e : Dns.Endpoint}
    (he : e ∈ DnsEngine.eligibleServers cfg (pendView p)) :
    ∃ i, ∃ _ : i < serverCount p, e = epView (serverRow p i) := by
  unfold DnsEngine.eligibleServers DnsEngine.liveServers at he
  exact (mem_serversView p e).mp (List.mem_filter.mp (List.mem_filter.mp he).1).1

/-- The index form of the `all` test is the spec's. -/
theorem allIn_rows {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p) (hS : S.val ≤ 64) :
    (List.range (serverCount p)).all (fun i => !eligibleAt cfg.retryLimit p i || inRoundAt p i) =
      allInSpec cfg p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, allInSpec, decide_eq_true_eq]
  constructor
  · intro hall e he
    obtain ⟨i, hi, rfl⟩ := eligible_index he
    rcases hall i hi with hn | hr
    · have := (eligibleAt_iff h hS i hi).mpr he
      rw [hn] at this; cases this
    · exact (inRoundAt_iff h i hi).mp hr
  · intro hall i hi
    cases he : eligibleAt cfg.retryLimit p i with
    | false => exact Or.inl rfl
    | true => exact Or.inr ((inRoundAt_iff h i hi).mpr (hall _ ((eligibleAt_iff h hS i hi).mp he)))

/-- `all_in_round` computes the spec's `all` test. -/
theorem all_in_round_spec {cfg : DnsEngine.Config} {c : Config P X} (hag : Agrees c cfg)
    {p : Pending S A} (h : RowOk cfg p) (hS : S.val ≤ 64) :
    lookup.all_in_round p c.retry_limit = ok (allInSpec cfg p) := by
  rw [all_in_round_rows p c.retry_limit h.roundCount, hag.retry, allIn_rows h hS]

/-- `has_route` with the spec's `all` test is the spec's condition for a
send to be possible: some next server has a source of its family. It is
false exactly when `ServiceOne.resourceFailure`'s condition holds. -/
theorem has_route_spec_view {cfg : DnsEngine.Config} {c : Config P X} (hag : Agrees c cfg)
    {p : Pending S A} (h : RowOk cfg p) (hS : S.val ≤ 64) :
    ∃ b, tick.has_route p c (allInSpec cfg p) = ok b ∧
      (b = true ↔ ∃ e l, DnsEngine.NextServer cfg (pendView p) e ∧ l ∈ cfg.sources ∧
        DnsEngine.SameFamily l e) := by
  refine ⟨_, has_route_rows p c _ hag.sourceCount h.roundCount, ?_⟩
  rw [hag.retry]
  simp only [List.any_eq_true, List.mem_range, routeAt, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, hnext, x, hx, hw⟩
    refine ⟨_, epView x, (isNextAt_iff h hS i hi).mp hnext, ?_, ?_⟩
    · rw [hag.sources]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · rw [sameFamily_view]; exact hw
  · rintro ⟨e, l, hnext, hl, hfam⟩
    obtain ⟨i, hi, rfl⟩ := eligible_index hnext.1
    rw [hag.sources] at hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact ⟨i, hi, (isNextAt_iff h hS i hi).mpr hnext, x, hx, (sameFamily_view _ _).mp hfam⟩


/-! ## `open_choice` -/

theorem openingTo_test (e : Endpoint) (row : Open) :
    table.OpeningTo.Insts.Fictionet_engine_dnsTableTestOpen.test e row =
      ok (decide (epView row.remote = epView e)) := same_spec row.remote e

/-- An open is waiting to server row `e` (the Rust test, by view). -/
def openingTo (opening : Array Open C) (count : Usize) (e : Endpoint) : Bool :=
  (opening.val.take count.val).any fun o => decide (epView o.remote = epView e)

/-- What `open_choice` returns, at index level: the first next server
index from `k` on that has an open waits for it, the first that has a
source of its family opens from the first such source, and with neither
there is nothing. -/
def OpenPost (c : Config P X) (isNext : Nat → Bool) (p : Pending S A) (opening : Array Open C)
    (count : Usize) (n k : Nat) : tick.OpenChoice → Prop
  | .Wait => ∃ i, k ≤ i ∧ i < n ∧ isNext i = true ∧ openingTo opening count (serverRow p i) = true
  | .Open l e => ∃ i, k ≤ i ∧ i < n ∧ isNext i = true ∧
      openingTo opening count (serverRow p i) = false ∧ e = serverRow p i ∧
      l ∈ sourceRows c ∧ l.wide = e.wide
  | .Nothing => ∀ i, k ≤ i → i < n → isNext i = true →
      openingTo opening count (serverRow p i) = false ∧
      ((sourceRows c).any fun e => e.wide == (serverRow p i).wide) = false

theorem open_choice_loop_spec (p : Pending S A) (c : Config P X) (opening : Array Open C)
    (ocount : Usize) (allIn : Bool) (isNext : Nat → Bool) (hsrc : c.source_count.val ≤ P.val)
    (hoc : ocount.val ≤ C.val)
    (hnext : ∀ j : Usize, j.val < S.val → lookup.is_next p j c.retry_limit allIn = ok (isNext j.val))
    (count : Usize) (hcount : count.val ≤ S.val) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      ∃ r, tick.open_choice_loop p.request p.current p.attempts p.attempt_count p.removed p.round
        p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.remaining p.tcp p.edns
        p.udp_size p.middle_size_tried p.preferred c.work_limit c.max_retained c.max_lookups
        c.udp_receive c.udp_minimum c.no_history c.retry_limit c.tcp_wait c.server_idle c.sources
        c.source_count c.excluded c.excluded_count c.listeners c.listener_count c.unicast c.unicast_count
        c.server_hold_ms c.held_max opening ocount allIn c.retry_limit count k =
        ok r ∧ OpenPost c isNext p opening ocount count.val k.val r := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have hnot : ¬ k < count := by scalar_tac
    refine ⟨.Nothing, ?_, ?_⟩
    · rw [tick.open_choice_loop]; simp only [hnot, ↓reduceIte]
    · intro i hk hi; omega
  | succ n ih =>
    intro k hn hle
    have hlt : k < count := by scalar_tac
    have hS : k < S := by scalar_tac
    have hSv : k.val < S.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    obtain ⟨r, hr, hpost⟩ := ih k1 (by omega) (by omega)
    have hrow : serverRow p k.val = p.request.servers.val[k.val]'(by
        rw [array_length]; exact hSv) := by
      rw [serverRow, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [array_length]; exact hSv)]; rfl
    -- The rest from `k + 1` on, when index `k` does not stop the loop.
    have hskip : ∀ (hk : isNext k.val = true → openingTo opening ocount (serverRow p k.val) = false ∧
        ((sourceRows c).any fun e => e.wide == (serverRow p k.val).wide) = false),
        OpenPost c isNext p opening ocount count.val k1.val r →
        OpenPost c isNext p opening ocount count.val k.val r := by
      intro hk hp
      cases r with
      | Wait => obtain ⟨i, h1, h2, h3, h4⟩ := hp; exact ⟨i, by omega, h2, h3, h4⟩
      | Open l e => obtain ⟨i, h1, h2, h3⟩ := hp; exact ⟨i, by omega, h2, h3⟩
      | Nothing =>
        intro i h1 h2 h3
        by_cases hik : i = k.val
        · subst hik; exact hk h3
        · exact hp i (by omega) h2 h3
    rw [tick.open_choice_loop]
    simp only [hlt, hS, ↓reduceIte, hnext k hSv, bind_ok]
    cases hk : isNext k.val with
    | false =>
      refine ⟨r, by simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hr], ?_⟩
      exact hskip (fun h => by rw [hk] at h; cases h) hpost
    | true =>
      simp only [↓reduceIte, index_ok _ _ hSv, bind_ok]
      rw [any_spec _ _ _ (openingTo_test _) opening ocount hoc]
      simp only [bind_ok]
      have ho : openingTo opening ocount (serverRow p k.val) =
          (opening.val.take ocount.val).any fun o =>
            decide (epView o.remote = epView (p.request.servers.val[k.val]'(by
              rw [array_length]; exact hSv))) := by rw [hrow]; rfl
      cases hop : openingTo opening ocount (serverRow p k.val) with
      | true =>
        rw [ho] at hop
        exact ⟨.Wait, by simp [hop], k.val, le_refl _, by scalar_tac, hk, by rw [ho]; exact hop⟩
      | false =>
        rw [ho] at hop
        simp only [hop, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨j, hj, hjv⟩ := source_for_rows c (p.request.servers.val[k.val]'(by
          rw [array_length]; exact hSv)) hsrc
        have hl := sourceRows_length c hsrc
        rw [hj, bind_ok]
        by_cases hjs : j.val < c.source_count.val
        · have hjP : j < P := by scalar_tac
          have hjc : j < c.source_count := by scalar_tac
          have hjP' : j.val < P.val := by scalar_tac
          simp only [hjP, hjc, ↓reduceIte, index_ok _ _ hjP', bind_ok]
          refine ⟨_, rfl, k.val, le_refl _, by scalar_tac, hk, by rw [ho]; exact hop, hrow.symm, ?_, ?_⟩
          · have : j.val < (sourceRows c).length := by rw [hl]; exact hjs
            have hm := List.getElem_mem this
            simpa [sourceRows] using hm
          · have hjl : j.val < (sourceRows c).length := by rw [hl]; exact hjs
            rw [hjv] at hjl
            have hp := List.findIdx_getElem (w := hjl)
            have heq : c.sources.val[j.val]'(by rw [array_length]; exact hjP') =
                (sourceRows c)[(sourceRows c).findIdx (fun e => e.wide ==
                  (p.request.servers.val[k.val]'(by rw [array_length]; exact hSv)).wide)]'hjl := by
              simp [sourceRows, hjv]
            rw [heq]
            simpa using hp
        · have hnone : ((sourceRows c).any fun e => e.wide == (serverRow p k.val).wide) = false := by
            cases h : ((sourceRows c).any fun e => e.wide == (serverRow p k.val).wide)
            · rfl
            · exfalso
              obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h
              have := List.findIdx_lt_length_of_exists (p := fun (e : Endpoint) => e.wide ==
                (p.request.servers.val[k.val]'(by rw [array_length]; exact hSv)).wide)
                ⟨x, hx, by rw [← hrow]; exact hpx⟩
              rw [← hjv, hl] at this
              exact hjs this
          have hrest : tick.open_choice_loop p.request p.current p.attempts p.attempt_count
              p.removed p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next
              p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred c.work_limit
              c.max_retained c.max_lookups c.udp_receive c.udp_minimum c.no_history c.retry_limit
              c.tcp_wait c.server_idle c.sources c.source_count c.excluded c.excluded_count c.listeners c.listener_count c.unicast c.unicast_count
              c.server_hold_ms c.held_max opening
              ocount allIn c.retry_limit count k1 = ok r := hr
          refine ⟨r, ?_, hskip (fun _ => ⟨by rw [ho]; exact hop, hnone⟩) hpost⟩
          have hjc : ¬ j < c.source_count := by scalar_tac
          by_cases hjP : j < P
          · simp [hjP, hjc, hadd, hrest]
          · simp [hjP, hadd, hrest]

/-- `open_choice` against the spec, for a row with `RowOk` under the
spec's `all` test. `Wait`: some next server has an open waiting
(`waitingOpen`). `Open l e`: `e` is a next server with no open waiting and
`l` a configured source of its family (`open`). `Nothing`: no next server
has a source of its family (`resourceFailure`'s TCP condition). -/
theorem open_choice_spec {cfg : DnsEngine.Config} {c : Config P X} (hag : Agrees c cfg)
    {p : Pending S A} (h : RowOk cfg p) (hS : S.val ≤ 64) (opening : Array Open C)
    (ocount : Usize) (hoc : ocount.val ≤ C.val) :
    ∃ r, tick.open_choice p c opening ocount (allInSpec cfg p) = ok r ∧
      match r with
      | .Wait => ∃ e, DnsEngine.NextServer cfg (pendView p) e ∧
          ((opening.val.take ocount.val).map openView).any (fun (_, r, _) => r == e) = true
      | .Open l e => DnsEngine.NextServer cfg (pendView p) (epView e) ∧ epView l ∈ cfg.sources ∧
          DnsEngine.SameFamily (epView l) (epView e) ∧
          ((opening.val.take ocount.val).map openView).any (fun (_, r, _) => r == epView e) = false
      | .Nothing => ¬ ∃ e l, DnsEngine.NextServer cfg (pendView p) e ∧ l ∈ cfg.sources ∧
          DnsEngine.SameFamily l e := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  have hnext : ∀ j : Usize, j.val < S.val → lookup.is_next p j c.retry_limit (allInSpec cfg p) =
      ok (isNextAt c.retry_limit.val p (allInSpec cfg p) j.val) :=
    fun j _ => is_next_spec p j c.retry_limit _ h.roundCount
  obtain ⟨r, hr, hpost⟩ := open_choice_loop_spec p c opening ocount (allInSpec cfg p) _
    hag.sourceCount hoc hnext n (by omega) _ 0#usize rfl (by simp)
  have hnc : n.val = serverCount p := by simp [serverCount, hnv]
  rw [hnc, hag.retry] at hpost
  have hany : ∀ e : Endpoint, ((opening.val.take ocount.val).map openView).any
      (fun (_, r, _) => r == epView e) = openingTo opening ocount e := by
    intro e
    simp only [openingTo, List.any_map]
    congr 1
  refine ⟨r, by unfold tick.open_choice; rw [hn, bind_ok]; exact hr, ?_⟩
  cases r with
  | Wait =>
    obtain ⟨i, -, hi, hni, hop⟩ := hpost
    exact ⟨_, (isNextAt_iff h hS i hi).mp hni, by rw [hany]; exact hop⟩
  | Open l e =>
    obtain ⟨i, -, hi, hni, hop, rfl, hl, hw⟩ := hpost
    refine ⟨(isNextAt_iff h hS i hi).mp hni, ?_, (sameFamily_view _ _).mpr hw, by rw [hany]; exact hop⟩
    rw [hag.sources]; exact List.mem_map.mpr ⟨l, hl, rfl⟩
  | Nothing =>
    rintro ⟨e, l, hnext', hl, hfam⟩
    obtain ⟨i, hi, rfl⟩ := eligible_index hnext'.1
    have := (hpost i (Nat.zero_le _) hi ((isNextAt_iff h hS i hi).mpr hnext')).2
    rw [hag.sources] at hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    have hw := (sameFamily_view _ _).mp hfam
    have : ((sourceRows c).any fun e => e.wide == (serverRow p i).wide) = true :=
      List.any_eq_true.mpr ⟨x, hx, by simp [hw]⟩
    simp_all

#print axioms source_for_spec
#print axioms removed_spec
#print axioms in_round_spec
#print axioms eligible_spec
#print axioms is_next_spec
#print axioms has_route_rows
#print axioms all_in_round_spec
#print axioms isNextAt_iff
#print axioms has_route_spec_view
#print axioms open_choice_spec

end DnsEngineRust
