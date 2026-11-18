import DnsEngineRust.Tick

/-! # Tick, part 2: the server and source choice of `ServiceOne`

`source_for_spec`: `Config::source_for` returns the first configured
source of the remote's family, and the source count exactly when the spec
has no source of that family (`SameFamily`, RFC 791 section 3.1, RFC 8200
section 3). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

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

/-- `in_round`: some entry of the round names server `i`. -/
theorem in_round_loop_spec (p : Pending S A) (i : Usize) (hc : p.round_count.val ≤ S.val) :
    ∀ (n : Nat) (k : Usize), p.round_count.val - k.val = n → k.val ≤ p.round_count.val →
      lookup.in_round_loop p i k =
        ok (((p.round.val.take p.round_count.val).drop k.val).any fun x => x.val == i.val) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = p.round_count.val := by omega
    have hnot : ¬ k < p.round_count := by scalar_tac
    rw [lookup.in_round_loop]
    simp only [hnot, ↓reduceIte]
    have : (p.round.val.take p.round_count.val).drop k.val = [] := by
      apply List.drop_eq_nil_of_le; simp [he]
    rw [this]; rfl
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
    rw [lookup.in_round_loop]
    simp only [hlt, hS, ↓reduceIte, index_ok p.round k hSv, bind_ok, lift, hdrop, List.any_cons]
    by_cases hx : UScalar.cast .Usize (p.round.val[k.val]'(by rw [array_length]; exact hSv)) = i
    · have : (p.round.val[k.val]'(by rw [array_length]; exact hSv)).val = i.val := by
        rw [← cast_u8_usize, hx]
      simp [hx, this]
    · have : (p.round.val[k.val]'(by rw [array_length]; exact hSv)).val ≠ i.val := by
        intro he; apply hx; apply UScalar.eq_of_val_eq; rw [cast_u8_usize, he]
      have hb : ((p.round.val[k.val]'(by rw [array_length]; exact hSv)).val == i.val) = false := by simpa using this
      simp only [hx, ↓reduceIte, hadd, bind_ok, hb, Bool.false_or]
      exact ih k1 (by omega) (by omega)

theorem in_round_spec (p : Pending S A) (i : Usize) (hc : p.round_count.val ≤ S.val) :
    lookup.in_round p i =
      ok ((p.round.val.take p.round_count.val).any fun x => x.val == i.val) := by
  have := in_round_loop_spec p i hc _ 0#usize rfl (by simp)
  simpa using this

/-- `sends`: the per-server counter of the lookup's transport. -/
def sendCount (p : Pending S A) (i : Nat) (tcp : Bool) : Nat :=
  if tcp then (p.tcp_sends.val.getD i 0#u32).val else (p.udp_sends.val.getD i 0#u32).val

theorem sends_spec (p : Pending S A) (i : Usize) (tcp : Bool) :
    ∃ v, lookup.sends p i tcp = ok v ∧ (i.val < S.val → v.val = sendCount p i.val tcp) := by
  unfold lookup.sends
  by_cases h : i ≥ S
  · exact ⟨0#u32, by simp [h], fun hl => by scalar_tac⟩
  · have hv : i.val < S.val := by scalar_tac
    cases tcp with
    | true =>
      refine ⟨_, by simp only [h, ↓reduceIte, Bool.false_eq_true, index_ok _ _ hv]; rfl, fun _ => ?_⟩
      have hl : i.val < p.tcp_sends.val.length := by rw [array_length]; exact hv
      simp [sendCount, List.getElem?_eq_getElem hl]
    | false =>
      refine ⟨_, by simp only [h, ↓reduceIte, Bool.false_eq_true, index_ok _ _ hv]; rfl, fun _ => ?_⟩
      have hl : i.val < p.udp_sends.val.length := by rw [array_length]; exact hv
      simp [sendCount, List.getElem?_eq_getElem hl]

/-- `eligible` for a server within the row: not removed and sent to fewer
than `retry` times on the lookup's transport. -/
theorem eligible_spec (p : Pending S A) (i : Usize) (retry : U32) (hi : i.val < S.val) :
    lookup.eligible p i retry = ok (decide (¬ (i.val < 64 ∧ p.removed.val.testBit i.val = true) ∧
      sendCount p i.val p.tcp < retry.val)) := by
  obtain ⟨v, hv, hvv⟩ := sends_spec p i p.tcp
  unfold lookup.eligible
  rw [removed_spec]
  by_cases hr : i.val < 64 ∧ p.removed.val.testBit i.val = true
  · simp [hr]
  · have hr' : decide (i.val < 64 ∧ p.removed.val.testBit i.val = true) = false := by simp [hr]
    simp only [hr', Bool.false_eq_true, ↓reduceIte, hv, bind_ok]
    rw [← hvv hi]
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
    (hi : i.val < S.val) (hc : p.round_count.val ≤ S.val) :
    lookup.is_next p i retry allIn = ok (isNextAt retry.val p allIn i.val) := by
  unfold lookup.is_next
  rw [eligible_spec p i retry hi]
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
        c.source_count c.excluded c.excluded_count allIn c.retry_limit count k =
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
  has_route_spec p c allIn _ hsrc (fun j hj => is_next_spec p j c.retry_limit allIn hj hc)

#print axioms source_for_spec
#print axioms removed_spec
#print axioms in_round_spec
#print axioms eligible_spec
#print axioms is_next_spec
#print axioms has_route_rows

end DnsEngineRust
