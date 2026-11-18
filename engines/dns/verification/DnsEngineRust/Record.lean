import DnsEngineRust.Delay

/-! # Tick, part 3: a send recorded in its lookup row

`record_spec`: `lookup::record` makes the row update of the spec's
`sentState` (RFC 1035 sections 7.1-7.3): the transmission is kept, the
round turns (`nextRound`, through `rotate_spec`), the send is logged and
counted, the middle EDNS size is noted, the retry wait is armed, the
preferred server is cleared and one unit of work is used. The row keeps
`RowOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## The round shift -/

/-- `rotate`'s loop moves the first `at` entries up by one. -/
theorem rotate_loop_spec {n : Usize} :
    ∀ (k : Nat) (a : Array U8 n) (at' : Usize), at'.val = k → at'.val < n.val →
      ∃ b, lookup.rotate_loop a at' = ok b ∧
        b.val = a.val.take 1 ++ a.val.take at'.val ++ a.val.drop (at'.val + 1) := by
  intro k
  induction k with
  | zero =>
    intro a at' hk hn
    refine ⟨a, ?_, ?_⟩
    · rw [lookup.rotate_loop]
      have : ¬ at' > 0#usize := by scalar_tac
      simp [this]
    · rw [hk, Nat.zero_add, List.take_zero, List.append_nil, List.take_append_drop]
  | succ k ih =>
    intro a at' hk hn
    have hpos : at' > 0#usize := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := at') (y := 1#usize)
      (by scalar_tac))
    have hiv' : i.val = k := by simp at hiv; omega
    have hil : i.val < n.val := by omega
    have hlen : a.val.length = n.val := array_length a
    obtain ⟨b, hb, hbv⟩ := ih (a.set at' (a.val[i.val]'(by omega))) i hiv' hil
    refine ⟨b, ?_, ?_⟩
    · rw [lookup.rotate_loop]
      simp only [hpos, ↓reduceIte, hi, bind_ok, index_ok a i hil, update_ok a at' _ hn]
      exact hb
    · rw [hbv]
      simp only [Array.set_val_eq]
      have hk1 : at'.val = k + 1 := by omega
      have hkl : k < a.val.length := by omega
      have hk2 : k + 1 < a.val.length := by omega
      generalize hx : (a.val[i.val]'(by omega)) = x
      have hxk : x = a.val[k]'hkl := by rw [← hx]; simp only [hiv']
      rw [hiv', hk1, List.take_set_of_le (by omega), List.take_set_of_le (by omega), List.drop_set]
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
      rw [List.drop_eq_getElem_cons hk2, List.set_cons_zero, hxk,
        List.take_succ_eq_append_getElem hkl]
      simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

/-- Setting the first entry of the shifted round and taking one more
entry puts `x` in front of the old round. -/
theorem shifted_take {n : Usize} (r b : Array U8 n) (count : Nat) (hc : count < n.val)
    (hb : b.val = r.val.take 1 ++ r.val.take count ++ r.val.drop (count + 1)) (x : U8) :
    (b.val.set 0 x).take (count + 1) = x :: r.val.take count := by
  have hl : r.val.length = n.val := array_length r
  have h1 : r.val.take 1 = [r.val[0]'(by omega)] := by
    rw [List.take_succ_eq_append_getElem (by omega)]; simp
  rw [hb, h1]
  simp only [List.singleton_append, List.cons_append, List.set_cons_zero, List.take_succ_cons]
  rw [List.take_append_of_le_length (by simp; omega)]
  simp

/-- A list of distinct numbers below `m` that misses `i < m` is shorter
than `m`. -/
theorem nodup_bound (l : List Nat) (hn : l.Nodup) (m : Nat) (hb : ∀ x ∈ l, x < m) (i : Nat)
    (hi : i < m) (hni : i ∉ l) : l.length < m := by
  have hsub : l ⊆ (List.range m).erase i := by
    intro x hx
    rw [List.Nodup.mem_erase_iff List.nodup_range]
    exact ⟨fun h => hni (h ▸ hx), List.mem_range.mpr (hb x hx)⟩
  have := (hn.subperm hsub).length_le
  rw [List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range] at this
  omega

theorem serverCount_le (p : Pending S A) : serverCount p ≤ S.val := Nat.min_le_right _ _

theorem cast_usize_u8 (i : Usize) (h : i.val < 256) : (UScalar.cast .U8 i).val = i.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using h)

/-- A row with a new round keeps `RowOk` when the round is a list of
distinct server indexes that fits. -/
theorem RowOk.withRound {p : Pending S A} (h : RowOk cfg p) (r : Array U8 S) (k : Usize)
    (hk : k.val ≤ S.val) (hidx : ∀ x ∈ r.val.take k.val, x.val < (lookupView p.request).servers.length)
    (hnd : (r.val.take k.val).Nodup) :
    RowOk cfg { p with round := r, round_count := k } :=
  { h with roundCount := hk, roundIndex := hidx, roundNodup := hnd }

/-- `rotate` without a new round to start: the server goes in front of
the round, and the round starts again when that completes it. -/
theorem rotate_false_spec {c : Config P X} (hag : Agrees c cfg) (p : Pending S A)
    (h : RowOk cfg p) (hS : S.val ≤ 64) (i : Usize) (hi : i.val < serverCount p)
    (hnot : inRoundAt p i.val = false) :
    ∃ r k, lookup.rotate p i c.retry_limit false = ok { p with round := r, round_count := k } ∧
      RowOk cfg { p with round := r, round_count := k } ∧
      (pendView { p with round := r, round_count := k }).round =
        (let tried := epView (serverRow p i) :: (pendView p).round
         if (DnsEngine.eligibleServers cfg (pendView p)).all (fun x => decide (x ∈ tried)) then []
         else tried) := by
  have hsc := serverCount_le p
  have hlen : (serversView p).length = serverCount p := serversView_length p
  -- The old round: distinct indexes below the server count, without `i`.
  have hold : (p.round.val.take p.round_count.val).length < S.val := by
    have hnd : ((p.round.val.take p.round_count.val).map (·.val)).Nodup :=
      h.roundNodup.map_on (fun x _ y _ hxy => UScalar.eq_of_val_eq hxy)
    have := nodup_bound _ hnd (serverCount p)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := h.roundIndex y hy; rw [serversView_length] at this; exact this)
      i.val hi (fun hx => by
        obtain ⟨y, hy, hyv⟩ := List.mem_map.mp hx
        have : inRoundAt p i.val = true := List.any_eq_true.mpr ⟨y, hy, by simp [hyv]⟩
        rw [hnot] at this; cases this)
    simp only [List.length_map] at this
    omega
  have hcount : p.round_count.val < S.val := by
    have : (p.round.val.take p.round_count.val).length = p.round_count.val := by
      simp [array_length]; exact h.roundCount
    omega
  have hcS : p.round_count < S := by scalar_tac
  obtain ⟨b, hb, hbv⟩ := rotate_loop_spec _ p.round p.round_count rfl hcount
  have hi8 : (UScalar.cast .U8 i).val = i.val := cast_usize_u8 i (by omega)
  have h0 : (0#usize).val < S.val := by simp; omega
  obtain ⟨k1, hadd, hk1⟩ := add_one_ok p.round_count (by scalar_tac)
  let r1 := b.set 0#usize (UScalar.cast .U8 i)
  have htake : r1.val.take k1.val = UScalar.cast .U8 i :: p.round.val.take p.round_count.val := by
    have hr1 : r1.val = b.val.set 0 (UScalar.cast .U8 i) := by simp [r1, Array.set_val_eq]
    rw [hk1, hr1]
    exact shifted_take p.round b p.round_count.val hcount hbv _
  have hidx : ∀ x ∈ r1.val.take k1.val, x.val < (lookupView p.request).servers.length := by
    rw [htake]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hi8, ← serversView, hlen]; exact hi
    · exact h.roundIndex x hx
  have hnd : (r1.val.take k1.val).Nodup := by
    rw [htake]
    refine List.nodup_cons.mpr ⟨fun hx => ?_, h.roundNodup⟩
    have : inRoundAt p i.val = true := List.any_eq_true.mpr ⟨_, hx, by simp [hi8]⟩
    rw [hnot] at this; cases this
  have hrow1 : RowOk cfg { p with round := r1, round_count := k1 } :=
    h.withRound r1 k1 (by omega) hidx hnd
  have hall := all_in_round_spec hag hrow1 hS
  -- The new round, as the spec reads it.
  have hview : (pendView { p with round := r1, round_count := k1 }).round =
      epView (serverRow p i) :: (pendView p).round := by
    show (r1.val.take k1.val).map _ = _
    rw [htake, List.map_cons]
    congr 1
    have hi' : i.val < (serversView p).length := by rw [hlen]; exact hi
    rw [← serversView_get p i.val hi']
    simp [serverAt, hi8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have helig : DnsEngine.eligibleServers cfg (pendView { p with round := r1, round_count := k1 }) =
      DnsEngine.eligibleServers cfg (pendView p) := rfl
  have hspec : allInSpec cfg { p with round := r1, round_count := k1 } =
      (DnsEngine.eligibleServers cfg (pendView p)).all
        (fun x => decide (x ∈ epView (serverRow p i) :: (pendView p).round)) := by
    unfold allInSpec; rw [helig, hview]
  have hrun : ∀ k : Usize, lookup.rotate p i c.retry_limit false =
      (if allInSpec cfg { p with round := r1, round_count := k1 } then
        ok { p with round := r1, round_count := 0#usize }
      else ok { p with round := r1, round_count := k1 }) := by
    intro _
    simp only [lookup.rotate, Bool.false_eq_true, ↓reduceIte, bind_ok, hcS, hb, lift,
      update_ok b 0#usize _ h0, hadd]
    simp only [r1] at hall
    rw [hall]
    simp only [bind_ok]
    rfl
  cases hb2 : allInSpec cfg { p with round := r1, round_count := k1 } with
  | true =>
    refine ⟨r1, 0#usize, by rw [hrun 0#usize, hb2]; rfl,
      h.withRound r1 0#usize (by simp) (by simp) (by simp), ?_⟩
    rw [hspec] at hb2
    simp only [hb2, ↓reduceIte]
    simp [pendView]
  | false =>
    refine ⟨r1, k1, by rw [hrun 0#usize, hb2]; rfl, hrow1, ?_⟩
    rw [hspec] at hb2
    simp only [hb2, Bool.false_eq_true, ↓reduceIte]
    exact hview

/-- `rotate` for a next server, with the spec's `all` test and no
preferred server: the round becomes the spec's `nextRound`. -/
theorem rotate_spec {c : Config P X} (hag : Agrees c cfg) (p : Pending S A)
    (h : RowOk cfg p) (hS : S.val ≤ 64) (hpref : p.preferred = none) (i : Usize)
    (hi : i.val < serverCount p)
    (hnext : isNextAt cfg.retryLimit p (allInSpec cfg p) i.val = true) :
    ∃ r k, lookup.rotate p i c.retry_limit (allInSpec cfg p) =
        ok { p with round := r, round_count := k } ∧
      RowOk cfg { p with round := r, round_count := k } ∧
      (pendView { p with round := r, round_count := k }).round =
        DnsEngine.nextRound cfg (pendView p) (epView (serverRow p i)) := by
  cases hall : allInSpec cfg p with
  | false =>
    have hnot : inRoundAt p i.val = false := by
      unfold isNextAt at hnext
      rw [hpref, hall] at hnext
      simp at hnext
      exact hnext.2
    obtain ⟨r, k, run, hrow, hview⟩ := rotate_false_spec hag p h hS i hi hnot
    refine ⟨r, k, run, hrow, ?_⟩
    rw [hview]
    unfold allInSpec at hall
    simp only [DnsEngine.nextRound, hall, Bool.false_eq_true, ↓reduceIte]
  | true =>
    let p0 : Pending S A := { p with round_count := 0#usize }
    have h0 : RowOk cfg p0 := h.withRound p.round 0#usize (by simp) (by simp) (by simp)
    have hnot : inRoundAt p0 i.val = false := by simp [p0, inRoundAt]
    obtain ⟨r, k, run, hrow, hview⟩ := rotate_false_spec hag p0 h0 hS i hi hnot
    have hrun : lookup.rotate p i c.retry_limit true = lookup.rotate p0 i c.retry_limit false := by
      simp only [lookup.rotate, ↓reduceIte, Bool.false_eq_true, bind_ok, p0]
    refine ⟨r, k, by rw [hrun]; exact run, hrow, ?_⟩
    rw [hview]
    unfold allInSpec at hall
    have hp0 : (pendView p0).round = [] := by simp [p0, pendView]
    have he0 : DnsEngine.eligibleServers cfg (pendView p0) =
        DnsEngine.eligibleServers cfg (pendView p) := rfl
    simp only [DnsEngine.nextRound, hall, ↓reduceIte, hp0, he0]
    rfl

/-! ## The send counters -/

/-- `count_send`: the counter of server `i` on the lookup's transport
goes up by one. -/
theorem count_send_spec (p : Pending S A) (i : Usize) (hi : i.val < S.val)
    (hroom : sendCount p i.val p.tcp + 1 < 2 ^ 32) :
    ∃ u t, lookup.count_send p i = ok { p with udp_sends := u, tcp_sends := t } ∧
      (∀ j, (u.val.getD j 0#u32).val = (p.udp_sends.val.getD j 0#u32).val +
        (if j = i.val ∧ p.tcp = false then 1 else 0)) ∧
      (∀ j, (t.val.getD j 0#u32).val = (p.tcp_sends.val.getD j 0#u32).val +
        (if j = i.val ∧ p.tcp = true then 1 else 0)) := by
  have hiS : i < S := by scalar_tac
  unfold lookup.count_send
  cases htcp : p.tcp with
  | true =>
    have hl : i.val < p.tcp_sends.val.length := by rw [array_length]; exact hi
    have hc : (p.tcp_sends.val[i.val]'hl).val + 1 < 2 ^ 32 := by
      simpa [sendCount, htcp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] using hroom
    obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (U32.add_spec
      (x := p.tcp_sends.val[i.val]'hl) (y := 1#u32) (by scalar_tac))
    refine ⟨p.udp_sends, p.tcp_sends.set i v, ?_, ?_, ?_⟩
    · simp only [hiS, ↓reduceIte, index_ok _ _ hi, bind_ok, hv, update_ok _ _ _ hi]
    · intro j; simp
    · intro j
      simp only [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, and_true]
      by_cases hj : j = i.val
      · subst hj
        simp [hl, List.getElem?_eq_getElem hl, hvv, hi]
      · simp [Ne.symm hj, hj]
  | false =>
    have hl : i.val < p.udp_sends.val.length := by rw [array_length]; exact hi
    have hc : (p.udp_sends.val[i.val]'hl).val + 1 < 2 ^ 32 := by
      simpa [sendCount, htcp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] using hroom
    obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (U32.add_spec
      (x := p.udp_sends.val[i.val]'hl) (y := 1#u32) (by scalar_tac))
    refine ⟨p.udp_sends.set i v, p.tcp_sends, ?_, ?_, ?_⟩
    · simp only [hiS, ↓reduceIte, Bool.false_eq_true, index_ok _ _ hi, bind_ok, hv,
        update_ok _ _ _ hi]
    · intro j
      simp only [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, and_true]
      by_cases hj : j = i.val
      · subst hj
        simp [hl, List.getElem?_eq_getElem hl, hvv, hi]
      · simp [Ne.symm hj, hj]
    · intro j; simp

/-! ## `record` -/

/-- The row `sentState` writes for lookup `p` after a send of `a` to `e`
at `now` with retry wait `delay`. -/
def sentRow (cfg : DnsEngine.Config) (p : DnsEngine.Pending) (a : DnsEngine.Attempt)
    (e : Dns.Endpoint) (now delay : Nat) : DnsEngine.Pending :=
  { p with
    attempts := p.attempts ++ [a]
    round := DnsEngine.nextRound cfg p e
    sentTo := p.sentTo ++ [(e, p.tcp)]
    middleSizeTried := p.middleSizeTried ||
      (!p.tcp && p.edns && 1280 ≤ p.udpSize.val && p.udpSize.val ≤ 1410)
    preferred := none
    next := now + delay
    remaining := p.remaining - 1 }

theorem sendsTo_append (l : List Sent) (x : Sent) (j : Nat) (tcp : Bool) :
    sendsTo (l ++ [x]) j tcp =
      sendsTo l j tcp + (if x.server.val = j ∧ x.tcp = tcp then 1 else 0) := by
  unfold sendsTo
  rw [List.filter_append, List.length_append]
  by_cases hx : x.server.val = j ∧ x.tcp = tcp
  · simp [hx.1, hx.2]
  · simp only [hx, ↓reduceIte, Nat.add_zero]
    have : (decide (x.server.val = j) && x.tcp == tcp) = false := by
      by_cases h1 : x.server.val = j
      · have h2 : ¬ x.tcp = tcp := fun h2 => hx ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    simp [List.filter_cons, this]

/-- The middle-size flag `record` sets (RFC 6891 section 6.2.5). -/
def middleAfter (p : Pending S A) : Bool :=
  if p.tcp then p.middle_size_tried
  else if p.edns then
    (if 1280 ≤ p.udp_size.val ∧ p.udp_size.val ≤ 1410 then true else p.middle_size_tried)
  else p.middle_size_tried

/-- `record`'s tail after the round, the logs and the counters: the
middle-size flag, the retry wait, the work and the preferred server. -/
theorem record_tail (p2 : Pending S A) (a : Attempt) (delay : U64)
    (hdelay : a.sent.val + delay.val ≤ U64.max) (hwork : 0 < p2.remaining.val) :
    ∃ nx rm : U64 × U32, nx.1.val = a.sent.val + delay.val ∧ rm.2.val = p2.remaining.val - 1 ∧
      (do
        let b ← if p2.tcp then ok p2.middle_size_tried
          else if p2.edns then
            (if (1280#u16 <= p2.udp_size) && (p2.udp_size <= 1410#u16) then ok true
             else ok p2.middle_size_tried)
          else ok p2.middle_size_tried
        let i2 ← a.sent + delay
        let i3 ← p2.remaining - 1#u32
        ok { p2 with next := i2, remaining := i3, middle_size_tried := b, preferred := none }) =
        ok { p2 with
          next := nx.1
          remaining := rm.2
          middle_size_tried := middleAfter p2
          preferred := none } := by
  obtain ⟨n2, hn2, hn2v⟩ := u64_add a.sent delay hdelay
  obtain ⟨r2, hr2, hr2v⟩ := TableProofs.ok_of_spec (U32.sub_spec (x := p2.remaining)
    (y := 1#u32) (by scalar_tac))
  refine ⟨(n2, 0#u32), (0#u64, r2), hn2v, by show r2.val = _; scalar_tac, ?_⟩
  simp only [hn2, hr2, bind_ok]
  unfold middleAfter
  cases p2.tcp <;> cases p2.edns <;> simp
  by_cases hm : 1280 ≤ p2.udp_size.val ∧ p2.udp_size.val ≤ 1410
  · have : ((1280#u16 <= p2.udp_size) && (p2.udp_size <= 1410#u16)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    simp [this, hm]
  · have : ((1280#u16 <= p2.udp_size) && (p2.udp_size <= 1410#u16)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : 1280 ≤ p2.udp_size.val
      · right; have : ¬ p2.udp_size.val ≤ 1410 := fun h2 => hm ⟨h1, h2⟩
        scalar_tac
      · left; scalar_tac
    simp [this, hm]

theorem middleAfter_view (p : Pending S A) :
    middleAfter p = ((pendView p).middleSizeTried || (!(pendView p).tcp && (pendView p).edns &&
      1280 ≤ (pendView p).udpSize.val && (pendView p).udpSize.val ≤ 1410)) := by
  simp only [middleAfter, pendView, fin16]
  cases p.tcp <;> cases p.edns <;> simp
  by_cases hm : 1280 ≤ p.udp_size.val ∧ p.udp_size.val ≤ 1410
  · simp [hm]
  · by_cases h1 : 1280 ≤ p.udp_size.val
    · have h2 : ¬ p.udp_size.val ≤ 1410 := fun h2 => hm ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- `lookup::record` for a send of `a` to next server `i`, under the
spec's `all` test: the row becomes the one `sentState` writes
(`sentRow`), with `a`'s question read as the row's current question, and
it keeps `RowOk`. The wait `delay` from `a.sent` fits a `u64`. -/
theorem record_spec {c : Config P X} (hag : Agrees c cfg) (p : Pending S A) (h : RowOk cfg p)
    (hS : S.val ≤ 64) (capA : cfg.workLimit ≤ A.val) (i : Usize) (hi : i.val < serverCount p)
    (hnext : isNextAt cfg.retryLimit p (allInSpec cfg p) i.val = true)
    (hwork : 0 < p.remaining.val) (a : Attempt) (delay : U64)
    (hdelay : a.sent.val + delay.val ≤ U64.max) :
    ∃ p', lookup.record p i a delay c.retry_limit (allInSpec cfg p) = ok p' ∧
      pendView p' = sentRow cfg (pendView p) (attemptView (currentView p) a)
        (epView (serverRow p i)) a.sent.val delay.val ∧
      RowOk cfg p' ∧ p'.request = p.request ∧ p'.current = p.current ∧
      p'.attempts.val.take p'.attempt_count.val = p.attempts.val.take p.attempt_count.val ++ [a] := by
  obtain ⟨r, k, hrot, hrow1, hround⟩ := rotate_spec hag p h hS h.noPreferred i hi hnext
  have hatt : p.attempt_count.val < A.val := by have := h.attempts; have := h.work; omega
  have hsent : p.sent_count.val < A.val := by have := h.work; omega
  have hattA : p.attempt_count < A := by scalar_tac
  have hsentA : p.sent_count < A := by scalar_tac
  obtain ⟨n1, hn1, hn1v⟩ := add_one_ok p.attempt_count (by scalar_tac)
  obtain ⟨n3, hn3, hn3v⟩ := add_one_ok p.sent_count (by scalar_tac)
  have hiS : i.val < S.val := lt_of_lt_of_le hi (serverCount_le p)
  have hi8 : (UScalar.cast .U8 i).val = i.val := cast_usize_u8 i (by omega)
  have helig : sendCount p i.val p.tcp < cfg.retryLimit := by
    unfold isNextAt eligibleAt at hnext
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnext
    exact hnext.1.2
  have hroom : sendCount p i.val p.tcp + 1 < 2 ^ 32 := by
    have : c.retry_limit.val < 2 ^ 32 := by scalar_tac
    rw [← hag.retry] at helig; omega
  let x : Sent := { server := UScalar.cast .U8 i, tcp := p.tcp }
  obtain ⟨u, t, hcs, hu, ht⟩ := count_send_spec
    { p with round := r, round_count := k, attempts := p.attempts.set p.attempt_count a,
             attempt_count := n1, sent := p.sent.set p.sent_count x, sent_count := n3 }
    i hiS hroom
  obtain ⟨nx, rm, hnx, hrm, htail⟩ := record_tail
    { p with round := r, round_count := k, attempts := p.attempts.set p.attempt_count a,
             attempt_count := n1, sent := p.sent.set p.sent_count x, sent_count := n3,
             udp_sends := u, tcp_sends := t }
    a delay hdelay hwork
  have hatake : (p.attempts.set p.attempt_count a).val.take n1.val =
      p.attempts.val.take p.attempt_count.val ++ [a] := by
    rw [Array.set_val_eq, hn1v]
    exact take_set_succ _ _ _ (by rw [array_length]; exact hatt)
  have hstake : (p.sent.set p.sent_count x).val.take n3.val =
      p.sent.val.take p.sent_count.val ++ [x] := by
    rw [Array.set_val_eq, hn3v]
    exact take_set_succ _ _ _ (by rw [array_length]; exact hsent)
  have hlen : (serversView p).length = serverCount p := serversView_length p
  have hi' : i.val < (serversView p).length := by rw [hlen]; exact hi
  have hserver : serverAt (lookupView p.request).servers (UScalar.cast .U8 i) =
      epView (serverRow p i.val) := by
    rw [← serversView_get p i.val hi']
    simp [serverAt, hi8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  refine ⟨{ p with
      round := r
      round_count := k
      attempts := p.attempts.set p.attempt_count a
      attempt_count := n1
      sent := p.sent.set p.sent_count x
      sent_count := n3
      udp_sends := u
      tcp_sends := t
      next := nx.1
      remaining := rm.2
      middle_size_tried := middleAfter p
      preferred := none }, ?_, ?_, ?_, rfl, rfl, hatake⟩
  · simp only [lookup.record, hrot, bind_ok, hattA, hsentA, ↓reduceIte,
      update_ok _ _ _ hatt, update_ok _ _ _ hsent, hn1, hn3, lift]
    simp only [x] at hcs htail
    simp [hcs]
    simpa [middleAfter] using htail
  · have hA : (((p.attempts.set p.attempt_count a).val.take n1.val).map
        (attemptView (currentView p))) =
        (pendView p).attempts ++ [attemptView (currentView p) a] := by
      rw [hatake, List.map_append, List.map_singleton]; rfl
    have hT : (((p.sent.set p.sent_count x).val.take n3.val).map
        (sentView (lookupView p.request).servers)) =
        (pendView p).sentTo ++ [(epView (serverRow p i.val), p.tcp)] := by
      rw [hstake, List.map_append, List.map_singleton]
      simp only [sentView, x, hserver]
      rfl
    have hR : (r.val.take k.val).map (serverAt (lookupView p.request).servers) =
        DnsEngine.nextRound cfg (pendView p) (epView (serverRow p i.val)) := hround
    have hM := middleAfter_view p
    simp only [pendView, sentRow, currentView] at hA hT hR hM ⊢
    rw [hA, hT, hR, hM, hnx, hrm]
    rfl
  · exact
      { servers := h.servers
        attempts := by have := h.attempts; show n1.val ≤ n3.val; omega
        work := by have h1 := h.work; have h2 : rm.2.val = p.remaining.val - 1 := hrm; exact (show n3.val + rm.2.val ≤ cfg.workLimit by omega)
        roundCount := hrow1.roundCount
        roundIndex := hrow1.roundIndex
        roundNodup := hrow1.roundNodup
        sentIndex := by
          simp only
          rw [hstake]
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact h.sentIndex y hy
          · rw [List.mem_singleton.mp hy]
            show (UScalar.cast .U8 i).val < _
            rw [hi8, ← serversView, hlen]; exact hi
        udpSends := by
          intro j hj
          simp only
          rw [hu j, h.udpSends j hj, hstake, sendsTo_append]
          simp only [x, hi8]
          congr 1
          by_cases e : j = i.val
          · subst e; simp
          · have e2 : ¬ i.val = j := fun h2 => e h2.symm
            simp [e, e2]
        tcpSends := by
          intro j hj
          simp only
          rw [ht j, h.tcpSends j hj, hstake, sendsTo_append]
          simp only [x, hi8]
          congr 1
          by_cases e : j = i.val
          · subst e; simp
          · have e2 : ¬ i.val = j := fun h2 => e h2.symm
            simp [e, e2]
        noPreferred := rfl }

end DnsEngineRust

#print axioms DnsEngineRust.rotate_spec
#print axioms DnsEngineRust.count_send_spec
#print axioms DnsEngineRust.record_spec
