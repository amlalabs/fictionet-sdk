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
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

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

/-- Setting the first entry of a round shifted up to `place` puts `x` in
front of the old round less its entry at `place`: the round grows by one
when `place` is past its end, and keeps its length otherwise. -/
theorem shifted_take {n : Usize} (r b : Array U8 n) (place count k : Nat) (hp : place < n.val)
    (hb : b.val = r.val.take 1 ++ r.val.take place ++ r.val.drop (place + 1)) (x : U8)
    (hk : (place = count ∧ k = count + 1) ∨ (place < count ∧ k = count ∧ count ≤ n.val)) :
    (b.val.set 0 x).take k = x :: (r.val.take count).eraseIdx place := by
  have hl : r.val.length = n.val := array_length r
  have h1 : r.val.take 1 = [r.val[0]'(by omega)] := by
    rw [List.take_succ_eq_append_getElem (by omega)]; simp
  have hset : b.val.set 0 x = x :: (r.val.take place ++ r.val.drop (place + 1)) := by
    rw [hb, h1]
    simp only [List.singleton_append, List.cons_append, List.set_cons_zero, List.nil_append]
  rw [hset]
  rcases hk with ⟨hpc, hkc⟩ | ⟨hpc, hkc, hc⟩
  · rw [hkc, ← hpc, List.take_succ_cons, List.take_append_of_le_length (by simp; omega),
      List.eraseIdx_of_length_le (by simp)]
    simp
  · rw [hkc]
    obtain ⟨m, hm⟩ : ∃ m, count = m + 1 := ⟨count - 1, by omega⟩
    rw [hm] at hpc hc ⊢
    rw [List.take_succ_cons, List.eraseIdx_eq_take_drop_succ, List.take_append, List.take_take,
      List.drop_take, List.take_take]
    simp only [List.length_take, hl]
    rw [show min m place = place by omega, show min place (m + 1) = place by omega,
      show m - min place n.val = m - place by omega, show m + 1 - (place + 1) = m - place by omega]

/-- Erasing the server a round entry names, from the round read through
the servers, is removing that entry, when the round's entries are
distinct indexes of distinct servers. -/
theorem erase_view {sv : List Dns.Endpoint} (hsv : sv.Nodup) (old : List U8) (hnd : old.Nodup)
    (hidx : ∀ x ∈ old, x.val < sv.length) (k : Nat) (hk : k < old.length) :
    (old.map (serverAt sv)).erase (serverAt sv old[k]) = (old.eraseIdx k).map (serverAt sv) := by
  have hat : ∀ y (hy : y ∈ old), serverAt sv y = sv[y.val]'(hidx y hy) := by
    intro y hy
    simp [serverAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx y hy)]
  have hinj : ∀ x ∈ old, ∀ y ∈ old, serverAt sv x = serverAt sv y → x = y := by
    intro x hx y hy he
    rw [hat y hy] at he
    exact UScalar.eq_of_val_eq ((serverAt_eq hsv x (hidx x hx) y.val (hidx y hy)).mp he)
  have hmem : old[k] ∈ old := List.getElem_mem hk
  rw [(hnd.map_on hinj).erase_eq_filter, List.filter_map,
    ← List.erase_eq_eraseIdx_of_idxOf (hnd.idxOf_getElem k hk), hnd.erase_eq_filter]
  congr 1
  apply List.filter_congr
  intro y hy
  by_cases hyk : y = old[k]
  · simp [hyk]
  · have : serverAt sv y ≠ serverAt sv old[k] := fun he => hyk (hinj y hy _ hmem he)
    have e1 : (serverAt sv y != serverAt sv old[k]) = true := bne_iff_ne.mpr this
    have e2 : (y != old[k]) = true := bne_iff_ne.mpr hyk
    simp only [Function.comp_apply, e1, e2]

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

/-- One past a count below a `usize` still fits a `usize`. -/
theorem succ_le_max (x y : Usize) (h : x.val < y.val) : x.val + 1 ≤ Usize.max := by
  scalar_tac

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

/-- `rotate` without a new round to start: the server moves to the front
of the round (it is there already when it is a preferred server a
truncated reply came from), and the round starts again when that
completes it. -/
theorem rotate_false_spec {c : Config P X} (hag : Agrees c cfg) (p : Pending S A)
    (h : RowOk cfg p) (hS : S.val ≤ 64) (i : Usize) (hi : i.val < serverCount p) :
    ∃ r k, lookup.rotate p i c.retry_limit false = ok { p with round := r, round_count := k } ∧
      RowOk cfg { p with round := r, round_count := k } ∧
      (pendView { p with round := r, round_count := k }).round =
        (let tried := epView (serverRow p i) ::
           (pendView p).round.erase (epView (serverRow p i))
         if (DnsEngine.eligibleServers cfg (pendView p)).all (fun x => decide (x ∈ tried)) then []
         else tried) := by
  have hsc := serverCount_le p
  have hlen : (serversView p).length = serverCount p := serversView_length p
  have hi' : i.val < (serversView p).length := by rw [hlen]; exact hi
  have hi8 : (UScalar.cast .U8 i).val = i.val := cast_usize_u8 i (by omega)
  have hrc := h.roundCount
  have holdlen : (p.round.val.take p.round_count.val).length = p.round_count.val := by
    simp [array_length]; exact hrc
  obtain ⟨place, hpl, hplv⟩ := round_place_spec p i hrc
  have hple : place.val ≤ p.round_count.val := by
    have := List.findIdx_le_length (p := fun x : U8 => x.val == i.val)
      (xs := p.round.val.take p.round_count.val)
    rw [hplv]; omega
  -- Past its place, the server is not in the round.
  have hnone : place.val = p.round_count.val →
      ∀ x ∈ p.round.val.take p.round_count.val, (x.val == i.val) = false := by
    intro heq
    apply List.findIdx_eq_length.mp
    rw [← hplv, holdlen]; exact heq
  -- At its place, the round names it.
  have hentry : ∀ (hk : place.val < (p.round.val.take p.round_count.val).length),
      (p.round.val.take p.round_count.val)[place.val] = UScalar.cast .U8 i := by
    intro hk
    have hw : (p.round.val.take p.round_count.val).findIdx (fun x => x.val == i.val) <
        (p.round.val.take p.round_count.val).length := by rw [← hplv]; exact hk
    have hp := List.findIdx_getElem (w := hw)
    have he : (p.round.val.take p.round_count.val)[place.val] =
        (p.round.val.take p.round_count.val)[
          (p.round.val.take p.round_count.val).findIdx (fun x => x.val == i.val)] := by
      simp only [hplv]
    rw [he]
    apply UScalar.eq_of_val_eq
    rw [hi8]
    simpa using hp
  -- The place is inside the table, and the new length.
  have hcases : ∃ k1 : Usize,
      (if place = p.round_count then p.round_count + 1#usize else ok p.round_count) = ok k1 ∧
        place.val < S.val ∧
        ((place.val = p.round_count.val ∧ k1.val = p.round_count.val + 1) ∨
          (place.val < p.round_count.val ∧ k1.val = p.round_count.val)) := by
    by_cases heq : place.val = p.round_count.val
    · have hnot := hnone heq
      have hold : (p.round.val.take p.round_count.val).length < S.val := by
        have hnd : ((p.round.val.take p.round_count.val).map (·.val)).Nodup :=
          h.roundNodup.map_on (fun x _ y _ hxy => UScalar.eq_of_val_eq hxy)
        have := nodup_bound _ hnd (serverCount p)
          (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have := h.roundIndex y hy; rw [serversView_length] at this; exact this)
          i.val hi (fun hx => by
            obtain ⟨y, hy, hyv⟩ := List.mem_map.mp hx
            have := hnot y hy; simp [hyv] at this)
        simp only [List.length_map] at this
        omega
      have hpe : place = p.round_count := UScalar.eq_of_val_eq heq
      obtain ⟨k1, hadd, hk1⟩ := add_one_ok p.round_count (succ_le_max _ S (by omega))
      exact ⟨k1, by rw [hpe, ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hadd, by omega,
        Or.inl ⟨heq, hk1⟩⟩
    · have hne : place ≠ p.round_count := fun he => heq (by rw [he])
      exact ⟨p.round_count, by rw [ite_eq_right_of_eq_false _ _ (eq_false hne)], by omega,
        Or.inr ⟨by omega, rfl⟩⟩
  obtain ⟨k1, hk1run, hplS, hk1⟩ := hcases
  have hplS' : place < S := by scalar_tac
  obtain ⟨b, hb, hbv⟩ := rotate_loop_spec _ p.round place rfl hplS
  have h0 : (0#usize).val < S.val := by simp; omega
  let r1 := b.set 0#usize (UScalar.cast .U8 i)
  have htake : r1.val.take k1.val =
      UScalar.cast .U8 i :: (p.round.val.take p.round_count.val).eraseIdx place.val := by
    have hr1 : r1.val = b.val.set 0 (UScalar.cast .U8 i) := by simp [r1, Array.set_val_eq]
    rw [hr1]
    refine shifted_take p.round b place.val p.round_count.val k1.val hplS hbv _ ?_
    rcases hk1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2, hrc⟩
  have hnotin : UScalar.cast .U8 i ∉ (p.round.val.take p.round_count.val).eraseIdx place.val := by
    rcases hk1 with ⟨heq, _⟩ | ⟨hlt, _⟩
    · rw [List.eraseIdx_of_length_le (by omega)]
      intro hx
      have := hnone heq _ hx
      simp [hi8] at this
    · have hk : place.val < (p.round.val.take p.round_count.val).length := by omega
      rw [← List.erase_eq_eraseIdx_of_idxOf (h.roundNodup.idxOf_getElem _ hk), hentry hk]
      exact h.roundNodup.not_mem_erase
  have hidx : ∀ x ∈ r1.val.take k1.val, x.val < (lookupView p.request).servers.length := by
    rw [htake]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hi8, ← serversView, hlen]; exact hi
    · exact h.roundIndex x ((List.eraseIdx_sublist _ _).subset hx)
  have hnd : (r1.val.take k1.val).Nodup := by
    rw [htake]
    exact List.nodup_cons.mpr ⟨hnotin, h.roundNodup.sublist (List.eraseIdx_sublist _ _)⟩
  have hk1S : k1.val ≤ S.val := by
    rcases hk1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  have hrow1 : RowOk cfg { p with round := r1, round_count := k1 } :=
    h.withRound r1 k1 hk1S hidx hnd
  have hall := all_in_round_spec hag hrow1 hS
  -- The new round, as the spec reads it.
  have hview : (pendView { p with round := r1, round_count := k1 }).round =
      epView (serverRow p i) :: (pendView p).round.erase (epView (serverRow p i)) := by
    have he : serverAt (serversView p) (UScalar.cast .U8 i) = epView (serverRow p i) := by
      rw [← serversView_get p i.val hi']
      simp [serverAt, hi8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    show (r1.val.take k1.val).map (serverAt (serversView p)) =
      _ :: ((p.round.val.take p.round_count.val).map (serverAt (serversView p))).erase _
    rw [htake, List.map_cons, he]
    congr 1
    rcases hk1 with ⟨heq, _⟩ | ⟨hlt, _⟩
    · rw [List.eraseIdx_of_length_le (by omega), List.erase_of_not_mem]
      intro hm
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
      have hyv : y.val = i.val :=
        (serverAt_eq h.servers y (h.roundIndex y hy) i.val hi').mp
          (by rw [hye, serversView_get p i.val hi'])
      have := hnone heq y hy
      simp [hyv] at this
    · have hk : place.val < (p.round.val.take p.round_count.val).length := by omega
      rw [← he, ← hentry hk]
      exact (erase_view h.servers _ h.roundNodup h.roundIndex place.val hk).symm
  have helig : DnsEngine.eligibleServers cfg (pendView { p with round := r1, round_count := k1 }) =
      DnsEngine.eligibleServers cfg (pendView p) := rfl
  have hspec : allInSpec cfg { p with round := r1, round_count := k1 } =
      (DnsEngine.eligibleServers cfg (pendView p)).all
        (fun x => decide (x ∈ epView (serverRow p i) ::
          (pendView p).round.erase (epView (serverRow p i)))) := by
    unfold allInSpec; rw [helig, hview]
  have hrun : lookup.rotate p i c.retry_limit false =
      (if allInSpec cfg { p with round := r1, round_count := k1 } then
        ok { p with round := r1, round_count := 0#usize }
      else ok { p with round := r1, round_count := k1 }) := by
    simp only [lookup.rotate, Bool.false_eq_true, ↓reduceIte, bind_ok, hpl, hplS', hb, lift,
      update_ok b 0#usize _ h0, hk1run]
    simp only [r1] at hall
    rw [hall]
    simp only [bind_ok]
    rfl
  cases hb2 : allInSpec cfg { p with round := r1, round_count := k1 } with
  | true =>
    refine ⟨r1, 0#usize, by rw [hrun, hb2]; rfl,
      h.withRound r1 0#usize (by simp) (by simp) (by simp), ?_⟩
    rw [hspec] at hb2
    simp only [hb2, ↓reduceIte]
    simp [pendView]
  | false =>
    refine ⟨r1, k1, by rw [hrun, hb2]; rfl, hrow1, ?_⟩
    rw [hspec] at hb2
    simp only [hb2, Bool.false_eq_true, ↓reduceIte]
    exact hview

/-- `rotate` for any server of the lookup, with the spec's `all` test:
the round becomes the spec's `nextRound`, whether or not a server is
preferred. -/
theorem rotate_spec {c : Config P X} (hag : Agrees c cfg) (p : Pending S A)
    (h : RowOk cfg p) (hS : S.val ≤ 64) (i : Usize) (hi : i.val < serverCount p) :
    ∃ r k, lookup.rotate p i c.retry_limit (allInSpec cfg p) =
        ok { p with round := r, round_count := k } ∧
      RowOk cfg { p with round := r, round_count := k } ∧
      (pendView { p with round := r, round_count := k }).round =
        DnsEngine.nextRound cfg (pendView p) (epView (serverRow p i)) := by
  cases hall : allInSpec cfg p with
  | false =>
    obtain ⟨r, k, run, hrow, hview⟩ := rotate_false_spec hag p h hS i hi
    refine ⟨r, k, run, hrow, ?_⟩
    rw [hview]
    unfold allInSpec at hall
    simp only [DnsEngine.nextRound, hall, Bool.false_eq_true, ↓reduceIte]
  | true =>
    let p0 : Pending S A := { p with round_count := 0#usize }
    have h0 : RowOk cfg p0 := h.withRound p.round 0#usize (by simp) (by simp) (by simp)
    obtain ⟨r, k, run, hrow, hview⟩ := rotate_false_spec hag p0 h0 hS i hi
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
  obtain ⟨r, k, hrot, hrow1, hround⟩ := rotate_spec hag p h hS i hi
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
        preferredIndex := by intro j hj; cases hj }

end DnsEngineRust

#print axioms DnsEngineRust.rotate_spec
#print axioms DnsEngineRust.count_send_spec
#print axioms DnsEngineRust.record_spec
