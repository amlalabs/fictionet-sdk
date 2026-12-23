import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.PopOwed

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

Proves every IPv4 and ARP operation of `ArrayLink` (`Link Mem`) against
`Link.Calls.Step` / `Link.Station.Step` and `StateInv`:

1. Owed ring operations (`ring_at`, `shift_owed`, `pop_owed`, `owe`) and scalar helpers (`be32`).
2. IPv4 interface address management (`ours`, `place4`, `withdraw4`, `address4`).
3. ARP cache queries and timers (`place_of`, `held`, `free`, `first_empty`, `first_free`,
   `free_place`, `freed_at`, `unheld`, `unheld_live`, `ready_at`, `ask_at`, `wanted`, `next_arp`).
4. ARP wire framing (`write_arp`, `emit` for owed ARP replies, `request_header`, `write_request`).
5. ARP reception (`learn`, `arp`, `arp_frame`) against `Link.Arp.receive` and `Link.Station.Step.arp`.
6. IPv4 resolution (`resolve4`), `header`, and `wrap` (reusing `LinkStationSend.wrap_sends`).

This file: `addrs_len_4`, `nb_len_8`, `owed_len_8`, `nat_mul_pow_or_add`, `slice_set_val`, `list_take_append_set`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

local instance : DecidableEq Kept := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Want := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-! ## Part 1: Owed ring and scalar helpers -/

theorem addrs_len_4 (s : ArrayLink) : s.addresses.val.length = 4 := s.addresses.property
theorem nb_len_8 (s : ArrayLink) : s.neighbours.val.length = 8 := s.neighbours.property
theorem owed_len_8 (s : ArrayLink) : s.owed.val.length = 8 := s.owed.property

theorem nat_mul_pow_or_add (k a b : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  conv_lhs => rw [← Nat.shiftLeft_eq]
  by_cases hi : i < k
  · have h0 : (a <<< k).testBit i = false := by
      rw [Nat.testBit_shiftLeft]; simp [show ¬ (k ≤ i) by omega]
    rw [h0, Bool.false_or]
    have hadd : (a * 2 ^ k + b).testBit i = b.testBit i := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
      have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        have hki : k - i = (k - i - 1) + 1 := by omega
        conv_lhs => rw [hki]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hmul' : a * 2 ^ k = 2 ^ i * (2 * (a * 2 ^ (k - i - 1))) := by
        rw [hpow, h2]; ac_rfl
      rw [hmul', Nat.mul_add_div (Nat.two_pow_pos i), Nat.and_comm 1, Nat.and_comm 1,
          Nat.and_one_is_mod, Nat.and_one_is_mod]
      simp
    exact hadd.symm
  · have h0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h0, Bool.or_false, Nat.testBit_shiftLeft]
    have hge : k ≤ i := by omega
    simp only [hge, decide_true, Bool.true_and]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hcomm : a * 2 ^ k = 2 ^ k * a := Nat.mul_comm a (2 ^ k)
    rw [hpow, ← Nat.div_div_eq_div_mul, hcomm, Nat.mul_add_div (Nat.two_pow_pos k),
        Nat.div_eq_of_lt hb, Nat.add_zero]

theorem slice_set_val {α : Type} (s : Slice α) (i : Usize) (v : α) :
    (s.set i v).val = s.val.set i.val v := by
  simp [Slice.set, Slice.setAtNat]

theorem list_take_append_set {α : Type} (l : List α) (k : Nat) (x v : α) (hk : k ≤ l.length) :
    (l.take k ++ [x]).set k v = l.take k ++ [v] := by
  rw [List.set_append]
  have hl : (l.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  simp [hl]

theorem ring_at_spec (start offset size : Usize)
    (hs : start.val < size.val) (ho : offset.val < size.val) (hsize : size.val ≤ 16) :
    ∃ r, ring_at start offset size = ok r ∧ r.val = (start.val + offset.val) % size.val := by
  unfold ring_at
  obtain ⟨at', hat, hatv⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := start) (y := offset) (by scalar_tac))
  rw [hat, Std.bind_ok]
  by_cases hge : at' ≥ size
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := at') (y := size) (by scalar_tac))
    refine ⟨r, hr, ?_⟩
    have h1 : start.val + offset.val ≥ size.val := by scalar_tac
    have h2 : start.val + offset.val - size.val < size.val := by omega
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
    refine ⟨at', rfl, ?_⟩
    have hlt : start.val + offset.val < size.val := by
      have : ¬ (at'.val ≥ size.val) := fun hc => hge (by scalar_tac)
      omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- What `shift_owed_loop_spec` gives about `places'`. -/
structure ShiftOwedLoopSpecPost (start : Usize) (len : Usize) (places : Slice Owed) (k : Usize) (places' : Aeneas.Std.Slice fictionet_layer_link.Owed) : Prop where
  run : shift_owed_loop places start len 8#usize k = ok places'
  len_eq : places'.val.length = 8
  prefix_kept : (∀ i < k.val, places'.val.getD ((start.val + i) % 8) NOTHING_OWED =
      places.val.getD ((start.val + i) % 8) NOTHING_OWED)
  shifted : (∀ i, k.val ≤ i → i + 1 < len.val →
      places'.val.getD ((start.val + i) % 8) NOTHING_OWED =
        places.val.getD ((start.val + (i + 1)) % 8) NOTHING_OWED)

theorem shift_owed_loop_spec (start len : Usize) (hs : start.val < 8) (hlen : len.val ≤ 8) :
    ∀ (m : Nat) (places : Slice Owed) (k : Usize),
      places.val.length = 8 →
      k.val < len.val →
      len.val - 1 - k.val = m →
      ∃ places', ShiftOwedLoopSpecPost start len places k places' := by
  intro m
  induction m with
  | zero =>
    intro places k hpl hk hm
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hnot : ¬ (k1 < len) := by scalar_tac
    refine ⟨places, { run := ?_, len_eq := hpl, prefix_kept := fun _ _ => rfl,
                      shifted := fun i hi1 hi2 => by omega }⟩
    rw [shift_owed_loop.eq_1, hk1, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ m ih =>
    intro places k hpl hk hm
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hlt : k1 < len := by scalar_tac
    have hk8 : k.val < 8 := by omega
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨dst, hdst, hdstv⟩ := ring_at_spec start k 8#usize hs hk8 (by decide)
    obtain ⟨src, hsrc, hsrcv⟩ := ring_at_spec start k1 8#usize hs (by scalar_tac) (by decide)
    rw [h8v] at hdstv hsrcv
    have hsrc8 : src.val < 8 := by rw [hsrcv]; omega
    have hdst8 : dst.val < 8 := by rw [hdstv]; omega
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec places src (by simp [Slice.length, hpl]; exact hsrc8))
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec places dst nxt (by simp [Slice.length, hpl]; exact hdst8))
    have hpl1_val : pl1.val = places.val.set dst.val nxt := by rw [hpl1v, slice_set_val]
    have hpl1_len : pl1.val.length = 8 := by rw [hpl1_val, List.length_set, hpl]
    obtain ⟨pl2, post⟩ := ih pl1 k1 hpl1_len (by scalar_tac) (by scalar_tac)
    have hpre := post.prefix_kept
    have hsh := post.shifted
    refine ⟨pl2, { run := ?_, len_eq := post.len_eq, prefix_kept := ?_, shifted := ?_ }⟩
    · rw [shift_owed_loop.eq_1, hk1, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hlt),
        hdst, Std.bind_ok, hsrc, Std.bind_ok, hnxt, Std.bind_ok, hpl1, Std.bind_ok]
      exact post.run
    · intro i hi
      rw [hpre i (by scalar_tac)]
      have hne : dst.val ≠ (start.val + i) % 8 := by rw [hdstv]; omega
      have hlt1 : (start.val + i) % 8 < pl1.val.length := by rw [hpl1_len]; omega
      have hlt0 : (start.val + i) % 8 < places.val.length := by rw [hpl]; omega
      rw [LinkStationSend.getD_eq _ _ _ hlt1, LinkStationSend.getD_eq _ _ _ hlt0]
      simp [hpl1_val, List.getElem_set_ne hne]
    · intro i hik hil
      by_cases heq : i = k.val
      · subst heq
        rw [hpre k.val (by scalar_tac)]
        have hlt1 : (start.val + k.val) % 8 < pl1.val.length := by rw [hpl1_len]; omega
        have hlt0 : src.val < places.val.length := by rw [hpl]; exact hsrc8
        rw [LinkStationSend.getD_eq _ _ _ hlt1]
        have hdst_eq : (start.val + k.val) % 8 = dst.val := hdstv.symm
        have hsrc_eq : src.val = (start.val + (k.val + 1)) % 8 := by rw [hsrcv]; congr 1; scalar_tac
        rw [← hsrc_eq, LinkStationSend.getD_eq _ _ _ hlt0]
        simp only [hpl1_val, hdst_eq, List.getElem_set_self]
        exact hnxtv
      · have hgt : k1.val ≤ i := by scalar_tac
        rw [hsh i hgt hil]
        have hne : dst.val ≠ (start.val + (i + 1)) % 8 := by rw [hdstv]; omega
        have hlt1 : (start.val + (i + 1)) % 8 < pl1.val.length := by rw [hpl1_len]; omega
        have hlt0 : (start.val + (i + 1)) % 8 < places.val.length := by rw [hpl]; omega
        rw [LinkStationSend.getD_eq _ _ _ hlt1, LinkStationSend.getD_eq _ _ _ hlt0]
        simp [hpl1_val, List.getElem_set_ne hne]

/-- What `pop_owed_spec` gives about `item`, `s'`. -/
structure PopOwedSpecPost (s : ArrayLink) (offset : Usize) (item : fictionet_layer_link.Owed) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.pop_owed Mem s offset = ok (item, s')
  owed_start_lt : s'.owed_start.val < 8
  owed_len_dec : s'.owed_len.val = s.owed_len.val - 1
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  split : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take offset.val ++
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (offset.val + 1)
  ring : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take offset.val ++
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (offset.val + 1)

theorem pop_owed_spec (s : ArrayLink) (offset : Usize)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) (hoff : offset.val < s.owed_len.val) :
    ∃ item s', PopOwedSpecPost s offset item s' := by
  have hs_owed8 : s.owed.val.length = 8 := owed_len_8 s
  have h8v : (8#usize).val = 8 := rfl
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, hs_owed8]
  have hoff8 : offset.val < 8 := by omega
  obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start offset 8#usize hs hoff8 (by decide)
  rw [h8v] at hidxv
  have hidx8 : idx.val < 8 := by rw [hidxv]; omega
  obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, hs_owed8]; exact hidx8))
  obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + offset.val) % 8) NOTHING_OWED := by
    have hlt : idx.val < s.owed.val.length := by rw [hs_owed8]; exact hidx8
    simp only [Array.val_to_slice] at hitemv
    rw [hitemv, ← hidxv, LinkStationSend.getD_eq _ _ _ hlt]
  have hsplit : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take offset.val ++
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (offset.val + 1) := by
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
      simp [ringElems]
    have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[offset.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      exact hitem_eq.symm
    conv_lhs => rw [← List.take_append_drop offset.val (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)]
    rw [List.drop_eq_getElem_cons (by omega), hget]
  by_cases h0 : offset = 0#usize
  · obtain ⟨st1, hst1, hst1v⟩ := after_spec s.owed_start 8#usize hs (by scalar_tac)
    rw [h8v] at hst1v
    have hst1_lt : st1.val < 8 := by rw [hst1v]; omega
    refine ⟨item, { s with owed_start := st1, owed_len := len1 }, { run := ?_,
                                                                    owed_start_lt := hst1_lt, owed_len_dec := by scalar_tac, frame := rfl, split := hsplit, ring := ?_ }⟩
    · exact (LinkEffect.pop_owed_effect Mem _ _ _ _).mpr (.first h0 (array_as_ref_eq _)
        (by rw [hlen8]; exact hidx) hitem (by rw [hlen8]; exact hst1) (by scalar_tac))
    have ho0 : offset.val = 0 := by rw [h0]; rfl
    rw [ho0, List.take_zero, List.nil_append]
    have hlen_succ : s.owed_len.val = len1.val + 1 := by scalar_tac
    rw [hlen_succ, ringElems_pop s.owed.val s.owed_start.val len1.val 8 (by decide)]
    simp [hst1v]
  · obtain ⟨s2, shift_post⟩ :=
      shift_owed_loop_spec s.owed_start s.owed_len hs hlen (s.owed_len.val - 1 - offset.val)
        s.owed.to_slice offset (by simp [hs_owed8]) hoff rfl
    have hs2 := shift_post.run
    have hs2_len := shift_post.len_eq
    have hpre := shift_post.prefix_kept
    have hsh := shift_post.shifted
    have hsh_eq : shift_owed s.owed.to_slice s.owed_start s.owed_len offset = ok s2 := by
      unfold shift_owed; rw [hlen8]; exact hs2
    let s' : ArrayLink := { s with owed := arrayMutBack s.owed s2, owed_len := len1 }
    refine ⟨item, s', { run := ?_, owed_start_lt := hs, owed_len_dec := by scalar_tac, frame := rfl,
                        split := hsplit, ring := ?_ }⟩
    · exact (LinkEffect.pop_owed_effect Mem _ _ _ _).mpr (.later h0 (array_as_ref_eq _)
        (by rw [hlen8]; exact hidx) hitem (array_as_mut_eq _) hsh_eq (by scalar_tac))
    have hbv : s'.owed.val = s2.val := arrayMutBack_val s.owed s2 (by rw [hs2_len]; rfl)
    apply List.ext_getElem
    · simp [ringElems, s']; scalar_tac
    · intro i hi1 hi2
      have hi1' : i < len1.val := by simpa [ringElems, s'] using hi1
      simp only [ringElems, s', List.getElem_map, List.getElem_range, hbv]
      by_cases hilt : i < offset.val
      · have h1 := hpre i hilt
        rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_take, List.getElem_map, List.getElem_range]
        have hlt2 : (s.owed_start.val + i) % 8 < s2.val.length := by rw [hs2_len]; omega
        have hlt0 : (s.owed_start.val + i) % 8 < s.owed.val.length := by rw [hs_owed8]; omega
        rw [LinkStationSend.getD_eq _ _ _ hlt2, LinkStationSend.getD_eq _ _ _ hlt0]
        rw [LinkStationSend.getD_eq _ _ _ hlt2, Array.val_to_slice, LinkStationSend.getD_eq _ _ _ hlt0] at h1
        exact h1
      · have hge : offset.val ≤ i := by omega
        have h1u : (1#usize).val = 1 := rfl
        have hilen : i + 1 < s.owed_len.val := by omega
        have h1 := hsh i hge hilen
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, List.length_map, List.length_range,
          Nat.min_eq_left (Nat.le_of_lt hoff), List.getElem_drop, List.getElem_map, List.getElem_range]
        have hidx_eq : offset.val + 1 + (i - offset.val) = i + 1 := by omega
        rw [hidx_eq]
        have hlt2 : (s.owed_start.val + i) % 8 < s2.val.length := by rw [hs2_len]; omega
        have hlt0 : (s.owed_start.val + (i + 1)) % 8 < s.owed.val.length := by rw [hs_owed8]; omega
        rw [LinkStationSend.getD_eq _ _ _ hlt2, LinkStationSend.getD_eq _ _ _ hlt0]
        rw [LinkStationSend.getD_eq _ _ _ hlt2, Array.val_to_slice, LinkStationSend.getD_eq _ _ _ hlt0] at h1
        exact h1

/-- What `owe_spec` gives about `s'`. -/
structure OweSpecPost (s : ArrayLink) (item : Owed) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.owe Mem s item = ok (true, s')
  owed_start_eq : s'.owed_start = s.owed_start
  len_inc : s'.owed_len.val = s.owed_len.val + 1
  frame : s' = { s with owed := s'.owed, owed_len := s'.owed_len }
  ring : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [item]

theorem owe_spec (s : ArrayLink) (item : Owed)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val < 8) :
    ∃ s', OweSpecPost s item s' := by
  have hs_owed8 : s.owed.val.length = 8 := s.owed.property
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, hs_owed8]
  have hlt : s.owed_len < 8#usize := by scalar_tac
  obtain ⟨at', hat, hatv⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_start) (y := s.owed_len) (by scalar_tac))
  obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize,
      (if at' ≥ 8#usize then at' - 8#usize else ok at') = ok at1 ∧
      at1.val = (s.owed_start.val + s.owed_len.val) % 8 := by
    by_cases hge : at' ≥ 8#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := at') (y := 8#usize) (by scalar_tac))
      refine ⟨r, hr, ?_⟩
      have h1 : s.owed_start.val + s.owed_len.val ≥ 8 := by scalar_tac
      have h2 : s.owed_start.val + s.owed_len.val - 8 < 8 := by omega
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]; scalar_tac
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      refine ⟨at', rfl, ?_⟩
      have hlt8 : s.owed_start.val + s.owed_len.val < 8 := by
        have : ¬ (at'.val ≥ 8) := fun hc => hge (by scalar_tac)
        omega
      rw [Nat.mod_eq_of_lt hlt8]; omega
  have hat1_8 : at1.val < 8 := by rw [hat1v]; omega
  obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.owed.to_slice at1 item (by simp [Slice.length, Array.val_to_slice, hs_owed8]; exact hat1_8))
  obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  let s' : ArrayLink := { s with owed := arrayMutBack s.owed pl1, owed_len := len1 }
  refine ⟨s', { run := ?_, owed_start_eq := rfl, len_inc := by scalar_tac, frame := rfl, ring := ?_ }⟩
  · unfold fictionet_layer_link.Link.owe
    simp only [array_as_mut_eq, Std.bind_ok]
    change (if s.owed_len < s.owed.to_slice.len then _ else _) = ok (true, s')
    rw [hlen8, ite_eq_left_of_eq_true _ _ (eq_true hlt), hat, Std.bind_ok, hat1, Std.bind_ok,
      hpl1, Std.bind_ok, hlen1, Std.bind_ok]
  have hbv : s'.owed.val = s.owed.val.set ((s.owed_start.val + s.owed_len.val) % 8) item := by
    change (arrayMutBack s.owed pl1).val = _
    have hpl1_val : pl1.val = s.owed.val.set at1.val item := by
      rw [hpl1v, slice_set_val, Array.val_to_slice]
    rw [arrayMutBack_val s.owed pl1 (by rw [hpl1_val, List.length_set, hs_owed8]; rfl), hpl1_val, hat1v]
  have hlen_eq : s'.owed_len.val = s.owed_len.val + 1 := by scalar_tac
  rw [hbv, hlen_eq]
  exact ringElems_push s.owed.val s.owed_start.val s.owed_len.val 8 item hs_owed8 hs hlen

theorem be32_spec (p : Slice U8) (at' : Usize) (h : at'.val + 4 ≤ p.val.length) :
    ∃ v, be32 p at' = ok v ∧
      bytes4 v = ((p.val.drop at'.val).take 4).map _root_.Link.ofWire := by
  have sp : be32 p at' ⦃ v => v.val =
      (p.val[at'.val]'(by omega)).val * 256 ^ 3 +
      (p.val[at'.val + 1]'(by omega)).val * 256 ^ 2 +
      (p.val[at'.val + 2]'(by omega)).val * 256 +
      (p.val[at'.val + 3]'(by omega)).val ⦄ := by
    unfold be32
    have hlt : at'.val + 3 < p.length := by simp [Slice.length]; omega
    step*
    have hb0 : i.val < 256 := by scalar_tac
    have hb1 : i4.val < 256 := by scalar_tac
    have hb2 : i9.val < 256 := by scalar_tac
    have hb3 : i14.val < 256 := by scalar_tac
    have hc0 : i1.val = i.val := by scalar_tac
    have hc1 : i5.val = i4.val := by scalar_tac
    have hc2 : i10.val = i9.val := by scalar_tac
    have hc3 : i15.val = i14.val := by scalar_tac
    have hs0 : i2.val = i.val * 2 ^ 24 := by
      have h := congrArg BitVec.toNat i2_post1
      change i2.val = (i1.bv <<< 24).toNat at h
      rw [BitVec.toNat_shiftLeft] at h
      have h1 : i1.bv.toNat = i.val := hc0
      rw [h1] at h
      have hmod : i.val * 2 ^ 24 < 2 ^ 32 := by omega
      rwa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmod] at h
    have hs1 : i6.val = i4.val * 2 ^ 16 := by
      have h := congrArg BitVec.toNat i6_post1
      change i6.val = (i5.bv <<< 16).toNat at h
      rw [BitVec.toNat_shiftLeft] at h
      have h1 : i5.bv.toNat = i4.val := hc1
      rw [h1] at h
      have hmod : i4.val * 2 ^ 16 < 2 ^ 32 := by omega
      rwa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmod] at h
    have hs2 : i11.val = i9.val * 2 ^ 8 := by
      have h := congrArg BitVec.toNat i11_post1
      change i11.val = (i10.bv <<< 8).toNat at h
      rw [BitVec.toNat_shiftLeft] at h
      have h1 : i10.bv.toNat = i9.val := hc2
      rw [h1] at h
      have hmod : i9.val * 2 ^ 8 < 2 ^ 32 := by omega
      rwa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmod] at h
    have ho1 : i7.val = i2.val + i6.val := by
      have h7 : i7.val = i2.val ||| i6.val := i7_post
      rw [h7, hs0, hs1]
      exact nat_mul_pow_or_add 24 i.val (i4.val * 2 ^ 16) (by omega)
    have ho2 : i12.val = i7.val + i11.val := by
      have h12 : i12.val = i7.val ||| i11.val := i12_post
      rw [h12, ho1, hs0, hs1, hs2]
      have hsum : i.val * 2 ^ 24 + i4.val * 2 ^ 16 = (i.val * 2 ^ 8 + i4.val) * 2 ^ 16 := by omega
      rw [hsum]
      exact nat_mul_pow_or_add 16 (i.val * 2 ^ 8 + i4.val) (i9.val * 2 ^ 8) (by omega)
    have ho3 : (i12 ||| i15).val = i12.val + i14.val := by
      rw [UScalar.val_or, ho2, ho1, hs0, hs1, hs2, hc3]
      have hsum : i.val * 2 ^ 24 + i4.val * 2 ^ 16 + i9.val * 2 ^ 8 =
          (i.val * 2 ^ 16 + i4.val * 2 ^ 8 + i9.val) * 2 ^ 8 := by omega
      rw [hsum]
      exact nat_mul_pow_or_add 8 (i.val * 2 ^ 16 + i4.val * 2 ^ 8 + i9.val) i14.val (by omega)
    rw [ho3, ho2, ho1, hs0, hs1, hs2, i_post, i4_post, i9_post, i14_post]
    simp only [i3_post, i8_post, i13_post]
    omega
  obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec sp
  refine ⟨v, hv, ?_⟩
  have htake : (p.val.drop at'.val).take 4 =
      [p.val[at'.val]'(by omega), p.val[at'.val + 1]'(by omega),
       p.val[at'.val + 2]'(by omega), p.val[at'.val + 3]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega)]
    simp only [List.take_succ_cons, List.take_zero, Nat.add_assoc]
  rw [htake]
  have hbn : Wire.beNat [p.val[at'.val]'(by omega), p.val[at'.val + 1]'(by omega),
      p.val[at'.val + 2]'(by omega), p.val[at'.val + 3]'(by omega)] = v.val := by
    simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, hvv]
    omega
  unfold bytes4
  rw [← hbn]
  have hbb := Wire.beBytes_beNat [p.val[at'.val]'(by omega), p.val[at'.val + 1]'(by omega),
      p.val[at'.val + 2]'(by omega), p.val[at'.val + 3]'(by omega)]
  simp only [List.length_cons, List.length_nil] at hbb
  rw [hbb]

theorem le32 (b : BitVec 32) :
    b.toLEBytes = [b.setWidth 8,
      BitVec.setWidth 8 (BitVec.setWidth 24 (b >>> 8)),
      BitVec.setWidth 8 (BitVec.setWidth 16 (BitVec.setWidth 24 (b >>> 8) >>> 8)),
      BitVec.setWidth 8 (BitVec.setWidth 8 (BitVec.setWidth 16 (BitVec.setWidth 24 (b >>> 8) >>> 8) >>> 8))] := by
  rw [BitVec.toLEBytes, ite_eq_left_of_eq_true _ _ (by decide),
      BitVec.toLEBytes, ite_eq_left_of_eq_true _ _ (by decide),
      BitVec.toLEBytes, ite_eq_left_of_eq_true _ _ (by decide),
      BitVec.toLEBytes, ite_eq_left_of_eq_true _ _ (by decide),
      BitVec.toLEBytes, ite_eq_right_of_eq_false _ _ (by decide)]

theorem to_be_bytes4_val (x : U32) :
    (core.num.U32.to_be_bytes x).val = Wire.beBytes 4 x.val := by
  simp only [core.num.U32.to_be_bytes, Std.Array.from_val]
  rw [BitVec.toBEBytes, le32]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Wire.beBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply UScalar.eq_of_val_eq
    rw [Wire.byte_val]
    have hv : x.val = x.bv.toNat := rfl
    have hb := x.bv.isLt
    show (BitVec.setWidth 8 _).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hv]
    omega)

theorem to_be_bytes4_eq (x : U32) :
    (core.num.U32.to_be_bytes x).val.map _root_.Link.ofWire = bytes4 x := by
  rw [to_be_bytes4_val]; rfl

/-! ## Part 2: IPv4 interface addresses (`ours`, `place4`, `withdraw4`, `address4`) -/

/-- What `place4_loop_spec` gives about `idx`. -/
structure Place4LoopSpecPost (s : ArrayLink) (addr : U32) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.place4_loop s.addresses_len addr s.addresses.to_slice at' = ok idx
  ge : at'.val ≤ idx.val
  le : idx.val ≤ s.addresses_len.val
  before : (∀ j, at'.val ≤ j → j < idx.val → s.addresses.val[j]? ≠ some addr)
  found : (idx.val < s.addresses_len.val → s.addresses.val[idx.val]? = some addr)

theorem place4_loop_spec (s : ArrayLink) (addr : U32) (hlen : s.addresses_len.val ≤ 4) :
    ∀ (k : Nat) (at' : Usize), s.addresses_len.val - at'.val = k → at'.val ≤ s.addresses_len.val →
      ∃ idx, Place4LoopSpecPost s addr at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < s.addresses_len) := by scalar_tac
    refine ⟨s.addresses_len, { run := ?_, ge := by omega, le := le_refl _,
                               before := fun j h1 h2 => by omega, found := fun h => by omega }⟩
    rw [fictionet_layer_link.Link.place4_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < s.addresses_len := by scalar_tac
    have hat4 : at'.val < s.addresses.val.length := by rw [addrs_len_4]; omega
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.addresses.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
    have hget : s.addresses.val[at'.val]? = some v := by
      rw [List.getElem?_eq_getElem hat4]; simp only [Array.val_to_slice] at hvv; rw [hvv]
    by_cases heq : v = addr
    · refine ⟨at', { run := ?_, ge := le_refl _, le := hle, before := fun j h1 h2 => by omega,
                       found := fun _ => by rwa [heq] at hget }⟩
      rw [fictionet_layer_link.Link.place4_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt),
        hv, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true heq)]
    · obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨idx, post⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := post.ge
      have h3 := post.before
      refine ⟨idx, { run := ?_, ge := by omega, le := post.le, before := fun j hj1 hj2 => ?_,
                     found := post.found }⟩
      · rw [fictionet_layer_link.Link.place4_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt),
          hv, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false heq), hat1, Std.bind_ok]
        exact post.run
      by_cases hj : j = at'.val
      · subst hj; rw [hget]; exact fun h => heq (Option.some.inj h)
      · exact h3 j (by scalar_tac) hj2

/-- What `place4_spec` gives about `idx`. -/
structure Place4SpecPost (s : ArrayLink) (addr : U32) (idx : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.place4 Mem s addr = ok idx
  le : idx.val ≤ s.addresses_len.val
  before : (∀ j < idx.val, s.addresses.val[j]? ≠ some addr)
  found : (idx.val < s.addresses_len.val → s.addresses.val[idx.val]? = some addr)

theorem place4_spec (s : ArrayLink) (addr : U32) (hlen : s.addresses_len.val ≤ 4) :
    ∃ idx, Place4SpecPost s addr idx := by
  obtain ⟨idx, post⟩ :=
    place4_loop_spec s addr hlen s.addresses_len.val 0#usize (by simp) (Nat.zero_le _)
  have hne := post.before
  refine ⟨idx, { run := ?_, le := post.le, before := fun j hj => hne j (Nat.zero_le _) hj,
                 found := post.found }⟩
  unfold fictionet_layer_link.Link.place4
  simp only [array_as_ref_eq, Std.bind_ok]
  exact post.run

/-- An address the table holds at `at_` is found there or before. -/
theorem place4_of_held {s : ArrayLink} {addr : U32} {at_ : Usize} (inside : at_.val < s.addresses_len.val)
    (held : Array.index_usize s.addresses at_ = ok addr) :
    ∃ idx, fictionet_layer_link.Link.place4 Mem s addr = ok idx ∧ idx.val ≤ at_.val := by
  have here : s.addresses.val[at_.val]? = some addr := by
    unfold Array.index_usize at held
    split at held
    · simp at held
    · next found => cases Library.ok_inj held; exact found
  have four : at_.val < s.addresses.val.length := (List.getElem?_eq_some_iff.mp here).1
  have loop : ∀ (left : Nat) (at' : Usize), at_.val - at'.val ≤ left → at'.val ≤ at_.val →
      ∃ idx, fictionet_layer_link.Link.place4_loop s.addresses_len addr s.addresses.to_slice at' = ok idx ∧
        idx.val ≤ at_.val := by
    intro left
    induction left with
    | zero =>
      intro at' bound before
      obtain ⟨v, read, value⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.addresses.to_slice at' (by simp only [Slice.length, Array.val_to_slice]; omega))
      have same : v = addr := by
        have place : at'.val = at_.val := by omega
        simp only [Array.val_to_slice, place] at value
        rw [List.getElem?_eq_getElem four] at here
        rw [value]; exact Option.some.inj here
      rw [fictionet_layer_link.Link.place4_loop.eq_1, ite_eq_left (by scalar_tac), read, Std.bind_ok,
        ite_eq_left same]
      exact ⟨at', rfl, before⟩
    | succ left ih =>
      intro at' bound before
      obtain ⟨v, read, value⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.addresses.to_slice at' (by simp only [Slice.length, Array.val_to_slice]; omega))
      rw [fictionet_layer_link.Link.place4_loop.eq_1, ite_eq_left (by scalar_tac), read, Std.bind_ok]
      by_cases same : v = addr
      · rw [ite_eq_left same]; exact ⟨at', rfl, before⟩
      · have earlier : at'.val < at_.val := by
          refine Nat.lt_of_le_of_ne before fun place => same ?_
          simp only [Array.val_to_slice, place] at value
          rw [List.getElem?_eq_getElem four] at here
          rw [value]; exact Option.some.inj here
        obtain ⟨next, step, sum⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
        rw [ite_eq_right same, step, Std.bind_ok]
        exact ih next (by scalar_tac) (by scalar_tac)
  unfold fictionet_layer_link.Link.place4
  simp only [array_as_ref_eq, Std.bind_ok]
  exact loop _ 0#usize (Nat.le_refl _) (Nat.zero_le _)

/-- `place4` reads the addresses and their count alone. -/
theorem place4_same {s t : ArrayLink} (table : t.addresses = s.addresses) (count : t.addresses_len = s.addresses_len)
    (addr : U32) : fictionet_layer_link.Link.place4 Mem t addr = fictionet_layer_link.Link.place4 Mem s addr := by
  unfold fictionet_layer_link.Link.place4
  rw [table, count]

theorem ours_loop_spec (s : ArrayLink) (addr : U32) (hlen : s.addresses_len.val ≤ 4) :
    ∀ (k : Nat) (at' : Usize), s.addresses_len.val - at'.val = k → at'.val ≤ s.addresses_len.val →
      ∃ b, fictionet_layer_link.Link.ours_loop s.addresses_len addr s.addresses.to_slice at' = ok b ∧
        (b = true ↔ ∃ j, at'.val ≤ j ∧ j < s.addresses_len.val ∧ s.addresses.val[j]? = some addr) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [fictionet_layer_link.Link.ours_loop.eq_1]
    have hnot : ¬ (at' < s.addresses_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j h1 h2; omega
  | succ k ih =>
    intro at' hk hle
    rw [fictionet_layer_link.Link.ours_loop.eq_1]
    have hlt : at' < s.addresses_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat4 : at'.val < s.addresses.val.length := by rw [addrs_len_4]; omega
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.addresses.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
    rw [hv, Std.bind_ok]
    have hget : s.addresses.val[at'.val]? = some v := by
      rw [List.getElem?_eq_getElem hat4]; simp only [Array.val_to_slice] at hvv; rw [hvv]
    by_cases heq : v = addr
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      refine ⟨true, rfl, ?_⟩
      simp only [true_iff]
      exact ⟨at'.val, le_refl _, by scalar_tac, by rwa [heq] at hget⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨b, hb, hbf⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨b, hb, hbf.trans ⟨?_, ?_⟩⟩
      · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by scalar_tac, h2, h3⟩
      · rintro ⟨j, h1, h2, h3⟩
        by_cases hj : j = at'.val
        · subst hj; rw [hget] at h3; exact absurd (Option.some.inj h3) heq
        · exact ⟨j, by scalar_tac, h2, h3⟩

theorem ours_spec (s : ArrayLink) (addr : U32) (hlen : s.addresses_len.val ≤ 4) :
    fictionet_layer_link.Link.ours Mem s addr =
      ok (decide (addr ∈ s.addresses.val.take s.addresses_len.val)) := by
  unfold fictionet_layer_link.Link.ours
  simp only [array_as_ref_eq, Std.bind_ok]
  obtain ⟨b, hb, hbf⟩ := ours_loop_spec s addr hlen s.addresses_len.val 0#usize (by simp) (Nat.zero_le _)
  rw [hb]; congr 1
  have hiff : b = true ↔ addr ∈ s.addresses.val.take s.addresses_len.val := by
    apply hbf.trans
    constructor
    · rintro ⟨j, -, hj, hget⟩
      have hget' : (s.addresses.val.take s.addresses_len.val)[j]? = some addr := by
        rw [List.getElem?_take_of_lt hj]; exact hget
      exact List.mem_of_getElem? hget'
    · intro hmem
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have hs4 : s.addresses.val.length = 4 := addrs_len_4 s
      rw [List.length_take, hs4] at hj
      have hjlt : j < s.addresses_len.val := by omega
      refine ⟨j, Nat.zero_le _, hjlt, ?_⟩
      rw [List.getElem_take] at hget
      rw [List.getElem?_eq_getElem (by omega), hget]
  cases b <;> simp_all

/-- `ours` reads the addresses and their count alone. -/
theorem ours_same {s t : ArrayLink} (table : t.addresses = s.addresses) (count : t.addresses_len = s.addresses_len)
    (addr : U32) : fictionet_layer_link.Link.ours Mem t addr = fictionet_layer_link.Link.ours Mem s addr := by
  unfold fictionet_layer_link.Link.ours
  rw [table, count]

theorem ours_iff_mem_addrs4 {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U32) :
    (0x0800, bytes4 addr) ∈ q.addrs4 ↔ addr ∈ s.addresses.val.take s.addresses_len.val := by
  rw [inv.addrs4_eq, List.mem_map]
  constructor
  · rintro ⟨a, ha, heq⟩
    have := bytes4_inj (Prod.mk.inj heq).2
    rwa [← this]
  · intro h; exact ⟨addr, h, rfl⟩

end LinkLayerArp
