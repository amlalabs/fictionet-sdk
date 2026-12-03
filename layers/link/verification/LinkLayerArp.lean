import LinkLayerState
import LinkLayerReceive
import LinkArpCache
import LinkArpLearn
import LinkRfc

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

Proves every IPv4 and ARP operation of `ArrayLink` (`Link Mem`) against
`Link.Calls.Step` / `Link.Station.Step` and `StateInv`:

1. Owed ring operations (`ring_at`, `shift_owed`, `pop_owed`, `owe`) and scalar helpers (`be32`).
2. IPv4 interface address management (`ours`, `place4`, `withdraw4`, `address4`).
3. ARP cache queries and timers (`place_of`, `held`, `free`, `first_empty`, `first_free`,
   `free_place`, `freed_at`, `unheld`, `unheld_live`, `ready_at`, `ask_at`, `wanted`, `next_arp`).
4. ARP wire framing (`write_arp`, `emit` for owed ARP replies, `request_header`, `write_request`).
5. ARP reception (`learn`, `arp`, `arp_frame`) against `Link.Arp.receive` and `Link.Station.Step.arp`.
6. IPv4 resolution (`resolve4`), `header`, and `wrap` (reusing `LinkStationSend.wrap_sends`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerArp

local instance : DecidableEq Kept := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Want := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-! ## Part 1: Owed ring and scalar helpers -/

theorem addrs_len_4 (s : ArrayLink) : s.addresses.val.length = 4 := s.addresses.property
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
      simp [Nat.mul_add_mod]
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

theorem shift_owed_loop_spec (start len : Usize) (hs : start.val < 8) (hlen : len.val ≤ 8) :
    ∀ (m : Nat) (places : Slice Owed) (k : Usize),
      places.val.length = 8 →
      k.val < len.val →
      len.val - 1 - k.val = m →
      ∃ places', shift_owed_loop places start len 8#usize k = ok places' ∧
        places'.val.length = 8 ∧
        (∀ i < k.val, places'.val.getD ((start.val + i) % 8) NOTHING_OWED =
          places.val.getD ((start.val + i) % 8) NOTHING_OWED) ∧
        (∀ i, k.val ≤ i → i + 1 < len.val →
          places'.val.getD ((start.val + i) % 8) NOTHING_OWED =
            places.val.getD ((start.val + (i + 1)) % 8) NOTHING_OWED) := by
  intro m
  induction m with
  | zero =>
    intro places k hpl hk hm
    rw [shift_owed_loop.eq_1]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    rw [hk1, Std.bind_ok]
    have hnot : ¬ (k1 < len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨places, rfl, hpl, fun _ _ => rfl, fun i hi1 hi2 => by omega⟩
  | succ m ih =>
    intro places k hpl hk hm
    rw [shift_owed_loop.eq_1]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    rw [hk1, Std.bind_ok]
    have hlt : k1 < len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hk8 : k.val < 8 := by omega
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨dst, hdst, hdstv⟩ := ring_at_spec start k 8#usize hs hk8 (by decide)
    obtain ⟨src, hsrc, hsrcv⟩ := ring_at_spec start k1 8#usize hs (by scalar_tac) (by decide)
    rw [h8v] at hdstv hsrcv
    rw [hdst, Std.bind_ok, hsrc, Std.bind_ok]
    have hsrc8 : src.val < 8 := by rw [hsrcv]; omega
    have hdst8 : dst.val < 8 := by rw [hdstv]; omega
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec places src (by simp [Slice.length, hpl]; exact hsrc8))
    rw [hnxt, Std.bind_ok]
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec places dst nxt (by simp [Slice.length, hpl]; exact hdst8))
    rw [hpl1, Std.bind_ok]
    have hpl1_val : pl1.val = places.val.set dst.val nxt := by rw [hpl1v, slice_set_val]
    have hpl1_len : pl1.val.length = 8 := by rw [hpl1_val, List.length_set, hpl]
    obtain ⟨pl2, hpl2, hpl2_len, hpre, hsh⟩ := ih pl1 k1 hpl1_len (by scalar_tac) (by scalar_tac)
    refine ⟨pl2, hpl2, hpl2_len, ?_, ?_⟩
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

theorem pop_owed_spec (s : ArrayLink) (offset : Usize)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) (hoff : offset.val < s.owed_len.val) :
    ∃ item s', fictionet_layer_link.Link.pop_owed Mem s offset = ok (item, s') ∧
      s'.owed_start.val < 8 ∧
      s'.owed_len.val = s.owed_len.val - 1 ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take offset.val ++
          item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (offset.val + 1) ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take offset.val ++
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (offset.val + 1) := by
  unfold fictionet_layer_link.Link.pop_owed
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hs_owed8 : s.owed.val.length = 8 := owed_len_8 s
  have h8v : (8#usize).val = 8 := rfl
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, hs_owed8]
  rw [hlen8]
  have hoff8 : offset.val < 8 := by omega
  obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start offset 8#usize hs hoff8 (by decide)
  rw [h8v] at hidxv
  rw [hidx, Std.bind_ok]
  have hidx8 : idx.val < 8 := by rw [hidxv]; omega
  obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, hs_owed8]; exact hidx8))
  rw [hitem, Std.bind_ok]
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
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    obtain ⟨st1, hst1, hst1v⟩ := after_spec s.owed_start 8#usize hs (by scalar_tac)
    rw [h8v] at hst1v
    have hst1_lt : st1.val < 8 := by rw [hst1v]; omega
    rw [hst1, Std.bind_ok, Std.bind_ok]
    simp only [hlen1, Std.bind_ok]
    refine ⟨item, { s with owed_start := st1, owed_len := len1 }, rfl, hst1_lt, by scalar_tac, rfl, hsplit, ?_⟩
    have ho0 : offset.val = 0 := by rw [h0]; rfl
    rw [ho0, List.take_zero, List.nil_append]
    have hlen_succ : s.owed_len.val = len1.val + 1 := by scalar_tac
    rw [hlen_succ, ringElems_pop s.owed.val s.owed_start.val len1.val 8 (by decide)]
    simp [hst1v]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    simp only [mem_owed_mut, array_as_mut_eq, Std.bind_ok]
    obtain ⟨s2, hs2, hs2_len, hpre, hsh⟩ :=
      shift_owed_loop_spec s.owed_start s.owed_len hs hlen (s.owed_len.val - 1 - offset.val)
        s.owed.to_slice offset (by simp [hs_owed8]) hoff rfl
    have hsh_eq : shift_owed s.owed.to_slice s.owed_start s.owed_len offset = ok s2 := by
      unfold shift_owed; rw [hlen8]; exact hs2
    let s' : ArrayLink := { s with owed := arrayMutBack s.owed s2, owed_len := len1 }
    have hrun : (do
      let p ←
        (match (s.owed.to_slice, arrayMutBack s.owed) with
         | (s1, as_mut_back) => do
           let s2' ← shift_owed s1 s.owed_start s.owed_len offset
           ok (as_mut_back s2', s.owed_start))
      let i1 ← s.owed_len - 1#usize
      ok (item, { s with owed := p.1, owed_start := p.2, owed_len := i1 })) = ok (item, s') := by
      dsimp only; rw [hsh_eq, Std.bind_ok, Std.bind_ok, hlen1, Std.bind_ok]
    refine ⟨item, s', hrun, hs, by scalar_tac, rfl, hsplit, ?_⟩
    have hbv : s'.owed.val = s2.val := arrayMutBack_val s.owed s2 (by rw [hs2_len]; rfl)
    apply List.ext_getElem
    · simp [ringElems, s']; scalar_tac
    · intro i hi1 hi2
      have hi1' : i < len1.val := by simpa [ringElems, s'] using hi1
      simp only [ringElems, s', List.getElem_map, List.getElem_range, hbv]
      by_cases hilt : i < offset.val
      · have h1 := hpre i hilt
        rw [List.getElem_append_left (by simp [ringElems]; omega)]
        simp only [ringElems, List.getElem_take, List.getElem_map, List.getElem_range]
        have hlt2 : (s.owed_start.val + i) % 8 < s2.val.length := by rw [hs2_len]; omega
        have hlt0 : (s.owed_start.val + i) % 8 < s.owed.val.length := by rw [hs_owed8]; omega
        rw [LinkStationSend.getD_eq _ _ _ hlt2, LinkStationSend.getD_eq _ _ _ hlt0]
        rw [LinkStationSend.getD_eq _ _ _ hlt2, Array.val_to_slice, LinkStationSend.getD_eq _ _ _ hlt0] at h1
        exact h1
      · have hge : offset.val ≤ i := by omega
        have h1u : (1#usize).val = 1 := rfl
        have hilen : i + 1 < s.owed_len.val := by omega
        have h1 := hsh i hge hilen
        rw [List.getElem_append_right (by simp [ringElems]; omega)]
        simp only [ringElems, List.length_take, List.length_map, List.length_range,
          Nat.min_eq_left (Nat.le_of_lt hoff), List.getElem_drop, List.getElem_map, List.getElem_range]
        have hidx_eq : offset.val + 1 + (i - offset.val) = i + 1 := by omega
        rw [hidx_eq]
        have hlt2 : (s.owed_start.val + i) % 8 < s2.val.length := by rw [hs2_len]; omega
        have hlt0 : (s.owed_start.val + (i + 1)) % 8 < s.owed.val.length := by rw [hs_owed8]; omega
        rw [LinkStationSend.getD_eq _ _ _ hlt2, LinkStationSend.getD_eq _ _ _ hlt0]
        rw [LinkStationSend.getD_eq _ _ _ hlt2, Array.val_to_slice, LinkStationSend.getD_eq _ _ _ hlt0] at h1
        exact h1

theorem owe_spec (s : ArrayLink) (item : Owed)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val < 8) :
    ∃ s', fictionet_layer_link.Link.owe Mem s item = ok (true, s') ∧
      s'.owed_start = s.owed_start ∧
      s'.owed_len.val = s.owed_len.val + 1 ∧
      s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [item] := by
  unfold fictionet_layer_link.Link.owe
  simp only [mem_owed_mut, array_as_mut_eq, Std.bind_ok]
  have hs_owed8 : s.owed.val.length = 8 := s.owed.property
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, hs_owed8]
  change ∃ s', (if s.owed_len < s.owed.to_slice.len then _ else _) = ok (true, s') ∧ _
  rw [hlen8]
  have hlt : s.owed_len < 8#usize := by scalar_tac
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  obtain ⟨at', hat, hatv⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_start) (y := s.owed_len) (by scalar_tac))
  rw [hat, Std.bind_ok]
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
  rw [hat1, Std.bind_ok]
  have hat1_8 : at1.val < 8 := by rw [hat1v]; omega
  obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.owed.to_slice at1 item (by simp [Slice.length, Array.val_to_slice, hs_owed8]; exact hat1_8))
  rw [hpl1, Std.bind_ok]
  obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  rw [hlen1, Std.bind_ok]
  let s' : ArrayLink := { s with owed := arrayMutBack s.owed pl1, owed_len := len1 }
  refine ⟨s', rfl, rfl, by scalar_tac, rfl, ?_⟩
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

theorem place4_loop_spec (s : ArrayLink) (addr : U32) (hlen : s.addresses_len.val ≤ 4) :
    ∀ (k : Nat) (at' : Usize), s.addresses_len.val - at'.val = k → at'.val ≤ s.addresses_len.val →
      ∃ idx, fictionet_layer_link.Link.place4_loop s.addresses_len addr s.addresses.to_slice at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ s.addresses_len.val ∧
        (∀ j, at'.val ≤ j → j < idx.val → s.addresses.val[j]? ≠ some addr) ∧
        (idx.val < s.addresses_len.val → s.addresses.val[idx.val]? = some addr) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [fictionet_layer_link.Link.place4_loop.eq_1]
    have hnot : ¬ (at' < s.addresses_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨s.addresses_len, rfl, by omega, le_refl _, fun j h1 h2 => by omega, fun h => by omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [fictionet_layer_link.Link.place4_loop.eq_1]
    have hlt : at' < s.addresses_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat4 : at'.val < s.addresses.val.length := by rw [addrs_len_4]; omega
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.addresses.to_slice at' (by simp [Slice.length, Array.val_to_slice, addrs_len_4]; omega))
    rw [hv, Std.bind_ok]
    have hget : s.addresses.val[at'.val]? = some v := by
      rw [List.getElem?_eq_getElem hat4]; simp only [Array.val_to_slice] at hvv; rw [hvv]
    by_cases heq : v = addr
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      exact ⟨at', rfl, le_refl _, hle, fun j h1 h2 => by omega, fun _ => by rwa [heq] at hget⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3, h4⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, by omega, h2, fun j hj1 hj2 => ?_, h4⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget]; exact fun h => heq (Option.some.inj h)
      · exact h3 j (by scalar_tac) hj2

theorem place4_spec (s : ArrayLink) (addr : U32) (hlen : s.addresses_len.val ≤ 4) :
    ∃ idx, fictionet_layer_link.Link.place4 Mem s addr = ok idx ∧
      idx.val ≤ s.addresses_len.val ∧
      (∀ j < idx.val, s.addresses.val[j]? ≠ some addr) ∧
      (idx.val < s.addresses_len.val → s.addresses.val[idx.val]? = some addr) := by
  unfold fictionet_layer_link.Link.place4
  simp only [mem_addrs_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨idx, hidx, -, hle, hne, heq⟩ :=
    place4_loop_spec s addr hlen s.addresses_len.val 0#usize (by simp) (Nat.zero_le _)
  exact ⟨idx, hidx, hle, fun j hj => hne j (Nat.zero_le _) hj, heq⟩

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
      (Slice.index_usize_spec s.addresses.to_slice at' (by simp [Slice.length, Array.val_to_slice, addrs_len_4]; omega))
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
  simp only [mem_addrs_ref, array_as_ref_eq, Std.bind_ok]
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

theorem ours_iff_mem_addrs4 {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U32) :
    (0x0800, bytes4 addr) ∈ q.addrs4 ↔ addr ∈ s.addresses.val.take s.addresses_len.val := by
  rw [inv.addrs4_eq, List.mem_map]
  constructor
  · rintro ⟨a, ha, heq⟩
    have := bytes4_inj (Prod.mk.inj heq).2
    rwa [← this]
  · intro h; exact ⟨addr, h, rfl⟩

/-! ## Part 3: ARP cache queries and timers: `LinkArpCache` -/

/-! ## Part 4: IPv4 address calls (`withdraw4`, `address4`) -/

theorem withdraw4_loop_spec (len : Usize) (hlen : len.val ≤ 4) :
    ∀ (m : Nat) (places : Slice U32) (at' : Usize),
      places.val.length = 4 → at'.val < len.val → len.val - 1 - at'.val = m →
      ∃ places', fictionet_layer_link.Link.withdraw4_loop len at' places = ok places' ∧
        places'.val.length = 4 ∧
        places'.val.take (len.val - 1) =
          places.val.take at'.val ++ (places.val.drop (at'.val + 1)).take (len.val - 1 - at'.val) := by
  intro m
  induction m with
  | zero =>
    intro places at' hpl hat hm
    rw [fictionet_layer_link.Link.withdraw4_loop.eq_1]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    rw [hat1, Std.bind_ok]
    have hnot : ¬ (at1 < len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨places, rfl, hpl, ?_⟩
    have heq : len.val - 1 = at'.val := by omega
    rw [heq, Nat.sub_self, List.take_zero, List.append_nil]
  | succ m ih =>
    intro places at' hpl hat hm
    rw [fictionet_layer_link.Link.withdraw4_loop.eq_1]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    rw [hat1, Std.bind_ok]
    have hlt : at1 < len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec places at1 (by simp [Slice.length, hpl]; scalar_tac))
    rw [hv, Std.bind_ok]
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec places at' v (by simp [Slice.length, hpl]; omega))
    rw [hpl1, Std.bind_ok]
    have hpl1_val : pl1.val = places.val.set at'.val v := by rw [hpl1v, slice_set_val]
    have hpl1_len : pl1.val.length = 4 := by rw [hpl1_val, List.length_set, hpl]
    obtain ⟨pl2, hpl2, hpl2_len, htake⟩ := ih pl1 at1 hpl1_len (by scalar_tac) (by scalar_tac)
    refine ⟨pl2, hpl2, hpl2_len, ?_⟩
    rw [htake]
    have h1 : pl1.val.take at1.val = places.val.take at'.val ++ [v] := by
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      rw [hpl1_val, ha1, List.take_set, List.take_succ_eq_append_getElem (by omega)]
      exact list_take_append_set places.val at'.val _ v (by omega)
    have h2 : (pl1.val.drop (at1.val + 1)).take (len.val - 1 - at1.val) =
        (places.val.drop (at'.val + 2)).take (len.val - 1 - (at'.val + 1)) := by
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      rw [ha1, hpl1_val, List.drop_set_of_lt (by omega)]
    rw [h1, h2, List.append_assoc]
    congr 1
    have hdrop : places.val.drop (at'.val + 1) = v :: places.val.drop (at'.val + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), hvv]
      congr 1
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      simp only [ha1]
    rw [hdrop]
    have hsub : len.val - 1 - at'.val = (len.val - 1 - (at'.val + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]
    rfl

/-- Address commands change the local IPv4 addresses and the ARP deadline. -/
theorem address4_spec_with_frame {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q', fictionet_layer_link.Link.address4 Mem s rq = ok s' ∧
      _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q' ∧
      StateInv c s' q' ∧
      s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due } := by
  cases rq with
  | Install addr =>
    unfold fictionet_layer_link.Link.address4
    simp only [ours_spec s addr inv.addrs4_len, Std.bind_ok]
    by_cases hmem : addr ∈ s.addresses.val.take s.addresses_len.val
    · simp only [hmem, decide_true, ↓reduceIte]
      have hin : (0x0800, bytes4 addr) ∈ q.addrs4 := (ours_iff_mem_addrs4 inv addr).mpr hmem
      refine ⟨s, q, rfl, ?_, inv, rfl⟩
      simp [_root_.Link.Calls.Step, readAddress4Request, bytes4_length, hin, _root_.Link.Eth.etherTypeIPv4]
    · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, mem_addrs_mut, array_as_mut_eq, Std.bind_ok]
      have hlen4 : s.addresses.to_slice.len = 4#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Slice.length, Array.val_to_slice, addrs_len_4]
      have hqlen : q.addrs4.length = s.addresses_len.val := by
        rw [inv.addrs4_eq, List.length_map, List.length_take, addrs_len_4]
        exact Nat.min_eq_left inv.addrs4_len
      by_cases hlt4 : s.addresses_len.val < 4
      · have hlt : s.addresses_len < 4#usize := by scalar_tac
        obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.addresses.to_slice s.addresses_len addr
            (by simp [Slice.length, Array.val_to_slice, addrs_len_4]; omega))
        obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
        let s1 : ArrayLink := { s with addresses := arrayMutBack s.addresses pl1, addresses_len := len1 }
        obtain ⟨due1, hdue1, -, hdue1_pos⟩ := next_arp_spec s1
        let s' : ArrayLink := { s1 with arp_due := due1 }
        have hrun : (let (places, as_mut_back) := (s.addresses.to_slice, arrayMutBack s.addresses)
            if s.addresses_len < places.len then do
              let places1 ← places.update s.addresses_len addr
              let i1 ← s.addresses_len + 1#usize
              let i2 ← fictionet_layer_link.Link.next_arp Mem { s with addresses := as_mut_back places1, addresses_len := i1 }
              ok { s with addresses := as_mut_back places1, addresses_len := i1, arp_due := i2 }
            else ok { s with addresses := as_mut_back places }) = ok s' := by
          dsimp only; rw [hlen4, ite_eq_left_of_eq_true _ _ (eq_true hlt), hpl1, Std.bind_ok, hlen1, Std.bind_ok, hdue1, Std.bind_ok]
        have hnot_in : (0x0800, bytes4 addr) ∉ q.addrs4 := fun h => hmem ((ours_iff_mem_addrs4 inv addr).mp h)
        let q' : _root_.Link.Calls.State := { q with addrs4 := q.addrs4 ++ [(0x0800, bytes4 addr)] }
        have htake_eq : s'.addresses.val.take s'.addresses_len.val =
            s.addresses.val.take s.addresses_len.val ++ [addr] := by
          have hbv : s'.addresses.val = s.addresses.val.set s.addresses_len.val addr := by
            change (arrayMutBack s.addresses pl1).val = _
            have hpl1_val : pl1.val = s.addresses.val.set s.addresses_len.val addr := by
              rw [hpl1v, slice_set_val, Array.val_to_slice]
            rw [arrayMutBack_val s.addresses pl1 (by rw [hpl1_val, List.length_set, addrs_len_4]; rfl), hpl1_val]
          have hl1 : s'.addresses_len.val = s.addresses_len.val + 1 := by scalar_tac
          rw [hbv, hl1, List.take_set,
              List.take_succ_eq_append_getElem (by rw [addrs_len_4]; omega)]
          exact list_take_append_set s.addresses.val s.addresses_len.val _ addr (by rw [addrs_len_4]; omega)
        have hcap_f : (c.maxAddrs4.any (· ≤ q.addrs4.length)) = false := by
          rw [inv.maxAddrs4_eq, hqlen]; simp; omega
        refine ⟨s', q', hrun, ?_, ?_, rfl⟩
        · simp [_root_.Link.Calls.Step, readAddress4Request, bytes4_length, hnot_in, hcap_f, q', _root_.Link.Eth.etherTypeIPv4]
        · exact
            { inv with
              addrs4_len := by change len1.val ≤ 4; scalar_tac
              addrs4_nodup := by rw [htake_eq, List.nodup_append]; exact ⟨inv.addrs4_nodup, List.nodup_singleton _, fun x hx y hy => by simp at hy; subst hy; exact fun e => hmem (e ▸ hx)⟩
              addrs4_eq := by rw [htake_eq, List.map_append, List.map_singleton, ← inv.addrs4_eq]
              arp_due_bound := fun _ n member kept want =>
                ((hdue1_pos (by change len1.val > 0; scalar_tac)).1 n member kept want).trans
                  (active_arpRetryAt_le s1 n) }
      · have hnot_lt : ¬ (s.addresses_len < 4#usize) := by intro h; exact hlt4 (by scalar_tac)
        have hback_id : arrayMutBack s.addresses s.addresses.to_slice = s.addresses := by
          rw [Std.Array.eq_iff]
          rw [arrayMutBack_val s.addresses s.addresses.to_slice (by simp [Array.val_to_slice, s.addresses.property])]
          exact Array.val_to_slice _
        have hrun : (let (places, as_mut_back) := (s.addresses.to_slice, arrayMutBack s.addresses)
            if s.addresses_len < places.len then do
              let places1 ← places.update s.addresses_len addr
              let i1 ← s.addresses_len + 1#usize
              let i2 ← fictionet_layer_link.Link.next_arp Mem { s with addresses := as_mut_back places1, addresses_len := i1 }
              ok { s with addresses := as_mut_back places1, addresses_len := i1, arp_due := i2 }
            else ok { s with addresses := as_mut_back places }) = ok s := by
          dsimp only; rw [hlen4, ite_eq_right_of_eq_false _ _ (eq_false hnot_lt), hback_id]
        have hcap_t : (c.maxAddrs4.any (· ≤ q.addrs4.length)) = true := by
          rw [inv.maxAddrs4_eq, hqlen]; simp; have := inv.addrs4_len; omega
        refine ⟨s, q, hrun, ?_, inv, rfl⟩
        simp [_root_.Link.Calls.Step, readAddress4Request, hcap_t]
  | Withdraw addr =>
    unfold fictionet_layer_link.Link.address4 fictionet_layer_link.Link.withdraw4
    obtain ⟨idx, hidx, hidx_le, hne, heq⟩ := place4_spec s addr inv.addrs4_len
    simp only [hidx, Std.bind_ok]
    let q' : _root_.Link.Calls.State :=
      { q with addrs4 := q.addrs4.filter (fun p => p != (0x0800, bytes4 addr)) }
    by_cases hnot : idx = s.addresses_len
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnot)]
      have hno_mem : addr ∉ s.addresses.val.take s.addresses_len.val := by
        intro hmem
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        rw [List.length_take, addrs_len_4] at hj
        have hjlt : j < s.addresses_len.val := by omega
        have hgj : s.addresses.val[j]? = some addr := by
          rw [List.getElem?_eq_getElem (by rw [addrs_len_4]; omega)]
          rw [List.getElem_take] at hget; rw [hget]
        exact hne j (by rw [hnot]; exact hjlt) hgj
      have hq_eq : q' = q := by
        have hno4 : (0x0800, bytes4 addr) ∉ q.addrs4 := fun h => hno_mem ((ours_iff_mem_addrs4 inv addr).mp h)
        have hf : q.addrs4.filter (fun p => p != (0x0800, bytes4 addr)) = q.addrs4 :=
          List.filter_eq_self.mpr fun p hp => bne_iff_ne.mpr fun e => hno4 (e ▸ hp)
        simp [q', hf]
      refine ⟨s, q', rfl, ?_, by rwa [hq_eq], rfl⟩
      simp [_root_.Link.Calls.Step, readAddress4Request, q', _root_.Link.Eth.etherTypeIPv4]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      have hidx_lt : idx.val < s.addresses_len.val := by
        have : idx.val ≠ s.addresses_len.val := fun e => hnot (UScalar.eq_of_val_eq e)
        omega
      simp only [mem_addrs_mut, array_as_mut_eq, Std.bind_ok]
      obtain ⟨pl1, hpl1, hpl1_len, hpl1_take⟩ :=
        withdraw4_loop_spec s.addresses_len inv.addrs4_len (s.addresses_len.val - 1 - idx.val)
          s.addresses.to_slice idx (by simp [addrs_len_4]) hidx_lt rfl
      obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
      obtain ⟨pl2, hpl2, hpl2v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec pl1 len1 0#u32 (by simp [Slice.length, hpl1_len]; have := inv.addrs4_len; scalar_tac))
      let s1 : ArrayLink := { s with addresses := arrayMutBack s.addresses pl2, addresses_len := len1 }
      obtain ⟨due1, hdue1, -, hdue1_pos⟩ := next_arp_spec s1
      let s' : ArrayLink := { s1 with arp_due := due1 }
      have hrun : (let (places, as_mut_back) := (s.addresses.to_slice, arrayMutBack s.addresses)
          do let places1 ← fictionet_layer_link.Link.withdraw4_loop s.addresses_len idx places
             let i ← s.addresses_len - 1#usize
             let places2 ← places1.update i 0#u32
             let i1 ← fictionet_layer_link.Link.next_arp Mem { s with addresses := as_mut_back places2, addresses_len := i }
             ok { s with addresses := as_mut_back places2, addresses_len := i, arp_due := i1 }) = ok s' := by
        dsimp only; rw [hpl1, Std.bind_ok, hlen1, Std.bind_ok, hpl2, Std.bind_ok, hdue1, Std.bind_ok]
      have htake_eq : s'.addresses.val.take s'.addresses_len.val =
          (s.addresses.val.take s.addresses_len.val).filter (fun x => x != addr) := by
        have hbv : s'.addresses.val = pl1.val.set len1.val 0#u32 := by
          change (arrayMutBack s.addresses pl2).val = _
          have hpl2_val : pl2.val = pl1.val.set len1.val 0#u32 := by rw [hpl2v, slice_set_val]
          rw [arrayMutBack_val s.addresses pl2 (by rw [hpl2_val, List.length_set, hpl1_len]; rfl), hpl2_val]
        have hl1 : s'.addresses_len.val = s.addresses_len.val - 1 := by scalar_tac
        rw [hbv, hl1, List.take_set_of_le (by scalar_tac), hpl1_take]
        -- Split `s.addresses.val.take s.addresses_len.val` at `idx.val`
        have hsplit : s.addresses.val.take s.addresses_len.val =
            s.addresses.val.take idx.val ++ addr :: (s.addresses.val.drop (idx.val + 1)).take (s.addresses_len.val - 1 - idx.val) := by
          have h1 : s.addresses.val.take s.addresses_len.val =
              s.addresses.val.take idx.val ++ (s.addresses.val.drop idx.val).take (s.addresses_len.val - idx.val) := by
            have := List.take_add (i := idx.val) (j := s.addresses_len.val - idx.val) (l := s.addresses.val)
            rw [Nat.add_sub_of_le (Nat.le_of_lt hidx_lt)] at this
            exact this
          rw [h1]; congr 1
          have hget := heq hidx_lt
          have hi4 : idx.val < s.addresses.val.length := by rw [addrs_len_4]; have := inv.addrs4_len; omega
          rw [List.drop_eq_getElem_cons hi4]
          have helem : s.addresses.val[idx.val]'hi4 = addr := by
            rw [List.getElem?_eq_getElem hi4] at hget; exact Option.some.inj hget
          rw [helem]
          have hsub : s.addresses_len.val - idx.val = (s.addresses_len.val - 1 - idx.val) + 1 := by omega
          rw [hsub, List.take_succ_cons]
        rw [hsplit]
        have hnd := inv.addrs4_nodup
        rw [hsplit, List.nodup_append, List.nodup_cons] at hnd
        have hf1 : (s.addresses.val.take idx.val).filter (fun x => x != addr) = s.addresses.val.take idx.val :=
          List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr fun e => hnd.2.2 x hx addr (List.mem_cons_self ..) e
        have hf2 : ((s.addresses.val.drop (idx.val + 1)).take (s.addresses_len.val - 1 - idx.val)).filter (fun x => x != addr) =
            (s.addresses.val.drop (idx.val + 1)).take (s.addresses_len.val - 1 - idx.val) :=
          List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr fun e => hnd.2.1.1 (e ▸ hx)
        simp [List.filter_append, hf1, hf2]
      refine ⟨s', q', hrun, ?_, ?_, rfl⟩
      · simp [_root_.Link.Calls.Step, readAddress4Request, q', _root_.Link.Eth.etherTypeIPv4]
      · exact
          { inv with
            addrs4_len := by have := inv.addrs4_len; change len1.val ≤ 4; scalar_tac
            addrs4_nodup := by rw [htake_eq]; exact inv.addrs4_nodup.filter _
            addrs4_eq := by
              rw [htake_eq]; dsimp only [q']; rw [inv.addrs4_eq, List.filter_map]
              congr 1; apply List.filter_congr
              intro a _
              by_cases h : a = addr
              · simp [h]
              · have hne : bytes4 a ≠ bytes4 addr := fun e => h (bytes4_inj e)
                simp [bne, h, hne]
            arp_due_bound := fun hpos n member kept want =>
              ((hdue1_pos hpos).1 n member kept want).trans (active_arpRetryAt_le s1 n) }

theorem address4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q', fictionet_layer_link.Link.address4 Mem s rq = ok s' ∧
      _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q' ∧
      StateInv c s' q' := by
  obtain ⟨s', q', run, step, valid, _⟩ := address4_spec_with_frame inv rq
  exact ⟨s', q', run, step, valid⟩

#print axioms address4_spec_with_frame

/-! ## Part 5: ARP wire emission (`write_arp`, owed reply, `request_header`, `write_request`) -/

theorem arp_header_bytes (dst src : _root_.Link.Eth.Mac) (d : _root_.Link.Bytes) :
    _root_.Link.Eth.header ⟨dst, src, none, .typed _root_.Link.Eth.etherTypeArp d⟩ =
      dst.toList ++ src.toList ++ (core.num.U16.to_be_bytes ARP).val.map _root_.Link.ofWire := by
  have e : (ARP : U16).val = _root_.Link.Eth.etherTypeArp := by simp [ARP, _root_.Link.Eth.etherTypeArp]
  simp only [_root_.Link.Eth.header, _root_.Link.Eth.Client.lengthType, List.append_nil,
    _root_.Link.u16, LinkStationSend.to_be16, e]

theorem write_arp_spec (s : ArrayLink) (arp : ArpOut) (out : Slice U8)
    (hlen : out.val.length = 60) :
    let pkt : _root_.Link.Arp.Packet :=
      ⟨1, 0x0800, arp.operation.val, s.address.val.map _root_.Link.ofWire,
        bytes4 arp.sender, arp.target_link.val.map _root_.Link.ofWire, bytes4 arp.target⟩
    let toArr : Std.Array U8 6#usize := if arp.operation = 1#u16 then BROADCAST else arp.target_link
    ∃ out', fictionet_layer_link.Link.write_arp Mem s arp out = ok out' ∧
      out'.val.length = 60 ∧
      out'.val.map _root_.Link.ofWire =
        _root_.Link.Eth.header ⟨macOf toArr, macOf s.address, none,
          .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes pkt)⟩ ++
        _root_.Link.Arp.bytes pkt ++ List.replicate 18 0 := by
  intro pkt toArr
  unfold fictionet_layer_link.Link.write_arp
  have hto_eq : (if arp.operation = 1#u16 then ok BROADCAST else ok arp.target_link) = ok toArr := by
    by_cases h : arp.operation = 1#u16 <;> simp [toArr, h]
  rw [hto_eq, Std.bind_ok]
  obtain ⟨out1, hout1, hout1v⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec out toArr s.address ARP (by simp [Slice.length, hlen]))
  rw [hout1, Std.bind_ok]
  simp only [lift, Std.bind_ok]
  let spa := core.num.U32.to_be_bytes arp.sender
  let tpa := core.num.U32.to_be_bytes arp.target
  let req : fictionet_proto_link.arp.Request :=
    { hardware := 1#u16, protocol := IPV4, operation := arp.operation,
      sender_hardware := s.address.to_slice, sender_protocol := spa.to_slice,
      target_hardware := arp.target_link.to_slice, target_protocol := tpa.to_slice }
  have hpkt_eq : (⟨req.hardware.val, req.protocol.val, req.operation.val,
      req.sender_hardware.val.map _root_.Link.ofWire,
      req.sender_protocol.val.map _root_.Link.ofWire,
      req.target_hardware.val.map _root_.Link.ofWire,
      req.target_protocol.val.map _root_.Link.ofWire⟩ : _root_.Link.Arp.Packet) = pkt := by
    simp only [req, pkt, IPV4, Array.val_to_slice, spa, tpa, to_be_bytes4_eq]; rfl
  have hwf : _root_.Link.Arp.WellFormed pkt := by
    refine ⟨?_, ?_, ?_, ?_, by simp [pkt], by simp [pkt], ?_⟩
    · simp [pkt, s.address.property, arp.target_link.property]
    · simp [pkt, bytes4_length]
    · simp [pkt, s.address.property]
    · simp [pkt, bytes4_length]
    · have := arp.operation.hBounds; simp [UScalarTy.numBits] at this; exact this
  obtain ⟨encOut, henc, henc_spec⟩ := LinkRfc.arp_encode_rfc req
  rw [hpkt_eq] at henc_spec
  rw [henc, Std.bind_ok]
  cases encOut with
  | none =>
    exact absurd ⟨hwf, rfl⟩ (henc_spec (_root_.Link.Arp.bytes pkt))
  | some emitter =>
    obtain ⟨b, ⟨-, rfl⟩, R, hR0, hRstep⟩ := henc_spec
    obtain ⟨i42, hha, hi42v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := ARP_LEN) (by simp [HEADER, ARP_LEN]; scalar_tac))
    have hi42 : i42.val = 42 := by simp [HEADER, ARP_LEN] at hi42v; exact hi42v
    have hout1_len : out1.val.length = 60 := by
      rw [hout1v]; simp [toArr.property, s.address.property, (core.num.U16.to_be_bytes ARP).property, hlen]
    obtain ⟨⟨s5, back1⟩, hidx1, hs5v, hs5_len_eq, hback1⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := HEADER, «end» := i42 } out1
        (by simp [HEADER]; omega) (by simp [Slice.length, hout1_len]; omega))
    obtain ⟨n, done, e2, s6, hemit, hn, hs6v, -, -⟩ := hRstep emitter _ hR0 s5
    have hbs_len : (_root_.Link.Arp.bytes pkt).length = 28 := by
      simp [_root_.Link.Arp.bytes, pkt, s.address.property, arp.target_link.property, bytes4_length, _root_.Link.u16]
    have hs5_len : s5.val.length = 28 := by
      have : s5.length = 28 := by simp [HEADER, hi42] at hs5_len_eq; exact hs5_len_eq
      simpa [Slice.length] using this
    have hn28 : n.val = 28 := by rw [hn, hs5_len, List.length_map, hbs_len]; decide
    have hs6_eq : s6.val = (_root_.Link.Arp.bytes pkt).map _root_.Link.toWire := by
      rw [hs6v, hn28, List.take_of_length_le (by simp [hbs_len]),
          List.drop_of_length_le (by omega), List.append_nil]
    have hback1_val : (back1 s6).val = out1.val.take 14 ++ s6.val ++ out1.val.drop 42 := by
      rw [hback1 s6]
      have hss : (out1.setSlice! HEADER.val s6).val = out1.val.setSlice! HEADER.val s6.val := by
        simp [Slice.setSlice!]
      rw [hss, LinkStationSend.setSlice_eq out1.val s6.val HEADER.val (by simp [HEADER, hs6_eq, hbs_len, hout1_len])]
      simp [HEADER, hs6_eq, hbs_len, hout1_len]
    have hout2_len : (back1 s6).val.length = 60 := by
      rw [hback1_val, hs6_eq]; simp [hout1_len, hbs_len]
    obtain ⟨⟨s4, back2⟩, hidx2, hs4v, hs4_len_eq, hback2⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := i42 } (back1 s6) (by simp [Slice.length, hout2_len, hi42]))
    obtain ⟨s5', hfill, hs5'_len, hs5'v⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec core.clone.CloneU8 s4 0#u8
        (by simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone, WP.spec_ok]))
    have hs4_len : s4.val.length = 18 := by rw [hs4v, List.length_drop, hout2_len, hi42]
    have hback2_val : (back2 s5').val = (back1 s6).val.take 42 ++ List.replicate 18 0#u8 := by
      rw [hback2 s5', hs5'v]
      have hs4l : s4.length = 18 := by simpa [Slice.length] using hs4_len
      rw [hs4l, hi42, LinkStationSend.setSlice_eq (back1 s6).val (List.replicate 18 0#u8) 42 (by simp [hout2_len])]
      simp [hout2_len]
    have hidx1' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        out1 { start := HEADER, «end» := i42 } = ok (s5, back1) := hidx1
    have hidx2' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (back1 s6) { start := i42 } = ok (s4, back2) := hidx2
    have hemit' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
        (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
        (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
          fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
          (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
            fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5 =
        ok ((n, done), e2, s6) := hemit
    have hpart1 :
        (do let i ← HEADER + ARP_LEN
            let (s5', index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out1 { start := HEADER, «end» := i }
            let (_, _, s6') ← fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
              (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                  (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5'
            ok (index_mut_back s6')) = ok (back1 s6) := by
      rw [hha, Std.bind_ok, hidx1', Std.bind_ok]
      change (do
        let (_, _, s6') ← fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
          (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
          (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
            fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5
        ok (back1 s6')) = ok (back1 s6)
      rw [hemit', Std.bind_ok]; rfl
    have hrun : (do
      let out2 ←
        (do let i ← HEADER + ARP_LEN
            let (s5', index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out1 { start := HEADER, «end» := i }
            let (_, _, s6') ← fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
              (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                  (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5'
            ok (index_mut_back s6'))
      let i ← HEADER + ARP_LEN
      let (s4', index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out2 { start := i }
      let s5'' ← core.slice.Slice.fill core.clone.CloneU8 s4' 0#u8
      ok (index_mut_back s5'')) = ok (back2 s5') := by
      rw [hpart1, Std.bind_ok, hha, Std.bind_ok, hidx2', Std.bind_ok]
      change (do let s5'' ← core.slice.Slice.fill core.clone.CloneU8 s4 0#u8; ok (back2 s5'')) = ok (back2 s5')
      rw [hfill, Std.bind_ok]
    refine ⟨back2 s5', hrun, by rw [hback2_val]; simp [hout2_len], ?_⟩
    have htake14 : out1.val.take 14 = toArr.val ++ s.address.val ++ (core.num.U16.to_be_bytes ARP).val := by
      rw [hout1v, List.take_append_of_le_length (by simp [toArr.property, s.address.property, (core.num.U16.to_be_bytes ARP).property])]
      rw [List.take_of_length_le (by simp [toArr.property, s.address.property, (core.num.U16.to_be_bytes ARP).property])]
    have htake42 : (back1 s6).val.take 42 = out1.val.take 14 ++ s6.val := by
      rw [hback1_val, List.take_append_of_le_length (by simp [hout1_len, hs6_eq, hbs_len])]
      rw [List.take_of_length_le (by simp [hout1_len, hs6_eq, hbs_len])]
    rw [hback2_val, htake42, htake14, hs6_eq, arp_header_bytes, macOf_toList, macOf_toList]
    have hrt : (_root_.Link.Arp.bytes pkt).map (_root_.Link.ofWire ∘ _root_.Link.toWire) = _root_.Link.Arp.bytes pkt := by
      have hid : (_root_.Link.ofWire ∘ _root_.Link.toWire) = id := by funext x; cases x; rfl
      simp [hid]
    simp [List.map_append, List.map_map, hrt, List.map_replicate, _root_.Link.ofWire]

theorem eth_encodes_arp_frame (dst src : _root_.Link.Eth.Mac) (hsrc : _root_.Link.Eth.isGroup src = false)
    (pkt : _root_.Link.Arp.Packet) (hwf : _root_.Link.Arp.WellFormed pkt)
    (hlen28 : (_root_.Link.Arp.bytes pkt).length = 28) :
    let r : _root_.Link.Eth.Request := ⟨dst, src, none, .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes pkt)⟩
    let w := _root_.Link.Eth.header r ++ _root_.Link.Arp.bytes pkt ++ List.replicate 18 0
    _root_.Link.Eth.Encodes r w := by
  intro r w
  refine ⟨hsrc, ?_, ?_, ?_, ?_, ?_, ⟨List.replicate 18 0, ?_, rfl⟩⟩
  · simp [r, _root_.Link.Eth.header, _root_.Link.Eth.Client.data, _root_.Link.Eth.Client.lengthType,
      _root_.Link.Eth.FrameLimit.withoutFcs, _root_.Link.u16, hlen28]
  · intro d h; cases h
  · intro et d h
    simp only [r, _root_.Link.Eth.Client.typed.injEq] at h
    obtain ⟨rfl, -⟩ := h; decide
  · intro _ d h
    simp only [r, _root_.Link.Eth.Client.typed.injEq] at h
    exact absurd h.1 (by decide)
  · intro t h; cases h
  · simp [r, _root_.Link.Eth.padLengthOk, _root_.Link.Eth.minFrameNoFcs, _root_.Link.Eth.Client.data, hlen28]

theorem arp_reply_step {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (arp : ArpOut) (o : _root_.Link.Station.Owed)
    (hrel : ArpOwedRel (s.address.val.map _root_.Link.ofWire) arp o)
    (out : Slice U8) (hout_len : out.val.length = 60) :
    ∃ out' r, fictionet_layer_link.Link.write_arp Mem s arp out = ok out' ∧
      out'.val.length = 60 ∧
      _root_.Link.Arp.EthReplyEncodes o.st o.chk o.before o.after o.request o.reply r
        (out'.val.map _root_.Link.ofWire) := by
  obtain ⟨hop2, hrd1, hst_hw, hto_hw, hrp_pkt, hwf_req, hrecv⟩ := hrel
  obtain ⟨out', hw, hlen', hbytes⟩ := write_arp_spec s arp out hout_len
  have hnot1 : arp.operation ≠ 1#u16 := by rw [hop2]; decide
  simp only [hnot1, ↓reduceIte] at hbytes
  let pkt : _root_.Link.Arp.Packet :=
    ⟨1, 0x0800, 2, s.address.val.map _root_.Link.ofWire,
      bytes4 arp.sender, arp.target_link.val.map _root_.Link.ofWire, bytes4 arp.target⟩
  have hpkt_eq : o.reply.packet = pkt := hrp_pkt
  have hwf_rp : _root_.Link.Arp.WellFormed o.reply.packet := by
    rw [hpkt_eq]
    refine ⟨?_, ?_, ?_, ?_, by simp [pkt], by simp [pkt], by simp [pkt]⟩ <;>
      simp [pkt, s.address.property, arp.target_link.property, bytes4_length]
  have hlen28 : (_root_.Link.Arp.bytes o.reply.packet).length = 28 := by
    rw [hpkt_eq]
    simp [_root_.Link.Arp.bytes, pkt, s.address.property, arp.target_link.property, bytes4_length, _root_.Link.u16]
  let r : _root_.Link.Eth.Request :=
    ⟨macOf arp.target_link, macOf s.address, none,
      .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes o.reply.packet)⟩
  have hsrc_ind : _root_.Link.Eth.isGroup (macOf s.address) = false := by
    rw [← inv.station_mac]; exact c.station.recog.station_individual
  have hbytes' : out'.val.map _root_.Link.ofWire =
      _root_.Link.Eth.header r ++ _root_.Link.Arp.bytes o.reply.packet ++ List.replicate 18 0 := by
    simpa [r, hpkt_eq, pkt, hop2] using hbytes
  refine ⟨out', r, hw, hlen', ?_⟩
  refine ⟨hrd1, hwf_req, hrecv, hwf_rp, ?_, ?_⟩
  · refine ⟨by rw [macOf_toList, hst_hw], rfl, by rw [macOf_toList, hto_hw], rfl⟩
  · rw [hbytes']
    exact eth_encodes_arp_frame (macOf arp.target_link) (macOf s.address) hsrc_ind o.reply.packet hwf_rp hlen28

private abbrev ExhaustedArpRow (s : ArrayLink) : Prop :=
  ∃ n ∈ s.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes ∧ 3 ≤ n.sent.val

private def requestHeaderAfterScan (s : ArrayLink) :
    Result (Option (fictionet_core.layer.Header fictionet_interface_frames.Device) × ArrayLink) := do
  let index ← fictionet_layer_link.Link.wanted Mem s s.now
  let count ← fictionet_layer_link.Link.neighbours_len Mem s
  if index = count then
    let due ← fictionet_layer_link.Link.next_arp Mem s
    let last ← core.num.U64.MAX - 1#u64
    let place ← fictionet_layer_link.Link.free_place Mem s s.now
    if ((due = core.num.U64.MAX) && (s.now >= last)) && (place = count)
    then ok (none, { s with arp_due := last })
    else ok (none, { s with arp_due := due })
  else ok (some ⟨MIN_FRAME, (), 0#usize⟩, s)

private theorem request_header_after_scan_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s', requestHeaderAfterScan s = ok (o, s') ∧
      s' = { s with arp_due := s'.arp_due } ∧ StateInv c s' q ∧
      (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧ s' = s ∧
        ∃ idx, fictionet_layer_link.Link.wanted Mem s s.now = ok idx ∧ idx.val < 8) ∧
      (o = none →
        (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s) ∧
        (s'.arp_due.val = U64.max → s.addresses_len.val = 0 ∨
          ∀ n ∈ s.neighbours.val, ¬ (n.kept = .Unresolved ∧ n.want = .Yes))) := by
  obtain ⟨idx, hidx, hle, hok, hno⟩ := wanted_spec s s.now
  unfold requestHeaderAfterScan
  rw [hidx, Std.bind_ok, neighbours_len_eq, Std.bind_ok]
  by_cases h8 : idx = 8#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h8)]
    obtain ⟨due, hdue, hdue0, hduepos⟩ := next_arp_spec s
    rw [hdue, Std.bind_ok]
    have hdue_bound : s.addresses_len.val > 0 → ∀ n ∈ s.neighbours.val, n.kept = .Unresolved →
        n.want = .Yes → due.val ≤ activeAt (whenReady n.asked 1000) :=
      fun hp n hn hku hwy => ((hduepos hp).1 n hn hku hwy).trans (active_arpRetryAt_le s n)
    have hdue_gt : s.now.val < U64.max / 2 → s.now.val < due.val ∨ ExhaustedArpRow s := by
      intro hhalf
      by_cases exhausted : ExhaustedArpRow s
      · exact Or.inr exhausted
      left
      by_cases h0 : s.addresses_len.val = 0
      · rw [hdue0 h0]; have := u64_max_nat; omega
      · rcases (hduepos (by omega)).2 with hmax | ⟨n, hn, hku, hwy, heq⟩
        · rw [hmax]; have := u64_max_nat; omega
        · have tries : n.sent.val < 3 := by
            by_contra h
            exact exhausted ⟨n, hn, hku, hwy, by omega⟩
          rw [heq, arpRetryAt]
          rcases hno (by rw [h8]; rfl) with h0' | hall
          · omega
          · obtain ⟨t, ht, htl⟩ := hall n hn hku hwy tries
            have h1 : s.now.val < whenReady n.asked 1000 := by
              rw [ht]; unfold whenReady; dsimp only
              have htle := inv.nb_asked_le n hn t ht
              have := u64_max_nat; omega
            unfold activeAt; have := u64_max_nat; omega
    have hdue_max : due.val = U64.max → s.addresses_len.val = 0 ∨
        ∀ n ∈ s.neighbours.val, ¬ (n.kept = .Unresolved ∧ n.want = .Yes) := by
      intro hmax
      by_cases h0 : s.addresses_len.val = 0
      · exact Or.inl h0
      · right; intro n hn ⟨hku, hwy⟩
        have hb := (hduepos (by omega)).1 n hn hku hwy
        unfold activeAt at hb; have := u64_max_nat; omega
    obtain ⟨m1, hm1, hm1v⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by have := u64_max_val; have := u64_max_nat; scalar_tac))
    rw [hm1, Std.bind_ok]
    obtain ⟨fp, hfp, hfp_le, -, -⟩ := free_place_spec s s.now
    rw [hfp, Std.bind_ok]
    by_cases hcond : ((due = core.num.U64.MAX) && (s.now >= m1)) && (fp = 8#usize)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have hm1_nat : m1.val = U64.max - 1 := by
        have := u64_max_val; have := u64_max_nat; scalar_tac
      have hdue_is_max : due.val = U64.max := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rw [hcond.1.1, u64_max_val]
      refine ⟨none, { s with arp_due := m1 }, rfl, rfl, ?_, (fun _ h => by cases h), fun _ => ⟨?_, ?_⟩⟩
      · exact
          { inv with
            arp_due_bound := fun hpos n hn hku hwy => by
              have hb := hdue_bound hpos n hn hku hwy
              rw [hdue_is_max] at hb
              unfold activeAt at hb
              have := u64_max_nat
              omega }
      · intro hhalf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hge : s.now.val ≥ m1.val := by scalar_tac
        rw [hm1_nat] at hge
        have := u64_max_nat; omega
      · intro hne; simp only [hm1_nat] at hne; have := u64_max_nat; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      exact ⟨none, { s with arp_due := due }, rfl, rfl, { inv with arp_due_bound := hdue_bound },
        (fun _ h => by cases h), fun _ => ⟨hdue_gt, hdue_max⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h8)]
    have hlt8 : idx.val < 8 := by
      have : idx.val ≠ 8 := fun e => h8 (UScalar.eq_of_val_eq e)
      omega
    exact ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s, rfl, rfl, inv,
      (fun hd heq => ⟨Option.some.inj heq.symm, rfl, idx, rfl, hlt8⟩),
      (fun h => by cases h)⟩

private abbrev ArpSilentAt (c : _root_.Link.Calls.Config) (now : U64)
    (es : List _root_.Link.Calls.Ev) : Prop :=
  ∀ e ∈ es, (_root_.Link.Calls.rfc c).below e = [] ∧
    (_root_.Link.Calls.rfc c).above e = [] ∧
    (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
    ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now.val)

/-- A silent ARP scan may append upper notices while preserving current IPv6 work. -/
def ArpPreservesNdAt (c : _root_.Link.Calls.Config) (now : U64)
    (before after : _root_.Link.Calls.State) : Prop :=
  before.nd.missedDeadline = false → ¬ before.nd.Overdue c now.val →
    after.nd = { before.nd with owedUp := after.nd.owedUp }

/-- Relate the native ordered failure scan to silent station events and queued notices. -/
theorem arp_failure_scan_runs {c : _root_.Link.Calls.Config} {now : U64}
    {index : Nat} {before after : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now index before after failed) :
    ∀ {q : _root_.Link.Calls.State}, StateInv c before q → before.now = now →
      ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        ArpSilentAt c now es ∧ StateInv c after q' ∧
        after = { before with
          neighbours := after.neighbours
          owed_up := after.owed_up
          owed_up_len := after.owed_up_len } ∧ ArpPreservesNdAt c now q q' := by
  induction scan with
  | done s =>
    intro q inv clock
    exact ⟨[], q, .nil rfl, by simp [ArpSilentAt], inv, rfl, fun _ _ => rfl⟩
  | skip _ _ _ ih =>
    intro q inv clock
    exact ih inv clock
  | @expire i s updated final row tail update _ ih =>
    intro q inv clock
    have member := List.mem_of_getElem? update.entry
    have three : row.sent.val = 3 := by rw [update.due.2.1]; unfold ARP_ATTEMPTS; rfl
    have attempted : 0 < row.sent.val := by omega
    obtain ⟨flush, q0, flushRun, quietFlush, _, inv0, fresh, ndFlush⟩ := inv.flush_expired_with_nd
    have absent : ¬ ∃ ea ∈ q0.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧ ea.1.spa = bytes4 row.address := by
      rintro ⟨entry, found, _, same⟩
      have stale := (inv0.nb_arp_waiting row member update.due.1).2 attempted entry found same
      have live := fresh entry found
      rw [inv0.clock_eq, inv0.station_timeout] at live
      omega
    obtain ⟨wanted, history⟩ := (inv0.nb_arp_attempts row member update.due.1).2 attempted
    obtain ⟨step, inv1, _, _⟩ := arpFailureUpdate_step inv0 update clock wanted history absent
    have clock' : updated.now = now := by rw [update.fields]; exact clock
    let failedState : _root_.Link.Calls.State :=
      { q0 with
        failed4 := (bytes4 row.address, min (2 ^ 64 - 1) (q0.arp.clock + 3000)) ::
          q0.failed4.filter (fun entry => entry.1 != bytes4 row.address)
        nd := { q0.nd with owedUp := q0.nd.owedUp ++ [.unreachable (bytes4 row.address)] } }
    have failedInv : StateInv c updated failedState := inv1
    obtain ⟨rest, q', restRun, quietRest, inv', frame, ndRest⟩ := ih failedInv clock'
    let ev : _root_.Link.Calls.Ev := .arpResolutionFailed (bytes4 row.address)
    have prefixRun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (flush ++ [ev]) _ :=
      .snoc flushRun step
    refine ⟨(flush ++ [ev]) ++ rest, q', runs_append prefixRun restRun, ?_, inv', ?_, ?_⟩
    · intro event found
      rcases List.mem_append.mp found with first | suffix
      · rcases List.mem_append.mp first with earlier | current
        · obtain ⟨below, above, up, down, time⟩ := quietFlush event earlier
          exact ⟨below, above, up, down, Or.inr (by rw [time, inv.clock_eq, clock])⟩
        · simp only [List.mem_singleton] at current
          subst event
          exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      · exact quietRest event suffix
    · calc
        final = { updated with
          neighbours := final.neighbours
          owed_up := final.owed_up
          owed_up_len := final.owed_up_len } := frame
        _ = _ := by rw [update.fields]

    · intro missed overdue
      have ndSame : q0.nd = q.nd := ndFlush missed (by rwa [inv.clock_eq, clock])
      have failedFrame : failedState.nd = { q.nd with owedUp := failedState.nd.owedUp } := by
        have beforeFlush : failedState.nd = { q0.nd with owedUp := failedState.nd.owedUp } := rfl
        rw [beforeFlush]
        conv_rhs => rw [← ndSame]
      have missed' : failedState.nd.missedDeadline = false := by rw [failedFrame]; exact missed
      have overdue' : ¬ failedState.nd.Overdue c now.val := by rw [failedFrame]; exact overdue
      rw [ndRest missed' overdue', failedFrame]

theorem request_header_spec_with_nd {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s' es q', fictionet_layer_link.Link.request_header Mem s = ok (o, s') ∧
      s' = { s with
        neighbours := s'.neighbours
        owed_up := s'.owed_up
        owed_up_len := s'.owed_up_len
        arp_due := s'.arp_due } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      ArpSilentAt c s.now es ∧ StateInv c s' q' ∧
      (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧
        ∃ idx, fictionet_layer_link.Link.wanted Mem s' s'.now = ok idx ∧ idx.val < 8) ∧
      (o = none →
        (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s') ∧
        (s'.arp_due.val = U64.max → s'.addresses_len.val = 0 ∨
          ∀ n ∈ s'.neighbours.val, ¬ (n.kept = .Unresolved ∧ n.want = .Yes))) ∧
      ArpPreservesNdAt c s.now q q' := by
  unfold fictionet_layer_link.Link.request_header
  by_cases early : s.now < s.arp_due
  · rw [ite_eq_left early]
    refine ⟨none, s, [], q, rfl, rfl, .nil rfl, by simp [ArpSilentAt], inv,
      (fun _ impossible => by cases impossible), (fun _ => ⟨fun _ => Or.inl early, fun never => ?_⟩),
      fun _ _ => rfl⟩
    by_cases noLocal : s.addresses_len.val = 0
    · exact Or.inl noLocal
    · right
      intro row member ⟨unresolved, wanted⟩
      have bound := inv.arp_due_bound (Nat.pos_of_ne_zero noLocal) row member unresolved wanted
      unfold activeAt at bound
      have := u64_max_nat
      omega
  · rw [ite_eq_right early]
    obtain ⟨scanned, failed, run, trace⟩ := fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    obtain ⟨es, q1, runs, quiet, scannedInv, frame, ndQuiet⟩ := arp_failure_scan_runs trace inv rfl
    have now : scanned.now = s.now := by conv_lhs => rw [frame]
    rw [run, Std.bind_ok]
    obtain ⟨o, final, finished, fields, finalInv, available, absent⟩ :=
      request_header_after_scan_spec scannedInv
    refine ⟨o, final, es, q1, ?_, ?_, runs, quiet, finalInv, ?_, ?_, ndQuiet⟩
    · rw [← now]
      exact finished
    · calc
        final = { scanned with arp_due := final.arp_due } := fields
        _ = _ := by
          have rows : final.neighbours = scanned.neighbours := congrArg (·.neighbours) fields
          have queue : final.owed_up = scanned.owed_up := congrArg (·.owed_up) fields
          have length : final.owed_up_len = scanned.owed_up_len := congrArg (·.owed_up_len) fields
          rw [rows, queue, length, frame]
    · intro hd h
      obtain ⟨same, preserve, i, read, valid⟩ := available hd h
      exact ⟨same, i, by rwa [preserve], valid⟩
    · intro h
      obtain ⟨progress, maxSpec⟩ := absent h
      refine ⟨fun time => ?_, fun timer => ?_⟩
      · have future := progress (by rwa [now])
        rw [now] at future
        rcases future with active | exhausted
        · exact Or.inl active
        · exact Or.inr (by rw [fields]; exact exhausted)
      · have maxed := maxSpec timer
        rw [fields]
        exact maxed

theorem request_header_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s' es q', fictionet_layer_link.Link.request_header Mem s = ok (o, s') ∧
      s' = { s with
        neighbours := s'.neighbours
        owed_up := s'.owed_up
        owed_up_len := s'.owed_up_len
        arp_due := s'.arp_due } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      ArpSilentAt c s.now es ∧ StateInv c s' q' ∧
      (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧
        ∃ idx, fictionet_layer_link.Link.wanted Mem s' s'.now = ok idx ∧ idx.val < 8) ∧
      (o = none →
        (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s') ∧
        (s'.arp_due.val = U64.max → s'.addresses_len.val = 0 ∨
          ∀ n ∈ s'.neighbours.val, ¬ (n.kept = .Unresolved ∧ n.want = .Yes))) := by
  obtain ⟨output, final, log, state, run, physical, runs, silent, valid, available, absent, _⟩ :=
    request_header_spec_with_nd inv
  exact ⟨output, final, log, state, run, physical, runs, silent, valid, available, absent⟩

private theorem arp_failure_scan_finished {now : U64} {index : Nat}
    {before after : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now index before after failed) :
    before.owed_up_len.val ≤ after.owed_up_len.val ∧
      (∀ j < index, after.neighbours.val[j]? = before.neighbours.val[j]?) ∧
      (after.owed_up_len.val < 32 → ∀ j ≥ index, ∀ row,
        after.neighbours.val[j]? = some row → ¬ ArpFailureDue row now) := by
  induction scan with
  | done s =>
    refine ⟨Nat.le_refl _, fun _ _ => rfl, fun _ j outside row read => ?_⟩
    have within := (List.getElem?_eq_some_iff.mp read).1
    rw [nb_len_8] at within
    omega
  | @skip i s final row skipped found blocked _ ih =>
    refine ⟨ih.1, fun j before => ih.2.1 j (by omega), ?_⟩
    intro room j visited r read
    by_cases same : j = i
    · subst j
      have old := ih.2.1 i (by omega)
      rw [old, found] at read
      obtain rfl := Option.some.inj read
      rcases blocked with full | stillWaiting
      · have length := ih.1
        omega
      · exact stillWaiting
    · exact ih.2.2 room j (by omega) r read
  | @expire i s updated final row failed update _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · have count := update.length
      have later := ih.1
      omega
    · intro j before
      rw [ih.2.1 j (by omega), update.neighbours, List.getElem?_set_ne (by omega : i ≠ j)]
    · intro room j visited r read
      by_cases same : j = i
      · subst j
        have old := ih.2.1 i (by omega)
        have within := (List.getElem?_eq_some_iff.mp update.entry).1
        rw [old, update.neighbours, List.getElem?_set_self within] at read
        obtain rfl := Option.some.inj read
        intro stillDue
        cases stillDue.1
      · exact ih.2.2 room j (by omega) r read

/-- Preparing an ARP request can append failure notices and retains unread notices. -/
theorem request_header_upward_length_le {c : _root_.Link.Calls.Config}
    {s final : ArrayLink} {q : _root_.Link.Calls.State} {output}
    (inv : StateInv c s q)
    (run : fictionet_layer_link.Link.request_header Mem s = ok (output, final)) :
    s.owed_up_len.val ≤ final.owed_up_len.val := by
  unfold fictionet_layer_link.Link.request_header at run
  by_cases early : s.now < s.arp_due
  · rw [ite_eq_left early, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
  · rw [ite_eq_right early] at run
    obtain ⟨scanned, _, scanRun, trace⟩ :=
      fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    obtain ⟨_, _, _, _, scannedInv, frame, _⟩ := arp_failure_scan_runs trace inv rfl
    have now : scanned.now = s.now := congrArg (·.now) frame
    rw [scanRun, Std.bind_ok, ← now] at run
    change requestHeaderAfterScan scanned = ok (output, final) at run
    obtain ⟨_, _, finish, fields, _, _, _⟩ := request_header_after_scan_spec scannedInv
    rw [run, ok.injEq, Prod.mk.injEq] at finish
    rw [finish.2, fields]
    exact (arp_failure_scan_finished trace).1

/-- Preparing an ARP request preserves the reservations of waiting resolutions. -/
theorem request_header_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s final : ArrayLink} {q : _root_.Link.Calls.State} {output}
    (inv : StateInv c s q)
    (run : fictionet_layer_link.Link.request_header Mem s = ok (output, final))
    (cap : ResolutionCapacity s) : ResolutionCapacity final := by
  unfold fictionet_layer_link.Link.request_header at run
  by_cases early : s.now < s.arp_due
  · rw [ite_eq_left early, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact cap
  · rw [ite_eq_right early] at run
    obtain ⟨scanned, _, scanRun, trace⟩ :=
      fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    obtain ⟨_, _, _, _, scannedInv, frame, _⟩ := arp_failure_scan_runs trace inv rfl
    have clock : scanned.now = s.now := congrArg (·.now) frame
    rw [scanRun, Std.bind_ok, ← clock] at run
    change requestHeaderAfterScan scanned = ok (output, final) at run
    obtain ⟨_, _, finish, fields, _, _, _⟩ := request_header_after_scan_spec scannedInv
    rw [run, ok.injEq, Prod.mk.injEq] at finish
    rw [finish.2, fields]
    exact (trace.preserves_capacity cap).frame rfl rfl (le_refl _)

#print axioms request_header_preserves_resolution_capacity

/-- Rechecking an offered ARP frame at the same clock cannot queue a second
failure scan or change the frame selection. -/
theorem request_header_some_post {c : _root_.Link.Calls.Config} {s final : ArrayLink}
    {q : _root_.Link.Calls.State}
    {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c s q)
    (run : fictionet_layer_link.Link.request_header Mem s = ok (some header, final)) :
    fictionet_layer_link.Link.request_header Mem final = ok (some header, final) ∧
    ∃ failed, ArpFailureScan s.now 0 s final failed := by
  unfold fictionet_layer_link.Link.request_header at run
  by_cases early : s.now < s.arp_due
  · rw [ite_eq_left early, ok.injEq, Prod.mk.injEq] at run
    cases run.1
  · rw [ite_eq_right early] at run
    obtain ⟨scanned, failed, scannedRead, trace⟩ :=
      fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    obtain ⟨_, q1, _, _, scannedInv, frame, _⟩ := arp_failure_scan_runs trace inv rfl
    have now : scanned.now = s.now := congrArg (·.now) frame
    have due : scanned.arp_due = s.arp_due := congrArg (·.arp_due) frame
    rw [scannedRead, Std.bind_ok, ← now] at run
    change requestHeaderAfterScan scanned = ok (some header, final) at run
    obtain ⟨output, finish, native, _, _, some', _⟩ := request_header_after_scan_spec scannedInv
    rw [run, ok.injEq, Prod.mk.injEq] at native
    obtain ⟨outputEq, finalEq⟩ := native
    obtain ⟨exactHeader, finalSame, index, found, inside⟩ := some' header outputEq.symm
    have finalScan : final = scanned := finalEq.trans finalSame
    rw [finalScan]
    have exhausted := arp_failure_scan_finished trace
    have stopped : scanned.owed_up_len.val = 32 ∨ ∀ row ∈ scanned.neighbours.val, ¬ ArpFailureDue row scanned.now := by
      by_cases full : scanned.owed_up_len.val = 32
      · exact Or.inl full
      · right
        have cap := scannedInv.owed_up_len_le
        intro row member
        obtain ⟨j, inside, found⟩ := List.getElem_of_mem member
        rw [now]
        exact exhausted.2.2 (by omega) j (Nat.zero_le _) row (List.getElem?_eq_some_iff.mpr ⟨inside, found⟩)
    have noMore := fail_due_arp_stalled scanned scanned.now stopped
    have dueNow : ¬ scanned.now < scanned.arp_due := by rwa [now, due]
    have available : index ≠ 8#usize := by intro eq; rw [eq] at inside; simp at inside
    refine ⟨?_, failed, trace⟩
    unfold fictionet_layer_link.Link.request_header
    rw [ite_eq_right dueNow, noMore, Std.bind_ok, found, Std.bind_ok, neighbours_len_eq, Std.bind_ok,
      ite_eq_right available]
    rw [exactHeader]

theorem request_spacing_append (l : List Nat) (t : Nat)
    (hpre : _root_.Link.Arp.RequestSpacing l) (h : ∀ x ∈ l, x + 1000 ≤ t) :
    _root_.Link.Arp.RequestSpacing (l ++ [t]) := by
  unfold _root_.Link.Arp.RequestSpacing at hpre ⊢
  rw [List.pairwise_append]
  refine ⟨hpre, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  simp only [List.mem_singleton] at hy
  subst hy
  exact h x hx

/-! ## Part 6: ARP request emission, `learn`, and `arp` reception -/

theorem bytes4_ne_broadcast {a : U32} (h : a ≠ core.num.U32.MAX) :
    bytes4 a ≠ [255, 255, 255, 255] := by
  intro heq
  apply h
  apply bytes4_inj
  rw [heq]
  decide

theorem bytes4_not_multicast {a : U32} (h : a.val / 2 ^ 28 ≠ 14) :
    ¬ ∃ x y z w : UInt8, bytes4 a = [x, y, z, w] ∧ x.toNat / 16 = 14 := by
  rintro ⟨x, y, z, w, heq, h14⟩
  have h0 : (bytes4 a)[0]? = some x := by rw [heq]; rfl
  have hval : (bytes4 a)[0]? = some (_root_.Link.ofWire (Wire.byte (a.val / 256 ^ 3))) := by
    simp [bytes4, Wire.beBytes]
  rw [hval] at h0
  have hx : x = _root_.Link.ofWire (Wire.byte (a.val / 256 ^ 3)) := (Option.some.inj h0).symm
  have ha : a.val < 2 ^ 32 := by have := a.hBounds; simp [UScalarTy.numBits] at this; exact this
  have hdiv : a.val / 256 ^ 3 < 256 := by omega
  have hxnat : x.toNat = a.val / 256 ^ 3 := by
    rw [hx]
    change (Wire.byte (a.val / 256 ^ 3)).val = _
    rw [Wire.byte_val, Nat.mod_eq_of_lt hdiv]
  rw [hxnat] at h14
  apply h
  omega

theorem bytes4_from_be_bytes (b : Std.Array U8 4#usize) :
    bytes4 (core.num.U32.from_be_bytes b) = b.val.map _root_.Link.ofWire := by
  have hlen : b.val.length = 4 := b.property
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3 : U8, b.val = [b0, b1, b2, b3] := by
    cases h : b.val with
    | nil => simp [h] at hlen
    | cons x0 r0 => cases r0 with
      | nil => simp [h] at hlen
      | cons x1 r1 => cases r1 with
        | nil => simp [h] at hlen
        | cons x2 r2 => cases r2 with
          | nil => simp [h] at hlen
          | cons x3 r3 => cases r3 with
            | nil => exact ⟨x0, x1, x2, x3, rfl⟩
            | cons _ _ => simp [h] at hlen
  have hbe : (core.num.U32.from_be_bytes b).val =
      b0.val * 256 ^ 3 + b1.val * 256 ^ 2 + b2.val * 256 + b3.val := by
    have hstep : ∀ (w : Nat) (x : BitVec 8) (y : BitVec w),
        (BitVec.setWidth (8 + w) x ||| (BitVec.setWidth (8 + w) y <<< 8)).toNat =
        y.toNat * 256 + x.toNat := by
      intro w x y
      have hx : x.toNat < 2 ^ 8 := x.isLt
      have hy : y.toNat < 2 ^ w := y.isLt
      have h1 : (BitVec.setWidth (8 + w) x).toNat = x.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ 8 + w)))]
      have h2 : (BitVec.setWidth (8 + w) y <<< 8).toNat = y.toNat * 2 ^ 8 := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : w ≤ 8 + w))),
          Nat.shiftLeft_eq]
        have hlt : y.toNat * 2 ^ 8 < 2 ^ (8 + w) := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ 8)]; exact Nat.mul_lt_mul_of_pos_right hy (by decide)
        rw [Nat.mod_eq_of_lt hlt]
      rw [BitVec.toNat_or, h1, h2, Nat.or_comm, nat_mul_pow_or_add 8 y.toNat x.toNat hx]; rfl
    have hbv : (core.num.U32.from_be_bytes b).bv =
        (BitVec.fromBEBytes (b.val.map U8.bv)).cast (by simp) := rfl
    have hval := congrArg BitVec.toNat hbv
    change (core.num.U32.from_be_bytes b).val = (BitVec.fromBEBytes (b.val.map U8.bv)).toNat at hval
    rw [hval, hb]
    simp only [BitVec.fromBEBytes, BitVec.toNat_cast, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have hle4 : (BitVec.fromLEBytes [b3.bv, b2.bv, b1.bv, b0.bv]).toNat =
        b0.bv.toNat * 256 ^ 3 + b1.bv.toNat * 256 ^ 2 + b2.bv.toNat * 256 + b3.bv.toNat := by
      have h0 : (BitVec.fromLEBytes ([] : List (BitVec 8))).toNat = 0 := rfl
      have h1 : (BitVec.fromLEBytes [b0.bv]).toNat = b0.bv.toNat := by
        unfold BitVec.fromLEBytes
        have h := hstep 0 b0.bv (BitVec.fromLEBytes [])
        rw [h0] at h; exact h.trans (by omega)
      have h2 : (BitVec.fromLEBytes [b1.bv, b0.bv]).toNat = b0.bv.toNat * 256 + b1.bv.toNat := by
        unfold BitVec.fromLEBytes
        have h := hstep 8 b1.bv (BitVec.fromLEBytes [b0.bv])
        rw [h1] at h; exact h
      have h3 : (BitVec.fromLEBytes [b2.bv, b1.bv, b0.bv]).toNat =
          b0.bv.toNat * 256 ^ 2 + b1.bv.toNat * 256 + b2.bv.toNat := by
        unfold BitVec.fromLEBytes
        have h := hstep 16 b2.bv (BitVec.fromLEBytes [b1.bv, b0.bv])
        rw [h2] at h; exact h.trans (by omega)
      unfold BitVec.fromLEBytes
      have h := hstep 24 b3.bv (BitVec.fromLEBytes [b2.bv, b1.bv, b0.bv])
      rw [h3] at h; exact h.trans (by omega)
    exact hle4
  have hbn : Wire.beNat [b0, b1, b2, b3] = (core.num.U32.from_be_bytes b).val := by
    simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, hbe]
    omega
  unfold bytes4
  rw [hb, ← hbn]
  have hbb := Wire.beBytes_beNat [b0, b1, b2, b3]
  simp only [List.length_cons, List.length_nil] at hbb
  rw [hbb]

theorem write_request_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize) (hwanted : fictionet_layer_link.Link.wanted Mem s s.now = ok idx)
    (hidx_lt : idx.val < 8) (out : Slice U8) (hout_len : out.val.length = 60) :
    ∃ s' out' es q',
      fictionet_layer_link.Link.write_request Mem s out = ok (s', out') ∧
      out'.val.length = 60 ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [.frame (out'.val.map _root_.Link.ofWire)] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧ s'.nd = s.nd ∧ s'.now = s.now ∧
      (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val → q'.nd = q.nd) ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).down e ≠ [] →
        ∀ t a opts ip icmp r w, e ≠ .dadNs t a opts ip icmp r w) := by
  obtain ⟨idx', hidx', -, hok, -⟩ := wanted_spec s s.now
  rw [hwanted, ok.injEq] at hidx'; subst hidx'
  obtain ⟨hpos, n, hn_get, hku, hwy, htries, hspaced⟩ := hok hidx_lt
  unfold fictionet_layer_link.Link.write_request
  rw [hwanted, Std.bind_ok, neighbours_len_eq, Std.bind_ok]
  have hne8 : idx ≠ 8#usize := fun e => by rw [e] at hidx_lt; simp at hidx_lt
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne8)]
  simp only [mem_nb_ref, mem_nb_mut, mem_addrs_ref, array_as_ref_eq, array_as_mut_eq, Std.bind_ok]
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
  have hn0_eq : n0 = n := by
    simp only [Array.val_to_slice] at hn0v
    rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hidx_lt)] at hn_get
    exact hn0v.trans (Option.some.inj hn_get)
  subst n
  obtain ⟨⟨n1, back_nb⟩, hidx_mut, hn1v, hback_nb⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
  have hn1_eq : n1 = n0 := by
    simp only [Array.val_to_slice] at hn1v hn0v
    exact hn1v.trans hn0v.symm
  rw [hn1_eq] at hidx_mut
  obtain ⟨sender, hsender, hsenderv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.addresses.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice, addrs_len_4]))
  obtain ⟨sent, countRun, countValue⟩ := LinkStationSend.ok_of_spec
    (U8.add_spec (x := n0.sent) (y := 1#u8) (by scalar_tac))
  let n_new : Neighbour := { n0 with sent, asked := .At s.now }
  let s1_nb := arrayMutBack s.neighbours (back_nb n_new)
  let s1 : ArrayLink := { s with neighbours := s1_nb }
  let arpOut : ArpOut := { operation := 1#u16, target_link := Std.Array.repeat 6#usize 0#u8, target := n0.address, sender := sender }
  obtain ⟨out', hwa, hout'_len, hwa_bytes⟩ := write_arp_spec s1 arpOut out hout_len
  obtain ⟨due1, hdue1, -, hdue1_pos⟩ := next_arp_spec s1
  let s' : ArrayLink := { s1 with arp_due := due1 }
  have hrun : (do
    let n' ← s.neighbours.to_slice.index_usize idx
    let (s1', as_mut_back) := (s.neighbours.to_slice, arrayMutBack s.neighbours)
    let (n1', index_mut_back) ← s1'.index_mut_usize idx
    let sent ← n1'.sent + 1#u8
    let a := Std.Array.repeat 6#usize 0#u8
    let i1 ← s.addresses.to_slice.index_usize 0#usize
    let t := as_mut_back (index_mut_back { n1' with sent, asked := .At s.now })
    let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
      { operation := 1#u16, target_link := a, target := n'.address, sender := i1 } out
    let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
    ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out') := by
    rw [hn0, Std.bind_ok]
    change (do
      let (n1', index_mut_back) ← s.neighbours.to_slice.index_mut_usize idx
      let sent ← n1'.sent + 1#u8
      let a := Std.Array.repeat 6#usize 0#u8
      let i1 ← s.addresses.to_slice.index_usize 0#usize
      let t := arrayMutBack s.neighbours (index_mut_back { n1' with sent, asked := .At s.now })
      let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
        { operation := 1#u16, target_link := a, target := n0.address, sender := i1 } out
      let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
      ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out')
    rw [hidx_mut, Std.bind_ok]
    change (do
      let counted ← n0.sent + 1#u8
      let a := Std.Array.repeat 6#usize 0#u8
      let i1 ← s.addresses.to_slice.index_usize 0#usize
      let t := arrayMutBack s.neighbours (back_nb { n0 with sent := counted, asked := .At s.now })
      let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
        { operation := 1#u16, target_link := a, target := n0.address, sender := i1 } out
      let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
      ok ({ s with neighbours := t, arp_due := i2 }, out1)) = _
    simp only [countRun, Bind.bind, Std.bind_ok]
    change (do
      let a := Std.Array.repeat 6#usize 0#u8
      let i1 ← s.addresses.to_slice.index_usize 0#usize
      let t := arrayMutBack s.neighbours (back_nb n_new)
      let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
        { operation := 1#u16, target_link := a, target := n0.address, sender := i1 } out
      let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
      ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out')
    rw [hsender, Std.bind_ok]
    change (do
      let out1 ← fictionet_layer_link.Link.write_arp Mem s1 arpOut out
      let i2 ← fictionet_layer_link.Link.next_arp Mem s1
      ok ({ s1 with arp_due := i2 }, out1)) = ok (s', out')
    rw [hwa, Std.bind_ok, hdue1, Std.bind_ok]
  -- Flush expired ARP table entries first, then the target's pair the cache
  -- did not keep (the hold-back is over)
  have hnb8' : s.neighbours.val.length = 8 := nb_len_8 s
  have hnot_cached : ∀ m ∈ s.neighbours.val, m.kept = .Resolved → s.now.val < m.until.val →
      m.address ≠ n0.address := by
    intro m hm hmk _ haddr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj8 : j < 8 := by rw [hnb8'] at hj; exact hj
    by_cases hji : j = idx.val
    · subst hji
      have hmj : s.neighbours.val[idx.val] = n0 := by
        rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
      rw [hmj, hku] at hmk; cases hmk
    · exact inv.nb_nodup j idx.val hj8 hidx_lt hji _ _ (List.getElem?_eq_getElem hj) hn_get
        (by rw [hmk]; decide) (by rw [hku]; decide) haddr
  obtain ⟨es0, q0, hruns0, hsil0, hclk0, inv0, hfresh0, ndFlush⟩ := inv.flush_expired_with_nd
  have hover : ∀ u, q0.arp.heldBack = some u → u + s.keep_ms.val ≤ s.now.val := by
    -- Not proved, and false as typed. The native batch (2b1eef25ed) removed the ARP
    -- hold-back: a peer's place gives way at once and this host's request for the address
    -- it held goes as soon as its one-second spacing allows. The station spec
    -- (RfcFormLinkStation: `Station.Step` `.forget` needs `HoldBackOver`, and `.request`
    -- needs RFC 826's table without the target) still refuses that request until one
    -- timeout after the hold-back started. Run: in `layers/link/tests/link.rs`, eight peers
    -- learned at 10..17, a ninth at 20 takes the place of the first (YOU), and
    -- `want(30, hop(YOU))` sends a broadcast request for YOU at 30 (one request, broadcast),
    -- while RFC 826's table holds YOU's pair (added at 10) until 60010 and no hold-back
    -- started at 10 or later is over before 60010.
    sorry
  obtain ⟨esU, q1, hrunsU, hsilU, hclkU, -, ndForget, inv1, hfresh1, hnone⟩ :=
    inv0.forget_unkept n0.address hover hnot_cached hfresh0
  let es1 := es0 ++ esU
  have hruns1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 :=
    runs_append hruns0 hrunsU
  have hclk1 : q1.arp.clock = q.arp.clock := by rw [hclkU, hclk0]
  have hsil1 : ∀ e ∈ es1,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some q.arp.clock) := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hsil0 e h; exact ⟨h1, h2, h3, h4, Or.inr h5⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hsilU e h; exact ⟨h1, h2, h3, h4, Or.inl h5⟩
  have hq1_clk : q1.arp.clock = s.now.val := by rw [hclk1, inv.clock_eq]
  -- Build the RFC ARP request packet & Eth request
  let pkt : _root_.Link.Arp.Packet :=
    ⟨1, 0x0800, 1, s.address.val.map _root_.Link.ofWire,
      bytes4 sender, (Std.Array.repeat 6#usize 0#u8).val.map _root_.Link.ofWire, bytes4 n0.address⟩
  let r : _root_.Link.Eth.Request :=
    ⟨macOf BROADCAST, macOf s.address, none, .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes pkt)⟩
  have hbc : macOf BROADCAST = _root_.Link.Eth.broadcast := by decide +kernel
  have hsender_mem : sender ∈ s.addresses.val.take s.addresses_len.val := by
    have hget0 : (s.addresses.val.take s.addresses_len.val)[0]? = some sender := by
      rw [List.getElem?_take_of_lt hpos, List.getElem?_eq_getElem (by rw [addrs_len_4]; decide)]
      simp only [Array.val_to_slice] at hsenderv
      rw [hsenderv]; rfl
    exact List.mem_of_getElem? hget0
  have hsender_q1 : (0x0800, bytes4 sender) ∈ q1.addrs4 := (ours_iff_mem_addrs4 inv1 sender).mpr hsender_mem
  have hn0_mem : n0 ∈ s.neighbours.val := List.mem_of_getElem? hn_get
  have huni := inv1.nb_want_unicast n0 hn0_mem hku hwy
  have hnot_in_tbl : ¬ ∃ e ∈ q1.arp.tbl, e.pro = _root_.Link.Eth.etherTypeIPv4 ∧ e.spa = bytes4 n0.address := by
    rintro ⟨e, he, -, hspa⟩
    obtain ⟨ea, hea_mem, rfl⟩ := List.mem_map.mp he
    exact hnone ea hea_mem hspa
  have hwf_pkt : _root_.Link.Arp.WellFormed pkt := by
    refine ⟨?_, ?_, ?_, ?_, by simp [pkt], by simp [pkt], by simp [pkt]⟩
    · simp [pkt, s.address.property, (Std.Array.repeat 6#usize 0#u8).property]
    · simp [pkt, bytes4_length]
    · simp [pkt, s.address.property]
    · simp [pkt, bytes4_length]
  have heth_req : _root_.Link.Arp.EthRequestEncodes (q1.station c).st q1.arp.tbl
      _root_.Link.Eth.etherTypeIPv4 (bytes4 n0.address) pkt r (out'.val.map _root_.Link.ofWire) := by
    have hst_hw : (q1.station c).st.hw = s.address.val.map _root_.Link.ofWire := inv1.station_hw
    refine ⟨inv1.station_hrd, ⟨hnot_in_tbl, ?_, hwf_pkt⟩, ?_, ?_⟩
    · refine ⟨bytes4 sender, ?_, by simp [bytes4_length], inv1.station_hrd.symm, rfl, rfl,
        hst_hw.symm, rfl, ?_, rfl⟩
      · simpa [_root_.Link.Calls.State.station, _root_.Link.Eth.etherTypeIPv4] using hsender_q1
      · simp [pkt, hst_hw, s.address.property, (Std.Array.repeat 6#usize 0#u8).property]
    · refine ⟨by rw [macOf_toList, hst_hw], rfl, hbc, rfl⟩
    · have hsrc_ind : _root_.Link.Eth.isGroup (macOf s.address) = false := by
        rw [← inv1.station_mac]; exact c.station.recog.station_individual
      have hlen28 : (_root_.Link.Arp.bytes pkt).length = 28 := by
        simp [_root_.Link.Arp.bytes, pkt, s.address.property, (Std.Array.repeat 6#usize 0#u8).property, bytes4_length, _root_.Link.u16]
      have hbytes' : out'.val.map _root_.Link.ofWire =
          _root_.Link.Eth.header r ++ _root_.Link.Arp.bytes pkt ++ List.replicate 18 0 := by
        simpa [r, pkt, arpOut, s1] using hwa_bytes
      rw [hbytes']
      exact eth_encodes_arp_frame (macOf BROADCAST) (macOf s.address) hsrc_ind pkt hwf_pkt hlen28
  have hsp_app : _root_.Link.Arp.RequestSpacing
      (((q1.arp.asked.filter (·.1 = bytes4 n0.address)).map (·.2)) ++ [s.now.val]) := by
    apply request_spacing_append _ _ (inv1.asked_spacing (bytes4 n0.address))
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp_mem, hp_eq⟩ := List.mem_filter.mp hp
    have hp1 : p.1 = bytes4 n0.address := of_decide_eq_true hp_eq
    rcases inv1.asked_bound p hp_mem with ⟨m, hm_mem, hmk, hm_addr, a, hma, hpa⟩ | h1000
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      have haddr_eq : s.neighbours.val[j].address = n0.address := bytes4_inj (hm_addr.trans hp1)
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n0 := by
          rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
        rw [hmj] at hma
        rw [hma] at hspaced; omega
      · exfalso
        exact inv1.nb_nodup j idx.val hj8 hidx_lt hji _ _ (List.getElem?_eq_getElem hj) hn_get
          hmk (by rw [hku]; decide) haddr_eq
    · exact h1000
  let ev_req : _root_.Link.Calls.Ev :=
    .station (.request s.now.val (bytes4 n0.address) pkt r (out'.val.map _root_.Link.ofWire))
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q1 with
      arp := { q1.arp with asked := q1.arp.asked ++ [(bytes4 n0.address, s.now.val)], clock := s.now.val }
      nd := { q1.nd with missedDeadline := m } }
  have hstep_req : _root_.Link.Calls.Step c q1 ev_req q' := by
    refine ⟨q'.arp, m, ⟨by rw [hq1_clk], bytes4_ne_broadcast huni.1, bytes4_not_multicast huni.2,
      Or.inl heth_req, hsp_app, rfl⟩, hm, rfl, (fun _ _ _ h => by cases h), Or.inr inv1.bareIp_false⟩
  have hs1_nb_val : s'.neighbours.val = s.neighbours.val.set idx.val n_new := by
    change (arrayMutBack s.neighbours (back_nb n_new)).val = _
    have hbn : (back_nb n_new).val = s.neighbours.val.set idx.val n_new := by
      rw [hback_nb, slice_set_val, Array.val_to_slice]
    rw [arrayMutBack_val s.neighbours (back_nb n_new) (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
  have pending := inv1.nb_arp_waiting n0 hn0_mem hku
  let since (target : _root_.Link.Bytes) :=
    ((q1.failed4.find? fun entry => entry.1 == target).map Prod.snd).getD 0
  let attempts (target : _root_.Link.Bytes) :=
    (q1.arp.asked.filter fun entry => decide (entry.1 = target ∧ since target ≤ entry.2)).map Prod.snd
  have sinceElapsed : since (bytes4 n0.address) ≤ s.now.val := by
    dsimp only [since]
    cases recorded : q1.failed4.find? (fun entry => entry.1 == bytes4 n0.address) with
    | none => exact Nat.zero_le _
    | some pair =>
      have same : pair.1 = bytes4 n0.address :=
        beq_iff_eq.mp (List.find?_some (p := fun entry : _root_.Link.Bytes × Nat => entry.1 == bytes4 n0.address) recorded)
      have member := List.mem_of_find?_eq_some recorded
      have found : (bytes4 n0.address, pair.2) ∈ q1.failed4 := by rwa [← same]
      exact pending.1 pair.2 found
  have attemptLog (target : _root_.Link.Bytes) :
      ((q'.arp.asked.filter fun entry => decide (entry.1 = target ∧ since target ≤ entry.2)).map Prod.snd) =
        if bytes4 n0.address = target then attempts target ++ [s.now.val] else attempts target := by
    by_cases same : bytes4 n0.address = target
    · subst target
      simp [q', attempts, List.filter_append, sinceElapsed]
    · simp [q', attempts, List.filter_append, same]
  have counted : n_new.sent.val = n0.sent.val + 1 := by
    simpa [n_new] using countValue
  have updatedHistory : ArpFailureAttemptHistory q' n_new := by
    refine ⟨s.now, rfl, ?_, ?_, pending.1⟩
    · change ((q'.arp.asked.filter fun entry => decide (entry.1 = bytes4 n0.address ∧
        since (bytes4 n0.address) ≤ entry.2)).map Prod.snd).getLast? = some s.now.val
      rw [attemptLog, ite_eq_left rfl]
      simp
    · change n_new.sent.val ≤ ((q'.arp.asked.filter fun entry => decide (entry.1 = bytes4 n0.address ∧
        since (bytes4 n0.address) ≤ entry.2)).map Prod.snd).length
      rw [attemptLog, ite_eq_left rfl, List.length_append, counted]
      by_cases positive : 0 < n0.sent.val
      · obtain ⟨_, _, _, available, _⟩ := (inv1.nb_arp_attempts n0 hn0_mem hku).2 positive |>.2
        exact Nat.add_le_add_right available 1
      · simp only [List.length_singleton]
        omega
  have updateOther (row : Neighbour) (different : bytes4 n0.address ≠ bytes4 row.address)
      (history : ArpFailureAttemptHistory q1 row) : ArpFailureAttemptHistory q' row := by
    obtain ⟨t, asked, last, enough, previous⟩ := history
    refine ⟨t, asked, ?_, ?_, previous⟩
    · change ((q'.arp.asked.filter fun entry => decide (entry.1 = bytes4 row.address ∧
        since (bytes4 row.address) ≤ entry.2)).map Prod.snd).getLast? = some t.val
      rw [attemptLog, ite_eq_right different]
      exact last
    · change row.sent.val ≤ ((q'.arp.asked.filter fun entry => decide (entry.1 = bytes4 row.address ∧
        since (bytes4 row.address) ≤ entry.2)).map Prod.snd).length
      rw [attemptLog, ite_eq_right different]
      exact enough
  have hinv' : StateInv c s' q' :=
    { inv1 with
      clock_eq := rfl
      beyond_used := fun i hi row hrow => by
        change s.neighbours_used.val ≤ i at hi
        change s'.neighbours.val[i]? = some row at hrow
        rw [hs1_nb_val] at hrow
        by_cases hii : i = idx.val
        · subst hii
          have hempty := (inv1.beyond_used idx.val hi n0 hn_get).1
          rw [hku] at hempty; cases hempty
        · rw [List.getElem?_set_ne (Ne.symm hii)] at hrow
          exact inv1.beyond_used i hi row hrow
      hint_agrees := fun hu => by
        obtain ⟨m, hm, hres, rest⟩ := inv1.hint_agrees hu
        simp only [Array.val_to_slice] at hm ⊢
        have hne : s.neighbour_hint.at.val ≠ idx.val := by
          intro h
          rw [h, hn_get, Option.some.injEq] at hm
          subst hm
          rw [hku] at hres; cases hres
        refine ⟨m, ?_, hres, rest⟩
        change (s'.neighbours.val)[s.neighbour_hint.at.val]? = some m
        rw [hs1_nb_val, List.getElem?_set_ne (Ne.symm hne)]
        exact hm
      owed_nd_rel := by
        obtain ⟨d, lv, h1, h2, h3⟩ := inv1.owed_nd_rel
        refine ⟨d, lv, h1, fun x hx => ?_,
          h3.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q', hq1_clk] using h⟩
        rcases h2 x hx with hmd | hrest
        · exact Or.inl (hm.mpr (Or.inl hmd))
        · exact Or.inr hrest
      nb_arp_unresolved_wanted := fun row member unresolved => by
        rw [hs1_nb_val] at member
        rcases List.mem_or_eq_of_mem_set member with old | rfl
        · exact inv1.nb_arp_unresolved_wanted row old unresolved
        · exact hwy
      nb_arp_attempts := fun row member unresolved => by
        rw [hs1_nb_val] at member
        obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
        by_cases same : j = idx.val
        · subst j
          rw [List.getElem_set_self]
          exact ⟨by omega, fun _ => ⟨hwy, updatedHistory⟩⟩
        · rw [List.getElem_set_ne (Ne.symm same)] at unresolved ⊢
          have inside' : j < s.neighbours.val.length := by rwa [List.length_set] at inside
          let old := s.neighbours.val[j]
          have prior := inv1.nb_arp_attempts old (List.getElem_mem inside') unresolved
          refine ⟨prior.1, fun positive => ?_⟩
          obtain ⟨wanted, history⟩ := prior.2 positive
          have jWithin : j < 8 := by rwa [hnb8] at inside'
          have other := inv1.nb_nodup j idx.val jWithin hidx_lt same old n0
            (List.getElem?_eq_getElem inside') hn_get (by rw [unresolved]; decide) (by rw [hku]; decide)
          exact ⟨wanted, updateOther old (fun equal => other (bytes4_inj equal).symm) history⟩
      nb_arp_waiting := fun row member unresolved => by
        rw [hs1_nb_val] at member
        rcases List.mem_or_eq_of_mem_set member with old | rfl
        · exact inv1.nb_arp_waiting row old unresolved
        · exact ⟨pending.1, fun _ entry found same => False.elim (hnone entry found same)⟩
      nb_arp_cooldown := by
        intro address expiry live
        rw [hs1_nb_val]
        refine inv1.arp_cooldown_set idx.val n_new (fun row read empty => ?_) (fun empty => ?_)
          address expiry live
        · rw [hn_get] at read
          obtain rfl := Option.some.inj read
          rw [hku] at empty
          cases empty
        · change n0.kept = .Empty at empty
          rw [hku] at empty
          cases empty
      nb_nodup := fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
        rw [hs1_nb_val] at hm1 hm2
        have hget1 : ∀ k (hk : k < 8) (m : Neighbour), (s.neighbours.val.set idx.val n_new)[k]? = some m →
            ∃ m0, s.neighbours.val[k]? = some m0 ∧ m.kept = m0.kept ∧ m.address = m0.address := by
          intro k hk m hm
          by_cases hki : k = idx.val
          · subst hki
            rw [List.getElem?_set_self (by rw [hnb8]; exact hk)] at hm
            cases hm; exact ⟨n0, hn_get, rfl, rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hm
            exact ⟨m, hm, rfl, rfl⟩
        obtain ⟨m1', hm1', hk1, ha1⟩ := hget1 i hi m1 hm1
        obtain ⟨m2', hm2', hk2, ha2⟩ := hget1 j hj m2 hm2
        rw [ha1, ha2]
        exact inv1.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 ▸ hne1) (hk2 ▸ hne2)
      nb_resolved_in_table := fun m hm hmr hmu => by
        rw [hs1_nb_val] at hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        by_cases hji : j = idx.val
        · subst hji; rw [List.getElem_set_self] at hmr; simp [n_new, hku] at hmr
        · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
          have hj0 : j < s.neighbours.val.length := by rw [List.length_set] at hj; exact hj
          exact inv1.nb_resolved_in_table _ (List.getElem_mem hj0) hmr hmu
      table_in_nb := fun ea hea hlt => by
        rcases inv1.table_in_nb ea hea hlt with ⟨m, hm_mem, hmk, hmea, hle_m, hmu⟩ | hun
        · left
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
          have hji : j ≠ idx.val := by
            intro heq; subst heq
            have hmj : s.neighbours.val[idx.val] = n0 := by
              rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
            rw [hmj, hku] at hmk; cases hmk
          refine ⟨s.neighbours.val[j], ?_, hmk, hmea, hle_m, hmu⟩
          rw [hs1_nb_val]
          have hmem' : (s.neighbours.val.set idx.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈
              s.neighbours.val.set idx.val n_new := List.getElem_mem _
          rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
        · exact Or.inr hun
      asked_bound := fun p hp => by
        rcases List.mem_append.mp hp with hp_old | hp_new
        · rcases inv1.asked_bound p hp_old with ⟨m, hm_mem, hmk, hm_addr, a, hma, hpa⟩ | h1000
          · left
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
            by_cases hji : j = idx.val
            · subst hji
              have hmj : s.neighbours.val[idx.val] = n0 := by
                rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
              have hale := inv1.nb_asked_le _ hm_mem a hma
              refine ⟨n_new, ?_, by simp [n_new, hku], by dsimp [n_new]; rw [← hmj]; exact hm_addr, s.now, rfl, by omega⟩
              rw [hs1_nb_val]
              have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set]; exact hj) ∈
                  s.neighbours.val.set idx.val n_new := List.getElem_mem _
              rwa [List.getElem_set_self] at hmem'
            · refine ⟨s.neighbours.val[j], ?_, hmk, hm_addr, a, hma, hpa⟩
              rw [hs1_nb_val]
              have hmem' : (s.neighbours.val.set idx.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈
                  s.neighbours.val.set idx.val n_new := List.getElem_mem _
              rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
          · exact Or.inr h1000
        · simp only [List.mem_singleton] at hp_new; subst hp_new
          left
          refine ⟨n_new, ?_, by simp [n_new, hku], rfl, s.now, rfl, le_refl _⟩
          rw [hs1_nb_val]
          have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set, hnb8]; exact hidx_lt) ∈
              s.neighbours.val.set idx.val n_new := List.getElem_mem _
          rwa [List.getElem_set_self] at hmem'
      asked_spacing := fun target => by
        dsimp only [q']
        rw [List.filter_append, List.map_append]
        by_cases ht : target = bytes4 n0.address
        · subst ht; simpa using hsp_app
        · have hne : ¬ (bytes4 n0.address = target) := fun e => ht e.symm
          simpa [hne] using inv1.asked_spacing target
      nb_asked_le := fun m hm a hma => by
        rw [hs1_nb_val] at hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        by_cases hji : j = idx.val
        · subst hji; rw [List.getElem_set_self] at hma; cases hma; exact le_refl _
        · rw [List.getElem_set_ne (Ne.symm hji)] at hma
          exact inv1.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
      arp_due_bound := fun hp n member kept want =>
        ((hdue1_pos hp).1 n member kept want).trans (active_arpRetryAt_le s1 n)
      nb_want_unicast := fun m hm hmk hmw => by
        rw [hs1_nb_val] at hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        by_cases hji : j = idx.val
        · subst hji
          rw [List.getElem_set_self]
          exact huni
        · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
          exact inv1.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw }
  refine ⟨s', out', es1 ++ [ev_req], q', hrun, hout'_len, .snoc hruns1 hstep_req, ?_, ?_, ?_, ?_, ?_, hinv', rfl, rfl, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.2.1)]; rfl
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · rcases (hsil1 e h1).2.2.2.2 with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h, inv.clock_eq])
    · simp only [List.mem_singleton] at h2; subst h2; exact Or.inr rfl
  · intro missed overdue
    have sameNd : q1.nd = q.nd := ndForget.trans (ndFlush missed (by rwa [inv.clock_eq]))
    have clear : m = false := by
      cases value : m with
      | false => rfl
      | true =>
        exfalso
        rcases hm.mp value with old | late
        · rw [sameNd, missed] at old
          cases old
        · rw [sameNd] at late
          exact overdue late
    change { q1.nd with missedDeadline := m } = q.nd
    rw [sameNd, clear, ← missed]
  · intro event found produces t a opts ip icmp request wire same
    rcases List.mem_append.mp found with old | current
    · exact produces (hsil1 event old).2.2.2.1
    · have value := List.mem_singleton.mp current
      rw [value] at same
      simp [ev_req] at same

theorem arp_decode_spans (sl : Slice U8) (decoded : fictionet_proto_link.arp.Decoded)
    (hdec : fictionet_proto_link.arp.decode sl = ok (.Ok decoded)) :
    let pkt : _root_.Link.Arp.Packet :=
      { hrd := (core.num.U16.from_be_bytes decoded.header.hardware).val
        pro := (core.num.U16.from_be_bytes decoded.header.protocol).val
        op := (core.num.U16.from_be_bytes decoded.header.operation).val
        sha := ((sl.val.drop decoded.sender_hardware.start.val).take
          (decoded.sender_hardware.end.val - decoded.sender_hardware.start.val)).map _root_.Link.ofWire
        spa := ((sl.val.drop decoded.sender_protocol.start.val).take
          (decoded.sender_protocol.end.val - decoded.sender_protocol.start.val)).map _root_.Link.ofWire
        tha := ((sl.val.drop decoded.target_hardware.start.val).take
          (decoded.target_hardware.end.val - decoded.target_hardware.start.val)).map _root_.Link.ofWire
        tpa := ((sl.val.drop decoded.target_protocol.start.val).take
          (decoded.target_protocol.end.val - decoded.target_protocol.start.val)).map _root_.Link.ofWire }
    _root_.Link.Arp.decode (sl.val.map _root_.Link.ofWire) = .ok pkt ∧
    _root_.Link.Arp.WellFormed pkt ∧
    pkt.sha.length = decoded.header.hardware_len.val ∧
    pkt.spa.length = decoded.header.protocol_len.val ∧
    decoded.sender_hardware.start.val + decoded.header.hardware_len.val ≤ sl.val.length ∧
    decoded.sender_hardware.end.val - decoded.sender_hardware.start.val = decoded.header.hardware_len.val ∧
    decoded.sender_protocol.start.val + decoded.header.protocol_len.val ≤ sl.val.length ∧
    decoded.sender_protocol.end.val - decoded.sender_protocol.start.val = decoded.header.protocol_len.val ∧
    decoded.target_protocol.start.val + decoded.header.protocol_len.val ≤ sl.val.length ∧
    decoded.target_protocol.end.val - decoded.target_protocol.start.val = decoded.header.protocol_len.val := by
  intro pkt
  have hrf := LinkRfc.arp_decode_rfc sl
  obtain ⟨out, hout, heq⟩ := hrf
  rw [hdec, ok.injEq] at hout; subst hout
  have hok : _root_.Link.Arp.decode (sl.val.map _root_.Link.ofWire) = .ok pkt := heq.symm
  -- Also extract exact span positions from `LinkArpDecode.header_spec` and `decode_after_header`
  by_cases h8 : sl.val.length < 8
  · simp [_root_.Link.Arp.decode, h8] at hok
  · have hh : fictionet_proto_link.arp.header sl = ok (.Ok (LinkArpHeader.headerValue sl.val)) := by
      simpa [h8] using LinkArpDecode.header_spec sl
    let h := LinkArpHeader.headerValue sl.val
    let hw := UScalar.cast .Usize h.hardware_len
    let pr := UScalar.cast .Usize h.protocol_len
    have hhw : h.hardware_len.val ≤ 255 := by scalar_tac
    have hpr : h.protocol_len.val ≤ 255 := by scalar_tac
    have hm : 1028 ≤ Usize.max := by scalar_tac
    obtain ⟨sp, hsp, hspv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := 8#usize) (y := hw) (by scalar_tac))
    obtain ⟨th, hth, hthv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := sp) (y := pr) (by scalar_tac))
    obtain ⟨tp, htp, htpv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := th) (y := hw) (by scalar_tac))
    obtain ⟨fin, hfin, hfinv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := tp) (y := pr) (by scalar_tac))
    have hdec2 := hdec
    unfold fictionet_proto_link.arp.decode at hdec2
    simp only [hh, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift] at hdec2
    change (do
      let sp' ← 8#usize + hw
      let th' ← sp' + pr
      let tp' ← th' + hw
      let fin' ← tp' + pr
      if sl.len < fin' then ok (core.result.Result.Err fictionet_proto_link.arp.Error.Truncated)
      else ok (core.result.Result.Ok ⟨h, ⟨8#usize, sp'⟩, ⟨sp', th'⟩, ⟨th', tp'⟩, ⟨tp', fin'⟩⟩)) = ok (core.result.Result.Ok decoded) at hdec2
    rw [hsp, Std.bind_ok, hth, Std.bind_ok, htp, Std.bind_ok, hfin, Std.bind_ok] at hdec2
    have hge : ¬ (sl.len < fin) := by
      intro hc; rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ok.injEq] at hdec2; cases hdec2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq, core.result.Result.Ok.injEq] at hdec2
    subst hdec2
    have hhwv : hw.val = h.hardware_len.val := by scalar_tac
    have hprv : pr.val = h.protocol_len.val := by scalar_tac
    have h8v : (8#usize).val = 8 := rfl
    have hsl_ge : fin.val ≤ sl.val.length := by
      have h1 : ¬ (sl.len.val < fin.val) := fun hc => hge (by scalar_tac)
      have h2 : sl.len.val = sl.val.length := rfl
      omega
    have hwf : _root_.Link.Arp.WellFormed pkt := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [pkt]; omega
      · simp [pkt]; omega
      · simp [pkt]; omega
      · simp [pkt]; omega
      · have := (core.num.U16.from_be_bytes h.hardware).hBounds; simp [pkt, UScalarTy.numBits] at *; exact this
      · have := (core.num.U16.from_be_bytes h.protocol).hBounds; simp [pkt, UScalarTy.numBits] at *; exact this
      · have := (core.num.U16.from_be_bytes h.operation).hBounds; simp [pkt, UScalarTy.numBits] at *; exact this
    refine ⟨hok, hwf, ?_, ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · simp [pkt]; omega
    · simp [pkt]; omega

theorem stamp_false (p : _root_.Link.Arp.Packet) (t : Nat) (old : List (_root_.Link.Arp.Entry × Nat)) :
    _root_.Link.Station.stamp False p t old (old.map (·.1)) = old := by
  unfold _root_.Link.Station.stamp
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_mapIdx, List.getElem_map, false_and, ↓reduceIte, List.getElem?_eq_getElem h2,
      Option.map_some, Option.getD_some]

/-- What the events of an ARP reception show at the sides: the flushes
before it, the reception itself, and the hold-back after it. -/
theorem arp_runs_sides {c : _root_.Link.Calls.Config} {es1 es2 : List _root_.Link.Calls.Ev}
    {ev : _root_.Link.Calls.Ev} {now : Nat} {b : _root_.Link.Bytes}
    (h1 : ∀ e ∈ es1,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      (_root_.Link.Calls.rfc c).time e = some now)
    (h2 : ∀ e ∈ es2,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      (_root_.Link.Calls.rfc c).time e = none)
    (hb : (_root_.Link.Calls.rfc c).below ev = [.frame b]) (ha : (_root_.Link.Calls.rfc c).above ev = [])
    (hu : (_root_.Link.Calls.rfc c).up ev = []) (hd : (_root_.Link.Calls.rfc c).down ev = [])
    (ht : (_root_.Link.Calls.rfc c).time ev = some now) :
    ((es1 ++ [ev] ++ es2).flatMap (_root_.Link.Calls.rfc c).below) = [.frame b] ∧
      ((es1 ++ [ev] ++ es2).flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      ((es1 ++ [ev] ++ es2).flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
      ((es1 ++ [ev] ++ es2).flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
      (∀ e ∈ es1 ++ [ev] ++ es2,
        (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (h1 e he).1),
      List.flatMap_eq_nil_iff.mpr (fun e he => (h2 e he).1)]
    simp [hb]
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (h1 e he).2.1),
      List.flatMap_eq_nil_iff.mpr (fun e he => (h2 e he).2.1)]
    simp [ha]
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (h1 e he).2.2.1),
      List.flatMap_eq_nil_iff.mpr (fun e he => (h2 e he).2.2.1)]
    simp [hu]
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (h1 e he).2.2.2.1),
      List.flatMap_eq_nil_iff.mpr (fun e he => (h2 e he).2.2.2.1)]
    simp [hd]
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (h | rfl) | h
    · exact Or.inr (h1 e h).2.2.2.2
    · exact Or.inr ht
    · exact Or.inl (h2 e h).2.2.2.2

theorem arp_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8)
    (hrec : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.tag = none)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire))
    (howed_lt : s.owed_len.val < 8) :
    ∃ s' es q',
      fictionet_layer_link.Link.arp Mem s s.now p = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame b] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' := by
  -- Not proved, and false as typed against the station spec (RfcFormLinkStation,
  -- rfc/link HostRules `Arp.receive`) in two branches the native batch added:
  -- (1) 14fb1e8186: an ARP packet whose sender hardware address is a group, all zero or this
  --     link's own is neither learned nor answered, while `Station.Step .arp` merges the pair
  --     and owes the reply (`within_a_second_...` and
  --     `an_arp_sender_with_no_individual_or_with_our_address_is_not_learned` in
  --     layers/link/tests/link.rs: no reply to a request from a broadcast sender);
  -- (2) 14fb1e8186: a held pair's link address is not replaced within LOCK_MS of its last
  --     update, while RFC 826's merge takes the new address (HostRules says Linux's locktime
  --     is outside the algorithm), so `nb_resolved_in_table` fails
  --     (`within_a_second_a_learned_link_address_is_not_replaced`).
  -- The other branches (learn through `LinkArpLearn`, a peer's place given way under the
  -- bounded-memory `holdBack`) are not yet re-proved against the native batch; the proof
  -- this statement had before the batch is at d12da9b2dc.
  sorry

theorem arp_frame_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8)
    (hrec : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.tag = none)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire)) :
    (s.owed_len.val = 8 ∧ fictionet_layer_link.Link.arp_frame Mem s p =
      (do
        let s_t ← if s.now ≥ s.due then fictionet_layer_link.discovery.Link.timers Mem s s.now else ok s
        let s_p ← fictionet_layer_link.discovery.Link.prune_owed Mem s_t s.now
        if s_p.owed_len = 8#usize then ok s_p else fictionet_layer_link.Link.arp Mem s_p s.now p)) ∨
    (s.owed_len.val < 8 ∧ ∃ s' es q',
      fictionet_layer_link.Link.arp_frame Mem s p = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame b] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q') := by
  unfold fictionet_layer_link.Link.arp_frame
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : ∀ x : ArrayLink, x.owed.to_slice.len = 8#usize := fun x => by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  simp only [hlen8]
  by_cases hfull : s.owed_len = 8#usize
  · left
    refine ⟨by rw [hfull]; rfl, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfull), Std.bind_assoc]
  · right
    have hlt8 : s.owed_len.val < 8 := by
      have hle := inv.owed_len_le
      have hne : s.owed_len.val ≠ 8 := fun e => hfull (UScalar.eq_of_val_eq e)
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hfull), Std.bind_ok,
      ite_eq_right_of_eq_false _ _ (eq_false hfull)]
    exact ⟨hlt8, arp_spec inv b f p hrec hrecog htag hpay hlt8⟩

/-! ## Part 7: IPv4 `resolve4`, `header`, and `wrap` -/

theorem resolve4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U32) :
    ∃ s', fictionet_layer_link.Link.resolve4 Mem s s.now addr = ok s' ∧
      s' = { s with
        neighbours := s'.neighbours
        neighbours_used := s'.neighbours_used
        neighbour_hint := s'.neighbour_hint
        arp_due := s'.arp_due } ∧
      StateInv c s' q ∧
      (s.addresses_len.val > 0 →
        fictionet_layer_link.Link.arp_group4 Mem s addr = ok false →
        fictionet_layer_link.Link.failed4 Mem s s.now addr = ok false →
        (∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) →
        0 < s'.owed_up_len.val ∨
        (s'.arp_due.val < U64.max ∧
          ((∃ n ∈ s'.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
            ((∀ m ∈ s'.neighbours.val,
              ¬ (m.kept = .Empty ∧ m.until = 0#u64) ∧ ¬ ArpSlotReusable m s.now) ∧
              fictionet_layer_link.Link.free_place Mem s' s'.now = ok 8#usize ∧
              (s'.now.val < U64.max - 1 → s'.now.val < s'.arp_due.val))))) := by
  -- Not proved, and false as typed in one branch. Since 2b1eef25ed a lookup with no free
  -- place takes a peer's resolved place, or one of this host's own (`place_for`), so the
  -- cache drops a live pair RFC 826's table holds; with `q` unchanged, `StateInv`'s
  -- `table_in_nb` then needs `q.arp.heldBack` set, which nothing here can start (the
  -- station's `holdBack` needs a pair stamped at the clock, and `forget` needs the
  -- hold-back over). Run: `our_own_lookup_takes_our_least_recently_updated_place`
  -- (layers/link/tests/link.rs): eight places this host resolved, a lookup of the gateway at
  -- 5000 takes the least recently updated one (YOU's pair, added at 10, live until 60010).
  -- The statement dropped the `unheld_since` clauses the native removed; the other branches
  -- are not yet re-proved against the new `resolve4` (the proof before the batch is at
  -- d12da9b2dc).
  sorry

theorem destination_v4_none_group_spec (s : ArrayLink) (a : Std.Array U8 4#usize)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hnone : fictionet_layer_link.Link.destination Mem s (.V4 a) = ok none) :
    a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] ∧
    _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 ∧
    fictionet_layer_link.Link.arp_group4 Mem s (core.num.U32.from_be_bytes a) = ok false ∧
    (∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) := by
  have ha4 : a.val.length = 4 := a.property
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3 : U8, a.val = [b0, b1, b2, b3] := by
    match h : a.val, ha4 with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  -- Unfold `destination` on `V4 a`
  have hdest_eq : ∃ b_bc b_mc : Bool,
      (b_bc = true ↔ b0 = 255#u8 ∧ b1 = 255#u8 ∧ b2 = 255#u8 ∧ b3 = 255#u8) ∧
      (b_mc = true ↔ b0.val / 16 = 14) ∧
      fictionet_layer_link.Link.destination Mem s (.V4 a) =
        if b_bc then ok (some BROADCAST)
        else if b_mc then ok (some (Std.Array.make 6#usize [1#u8, 0#u8, 94#u8, b1 &&& 127#u8, b2, b3]))
        else (do
          let dst ← fictionet_layer_link.Link.lookup Mem s (core.num.U32.from_be_bytes a) s.now
          if core.option.Option.is_none dst then
            if b3 &&& 3#u8 = 3#u8 then
              let directed ← fictionet_layer_link.Link.broadcast4 Mem s (core.num.U32.from_be_bytes a)
              if directed then ok (some BROADCAST) else ok dst
            else ok dst
          else ok dst) := by
    unfold fictionet_layer_link.Link.destination
    have hidx0 : Std.Array.index_usize a 0#usize = ok b0 := by
      obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 0#usize (by scalar_tac))
      rw [hx]; congr 1; simpa [hb] using hxv
    have hidx1 : Std.Array.index_usize a 1#usize = ok b1 := by
      obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 1#usize (by scalar_tac))
      rw [hx]; congr 1; simpa [hb] using hxv
    have hidx2 : Std.Array.index_usize a 2#usize = ok b2 := by
      obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 2#usize (by scalar_tac))
      rw [hx]; congr 1; simpa [hb] using hxv
    have hidx3 : Std.Array.index_usize a 3#usize = ok b3 := by
      obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 3#usize (by scalar_tac))
      rw [hx]; congr 1; simpa [hb] using hxv
    have hsh4_sp : (b0 >>> 4#i32) ⦃ sh4 => sh4.val = b0.val / 16 ⦄ := by
      step as ⟨sh4, hsh4v⟩
      rw [hsh4v, Nat.shiftRight_eq_div_pow]
    obtain ⟨sh4, hsh4, hsh4_val⟩ := LinkStationSend.ok_of_spec hsh4_sp
    refine ⟨(((b0 = 255#u8) && (b1 = 255#u8)) && (b2 = 255#u8)) && (b3 = 255#u8),
      decide (sh4 = 14#u8), by simp, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      exact ⟨fun h => by rw [← hsh4_val, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hsh4_val, h]; rfl)⟩
    · simp only [hidx0, hidx1, hidx2, hidx3, Std.bind_ok]
      by_cases hbc : (((b0 = 255#u8) && (b1 = 255#u8)) && (b2 = 255#u8)) && (b3 = 255#u8)
      · simp [hbc]
      · simp only [hbc, Bool.false_eq_true, ↓reduceIte, hsh4, Std.bind_ok]
        by_cases hmc : sh4 = 14#u8
        · simp [hmc, hidx1, hidx2, hidx3, Std.bind_ok, lift]
        · simp [hmc, lift, Std.bind_ok]
  obtain ⟨b_bc, b_mc, hbc_iff, hmc_iff, hdest_f⟩ := hdest_eq
  rw [hdest_f] at hnone
  have hbc_f : b_bc = false := by
    cases hb' : b_bc
    · rfl
    · rw [hb'] at hnone; simp at hnone
  rw [hbc_f] at hnone; simp only [Bool.false_eq_true, ↓reduceIte] at hnone
  have hmc_f : b_mc = false := by
    cases hm' : b_mc
    · rfl
    · rw [hm'] at hnone; simp at hnone
  rw [hmc_f] at hnone; simp only [Bool.false_eq_true, ↓reduceIte] at hnone
  obtain ⟨dst, dstRead, -⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.lookup_spec Mem s s.neighbours.to_slice
      (by simp [mem_nb_ref, array_as_ref_eq]) (core.num.U32.from_be_bytes a) s.now)
  rw [dstRead, Std.bind_ok] at hnone
  cases dst with
  | some mac =>
    simp [core.option.Option.is_none] at hnone
  | none =>
  have notLimited : a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] := by
    intro heq
    have hb255 : b0 = 255#u8 ∧ b1 = 255#u8 ∧ b2 = 255#u8 ∧ b3 = 255#u8 := by
      rw [hb] at heq; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
      exact ⟨UScalar.eq_of_val_eq (congrArg UInt8.toNat heq.1),
        UScalar.eq_of_val_eq (congrArg UInt8.toNat heq.2.1),
        UScalar.eq_of_val_eq (congrArg UInt8.toNat heq.2.2.1),
        UScalar.eq_of_val_eq (congrArg UInt8.toNat heq.2.2.2)⟩
    have := hbc_iff.mpr hb255; rw [hbc_f] at this; cases this
  have notMulticast : _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 := by
    intro h14
    have h0 : b0.val / 16 = 14 := by
      simp only [hb, List.map_cons, _root_.Link.byteAt, List.getD_cons_zero] at h14
      exact h14
    have := hmc_iff.mpr h0; rw [hmc_f] at this; cases this
  refine ⟨notLimited, notMulticast, ?_, ?_⟩
  · let address := core.num.U32.from_be_bytes a
    have asBytes : bytes4 address = a.val.map _root_.Link.ofWire := bytes4_from_be_bytes a
    have bounded : address.val < 2 ^ 32 := by
      have bound := address.hBounds
      simpa [UScalarTy.numBits] using bound
    have high : _root_.Link.byteAt (bytes4 address) 0 / 16 = address.val / 2 ^ 28 := by
      simp [bytes4, Wire.beBytes, _root_.Link.byteAt, LinkStationSend.ofWire_toNat, Wire.byte_val,
        Nat.mod_eq_of_lt (by omega : address.val / 256 ^ 3 < 256)]
      omega
    have lowByte : b3.val = address.val % 256 := by
      have h := congrArg (fun xs : _root_.Link.Bytes => (_root_.Link.byteAt xs 3)) asBytes
      simp [bytes4, Wire.beBytes, _root_.Link.byteAt, LinkStationSend.ofWire_toNat,
        Wire.byte_val, hb] at h
      exact h.symm
    have low : (address &&& 3#u32) = 3#u32 → b3 &&& 3#u8 = 3#u8 := by
      intro mask
      have valMask := congrArg UScalar.val mask
      rw [UScalar.val_and, show (3#u32).val = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at valMask
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, lowByte]
      omega
    obtain ⟨group, read, groupOf⟩ := LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec Mem s address)
    change fictionet_layer_link.Link.arp_group4 Mem s address = ok false
    rw [read]
    cases group with
    | false => rfl
    | true =>
      rcases groupOf.mp rfl with multi | limited | ⟨mask, listed⟩
      · exact False.elim (notMulticast (by rw [← asBytes, high, multi]))
      · exact False.elim (notLimited (by rw [← asBytes, limited]; decide))
      · have test : b3 &&& 3#u8 = 3#u8 := low mask
        obtain ⟨directed, broadcastRead, broadcastOf⟩ :=
          LinkStationSend.ok_of_spec (LinkStationSend.broadcast4_spec Mem s address)
        have directedTrue : directed = true := broadcastOf.mpr (.inr ⟨mask, listed⟩)
        subst directed
        change fictionet_layer_link.Link.broadcast4 Mem s address = ok true at broadcastRead
        simp [core.option.Option.is_none, test, address, broadcastRead, Std.bind_ok] at hnone
  · unfold fictionet_layer_link.Link.lookup at dstRead
    obtain ⟨idx, hidx, hidx_le, hidx_ok, hidx_prev⟩ := place_of_spec s (core.num.U32.from_be_bytes a)
    rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok] at dstRead
    intro n hn haddr ⟨hmr, hmu⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
    by_cases hlt8 : idx.val < 8
    · obtain ⟨n0, hn0_get, hn0_ne, hn0_addr⟩ := hidx_ok hlt8
      rw [hn0_get] at dstRead
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n0 := by
          rw [List.getElem?_eq_getElem hj] at hn0_get; exact Option.some.inj hn0_get
        rw [hmj] at hmr hmu
        simp only [hmr, hmu, and_self, decide_true, ↓reduceIte, mem_nb_ref, array_as_ref_eq, Std.bind_ok] at dstRead
        obtain ⟨x, hx, -⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt8))
        rw [hx, Std.bind_ok, ok.injEq] at dstRead; cases dstRead
      · exact hnodup j idx.val hj8 hlt8 hji _ _ (List.getElem?_eq_getElem hj) hn0_get
          (by rw [hmr]; decide) hn0_ne (haddr.trans hn0_addr.symm)
    · exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) (by rw [hmr]; decide) haddr

theorem destination_v4_none_spec (s : ArrayLink) (a : Std.Array U8 4#usize)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hnone : fictionet_layer_link.Link.destination Mem s (.V4 a) = ok none) :
    a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] ∧
    _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 ∧
    (∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) := by
  obtain ⟨limited, multicast, -, held⟩ := destination_v4_none_group_spec s a hnodup hnone
  exact ⟨limited, multicast, held⟩

private theorem stationBroadcast4 {s : ArrayLink} {cfg : _root_.Link.Station.Config}
    (agree : ArpBroadcastsAgree s cfg) {wire : _root_.Link.Bytes}
    (native : LinkStationSend.IsIpv4Broadcast s wire) : cfg.isIpv4Broadcast wire := by
  rcases native with limited | ⟨array, octets, limited | ⟨mask, configured⟩⟩
  · exact Or.inl limited
  · left
    rw [octets, ← bytes4_from_be_bytes, limited]
    decide
  · right
    let address := core.num.U32.from_be_bytes array
    change (address &&& 3#u32) = 3#u32 at mask
    have hwire : wire = bytes4 address := octets.trans (bytes4_from_be_bytes array).symm
    have listed : wire ∈ cfg.ipv4Broadcasts := by
      rw [hwire]
      exact (agree address mask).mpr configured
    have last : (_root_.Link.ofWire (Wire.byte address.val)).toNat % 4 = 3 := by
      rw [LinkStationSend.ofWire_toNat, Wire.byte_val]
      have value := congrArg UScalar.val mask
      rw [UScalar.val_and, show (3#u32).val = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at value
      change address.val % 4 = 3 at value
      omega
    exact ⟨_root_.Link.ofWire (Wire.byte (address.val / 256 ^ 3)),
      _root_.Link.ofWire (Wire.byte (address.val / 256 ^ 2)),
      _root_.Link.ofWire (Wire.byte (address.val / 256)),
      _root_.Link.ofWire (Wire.byte address.val), by simpa [bytes4, Wire.beBytes] using hwire,
      last, listed⟩

private theorem header4_network_refusal {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hne_bc_arr : a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255])
    (hne_mc_arr : _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14)
    (hnot_held : ∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
    (eligible : (∃ row ∈ s.neighbours.val, row.kept = .Empty ∧
      row.address = core.num.U32.from_be_bytes a ∧ s.now.val < row.until.val) ∨
      (s.addresses_len = 0#usize ∧ ∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val)) :
    ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [.sendRequest (a.val.map _root_.Link.ofWire) rq.bytes.val] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) = [.sendRefused .localNetwork] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s q' := by
  have ha4 : a.val.length = 4 := a.property
  have hbytes_a := bytes4_from_be_bytes a
  by_cases heldBack : ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val
  · obtain ⟨u, held, active⟩ := heldBack
    have cooled : q.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
      rw [← hbytes_a]
      rcases eligible with live | ⟨-, passed⟩
      · exact (inv.arp_coolingDown_iff _).mpr live
      · exact False.elim ((Nat.not_le_of_lt active) (passed u held))
    have stamp : q.arp.heldBack = some u.val := by
      rw [inv.unheld_le.2, held]
      rfl
    have active' : q.arp.clock < u.val + c.station.timeout := by
      simpa only [inv.clock_eq, inv.station_timeout] using active
    let event : _root_.Link.Calls.Ev := .sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .localNetwork
    have step : _root_.Link.Calls.Step c q event q := by
      exact ⟨Or.inr (Or.inl ⟨rfl, by simp [ha4], hne_bc_arr, hne_mc_arr,
        Or.inr ⟨cooled, u.val, stamp, active'⟩⟩), rfl⟩
    exact ⟨[event], q, .snoc (log := []) (.nil rfl) step, rfl, rfl, rfl, rfl,
      fun e member => by simp only [List.mem_singleton] at member; subst e; exact Or.inl rfl, inv⟩
  · have hnot_live : ∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val := by
      intro u held
      exact Nat.le_of_not_gt (fun live => heldBack ⟨u, held, live⟩)
    obtain ⟨es0, q0, hruns0, hsil0, hclk0, inv0, hfresh0⟩ := inv.flush_expired
    obtain ⟨esU, q1, hrunsU, hsilU, -, -, -, inv1, -, hnone⟩ :=
      inv0.forget_unkept (core.num.U32.from_be_bytes a) hnot_live
        (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) hfresh0
    let es1 := es0 ++ esU
    have hruns1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 :=
      runs_append hruns0 hrunsU
    have hsil1 : ∀ e ∈ es1,
        (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some q.arp.clock) := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hsil0 e h; exact ⟨h1, h2, h3, h4, Or.inr h5⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hsilU e h; exact ⟨h1, h2, h3, h4, Or.inl h5⟩
    have hno_tbl : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧ ea.1.spa = a.val.map _root_.Link.ofWire := by
      rintro ⟨ea, hea, -, hspa⟩
      exact hnone ea hea (by rw [hspa, hbytes_a])
    have permitted : q1.addrs4 = [] ∨ q1.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
      rcases eligible with live | noLocal
      · right
        rw [← hbytes_a]
        exact (inv1.arp_coolingDown_iff _).mpr live
      · left
        simp [inv1.addrs4_eq, noLocal.1]
    have href : _root_.Link.Calls.SendRefusable c.station.timeout q1 (a.val.map _root_.Link.ofWire)
        rq.bytes.val .localNetwork :=
      Or.inr (Or.inl ⟨rfl, by simp [ha4], hne_bc_arr, hne_mc_arr, Or.inl ⟨hno_tbl, permitted⟩⟩)
    have hstep : _root_.Link.Calls.Step c q1 (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .localNetwork) q1 :=
      ⟨href, rfl⟩
    refine ⟨es1 ++ [.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .localNetwork], q1,
      .snoc hruns1 hstep, ?_, ?_, ?_, ?_, ?_, inv1⟩
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).1)]; rfl
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.1)]; rfl
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.1)]; rfl
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.2.1)]; rfl
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · rcases (hsil1 ev h1).2.2.2.2 with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, inv.clock_eq])
      · simp at h2; subst h2; exact Or.inl rfl

theorem header_v4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hhop : rq.next_hop = .V4 a) :
    ∃ o, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok o ∧
      (∀ hd, o = .Now hd → hd = ⟨HEADER, (), MIN_FRAME⟩ ∧
        ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.bytes.val →
          ∃ out' q_step,
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s, out') ∧
            out'.length = out.length ∧
            out'.val.drop 14 = out.val.drop 14 ∧
            _root_.Link.Calls.Step c q
              (.station (.send ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
                ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))) q_step ∧
            q_step = q) ∧
      (o = .Later →
        (s.addresses_len.val > 0 ∨ ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val) ∧
        core.num.U32.from_be_bytes a ≠ core.num.U32.MAX ∧
        (core.num.U32.from_be_bytes a).val / 2 ^ 28 ≠ 14 ∧
        ∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
          ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) ∧
      (∀ f, o = .Never f →
        ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
          (es.flatMap (_root_.Link.Calls.rfc c).below) = [] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).above) = [.sendRequest (a.val.map _root_.Link.ofWire) rq.bytes.val] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).up) = [.sendRefused (readSendRefusal f)] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
          (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
          StateInv c s q') := by
  have heth := LinkStationSend.header_eth Mem s rq a inv.medium hhop
  have ha4 : a.val.length = 4 := a.property
  obtain ⟨r, er, hr⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.destination_v4_spec Mem s s.neighbours.to_slice (by simp [mem_nb_ref, array_as_ref_eq]) a)
  rw [heth]
  by_cases hbig : rq.bytes > MTU
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbig)]
    refine ⟨.Never .TooLarge, rfl, (fun _ h => by cases h), (fun h => by cases h), fun f hf => ?_⟩
    cases hf
    have hgt : _root_.Link.Eth.maxClientData < rq.bytes.val := by
      have : rq.bytes.val > MTU.val := by scalar_tac
      simp [MTU, _root_.Link.Eth.maxClientData] at this ⊢; exact this
    have href : _root_.Link.Calls.SendRefusable c.station.timeout q (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge :=
      Or.inl ⟨rfl, Or.inl ⟨by simp [ha4], hgt⟩⟩
    have hstep : _root_.Link.Calls.Step c q (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge) q :=
      ⟨href, rfl⟩
    exact ⟨[.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge], q,
      show Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [_]) q from .snoc (.nil rfl) hstep,
      rfl, rfl, rfl, rfl, fun e he => by simp at he; subst he; exact Or.inl rfl, inv⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbig), er, Std.bind_ok]
    have hle_mtu : rq.bytes.val ≤ 1500 := by
      have : ¬ (rq.bytes.val > MTU.val) := fun hc => hbig (by scalar_tac)
      simp [MTU] at this; omega
    cases r with
    | some dst =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      refine ⟨.Now ⟨HEADER, (), MIN_FRAME⟩, rfl, (fun hd hhd => ?_), (fun h => by cases h), (fun _ h => by cases h)⟩
      cases hhd
      refine ⟨rfl, fun now out hroom hsz => ?_⟩
      have hfits : out.length ≤ 1514 := by simp [HEADER, Slice.length] at hroom hsz ⊢; omega
      have hind : (s.address.val.getD 0 0#u8).val % 2 = 0 := by
        have h1 : _root_.Link.Eth.isGroup (macOf s.address) = false := by
          rw [← inv.station_mac]; exact c.station.recog.station_individual
        have h0 : (macOf s.address)[0] = _root_.Link.ofWire (s.address.val.getD 0 0#u8) := by
          simp [macOf]
        unfold _root_.Link.Eth.isGroup at h1
        rw [h0] at h1
        change ((_root_.Link.ofWire (s.address.val.getD 0 0#u8)).toNat % 2 == 1) = false at h1
        rw [LinkStationSend.ofWire_toNat] at h1
        simp only [beq_eq_false_iff_ne] at h1
        omega
      have hcache : ∀ n ∈ s.neighbours.to_slice.val, n.kept = .Resolved → s.now.val < n.until.val →
          ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
            (⟨_root_.Link.Eth.etherTypeIPv4, b.val.map _root_.Link.ofWire, n.link.val.map _root_.Link.ofWire⟩ : _root_.Link.Arp.Entry) ∈ q.arp.fresh c.station.timeout := by
        intro n hn hmr hmu b hb
        rw [Array.val_to_slice] at hn
        obtain ⟨t0, ht0_mem, hunt⟩ := inv.nb_resolved_in_table n hn hmr hmu
        rw [_root_.Link.Station.State.fresh, List.mem_map]
        refine ⟨(⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t0),
          List.mem_filter.mpr ⟨ht0_mem, ?_⟩, ?_⟩
        · have h1 : n.until.val ≤ t0 + s.keep_ms.val := hunt ▸ min_le_right _ _
          rw [inv.clock_eq, inv.station_timeout]
          exact decide_eq_true (by omega)
        · rw [← hb, bytes4_from_be_bytes]; rfl
      have hans : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq =
          ok (.Now ⟨HEADER, (), MIN_FRAME⟩) := by
        rw [heth, ite_eq_right_of_eq_false _ _ (eq_false hbig), er, Std.bind_ok]; rfl
      obtain ⟨out', hwrap, -, -, hlen', hdrop', hsends⟩ :=
        LinkStationSend.wrap_sends Mem s s.neighbours.to_slice (by simp [mem_nb_ref, array_as_ref_eq])
          now rq a out (q.station c).st (q.arp.fresh c.station.timeout) ⟨HEADER, (), MIN_FRAME⟩
          inv.medium hhop hans hroom hfits inv.station_hrd inv.station_hw hind hcache
      have sends : _root_.Link.Eth.SendsIpv4 (q.station c).st (q.arp.fresh c.station.timeout)
          ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
          (.frame ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
          (q.station c).isIpv4Broadcast := by
        obtain ⟨ethernet, dst, src, source, destination, encoded⟩ := hsends
        refine ⟨ethernet, dst, src, source, ?_, by simpa [MIN_FRAME] using encoded⟩
        rcases destination with resolved | ⟨broadcast, mac⟩ | multicast
        · exact Or.inl resolved
        · exact Or.inr (Or.inl ⟨stationBroadcast4 inv.station_broadcasts broadcast, mac⟩)
        · exact Or.inr (Or.inr multicast)
      refine ⟨out', q, hwrap, hlen', hdrop', ?_, rfl⟩
      refine ⟨q.arp, q.nd.missedDeadline, ⟨sends, rfl⟩, rfl, rfl, (fun _ _ _ h => by cases h), Or.inr inv.bareIp_false⟩
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unheld_live_spec, Std.bind_ok]
      have hbytes_a : bytes4 (core.num.U32.from_be_bytes a) = a.val.map _root_.Link.ofWire := bytes4_from_be_bytes a
      obtain ⟨hne_bc_arr, hne_mc_arr, hnot_held⟩ := destination_v4_none_spec s a inv.nb_nodup er
      obtain ⟨failed, failedRead, reflects⟩ := resolution_failed4_read s a
      rw [failedRead, Std.bind_ok]
      cases failed with
      | true =>
        have live := reflects.mp rfl
        refine ⟨.Never .LocalNetwork, rfl, (fun _ h => by cases h), (fun h => by cases h), fun f hf => ?_⟩
        cases hf
        exact header4_network_refusal inv rq a hne_bc_arr hne_mc_arr hnot_held (.inl live)
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : ((decide (s.addresses_len = 0#usize) &&
          decide (¬ (match s.unheld_since with | .Never => false | .At u => decide (s.now.val < u.val + s.keep_ms.val)) = true)) = true)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have ⟨h0, hnot_live⟩ : s.addresses_len = 0#usize ∧
            (∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          refine ⟨hcond.1, fun u hu => ?_⟩
          rw [hu] at hcond
          have := hcond.2
          simp only [decide_eq_true_eq, not_lt] at this
          exact this
        refine ⟨.Never .LocalNetwork, rfl, (fun _ h => by cases h), (fun h => by cases h), fun f hf => ?_⟩
        cases hf
        exact header4_network_refusal inv rq a hne_bc_arr hne_mc_arr hnot_held (.inr ⟨h0, hnot_live⟩)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        have hpos_or_live : s.addresses_len.val > 0 ∨
            ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val := by
          by_cases h0 : s.addresses_len = 0#usize
          · right
            cases hu : s.unheld_since with
            | Never => exfalso; apply hcond; simp [h0, hu]
            | At u =>
              by_cases hlive : s.now.val < u.val + s.keep_ms.val
              · exact ⟨u, rfl, hlive⟩
              · exfalso; apply hcond; simp [h0, hu, hlive]
          · left
            have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
            omega
        refine ⟨.Later, rfl, (fun _ h => by cases h), fun _ => ?_, (fun _ h => by cases h)⟩
        refine ⟨hpos_or_live, ?_, ?_, hnot_held⟩
        · intro heq; apply hne_bc_arr; rw [← hbytes_a, heq]; decide
        · intro h14; apply hne_mc_arr
          rw [← hbytes_a]
          have ha_lt : (core.num.U32.from_be_bytes a).val < 2 ^ 32 := by
            have := (core.num.U32.from_be_bytes a).hBounds; simp [UScalarTy.numBits] at this; exact this
          have hdiv : (core.num.U32.from_be_bytes a).val / 256 ^ 3 < 256 := by omega
          simp only [_root_.Link.byteAt, bytes4, Wire.beBytes, List.map_cons, List.getD_cons_zero]
          change (Wire.byte ((core.num.U32.from_be_bytes a).val / 256 ^ 3)).val / 16 = 14
          rw [Wire.byte_val, Nat.mod_eq_of_lt hdiv]; omega

end LinkLayerArp
