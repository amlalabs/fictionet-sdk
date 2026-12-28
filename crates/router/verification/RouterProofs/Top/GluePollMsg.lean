import RouterProofs.Top.GluePollSendFrom
import RouterProofs.Top.GluePollV4Work
import RouterProofs.Top.BridgePollInv
import Ipv4Write
import Ipv6Write

/-! # Message first-byte invariants and flow byte-0 preservation

Provides:
- `glue_array_index_mut_range_to`: prefix-update lemma for `Array.index_mut` on
  `RangeTo`.
- `message_write_first_byte` and `table_report_first_byte`: ICMPv4 reports begin
  with byte `69#u8` (version 4, 20-byte header) and have length `28..576`; ICMPv6
  reports begin with version 6 (`≠ 4`) and have length `48..1280`.
- `flows_write_len_b0`: `flows.write` preserves byte 0 and length. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Array `RangeTo` prefix helper and first-byte invariant for `message.write` -/

theorem glue_array_index_mut_range_to {T : Type} {N : Usize} (a : Std.Array T N) (len : Usize)
    (s : Slice T) (back : Slice T → Std.Array T N)
    (h : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := len } = ok (s, back)) :
    len.val ≤ N.val ∧ s.val = a.val.take len.val ∧ s.length = len.val ∧
    ∀ s' : Slice T, s'.length = len.val → (back s').val.take len.val = s'.val := by
  by_cases hle : len.val ≤ N.val
  · have hl : len.val ≤ a.to_slice.length := by simp [a.property]; omega
    have h0 : ∃ s0 b0, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := len } = ok (s0, b0) ∧
        s0.val = a.val.take len.val ∧ s0.length = len.val ∧
        ∀ s' : Slice T, s'.length = len.val → (b0 s').val.take len.val = s'.val := by
      simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
        hl, ↓reduceIte, bind_tc_ok]
      refine ⟨_, _, rfl, by simp [Array.to_slice, List.slice],
        by simp [Array.to_slice, List.slice, a.property, Nat.min_eq_left hle], ?_⟩
      intro s' hs'
      have hs'v : s'.val.length = len.val := hs'
      rw [Array.from_slice_val]
      · simp only [Slice.from_val, Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
          Nat.sub_zero, Nat.zero_add, a.property]
        have hmin : min s'.val.length N.val = len.val := by omega
        rw [hmin, List.take_append_of_le_length (by rw [List.length_take]; omega),
          List.take_take, Nat.min_self, List.take_of_length_le (by omega)]
      · simp only [Slice.from_val, Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
          List.length_append, List.length_take, List.length_drop, Nat.sub_zero, Nat.zero_add, a.property]
        omega
    obtain ⟨s0, b0, heq0, hv0, hl0, hb0⟩ := h0
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (h.symm.trans heq0)
    exact ⟨hle, hv0, hl0, hb0⟩
  · simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at h
    obtain ⟨_, hfail, _⟩ := Library.bind_ok_inv h
    have hl : ¬ len.val ≤ a.to_slice.length := by simp [a.property]; omega
    rw [ite_eq_right hl] at hfail
    simp at hfail

private theorem array1280_idx_mut_b0 (out : Array U8 1280#usize) (len : Usize)
    (s s1 : Slice U8) (bk : Slice U8 → Array U8 1280#usize)
    (h : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := len } = ok (s, bk))
    (hs1 : s1.length = len.val) (hpos : 0 < len.val) :
    (bk s1).val[0]! = s1.val[0]! := by
  have htake := (glue_array_index_mut_range_to out len s bk h).2.2.2 s1 hs1
  simp only [List.getElem!_eq_getElem?_getD]
  rw [← List.getElem?_take_of_lt hpos, htake]

private theorem write4_true_b0 (octets : Slice U8) (report : message.Report)
    (ends : U32 × U32) (id : U16) (s s1 : Slice U8)
    (h28 : 28 ≤ s.length) (h576 : s.length ≤ 576)
    (hw : message.write4 octets report ends id s = ok (true, s1)) :
    s1.length = s.length ∧ s1.val[0]! = 69#u8 := by
  rcases ends with ⟨src, dst⟩
  unfold message.write4 at hw
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hw
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨⟨body, back⟩, hm, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨⟨r, body1⟩, _, h6⟩ := Library.bind_ok_inv h5
  cases r with
  | Err _ => cases (Prod.mk.inj (Library.ok_inj h6)).1
  | Ok _ =>
    obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
    simp only [Std.lift, Std.bind_ok] at h7
    have hblen : (back body1).length = s.length := (_root_.Counted.len_index_mut_range_from hm).2 body1
    obtain ⟨⟨flag, out2⟩, hw4, _, hlen2, t1, t0, i1, i0, f1, f0, c0, c1, S, D, hval2, _⟩ :=
      Library.ok_of_spec (Ipv4Write.write_spec (back body1) _ (by omega) (by omega))
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (h7.symm.trans hw4))
    refine ⟨hlen2.trans hblen, ?_⟩
    rw [hval2]; simp [Ipv4Encode.hdrList]

private def defaultV6Cfg : FictionetSpec.Ip.Ipv6Config :=
  ⟨fun _ => false, fun _ => true, fun _ => 0⟩

private theorem write6_true_v6 (octets : Slice U8) (report : message.Report)
    (src dst : U128) (s s1 : Slice U8)
    (hw : message.write6 octets report src dst s = ok (true, s1)) :
    s1.length = s.length ∧ s1.val[0]!.val / 16 = 6 := by
  unfold message.write6 at hw
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hw
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨⟨body, back⟩, hm, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨⟨r, body1⟩, _, h6⟩ := Library.bind_ok_inv h5
  cases r with
  | Err _ => cases (Prod.mk.inj (Library.ok_inj h6)).1
  | Ok _ =>
    obtain ⟨o, _, h7⟩ := Library.bind_ok_inv h6
    have hblen : (back body1).length = s.length := (_root_.Counted.len_index_mut_range_from hm).2 body1
    obtain ⟨⟨flag, out2⟩, hw6, hspec6⟩ :=
      Library.ok_of_spec (Ipv6Write.ipv6_header_write defaultV6Cfg (back body1) o)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (h7.symm.trans hw6))
    dsimp only at hspec6
    obtain ⟨h40, _, _, hlen2, _, hv6, _⟩ := hspec6
    refine ⟨hlen2.trans hblen, ?_⟩
    have hpos : 0 < s1.val.length := by simpa [Slice.length] using (by omega : 0 < s1.length)
    unfold FictionetSpec.Ip.v6Version FictionetSpec.Ip.byteAt at hv6
    rw [List.getElem?_map, List.getElem?_eq_getElem hpos] at hv6
    simp only [Option.map_some, Option.getD_some, getElem!_pos s1.val 0 hpos] at hv6 ⊢
    exact hv6

private theorem write_redirect_true_v6 (octets : Slice U8) (better : message.Neighbor)
    (src dst : U128) (s s1 : Slice U8)
    (hw : message.write_redirect octets better src dst s = ok (true, s1)) :
    s1.length = s.length ∧ s1.val[0]!.val / 16 = 6 := by
  unfold message.write_redirect at hw
  cases haddr : better.address with
  | V4 _ => rw [haddr] at hw; cases (Prod.mk.inj (Library.ok_inj hw)).1
  | V6 target =>
    rw [haddr] at hw
    obtain ⟨o, _, h1⟩ := Library.bind_ok_inv hw
    cases o with
    | none => cases (Prod.mk.inj (Library.ok_inj h1)).1
    | some about =>
      simp only [Std.lift, Std.bind_ok] at h1
      obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
      obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
      obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
      obtain ⟨⟨_, _⟩, _, h11⟩ := Library.bind_ok_inv h10
      obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
      obtain ⟨_, _, h13⟩ := Library.bind_ok_inv h12
      obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13
      obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14
      obtain ⟨r, _, h16⟩ := Library.bind_ok_inv h15
      cases r with
      | Err _ => cases (Prod.mk.inj (Library.ok_inj h16)).1
      | Ok pm =>
        obtain ⟨⟨s4, bk1⟩, hm1, h17⟩ := Library.bind_ok_inv h16
        obtain ⟨⟨⟨_, _⟩, _, s5⟩, _, h18⟩ := Library.bind_ok_inv h17
        obtain ⟨o1, _, h19⟩ := Library.bind_ok_inv h18
        have hblen : (bk1 s5).length = s.length := (_root_.Counted.len_index_mut_range_from hm1).2 s5
        obtain ⟨⟨flag, out2⟩, hw6, hspec6⟩ :=
          Library.ok_of_spec (Ipv6Write.ipv6_header_write defaultV6Cfg (bk1 s5) o1)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (h19.symm.trans hw6))
        dsimp only at hspec6
        obtain ⟨h40, _, _, hlen2, _, hv6, _⟩ := hspec6
        refine ⟨hlen2.trans hblen, ?_⟩
        have hpos : 0 < s1.val.length := by simpa [Slice.length] using (by omega : 0 < s1.length)
        unfold FictionetSpec.Ip.v6Version FictionetSpec.Ip.byteAt at hv6
        rw [List.getElem?_map, List.getElem?_eq_getElem hpos] at hv6
        simp only [Option.map_some, Option.getD_some, getElem!_pos s1.val 0 hpos] at hv6 ⊢
        exact hv6

/-- When `message.write` returns `some len`, IPv4 messages have length `28..576`
and start with byte `69#u8` (plain 20-byte IPv4), while IPv6 messages have length
`48..1280` and start with IP version 6 (`≠ 4`). -/
theorem message_write_first_byte (octets : Slice U8) (report : message.Report)
    (src dst : fictionet_core.addresses.Address) (mtu : Usize) (id : U16)
    (out out1 : Array U8 1280#usize) (len : Usize)
    (hw : message.write octets report (src, dst) mtu id out = ok (some len, out1)) :
    (∀ a4, dst = .V4 a4 → 28 ≤ len.val ∧ len.val ≤ 576 ∧ out1.val[0]! = 69#u8) ∧
    (∀ a6, dst = .V6 a6 → 48 ≤ len.val ∧ len.val ≤ 1280 ∧ out1.val[0]!.val / 16 = 6) := by
  have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hr : (message.REDIRECT : Usize).val = 40 := by unfold message.REDIRECT; rfl
  have ho : (message.OPTION : Usize).val = 8 := by unfold message.OPTION; rfl
  have hl4 : (message.LONGEST4 : Usize).val = 576 := by unfold message.LONGEST4; rfl
  have hl6 : (message.LONGEST6 : Usize).val = 1280 := by unfold message.LONGEST6; rfl
  have hwritten : ∀ b n, message.written b n = ok (some len) → b = true ∧ n = len := by
    intro b n hwr
    unfold message.written at hwr
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hwr; cases hwr
    | true => simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hwr; exact ⟨rfl, hwr⟩
  have hqLe : ∀ a b r, message.quoted a b = ok r → r.val ≤ b.val := by
    intro a b r hq; unfold message.quoted at hq
    by_cases hlt : a < b
    · rw [ite_eq_left hlt] at hq; obtain rfl := Library.ok_inj hq; scalar_tac
    · rw [ite_eq_right hlt] at hq; obtain rfl := Library.ok_inj hq; omega
  unfold message.write at hw
  cases src with
  | V4 s4 =>
    cases dst with
    | V6 _ => cases (Prod.mk.inj (Library.ok_inj hw)).1
    | V4 d4 =>
      refine ⟨fun _ _ => ?_, fun _ h => nomatch h⟩
      obtain ⟨bef, hbef, hw1⟩ := Library.bind_ok_inv hw
      have hbefv : bef.val = 28 := by have := Library.add_val hbef; omega
      obtain ⟨longest, hlong, hw2⟩ := Library.bind_ok_inv hw1
      have hlong576 := hqLe mtu message.LONGEST4 longest hlong
      simp only [Std.lift, Std.bind_ok] at hw2
      obtain ⟨i2, hi2, hw3⟩ := Library.bind_ok_inv hw2
      have hi2_le := hqLe _ _ i2 hi2
      have hsat := Library.usize_saturating_sub_val longest bef
      obtain ⟨n, hn, hw4⟩ := Library.bind_ok_inv hw3
      have hnv : 28 ≤ n.val ∧ n.val ≤ 576 := by have := Library.add_val hn; omega
      obtain ⟨⟨s, bk⟩, hm, hw5⟩ := Library.bind_ok_inv hw4
      have hsl := (glue_array_index_mut_range_to out n s bk hm).2.2.1
      obtain ⟨⟨b, s1⟩, hw4', hw6⟩ := Library.bind_ok_inv hw5
      obtain ⟨o, hwr, hw7⟩ := Library.bind_ok_inv hw6
      obtain ⟨hoEq, rfl⟩ := Prod.mk.inj (Library.ok_inj hw7)
      obtain ⟨rfl, rfl⟩ := hwritten b n (hoEq ▸ hwr)
      obtain ⟨hs1l, hb0⟩ := write4_true_b0 octets report _ id s s1 (by omega) (by omega) hw4'
      exact ⟨hnv.1, hnv.2, (array1280_idx_mut_b0 out n s s1 bk hm (hs1l.trans hsl) (by omega)).trans hb0⟩
  | V6 s6 =>
    cases dst with
    | V4 _ => cases (Prod.mk.inj (Library.ok_inj hw)).1
    | V6 d6 =>
      refine ⟨(fun _ h => nomatch h), fun _ _ => ?_⟩
      obtain ⟨from1, _, hw⟩ := Library.bind_ok_inv hw
      obtain ⟨to1, _, hw⟩ := Library.bind_ok_inv hw
      have hwr6 : ∀ rep : message.Report,
          (do
            let before ← fictionet_proto_ip.ipv6.HEADER + message.ERROR
            let i := Slice.len octets
            let i1 ← message.LONGEST6 - before
            let i2 ← message.quoted i i1
            let len1 ← before + i2
            let (s, bk) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := len1 }
            let (b, s1) ← message.write6 octets rep from1 to1 s
            let o ← message.written b len1
            ok (o, bk s1)) = ok (some len, out1) →
          48 ≤ len.val ∧ len.val ≤ 1280 ∧ out1.val[0]!.val / 16 = 6 := by
        intro rep hw0
        obtain ⟨bef, hbef, h1⟩ := Library.bind_ok_inv hw0
        have hbefv : bef.val = 48 := by have := Library.add_val hbef; omega
        obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨n, hn, h4⟩ := Library.bind_ok_inv h3
        have hn48 : 48 ≤ n.val := by have := Library.add_val hn; omega
        obtain ⟨⟨s, bk⟩, hm, h5⟩ := Library.bind_ok_inv h4
        obtain ⟨hn1280, _, hsl, _⟩ := glue_array_index_mut_range_to out n s bk hm
        obtain ⟨⟨b, s1⟩, hw6', h6⟩ := Library.bind_ok_inv h5
        obtain ⟨o, hwr, h7⟩ := Library.bind_ok_inv h6
        obtain ⟨hoEq, rfl⟩ := Prod.mk.inj (Library.ok_inj h7)
        obtain ⟨rfl, rfl⟩ := hwritten b n (hoEq ▸ hwr)
        obtain ⟨hs1l, hv6⟩ := write6_true_v6 octets rep _ _ s s1 hw6'
        have h1280 : (1280#usize : Usize).val = 1280 := by decide
        exact ⟨hn48, by omega, by rw [array1280_idx_mut_b0 out n s s1 bk hm (hs1l.trans hsl) (by omega)]; exact hv6⟩
      cases report with
      | NoRoute | OutOfHops | NoAnswer | StaysOnLink | TooBig _ | RouteFailed | Wrong _ | OffRoute | Refused =>
        exact hwr6 _ hw
      | Redirect better =>
        obtain ⟨link, _, h1⟩ := Library.bind_ok_inv hw
        obtain ⟨i, hi, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨i1, hi1, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨bef, hbef, h4⟩ := Library.bind_ok_inv h3
        have hbef48 : 48 ≤ bef.val := by
          have := Library.add_val hi; have := Library.add_val hi1; have := Library.add_val hbef; omega
        obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
        obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
        obtain ⟨_, _, h6a⟩ := Library.bind_ok_inv h6
        obtain ⟨_, _, h6b⟩ := Library.bind_ok_inv h6a
        obtain ⟨n, hn, h7⟩ := Library.bind_ok_inv h6b
        have hn48 : 48 ≤ n.val := by have := Library.add_val hn; omega
        obtain ⟨⟨s, bk⟩, hm, h8⟩ := Library.bind_ok_inv h7
        obtain ⟨hn1280, _, hsl, _⟩ := glue_array_index_mut_range_to out n s bk hm
        obtain ⟨⟨b, s1⟩, hwr', h9⟩ := Library.bind_ok_inv h8
        obtain ⟨o, hwr, h10⟩ := Library.bind_ok_inv h9
        obtain ⟨hoEq, rfl⟩ := Prod.mk.inj (Library.ok_inj h10)
        obtain ⟨rfl, rfl⟩ := hwritten b n (hoEq ▸ hwr)
        obtain ⟨hs1l, hv6⟩ := write_redirect_true_v6 octets better _ _ s s1 hwr'
        have h1280 : (1280#usize : Usize).val = 1280 := by decide
        exact ⟨hn48, by omega, by rw [array1280_idx_mut_b0 out n s s1 bk hm (hs1l.trans hsl) (by omega)]; exact hv6⟩

/-- When `Table::report` emits `some len`, the written bytes in `out'` satisfy the
same first-byte and length guarantees as `message.write` (plus `len ≤ most`). -/
theorem table_report_first_byte {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {routeRoom : room.Room Routes RouteBy}
    {t t' : table.Table Ports Routes} {from_ : rules.Origin} {seen : header.Seen}
    {rep : message.Report} {most len : Usize} {out out' : Array U8 1280#usize}
    (hrep : table.Table.report portRoom routeRoom t from_ seen rep most out = ok (some len, t', out')) :
    len.val ≤ most.val ∧
    (∀ a4, seen.source = .V4 a4 → 28 ≤ len.val ∧ len.val ≤ 576 ∧ out'.val[0]! = 69#u8) ∧
    (∀ a6, seen.source = .V6 a6 → 48 ≤ len.val ∧ len.val ≤ 1280 ∧ out'.val[0]!.val / 16 = 6) := by
  unfold table.Table.report at hrep
  obtain ⟨bm, _, h1⟩ := Library.bind_ok_inv hrep
  cases bm with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; cases (Prod.mk.inj (Library.ok_inj h1)).1
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨w, _, h2⟩ := Library.bind_ok_inv h1
    cases w with
    | NoRoute | Never => cases (Prod.mk.inj (Library.ok_inj h2)).1
    | Hop _ =>
      obtain ⟨osrc, _, h3⟩ := Library.bind_ok_inv h2
      cases osrc with
      | none => cases (Prod.mk.inj (Library.ok_inj h3)).1
      | some src =>
        obtain ⟨mtu, _, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨⟨b1, self1⟩, _, h5⟩ := Library.bind_ok_inv h4
        cases b1 with
        | false => cases (Prod.mk.inj (Library.ok_inj h5)).1
        | true =>
          obtain ⟨id, _, h6⟩ := Library.bind_ok_inv h5
          obtain ⟨⟨o1, out1⟩, hmw, h7⟩ := Library.bind_ok_inv h6
          cases o1 with
          | none => cases (Prod.mk.inj (Library.ok_inj h7)).1
          | some l1 =>
            have h7' : (if l1 <= most then ok (some l1, { self1 with identification := id }, out1)
              else ok (none, { self1 with identification := id }, out1)) = ok (some len, t', out') := h7
            by_cases hle : l1 <= most
            · rw [ite_eq_left hle] at h7'
              obtain ⟨hlEq, _, rfl⟩ := Prod.mk.inj (Library.ok_inj h7')
              obtain rfl := Option.some.inj hlEq
              exact ⟨by scalar_tac, message_write_first_byte seen.octets rep src seen.source mtu id out out' l1 hmw⟩
            · rw [ite_eq_right hle] at h7'; cases (Prod.mk.inj (Library.ok_inj h7')).1

/-! ## 2. `flows.write` preserves byte 0 and length -/

private theorem glue_flows_idx_ge1_b0 (y : Slice U8) (lo hi : Usize)
    (sub : Slice U8) (bk : Slice U8 → Slice U8) (sub' : Slice U8) (hlo : 1 ≤ lo.val)
    (hm : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) y
      { start := lo, «end» := hi } = ok (sub, bk)) :
    (bk sub').val[0]! = y.val[0]! := by
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
  split at hm
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hm)
    simp [Slice.from_val, List.getElem!_eq_getElem?_getD,
      List.setSlice!_getElem?_prefix y.val sub'.val lo.val 0 (by omega)]
  · simp at hm

private theorem glue_flows_put_b0 (y : Slice U8) (k : Usize) (v : U16) (y' : Slice U8)
    (hk : 1 ≤ k.val) (hp : flows.put y k v = ok y') : y'.val[0]! = y.val[0]! := by
  unfold flows.put at hp; simp only [Std.lift, Std.bind_ok] at hp
  obtain ⟨_, _, a1⟩ := Library.bind_ok_inv hp; obtain ⟨_, _, a2⟩ := Library.bind_ok_inv a1
  obtain ⟨y1, hy1, a3⟩ := Library.bind_ok_inv a2; obtain ⟨k1, hk1, a4⟩ := Library.bind_ok_inv a3
  have hk1v : k1.val = k.val + 1 := by have := Library.add_val hk1; scalar_tac
  unfold Slice.update at hy1 a4
  split at hy1
  · simp at hy1
  · obtain rfl := Library.ok_inj hy1
    split at a4
    · simp at a4
    · obtain rfl := Library.ok_inj a4
      simp only [Slice.from_val, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private theorem glue_flows_amend_b0 (y : Slice U8) (k : Usize) (o n : U16) (y' : Slice U8)
    (hk : 1 ≤ k.val) (ham : flows.amend y k o n = ok y') : y'.val[0]! = y.val[0]! := by
  unfold flows.amend at ham; simp only [Std.lift, Std.bind_ok] at ham
  obtain ⟨_, _, a1⟩ := Library.bind_ok_inv ham; obtain ⟨_, _, a2⟩ := Library.bind_ok_inv a1
  obtain ⟨_, _, a3⟩ := Library.bind_ok_inv a2; obtain ⟨_, _, a4⟩ := Library.bind_ok_inv a3
  obtain ⟨_, _, a5⟩ := Library.bind_ok_inv a4
  exact glue_flows_put_b0 y k _ y' hk a5

private theorem glue_flows_write_port_b0 (y : Slice U8) (a : Usize) (pt : U16) (s : Bool)
    (cs : Usize) (y' : Slice U8) (ha : 1 ≤ a.val) (hcs : 1 ≤ cs.val)
    (hwp : flows.write_port y a pt s cs = ok y') : y'.val[0]! = y.val[0]! := by
  unfold flows.write_port at hwp
  obtain ⟨_, _, w1⟩ := Library.bind_ok_inv hwp
  obtain ⟨y1, hy1, w2⟩ := Library.bind_ok_inv w1
  have h1' := glue_flows_put_b0 y a pt y1 ha hy1
  cases s with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at w2; obtain rfl := Library.ok_inj w2; exact h1'
  | true => simp only [↓reduceIte] at w2; exact (glue_flows_amend_b0 y1 cs _ _ y' hcs w2).trans h1'

private theorem glue_flows_write_addresses_b0 (x : Slice U8) (a b : fictionet_core.addresses.Address)
    (res : (U16 × U16) × Slice U8) (hwa : flows.write_addresses x a b = ok res) :
    res.2.val[0]! = x.val[0]! := by
  unfold flows.write_addresses at hwa
  cases a <;> cases b
  · obtain ⟨_, _, h1'⟩ := Library.bind_ok_inv hwa; obtain ⟨_, _, h2'⟩ := Library.bind_ok_inv h1'
    obtain ⟨⟨_, _⟩, hm1, h3'⟩ := Library.bind_ok_inv h2'; simp only [Std.uncurry_apply_pair] at h3'
    obtain ⟨_, _, h4'⟩ := Library.bind_ok_inv h3'; obtain ⟨_, _, h5'⟩ := Library.bind_ok_inv h4'
    obtain ⟨⟨_, _⟩, hm2, h6'⟩ := Library.bind_ok_inv h5'; simp only [Std.uncurry_apply_pair] at h6'
    obtain ⟨_, _, h7'⟩ := Library.bind_ok_inv h6'; obtain ⟨_, _, h8'⟩ := Library.bind_ok_inv h7'
    obtain ⟨_, _, h9'⟩ := Library.bind_ok_inv h8'; obtain ⟨_, _, h10'⟩ := Library.bind_ok_inv h9'
    obtain ⟨p3, hp3, h11'⟩ := Library.bind_ok_inv h10'; obtain rfl := Library.ok_inj h11'
    exact (glue_flows_amend_b0 _ _ _ _ _ (by scalar_tac) hp3).trans
      ((glue_flows_idx_ge1_b0 _ _ _ _ _ _ (by scalar_tac) hm2).trans
        (glue_flows_idx_ge1_b0 _ _ _ _ _ _ (by scalar_tac) hm1))
  · obtain rfl := Library.ok_inj hwa; rfl
  · obtain rfl := Library.ok_inj hwa; rfl
  · obtain ⟨_, _, h1'⟩ := Library.bind_ok_inv hwa; obtain ⟨_, _, h2'⟩ := Library.bind_ok_inv h1'
    obtain ⟨⟨_, _⟩, hm1, h3'⟩ := Library.bind_ok_inv h2'; simp only [Std.uncurry_apply_pair] at h3'
    obtain ⟨_, _, h4'⟩ := Library.bind_ok_inv h3'; obtain ⟨_, _, h5'⟩ := Library.bind_ok_inv h4'
    obtain ⟨⟨_, _⟩, hm2, h6'⟩ := Library.bind_ok_inv h5'; simp only [Std.uncurry_apply_pair] at h6'
    obtain ⟨_, _, h7'⟩ := Library.bind_ok_inv h6'; obtain ⟨_, _, h8'⟩ := Library.bind_ok_inv h7'
    obtain ⟨_, _, h9'⟩ := Library.bind_ok_inv h8'; obtain ⟨_, _, h10'⟩ := Library.bind_ok_inv h9'
    obtain rfl := Library.ok_inj h10'
    exact (glue_flows_idx_ge1_b0 _ _ _ _ _ _ (by scalar_tac) hm2).trans
      (glue_flows_idx_ge1_b0 _ _ _ _ _ _ (by scalar_tac) hm1)

private theorem glue_flows_hlen : Flows.HeaderLenSpec := fun p h0 => by
  obtain ⟨hl, hok, heq, _⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec p h0)
  exact ⟨hl, hok, heq⟩

private theorem glue_flows_same_family : Flows.SameFamilySpec := fun a b => by
  unfold kinds.same_family Flows.SameFamily
  cases a <;> cases b
  · exact ⟨true, rfl, ⟨fun _ => Or.inl ⟨_, _, rfl, rfl⟩, fun _ => rfl⟩⟩
  · exact ⟨false, rfl, ⟨(fun h => nomatch h), fun h => by rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h⟩⟩
  · exact ⟨false, rfl, ⟨(fun h => nomatch h), fun h => by rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h⟩⟩
  · exact ⟨true, rfl, ⟨fun _ => Or.inr ⟨_, _, rfl, rfl⟩, fun _ => rfl⟩⟩

/-- `flows.write` preserves both `p.length` and byte 0 `p.val[0]!` whenever `p.length ≤ 65575`. -/
theorem flows_write_len_b0 (p0 : Slice U8) (flow : flows.Flow)
    (r0 : core.result.Result Unit rules.Refusal) (p1 : Slice U8)
    (hmax : p0.length ≤ 65575) (hw : flows.write p0 flow = ok (r0, p1)) :
    p1.length = p0.length ∧ p1.val[0]! = p0.val[0]! := by
  have hmax18 : p0.length + 18 ≤ Usize.max := by
    have : 65600 ≤ Usize.max := by scalar_tac
    omega
  have hlen : p1.length = p0.length := by
    obtain ⟨⟨_, p'⟩, hw', hwl⟩ := Flows.write_ok glue_flows_hlen
      glue_flows_same_family Effect.Kinds.same_ok p0 flow hmax18
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hw.symm.trans hw')); exact hwl
  refine ⟨hlen, ?_⟩
  unfold flows.write at hw
  obtain ⟨rm, hms, h1⟩ := Library.bind_ok_inv hw
  cases rm with
  | Err _ =>
    obtain ⟨_, hbr, h1a⟩ := Library.bind_ok_inv h1
    unfold core.result.Result.Insts.CoreOpsTry.branch at hbr
    obtain rfl := Library.ok_inj hbr
    obtain ⟨_, _, h1b⟩ := Library.bind_ok_inv h1a
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1b); rfl
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h1
    obtain ⟨⟨at_, upper⟩, hspk, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨new, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨atS, upS⟩, hspkS, hspPost⟩ := Library.ok_of_spec (Flows.speaker_spec glue_flows_hlen p0)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hspk.symm.trans hspkS))
    by_cases hat0 : at_ = 0#usize
    · rw [ite_eq_left hat0] at h3
      have hup : Flows.UpperValid p0 upper := hspPost.said_valid p0 (by simp [hat0])
      unfold flows.write_direct at h3
      obtain ⟨rp, hrp, wd1⟩ := Library.bind_ok_inv h3
      obtain ⟨rpS, hrpS, hpoS⟩ := Library.ok_of_spec (Flows.ports_of_spec p0 upper hup)
      obtain rfl := Library.ok_inj (hrp.symm.trans hrpS)
      cases rp with
      | Err _ =>
        obtain ⟨_, hbr, wd1a⟩ := Library.bind_ok_inv wd1
        unfold core.result.Result.Insts.CoreOpsTry.branch at hbr
        obtain rfl := Library.ok_inj hbr
        obtain ⟨_, _, wd1b⟩ := Library.bind_ok_inv wd1a
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd1b); rfl
      | Ok opt =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at wd1
        cases upper with
        | Hidden | Elsewhere _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd1); rfl
        | Here pr at2 =>
          cases opt with
          | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd1); rfl
          | some ports =>
            have hat20 : 20 ≤ at2.val := by rcases hup with ⟨_, h20, _, _⟩ | ⟨_, h40, _, _⟩ <;> omega
            obtain ⟨pr', at_', hEq, hpb⟩ := hpoS
            obtain ⟨hprEq, hatEq⟩ := flows.Upper.Here.inj hEq
            subst pr'; subst at_'
            obtain ⟨wa, hwa, wd4⟩ := Library.bind_ok_inv wd1
            obtain ⟨cs, hcs, wd5⟩ := Library.bind_ok_inv wd4
            have hcs20 : 20 ≤ cs.val := by
              split at hcs <;> (have := Library.add_val hcs; omega)
            obtain ⟨_, _, wd6⟩ := Library.bind_ok_inv wd5
            obtain ⟨isSum, _, wd7⟩ := Library.bind_ok_inv wd6
            obtain ⟨p2, hp2, wd8⟩ := Library.bind_ok_inv wd7
            have hp2_0 : p2.val[0]! = wa.2.val[0]! := by
              split at hp2
              · exact glue_flows_amend_b0 wa.2 cs _ _ p2 (by omega) hp2
              · obtain rfl := Library.ok_inj hp2; rfl
            obtain ⟨p3, hp3, wd9⟩ := Library.bind_ok_inv wd8
            have hp3_0 : p3.val[0]! = p2.val[0]! := by
              cases ports with
              | Both a =>
                obtain ⟨ha, _⟩ := hpb; subst a
                obtain ⟨p4, hp4, h1'⟩ := Library.bind_ok_inv hp3
                obtain ⟨a2, ha2, h2'⟩ := Library.bind_ok_inv h1'
                have h2u : (2#usize : Usize).val = 2 := by decide
                have ha2v : a2.val = at2.val + 2 := by have := Library.add_val ha2; omega
                exact (glue_flows_write_port_b0 p4 a2 _ isSum cs p3 (by omega) (by omega) h2').trans
                  (glue_flows_write_port_b0 p2 at2 _ isSum cs p4 (by omega) (by omega) hp4)
              | Source a => obtain ⟨ha, _⟩ := hpb; exact glue_flows_write_port_b0 p2 a _ isSum cs p3 (by omega) (by omega) hp3
              | Destination a => obtain ⟨ha, _⟩ := hpb; exact glue_flows_write_port_b0 p2 a _ isSum cs p3 (by omega) (by omega) hp3
            have hp1_0 : p1.val[0]! = p3.val[0]! := by
              split at wd9
              · obtain ⟨_, _, wd10⟩ := Library.bind_ok_inv wd9
                split at wd10
                · obtain ⟨p4, hp4, wd11⟩ := Library.bind_ok_inv wd10
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd11)
                  exact glue_flows_put_b0 p3 cs _ p4 (by omega) hp4
                · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd10); rfl
              · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd9); rfl
            exact hp1_0.trans (hp3_0.trans (hp2_0.trans (glue_flows_write_addresses_b0 p0 _ _ wa hwa)))
    · rw [ite_eq_right hat0] at h3
      have hposAt : 0 < at_.val := by have : at_.val ≠ 0 := fun hz => hat0 (UScalar.eq_of_val_eq hz); omega
      obtain ⟨h20p, h28⟩ := hspPost.outer_ge hposAt
      obtain ⟨⟨src, dst⟩, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨⟨quoted, qback⟩, hqmut, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨⟨r1, q1⟩, _, h7⟩ := Library.bind_ok_inv h6
      have hqb0 : (qback q1).val[0]! = p0.val[0]! := by
        simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at hqmut
        split at hqmut
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hqmut)
          simp [Slice.from_val, List.getElem!_eq_getElem?_getD,
            List.setSlice!_getElem?_prefix p0.val q1.val at_.val 0 (by omega)]
        · simp at hqmut
      cases r1 with
      | Err _ =>
        obtain ⟨_, hbr, h7a⟩ := Library.bind_ok_inv h7
        obtain rfl := Library.ok_inj hbr
        obtain ⟨_, _, h7b⟩ := Library.bind_ok_inv h7a
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h7b); exact hqb0
      | Ok u1 =>
        cases u1
        obtain ⟨_, hbr, h7a⟩ := Library.bind_ok_inv h7
        obtain rfl := Library.ok_inj hbr
        obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7a
        obtain ⟨cs, hcs, h9⟩ := Library.bind_ok_inv h8
        have hcs1 : 1 ≤ cs.val := by
          have := Library.sub_val hcs
          have h6u : (6#usize : Usize).val = 6 := by decide
          have hle : at_.val ≤ p0.length := hspPost.at_le
          have h20a : 20 ≤ at_.val := by
            by_cases hlt : at_.val < p0.length
            · have h28' : 28 ≤ at_.val := h28 hlt; omega
            · omega
          omega
        obtain ⟨p2, hp2, h10⟩ := Library.bind_ok_inv h9
        obtain ⟨⟨⟨_, _⟩, p3⟩, hwa, h11⟩ := Library.bind_ok_inv h10
        obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
        obtain ⟨_, _, h13⟩ := Library.bind_ok_inv h12
        have hp30 : p3.val[0]! = p0.val[0]! :=
          (glue_flows_write_addresses_b0 p2 src dst _ hwa).trans
            ((glue_flows_amend_b0 (qback q1) cs _ _ p2 hcs1 hp2).trans hqb0)
        split at h13
        · obtain ⟨p4, hp4, h14⟩ := Library.bind_ok_inv h13
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h14)
          exact (glue_flows_amend_b0 p3 cs _ _ p4 hcs1 hp4).trans hp30
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h13); exact hp30

/-! ## 3. `message.answer_echo` preserves length and sets byte 0 cleanly -/

/-- `message.answer_echo` preserves `p.length`; for IPv4 (`22 ≤ p.length ≤ 65535`)
it writes a plain 20-byte IPv4 header (`p'.val[0]! = 69#u8`); for IPv6 it
preserves `p'.val[0]!.val / 16 ≠ 4` whenever `p.val[0]!.val / 16 ≠ 4`. -/
theorem answer_echo_len_b0 (p p' : Slice U8) (me : fictionet_core.addresses.Address)
    (id : U16)
    (h4 : (∃ a, me = .V4 a) → 22 ≤ p.length ∧ p.length ≤ 65535)
    (h6 : (∃ a, me = .V6 a) → 40 ≤ p.length → 42 ≤ p.length)
    (hae : message.answer_echo p me id = ok p') :
    p'.length = p.length ∧
    (∀ a4, me = .V4 a4 → p'.val[0]! = 69#u8) ∧
    (∀ a6, me = .V6 a6 → p.val[0]!.val / 16 ≠ 4 → p'.val[0]!.val / 16 ≠ 4) := by
  have hlen : p'.length = p.length := by
    obtain ⟨p0, hp0, hpl0⟩ := Library.ok_of_spec (Effect.Message.answer_echo_spec p me id (fun h => (h4 h).1) h6)
    obtain rfl := Library.ok_inj (hae.symm.trans hp0); exact hpl0
  refine ⟨hlen, fun a4 hme => ?_, fun a6 hme hne4 => ?_⟩
  · subst hme
    obtain ⟨hp22, hmax⟩ := h4 ⟨a4, rfl⟩
    unfold message.answer_echo at hae
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hae
    simp only [Std.lift, Std.bind_ok] at h1
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨_, p1⟩, hw4, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨_, p1'⟩, hw4', _, _, t1, t0, i1, i0, f1, f0, c0, c1, S, D, hval1, _⟩ :=
      Library.ok_of_spec (Ipv4Write.write_spec p _ (by omega) hmax)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hw4.symm.trans hw4'))
    have hp1_b0 : p1.val[0]! = 69#u8 := by rw [hval1]; simp [Ipv4Encode.hdrList]
    obtain ⟨⟨_, back⟩, hm, h4'⟩ := Library.bind_ok_inv h3
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4'
    obtain ⟨_, _, h6'⟩ := Library.bind_ok_inv h5
    obtain ⟨⟨_, msg3⟩, _, h7⟩ := Library.bind_ok_inv h6'
    obtain rfl := Library.ok_inj h7
    have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
      unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at hm
    split at hm
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hm)
      rw [← hp1_b0]
      simp [Slice.from_val, List.getElem!_eq_getElem?_getD,
        List.setSlice!_getElem?_prefix p1.val msg3.val fictionet_proto_ip.ipv4.HEADER_MIN.val 0 (by omega)]
    · simp at hm
  · subst hme
    unfold message.answer_echo at hae
    obtain ⟨o, _, h1⟩ := Library.bind_ok_inv hae
    cases o with
    | none => obtain rfl := Library.ok_inj h1; exact hne4
    | some hdr =>
      simp only [Std.lift, Std.bind_ok] at h1
      obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨i1, _, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨_, _, h4'⟩ := Library.bind_ok_inv h3
      obtain ⟨i3, _, h5⟩ := Library.bind_ok_inv h4'
      obtain ⟨o1, _, h6'⟩ := Library.bind_ok_inv h5
      obtain ⟨⟨okF, p1⟩, hw6, h7⟩ := Library.bind_ok_inv h6'
      obtain ⟨⟨okF', p1'⟩, hw6', hsp6⟩ :=
        Library.ok_of_spec (Ipv6Write.ipv6_header_write defaultV6Cfg p { o1 with traffic_class := i1 ||| i3 })
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hw6.symm.trans hw6'))
      have hp1_ne4 : p1.val[0]!.val / 16 ≠ 4 := by
        cases okF with
        | false => dsimp only at hsp6; rw [hsp6.1]; exact hne4
        | true =>
          dsimp only at hsp6
          obtain ⟨h40, _, _, hlen1, _, hv6, _⟩ := hsp6
          have hpos : 0 < p1.val.length := by simpa [Slice.length] using (by omega : 0 < p1.length)
          unfold FictionetSpec.Ip.v6Version FictionetSpec.Ip.byteAt at hv6
          rw [List.getElem?_map, List.getElem?_eq_getElem hpos] at hv6
          simp only [Option.map_some, Option.getD_some, getElem!_pos p1.val 0 hpos] at hv6 ⊢
          have hv6' : p1.val[0].val / 16 = 6 := hv6
          omega
      obtain ⟨⟨_, back⟩, hm, h8⟩ := Library.bind_ok_inv h7
      obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
      obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
      obtain ⟨⟨_, msg3⟩, _, h11⟩ := Library.bind_ok_inv h10
      obtain rfl := Library.ok_inj h11
      have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
        unfold fictionet_proto_ip.ipv6.HEADER; rfl
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at hm
      split at hm
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hm)
        simpa [Slice.from_val, List.getElem!_eq_getElem?_getD,
          List.setSlice!_getElem?_prefix p1.val msg3.val fictionet_proto_ip.ipv6.HEADER.val 0 (by omega)] using hp1_ne4
      · simp at hm

end RouterProofs.Top
