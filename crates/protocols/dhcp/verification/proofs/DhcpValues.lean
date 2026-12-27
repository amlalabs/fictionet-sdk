import DhcpRead

/-! # The values the translation reads from a payload

`crates/protocols/dhcp/src/dhcp.rs` reads the parts of a message that stay in the
payload with four functions: `option` (one code's value, its instances
joined over the options field, 'file' and 'sname'; RFC 2131 §4.1, RFC 3396
§5, §7), `chaddr`, `sname` and `file` (RFC 2131 Figure 1, Table 1). This
file proves each translated function against the spec:

* `next_spec`: `next` reads what the spec's `scan` reads at a position;
* `gather_spec`: `gather` writes the spec's joined value (`collect`) of one
  area after the value gathered so far;
* `option_spec`: `option` returns the spec's joined value over the three
  areas, in the order of interpretation;
* `chaddr_spec`, `text_spec`: the fixed fields are the spec's octets.

Nothing here computes a value with the spec's `scan` or `collect`: they
appear only as what the translated results are proved equal to. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_dhcp CodecInputProofs DhcpArea DhcpSpecFacts DhcpRead

namespace DhcpValues

/-! ## Parts of a payload -/

/-- The spec's octets of `l[i..j]`. -/
def area (l : List U8) (i j : Nat) : Dhcp.Bytes := (l.slice i j).map ofW

theorem slice_nil (l : List U8) (i j : Nat) (h : j ≤ i) : l.slice i j = [] := by
  simp [List.slice, Nat.sub_eq_zero_of_le h]

theorem slice_length (l : List U8) (i j : Nat) (h : j ≤ l.length) :
    (l.slice i j).length = j - i := by
  simp only [List.slice, List.length_take, List.length_drop]
  omega

theorem slice_cons (l : List U8) (i j : Nat) (hi : i < j) (hj : j ≤ l.length) :
    l.slice i j = l[i]'(by omega) :: l.slice (i + 1) j := by
  unfold List.slice
  rw [drop_cons l i (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
  have hk' : j - (i + 1) = k := by omega
  rw [hk, List.take_succ_cons, hk']

theorem slice_take (l : List U8) (i j n : Nat) (h : i + n ≤ j) :
    (l.slice i j).take n = l.slice i (i + n) := by
  unfold List.slice
  rw [List.take_take]
  congr 1
  omega

theorem slice_drop (l : List U8) (i j n : Nat) :
    (l.slice i j).drop n = l.slice (i + n) j := by
  unfold List.slice
  rw [List.drop_take, List.drop_drop]
  congr 1
  omega

theorem area_length (l : List U8) (i j : Nat) (h : j ≤ l.length) :
    (area l i j).length = j - i := by
  simp [area, slice_length l i j h]

theorem area_nil (l : List U8) (i j : Nat) (h : j ≤ i) : area l i j = [] := by
  simp [area, slice_nil l i j h]

theorem area_cons (l : List U8) (i j : Nat) (hi : i < j) (hj : j ≤ l.length) :
    area l i j = ofW (l[i]'(by omega)) :: area l (i + 1) j := by
  simp [area, slice_cons l i j hi hj]

theorem area_take (l : List U8) (i j n : Nat) (h : i + n ≤ j) :
    (area l i j).take n = area l i (i + n) := by
  simp [area, ← List.map_take, slice_take l i j n h]

theorem area_drop (l : List U8) (i j n : Nat) :
    (area l i j).drop n = area l (i + n) j := by
  simp [area, ← List.map_drop, slice_drop l i j n]

/-- A range of a slice, read. -/
theorem range_index (s : Slice U8) (a b : Usize) (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ s.val.length) :
    ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := a, «end» := b } = ok r ∧ r.val = s.val.slice a.val b.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · exact ⟨_, rfl, by simp⟩
  · rename_i hn
    exact absurd ⟨(UScalar.le_equiv _ _).mpr h1, h2⟩ hn

/-- A range of a slice, to be written: what is put back replaces the range. -/
theorem range_index_mut (s : Slice U8) (a b : Usize) (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ s.val.length) :
    ∃ r back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := a, «end» := b } = ok (r, back) ∧ r.val = s.val.slice a.val b.val ∧
      ∀ s' : Slice U8, (back s').val = List.setSlice! s.val a.val s'.val := by
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  split
  · exact ⟨_, _, rfl, by simp, fun s' => by simp⟩
  · rename_i hn
    exact absurd ⟨(UScalar.le_equiv _ _).mpr h1, h2⟩ hn

/-! ## One option -/

/-- `next` reads what the spec's `scan` reads at `pos` in the area that
ends at `stop`: nothing more, a pad, or one option and its value. -/
theorem next_spec (bytes : Slice U8) (pos stop : Usize) (hstop : stop.val ≤ bytes.val.length) :
    ∃ r, dhcp.next bytes pos stop = ok r ∧
      match r with
      | .Stop => (Dhcp.scan (area bytes.val pos.val stop.val)).insts = []
      | .Pad => pos.val < stop.val ∧
          Dhcp.scan (area bytes.val pos.val stop.val) =
            Dhcp.scan (area bytes.val (pos.val + 1) stop.val)
      | .Instance c v n => v.val = pos.val + 2 ∧ v.val + n.val ≤ stop.val ∧ n.val < 256 ∧
          (Dhcp.scan (area bytes.val pos.val stop.val)).insts =
            (ofW c, area bytes.val v.val (v.val + n.val)) ::
              (Dhcp.scan (area bytes.val (v.val + n.val) stop.val)).insts := by
  unfold dhcp.next
  by_cases hge : pos ≥ stop
  · simp only [hge, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have hle : stop.val ≤ pos.val := by scalar_tac
    simp only [area_nil _ _ _ hle, scan_nil]
  · have hlt : pos.val < stop.val := by scalar_tac
    have hin : pos.val < bytes.val.length := by omega
    simp only [hge, ↓reduceIte, idx bytes pos hin, bind_ok]
    have hcons := area_cons bytes.val pos.val stop.val hlt hstop
    by_cases h0 : bytes.val[pos.val] = 0#u8
    · simp only [h0, ↓reduceIte]
      refine ⟨_, rfl, hlt, ?_⟩
      rw [hcons, (ofW_zero _).mpr h0, scan_pad]
    simp only [h0, ↓reduceIte]
    by_cases h255 : bytes.val[pos.val] = 255#u8
    · simp only [h255, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [hcons, (ofW_end _).mpr h255, scan_end]
    simp only [h255, ↓reduceIte]
    have hx0 : ofW bytes.val[pos.val] ≠ 0 := fun h => h0 ((ofW_zero _).mp h)
    have hx255 : ofW bytes.val[pos.val] ≠ 255 := fun h => h255 ((ofW_end _).mp h)
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := stop) (y := pos) (by scalar_tac))
    simp only [hi, bind_ok]
    have hiv' : i.val = stop.val - pos.val := by omega
    by_cases h2 : i < 2#usize
    · simp only [h2, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      have hone : stop.val ≤ pos.val + 1 := by scalar_tac
      rw [hcons, area_nil _ _ _ hone, scan_cut _ hx0 hx255]
    · simp only [h2, ↓reduceIte]
      have hlt1 : pos.val + 1 < stop.val := by scalar_tac
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have hi1v' : i1.val = pos.val + 1 := by scalar_tac
      have hi1l : i1.val < bytes.val.length := by omega
      simp only [hi1, bind_ok, idx bytes i1 hi1l, lift]
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := i) (y := 2#usize) (by scalar_tac))
      have hi3v' : i3.val = stop.val - pos.val - 2 := by scalar_tac
      simp only [hi3, bind_ok]
      have hcons1 : area bytes.val (pos.val + 1) stop.val =
          ofW bytes.val[i1.val] :: area bytes.val (pos.val + 2) stop.val := by
        have := area_cons bytes.val (pos.val + 1) stop.val hlt1 hstop
        simpa only [hi1v'] using this
      have hdata : (area bytes.val (pos.val + 2) stop.val).length = stop.val - (pos.val + 2) :=
        area_length _ _ _ hstop
      have hlen : (ofW bytes.val[i1.val]).toNat = bytes.val[i1.val].val := ofW_toNat _
      by_cases h3 : i3 < UScalar.cast .Usize bytes.val[i1.val]
      · simp only [h3, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        have hshort : i3.val < bytes.val[i1.val].val := by
          have : i3.val < (UScalar.cast .Usize bytes.val[i1.val] : Usize).val := h3
          rwa [cast_val] at this
        have hno : ¬ (ofW bytes.val[i1.val]).toNat ≤
            (area bytes.val (pos.val + 2) stop.val).length := by rw [hlen, hdata]; omega
        rw [hcons, hcons1, scan_option _ _ _ hx0 hx255]
        simp only [hno, ↓reduceIte]
      · simp only [h3, ↓reduceIte]
        have hfit : bytes.val[i1.val].val ≤ i3.val := by
          have : ¬ i3.val < (UScalar.cast .Usize bytes.val[i1.val] : Usize).val := h3
          rw [cast_val] at this
          omega
        obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
        have hi4v' : i4.val = pos.val + 2 := by omega
        simp only [hi4, bind_ok]
        refine ⟨_, rfl, hi4v', ?_, by rw [cast_val]; exact u8_lt _, ?_⟩
        · rw [cast_val]; omega
        · have hyes : (ofW bytes.val[i1.val]).toNat ≤
              (area bytes.val (pos.val + 2) stop.val).length := by rw [hlen, hdata]; omega
          rw [hcons, hcons1, scan_option _ _ _ hx0 hx255]
          simp only [hyes, ↓reduceIte]
          simp only [hlen, cast_val, hi4v']
          rw [area_take _ _ _ _ (by omega), area_drop]

#print axioms next_spec

/-! ## One value, gathered -/

/-- `found` and the front of `out` hold the joined value `o`: an instance
came exactly when `o` is a value, and its octets are the first `found.len`
of `out`. -/
structure Holds (found : dhcp.Gathered) (out : Slice U8) (o : Option Dhcp.Bytes) : Prop where
  fits : found.fits = true
  seen : found.seen = o.isSome
  room : found.len.val ≤ out.val.length
  value : (out.val.take found.len.val).map ofW = o.getD []

theorem holds_len {found : dhcp.Gathered} {out : Slice U8} {o : Option Dhcp.Bytes}
    (h : Holds found out o) : found.len.val = (o.getD []).length := by
  have := congrArg List.length h.value
  simp only [List.length_map, List.length_take] at this
  have := h.room
  omega

theorem take_setSlice (s s' : List U8) (i : Nat) (h : i + s'.length ≤ s.length) :
    (s.setSlice! i s').take (i + s'.length) = s.take i ++ s' := by
  unfold List.setSlice!
  have hmin : min s'.length (s.length - i) = s'.length := by omega
  simp only [hmin, List.take_length]
  exact List.take_left' (by simp; omega)

/-- `keep` writes one more instance after the value gathered so far. -/
theorem keep_spec (bytes : Slice U8) (pos n : Usize) (out : Slice U8) (found : dhcp.Gathered)
    (o : Option Dhcp.Bytes) (h : Holds found out o)
    (hpos : pos.val + n.val ≤ bytes.val.length)
    (hroom : found.len.val + n.val ≤ out.val.length) :
    ∃ found' out', dhcp.keep bytes pos n out found = ok (found', out') ∧
      out'.val.length = out.val.length ∧
      Holds found' out' (joinO o (some (area bytes.val pos.val (pos.val + n.val)))) := by
  unfold dhcp.keep
  have hb := bytes.property
  have ho := out.property
  simp only [h.fits, ↓reduceIte]
  have hgt : ¬ found.len > Slice.len out := by scalar_tac
  simp only [hgt, ↓reduceIte]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len out) (y := found.len) (by scalar_tac))
  have hi2v' : i2.val = out.val.length - found.len.val := by scalar_tac
  simp only [hi2, bind_ok]
  have hlt : ¬ i2 < n := by scalar_tac
  simp only [hlt, ↓reduceIte]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := found.len) (y := n) (by scalar_tac))
  have hi3v' : i3.val = found.len.val + n.val := by omega
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
  have hi4v' : i4.val = pos.val + n.val := by omega
  obtain ⟨dst, back, hmut, hdst, hback⟩ := range_index_mut out found.len i3 (by omega) (by omega)
  obtain ⟨src, hsrc, hsrcv⟩ := range_index bytes pos i4 (by omega) (by omega)
  have hsl : src.val.length = n.val := by
    rw [hsrcv, slice_length _ _ _ (by omega)]; omega
  have hdl : dst.val.length = n.val := by
    rw [hdst, slice_length _ _ _ (by omega)]; omega
  obtain ⟨s2, hs2, hs2v⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dst src
      (by show dst.val.length = src.val.length; rw [hsl, hdl]))
  subst hs2v
  refine ⟨{ seen := true, len := i3, fits := true }, back s2, ?_,
    by rw [hback, List.length_setSlice!], ?_⟩
  · simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut
    simp only [Slice.index_SliceIndexRangeUsizeSliceInst] at hsrc
    simp [hi3, hmut, hi4, hsrc, hs2]
  refine ⟨rfl, by cases o <;> rfl, ?_, ?_⟩
  · show i3.val ≤ (back s2).val.length
    rw [hback, List.length_setSlice!]; omega
  · show ((back s2).val.take i3.val).map ofW = _
    have hts := take_setSlice out.val s2.val found.len.val (by rw [hsl]; omega)
    rw [hsl] at hts
    rw [hback, hi3v', hts, List.map_append, h.value, joinO_getD, hsrcv, hi4v']
    rfl

#print axioms keep_spec

/-- `keep` returns on every output and every state: an instance that does
not fit is counted and left out. -/
theorem keep_returns (bytes : Slice U8) (pos n : Usize) (out : Slice U8) (found : dhcp.Gathered)
    (hpos : pos.val + n.val ≤ bytes.val.length) :
    ∃ found' out', dhcp.keep bytes pos n out found = ok (found', out') ∧
      out'.val.length = out.val.length := by
  unfold dhcp.keep
  have hb := bytes.property
  have ho := out.property
  by_cases hf : found.fits = true
  swap
  · exact ⟨found, out, by simp [hf], rfl⟩
  simp only [hf, ↓reduceIte]
  by_cases hgt : found.len > Slice.len out
  · exact ⟨{ found with seen := true, fits := false }, out, by simp [hgt], rfl⟩
  simp only [hgt, ↓reduceIte]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len out) (y := found.len) (by scalar_tac))
  have hi2v' : i2.val = out.val.length - found.len.val := by scalar_tac
  have hle : found.len.val ≤ out.val.length := by scalar_tac
  simp only [hi2, bind_ok]
  by_cases hlt : i2 < n
  · exact ⟨{ found with seen := true, fits := false }, out, by simp [hlt], rfl⟩
  have hfit : found.len.val + n.val ≤ out.val.length := by scalar_tac
  simp only [hlt, ↓reduceIte]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := found.len) (y := n) (by scalar_tac))
  have hi3v' : i3.val = found.len.val + n.val := by omega
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
  have hi4v' : i4.val = pos.val + n.val := by omega
  obtain ⟨dst, back, hmut, hdst, hback⟩ := range_index_mut out found.len i3 (by omega) (by omega)
  obtain ⟨src, hsrc, hsrcv⟩ := range_index bytes pos i4 (by omega) (by omega)
  have hsl : src.val.length = n.val := by
    rw [hsrcv, slice_length _ _ _ (by omega)]; omega
  have hdl : dst.val.length = n.val := by
    rw [hdst, slice_length _ _ _ (by omega)]; omega
  obtain ⟨s2, hs2, hs2v⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dst src
      (by show dst.val.length = src.val.length; rw [hsl, hdl]))
  refine ⟨{ seen := true, len := i3, fits := true }, back s2, ?_,
    by rw [hback, List.length_setSlice!]⟩
  simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst] at hsrc
  simp [hi3, hmut, hi4, hsrc, hs2]

/-- `gather` returns on every area inside the payload, whatever the output
and whatever was gathered before. -/
theorem gather_loop_returns (bytes : Slice U8) (stop : Usize) (code : U8)
    (hstop : stop.val ≤ bytes.val.length) :
    ∀ (k : Nat) (pos : Usize) (out : Slice U8) (found : dhcp.Gathered),
      stop.val - pos.val ≤ k →
      ∃ found' out', dhcp.gather_loop bytes stop code out found pos true = ok (found', out') ∧
        out'.val.length = out.val.length := by
  intro k
  induction k with
  | zero =>
    intro pos out found hk
    obtain ⟨r, hr, hv⟩ := next_spec bytes pos stop hstop
    rw [dhcp.gather_loop]
    simp only [↓reduceIte, hr, bind_ok]
    cases r with
    | Stop =>
      simp only
      rw [dhcp.gather_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, rfl, rfl⟩
    | Pad => exact absurd hv.1 (by omega)
    | Instance c v n => exact absurd hv.2.1 (by omega)
  | succ k ih =>
    intro pos out found hk
    have hb := bytes.property
    obtain ⟨r, hr, hv⟩ := next_spec bytes pos stop hstop
    rw [dhcp.gather_loop]
    simp only [↓reduceIte, hr, bind_ok]
    cases r with
    | Stop =>
      simp only
      rw [dhcp.gather_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, rfl, rfl⟩
    | Pad =>
      simp only
      obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have hp1v' : p1.val = pos.val + 1 := by scalar_tac
      simp only [hp1, bind_ok]
      exact ih p1 out found (by omega)
    | Instance c v n =>
      obtain ⟨hvv, hvn, -⟩ := hv
      simp only
      obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := v) (y := n) (by scalar_tac))
      have hp1v' : p1.val = v.val + n.val := by omega
      by_cases hc : c = code
      · obtain ⟨f2, o2, hkeep, hl2⟩ := keep_returns bytes v n out found (by omega)
        obtain ⟨f3, o3, hrun, hl3⟩ := ih p1 o2 f2 (by omega)
        refine ⟨f3, o3, ?_, by rw [hl3, hl2]⟩
        simpa [hc, hkeep, hp1] using hrun
      · obtain ⟨f3, o3, hrun, hl3⟩ := ih p1 out found (by omega)
        refine ⟨f3, o3, ?_, hl3⟩
        simpa [hc, hp1] using hrun

#print axioms gather_loop_returns

theorem ofW_inj (a b : U8) : ofW a = ofW b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toW h, fun h => h ▸ rfl⟩

/-- `gather` over the area from `pos` to `stop`: it writes the spec's
joined value of `code` in that area after the value gathered so far. -/
theorem gather_loop_spec (bytes : Slice U8) (stop : Usize) (code : U8)
    (hstop : stop.val ≤ bytes.val.length) :
    ∀ (k : Nat) (pos : Usize) (out : Slice U8) (found : dhcp.Gathered) (o : Option Dhcp.Bytes),
      stop.val - pos.val ≤ k → pos.val ≤ stop.val → Holds found out o →
      ((joinO o (Dhcp.collect (Dhcp.scan (area bytes.val pos.val stop.val)).insts
        (ofW code))).getD []).length ≤ out.val.length →
      ∃ found' out', dhcp.gather_loop bytes stop code out found pos true = ok (found', out') ∧
        out'.val.length = out.val.length ∧
        Holds found' out'
          (joinO o (Dhcp.collect (Dhcp.scan (area bytes.val pos.val stop.val)).insts
            (ofW code))) := by
  intro k
  induction k with
  | zero =>
    intro pos out found o hk hle h _
    obtain ⟨r, hr, hv⟩ := next_spec bytes pos stop hstop
    have hnil : (Dhcp.scan (area bytes.val pos.val stop.val)).insts = [] := by
      rw [area_nil _ _ _ (by omega), scan_nil]
    rw [dhcp.gather_loop]
    simp only [↓reduceIte, hr, bind_ok]
    cases r with
    | Stop =>
      simp only
      rw [dhcp.gather_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [hnil]
      simpa [Dhcp.collect] using h
    | Pad => exact absurd hv.1 (by omega)
    | Instance c v n => exact absurd hv.2.1 (by omega)
  | succ k ih =>
    intro pos out found o hk hle h hroom
    have hb := bytes.property
    obtain ⟨r, hr, hv⟩ := next_spec bytes pos stop hstop
    rw [dhcp.gather_loop]
    simp only [↓reduceIte, hr, bind_ok]
    cases r with
    | Stop =>
      simp only
      rw [dhcp.gather_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, _, rfl, rfl, ?_⟩
      have hv' : (Dhcp.scan (area bytes.val pos.val stop.val)).insts = [] := hv
      rw [hv']
      simpa [Dhcp.collect] using h
    | Pad =>
      obtain ⟨hlt, hsame⟩ := hv
      simp only
      obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have hp1v' : p1.val = pos.val + 1 := by scalar_tac
      simp only [hp1, bind_ok]
      rw [hsame] at hroom ⊢
      rw [← hp1v'] at hroom ⊢
      exact ih p1 out found o (by omega) (by omega) h hroom
    | Instance c v n =>
      obtain ⟨hvv, hvn, -, hinsts⟩ := hv
      simp only
      obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := v) (y := n) (by scalar_tac))
      have hp1v' : p1.val = v.val + n.val := by omega
      rw [hinsts, collect_cons] at hroom ⊢
      by_cases hc : c = code
      · have hcw : ofW c = ofW code := by rw [hc]
        simp only [hcw, ↓reduceIte] at hroom ⊢
        rw [← joinO_assoc] at hroom ⊢
        have hlen := holds_len h
        have hfit : found.len.val + n.val ≤ out.val.length := by
          have h1 := hroom
          rw [joinO_getD, joinO_getD] at h1
          simp only [Option.getD_some, List.length_append,
            area_length _ _ _ (by omega : v.val + n.val ≤ bytes.val.length)] at h1
          omega
        obtain ⟨f2, o2, hkeep, hl2, hh2⟩ := keep_spec bytes v n out found o h (by omega) hfit
        obtain ⟨f3, o3, hrun, hl3, hh3⟩ := ih p1 o2 f2 _ (by omega) (by omega) hh2
          (by rw [hl2, hp1v']; exact hroom)
        rw [hp1v'] at hh3
        refine ⟨f3, o3, ?_, by rw [hl3, hl2], hh3⟩
        simpa [hc, hkeep, hp1] using hrun
      · have hcw : ¬ ofW c = ofW code := fun e => hc ((ofW_inj _ _).mp e)
        simp only [hcw, ↓reduceIte] at hroom ⊢
        obtain ⟨f3, o3, hrun, hl3, hh3⟩ := ih p1 out found o (by omega) (by omega) h
          (by rw [hp1v']; exact hroom)
        rw [hp1v'] at hh3
        refine ⟨f3, o3, ?_, hl3, hh3⟩
        simpa [hc, hp1] using hrun

#print axioms gather_loop_spec

/-- A joined value is no longer than the area its instances are in. -/
theorem collect_length (k : UInt8) (n : Nat) : ∀ (a : Dhcp.Bytes), a.length ≤ n →
    ((Dhcp.collect (Dhcp.scan a).insts k).getD []).length ≤ a.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha
    cases a with
    | nil => simp [scan_nil, Dhcp.collect]
    | cons c rest =>
      by_cases h0 : c = 0
      · rw [h0, scan_pad]
        have := ih rest.length (by simp at ha; omega) rest (le_refl _)
        simp only [List.length_cons]; omega
      by_cases h255 : c = 255
      · rw [h255, scan_end]; simp [Dhcp.collect]
      cases rest with
      | nil => rw [scan_cut _ h0 h255]; simp [Dhcp.collect]
      | cons l data =>
        rw [scan_option _ _ _ h0 h255]
        split
        · rename_i hfit
          have hrec := ih (data.drop l.toNat).length (by simp at ha ⊢; omega)
            (data.drop l.toNat) (le_refl _)
          simp only [collect_cons]
          split
          · rw [joinO_getD]
            simp only [Option.getD_some, List.length_append, List.length_take, List.length_cons]
            simp only [List.length_drop] at hrec
            omega
          · simp only [List.length_cons]
            simp only [List.length_drop] at hrec
            omega
        · simp [Dhcp.collect]

/-- `gather` from nothing gathered or from an earlier area. -/
theorem gather_spec (bytes : Slice U8) (start stop : Usize) (code : U8) (out : Slice U8)
    (found : dhcp.Gathered) (o : Option Dhcp.Bytes)
    (hle : start.val ≤ stop.val) (hstop : stop.val ≤ bytes.val.length) (h : Holds found out o)
    (hroom : (o.getD []).length + (stop.val - start.val) ≤ out.val.length) :
    ∃ found' out', dhcp.gather bytes start stop code out found = ok (found', out') ∧
      out'.val.length = out.val.length ∧
      Holds found' out'
        (joinO o (Dhcp.collect (Dhcp.scan (area bytes.val start.val stop.val)).insts
          (ofW code))) := by
  refine gather_loop_spec bytes stop code hstop (stop.val - start.val) start out found o
    (le_refl _) hle h ?_
  rw [joinO_getD, List.length_append]
  have := collect_length (ofW code) _ (area bytes.val start.val stop.val) (le_refl _)
  rw [area_length _ _ _ hstop] at this
  omega

#print axioms gather_spec

/-- The instances of an area that is read only when `used`. -/
def fieldInsts (used : Bool) (l : List U8) (i j : Nat) : List (UInt8 × Dhcp.Bytes) :=
  if used then (Dhcp.scan (area l i j)).insts else []

/-- The joined value of an area is no longer than the area. -/
theorem field_length (used : Bool) (l : List U8) (i j : Nat) (k : UInt8) (h : j ≤ l.length) :
    ((Dhcp.collect (fieldInsts used l i j) k).getD []).length ≤ j - i := by
  unfold fieldInsts
  cases used
  · simp [Dhcp.collect]
  · have := collect_length k _ (area l i j) (le_refl _)
    rw [area_length _ _ _ h] at this
    simpa using this

/-- `gather_field`: an overloaded field gathered, or nothing more. -/
theorem gather_field_spec (bytes : Slice U8) (used : Bool) (start stop : Usize) (code : U8)
    (out : Slice U8) (found : dhcp.Gathered) (o : Option Dhcp.Bytes)
    (hle : start.val ≤ stop.val) (hstop : stop.val ≤ bytes.val.length) (h : Holds found out o)
    (hroom : (o.getD []).length + (stop.val - start.val) ≤ out.val.length) :
    ∃ found' out', dhcp.gather_field bytes used start stop code out found = ok (found', out') ∧
      out'.val.length = out.val.length ∧
      Holds found' out'
        (joinO o (Dhcp.collect (fieldInsts used bytes.val start.val stop.val) (ofW code))) := by
  unfold dhcp.gather_field fieldInsts
  cases used
  · refine ⟨found, out, by simp, rfl, ?_⟩
    simpa [Dhcp.collect] using h
  · simpa using gather_spec bytes start stop code out found o hle hstop h hroom

#print axioms gather_field_spec

theorem gather_field_returns (bytes : Slice U8) (used : Bool) (start stop : Usize) (code : U8)
    (out : Slice U8) (found : dhcp.Gathered) (hstop : stop.val ≤ bytes.val.length) :
    ∃ found' out', dhcp.gather_field bytes used start stop code out found = ok (found', out') := by
  unfold dhcp.gather_field
  cases used
  · exact ⟨found, out, by simp⟩
  · obtain ⟨f', o', h, -⟩ := gather_loop_returns bytes stop code hstop _ start out found (le_refl _)
    exact ⟨f', o', by simpa using h⟩

/-! ## The fixed fields -/

/-- `chaddr` is the 16 octets at 28. -/
theorem chaddr_spec (bytes : Slice U8) (hl : 44 ≤ bytes.val.length) :
    ∃ s, dhcp.chaddr bytes = ok s ∧ s.val.map ofW = Dhcp.slice (bytes.val.map ofW) 28 16 := by
  unfold dhcp.chaddr
  have h28 : dhcp.CHADDR_AT.val = 28 := chaddr_val
  have h44 : dhcp.SNAME_AT.val = 44 := sname_val
  obtain ⟨s, hs, hsv⟩ := range_index bytes dhcp.CHADDR_AT dhcp.SNAME_AT (by omega) (by omega)
  refine ⟨s, hs, ?_⟩
  rw [hsv, h28, h44]
  simp [Dhcp.slice, List.slice, List.map_take, List.map_drop]

/-- An octet of text: not NUL. -/
def isText (b : U8) : Bool := b != 0#u8

theorem text_has (b : U8) : dhcp.Text.Insts.Fictionet_codecAsciiClass.has b = ok (isText b) := rfl

theorem take_takeWhile (p : U8 → Bool) (l : List U8) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases hb : p b = true
    · simp [List.takeWhile, hb, ih]
    · simp [List.takeWhile, hb]

theorem takeWhile_wire (l : List U8) :
    (l.map ofW).takeWhile (· != 0) = (l.takeWhile isText).map ofW := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : (ofW b != 0) = isText b := by
      by_cases h : b = 0#u8
      · subst h; rfl
      · have hw : ofW b ≠ 0 := fun e => h ((ofW_zero b).mp e)
        have e1 : (ofW b != 0) = true := bne_iff_ne.mpr hw
        have e2 : isText b = true := bne_iff_ne.mpr h
        rw [e1, e2]
    simp only [List.map_cons, List.takeWhile, hb]
    cases isText b <;> simp [ih]

/-- `text` is the spec's text of the field at `start..stop`: the octets
before the first NUL (RFC 2131 Table 1). -/
theorem text_spec (bytes : Slice U8) (start stop : Usize) (hle : start.val ≤ stop.val)
    (hstop : stop.val ≤ bytes.val.length) :
    ∃ s, dhcp.text bytes start stop = ok s ∧
      s.val.map ofW = (area bytes.val start.val stop.val).takeWhile (· != 0) := by
  unfold dhcp.text
  obtain ⟨field, hfield, hfv⟩ := range_index bytes start stop hle hstop
  rw [hfield, bind_ok]
  obtain ⟨n, hn, hnv⟩ := leading_spec dhcp.Text.Insts.Fictionet_codecAsciiClass isText text_has
    field
  rw [hn, bind_ok]
  have hnl : n.val ≤ field.val.length := by
    rw [hnv]; exact (List.takeWhile_prefix _).length_le
  have hto : ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      field { «end» := n } = ok r ∧ r.val = field.val.take n.val := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    split
    · exact ⟨_, rfl, by simp [List.slice]⟩
    · rename_i hn'
      exact absurd hnl hn'
  obtain ⟨r, hr, hrv⟩ := hto
  refine ⟨r, hr, ?_⟩
  rw [hrv, hnv, cnt, take_takeWhile, hfv, area, takeWhile_wire]

#print axioms chaddr_spec
#print axioms text_spec

end DhcpValues
