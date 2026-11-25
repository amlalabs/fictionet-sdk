import DhcpOrder

/-! # The encoder never panics

The translated encoder returns (never `fail`s) on every input of the shape
its callers give it:

* `validate_options_total`: `validate_options` returns on every option list
  over a value buffer of at most 2^32 octets, valid or not: an entry outside
  the buffer, a repeated code or an invalid value is an `Err` it returns.
* `encode_message_total`: `encode_message` returns on every fixed part with
  no overload (`Overload::None`, which every reply of the server engine
  uses), every option list and every output buffer of at most 65507
  octets: options that do not fit the options field are an `Err NoRoom`.
* `order_reply_options_total`: `order_reply_options` returns on every
  parameter request list and every option list, keeping its length. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind DhcpEncode

namespace DhcpEncodeTotal

theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

theorem bind_ok₃ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  rw [bind_ok]; rfl

theorem idx_ok {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (h : i.val < n.val) :
    ∃ x, Array.index_usize a i = ok x := ⟨_, array_idx a i h⟩

theorem nlt {a b : Usize} (h : ¬ a < b) : b.val ≤ a.val := by
  have : ¬ a.val < b.val := fun h' => h ((UScalar.lt_equiv _ _).2 h')
  omega

theorem nle {a b : Usize} (h : ¬ a ≤ b) : b.val < a.val := by
  have : ¬ a.val ≤ b.val := fun h' => h ((UScalar.le_equiv _ _).2 h')
  omega

theorem length_of_valid (code : U8) (val : Slice U8) (k : Dhcp.Kind)
    (hk : Dhcp.kindOf (ofW code) = some k) (hroom : val.val.length + 35 ≤ Usize.max)
    (hv : dhcp.option_valid code val = ok true) : k.lengthOk val.val.length = true := by
  rw [option_valid_spec code val hroom, hk] at hv
  simp only [ok.injEq, Option.isSome_iff_exists] at hv
  obtain ⟨x, hx⟩ := hv
  unfold Dhcp.Kind.decode at hx
  rw [wire_length] at hx
  by_cases hl : k.lengthOk val.val.length
  · exact hl
  · simp [hl] at hx

theorem kind52 : Dhcp.kindOf (ofW 52#u8) = some .overload := rfl
theorem kind53 : Dhcp.kindOf (ofW 53#u8) = some .messageType := rfl
theorem kind1 : Dhcp.kindOf (ofW 1#u8) = some .subnetMask := rfl
theorem kind28 : Dhcp.kindOf (ofW 28#u8) = some .addr := rfl

/-- The total cost so far stays within `MAX_MESSAGE`. -/
theorem validate_one_option_total (fixed : dhcp.Fixed) (e : dhcp.OptionEntry)
    (values : Slice U8) (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions)
    (hvl : values.val.length ≤ 65507) (hacc : acc.total_cost.val ≤ 65507) :
    ∃ r seen' acc', dhcp.validate_one_option fixed e values seen acc = ok (r, seen', acc') ∧
      acc'.total_cost.val ≤ 65507 := by
  have hmax := usize_max_ge_2_32
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
  unfold dhcp.validate_one_option
  by_cases hc0 : ((e.code = 0#u8) || (e.code = 255#u8)) = true
  · simp only [hc0, ↓reduceIte]; exact ⟨_, _, _, rfl, hacc⟩
  simp only [hc0, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  set ci : Usize := UScalar.cast .Usize e.code
  have hci : ci.val = e.code.val := cast_val e.code
  have hci_lt : ci.val < 256 := by rw [hci]; exact u8_lt e.code
  obtain ⟨sb, hsb⟩ := idx_ok seen ci (by simp; omega)
  rw [hsb, bind_ok]
  cases sb
  swap
  · exact ⟨_, _, _, rfl, hacc⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨_, back, hmut, -, -⟩ := array_index_mut_ok seen ci (by simp; omega)
  rw [hmut, bind_ok₂]
  split
  · exact ⟨_, _, _, rfl, hacc⟩
  rename_i hst
  have hst' : e.start.val ≤ values.val.length := by
    have := nlt hst; simpa using this
  obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len values) (y := e.start) (by simpa using hst'))
  rw [hrem, bind_ok]
  split
  · exact ⟨_, _, _, rfl, hacc⟩
  rename_i hln
  have hremv' : rem.val = values.val.length - e.start.val := by simpa using hremv.1
  have hln' : e.len.val ≤ rem.val := nlt hln
  obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
  have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
  rw [hendp, bind_ok]
  obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
  have hval' : core.slice.index.SliceIndexRangeUsizeSlice.index
      { start := e.start, «end» := endp } values = ok val := hval
  rw [hval, bind_ok]
  have hval_len : val.val.length = e.len.val := by
    rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hroom : val.val.length + 35 ≤ Usize.max := by omega
  obtain ⟨b1, hv⟩ : ∃ b, dhcp.option_valid e.code val = ok b :=
    ⟨_, option_valid_spec e.code val hroom⟩
  rw [hv, bind_ok]
  cases b1
  · exact ⟨_, _, _, rfl, hacc⟩
  simp only [↓reduceIte]
  obtain ⟨cost, hcost, hcostv⟩ := min_tlv_cost_spec e.len (by
    have : minTlvCost e.len.val ≤ 3 * e.len.val + 2 := by unfold minTlvCost; split <;> omega
    omega)
  obtain ⟨remc, hremc, hremcv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := dhcp.MAX_MESSAGE) (y := acc.total_cost) (by rw [hmax65]; exact hacc))
  have hremcv' : remc.val = 65507 - acc.total_cost.val := by
    have h1 := hremcv.1; rw [hmax65] at h1; exact h1
  -- the tail every branch ends with: the cost check, then the sum
  have tail : ∀ (a : dhcp.ValidatedOptions) (sn : Array Bool 256#usize),
      a.total_cost = acc.total_cost →
      ∃ r seen' acc', (do
          let cost ← dhcp.min_tlv_cost e.len
          let i6 ← dhcp.MAX_MESSAGE - a.total_cost
          if cost > i6 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, sn, a)
          else
            let i7 ← a.total_cost + cost
            ok (core.result.Result.Ok (), sn, { a with total_cost := i7 })) =
          ok (r, seen', acc') ∧ acc'.total_cost.val ≤ 65507 := by
    intro a sn ha
    rw [hcost, bind_ok, ha, hremc, bind_ok]
    split
    · exact ⟨_, _, _, rfl, by rw [ha]; exact hacc⟩
    · rename_i hng
      have hng' : cost.val ≤ remc.val := nlt hng
      obtain ⟨tot, htot, htotv⟩ := Library.ok_of_spec
        (Usize.add_spec (x := acc.total_cost) (y := cost) (by scalar_tac))
      rw [htot, bind_ok]
      exact ⟨_, _, _, rfl, by simp only; omega⟩
  split
  · rename_i hc52
    have hl := length_of_valid e.code val .overload (by rw [hc52]; rfl) hroom hv
    have hl1 : val.val.length = 1 := by simpa [Dhcp.Kind.lengthOk] using hl
    obtain ⟨v0, hv0⟩ : ∃ x, Slice.index_usize val 0#usize = ok x :=
      ⟨_, slice_idx val 0#usize (by simp; omega)⟩
    obtain ⟨ov, hov⟩ : ∃ x, dhcp.overload_octet fixed.overload = ok x :=
      ⟨_, overload_octet_spec _⟩
    rw [hv0, bind_ok, hov, bind_ok]
    cases (v0 != ov)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact tail { acc with has_52 := true } _ rfl
    · simp only [↓reduceIte]
      exact ⟨_, _, _, rfl, hacc⟩
  · split
    · rename_i hc53
      have hl := length_of_valid e.code val .messageType (by rw [hc53]; rfl) hroom hv
      have hl1 : val.val.length = 1 := by simpa [Dhcp.Kind.lengthOk] using hl
      obtain ⟨v0, hv0⟩ : ∃ x, Slice.index_usize val 0#usize = ok x :=
        ⟨_, slice_idx val 0#usize (by simp; omega)⟩
      rw [hv0, bind_ok]
      obtain ⟨o, ho, -⟩ := DhcpDecode.of_spec v0
      rw [ho, bind_ok]
      cases o with
      | none => exact ⟨_, _, _, rfl, hacc⟩
      | some mt =>
        simp only
        have hfc : ∃ b, dhcp.MessageType.from_client mt = ok b := by cases mt <;> exact ⟨_, rfl⟩
        obtain ⟨b, hb⟩ := hfc
        rw [hb, bind_ok]
        cases (decide (fixed.header.op = 1#u8) != b)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tail { acc with has_53 := true } _ rfl
        · simp only [↓reduceIte]
          exact ⟨_, _, _, rfl, hacc⟩
    · split
      · rename_i hc1
        have hl := length_of_valid e.code val .subnetMask (by rw [hc1]; rfl) hroom hv
        have hl4 : val.val.length = 4 := by simpa [Dhcp.Kind.lengthOk] using hl
        obtain ⟨w, hw, -⟩ := be32_spec val 0#usize (by simp; omega)
        simp only [hw, bind_ok]
        exact tail { acc with mask := some w } _ rfl
      · split
        · rename_i hc28
          have hl := length_of_valid e.code val .addr (by rw [hc28]; rfl) hroom hv
          have hl4 : val.val.length = 4 := by simpa [Dhcp.Kind.lengthOk] using hl
          obtain ⟨w, hw, -⟩ := be32_spec val 0#usize (by simp; omega)
          simp only [hw, bind_ok]
          exact tail { acc with bcast := some w } _ rfl
        · simp only [bind_ok]
          exact tail acc _ rfl

theorem validate_options_loop_total (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (hvl : values.val.length ≤ 65507) :
    ∀ (n : Nat) (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i : Usize),
      options.val.length - i.val = n → acc.total_cost.val ≤ 65507 →
      ∃ r, dhcp.validate_options_loop fixed options values seen acc i = ok r := by
  intro n
  induction n with
  | zero =>
    intro seen acc i hn hacc
    rw [dhcp.validate_options_loop]
    have hnlt : ¬ (i < Slice.len options) := fun h => by
      have := (UScalar.lt_equiv _ _).1 h; simp at this; omega
    simp only [hnlt, ↓reduceIte]
    split
    · simp only [DhcpDecode.file_spec, DhcpDecode.sname_spec, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · rw [legal_broadcast_spec, bind_ok]
          split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | succ k ih =>
    intro seen acc i hn hacc
    rw [dhcp.validate_options_loop]
    have hlt : i < Slice.len options := (UScalar.lt_equiv _ _).2 (by simp; omega)
    have hil : i.val < options.val.length := by omega
    simp only [hlt, ↓reduceIte, slice_idx options i hil, bind_ok]
    obtain ⟨r, seen', acc', hr, hacc'⟩ :=
      validate_one_option_total fixed (options.val[i.val]'hil) values seen acc hvl hacc
    rw [hr, bind_ok₃]
    cases r with
    | Err e =>
      rw [Library.result_branch_err, bind_ok]
      simp only [Library.result_residual_same]
      exact ⟨_, rfl⟩
    | Ok u =>
      rw [Library.result_branch_ok, bind_ok]
      simp only
      have hmax : options.val.length ≤ Usize.max := options.property
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hi1, bind_ok]
      exact ih seen' acc' i1 (by simp at hi1v; omega) hacc'

/-- `validate_options` returns on every option list over at most 65507
value octets. -/
theorem validate_options_total (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (hvl : values.val.length ≤ 65507) :
    ∃ r, dhcp.validate_options fixed options values = ok r :=
  validate_options_loop_total fixed options values hvl _ _ _ 0#usize rfl (by simp)

/-- `encode_message` returns on a fixed part with no overload, every option
list over at most 65507 value octets, and an output of at most 65507
octets. -/
theorem encode_message_total (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hov : fixed.overload = .None) (hvl : values.val.length ≤ 65507)
    (hout : out.val.length ≤ 65507) :
    ∃ r, dhcp.encode_message fixed sname file options values out = ok r := by
  unfold dhcp.encode_message dhcp.encode_message_padded
  obtain ⟨r0, out1, hwf, hl1, -⟩ := write_fixed_spec fixed sname file out
  rw [hwf, bind_ok₂]
  cases r0 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact ⟨_, rfl⟩
  | Ok u =>
    simp only [Library.result_branch_ok, bind_ok]
    obtain ⟨tc, htc⟩ := validate_options_total fixed options values hvl
    rw [htc, bind_ok]
    cases tc with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
      exact ⟨_, rfl⟩
    | Ok tc =>
      obtain ⟨hval, htcv⟩ := validate_options_of_ok fixed options values tc htc
      simp only [Library.result_branch_ok, bind_ok]
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
      have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
      have hlim_not_gt : ¬ (Slice.len out1 > dhcp.MAX_MESSAGE) := by
        change ¬ (dhcp.MAX_MESSAGE.val < out1.val.length); omega
      simp only [hlim_not_gt, ↓reduceIte, bind_ok]
      split
      · exact ⟨_, rfl⟩
      rename_i hroom
      have hroom' : 240 < out1.val.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hroom
        have := hroom.1
        change ¬ (out1.val.length ≤ dhcp.MIN_MESSAGE.val) at this
        omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1)
        (y := dhcp.MIN_MESSAGE) (by change dhcp.MIN_MESSAGE.val ≤ out1.val.length; omega))
      have hi1v' : i1.val = out1.val.length - 240 := by
        have h1 := hi1v.1; change i1.val = out1.val.length - dhcp.MIN_MESSAGE.val at h1; omega
      obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize)
        (by scalar_tac))
      have hocv' : opt_cap.val = out1.val.length - 241 := by simp at hocv; omega
      rw [hi1, bind_ok, hoc, bind_ok]
      split
      · rename_i hdir
        have hdir' : tc.val ≤ opt_cap.val := (UScalar.le_equiv _ _).1 hdir
        obtain ⟨dlen, out2, hdirect, hdlenv, -⟩ :=
          emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
        rw [hdirect, bind_ok₂]
        have hng : ¬ (0#usize > dlen) := by
          intro h; have := (UScalar.lt_equiv _ _).1 h; simp at this
        simp only [hng, ↓reduceIte]
        exact ⟨_, rfl⟩
      · rename_i hdir
        have hdir' : opt_cap.val < tc.val := nle hdir
        rw [hov]
        simp only [dhcp.Overload.file, dhcp.Overload.sname, Bool.false_eq_true, ↓reduceIte,
          bind_ok]
        obtain ⟨need, hneed, hneedv⟩ := Library.ok_of_spec (Usize.sub_spec (x := tc)
          (y := opt_cap) (by omega))
        obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize)
          (y := 0#usize) (by scalar_tac))
        rw [hneed, bind_ok, hz, bind_ok]
        have hgt : need > z := by
          change z.val < need.val; simp at hneedv hzv; omega
        simp only [hgt, ↓reduceIte]
        split <;> exact ⟨_, rfl⟩

/-! ## `order_reply_options` -/

/-- One move of `order_reply_options`: when `code` was found at `idx`, move
it to `dst`. -/
theorem move_if (options : Slice dhcp.OptionEntry) (dst idx : Usize)
    (hge : dst.val ≤ idx.val) (hle : idx.val ≤ options.val.length) :
    ∃ o' d', (if idx < Slice.len options then
          do
          let options3 ← dhcp.move_option_to options dst idx
          let dst3 ← dst + 1#usize
          ok (options3, dst3)
        else ok (options, dst)) = ok (o', d') ∧
      o'.val.length = options.val.length ∧ d'.val ≤ o'.val.length := by
  split
  · rename_i hlt
    have hlt' : idx.val < options.val.length := by
      have := (UScalar.lt_equiv _ _).1 hlt; simpa using this
    obtain ⟨o3, ho3, ho3v⟩ := DhcpOrder.move_option_to_spec options dst idx hge hlt'
    have hmax : options.val.length ≤ Usize.max := options.property
    obtain ⟨d3, hd3, hd3v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := dst) (y := 1#usize) (by scalar_tac))
    rw [ho3, bind_ok, hd3, bind_ok]
    have hl : o3.val.length = options.val.length := by
      rw [ho3v, DhcpOrder.moveTo_length _ _ _ hge hlt']
    exact ⟨_, _, rfl, hl, by simp at hd3v; omega⟩
  · exact ⟨_, _, rfl, rfl, by omega⟩

theorem order_loop1_total (prl : Slice U8) (h1 h3 : Bool) :
    ∀ (n : Nat) (options : Slice dhcp.OptionEntry) (seen : Array Bool 256#usize) (dst i : Usize),
      prl.val.length - i.val = n → dst.val ≤ options.val.length →
      ∃ o', dhcp.order_reply_options_loop1 prl options seen h1 h3 dst i = ok o' ∧
        o'.val.length = options.val.length := by
  intro n
  induction n with
  | zero =>
    intro options seen dst i hn hd
    rw [dhcp.order_reply_options_loop1]
    have hnlt : ¬ (i < Slice.len prl) := fun h => by
      have := (UScalar.lt_equiv _ _).1 h; simp at this; omega
    simp only [hnlt, ↓reduceIte, uncurry_apply_pair]
    exact ⟨_, rfl, rfl⟩
  | succ k ih =>
    intro options seen dst i hn hd
    rw [dhcp.order_reply_options_loop1]
    have hlt : i < Slice.len prl := (UScalar.lt_equiv _ _).2 (by simp; omega)
    have hil : i.val < prl.val.length := by omega
    have hmax : prl.val.length ≤ Usize.max := prl.property
    obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn' : prl.val.length - i3.val = k := by simp at hi3v; omega
    simp only [hlt, ↓reduceIte, slice_idx prl i hil, bind_ok, lift, uncurry_apply_pair]
    set code := prl.val[i.val]'hil
    set ci : Usize := UScalar.cast .Usize code
    have hci : ci.val < 256 := by rw [cast_val]; exact u8_lt code
    obtain ⟨b0, hb0⟩ := idx_ok seen ci (by simp; omega)
    rw [hb0, bind_ok]
    cases b0
    swap
    · simp only [↓reduceIte, bind_ok, hi3, uncurry_apply_pair]
      exact ih options seen dst i3 hn' hd
    simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
    obtain ⟨seen2, hs2, -⟩ := array_update_ok seen ci true (by simp; omega)
    obtain ⟨b1, hb1⟩ := idx_ok seen2 1#usize (by decide)
    rw [hs2, bind_ok, hb1, bind_ok]
    split
    · obtain ⟨seen3, hs3, -⟩ := array_update_ok seen2 1#usize true (by decide)
      obtain ⟨idx1, hidx1, hge1, hle1, -, -⟩ := DhcpOrder.find_option_spec options dst 1#u8 hd
      obtain ⟨o2, d2, hm1, hl2, hd2⟩ := move_if options dst idx1 hge1 hle1
      obtain ⟨b3, hb3⟩ := idx_ok seen3 3#usize (by decide)
      rw [hs3, bind_ok, hidx1, bind_ok]
      simp only [hm1, bind_ok, hb3, uncurry_apply_pair]
      split
      · simp only [bind_ok, hi3, uncurry_apply_pair]
        obtain ⟨o', h', hl'⟩ := ih o2 seen3 d2 i3 hn' hd2
        exact ⟨o', h', hl'.trans hl2⟩
      · obtain ⟨idx, hidx, hge, hle, -, -⟩ := DhcpOrder.find_option_spec o2 d2 code hd2
        obtain ⟨o4, d4, hm2, hl4, hd4⟩ := move_if o2 d2 idx hge hle
        simp only [hidx, bind_ok, hm2, hi3, uncurry_apply_pair]
        obtain ⟨o', h', hl'⟩ := ih o4 seen3 d4 i3 hn' hd4
        exact ⟨o', h', hl'.trans (hl4.trans hl2)⟩
    · obtain ⟨b3, hb3⟩ := idx_ok seen2 3#usize (by decide)
      rw [hb3, bind_ok]
      split
      · simp only [bind_ok, hi3, uncurry_apply_pair]
        exact ih options seen2 dst i3 hn' hd
      · obtain ⟨idx, hidx, hge, hle, -, -⟩ := DhcpOrder.find_option_spec options dst code hd
        obtain ⟨o4, d4, hm2, hl4, hd4⟩ := move_if options dst idx hge hle
        simp only [hidx, bind_ok, hm2, hi3, uncurry_apply_pair]
        obtain ⟨o', h', hl'⟩ := ih o4 seen2 d4 i3 hn' hd4
        exact ⟨o', h', hl'.trans hl4⟩

/-- `order_reply_options` returns on every request list and option list,
keeping the list's length. -/
theorem order_reply_options_total (prl : Slice U8) (options : Slice dhcp.OptionEntry) :
    ∃ o', dhcp.order_reply_options prl options = ok o' ∧ o'.val.length = options.val.length := by
  unfold dhcp.order_reply_options
  rw [DhcpOrder.order_loop0_spec prl prl.val.length false false 0#usize (by simp) (by simp), bind_ok₂]
  obtain ⟨o1, ho1, hl1⟩ := order_loop1_total prl _ _ _ options (Array.repeat 256#usize false)
    0#usize 0#usize rfl (by simp)
  rw [ho1, bind_ok]
  obtain ⟨a, ha, -, ha2, -, -⟩ := DhcpOrder.find_option_spec o1 0#usize 1#u8 (by simp)
  obtain ⟨b, hb, -, hb2, -, -⟩ := DhcpOrder.find_option_spec o1 0#usize 3#u8 (by simp)
  rw [ha, bind_ok, hb, bind_ok]
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hal0, -⟩, hba⟩ := hc
    have hba' : b.val ≤ a.val := le_of_lt ((UScalar.lt_equiv _ _).1 hba)
    have hal : a.val < o1.val.length := by
      have := (UScalar.lt_equiv _ _).1 hal0; simpa using this
    obtain ⟨o3, ho3, ho3v⟩ := DhcpOrder.move_option_to_spec o1 b a hba' hal
    refine ⟨o3, ho3, ?_⟩
    rw [ho3v, DhcpOrder.moveTo_length _ _ _ hba' hal, hl1]
  · exact ⟨_, rfl, hl1⟩

end DhcpEncodeTotal
