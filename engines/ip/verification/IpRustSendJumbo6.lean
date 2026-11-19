import IpSendJumbo6

/-! # The Jumbo check at the send boundary

The translated sender decides `IpSpec.jumboOk6` on every held payload.
The extension walk detects Fragment headers, the supplied options walk
checks Jumbo length and alignment, and the bounded field lookup detects
a Jumbo option even when the payload is short, as RFC 2675 requires. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt be32 extSize chainHasFragment)

theorem jumbo_index_spec (p : Slice U8) (i : Usize) (hi : i.val < p.val.length) :
    ∃ b, Slice.index_usize p i = ok b ∧ b.val = byteAt (octets p.val) i.val := by
  obtain ⟨b, hb, hv⟩ := ok_of_spec (Slice.index_usize_spec p i hi)
  refine ⟨b, hb, ?_⟩
  simp [byteAt, octets_getElem?, List.getElem?_eq_getElem hi, hv]

theorem chain_has_fragment_loop_spec (p : Slice U8) :
    ∀ n (nh : U8) (pos : Usize), p.val.length - pos.val = n → pos.val ≤ p.val.length →
      send6.chain_has_fragment_loop p nh pos =
        ok (chainHasFragment nh.val ((octets p.val).drop pos.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nh pos hn ha
    have plen : p.val.length = (Slice.len p).val := rfl
    have bound := (Slice.len p).hBounds
    have go : pos ≤ Slice.len p := (UScalar.le_equiv _ _).mpr ha
    rw [send6.chain_has_fragment_loop, chainHasFragment]
    simp only [go, ↓reduceIte, u_eq,
      show (44#u8).val = 44 from rfl, show (0#u8).val = 0 from rfl,
      show (43#u8).val = 43 from rfl, show (60#u8).val = 60 from rfl,
      show (51#u8).val = 51 from rfl, Bool.or_eq_true, decide_eq_true_eq, or_assoc,
      FictionetSpec.Ip.nhFragment, FictionetSpec.Ip.nhHopByHop,
      FictionetSpec.Ip.nhRouting, FictionetSpec.Ip.nhDestination, FictionetSpec.Ip.nhAuth]
    by_cases frag : nh.val = 44
    · simp [frag]
    simp only [frag, ↓reduceIte]
    by_cases ext : nh.val = 0 ∨ nh.val = 43 ∨ nh.val = 60 ∨ nh.val = 51
    · simp only [ext, ↓reduceIte]
      obtain ⟨left, hl, hlv⟩ := ok_of_spec
        (Usize.sub_spec (x := Slice.len p) (y := pos) (by scalar_tac))
      have lv : left.val = p.val.length - pos.val := hlv.1
      simp only [hl, bind_ok]
      by_cases short : left < 2#usize
      · have sn : p.val.length - pos.val < 2 := by have : left.val < 2 := short; omega
        simp [short, List.length_drop, octets_length, sn]
      have enough : 2 ≤ p.val.length - pos.val := by
        have : ¬ left.val < 2 := short
        omega
      obtain ⟨j, hj, hjv⟩ := ok_of_spec
        (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have jv : j.val = pos.val + 1 := hjv
      obtain ⟨len, hlen, lenv⟩ := jumbo_index_spec p j (by omega)
      have dropped : byteAt ((octets p.val).drop pos.val) 1 = len.val := by
        simp only [byteAt, List.getElem?_drop] at lenv ⊢
        simpa [jv] using lenv.symm
      have lenbound : len.val < 256 := by scalar_tac
      have size_result : ∃ size : Usize,
          (if nh = 51#u8 then do
            let j ← pos + 1#usize
            let b ← Slice.index_usize p j
            let b ← lift (UScalar.cast .Usize b)
            let k ← b + 2#usize
            k * 4#usize
          else do
            let j ← pos + 1#usize
            let b ← Slice.index_usize p j
            let b ← lift (UScalar.cast .Usize b)
            let k ← 8#usize * b
            8#usize + k) = ok size ∧
          size.val = extSize nh.val len.val := by
        by_cases auth : nh = 51#u8
        · simp only [auth, ↓reduceIte, hj, hlen, bind_ok, lift]
          obtain ⟨k, hk, hkv⟩ := ok_of_spec
            (Usize.add_spec (x := UScalar.cast .Usize len) (y := 2#usize) (by scalar_tac))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec
            (Usize.mul_spec (x := k) (y := 4#usize) (by scalar_tac))
          exact ⟨s, by simp [hk, hs], by simp [hsv, hkv, extSize, FictionetSpec.Ip.nhFragment,
            FictionetSpec.Ip.nhAuth]⟩
        · simp only [auth, ↓reduceIte, hj, hlen, bind_ok, lift]
          obtain ⟨k, hk, hkv⟩ := ok_of_spec
            (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize len) (by scalar_tac))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec
            (Usize.add_spec (x := 8#usize) (y := k) (by scalar_tac))
          have av : nh.val ≠ 51 := by simpa [u_eq] using auth
          exact ⟨s, by simp [hk, hs], by simp [hsv, hkv, extSize, av, frag,
            FictionetSpec.Ip.nhFragment, FictionetSpec.Ip.nhAuth]⟩
      obtain ⟨size, hs, sv⟩ := size_result
      simp only [u_eq, show (51#u8).val = 51 from rfl] at hs
      simp only [short, ↓reduceIte, hs, bind_ok]
      have sz := FictionetSpec.Ip.extSize_pos nh.val len.val
      simp only [List.length_drop, octets_length, show ¬ p.val.length - pos.val < 2 by omega,
        ↓reduceIte, dropped]
      by_cases over : size > left
      · have bad : ¬ extSize nh.val len.val ≤ p.val.length - pos.val := by
          have : left.val < size.val := over
          omega
        simp [over, bad]
      · have fits : extSize nh.val len.val ≤ p.val.length - pos.val := by
          have : ¬ left.val < size.val := over
          omega
        obtain ⟨next, hnext, nv⟩ := jumbo_index_spec p pos (by omega)
        obtain ⟨at1, hat1, atv⟩ := ok_of_spec
          (Usize.add_spec (x := pos) (y := size) (by scalar_tac))
        have atv' : at1.val = pos.val + extSize nh.val len.val := by simpa [sv] using atv
        rw [ite_no over, hnext, bind_ok, hat1, bind_ok,
          ih (p.val.length - at1.val) (by omega) next at1 rfl (by omega)]
        simp only [fits, ↓reduceDIte, List.drop_drop]
        have first : byteAt ((octets p.val).drop pos.val) 0 = next.val := by
          simpa [byteAt, List.getElem?_drop] using nv.symm
        rw [first, atv']
    · simp [ext]

theorem chain_has_fragment_spec (nh : U8) (p : Slice U8) :
    send6.chain_has_fragment nh p = ok (FictionetSpec.Ip.chainHasFragment nh.val (octets p.val)) := by
  simpa [send6.chain_has_fragment] using
    chain_has_fragment_loop_spec p p.val.length nh 0#usize (by simp) (by simp)

theorem jumbo_be32_spec (p : Slice U8) (i : Usize) (hi : i.val ≤ 2100) :
    ∃ v, wire.be32 p i = ok v ∧ v.val = be32 (octets p.val) i.val := by
  have reads : wire.be32 p i ⦃ v => v.val = byteAt (octets p.val) i.val * 16777216 +
      byteAt (octets p.val) (i.val + 1) * 65536 + byteAt (octets p.val) (i.val + 2) * 256 +
      byteAt (octets p.val) (i.val + 3) ⦄ := by
    unfold wire.be32
    step*
    have h1 := i1.hBounds; have h3 := i3.hBounds; have h5 := i5.hBounds; have h7 := i7.hBounds
    simp only [UScalar.val_or]
    rw [i12_post, UScalar.val_or, i10_post, UScalar.val_or, i8_post, i9_post, i11_post,
      a_post, b_post, c_post, d_post, cast8_32, cast8_32, cast8_32, cast8_32,
      small_shift _ _ (by simpa using h1) (by omega), small_shift _ _ (by simpa using h3) (by omega),
      small_shift _ _ (by simpa using h5) (by omega),
      bytes4_or _ _ _ _ (by simpa using h3) (by simpa using h5) (by simpa using h7),
      i1_post, i3_post, i5_post, i7_post, i2_post, i4_post, i6_post]
  obtain ⟨v, hv, vv⟩ := ok_of_spec reads
  exact ⟨v, hv, by rw [vv, IpSpec.Interface.be32_eq]; ring⟩

/-- The options walk agrees for every offset, seen flag and sufficient
fuel. A Hop-by-Hop header's length octet bounds its end by 2048. -/
theorem supplied_options6_loop_spec (p : Slice U8) (finish : Usize)
    (fits : finish.val ≤ p.val.length) (small : finish.val ≤ 2048) :
    ∀ fuel (pos : Usize) (seen : Bool), finish.val - pos.val ≤ fuel →
      send6.supplied_options6_loop p finish pos seen =
        ok (IpSpec.suppliedOptions6 (octets p.val) fuel pos.val finish.val seen) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos seen hf
    have stop : finish.val ≤ pos.val := by omega
    have no : ¬ pos < finish := by simpa [UScalar.lt_equiv] using (by omega : ¬ pos.val < finish.val)
    simp [send6.supplied_options6_loop, IpSpec.suppliedOptions6, stop, no]
  | succ fuel ih =>
    intro pos seen hf
    rw [send6.supplied_options6_loop, IpSpec.suppliedOptions6]
    by_cases go : pos < finish
    · have pv : pos.val < finish.val := go
      have stop : ¬ finish.val ≤ pos.val := by omega
      obtain ⟨kind, hk, kv⟩ := jumbo_index_spec p pos (by omega)
      simp only [go, stop, ↓reduceIte, hk, bind_ok, ← kv]
      by_cases pad : kind = 0#u8
      · have kz : kind.val = 0 := by simp [pad]
        obtain ⟨next, hn, nv⟩ := ok_of_spec
          (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
        have nv' : next.val = pos.val + 1 := nv
        rw [ite_yes pad, hn, bind_ok, ih next seen (by omega)]
        simp [kz, nv']
      · have kn : kind.val ≠ 0 := by simpa [u_eq] using pad
        obtain ⟨left, hl, lv⟩ := ok_of_spec
          (Usize.sub_spec (x := finish) (y := pos) (by scalar_tac))
        have lv' : left.val = finish.val - pos.val := lv.1
        simp only [pad, kn, ↓reduceIte, hl, bind_ok]
        by_cases short : left < 2#usize
        · have sn : left.val < 2 := short
          have over : finish.val < pos.val + 2 + byteAt (octets p.val) (pos.val + 1) := by omega
          simp [short, over]
        · have enough : 2 ≤ left.val := by have : ¬ left.val < 2 := short; omega
          obtain ⟨j, hj, jv⟩ := ok_of_spec
            (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
          have jv' : j.val = pos.val + 1 := jv
          obtain ⟨len, hlen, lenv⟩ := jumbo_index_spec p j (by omega)
          have lenv' : byteAt (octets p.val) (pos.val + 1) = len.val := by simpa [jv'] using lenv.symm
          let length : Usize := UScalar.cast .Usize len
          have lengthv : length.val = len.val := U8.cast_Usize_val_eq len
          have lb : length.val < 256 := by rw [lengthv]; scalar_tac
          obtain ⟨room, hr, rv⟩ := ok_of_spec
            (Usize.sub_spec (x := left) (y := 2#usize) (by scalar_tac))
          have rv' : room.val = left.val - 2 := rv.1
          simp only [short, ↓reduceIte, hj, hlen, lift, bind_ok, hr, lenv']
          change (if length > room then _ else _) = _
          by_cases over : length > room
          · have ov : finish.val < pos.val + 2 + len.val := by
              have : room.val < length.val := over
              omega
            simp [over, ov]
          · have enough : pos.val + 2 + len.val ≤ finish.val := by
              have : ¬ room.val < length.val := over
              omega
            have noover : ¬ finish.val < pos.val + 2 + len.val := by omega
            simp only [over, noover, ↓reduceIte]
            obtain ⟨size, hs, sv⟩ := ok_of_spec
              (Usize.add_spec (x := 2#usize) (y := length) (by scalar_tac))
            change 2#usize + UScalar.cast .Usize len = ok size at hs
            have sv' : size.val = 2 + len.val := by simpa [lengthv] using sv
            obtain ⟨next, hn, nv⟩ := ok_of_spec
              (Usize.add_spec (x := pos) (y := size) (by scalar_tac))
            have nv' : next.val = pos.val + 2 + len.val := by omega
            by_cases jumbo : kind = 194#u8
            · have kj : kind.val = 194 := by simp [jumbo]
              obtain ⟨rem, hm, mv⟩ := ok_of_spec
                (Usize.rem_spec (x := pos) (y := 4#usize) (by simp))
              have mv' : rem.val = pos.val % 4 := mv
              have test : (((seen || (length != 4#usize)) || (rem != 2#usize)) ||
                  (Slice.len p ≤ 65535#usize)) =
                  decide (seen = true ∨ len.val ≠ 4 ∨ pos.val % 4 ≠ 2 ∨ p.val.length ≤ 65535) := by
                rw [Bool.eq_iff_iff]
                simp [bne_iff_ne, u_eq, UScalar.le_equiv, lengthv, mv', or_assoc]
              dsimp only [length] at test
              simp only [jumbo, show (194#u8).val = 194 from rfl, ↓reduceIte,
                hm, bind_ok, test, octets_length]
              by_cases bad : seen = true ∨ len.val ≠ 4 ∨ pos.val % 4 ≠ 2 ∨ p.val.length ≤ 65535
              · have full : seen = true ∨ len.val ≠ 4 ∨ pos.val % 4 ≠ 2 ∨
                    p.val.length ≤ 65535 ∨ be32 (octets p.val) (pos.val + 2) ≠ p.val.length := by tauto
                simp [bad, full]
              · have four : len.val = 4 := by tauto
                obtain ⟨start, ht, tv⟩ := ok_of_spec
                  (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
                have tv' : start.val = pos.val + 2 := tv
                obtain ⟨value, hv, vv⟩ := jumbo_be32_spec p start (by omega)
                have castv : (UScalar.cast .Usize value).val = be32 (octets p.val) (pos.val + 2) := by
                  rw [U32.cast_Usize_val_eq, vv, tv']
                have testv : ((UScalar.cast .Usize value) != Slice.len p) =
                    decide (be32 (octets p.val) (pos.val + 2) ≠ p.val.length) := by
                  rw [Bool.eq_iff_iff]
                  simp [bne_iff_ne, u_eq, castv]
                simp only [bad, ht, hv, bind_ok, testv]
                by_cases wrong : be32 (octets p.val) (pos.val + 2) ≠ p.val.length
                · simp [wrong]
                · have full : ¬ (seen = true ∨ len.val ≠ 4 ∨ pos.val % 4 ≠ 2 ∨
                      p.val.length ≤ 65535 ∨ be32 (octets p.val) (pos.val + 2) ≠ p.val.length) := by tauto
                  rw [ite_no full]
                  simp only [wrong, decide_false, Bool.false_eq_true, ↓reduceIte, hs, hn, bind_ok]
                  rw [ih next true (by omega)]
                  simp [nv', four]
            · have kj : kind.val ≠ 194 := by simpa [u_eq] using jumbo
              simp only [jumbo, kj, ↓reduceIte, hs, hn, bind_ok]
              rw [ih next seen (by omega), nv']
    · have stop : finish.val ≤ pos.val := by
        have : ¬ pos.val < finish.val := go
        omega
      simp [go, stop]

/-- The bounded lookup agrees on absence, including truncated payloads:
both readers supply zero for octets beyond the payload. -/
theorem jumbo_field_from_loop_spec (p : Slice U8) (finish : Usize) (small : finish.val ≤ 2048) :
    ∀ fuel (left : U64) (pos : Usize), left.val = fuel →
      ∃ o, send6.jumbo_field_from_loop p finish left pos = ok o ∧
        o.isNone = (IpSpec.jumboFieldFrom (octets p.val) fuel pos.val finish.val).isNone := by
  intro fuel
  induction fuel with
  | zero =>
    intro left pos hf
    have no : ¬ left > 0#u64 := by simpa [UScalar.lt_equiv] using (by omega : ¬ 0 < left.val)
    exact ⟨none, by simp [send6.jumbo_field_from_loop, no], by simp [IpSpec.jumboFieldFrom]⟩
  | succ fuel ih =>
    intro left pos hf
    have go : left > 0#u64 := (UScalar.lt_equiv _ _).mpr (by simpa using (by omega : 0 < left.val))
    obtain ⟨left1, hl, lv⟩ := ok_of_spec
      (U64.sub_spec (x := left) (y := 1#u64) (by scalar_tac))
    have lv' : left1.val = fuel := by have := lv.1; simp at this; omega
    rw [send6.jumbo_field_from_loop]
    simp only [go, ↓reduceIte, hl, bind_ok]
    by_cases stop : finish ≤ pos
    · have sn : finish.val ≤ pos.val := stop
      exact ⟨none, by simp [stop], by simp [IpSpec.jumboFieldFrom, sn]⟩
    · have pv : pos.val < finish.val := by have : ¬ finish.val ≤ pos.val := stop; omega
      have sn : ¬ finish.val ≤ pos.val := by omega
      obtain ⟨kind, hk, kv⟩ := byte_at_spec p pos
      simp only [stop, ↓reduceIte, hk, bind_ok]
      by_cases pad : kind = 0#u8
      · have kz : byteAt (octets p.val) pos.val = 0 := by rw [← kv, pad]; rfl
        obtain ⟨next, hn, nv⟩ := ok_of_spec
          (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
        have nv' : next.val = pos.val + 1 := nv
        obtain ⟨o, ho, ov⟩ := ih left1 next lv'
        exact ⟨o, by simp [pad, hn, ho], by simpa [IpSpec.jumboFieldFrom, sn, kz, nv'] using ov⟩
      · have kn : byteAt (octets p.val) pos.val ≠ 0 := by
          rw [← kv]; simpa [u_eq] using pad
        have nonzero : (kind != 0#u8) = true := by simpa only [bne_iff_ne] using pad
        obtain ⟨start, hs, sv⟩ := ok_of_spec
          (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
        have sv' : start.val = pos.val + 2 := sv
        obtain ⟨j, hj, jv⟩ := ok_of_spec
          (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
        have jv' : j.val = pos.val + 1 := jv
        obtain ⟨len, hlen, lenv⟩ := byte_at_spec p j
        have lenv' : byteAt (octets p.val) (pos.val + 1) = len.val := by simpa [jv'] using lenv.symm
        obtain ⟨next, hn, nv⟩ := ok_of_spec
          (Usize.add_spec (x := start) (y := UScalar.cast .Usize len) (by scalar_tac))
        have nv' : next.val = pos.val + 2 + len.val := by simpa [sv', U8.cast_Usize_val_eq] using nv
        simp only [nonzero, ↓reduceIte, hs, hj, hlen, lift, bind_ok, hn]
        by_cases over : next > finish
        · have ov : pos.val + 2 + len.val > finish.val := by have : finish.val < next.val := over; omega
          exact ⟨none, by simp [over], by simp [IpSpec.jumboFieldFrom, sn, kn, lenv', ov]⟩
        · have ov : ¬ pos.val + 2 + len.val > finish.val := by
            have : ¬ finish.val < next.val := over
            omega
          simp only [over, ↓reduceIte]
          by_cases jumbo : kind = 194#u8
          · have kj : byteAt (octets p.val) pos.val = 194 := by rw [← kv, jumbo]; rfl
            obtain ⟨v, hv, vv⟩ := jumbo_be32_spec p start (by omega)
            exact ⟨some v, by simp [jumbo, hv], by
              simp [IpSpec.jumboFieldFrom, sn, lenv', ov, kj]⟩
          · have kj : byteAt (octets p.val) pos.val ≠ 194 := by
              rw [← kv]; simpa [u_eq] using jumbo
            obtain ⟨o, ho, out⟩ := ih left1 next lv'
            exact ⟨o, by simp [jumbo, ho], by
              simpa [IpSpec.jumboFieldFrom, sn, kn, lenv', ov, kj, nv'] using out⟩

theorem supplied_jumbo_spec (p : Slice U8) :
    ∃ o, send6.supplied_jumbo p = ok o ∧ o.isNone =
      (IpSpec.jumboFieldFrom (octets p.val) p.val.length 2
        (8 + 8 * byteAt (octets p.val) 1)).isNone := by
  obtain ⟨len, hl, lv⟩ := byte_at_spec p 1#usize
  have lb : len.val < 256 := by scalar_tac
  obtain ⟨size, hs, sv⟩ := ok_of_spec
    (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize len) (by scalar_tac))
  have sv' : size.val = 8 * len.val := by simpa [U8.cast_Usize_val_eq] using sv
  obtain ⟨finish, hf, fv⟩ := ok_of_spec
    (Usize.add_spec (x := 8#usize) (y := size) (by scalar_tac))
  have fv' : finish.val = 8 + 8 * len.val := by simpa [sv'] using fv
  obtain ⟨o, ho, ov⟩ := jumbo_field_from_loop_spec p finish (by omega) p.val.length
    (UScalar.cast .U64 (Slice.len p)) 2#usize (by rw [cast_u64_usize]; rfl)
  refine ⟨o, by simp [send6.supplied_jumbo, hl, lift, hs, hf, send6.jumbo_field_from, ho], ?_⟩
  simpa [fv', lv] using ov

section
variable {B : Type} (bytes : B → List U8)

theorem supplied_jumbo_ok_spec {Draft : Type} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft) (r : engine.Send B)
    (hin : HeldIn bytes r.payload) :
    send6.supplied_jumbo_ok inst.coreconvertAsRefSelfSliceU8Inst r = ok (IpSpec.jumboOk6 (send bytes r)) := by
  obtain ⟨p, hp, pp⟩ := held_bytes bytes laws r.payload hin
  have payload : (send bytes r).payload = octets p.val := pp.symm
  have protocol : (send bytes r).protocol = r.protocol.val := rfl
  have large_test : (Slice.len p > 65535#usize) ↔ 65535 < p.val.length := by
    simp [UScalar.lt_equiv]
  have protocol_test : (r.protocol != 0#u8) = (r.protocol.val != 0) := by
    rw [Bool.eq_iff_iff]
    simp [bne_iff_ne, u_eq]
  unfold send6.supplied_jumbo_ok IpSpec.jumboOk6
  simp only [hp, bind_ok, chain_has_fragment_spec, payload, protocol, octets_length,
    large_test, protocol_test]
  by_cases large : 65535 < p.val.length
  · cases fragment : chainHasFragment r.protocol.val (octets p.val) with
    | true => simp [large]
    | false =>
      simp only [large, decide_true, Bool.and_false, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_and, ↓reduceIte]
      by_cases nh : r.protocol.val = 0
      · have nhb : (r.protocol.val != 0) = false := by simp [nh]
        simp only [nhb, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
        obtain ⟨len, hl, lv⟩ := jumbo_index_spec p 1#usize (by change 1 < p.val.length; omega)
        have lb : len.val < 256 := by scalar_tac
        obtain ⟨size, hs, sv⟩ := ok_of_spec
          (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize len) (by scalar_tac))
        have sv' : size.val = 8 * len.val := by simpa [U8.cast_Usize_val_eq] using sv
        obtain ⟨finish, hf, fv⟩ := ok_of_spec
          (Usize.add_spec (x := 8#usize) (y := size) (by scalar_tac))
        have fv' : finish.val = 8 + 8 * len.val := by simpa [sv'] using fv
        have byte : byteAt (octets p.val) 1 = len.val := by simpa using lv.symm
        simp only [hl, lift, bind_ok, hs, hf, byte]
        have fits : finish.val ≤ p.val.length := by omega
        have noover : ¬ finish > Slice.len p := by
          intro h
          have : p.val.length < finish.val := h
          omega
        have whole : 8 + 8 * len.val ≤ p.val.length := by omega
        have walk := supplied_options6_loop_spec p finish fits (by omega) p.val.length
          2#usize false (by omega)
        simp only [noover, ↓reduceIte, send6.supplied_options6, walk, bind_ok, whole,
          decide_true, Bool.true_and]
        rw [fv']
        simp only [show (2#usize).val = 2 from rfl]
        cases IpSpec.suppliedOptions6 (octets p.val) p.val.length 2 (8 + 8 * len.val) false with
        | none => rfl
        | some b => cases b <;> rfl
      · have nhb : (r.protocol.val != 0) = true := by simpa using nh
        simp [nhb]
  · simp only [large, decide_false, Bool.false_and, Bool.false_eq_true, Bool.not_false,
      Bool.true_or, Bool.true_and, ↓reduceIte]
    by_cases nh : r.protocol.val = 0
    · have nhb : (r.protocol.val != 0) = false := by simp [nh]
      obtain ⟨o, ho, ov⟩ := supplied_jumbo_spec p
      simp only [nhb, Bool.false_eq_true, Bool.false_or, ↓reduceIte, ho, bind_ok]
      rw [← ov]
      cases o <;> rfl
    · have nhb : (r.protocol.val != 0) = true := by simpa using nh
      simp [nhb]

/-- `send` on a `Sendable6` request from an IPv6 source to an IPv6
destination, clipped to its buffers as `step` does, is the spec's
`UpperStep` for `Message.send`, under `Rel` only: `send6_whole_refines`
with its two Jumbo hypotheses discharged, `jumbo` by
`supplied_jumbo_ok_spec` and `supplied` by `sendable6_suppliedJumbo6`. -/
theorem send6_sendable_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U128) (hs : r.source = .V6 src) (hd : r.destination = .V6 dst)
    (sb : IpSpec.Sendable6 (conf s.config Q S F H) m (send bytes r)) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧ UpperStep bytes s m (.send (send bytes r)) b s' :=
  send6_whole_refines bytes inst laws s m rel r src dst hs hd sb
    (fun r' hin same => ⟨_, supplied_jumbo_ok_spec bytes inst laws r' hin.2,
      by rw [same]; exact Iff.rfl⟩)
    (fun large hbh => sendable6_suppliedJumbo6 sb large hbh)
end

end IpRust


#print axioms IpRust.jumbo_index_spec
#print axioms IpRust.chain_has_fragment_loop_spec
#print axioms IpRust.chain_has_fragment_spec
#print axioms IpRust.jumbo_be32_spec
#print axioms IpRust.supplied_options6_loop_spec
#print axioms IpRust.jumbo_field_from_loop_spec
#print axioms IpRust.supplied_jumbo_spec
#print axioms IpRust.supplied_jumbo_ok_spec
#print axioms IpRust.send6_sendable_refines
