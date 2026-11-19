import IpRustFragment4
import IpRustFreeSlot

/-! # `fragment4`'s finish: the reassembled datagram

`reassembly::Ip::finish4` runs when a fragment completes its datagram
(`IpSpec.Receive4.finish`, RFC 791 3.2 steps (14) to (16)). It takes the
offset-zero header (`first_of`), checks the size with it, rebuilds the
header (`IpSpec.reassembledEcn4`), writes the data of every fragment into
one draft (`gather`, then the new fragment), and hands the datagram to
`dispatch4` with the reassembly's row, so the reassembly goes with it
(`dispatch4_frees`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Write

/-- `xs` written over `d` from `at_`. -/
def writeAt {α : Type} (d : List α) (at_ : Nat) (xs : List α) : List α :=
  d.take at_ ++ xs ++ d.drop (at_ + xs.length)

theorem writeAt_length {α : Type} (d : List α) (at_ : Nat) (xs : List α)
    (fit : at_ + xs.length ≤ d.length) : (writeAt d at_ xs).length = d.length := by
  simp only [writeAt, List.length_append, List.length_take, List.length_drop]
  omega

theorem octets_writeAt (d : List U8) (at_ : Nat) (xs : List U8) :
    octets (writeAt d at_ xs) = writeAt (octets d) at_ (octets xs) := by
  simp [writeAt, octets, List.map_take, List.map_drop]

/-- An octet of `d` with `xs` written from `at_`: from `xs` inside the
range, from `d` outside it. -/
theorem writeAt_get {α : Type} (d : List α) (at_ : Nat) (xs : List α)
    (fit : at_ + xs.length ≤ d.length) (i : Nat) :
    (writeAt d at_ xs)[i]? =
      if at_ ≤ i ∧ i < at_ + xs.length then xs[i - at_]? else d[i]? := by
  unfold writeAt
  by_cases lo : i < at_
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_take, lo, ↓reduceIte]
    split
    · omega
    · rfl
  · have tl : (d.take at_).length = at_ := by simp; omega
    rw [List.append_assoc, List.getElem?_append_right (by omega), tl]
    by_cases hi : i - at_ < xs.length
    · rw [List.getElem?_append_left hi]
      simp only [show at_ ≤ i ∧ i < at_ + xs.length by omega, and_self, ↓reduceIte]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
      simp only [show ¬ (at_ ≤ i ∧ i < at_ + xs.length) by omega, ↓reduceIte]
      congr 1
      omega

end Write

section Gather

variable {B : Type} (bytes : B → List U8)

/-- The draft `d` with the data of `fs` written in order, each at `offset`
plus where it starts. -/
def gathered (offset : Nat) (d : List UInt8) (fs : List (engine.Fragment B)) : List UInt8 :=
  fs.foldl (fun d f => writeAt d (offset + f.start.val) (held bytes f.data)) d

theorem gathered_append (offset : Nat) (d : List UInt8) (fs : List (engine.Fragment B))
    (f : engine.Fragment B) :
    gathered bytes offset d (fs ++ [f]) =
      writeAt (gathered bytes offset d fs) (offset + f.start.val) (held bytes f.data) := by
  simp [gathered, List.foldl_append]

theorem gathered_length (offset : Nat) (d : List UInt8) (fs : List (engine.Fragment B))
    (fit : ∀ f ∈ fs, offset + f.start.val + (held bytes f.data).length ≤ d.length) :
    (gathered bytes offset d fs).length = d.length := by
  induction fs using List.reverseRecOn with
  | nil => rfl
  | append_singleton fs f ih =>
    rw [gathered_append]
    have ih' := ih (fun g hg => fit g (by simp [hg]))
    rw [writeAt_length _ _ _ (by rw [ih']; exact fit f (by simp)), ih']

/-- Fragment `f` written at `offset` covers octet `i`. -/
def Covers (offset i : Nat) (f : engine.Fragment B) : Prop :=
  offset + f.start.val ≤ i ∧ i < offset + f.start.val + (held bytes f.data).length

/-- An octet after the writes: the draft's own when no fragment covers it;
otherwise it is the octet of a fragment that covers it (the last one written). -/
theorem gathered_get (offset : Nat) (d : List UInt8) (fs : List (engine.Fragment B))
    (fit : ∀ f ∈ fs, offset + f.start.val + (held bytes f.data).length ≤ d.length) (i : Nat) :
    ((∀ f ∈ fs, ¬ Covers bytes offset i f) → (gathered bytes offset d fs)[i]? = d[i]?) ∧
      ((∃ f ∈ fs, Covers bytes offset i f) → ∃ f ∈ fs, Covers bytes offset i f ∧
        (gathered bytes offset d fs)[i]? = (held bytes f.data)[i - (offset + f.start.val)]?) := by
  induction fs using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, fun ⟨f, hf, _⟩ => absurd hf (by simp)⟩
  | append_singleton fs g ih =>
    have fit' : ∀ f ∈ fs, offset + f.start.val + (held bytes f.data).length ≤ d.length :=
      fun f hf => fit f (by simp [hf])
    obtain ⟨none_, some_⟩ := ih fit'
    have len := gathered_length bytes offset d fs fit'
    have fg := fit g (by simp)
    rw [gathered_append]
    have get := writeAt_get (gathered bytes offset d fs) (offset + g.start.val) (held bytes g.data)
      (by rw [len]; exact fg) i
    rw [get]
    by_cases cg : Covers bytes offset i g
    · have c' : offset + g.start.val ≤ i ∧ i < offset + g.start.val + (held bytes g.data).length :=
        cg
      simp only [c', and_self, ↓reduceIte]
      refine ⟨fun h => absurd cg (h g (by simp)), fun _ => ⟨g, by simp, cg, rfl⟩⟩
    · have c' : ¬ (offset + g.start.val ≤ i ∧ i < offset + g.start.val + (held bytes g.data).length) :=
        cg
      simp only [c', ↓reduceIte]
      refine ⟨fun h => none_ (fun f hf => h f (by simp [hf])), ?_⟩
      rintro ⟨f, hf, cf⟩
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨f', hf', cf', e⟩ := some_ ⟨f, hf, cf⟩
        exact ⟨f', by simp [hf'], cf', e⟩
      · simp only [List.mem_singleton] at hf
        subst hf
        exact absurd cf cg

/-- `gather` writes the data of the fragments the chain holds, in chain
order, into the draft. -/
theorem gather_spec {Draft : Type} {draft : Draft → List U8} {F : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (links : types.Links (engine.Fragment B) F) (c : types.Chain)
    (fs : List (engine.Fragment B)) (hold : ChainHolds links c fs)
    (rows : ∀ r ∈ rowsOf links c, r < F.val) (inF : ∀ f ∈ fs, FragmentIn bytes f)
    (offset : Usize) (d : Draft) (small : (draft d).length ≤ maxDraft)
    (fit : ∀ f ∈ fs, offset.val + f.start.val + (held bytes f.data).length ≤ (draft d).length) :
    ∃ d', reassembly.gather inst links c offset d = ok d' ∧
      octets (draft d') = gathered bytes offset.val (octets (draft d)) fs := by
  have lenEq : c.len.val = fs.length := hold.length
  have step (row k : Usize) (dd : Draft) : reassembly.gather_loop inst links c.len offset dd row k =
      (if k < c.len then do
        let o ← types.Links.get links row
        let draft1 ← match o with
          | none => ok dd
          | some f => do
            let i1 ← lift (UScalar.cast .Usize f.start)
            let i2 ← offset + i1
            let s ← types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst f.data
            inst.write dd i2 s
        let row1 ← types.Links.impl.next links row
        let k1 ← k + 1#usize
        reassembly.gather_loop inst links c.len offset draft1 row1 k1
      else ok dd) := by
    rw [reassembly.gather_loop]; rfl
  have loop : ∀ n (k row : Usize) (dd : Draft), n + k.val = fs.length →
      row.val = (nextOf links)^[k.val] c.head.val →
      (draft dd).length = (draft d).length →
      octets (draft dd) = gathered bytes offset.val (octets (draft d)) (fs.take k.val) →
      ∃ d', reassembly.gather_loop inst links c.len offset dd row k = ok d' ∧
        octets (draft d') = gathered bytes offset.val (octets (draft d)) fs := by
    intro n
    induction n with
    | zero =>
      intro k row dd remaining _ _ now
      have stop : ¬ k < c.len := by
        intro h
        have := (UScalar.lt_equiv _ _).mp h
        omega
      refine ⟨dd, by rw [step]; simp only [stop, ↓reduceIte], ?_⟩
      rw [now, List.take_of_length_le (by omega)]
    | succ n ih =>
      intro k row dd remaining atRow lenD now
      have hk : k.val < fs.length := by omega
      have more : k < c.len := (UScalar.lt_equiv _ _).mpr (by rw [lenEq]; exact hk)
      have rowAt : (rowsOf links c)[k.val]? = some row.val := by
        unfold rowsOf
        rw [chainRows_get]
        simp only [show k.val < c.len.val by omega, ↓reduceIte, atRow]
      obtain ⟨r, hr, item⟩ := hold.items k.val hk
      have sameRow : r = row.val := Option.some.inj (hr.symm.trans rowAt)
      rw [sameRow] at item
      have rowBound : row.val < F.val := rows row.val (List.mem_of_getElem? rowAt)
      have got := links_get_some links row rowBound _ item
      have fin := inF fs[k.val] (List.getElem_mem hk)
      obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws fs[k.val].data fin
      have slLen : sl.length = (held bytes fs[k.val].data).length := by
        rw [← hslv, octets_length]
      have fitK := fit fs[k.val] (List.getElem_mem hk)
      have startUs : (UScalar.cast .Usize fs[k.val].start).val = fs[k.val].start.val :=
        U32.cast_Usize_val_eq _
      obtain ⟨at_, hat, hatv⟩ := ok_of_spec
        (Usize.add_spec (x := offset) (y := UScalar.cast .Usize fs[k.val].start) (by
          rw [startUs]
          have : (draft d).length ≤ maxDraft := small
          unfold maxDraft at this
          scalar_tac))
      have atv : at_.val = offset.val + fs[k.val].start.val := by rw [hatv, startUs]
      obtain ⟨dd', hdd', hddv⟩ := laws.write dd at_ sl (by
        rw [atv, slLen, lenD]; exact fitK)
      have rowSmall : ¬ row ≥ F := by
        intro h
        have := (UScalar.le_equiv _ _).mp h
        omega
      obtain ⟨next, hn, hnAt⟩ := index_ok links.next row rowBound
      have nextRun : types.Links.impl.next links row = ok next := by
        simp only [types.Links.impl.next, rowSmall, ↓reduceIte, hn]
      have nextVal : next.val = nextOf links row.val := by
        unfold nextOf
        rw [getD_of_get hnAt]
      obtain ⟨k', hc, hcv⟩ := ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have kVal : k'.val = k.val + 1 := by simpa using hcv
      have lenD' : (draft dd').length = (draft d).length := by
        rw [hddv]
        have := writeAt_length (draft dd) at_.val sl.val (by
          rw [lenD, atv]; have : sl.val.length = sl.length := rfl; omega)
        unfold writeAt at this
        rw [this, lenD]
      have now' : octets (draft dd') =
          gathered bytes offset.val (octets (draft d)) (fs.take k'.val) := by
        rw [kVal, List.take_add_one,List.getElem?_eq_getElem hk, Option.toList_some,
          gathered_append, ← now, hddv]
        have e := octets_writeAt (draft dd) at_.val sl.val
        unfold writeAt at e
        rw [e, atv, hslv]
        rfl
      obtain ⟨d', run, res⟩ := ih k' next dd' (by omega)
        (by rw [kVal, Function.iterate_succ_apply', ← atRow, nextVal]) lenD' now'
      refine ⟨d', ?_, res⟩
      rw [step]
      simp only [more, ↓reduceIte, got, bind_ok, lift, hat, hsl, hdd', nextRun, hc, run]
  exact loop fs.length 0#usize c.head d (by simp) (by simp) rfl (by simp [gathered])

end Gather

section Header

/-- `finish4`'s copy loop puts the offset-zero header in front of the 60
zero octets. -/
theorem finish4_loop_spec (head : Slice U8) (ihl : Usize) (h60 : ihl.val ≤ 60)
    (hlen : ihl.val ≤ head.length) :
    ∃ h', reassembly.Ip.finish4_loop head ihl (Array.repeat 60#usize 0#u8) 0#usize = ok h' ∧
      h'.val = head.val.take ihl.val ++ List.replicate (60 - ihl.val) 0#u8 := by
  have loop : ∀ n (header : Array U8 60#usize) (k : Usize), n + k.val = ihl.val →
      header.val = head.val.take k.val ++ (List.replicate 60 0#u8).drop k.val →
      ∃ h', reassembly.Ip.finish4_loop head ihl header k = ok h' ∧
        h'.val = head.val.take ihl.val ++ List.replicate (60 - ihl.val) 0#u8 := by
    intro n
    induction n with
    | zero =>
      intro header k e now
      have stop : ¬ k < ihl := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
      refine ⟨header, by rw [reassembly.Ip.finish4_loop]; simp only [stop, ↓reduceIte], ?_⟩
      rw [now, show k.val = ihl.val by omega, List.drop_replicate]
    | succ n ih =>
      intro header k e now
      have more : k < ihl := (UScalar.lt_equiv _ _).mpr (by omega)
      have k60 : k < 60#usize := (UScalar.lt_equiv _ _).mpr (by simp; omega)
      have kh : k.val < head.length := by omega
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec head k kh)
      obtain ⟨k', hk', hk'v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have kv : k'.val = k.val + 1 := by simpa using hk'v
      obtain ⟨h', run, res⟩ := ih (Aeneas.Std.Array.set header k x) k' (by omega) (by
        rw [Array.set_val_eq, now, kv]
        have kh' : k.val < head.val.length := kh
        have tk : (head.val.take k.val).length = k.val := by
          simp only [List.length_take]; omega
        have tk1 : (head.val.take (k.val + 1)).length = k.val + 1 := by
          simp only [List.length_take]; omega
        apply List.ext_getElem?
        intro j
        by_cases jk : j = k.val
        · subst jk
          rw [List.getElem?_set_self (by simp; omega), List.getElem?_append_left (by omega),
            List.getElem?_take_of_lt (by omega), hxv, List.getElem?_eq_getElem kh']
        · rw [List.getElem?_set_ne (Ne.symm jk)]
          by_cases lo : j < k.val
          · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
              List.getElem?_take_of_lt lo, List.getElem?_take_of_lt (by omega)]
          · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), tk,
              tk1, List.getElem?_drop, List.getElem?_drop]
            congr 1
            omega)
      refine ⟨h', ?_, res⟩
      rw [reassembly.Ip.finish4_loop]
      simp only [more, ↓reduceIte, k60, hx, bind_ok, update_ok header k x (by simp; omega), hk', run]
  exact loop ihl.val (Array.repeat 60#usize 0#u8) 0#usize (by simp) (by simp)

theorem octets_get (l : List U8) (j : Nat) : (octets l)[j]? = l[j]?.map octet := by
  simp [octets]

/-- The low two bits replaced by an ECN codepoint. -/
theorem ecn_bits (x c : U8) (hc : c.val < 4) :
    ((x &&& 252#u8) ||| c).val = x.val / 4 * 4 + c.val := by
  have hx : x.val < 256 := by scalar_tac
  have all : ∀ a, a < 256 → ∀ b, b < 4 → (a &&& 252 ||| b) = a / 4 * 4 + b := by decide +kernel
  rw [UScalar.val_or, UScalar.val_and]
  exact all x.val hx c.val hc

/-- Don't Fragment and the reserved bit kept, More Fragments and the high
offset bits cleared. -/
theorem flag_bits (x : U8) : (x &&& 192#u8).val = x.val / 64 * 64 := by
  have hx : x.val < 256 := by scalar_tac
  have all : ∀ a, a < 256 → (a &&& 192) = a / 64 * 64 := by decide +kernel
  rw [UScalar.val_and]
  exact all x.val hx

open FictionetSpec.Ip (byteAt) in
/-- The header `finish4` writes, as octets, is the spec's rebuilt header:
Total Length, the flags and offset cleared (Don't Fragment and the reserved
bit kept), and the combined ECN codepoint (`IpSpec.reassembledEcn4`). -/
theorem rebuilt_octets (H : List U8) (n : Nat) (code b1 b2 b3 b6 : U8)
    (h60 : H.length ≤ 60) (h8 : 8 ≤ H.length) (small : H.length + n < 65536) (c4 : code.val < 4)
    (e1 : b1.val = H[1]!.val / 4 * 4 + code.val) (e2 : b2.val = (H.length + n) / 256)
    (e3 : b3.val = (H.length + n) % 256) (e6 : b6.val = H[6]!.val / 64 * 64) :
    octets (((((((H ++ List.replicate (60 - H.length) 0#u8).set 1 b1).set 2 b2).set 3 b3).set 6
      b6).set 7 0#u8).take H.length) = IpSpec.reassembledEcn4 (octets H) n code.val := by
  have oct : ∀ (b : U8) (v : Nat), b.val = v % 256 → octet b = UInt8.ofNat v := by
    intro b v h
    apply UInt8.toNat_inj.mp
    rw [octet_toNat, h]
    simp
  have byte : ∀ j, j < H.length → byteAt (octets H) j = H[j]!.val := by
    intro j hj
    simp [byteAt, octets, List.getElem?_eq_getElem hj, octet_toNat, getElem!_pos H j hj]
  have lenO : (octets H).length = H.length := octets_length H
  have lenA : (H ++ List.replicate (60 - H.length) 0#u8).length = 60 := by simp; omega
  have getA : ∀ j, j < H.length → (H ++ List.replicate (60 - H.length) 0#u8)[j]? = H[j]? :=
    fun j hj => List.getElem?_append_left hj
  have getO : ∀ j, j < H.length → (octets H)[j]? = some (octet H[j]!) := by
    intro j hj
    simp [octets, List.getElem?_eq_getElem hj, getElem!_pos H j hj]
  have sH : ∀ j, j < H.length → H[j]? = some H[j]! := fun j hj => by
    rw [List.getElem?_eq_getElem hj, getElem!_pos H j hj]
  have h1 : H[1]!.val < 256 := by scalar_tac
  have h6 : H[6]!.val < 256 := by scalar_tac
  apply List.ext_getElem?
  intro j
  unfold IpSpec.reassembledEcn4 IpSpec.reassembled4
  rw [octets_get]
  by_cases hj : j < H.length
  · rw [List.getElem?_take_of_lt hj]
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6 ∨ j = 7 ∨ (j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 6 ∧ j ≠ 7)
      by omega) with rfl | rfl | rfl | rfl | rfl | ⟨n1, n2, n3, n6, n7⟩
    all_goals
      simp (config := { decide := true }) only [List.getElem?_set, List.length_set, lenA, lenO, hj,
        ↓reduceIte, Option.map_some]
    · rw [byte 1 hj, oct b1 (H[1]!.val / 4 * 4 + code.val) (by rw [e1]; omega)]
    · rw [oct b2 ((H.length + n) / 256) (by rw [e2]; omega)]
    · rw [oct b3 (H.length + n) (by rw [e3])]
    · rw [byte 6 hj, oct b6 (H[6]!.val / 64 * 64) (by rw [e6]; omega)]
    · simp only [Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n6, Ne.symm n7, ↓reduceIte]
      rw [getA j hj, sH j hj, getO j hj, Option.map_some]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rfl


/-- The rebuilt header differs from the offset-zero header only in octets 1
to 7. -/
theorem rebuilt_same (h : List UInt8) (n code : Nat) :
    (IpSpec.reassembledEcn4 h n code).length = h.length ∧
      (IpSpec.reassembledEcn4 h n code)[0]? = h[0]? ∧
      (IpSpec.reassembledEcn4 h n code).drop 8 = h.drop 8 := by
  have dropSet : ∀ (l : List UInt8) (i : Nat) (v : UInt8), i < 8 → (l.set i v).drop 8 = l.drop 8 := by
    intro l i v hi
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]
  unfold IpSpec.reassembledEcn4 IpSpec.reassembled4
  refine ⟨by simp, ?_, ?_⟩
  · simp
  · rw [dropSet _ _ _ (by omega), dropSet _ _ _ (by omega), dropSet _ _ _ (by omega),
      dropSet _ _ _ (by omega), dropSet _ _ _ (by omega)]

open FictionetSpec.Ip (byteAt slice v4Ihl v4Protocol) in
/-- What `dispatch4` reads of a header is the same in the rebuilt header:
the IHL, the protocol, the two addresses and the options. -/
theorem rebuilt_fields (h : List UInt8) (n code : Nat) :
    v4Ihl (IpSpec.reassembledEcn4 h n code) = v4Ihl h ∧
      v4Protocol (IpSpec.reassembledEcn4 h n code) = v4Protocol h ∧
      IpSpec.source4 (IpSpec.reassembledEcn4 h n code) = IpSpec.source4 h ∧
      IpSpec.destination4 (IpSpec.reassembledEcn4 h n code) = IpSpec.destination4 h ∧
      IpSpec.optionsFault4 (IpSpec.reassembledEcn4 h n code) = IpSpec.optionsFault4 h := by
  obtain ⟨-, b0, d8⟩ := rebuilt_same h n code
  set r := IpSpec.reassembledEcn4 h n code
  have ihl : v4Ihl r = v4Ihl h := by simp [v4Ihl, byteAt, b0]
  have at8 : ∀ i, 8 ≤ i → r[i]? = h[i]? := by
    intro i hi
    have e := congrArg (fun l : List UInt8 => l[i - 8]?) d8
    simp only [List.getElem?_drop] at e
    rwa [show 8 + (i - 8) = i by omega] at e
  have from8 : ∀ k, 8 ≤ k → r.drop k = h.drop k := by
    intro k hk
    have : r.drop k = (r.drop 8).drop (k - 8) := by rw [List.drop_drop]; congr 1; omega
    rw [this, d8, List.drop_drop]
    congr 1
    omega
  refine ⟨ihl, ?_, ?_, ?_, ?_⟩
  · simp [v4Protocol, byteAt, at8 9 (by omega)]
  · simp [IpSpec.source4, slice, from8 12 (by omega)]
  · simp [IpSpec.destination4, slice, from8 16 (by omega)]
  · unfold IpSpec.optionsFault4 IpSpec.header4
    rw [ihl, List.drop_take, List.drop_take, from8 20 (by omega)]

end Header

section Lookup

/-- With distinct keys, the reassembly at a position is the one its key
looks up. -/
theorem lookup_at (m : IpSpec.Machine) (d : IpSpec.SlotsDistinct m) (pos : Nat)
    (hp : pos < m.slots.length) : m.lookup m.slots[pos].1 = some m.slots[pos].2 := by
  unfold IpSpec.Machine.lookup
  have some_ : (m.slots.find? (fun e => e.1 == m.slots[pos].1)).isSome := by
    rw [List.find?_isSome]
    exact ⟨m.slots[pos], List.getElem_mem hp, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp some_
  have mem := List.mem_of_find?_eq_some hx
  have same : x.1 = m.slots[pos].1 := by simpa using List.find?_some hx
  have eq : x = m.slots[pos] :=
    List.inj_on_of_nodup_map d mem (List.getElem_mem hp) same
  rw [hx, eq]
  rfl

end Lookup

section Gathered

variable {B : Type} (bytes : B → List U8)

/-- The data written after `offset`: `n` octets, each from a fragment that
holds it, when the fragments cover every octet below `n`
(`IpSpec.Reassembles`, RFC 791 3.2: any covering copy). -/
theorem gathered_reassembles (offset n : Nat) (d : List UInt8) (len : d.length = offset + n)
    (gs : List (engine.Fragment B)) (frags : List IpSpec.Fragment)
    (fit : ∀ f ∈ gs, offset + f.start.val + (held bytes f.data).length ≤ d.length)
    (same : ∀ f ∈ gs, fragment bytes f ∈ frags)
    (onto : ∀ g ∈ frags, ∃ f ∈ gs, fragment bytes f = g)
    (complete : ∀ pos, pos < n → ∃ g ∈ frags, g.start ≤ pos ∧ pos < g.finish) :
    IpSpec.Reassembles frags n (((gathered bytes offset d gs).drop offset).take n) := by
  have glen := gathered_length bytes offset d gs fit
  refine ⟨by simp [glen, len], ?_⟩
  intro pos byte at_
  have hpos : pos < n := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    simp [glen, len] at this
    omega
  rw [List.getElem?_take_of_lt hpos, List.getElem?_drop] at at_
  obtain ⟨g, hg, gs_, gf⟩ := complete pos hpos
  obtain ⟨f, hf, rfl⟩ := onto g hg
  have cov : Covers bytes offset (offset + pos) f := by
    simp only [Covers]
    simp only [fragment, IpSpec.Fragment.finish] at gs_ gf
    omega
  obtain ⟨f', hf', cov', get⟩ := (gathered_get bytes offset d gs fit (offset + pos)).2 ⟨f, hf, cov⟩
  rw [get] at at_
  refine ⟨fragment bytes f', same f' hf', ?_⟩
  simp only [Covers] at cov'
  simp only [IpSpec.Fragment.byteAt, fragment, show f'.start.val ≤ pos by omega, ↓reduceIte]
  rw [← at_]
  congr 1
  omega

end Gathered

section Ecn

/-- The codepoint `finish4` writes is one RFC 3168 5.3 allows: CE when a
fragment has it, otherwise the first fragment's (`ReassemblyEcn`). -/
theorem rust_ecn (codes : List Nat) (seen first : U8)
    (ce : (seen &&& 8#u8) ≠ 0#u8 ↔ 3 ∈ codes) (fc : first.val ∈ codes ∧ first.val < 4)
    (compatible : ∃ c, FictionetSpec.Ip.EcnReassembly codes c) :
    FictionetSpec.Ip.EcnReassembly codes
      (if (seen &&& 8#u8) != 0#u8 then 3#u8 else first).val := by
  obtain ⟨c, hc⟩ := compatible
  by_cases three : 3 ∈ codes
  · have set_ : ((seen &&& 8#u8) != 0#u8) = true := bne_iff_ne.mpr (ce.mpr three)
    simp only [set_, ↓reduceIte]
    refine ⟨by decide, fun _ => ⟨(hc.2.1 three).1, rfl⟩, ?_⟩
    intro code _ all
    show (3 : Nat) = code
    exact all 3 three
  · have clear : ((seen &&& 8#u8) != 0#u8) = false := by
      rw [bne_eq_false_iff_eq]
      by_contra h
      exact three (ce.mp h)
    simp only [clear, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fc.2, fun h => absurd h three, ?_⟩
    intro code _ all
    exact all first.val fc.1

end Ecn

section Finish

variable {B : Type} (bytes : B → List U8)

/-- `first_of` hands back the offset-zero record `zr`: the new one, or the
one the reassembly in row `found` holds. -/
theorem first_of_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (found : Usize) (zero : Option (engine.Zero B))
    (zr : engine.Zero B)
    (which : zero = some zr ∨ (zero = none ∧ ∃ r, found.val < S.val ∧
      s.slots.items.val[found.val]? = some (some r) ∧ r.zero = some zr)) :
    ∃ fst, reassembly.Ip.first_of inst s found zero = ok (some fst) ∧
      held bytes fst.header = held bytes zr.header ∧
      (HeldIn bytes zr.header → HeldIn bytes fst.header) ∧
      fst.field.val = zr.next_header_field.val ∧ fst.next = zr.next_header ∧
      held bytes fst.invoking = held bytes zr.invoking ∧
      (HeldIn bytes zr.invoking → HeldIn bytes fst.invoking) ∧
      fst.reportable = zr.reportable := by
  obtain ⟨h, hh, hhv, hhin⟩ := held_clone bytes laws zr.header
  obtain ⟨h1, hh1, hh1v, hh1in⟩ := held_clone bytes laws zr.invoking
  refine ⟨⟨h, UScalar.cast UScalarTy.Usize zr.next_header_field, zr.next_header, h1,
    zr.reportable⟩, ?_, hhv, hhin,
    U32.cast_Usize_val_eq _, rfl, hh1v, hh1in, rfl⟩
  rcases which with rfl | ⟨rfl, r, lt, item, hz⟩
  · simp [reassembly.Ip.first_of, hh, hh1, lift]
  · simp [reassembly.Ip.first_of, links_get_some s.slots found lt r item, hz, hh, hh1, lift]


/-- Total Length is a 16-bit field (RFC 791 3.1). -/
theorem totalLength_lt (p : List UInt8) : FictionetSpec.Ip.v4TotalLength p < 65536 := by
  unfold FictionetSpec.Ip.v4TotalLength FictionetSpec.Ip.be16 FictionetSpec.Ip.beNat
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
    List.cons_append, Nat.add_zero, show (2 : Nat) + 1 = 3 from rfl]
  have a := IpSpec.Interface.byteAt_lt p 2
  have b := IpSpec.Interface.byteAt_lt p 3
  omega

/-- What `finish4` needs of the offset-zero record of a finished IPv4
datagram: its header is 20 to 60 octets of IHL words with sound options, its
Protocol field is octet 9, and the datagram it quotes is 20 to 65,535
octets. -/
structure ZeroFacts4 (z : IpSpec.Zero) : Prop where
  long : 20 ≤ z.header.length
  short : z.header.length ≤ 60
  exact : z.header.length = FictionetSpec.Ip.v4Ihl z.header * 4
  clean : IpSpec.optionsFault4 z.header = none
  field : z.nextHeaderField = 9
  quoted : 20 ≤ z.invoking.length
  small : z.invoking.length ≤ 65535

/-- The offset-zero record of the fragment itself (`zero4of`). -/
theorem zeroFacts_new (cfg : IpSpec.Config) (p : List UInt8) (b : IpSpec.LinkCast)
    (ok_ : IpSpec.WellFormed4 p) (clean : IpSpec.optionsFault4 p = none) :
    ZeroFacts4 (IpSpec.zero4of cfg p b) := by
  obtain ⟨long, exact, clean', -, -, -, quoted, -⟩ := whole_input4 p ok_ clean
  have ihl : FictionetSpec.Ip.v4Ihl p < 16 := by unfold FictionetSpec.Ip.v4Ihl; omega
  have len : (IpSpec.header4 p).length = FictionetSpec.Ip.v4Ihl p * 4 := by
    unfold IpSpec.header4; simp only [List.length_take]
    have := ok_.2.2.2.1; have := ok_.2.2.2.2.1; omega
  have tl := totalLength_lt p
  refine ⟨long, by simp only [IpSpec.zero4of]; omega, exact, clean', rfl, quoted, ?_⟩
  simp only [IpSpec.zero4of, IpSpec.datagram4, List.length_take]
  omega

/-- A stored offset-zero record of an IPv4 reassembly (`Kept`, `Rel`). -/
theorem zeroFacts_stored {cfg : IpSpec.Config} {m : IpSpec.Machine} (kept : IpSpec.Kept cfg m)
    (headers : ∀ e ∈ m.slots, IpSpec.ZeroHasHeader e)
    (e : IpSpec.Key × IpSpec.Reassembly) (mem : e ∈ m.slots) (z : IpSpec.Zero)
    (stored : e.2.zero = some z)
    (k : List UInt8) (hk : e.1 = IpSpec.key4 k) : ZeroFacts4 z := by
  have v4 : ∃ a b c d, e.1 = .v4 a b c d := ⟨_, _, _, _, hk⟩
  obtain ⟨a', b', c', d', hv⟩ := v4
  obtain ⟨long, -, hdr⟩ := kept.zeroStored e mem z stored
  obtain ⟨-, short, field, -⟩ := hdr a' b' c' d' hv
  obtain ⟨exact, clean, small⟩ := kept.zero4 e mem z stored a' b' c' d' hv
  have quoted := headers e mem z stored
  rw [hv] at long quoted
  exact ⟨long, short, exact, clean, field, quoted, small⟩


/-- RFC 791 3.2 steps (14) to (16) (`Receive4.finish`, `Transition.finishFull4`):
`finish4` called on the fragment `piece` that completes the reassembly in row
`found` (at position `pos` of the slot chain), with the new offset-zero
record `zr0` if the fragment has offset 0, the end `nn` and what `scan`
found (`sc`), is the spec's step. The offset-zero header is no larger than
`sized` allows, so `finish4` rebuilds the header (`reassembledEcn4`), writes
every fragment's data into one draft (`Reassembles`), and dispatches the
datagram with the reassembly's row: taken, it is `Receive4.finish`;
refused, the engine frees the reassembly and it is `finishFull4`. -/
theorem finish4_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (packet : B) (ihl total : Usize) (link : types.LinkCast)
    (call : Fragment4Call bytes s packet ihl total link)
    (fits : 20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
      IpSpec.limit4 (conf s.config Q S F H))
    (room : IpSpec.Available (conf s.config Q S F H) m (IpSpec.key4 (octets (bytes packet))))
    (ends : ∀ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r →
      IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet))))
    (compatible : ∃ code, IpSpec.ReassemblyEcn (accumulated4 (conf s.config Q S F H) m
      (octets (bytes packet)) (linkCast link)).fragments code)
    (n : Nat) (z : IpSpec.Zero)
    (done : IpSpec.Finished (accumulated4 (conf s.config Q S F H) m (octets (bytes packet))
      (linkCast link)) n z)
    (sized : z.header.length + n ≤ IpSpec.limit4 (conf s.config Q S F H))
    (arms : Dispatch4Arms bytes inst s m)
    (found : Usize) (pos : Nat) (piece : engine.Fragment B) (zr0 : Option (engine.Zero B))
    (nn : U32) (sc : reassembly.Scan)
    (row : (rowsOf s.slots s.slot_chain)[pos]? = some found.val)
    (hkey : (m.slots[pos]?).map Prod.fst = some (IpSpec.key4 (octets (bytes packet))))
    (hpiece : fragment bytes piece = IpSpec.piece4 (octets (bytes packet)))
    (pieceIn : FragmentIn bytes piece)
    (hzero : zr0.map (zero bytes) = IpSpec.zeroIf4 (conf s.config Q S F H)
      (octets (bytes packet)) (linkCast link) (IpSpec.piece4 (octets (bytes packet))))
    (zeroIn : ∀ zr ∈ zr0, HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking)
    (hn : nn.val = n)
    (ce : (sc.seen &&& 8#u8) ≠ 0#u8 ↔ 3 ∈ (accumulated4 (conf s.config Q S F H) m
      (octets (bytes packet)) (linkCast link)).fragments.map IpSpec.Fragment.ecn)
    (first : sc.first_code.val ∈ (accumulated4 (conf s.config Q S F H) m
      (octets (bytes packet)) (linkCast link)).fragments.map IpSpec.Fragment.ecn ∧
      sc.first_code.val < 4) :
    ∃ s', reassembly.Ip.finish4 inst s found piece zr0 nn sc = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' := by
  -- The held reassembly at position `pos`.
  obtain ⟨okS, xs, holdS, okF, inSlots, rin⟩ := rel.slots
  have lenx : xs.length = m.slots.length := inSlots.length_eq
  have hposm : pos < m.slots.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hkey
    cases hkey
  have hposx : pos < xs.length := by omega
  obtain ⟨r, hr, item⟩ := holdS.items pos hposx
  rw [row] at hr
  cases hr
  have foundS : found.val < S.val := by
    have rows1 : [s.slot_chain].flatMap (rowsOf s.slots) = rowsOf s.slots s.slot_chain := by
      simp
    have := okS.below found.val (by rw [rows1]; exact List.mem_of_getElem? row)
    have := okS.fresh
    omega
  obtain ⟨fs, holdF, ⟨-, gs, perm, -, -, ej⟩, inside⟩ := inSlots.get hposx hposm
  simp only [List.get_eq_getElem] at ej
  have kp : m.slots[pos].1 = IpSpec.key4 (octets (bytes packet)) := by
    rw [List.getElem?_eq_getElem hposm] at hkey
    simpa using hkey
  have look : m.lookup (IpSpec.key4 (octets (bytes packet))) = some m.slots[pos].2 := by
    rw [← kp]
    exact lookup_at m rel.distinct pos hposm
  have memE : m.slots[pos] ∈ m.slots := List.getElem_mem hposm
  have r0frags : m.slots[pos].2.fragments = gs.map (fragment bytes) := by rw [ej]; rfl
  have r0last : m.slots[pos].2.last = xs[pos].last.map (fun x => x.val) := by rw [ej]; rfl
  have r0zero : m.slots[pos].2.zero = xs[pos].zero.map (zero bytes) := by rw [ej]; rfl
  -- The reassembly the spec finishes.
  have accF : (accumulated4 (conf s.config Q S F H) m (octets (bytes packet))
      (linkCast link)).fragments =
      gs.map (fragment bytes) ++ [IpSpec.piece4 (octets (bytes packet))] := by
    simp [accumulated4, look, IpSpec.accumulate, r0frags]
  have accL : (accumulated4 (conf s.config Q S F H) m (octets (bytes packet))
      (linkCast link)).last =
      IpSpec.FinalEnd m.slots[pos].2.last (IpSpec.piece4 (octets (bytes packet))) := by
    simp [accumulated4, look, IpSpec.accumulate]
  have accZ : (accumulated4 (conf s.config Q S F H) m (octets (bytes packet))
      (linkCast link)).zero =
      match IpSpec.zeroIf4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link)
        (IpSpec.piece4 (octets (bytes packet))) with
      | some z => some z
      | none => m.slots[pos].2.zero := by
    unfold accumulated4; rw [look]; rfl
  obtain ⟨dlast, dcomplete, dzero⟩ := done
  -- The offset-zero record: the fragment's own, or the one held.
  obtain ⟨zr, which, zv, zrIn, facts⟩ : ∃ zr : engine.Zero B,
      (zr0 = some zr ∨ (zr0 = none ∧ ∃ r, found.val < S.val ∧
        s.slots.items.val[found.val]? = some (some r) ∧ r.zero = some zr)) ∧
      zero bytes zr = z ∧ (HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking) ∧
      ZeroFacts4 z := by
    cases hz0 : zr0 with
    | some zr =>
      rw [hz0] at hzero
      have zSome : (accumulated4 (conf s.config Q S F H) m (octets (bytes packet))
          (linkCast link)).zero = some (zero bytes zr) := by
        rw [accZ, ← hzero]
        rfl
      rw [zSome] at dzero
      have zEq := Option.some.inj dzero
      refine ⟨zr, .inl rfl, zEq, zeroIn zr (by simp [hz0]), ?_⟩
      have start0 : (IpSpec.piece4 (octets (bytes packet))).start = 0 := by
        by_contra h
        simp [IpSpec.zeroIf4, h] at hzero
      have newZ : zero bytes zr = IpSpec.zero4of (conf s.config Q S F H)
          (octets (bytes packet)) (linkCast link) := by
        simpa [IpSpec.zeroIf4, start0] using hzero
      rw [← zEq, newZ]
      exact zeroFacts_new _ _ _ call.wf call.clean.1
    | none =>
      rw [hz0] at hzero
      have zHeld : (accumulated4 (conf s.config Q S F H) m (octets (bytes packet))
          (linkCast link)).zero = m.slots[pos].2.zero := by
        rw [accZ, ← hzero]; rfl
      rw [zHeld] at dzero
      have stored := dzero
      rw [r0zero] at dzero
      obtain ⟨zr, hzr, zEq⟩ := Option.map_eq_some_iff.mp dzero
      refine ⟨zr, .inr ⟨rfl, xs[pos], foundS, item, hzr⟩, zEq,
        rin xs[pos] (List.getElem_mem hposx) zr hzr, ?_⟩
      exact zeroFacts_stored kept rel.zeroHeaders m.slots[pos] memE z stored _ kp
  -- Every fragment of the finished reassembly ends at or before `n`.
  have pieceFin : (IpSpec.piece4 (octets (bytes packet))).finish ≤ n := by
    rw [accL] at dlast
    unfold IpSpec.FinalEnd at dlast
    cases hm : (IpSpec.piece4 (octets (bytes packet))).more with
    | true =>
      rw [hm] at dlast
      exact ((ends _ look).1 n (by simpa using dlast)).1
    | false =>
      rw [hm] at dlast
      simp at dlast
      omega
  have heldFin : ∀ f ∈ m.slots[pos].2.fragments, f.finish ≤ n := by
    intro f hf
    rw [accL] at dlast
    unfold IpSpec.FinalEnd at dlast
    cases hm : (IpSpec.piece4 (octets (bytes packet))).more with
    | true =>
      rw [hm] at dlast
      exact kept.ends _ memE n (by simpa using dlast) f hf
    | false =>
      rw [hm] at dlast
      have := (ends _ look).2 hm f hf
      simp at dlast
      omega
  have fsFin : ∀ f ∈ fs, f.start.val + (held bytes f.data).length ≤ n := by
    intro f hf
    have mem : fragment bytes f ∈ m.slots[pos].2.fragments := by
      rw [r0frags]
      exact List.mem_map.mpr ⟨f, perm.symm.mem_iff.mp hf, rfl⟩
    exact heldFin _ mem
  -- `first_of` and the offset-zero header.
  obtain ⟨fst, hfirst, hhdr, hhdrIn, hfield, hnext, hinv, hinvIn, hrep⟩ :=
    first_of_spec bytes laws s found zr0 zr which
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws fst.header (hhdrIn zrIn.1)
  have zfield : zr.next_header_field.val = 9 := by
    have := facts.field
    rw [← zv] at this
    exact this
  have zh : z.header = (octets sl.val).set 9 (octet zr.next_header) := by
    rw [← zv, hslv, hhdr, ← zfield]
    rfl
  have slLen : sl.val.length = z.header.length := by
    rw [zh, List.length_set, octets_length]
  have L20 := facts.long
  have L60 := facts.short
  have Lv : (Slice.len sl).val = z.header.length := by rw [Slice.len_val, ← slLen]
  have nSmall : z.header.length + n ≤ 65535 := by
    have := sized; unfold IpSpec.limit4 at this; omega
  -- The size check passes.
  obtain ⟨k, hk, hkv⟩ := limit4_spec s.config Q S F H
  have c64 : (UScalar.cast .U64 (Slice.len sl)).val = (Slice.len sl).val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rw [Lv]; simp; omega)
  have n64 : (UScalar.cast .U64 nn).val = n := by
    rw [UScalar.cast_val_eq, ← hn]; have := nn.hBounds; simp at this ⊢; omega
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 (Slice.len sl))
    (y := UScalar.cast .U64 nn) (by rw [c64, n64, Lv]; scalar_tac))
  have fitsLimit : ¬ i2 > k := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    rw [hi2v, c64, n64, Lv, hkv] at this
    omega
  -- The codepoint.
  have hcode : (if (sc.seen &&& 8#u8) != 0#u8 then (ok 3#u8 : Result U8) else ok sc.first_code) =
      ok (if (sc.seen &&& 8#u8) != 0#u8 then 3#u8 else sc.first_code) := by
    split <;> rfl
  set code : U8 := if (sc.seen &&& 8#u8) != 0#u8 then 3#u8 else sc.first_code with hcodeDef
  have ecn := rust_ecn _ sc.seen sc.first_code ce first compatible
  rw [← hcodeDef] at ecn
  have c4 : code.val < 4 := ecn.1
  -- The datagram's length.
  have n32 : (UScalar.cast .Usize nn).val = n := by rw [U32.cast_Usize_val_eq, hn]
  obtain ⟨outLen, hout, houtv⟩ := ok_of_spec (Usize.add_spec (x := Slice.len sl)
    (y := UScalar.cast .Usize nn) (by rw [n32, Lv]; scalar_tac))
  have outV : outLen.val = z.header.length + n := by rw [houtv, n32, Lv]
  -- The rebuilt header.
  obtain ⟨h1, hh1, hh1v⟩ := finish4_loop_spec sl (Slice.len sl) (by omega)
    (by rw [Slice.len_val])
  have h1v : h1.val = sl.val ++ List.replicate (60 - z.header.length) 0#u8 := by
    rw [hh1v, Lv, ← slLen, List.take_length]
  have f60 : fst.field < 60#usize := (UScalar.lt_equiv _ _).mpr (by
    rw [hfield, zfield]; simp)
  have f9 : fst.field.val = 9 := by rw [hfield, zfield]
  set H' := sl.val.set 9 zr.next_header with hH'
  have H'len : H'.length = z.header.length := by rw [hH', List.length_set, slLen]
  have h2v : (Aeneas.Std.Array.set h1 fst.field fst.next).val =
      H' ++ List.replicate (60 - z.header.length) 0#u8 := by
    rw [Array.set_val_eq, h1v, f9, hnext, hH', List.set_append_left _ _ (by omega)]
  have upd2 := update_ok h1 fst.field fst.next (by rw [f9]; simp)
  set h2 := Aeneas.Std.Array.set h1 fst.field fst.next with hh2
  have get2 : ∀ j, j < z.header.length → h2.val[j]? = H'[j]? := by
    intro j hj
    rw [h2v, List.getElem?_append_left (by omega)]
  obtain ⟨pr, hpr, hprv⟩ := index_ok h2 9#usize (by simp)
  have prEq : pr = zr.next_header := by
    have := get2 9 (by omega)
    rw [show h2.val[9]? = some pr from hprv, hH', List.getElem?_set_self (by omega)] at this
    exact Option.some.inj this
  obtain ⟨i6, hi6, hi6v⟩ := index_ok h2 1#usize (by simp)
  have i6Eq : i6 = H'[1]! := by
    have := get2 1 (by omega)
    rw [show h2.val[1]? = some i6 from hi6v, List.getElem?_eq_getElem (by omega)] at this
    rw [getElem!_pos H' 1 (by omega)]
    exact Option.some.inj this
  set i8 := (i6 &&& 252#u8) ||| code with hi8
  have upd3 := update_ok h2 1#usize i8 (by simp)
  set h3 := Aeneas.Std.Array.set h2 1#usize i8 with hh3
  obtain ⟨i9, hi9, hi9v⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := outLen) (y := 8#i32)
    (by simp) (by
      have nb : 32 ≤ UScalarTy.Usize.numBits := by
        simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp_all
      have e8 : (8#i32).val = 8 := rfl
      rw [e8]; omega))
  set i10 := UScalar.cast .U8 i9 with hi10
  have upd4 := update_ok h3 2#usize i10 (by simp)
  set h4 := Aeneas.Std.Array.set h3 2#usize i10 with hh4
  set i11 := UScalar.cast .U8 outLen with hi11
  have upd5 := update_ok h4 3#usize i11 (by simp)
  set h5 := Aeneas.Std.Array.set h4 3#usize i11 with hh5
  obtain ⟨i12, hi12, hi12v⟩ := index_ok h5 6#usize (by simp)
  have i12Eq : i12 = H'[6]! := by
    have e : h5.val[6]? = H'[6]? := by
      simp only [hh5, hh4, hh3, Array.set_val_eq]
      rw [List.getElem?_set_ne (by simp), List.getElem?_set_ne (by simp),
        List.getElem?_set_ne (by simp), get2 6 (by omega)]
    rw [show h5.val[6]? = some i12 from hi12v, List.getElem?_eq_getElem (by omega)] at e
    rw [getElem!_pos H' 6 (by omega)]
    exact Option.some.inj e
  set i13 := i12 &&& 192#u8 with hi13
  have upd6 := update_ok h5 6#usize i13 (by simp)
  set h6 := Aeneas.Std.Array.set h5 6#usize i13 with hh6
  obtain ⟨x7, hx7, -⟩ := index_mut_ok h6 7#usize (by simp)
  set h7 := Aeneas.Std.Array.set h6 7#usize 0#u8 with hh7
  have h7v : h7.val = (((((H' ++ List.replicate (60 - H'.length) 0#u8).set 1 i8).set 2 i10).set 3
      i11).set 6 i13).set 7 0#u8 := by
    simp only [hh7, hh6, hh5, hh4, hh3, Array.set_val_eq, h2v, H'len]
    rfl
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := Slice.len sl }
      h7.to_slice (by simp [Lv]; omega))
  have i10v : i10.val = (z.header.length + n) / 256 := by
    have s8 : (8#i32).toNat = 8 := rfl
    rw [hi10, UScalar.cast_val_eq, hi9v.1, Nat.shiftRight_eq_div_pow, outV, s8]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have i11v : i11.val = (z.header.length + n) % 256 := by
    rw [hi11, UScalar.cast_val_eq, outV]; simp
  have rebuilt : octets s1.val = IpSpec.reassembledEcn4 z.header n code.val := by
    rw [hs1v.1, Array.val_to_slice, h7v]
    have e := rebuilt_octets H' n code i8 i10 i11 i13 (by omega) (by omega) (by omega) c4
      (by rw [hi8, ecn_bits _ _ c4, i6Eq]) (by rw [i10v, H'len])
      (by rw [i11v, H'len]) (by rw [hi13, flag_bits, i12Eq])
    simp only [List.slice, List.drop_zero, Nat.sub_zero, Lv]
    rw [← H'len, e, hH', octets_set, ← zh]
  have s1len : s1.length = z.header.length := by rw [hs1v.2, Lv]
  -- The draft: the header, then every fragment's data.
  obtain ⟨d0, hd0, hd0v⟩ := laws.fresh outLen (by rw [outV]; unfold maxDraft; omega)
  have L60' : Slice.len sl ≤ 60#usize := (UScalar.le_equiv _ _).mpr (by rw [Lv]; simp; omega)
  obtain ⟨d1, hd1, hd1v⟩ := laws.write d0 0#usize s1 (by
    rw [hd0v, List.length_replicate, s1len, outV]; simp)
  have d1v : octets (draft d1) =
      IpSpec.reassembledEcn4 z.header n code.val ++ List.replicate n 0 := by
    have s1l : s1.length = z.header.length := s1len
    rw [hd1v, hd0v, show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append,
      Nat.zero_add, s1l, outV, List.drop_replicate,
      show z.header.length + n - z.header.length = n by omega]
    simp only [octets, List.map_append, List.map_replicate]
    rw [show List.map octet s1.val = octets s1.val from rfl, rebuilt]
    rfl
  have d1len : (octets (draft d1)).length = z.header.length + n := by
    rw [d1v, List.length_append, (rebuilt_same _ _ _).1, List.length_replicate]
  have chainRun : reassembly.Ip.slot_fragments inst s found = ok xs[pos].fragments := by
    simp [reassembly.Ip.slot_fragments, links_get_some s.slots found foundS _ item]
  have fragRows : ∀ r ∈ rowsOf s.fragments xs[pos].fragments, r < F.val := by
    intro r hr
    have := okF.below r (List.mem_flatMap.mpr ⟨xs[pos].fragments,
      List.mem_map.mpr ⟨xs[pos], List.getElem_mem hposx, rfl⟩, hr⟩)
    have := okF.fresh
    omega
  obtain ⟨d2, hd2, hd2v⟩ := gather_spec bytes laws s.fragments xs[pos].fragments fs holdF fragRows
    inside (Slice.len sl) d1 (by rw [← octets_length, d1len]; unfold maxDraft; omega)
    (by
      intro f hf
      rw [← octets_length, d1len, Lv]
      have := fsFin f hf
      omega)
  have d2len : (octets (draft d2)).length = z.header.length + n := by
    rw [hd2v, gathered_length bytes _ _ _ (by
      intro f hf; rw [d1len, Lv]; have := fsFin f hf; omega), d1len]
  have pStart : (UScalar.cast .Usize piece.start).val = piece.start.val := U32.cast_Usize_val_eq _
  have pFin : piece.start.val + (held bytes piece.data).length ≤ n := by
    have := pieceFin
    rw [← hpiece] at this
    exact this
  obtain ⟨at_, hat, hatv⟩ := ok_of_spec (Usize.add_spec (x := Slice.len sl)
    (y := UScalar.cast .Usize piece.start) (by rw [pStart, Lv]; scalar_tac))
  have atv : at_.val = z.header.length + piece.start.val := by rw [hatv, pStart, Lv]
  obtain ⟨ps, hps, hpsv⟩ := held_bytes bytes laws piece.data pieceIn
  have psLen : ps.length = (held bytes piece.data).length := by
    rw [← hpsv, octets_length]
  obtain ⟨d3, hd3, hd3v⟩ := laws.write d2 at_ ps (by
    rw [atv, psLen, ← octets_length, d2len]; omega)
  have d3v : octets (draft d3) = gathered bytes (Slice.len sl).val (octets (draft d1))
      (fs ++ [piece]) := by
    rw [hd3v, gathered_append, ← hd2v]
    have e := octets_writeAt (draft d2) at_.val ps.val
    unfold writeAt at e
    rw [e, atv, hpsv, Lv]
    rfl
  obtain ⟨whole, hwhole, hwholev⟩ := laws.finish d3
  obtain ⟨t, ht, htv⟩ := laws.clone whole
  -- The two ranges `dispatch4` gets: the rebuilt header and the data.
  have fitAll : ∀ f ∈ fs ++ [piece], (Slice.len sl).val + f.start.val +
      (held bytes f.data).length ≤ (octets (draft d1)).length := by
    intro f hf
    rw [d1len, Lv]
    rcases List.mem_append.mp hf with hf | hf
    · have := fsFin f hf; omega
    · rw [List.mem_singleton] at hf; subst hf; omega
  obtain ⟨G, hG⟩ : ∃ G, G = gathered bytes (Slice.len sl).val (octets (draft d1))
      (fs ++ [piece]) := ⟨_, rfl⟩
  have d3G : octets (draft d3) = G := by rw [d3v, hG]
  have GLen : G.length = z.header.length + n := by
    rw [hG, gathered_length bytes _ _ _ fitAll, d1len]
  have wholeLen : (bytes whole).length = z.header.length + n := by
    rw [hwholev, ← octets_length, d3G, GLen]
  have Gget : ∀ i, i < z.header.length → G[i]? = (octets (draft d1))[i]? := by
    intro i hi
    rw [hG]
    exact (gathered_get bytes (Slice.len sl).val (octets (draft d1)) (fs ++ [piece]) fitAll i).1
      (by intro f _ cov; simp only [Covers] at cov; rw [Lv] at cov; omega)
  have hdrV : held bytes { buf := t, span := { start := 0#usize, «end» := Slice.len sl } } =
      IpSpec.reassembledEcn4 z.header n code.val := by
    have e : held bytes { buf := t, span := { start := 0#usize, «end» := Slice.len sl } } =
        (octets (draft d3)).take z.header.length := by
      simp only [held, htv, hwholev, show (0#usize).val = 0 from rfl, List.drop_zero,
        Nat.sub_zero, Lv, octets, List.map_take]
    rw [e, d3G]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < z.header.length
    · rw [List.getElem?_take_of_lt hi, Gget i hi, d1v,
        List.getElem?_append_left (by rw [(rebuilt_same _ _ _).1]; exact hi)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by
        rw [(rebuilt_same _ _ _).1]; omega)]
  obtain ⟨out, houtD⟩ : ∃ out, out = (G.drop z.header.length).take n := ⟨_, rfl⟩
  have payV : held bytes { buf := whole, span := { start := Slice.len sl, «end» := outLen } } =
      out := by
    have e : held bytes { buf := whole, span := { start := Slice.len sl, «end» := outLen } } =
        ((octets (draft d3)).drop z.header.length).take n := by
      simp only [held, hwholev, Lv, outV, show z.header.length + n - z.header.length = n by omega,
        octets, List.map_take, List.map_drop]
    rw [e, d3G, houtD]
  -- The data is a reassembly the spec allows.
  have reassembled : IpSpec.Reassembles (accumulated4 (conf s.config Q S F H) m
      (octets (bytes packet)) (linkCast link)).fragments n out := by
    rw [houtD, hG, ← Lv]
    apply gathered_reassembles bytes (Slice.len sl).val n (octets (draft d1)) (by rw [d1len, Lv])
      (fs ++ [piece]) _ fitAll
    · intro f hf
      rw [accF]
      rcases List.mem_append.mp hf with hf | hf
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨f, perm.symm.mem_iff.mp hf, rfl⟩)
      · rw [List.mem_singleton] at hf; subst hf; rw [hpiece]; simp
    · intro g hg
      rw [accF] at hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        exact ⟨f, List.mem_append_left _ (perm.mem_iff.mp hf), rfl⟩
      · rw [List.mem_singleton] at hg; subst hg
        exact ⟨piece, by simp, hpiece⟩
    · obtain ⟨n', hn', cover⟩ := dcomplete
      rw [dlast] at hn'
      cases hn'
      exact cover
  -- What `dispatch4` is handed is `Input4`.
  have zinv : z.invoking = held bytes zr.invoking := by rw [← zv]; rfl
  have zrep : z.reportable = zr.reportable := by rw [← zv]; rfl
  have longSl : 20 ≤ sl.val.length := by omega
  obtain ⟨src, dst, hsrc, hdst, es, ed⟩ := addresses4 sl longSl
  have setDrop : ∀ k, 9 < k → (z.header).drop k = (octets sl.val).drop k := by
    intro k hk
    rw [zh]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]
  have srcZ : IpSpec.source4 z.header = a4 src := by
    rw [← es]
    simp only [IpSpec.source4, FictionetSpec.Ip.slice, setDrop 12 (by omega)]
  have dstZ : IpSpec.destination4 z.header = a4 dst := by
    rw [← ed]
    simp only [IpSpec.destination4, FictionetSpec.Ip.slice, setDrop 16 (by omega)]
  have protoZ : FictionetSpec.Ip.v4Protocol z.header = pr.val := by
    rw [prEq, zh]
    simp only [FictionetSpec.Ip.v4Protocol, FictionetSpec.Ip.byteAt]
    rw [List.getElem?_set_self (by rw [octets_length]; omega)]
    simp [octet_toNat]
  have outLen' : out.length = n := by
    rw [houtD, List.length_take, List.length_drop, GLen, Nat.add_sub_cancel_left, Nat.min_self]
  have nLe : n ≤ 65535 := le_trans (Nat.le_add_left n _) nSmall
  have inp : Input4 bytes src dst pr
      { buf := t, span := { start := 0#usize, «end» := Slice.len sl } }
      { buf := whole, span := { start := Slice.len sl, «end» := outLen } } fst.invoking :=
    { headerIn := ⟨by simp, by simp [htv, wholeLen, Lv]⟩
      payloadIn := ⟨by simp [Lv, outV], by simp [wholeLen, outV]⟩
      invokingIn := hinvIn zrIn.2
      long := by rw [hdrV, (rebuilt_same _ _ _).1]; exact facts.long
      exact := by
        rw [hdrV, (rebuilt_same _ _ _).1, (rebuilt_fields _ _ _).1]; exact facts.exact
      clean := by rw [hdrV, (rebuilt_fields _ _ _).2.2.2.2]; exact facts.clean
      source := by rw [hdrV, (rebuilt_fields _ _ _).2.2.1, srcZ]
      destination := by rw [hdrV, (rebuilt_fields _ _ _).2.2.2.1, dstZ]
      protocol := by rw [hdrV, (rebuilt_fields _ _ _).2.1, protoZ]
      quoted := by rw [hinv, ← zinv]; exact facts.quoted
      small := by
        rw [payV, hinv, ← zinv, outLen']
        exact Nat.lt_of_le_of_lt (Nat.add_le_add nLe facts.small) (by norm_num) }
  -- The dispatch, with the reassembly's row.
  have frees : Frees s m found (m.put (IpSpec.key4 (octets (bytes packet))) none) :=
    .inr ⟨pos, _, row, hkey, rfl⟩
  obtain ⟨r, s', hdisp, outD⟩ := arms found _ frees src dst pr _ _ fst.invoking fst.reportable
    true inp
  rw [hdrV, payV, hinv, ← zinv, hrep, ← zrep] at outD
  have run : reassembly.Ip.finish4 inst s found piece zr0 nn sc =
      (if r then ok (true, s') else do
        let s2 ← reassembly.Ip.free_slot inst s' found
        ok (true, s2)) := by
    rw [reassembly.Ip.finish4]
    simp only [hfirst, bind_ok, hsl, lift, hi2, hk, fitsLimit, ↓reduceIte, hcode, hout, hh1, f60,
      upd2, ← hi8, ← hi10, ← hi11, ← hi13, hsrc, hdst, hpr, hi6, upd3, hi9, upd4, upd5, hi12, upd6,
      hx7, hd0, L60', Array.index_SliceIndexRangeToUsizeSlice]
    cases r <;> simp [← hh7, hs1, hd1, chainRun, hd2, hat, hps, hd3, hwhole, ht, hdisp]
  obtain ⟨cfg', hs, outR⟩ := outD
  cases r with
  | true =>
    simp only [↓reduceIte] at outR
    obtain ⟨mid, after, d4, drain, fitA, relA⟩ := outR
    refine ⟨s', by rw [run]; rfl, cfg', hs, after, .accept (.packet4 m mid after _ _
      (.finish m mid _ _ _ n z out code.val call.wf call.addressed call.clean call.fragmented
        (Or.inl rfl) fits room ends ⟨dlast, dcomplete, dzero⟩ sized reassembled ecn d4) drain)
      fitA, relA⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at outR
    obtain ⟨same, ⟨mid, after, d4, drain⟩, nofit⟩ := outR
    subst same
    obtain ⟨s1, ⟨c, l, ch, f, v, -, -, hfree, hs1eq, -⟩, rel1⟩ :=
      frees_rel bytes inst s' m rel found _ frees
    have cfg1 : s1.config = s'.config := by rw [hs1eq]
    have hstep : HandlesStep s' s1 := by
      rw [hs1eq]; exact handlesStep_freed s' _ l ch f v (HandlesStep.refl _)
    refine ⟨s1, by rw [run]; simp [hfree], cfg1, hstep, _,
      .accept (.finishFull4 m mid _ _ _ n z out code.val call.wf call.addressed call.clean
        call.fragmented (Or.inl rfl) fits room ends ⟨dlast, dcomplete, dzero⟩ sized reassembled
        ecn d4 (fun ⟨a, dr, fi⟩ => nofit ⟨mid, a, d4, dr, fi⟩)) (by rw [← cfg1]; exact rel1.fits),
      rel1⟩
end Finish



section Arm

variable {B : Type} (bytes : B → List U8)

/-- Erasing a key leaves no reassembly under it. -/
theorem lookup_put_self (m : IpSpec.Machine) (k : IpSpec.Key) : (m.put k none).lookup k = none := by
  simp only [IpSpec.Machine.lookup, IpSpec.Machine.put_eq, List.append_nil, Option.map_eq_none_iff,
    List.find?_eq_none, List.mem_filter, bne_iff_ne, ne_eq, beq_iff_eq]
  intro e he same
  exact he.2 same

/-- Erasing another key keeps a reassembly. -/
theorem lookup_put_other (m : IpSpec.Machine) (k k' : IpSpec.Key) (ne : k ≠ k') {r : IpSpec.Reassembly}
    (look : m.lookup k' = some r) : (m.put k none).lookup k' ≠ none := by
  obtain ⟨e, he, ek, -⟩ := IpSpec.lookup_mem look
  simp only [IpSpec.Machine.lookup, IpSpec.Machine.put_eq, List.append_nil, ne_eq,
    Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter, bne_iff_ne, beq_iff_eq, not_forall,
    not_not]
  exact ⟨e, ⟨he, by rw [ek]; exact fun h => ne h.symm⟩, ek⟩

/-- The row `Frees` names for a held key is that key's position. -/
theorem frees_held {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    {found : Usize} {k : IpSpec.Key} {r : IpSpec.Reassembly}
    (fr : Frees s m found (m.put k none)) (look : m.lookup k = some r) (big : types.END ≥ S)
    (small : found.val < S.val) :
    ∃ pos : Nat, (rowsOf s.slots s.slot_chain)[pos]? = some found.val ∧
      (m.slots[pos]?).map Prod.fst = some k := by
  rcases fr with ⟨hE, -⟩ | ⟨pos, k', row, hk, meq⟩
  · rw [hE] at small
    have := (UScalar.le_equiv _ _).mp big
    omega
  · refine ⟨pos, row, ?_⟩
    rw [hk]
    by_cases same : k' = k
    · rw [same]
    · exfalso
      have a := lookup_put_other m k' k same look
      rw [← meq, lookup_put_self] at a
      exact a rfl

/-- A codepoint `scan` reports as the first is the new fragment's or a held
one's. -/
theorem first_code_mem (fs : List (engine.Fragment B)) (c : Nat) :
    fs.foldl (fun c f => if f.arrival.val = 0 then f.ecn.val % 4 else c) c = c ∨
      ∃ f ∈ fs, fs.foldl (fun c f => if f.arrival.val = 0 then f.ecn.val % 4 else c) c =
        f.ecn.val % 4 := by
  induction fs generalizing c with
  | nil => exact .inl rfl
  | cons f fs ih =>
    simp only [List.foldl_cons]
    rcases ih (if f.arrival.val = 0 then f.ecn.val % 4 else c) with h | ⟨g, hg, h⟩
    · rw [h]
      split
      · exact .inr ⟨f, List.mem_cons_self, rfl⟩
      · exact .inl rfl
    · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h⟩

end Arm

section FinishArm

variable {B : Type} (bytes : B → List U8)

/-- RFC 791 3.2 steps (14) to (16) (`Receive4.finish`, `Transition.finishFull4`):
an aligned fragment, short enough, with a slot and an end that fits, no CE
with Not-ECT, that completes its datagram with an offset-zero header no
larger than the receive limit allows is taken: the datagram is
reassembled and dispatched, or dropped with its reassembly when its result
has no room. -/
theorem fragment4_finish {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (aligned : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))))
    (fits : 20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
      IpSpec.limit4 (conf s.config Q S F H))
    (room : IpSpec.Available (conf s.config Q S F H) m (IpSpec.key4 (octets (bytes packet))))
    (ends : ∀ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r →
      IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet))))
    (compatible : ∃ code, IpSpec.ReassemblyEcn
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)).fragments
        code)
    (n : Nat) (z : IpSpec.Zero)
    (done : IpSpec.Finished
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)) n z)
    (sized : z.header.length + n ≤ IpSpec.limit4 (conf s.config Q S F H))
    (arms : Dispatch4Arms bytes inst s m) :
    Fragment4Step bytes inst s m packet ihl total link := by
  -- What `fragment4` reads, as `fragment4_setup` reads it, keeping all of `scan`.
  obtain ⟨sl, flags, start, length, finish, src, dst, pr, idn, hsl, hv, hf, more, hstart, startV,
    hlen, lengthV, hfin, finishV, hsrc, hdst, hpr, hidn, hk⟩ :=
    fragment4_front bytes laws s packet ihl total link call
  obtain ⟨found, hd, fs, hfound, hhold, holdF, inside, sorted, fsEnds, ecns, perm, lastV, zeroV,
    foundV, frees, row0⟩ := fragment4_held bytes inst s m rel kept.ecn kept.fragmentEnd src dst pr idn
  rw [hk] at perm lastV zeroV foundV frees row0
  have long : 20 ≤ sl.val.length := by
    have := call.wf.1; rw [← hv, octets_length] at this; exact this
  obtain ⟨i13, hi13, hi13v⟩ := ok_of_spec
    (Slice.index_usize_spec sl 1#usize (by simp [Slice.length]; omega))
  have codeV : (i13 &&& 3#u8).val % 4 = (IpSpec.piece4 (octets (bytes packet))).ecn := by
    rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [IpSpec.piece4, Nat.mod_mod]
    rw [← hv]
    simp [FictionetSpec.Ip.byteAt, octets,
      List.getElem?_eq_getElem (show 1 < sl.val.length by omega), hi13v, octet_toNat]
  have code4 : (i13 &&& 3#u8).val < 4 := by
    rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have codeEq : (i13 &&& 3#u8).val = (IpSpec.piece4 (octets (bytes packet))).ecn := by
    rw [← codeV, Nat.mod_eq_of_lt code4]
  have c64 : ∀ x : U32, (UScalar.cast .U64 x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]; have := x.hBounds; simp at this ⊢; omega
  obtain ⟨sc, hscan, reachV, heldV, seenV, firstV, -, -⟩ := scan_spec bytes
    inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain fs holdF inside
    (fun f hf => Nat.lt_of_le_of_lt (fsEnds f hf) (by decide))
    (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8)
  have gc : (IpSpec.piece4 (octets (bytes packet))).ecn < 4 := by
    simp only [IpSpec.piece4]; omega
  have reachIff : ∀ n, n ≤ sc.reach.val ↔ ∀ pos, pos < n →
      ∃ f ∈ heldFrags m (octets (bytes packet)) ++ [IpSpec.piece4 (octets (bytes packet))],
        f.start ≤ pos ∧ pos < f.finish := by
    intro n
    rw [reachV, c64, c64, startV, finishV]
    exact scan_reach_iff bytes fs sorted _ perm _ n
  have endV : (IpSpec.piece4 (octets (bytes packet))).finish < sc.held_end.val ↔
      ∃ f ∈ heldFrags m (octets (bytes packet)),
        (IpSpec.piece4 (octets (bytes packet))).finish < f.finish := by
    rw [heldV]
    exact scan_heldEnd_iff bytes fs _ perm _
  have seen9 : sc.seen &&& 9#u8 = 9#u8 ↔
      0 ∈ (heldFrags m (octets (bytes packet)) ++ [IpSpec.piece4 (octets (bytes packet))]).map
        IpSpec.Fragment.ecn ∧
      3 ∈ (heldFrags m (octets (bytes packet)) ++ [IpSpec.piece4 (octets (bytes packet))]).map
        IpSpec.Fragment.ecn := by
    rw [← scan_seen_iff bytes fs (heldFrags m (octets (bytes packet))) perm ecns _ gc,
      Nat.mod_eq_of_lt gc, ← codeV, ← seenV]
    constructor
    · intro h; have := congrArg UScalar.val h; simpa [UScalar.val_and] using this
    · intro h; apply UScalar.eq_of_val_eq; simpa [UScalar.val_and] using h
  have unmixed : ¬ sc.seen &&& 9#u8 = 9#u8 := by
    rw [seen9, ← accumulated4_fragments (conf s.config Q S F H) m _ (linkCast link)]
    obtain ⟨code, ok⟩ := compatible
    exact not_mixed ok
  obtain ⟨zr0, newZ, noZ, run⟩ := fragment4_rest bytes laws s m rel packet ihl total link call
    aligned fits room ends sl flags start length finish src dst pr idn found hd i13 sc hsl hv hf
    more hstart hlen hfin hsrc hdst hpr hidn hfound hhold hi13 hscan lengthV finishV lastV foundV
    endV unmixed
  obtain ⟨lastN, cover, zeroZ⟩ := done
  -- The engine's end is the spec's `n`.
  have lastR : ∃ nr : U32, (if FictionetSpec.Ip.v4MF (octets (bytes packet)) then hd.last
      else some finish) = some nr ∧ nr.val = n := by
    have lastN' := lastN
    rw [accumulated4_last] at lastN'
    unfold IpSpec.FinalEnd at lastN'
    have pm : (IpSpec.piece4 (octets (bytes packet))).more =
        FictionetSpec.Ip.v4MF (octets (bytes packet)) := rfl
    cases mf : FictionetSpec.Ip.v4MF (octets (bytes packet))
    · simp only [pm, mf] at lastN'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at lastN'
      refine ⟨finish, rfl, ?_⟩
      rw [finishV, ← lastN']
    · simp only [pm, mf] at lastN'
      simp only [↓reduceIte] at lastN' ⊢
      rw [lastN'] at lastV
      cases hl : hd.last with
      | none => rw [hl] at lastV; cases lastV
      | some nr =>
        rw [hl] at lastV
        exact ⟨nr, rfl, Option.some.inj lastV⟩
  obtain ⟨nr, hnr, nrV⟩ := lastR
  -- The data reaches the end.
  have reached : nr.val ≤ sc.reach.val := by
    rw [reachIff, nrV]
    obtain ⟨n', lastN', cov⟩ := cover
    rw [lastN] at lastN'
    cases lastN'
    rw [accumulated4_fragments] at cov
    exact cov
  -- A reassembly is held: alone, the fragment would be whole.
  obtain ⟨r0, look⟩ : ∃ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r := by
    cases look : m.lookup (IpSpec.key4 (octets (bytes packet))) with
    | some r => exact ⟨r, rfl⟩
    | none =>
      exfalso
      have l1 := lastN
      have z1 := zeroZ
      rw [accumulated4_last, look] at l1
      rw [accumulated4_zero, look] at z1
      unfold IpSpec.FinalEnd at l1
      apply call.fragmented
      have mf : (IpSpec.piece4 (octets (bytes packet))).more = false := by
        cases h : (IpSpec.piece4 (octets (bytes packet))).more
        · rfl
        · rw [h] at l1; simp at l1
      have st : (IpSpec.piece4 (octets (bytes packet))).start = 0 := by
        by_contra h
        simp [IpSpec.zeroIf4, h] at z1
      simp only [IpSpec.piece4] at mf st
      exact ⟨mf, by omega⟩
  have small : found.val < S.val := by
    by_contra h
    have := foundV.mp (by omega)
    rw [look] at this
    cases this
  obtain ⟨pos, row, hkey⟩ := frees_held frees look (end_ge rel) small
  -- The fragment's row is the spec's fragment.
  obtain ⟨len20, -, ihl5, ihlTotal, totalLen, -⟩ := call.wf
  have plen : (octets (bytes packet)).length = (bytes packet).length := octets_length _
  have ihlV := call.ihl
  have totalV := call.total
  have hpiece : fragment bytes (newPiece4 packet ihl total start
      (FictionetSpec.Ip.v4MF (octets (bytes packet))) (i13 &&& 3#u8)
      (UScalar.cast .U32 hd.chain.len)) = IpSpec.piece4 (octets (bytes packet)) := by
    have bytesV : held bytes { buf := packet, span := { start := ihl, «end» := total } } =
        IpSpec.payload4 (octets (bytes packet)) := by
      simp only [held_range, IpSpec.payload4, FictionetSpec.Ip.slice, ihlV, totalV]
    simp only [fragment, newPiece4, bytesV, codeEq, startV]
    rfl
  have pieceIn : FragmentIn bytes (newPiece4 packet ihl total start
      (FictionetSpec.Ip.v4MF (octets (bytes packet))) (i13 &&& 3#u8)
      (UScalar.cast .U32 hd.chain.len)) := by
    simp only [FragmentIn, HeldIn, newPiece4]
    omega
  -- The offset-zero record: the fragment's own at offset 0, otherwise none.
  obtain ⟨pr9, hpr9, hpr9v⟩ := ok_of_spec
    (Slice.index_usize_spec sl 9#usize (by simp [Slice.length]; omega))
  have prEq : pr = pr9 := by have e := hpr.symm.trans hpr9; simpa using e
  have p9 : (octets (bytes packet))[9]? = some (octet pr) := by
    rw [← hv, octets_get, List.getElem?_eq_getElem (show 9 < sl.val.length by omega), prEq,
      hpr9v]
    rfl
  have prv : pr.val = FictionetSpec.Ip.v4Protocol (octets (bytes packet)) := by
    simp [FictionetSpec.Ip.v4Protocol, FictionetSpec.Ip.byteAt, p9, octet_toNat]
  have hzero : zr0.map (IpRust.zero bytes) = IpSpec.zeroIf4 (conf s.config Q S F H)
      (octets (bytes packet)) (linkCast link) (IpSpec.piece4 (octets (bytes packet))) := by
    by_cases z0 : start.val = 0
    · obtain ⟨t, htv, hz⟩ := newZ z0
      have st : (IpSpec.piece4 (octets (bytes packet))).start = 0 := by rw [← startV]; exact z0
      rw [hz]
      simp only [IpSpec.zeroIf4, st, ↓reduceIte, Option.map_some, Option.some.injEq]
      have hdr : held bytes { buf := t, span := { start := 0#usize, «end» := ihl } } =
          IpSpec.header4 (octets (bytes packet)) := by
        simp [held_range, htv, IpSpec.header4, ihlV]
      have inv : held bytes { buf := t, span := { start := 0#usize, «end» := total } } =
          IpSpec.datagram4 (octets (bytes packet)) := by
        simp [held_range, htv, IpSpec.datagram4, totalV]
      have setSelf : (IpSpec.header4 (octets (bytes packet))).set 9 (octet pr) =
          IpSpec.header4 (octets (bytes packet)) := by
        apply List.ext_getElem?
        intro j
        by_cases j9 : j = 9
        · subst j9
          rw [List.getElem?_set_self (by simp [IpSpec.header4]; omega), IpSpec.header4,
            List.getElem?_take_of_lt (by omega), p9]
        · rw [List.getElem?_set_ne (Ne.symm j9)]
      simp only [IpRust.zero, newZero4, IpSpec.zero4of, hdr, inv,
        show ((9#u32).val : Nat) = 9 from rfl, setSelf, prv]
    · rw [noZ z0]
      have st : (IpSpec.piece4 (octets (bytes packet))).start ≠ 0 := by rw [← startV]; exact z0
      simp [IpSpec.zeroIf4, st]
  have zeroIn : ∀ zr ∈ zr0, HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking := by
    intro zr hzr
    by_cases z0 : start.val = 0
    · obtain ⟨t, htv, hz⟩ := newZ z0
      rw [hz] at hzr
      cases hzr
      simp only [HeldIn, newZero4, htv]
      refine ⟨⟨Nat.zero_le _, ?_⟩, ⟨Nat.zero_le _, ?_⟩⟩ <;> omega
    · rw [noZ z0] at hzr
      cases hzr
  have hasZ : (zr0.isSome || hd.has_zero) = true := by
    by_cases z0 : start.val = 0
    · obtain ⟨t, -, hz⟩ := newZ z0
      simp [hz]
    · have st : (IpSpec.piece4 (octets (bytes packet))).start ≠ 0 := by rw [← startV]; exact z0
      have zz := zeroZ
      rw [accumulated4_zero] at zz
      simp only [IpSpec.zeroIf4, st, ↓reduceIte] at zz
      rw [zeroV, zz]
      simp
  -- What `scan` found of the codepoints.
  have ce : (sc.seen &&& 8#u8) ≠ 0#u8 ↔ 3 ∈ (accumulated4 (conf s.config Q S F H) m
      (octets (bytes packet)) (linkCast link)).fragments.map IpSpec.Fragment.ecn := by
    have bit : (sc.seen &&& 8#u8) ≠ 0#u8 ↔ sc.seen.val.testBit 3 = true := by
      have v : (sc.seen &&& 8#u8).val = 2 ^ 3 * (sc.seen.val.testBit 3).toNat := by
        rw [UScalar.val_and, show (8#u8).val = 2 ^ 3 from rfl, Nat.and_two_pow, Nat.mul_comm]
      constructor
      · intro h
        by_contra hb
        apply h
        apply UScalar.eq_of_val_eq
        rw [v]
        simp [Bool.eq_false_iff.mpr hb]
      · intro h e
        have := congrArg UScalar.val e
        rw [v, h] at this
        simp at this
    rw [bit, seenV, testBit_foldl_or, Nat.testBit_two_pow, accumulated4_fragments]
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
      List.mem_map, decide_eq_true_eq, codeV]
    constructor
    · rintro (h | ⟨x, ⟨f, hf, rfl⟩, h⟩)
      · exact .inr h.symm
      · rw [Nat.testBit_two_pow] at h
        simp only [decide_eq_true_eq] at h
        refine .inl ⟨fragment bytes f, perm.mem_iff.mp (List.mem_map_of_mem hf), ?_⟩
        show f.ecn.val = 3
        rw [Nat.mod_eq_of_lt (ecns f hf)] at h
        exact h
    · rintro (⟨g, hg, hg3⟩ | h)
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (perm.symm.mem_iff.mp hg)
        refine .inr ⟨_, ⟨f, hf, rfl⟩, ?_⟩
        rw [Nat.testBit_two_pow]
        simp only [decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (ecns f hf)]
        exact hg3
      · exact .inl h.symm
  have first : sc.first_code.val ∈ (accumulated4 (conf s.config Q S F H) m
      (octets (bytes packet)) (linkCast link)).fragments.map IpSpec.Fragment.ecn ∧
      sc.first_code.val < 4 := by
    rw [firstV, accumulated4_fragments]
    rcases first_code_mem fs ((i13 &&& 3#u8).val % 4) with h | ⟨f, hf, h⟩
    · rw [h, codeV]
      exact ⟨by simp, gc⟩
    · rw [h, Nat.mod_eq_of_lt (ecns f hf)]
      refine ⟨List.mem_map.mpr ⟨fragment bytes f, List.mem_append_left _
        (perm.mem_iff.mp (List.mem_map_of_mem hf)), rfl⟩, ecns f hf⟩
  obtain ⟨s', hrun, step⟩ := finish4_spec bytes laws s m rel kept packet ihl total link call fits
    room ends compatible n z ⟨lastN, cover, zeroZ⟩ sized arms found pos _ zr0 nr sc row hkey
    hpiece pieceIn hzero zeroIn nrV ce first
  refine ⟨s', ?_, step⟩
  rw [run, hnr]
  simp only [fragment4Rest, reached, hasZ, and_self, ↓reduceIte]
  exact hrun

end FinishArm

section Join

variable {B : Type} (bytes : B → List U8)

/-- The cases of `fragment4` (`Receive4` on a fragment): every fragment is one
arm's, in the Rust's test order, given the `keep` arm (`keep`, I5's
`fragment4_keep` statement). -/
theorem fragment4_cases {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (arms : Dispatch4Arms bytes inst s m)
    (keep : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))) →
      20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
        IpSpec.limit4 (conf s.config Q S F H) →
      IpSpec.Available (conf s.config Q S F H) m (IpSpec.key4 (octets (bytes packet))) →
      (∀ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r →
        IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet)))) →
      (∃ code, IpSpec.ReassemblyEcn
        (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)).fragments
          code) →
      (∀ n z, ¬ IpSpec.Finished
        (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)) n z) →
      Fragment4Step bytes inst s m packet ihl total link) :
    Fragment4Step bytes inst s m packet ihl total link := by
  by_cases shape : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))) ∧
      20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤ IpSpec.limit4 (conf s.config Q S F H)
  swap
  · apply fragment4_irregularShape bytes laws s m rel kept packet ihl total link call
    by_cases a : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet)))
    · exact .inr (Nat.lt_of_not_le (fun h => shape ⟨a, h⟩))
    · exact .inl a
  obtain ⟨aligned, fits⟩ := shape
  by_cases full : m.lookup (IpSpec.key4 (octets (bytes packet))) = none ∧
      (conf s.config Q S F H).slots ≤ m.slots.length
  · exact fragment4_full bytes laws s m rel kept packet ihl total link call aligned fits full.1
      full.2
  have room : IpSpec.Available (conf s.config Q S F H) m (IpSpec.key4 (octets (bytes packet))) := by
    unfold IpSpec.Available
    by_cases look : m.lookup (IpSpec.key4 (octets (bytes packet))) = none
    · exact .inr (Nat.lt_of_not_le (fun h => full ⟨look, h⟩))
    · exact .inl look
  by_cases bad : ∃ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r ∧
      ¬ IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet)))
  · obtain ⟨r, held, notFits⟩ := bad
    exact fragment4_irregularEnd bytes laws s m rel kept packet ihl total link call aligned fits r
      held notFits
  have ends : ∀ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r →
      IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet))) := by
    intro r held
    by_contra h
    exact bad ⟨r, held, h⟩
  by_cases compatible : ∃ code, IpSpec.ReassemblyEcn
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)).fragments
        code
  swap
  · exact fragment4_ecnConflict bytes laws s m rel kept packet ihl total link call aligned fits
      room ends (fun code h => compatible ⟨code, h⟩)
  by_cases done : ∃ n z, IpSpec.Finished
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)) n z
  · obtain ⟨n, z, done⟩ := done
    by_cases sized : z.header.length + n ≤ IpSpec.limit4 (conf s.config Q S F H)
    · exact fragment4_finish bytes laws s m rel kept packet ihl total link call aligned fits room
        ends compatible n z done sized arms
    · exact fragment4_finishOversize bytes laws s m rel kept packet ihl total link call aligned fits
        room ends compatible n z done (by omega)
  · exact keep aligned fits room ends compatible (fun n z h => done ⟨n, z, h⟩)

/-- `fragment4` on any fragment (`IpSpec.Receive4` on a fragment, RFC 791
3.2, RFC 815): it takes the fragment and is a spec step, given the
`dispatch4` arms a finished datagram goes to. `fragment4_cases` with its
`keep` arm proved (`fragment4_keep`). -/
theorem fragment4_refines {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (arms : Dispatch4Arms bytes inst s m) :
    Fragment4Step bytes inst s m packet ihl total link :=
  fragment4_cases bytes laws s m rel kept packet ihl total link call arms
    (fragment4_keep bytes laws s m rel kept packet ihl total link call)

end Join
end IpRust

#print axioms IpRust.writeAt_get
#print axioms IpRust.gather_spec
#print axioms IpRust.finish4_spec
#print axioms IpRust.fragment4_finish
#print axioms IpRust.fragment4_cases
#print axioms IpRust.fragment4_refines
