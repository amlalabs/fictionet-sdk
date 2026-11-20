import IpRustPutOptions
import IpRustReport
import IpStampRoutes

/-! Received IPv4 Timestamp options follow `stampHeader4`, including full
areas, address recording and pre-specified addresses. The loop reads the
original header while rewriting a draft: both have prefixes of the same
length and share the options still to process. Each write preserves the
draft's length, so sealing it produces an in-bounds held header. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt natBytes overwrite slice frameIpv4Options ipv4OptionErrors)

section

variable {B : Type} (bytes : B → List U8)

theorem stamp_write_step {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (d : Draft) (at_ : Usize) (xs : Slice U8)
    (fit : at_.val + xs.length ≤ (draft d).length) :
    inst.write d at_ xs ⦃ d' => (draft d').length = (draft d).length ∧
      octets (draft d') = overwrite (octets (draft d)) at_.val (octets xs.val) ⦄ := by
  obtain ⟨d', run, value⟩ := laws.write d at_ xs fit
  rw [run, WP.spec_ok]
  refine ⟨?_, ?_⟩
  · rw [value]
    simp only [List.length_append, List.length_take, List.length_drop, Slice.length] at fit ⊢
    omega
  · simp [value, octets, overwrite, List.map_take, List.map_drop]

attribute [local step] stamp_write_step

theorem stamp_write_octet_step {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (d : Draft) (at_ : Usize) (value : U8) (fit : at_.val < (draft d).length) :
    options.write_octet inst d at_ value ⦃ d' => (draft d').length = (draft d).length ∧
      octets (draft d') = overwrite (octets (draft d)) at_.val [octet value] ⦄ := by
  unfold options.write_octet
  step*
  exact ⟨d'_post, by simpa [s_post, octets, Array.make, List.slice] using d'_post1⟩

attribute [local step] stamp_write_octet_step

theorem stamp_array_slice (a : Array U8 4#usize) :
    octets (List.slice 0 4 a.to_slice.val) = octets a.val := by
  simp only [List.slice, List.drop_zero, Array.val_to_slice]
  rw [List.take_of_length_le (by simp)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem stamp_one_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (d : Draft) (h : Slice U8) (p : Usize) (now : U64) (me : U32)
    (Y o Z : List UInt8) (hd : octets (draft d) = Y ++ o ++ Z)
    (hY : Y.length = p.val)
    (rd : ∀ j, j < o.length → byteAt (octets h.val) (p.val + j) = byteAt o j)
    (hk : byteAt o 0 = 68) (hl : byteAt o 1 = o.length)
    (h4 : 4 ≤ o.length) (hp : 5 ≤ byteAt o 2) (hfit : p.val + o.length ≤ 60) :
    options.stamp_one inst d h p now me ⦃ d' =>
      octets (draft d') = Y ++ IpSpec.reflectOption4 now.val (a4 me) o ++ Z ⦄ := by
  have L : (draft d).length = Y.length + o.length + Z.length := by
    have := congrArg List.length hd
    simpa [octets, Nat.add_assoc] using this
  have b3 := IpSpec.Reassembly4.byteAt_lt o 3
  have b2 := IpSpec.Reassembly4.byteAt_lt o 2
  have r1 := rd 1 (by omega)
  have r2 := rd 2 (by omega)
  have r3 := rd 3 (by omega)
  have ow : ∀ (o' : List UInt8) (j : Nat) (v : List UInt8), j + v.length ≤ o'.length →
      overwrite (Y ++ o' ++ Z) (p.val + j) v = Y ++ overwrite o' j v ++ Z := by
    intro o' j v fit; rw [← hY]; exact overwrite_tail Y o' Z v j fit
  have reflect : IpSpec.reflectOption4 now.val (a4 me) o =
      if o.length < byteAt o 2 then
        (if byteAt o 3 / 16 < 15 then
          overwrite o 3 [UInt8.ofNat ((byteAt o 3 / 16 + 1) * 16 + byteAt o 3 % 16)] else o)
      else if byteAt o 3 % 16 = 0 ∧ byteAt o 2 + 3 ≤ o.length then
        overwrite (overwrite o (byteAt o 2 - 1) (natBytes 4 (2 ^ 31 + now.val % 2 ^ 31)))
          2 [UInt8.ofNat (byteAt o 2 + 4)]
      else if byteAt o 3 % 16 = 1 ∧ byteAt o 2 + 7 ≤ o.length then
        overwrite (overwrite o (byteAt o 2 - 1) (a4 me ++ natBytes 4 (2 ^ 31 + now.val % 2 ^ 31)))
          2 [UInt8.ofNat (byteAt o 2 + 8)]
      else if byteAt o 3 % 16 = 3 ∧ byteAt o 2 + 7 ≤ o.length ∧
          slice o (byteAt o 2 - 1) 4 = a4 me then
        overwrite (overwrite o (byteAt o 2 + 3) (natBytes 4 (2 ^ 31 + now.val % 2 ^ 31)))
          2 [UInt8.ofNat (byteAt o 2 + 8)]
      else o := by
    simp [IpSpec.reflectOption4, hk, hl, show byteAt o 2 + 3 - (byteAt o 2 - 1) = 4 by omega]
  unfold options.stamp_one
  step*
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, UScalar.le_equiv,
      not_lt, u_eq] at *
    have eL : len.val = o.length := by
      rw [len_post, U8.cast_Usize_val_eq, i1_post, i_post, r1, hl]
    have eP : pointer.val = byteAt o 2 := by
      rw [pointer_post, U8.cast_Usize_val_eq, i3_post, i2_post, r2]
    have eF : flags.val = byteAt o 3 := by rw [flags_post, i4_post, r3]
  · have c1 : o.length < byteAt o 2 := by scalar_tac
    have c2 : byteAt o 3 / 16 < 15 := by scalar_tac
    have v7 : i7.val = (byteAt o 3 / 16 + 1) * 16 + byteAt o 3 % 16 := by scalar_tac
    rw [d'_post1, hd, i4_post, ow o 3 _ (by simp; omega), reflect]
    simp only [c1, c2, ↓reduceIte, octet_eq, v7]
  · have c1 : o.length < byteAt o 2 := by scalar_tac
    have c2 : ¬ byteAt o 3 / 16 < 15 := by scalar_tac
    rw [hd, reflect]
    simp only [c1, c2, ↓reduceIte]
  · have c1 : ¬ o.length < byteAt o 2 := by scalar_tac
    have c2 : byteAt o 3 % 16 = 0 ∧ byteAt o 2 + 3 ≤ o.length := by scalar_tac
    have pos : i7.val = p.val + (byteAt o 2 - 1) := by scalar_tac
    have pv : (UScalar.cast .U8 i8).val = byteAt o 2 + 4 := by
      rw [UScalar.cast_val_eq]; simp; scalar_tac
    rw [d'_post1, draft1_post1, s_post, stamp_array_slice, stamp_post, hd, pos,
      ow o _ _ (by simp [natBytes_len]; omega), i2_post,
      ow _ 2 _ (by rw [length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp; omega), reflect]
    simp only [c1, c2, ↓reduceIte, octet_eq, i9_post, pv, and_self]
  · have c1 : ¬ o.length < byteAt o 2 := by scalar_tac
    have c2 : ¬ (byteAt o 3 % 16 = 0 ∧ byteAt o 2 + 3 ≤ o.length) := by scalar_tac
    have c3 : byteAt o 3 % 16 = 1 ∧ byteAt o 2 + 7 ≤ o.length := by scalar_tac
    have pos : i8.val = p.val + (byteAt o 2 - 1) := by scalar_tac
    have pos' : i9.val = p.val + (byteAt o 2 + 3) := by scalar_tac
    have pv : (UScalar.cast .U8 i10).val = byteAt o 2 + 8 := by
      rw [UScalar.cast_val_eq]; simp; scalar_tac
    rw [d'_post1, draft2_post1, draft1_post1, s_post, s1_post,
      stamp_array_slice, stamp_array_slice, stamp_post, source_post, hd, pos,
      ow o _ _ (by simp [natBytes_len]; omega), pos',
      ow _ _ _ (by rw [length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp [natBytes_len]; omega),
      i2_post, ow _ 2 _ (by
        rw [length_overwrite _ _ _ (by rw [length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp [natBytes_len]; omega),
          length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp; omega), reflect]
    simp only [c1, c3, ↓reduceIte, octet_eq, i11_post, pv, and_self]
    rw [overwrite_concat _ _ _ _ (by simp [a4, natBytes_len]; omega)]
    simp [a4, natBytes_len, show byteAt o 2 - 1 + 4 = byteAt o 2 + 3 by omega]
  · have c1 : ¬ o.length < byteAt o 2 := by scalar_tac
    have f3 : byteAt o 3 % 16 = 3 := by scalar_tac
    have room : byteAt o 2 + 7 ≤ o.length := by scalar_tac
    obtain ⟨named, hn, hnv⟩ := ok_of_spec (be32_val h i8 (by scalar_tac))
    have pos : i8.val = p.val + (byteAt o 2 - 1) := by scalar_tac
    rw [pos] at hnv
    simp only [Nat.add_assoc] at hnv
    rw [rd _ (by omega), rd _ (by omega), rd _ (by omega), rd _ (by omega)] at hnv
    have namedBytes : named.val = byteAt o (byteAt o 2 - 1) * 16777216 +
        byteAt o (byteAt o 2 - 1 + 1) * 65536 + byteAt o (byteAt o 2 - 1 + 2) * 256 +
        byteAt o (byteAt o 2 - 1 + 3) := by
      simpa only [Nat.add_assoc] using hnv
    have namedSlice := slice_a4 o (byteAt o 2 - 1) named (by omega) (by omega) namedBytes
    have key : slice o (byteAt o 2 - 1) 4 = a4 me ↔ named.val = me.val := by
      rw [namedSlice]
      exact ⟨fun eq => congrArg UScalar.val (a4_inj eq), fun eq => by rw [UScalar.eq_of_val_eq eq]⟩
    rw [hn, bind_ok]
    by_cases eq : named.val = me.val
    · simp only [eq, ↓reduceIte]
      step*
      have pos' : i9.val = p.val + (byteAt o 2 + 3) := by scalar_tac
      have pv : (UScalar.cast .U8 i10).val = byteAt o 2 + 8 := by
        rw [UScalar.cast_val_eq]; simp; scalar_tac
      rw [d'_post1, draft2_post1, s_post, stamp_array_slice, stamp_post, hd, pos',
        ow o _ _ (by simp [natBytes_len]; omega), i2_post,
        ow _ 2 _ (by rw [length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp; omega), reflect]
      simp [c1, f3, room, key.mpr eq, octet_eq, i11_post, pv]
    · simp only [eq, ↓reduceIte, WP.spec_ok]
      rw [hd, reflect]
      simp [c1, f3, room, show ¬ slice o (byteAt o 2 - 1) 4 = a4 me from fun h => eq (key.mp h)]

set_option maxHeartbeats 2000000 in
theorem stamp4_loop_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (h : Slice U8) (e : Usize) (he : e.val ≤ 60) (now : U64) (me : Option U32) :
    ∀ n (d : Draft) (p : Usize) (P Y R : List UInt8) (fuel : Nat),
      R.length = n → octets h.val = P ++ R → octets (draft d) = Y ++ R →
      P.length = p.val → Y.length = p.val → p.val + R.length = e.val → R.length ≤ fuel →
      (frameIpv4Options p.val R).error = none →
      (∀ item ∈ (frameIpv4Options p.val R).items, ipv4OptionErrors item.1 item.2 false = []) →
      options.stamp4_loop inst d h e now me.isSome (me.getD 0#u32) p ⦃ d' =>
        octets (draft d') = Y ++ IpSpec.stampArea now.val (me.map a4) false fuel R ∧
          (draft d').length = (draft d).length ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d p P Y R fuel hn hOrig hd hP hY hend hfuel framed clear
  unfold options.stamp4_loop
  have rd : ∀ j, j < R.length → byteAt (octets h.val) (p.val + j) = byteAt R j := by
    intro j hj
    rw [hOrig, ← hP]
    simpa using byteAt_mid P R [] j hj
  cases R with
  | nil =>
    have stop : ¬ p < e := by simp only [UScalar.lt_equiv]; simp at hend; omega
    simp only [stop, ↓reduceIte, WP.spec_ok, hd]
    cases fuel <;> simp [IpSpec.stampArea]
  | cons kind rest =>
    have lt : p < e := (UScalar.lt_equiv _ _).mpr (by simp at hend; omega)
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    simp only [lt, ↓reduceIte]
    obtain ⟨b, hb, hbval⟩ := ok_of_spec (stamped_here_step h p me.isSome (by simp at hend; omega))
    rw [hb, bind_ok]
    have r0 : byteAt (octets h.val) p.val = kind.toNat := by
      have := rd 0 (by simp)
      simpa [byteAt] using this
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step h e p (by simp at hend; omega))
    rw [frameIpv4Options.eq_def] at framed clear
    by_cases k0 : kind.toNat = 0
    · have nb : b = false := by rw [hbval, r0, k0]; simp
      have av : a1 = e := by
        apply UScalar.eq_of_val_eq
        simpa [endNat, r0, k0] using ha1v
      simp only [nb, Bool.false_eq_true, ↓reduceIte, bind_ok, ha1, av]
      unfold options.stamp4_loop
      simp only [lt_irrefl, ↓reduceIte, WP.spec_ok, hd]
      simp [IpSpec.stampArea, k0]
    · by_cases k1 : kind.toNat = 1
      · have nb : b = false := by rw [hbval, r0, k1]; simp
        simp only [nb, Bool.false_eq_true, ↓reduceIte, bind_ok, ha1]
        simp only [endNat, r0, k1, Nat.one_ne_zero, ↓reduceIte] at ha1v
        simp only [k1, Nat.one_ne_zero, ↓reduceIte] at framed clear
        obtain ⟨d', run, value, length⟩ := ok_of_spec
          (ih rest.length (by simp at hn; omega) d a1 (P ++ [kind]) (Y ++ [kind]) rest f rfl
            (by simpa using hOrig) (by simpa using hd) (by simp [hP, ha1v])
            (by simp [hY, ha1v]) (by simp at hend; omega) (by simp at hfuel; omega)
            (by rw [ha1v]; exact framed)
            (fun item mem => clear item (List.mem_cons_of_mem _ (by rw [ha1v] at mem; exact mem))))
        rw [run, WP.spec_ok]
        exact ⟨by simpa [IpSpec.stampArea, k1, List.append_assoc] using value, length⟩
      · simp only [k0, k1, ↓reduceIte] at framed clear
        cases rest with
        | nil => simp at framed
        | cons len8 data =>
          simp only at framed clear
          by_cases bad : len8.toNat < 2 ∨ len8.toNat - 2 > data.length
          · simp only [bad, ↓reduceIte] at framed; cases framed
          simp only [bad, ↓reduceIte] at framed clear
          have l2 : 2 ≤ len8.toNat := by omega
          have ld : len8.toNat - 2 ≤ data.length := by omega
          let o := kind :: len8 :: data.take (len8.toNat - 2)
          let tail := data.drop (len8.toNat - 2)
          have parts : kind :: len8 :: data = o ++ tail := by simp [o, tail]
          have ol : o.length = len8.toNat := by simp [o]; omega
          have hOrig' : octets h.val = P ++ o ++ tail := by rw [hOrig, parts, List.append_assoc]
          have hd' : octets (draft d) = Y ++ o ++ tail := by rw [hd, parts, List.append_assoc]
          have ro : ∀ j, j < o.length → byteAt (octets h.val) (p.val + j) = byteAt o j := by
            intro j hj; rw [hOrig', ← hP, byteAt_mid _ _ _ _ hj]
          have r1 : byteAt (octets h.val) (p.val + 1) = len8.toNat := by
            rw [ro 1 (by omega)]; simp [o, byteAt]
          simp only [endNat, r0, r1, k0, k1, show ¬ len8.toNat < 2 by omega, ↓reduceIte] at ha1v
          have head := clear _ (List.mem_cons_self ..)
          have minimum : kind.toNat = 68 → 4 ≤ o.length ∧ 5 ≤ byteAt o 2 := by
            intro hk
            obtain ⟨long, ptr⟩ := IpSpec.Interface.timestamp_minimum p.val len8.toNat
              (data.take (len8.toNat - 2)) (by simpa only [hk] using head)
            exact ⟨by omega, by simpa [o, byteAt] using ptr⟩
          let selected : Prop := kind.toNat = 68 ∧ (me.isSome = true ∨ byteAt o 3 % 16 = 0)
          have choose : b = decide selected := by
            rw [hbval, r0]
            by_cases hk : kind.toNat = 68
            · rw [ro 3 (by have := (minimum hk).1; omega)]
            · simp [selected, hk]
          let changed := if selected then IpSpec.reflectOption4 now.val (a4 (me.getD 0#u32)) o else o
          have changedLength : changed.length = o.length := by
            by_cases st : selected
            · have hk : byteAt o 0 = 68 := by simp [o, byteAt, st.1]
              have hl : byteAt o 1 = o.length := by simp [o, byteAt, ol]
              have shape := IpSpec.Interface.reflect_timestamp_shape now.val (a4 (me.getD 0#u32)) o
                (length_a4 _) hk hl (minimum st.1).1 (minimum st.1).2
              simpa [changed, st] using shape.1
            · simp [changed, st]
          have one : ∃ d1, (if b then options.stamp_one inst d h p now (me.getD 0#u32) else ok d) = ok d1 ∧
              octets (draft d1) = Y ++ changed ++ tail := by
            by_cases st : selected
            · have nb : b = true := by simp [choose, st]
              obtain ⟨d1, run, value⟩ := ok_of_spec (stamp_one_spec bytes laws d h p now (me.getD 0#u32)
                Y o tail hd' hY ro (by simp [o, byteAt, st.1])
                (by simp [o, byteAt, ol]) (minimum st.1).1 (minimum st.1).2
                (by simp only [List.length_cons] at hend; omega))
              exact ⟨d1, by simp [nb, run], by simpa [changed, st] using value⟩
            · exact ⟨d, by simp [choose, st], by simpa [changed, st] using hd'⟩
          obtain ⟨d1, run1, value1⟩ := one
          have len1 : (draft d1).length = (draft d).length := by
            have before := congrArg List.length hd'
            have after := congrArg List.length value1
            simp only [octets_length, List.length_append, changedLength] at before after
            omega
          rw [run1, bind_ok, ha1, bind_ok]
          obtain ⟨d', run, value, length⟩ := ok_of_spec
            (ih tail.length (by simp [tail] at hn ⊢; omega) d1 a1 (P ++ o) (Y ++ changed) tail f rfl
              (by simpa using hOrig') (by simpa using value1)
              (by simp [hP, ol, ha1v]) (by simp [hY, changedLength, ol, ha1v])
              (by simp [tail, ha1v] at hend ⊢; omega) (by simp [tail] at hfuel ⊢; omega)
              (by rw [ha1v]; exact framed)
              (fun item mem => clear item (List.mem_cons_of_mem _ (by rw [ha1v] at mem; exact mem))))
          rw [run, WP.spec_ok]
          refine ⟨?_, length.trans len1⟩
          rw [value]
          have changedSpec : changed =
              if selected then IpSpec.reflectOption4 now.val ((me.map a4).getD []) o else o := by
            by_cases st : selected
            · simp only [changed, st, ↓reduceIte]
              cases me with
              | some a => rfl
              | none =>
                have flag0 : byteAt o 3 % 16 = 0 := by simpa using st.2
                have hk : byteAt o 0 = 68 := by simp [o, byteAt, st.1]
                simp [IpSpec.reflectOption4, hk, flag0]
            · simp [changed, st]
          rw [changedSpec]
          simp [IpSpec.stampArea, k0, k1, selected, o, tail, List.append_assoc]

theorem stamp4_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (d : Draft) (h : Slice U8) (e : Usize) (now : U64) (me : Option U32)
    (he : e.val = FictionetSpec.Ip.v4Ihl (octets h.val) * 4)
    (long : 20 ≤ e.val) (exactLength : e.val = h.val.length)
    (hd : octets (draft d) = octets h.val) (clean : IpSpec.optionsFault4 (octets h.val) = none) :
    ∃ d', options.stamp4 inst d h e now me = ok d' ∧
      octets (draft d') = IpSpec.stampHeader4 now.val (me.map a4) (octets h.val) ∧
      (draft d').length = (draft d).length := by
  have small : e.val ≤ 60 := by
    have : FictionetSpec.Ip.v4Ihl (octets h.val) < 16 := by unfold FictionetSpec.Ip.v4Ihl; omega
    omega
  have header : IpSpec.header4 (octets h.val) = octets h.val := by
    unfold IpSpec.header4
    rw [← he, exactLength, ← octets_length, List.take_length]
  have accepted : IpSpec.optionFault e.val ((octets h.val).drop 20) 20 = none := by
    simpa only [IpSpec.optionsFault4, header, ← he] using clean
  obtain ⟨framed, opts, interpreted⟩ := (IpSpec.optionFault_none_iff _ 20 _).mp accepted
  have clear := IpSpec.Reassembly4.interpretAll_ok _ _ interpreted
  obtain ⟨d', run, value, length⟩ := ok_of_spec
    (stamp4_loop_spec bytes laws h e small now me ((octets h.val).drop 20).length d 20#usize
      ((octets h.val).take 20) ((octets h.val).take 20) ((octets h.val).drop 20)
      (octets h.val).length rfl (List.take_append_drop 20 _).symm
      (by rw [hd, List.take_append_drop]) (by simp [octets_length]; omega)
      (by simp [octets_length]; omega) (by simp [octets_length]; omega)
      (by simp) framed (fun item mem => clear item.1 item.2 mem))
  refine ⟨d', ?_, value, length⟩
  unfold options.stamp4
  cases me <;> simpa [core.option.Option.is_some] using run

theorem stamped4_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (header : types.Held B) (hin : HeldIn bytes header)
    (spec : Option fictionet_core.net.header.Address) (v4 : ∀ a, spec = some a → ∃ x, a = .V4 x)
    (long : 20 ≤ (held bytes header).length)
    (exact : (held bytes header).length = FictionetSpec.Ip.v4Ihl (held bytes header) * 4)
    (clean : IpSpec.optionsFault4 (held bytes header) = none) :
    ∃ h', receive.Ip.stamped4 inst s header spec = ok h' ∧ HeldIn bytes h' ∧
      held bytes h' = IpSpec.stampHeader4 s.now.val (optAddr spec) (held bytes header) ∧
      (held bytes h').length = (held bytes header).length := by
  obtain ⟨me, specEq⟩ : ∃ me : Option U32, spec = me.map fictionet_core.net.header.Address.V4 := by
    cases spec with
    | none => exact ⟨none, rfl⟩
    | some a => obtain ⟨x, rfl⟩ := v4 a rfl; exact ⟨some x, rfl⟩
  have addrEq : optAddr spec = me.map a4 := by rw [specEq]; cases me <;> rfl
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst header hin
  let e : Usize := UScalar.cast .Usize n
  have ev : e.val = (held bytes header).length := by
    have bound : (held bytes header).length ≤ 60 := by
      have : FictionetSpec.Ip.v4Ihl (held bytes header) < 16 := by unfold FictionetSpec.Ip.v4Ihl; omega
      omega
    dsimp [e]
    rw [UScalar.cast_val_eq, hnv, Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨h, hh, hv⟩ := held_bytes bytes laws header hin
  have hl : e.val = h.val.length := by rw [← octets_length, hv, ev]
  have he : e.val = FictionetSpec.Ip.v4Ihl (octets h.val) * 4 := by rw [hv, ev]; exact exact
  obtain ⟨needed, hneeded, unchanged⟩ := stamps4_spec h e he (by omega) hl (by rw [hv]; exact clean)
    s.now.val (me.map a4)
  have hneeded' : options.stamps4 h e me.isSome = ok needed := by
    cases me <;> simpa using hneeded
  have run : receive.Ip.stamped4 inst s header spec =
      (do
        if needed then
          let d ← inst.draft e
          let d1 ← inst.write d 0#usize h
          let d2 ← options.stamp4 inst d1 h e s.now me
          let t ← inst.«seal» d2
          ok { buf := t, span := { start := 0#usize, «end» := e } }
        else ok header) := by
    unfold receive.Ip.stamped4
    rw [specEq]
    cases me <;> dsimp only [Option.isSome, e] at hneeded' <;>
      simp [hn, hh, e, hneeded', lift]
  cases needed with
  | false =>
    refine ⟨header, by simpa using run, hin, ?_, rfl⟩
    rw [addrEq, ← hv, unchanged rfl]
  | true =>
    obtain ⟨d, hd, hdv⟩ := laws.fresh e (by
      rw [ev]
      have : FictionetSpec.Ip.v4Ihl (held bytes header) < 16 := by unfold FictionetSpec.Ip.v4Ihl; omega
      simp only [maxDraft]
      omega)
    obtain ⟨d1, hd1, hd1v⟩ := laws.write d 0#usize h (by rw [hdv]; simp [Slice.length, hl])
    have d1v : draft d1 = h.val := by rw [hd1v, hdv]; simp [Slice.length, hl]
    obtain ⟨d2, hd2, hd2v, hd2len⟩ := stamp4_spec bytes laws d1 h e s.now me he (by omega) hl
      (by rw [d1v]) (by rw [hv]; exact clean)
    obtain ⟨t, ht, htv⟩ := laws.finish d2
    have tlen : (bytes t).length = e.val := by rw [htv, hd2len, d1v, ← hl]
    let out : types.Held B := { buf := t, span := { start := 0#usize, «end» := e } }
    refine ⟨out, ?_, ?_, ?_, ?_⟩
    · rw [run]
      simp [hd, hd1, hd2, ht, out]
    · exact ⟨by simp [out], by simp [out, tlen]⟩
    · have outv : held bytes out = octets (bytes t) := by simp [out, held, ← tlen]
      rw [outv, htv, hd2v, addrEq, hv]
    · have outv : held bytes out = octets (bytes t) := by simp [out, held, ← tlen]
      rw [outv, octets_length, tlen, ev]

end

end IpRust

#print axioms IpRust.stamped4_spec
