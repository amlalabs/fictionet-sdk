import IpRustReport6
import IpRustReceive4

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt beNat slice findJumboPayload)

@[step]
theorem byte_before_spec (p : Slice U8) (i finish : Usize) :
    (if i < finish then wire.byte_at p i else ok 0#u8) ⦃ b =>
      b.val = byteAt ((octets p.val).take finish.val) i.val ⦄ := by
  by_cases h : i < finish
  · have hv : i.val < finish.val := h
    simp only [h, ↓reduceIte]
    step*
    simpa [byteAt, List.getElem?_take, hv] using b_post
  · have hv : ¬ i.val < finish.val := h
    simp [h, byteAt, hv]

theorem beNat_cons (p : List UInt8) (i n : Nat) :
    beNat p i (n + 1) = byteAt p i * 256 ^ n + beNat p (i + 1) n := by
  unfold beNat
  rw [List.range_succ_eq_map, List.foldl_cons]
  simp only [List.foldl_map, Nat.add_zero]
  have fold : ∀ (xs : List Nat) (a : Nat),
      xs.foldl (fun acc j => acc * 256 + byteAt p (i + 1 + j)) a =
      a * 256 ^ xs.length +
        xs.foldl (fun acc j => acc * 256 + byteAt p (i + 1 + j)) 0 := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
      rw [ih, ih (byteAt p (i + 1 + x))]
      ring
  simp only [show (fun acc j => acc * 256 + byteAt p (i + (j + 1))) =
      (fun acc j => acc * 256 + byteAt p (i + 1 + j)) by funext a j; congr 2; omega]
  rw [fold]
  simp

theorem be32_before_loop_spec (p : Slice U8) (finish : Usize) :
    ∀ n (i k : Usize) (v : U32), 4 - k.val = n → k.val ≤ 4 →
      i.val + 4 ≤ 2100 → v.val < 256 ^ k.val →
      ∃ w, walk6.be32_before_loop p i finish v k = ok w ∧
        w.val = v.val * 256 ^ n +
          beNat ((octets p.val).take finish.val) (i.val + k.val) n
  | n, i, k, v, hn, hk, hi, hv => by
    rw [walk6.be32_before_loop]
    by_cases go : k < 4#usize
    · have kv : k.val < 4 := go
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := k) (by scalar_tac))
      obtain ⟨b, hb, hbv⟩ := ok_of_spec (byte_before_spec p j finish)
      obtain ⟨s, hs, hsv⟩ := ok_of_spec
        (U32.ShiftLeft_IScalar_spec (x := v) (y := 8#i32) (by decide) (by decide))
      have bv : b.val < 256 := by scalar_tac
      have sv : s.val = v.val * 256 := by
        rw [hsv.1, Nat.shiftLeft_eq]
        have eight : (8#i32).toNat = 8 := by decide
        rw [eight, show U32.size = 4294967296 by simp [U32.size, U32.numBits]]
        apply Nat.mod_eq_of_lt
        have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] at hv <;> norm_num at hv ⊢ <;> omega
      have ov : (s ||| UScalar.cast .U32 b).val = v.val * 256 + b.val := by
        rw [UScalar.val_or, sv, cast8_32,
          show v.val * 256 = v.val <<< 8 by simp [Nat.shiftLeft_eq],
          shift_or _ _ _ (by omega)]
        simp [Nat.shiftLeft_eq]
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have kn : k1.val = k.val + 1 := by simpa using hk1v
      have bound : (s ||| UScalar.cast .U32 b).val < 256 ^ k1.val := by
        rw [ov, kn, Nat.pow_succ]
        omega
      obtain ⟨w, hw, hwv⟩ := be32_before_loop_spec p finish (n - 1) i k1
        (s ||| UScalar.cast .U32 b) (by omega) (by omega) hi bound
      refine ⟨w, ?_, ?_⟩
      · simp only [go, ↓reduceIte, hj, hb, hs, lift, bind_ok, hk1, hw]
      · have nn : n = (n - 1) + 1 := by omega
        rw [hwv, ov, kn]
        conv_rhs => rw [nn, beNat_cons, Nat.pow_succ]
        rw [hbv, hjv]
        simp only [Nat.add_assoc]
        ring
    · have ke : k.val = 4 := by
        have : ¬ k.val < 4 := go
        omega
      have nz : n = 0 := by omega
      refine ⟨v, by simp [go], ?_⟩
      simp [nz, beNat]
  termination_by n => n
  decreasing_by all_goals omega

theorem be32_before_spec (p : Slice U8) (i finish : Usize) (hi : i.val + 4 ≤ 2100) :
    ∃ w, walk6.be32_before p i finish = ok w ∧
      w.val = FictionetSpec.Ip.be32 ((octets p.val).take finish.val) i.val := by
  obtain ⟨w, hw, hv⟩ := be32_before_loop_spec p finish 4 i 0#usize 0#u32 rfl
    (by simp) hi (by decide)
  exact ⟨w, hw, by simpa [FictionetSpec.Ip.be32] using hv⟩

theorem be32_drop (p : List UInt8) (i : Nat) :
    FictionetSpec.Ip.be32 (p.drop i) 0 = FictionetSpec.Ip.be32 p i := by
  simp [FictionetSpec.Ip.be32, beNat, List.range_succ, byteAt, List.getElem?_drop]

theorem find_jumbo_loop_spec (p : Slice U8) (finish : Usize)
    (hf : finish.val ≤ p.val.length) (small : finish.val ≤ 2088) :
    ∀ n (i : Usize), finish.val - i.val = n → i.val ≤ finish.val →
      ∃ o, walk6.find_jumbo_loop p finish i = ok o ∧
        o.map (fun x => x.val) =
          (findJumboPayload i.val (((octets p.val).take finish.val).drop i.val)).map Prod.snd
  | n, i, hn, hi => by
    rw [walk6.find_jumbo_loop]
    by_cases go : i < finish
    · have iv : i.val < finish.val := go
      have inside : i.val < p.val.length := by omega
      obtain ⟨kind, hkind, vk⟩ := ok_of_spec (Slice.index_usize_spec p i inside)
      have first : (octets p.val)[i.val]'(by simp [octets_length]; omega) = octet kind := by
        simp [octets, vk]
      rw [split_at _ finish.val i.val iv (by rw [octets_length]; exact hf), first]
      simp only [go, ↓reduceIte, hkind, bind_ok]
      by_cases pad : kind = 0#u8
      · have kz : kind.val = 0 := by rw [pad]; rfl
        obtain ⟨j, hj, jv⟩ := ok_of_spec
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        obtain ⟨o, ho, out⟩ := find_jumbo_loop_spec p finish hf small (n - 1) j
          (by simp at jv; omega) (by simp at jv; omega)
        refine ⟨o, by simp [pad, hj, ho], ?_⟩
        rw [findJumboPayload.eq_def]
        simpa only [octet_toNat, kz, ↓reduceIte, jv,
          show (1#usize).val = 1 from rfl] using out
      · have kn : kind.val ≠ 0 := by simpa [u_eq] using pad
        obtain ⟨j, hj, jv⟩ := ok_of_spec
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have jv' : j.val = i.val + 1 := by simpa using jv
        simp only [pad, ↓reduceIte, hj, bind_ok]
        by_cases stop : j ≥ finish
        · have jge : finish.val ≤ j.val := stop
          have empty := drop_past (octets p.val) finish.val (i.val + 1) (by omega)
          exact ⟨none, by simp [stop], by simp [empty, findJumboPayload.eq_def]⟩
        · have ji : j.val < finish.val := by
            have : ¬ finish.val ≤ j.val := stop
            omega
          obtain ⟨len, hlen, vl⟩ := ok_of_spec
            (Slice.index_usize_spec p j (by change j.val < p.val.length; omega))
          have second : (octets p.val)[j.val]'(by simp [octets_length]; omega) = octet len := by
            simp [octets, vl]
          rw [← jv', split_at _ finish.val j.val ji (by rw [octets_length]; exact hf), second]
          obtain ⟨start, hstart, vs⟩ := ok_of_spec
            (Usize.add_spec (x := i) (y := 2#usize) (by scalar_tac))
          have vs' : start.val = i.val + 2 := by simpa using vs
          obtain ⟨left, hleft, leftv⟩ := ok_of_spec
            (Usize.sub_spec (x := finish) (y := start) (by omega))
          have areaLen : (((octets p.val).take finish.val).drop (j.val + 1)).length =
              finish.val - start.val := by simp [octets_length]; omega
          have castlen : (UScalar.cast .Usize len).val = len.val := U8.cast_Usize_val_eq _
          simp only [stop, ↓reduceIte, hlen, lift, bind_ok, hstart, hleft]
          conv_rhs => rw [findJumboPayload.eq_def]
          simp only [octet_toNat, kn, ↓reduceIte, areaLen]
          by_cases over : UScalar.cast .Usize len > left
          · have lv : finish.val - start.val < len.val := by
              have : left.val < (UScalar.cast .Usize len).val := over
              omega
            exact ⟨none, by simp [over], by simp [lv]⟩
          · have lv : len.val ≤ finish.val - start.val := by
              have : ¬ left.val < (UScalar.cast .Usize len).val := over
              omega
            simp only [over, ↓reduceIte, show ¬ len.val > finish.val - start.val by omega]
            by_cases jumbo : kind = 194#u8
            · have kv : kind.val = 194 := by rw [jumbo]; rfl
              obtain ⟨w, hw, wv⟩ := be32_before_spec p start finish (by omega)
              refine ⟨some w, by simp [jumbo, hw], ?_⟩
              simp only [kv, ↓reduceIte, Option.map_some, be32_drop]
              rw [wv]
              congr 2
              omega
            · have kv : kind.val ≠ 194 := by simpa [u_eq] using jumbo
              obtain ⟨size, hsize, sizev⟩ := ok_of_spec
                (Usize.add_spec (x := 2#usize) (y := UScalar.cast .Usize len)
                  (by have := len.hBounds; scalar_tac))
              obtain ⟨next, hnext, nextv⟩ := ok_of_spec
                (Usize.add_spec (x := i) (y := size) (by simp at sizev; scalar_tac))
              have nextv' : next.val = i.val + 2 + len.val := by
                simp only [castlen] at sizev
                simp at sizev nextv
                omega
              have positive : 2 ≤ n := by omega
              obtain ⟨o, ho, out⟩ := find_jumbo_loop_spec p finish hf small (n - 2 - len.val)
                next (by omega) (by omega)
              refine ⟨o, by simp [jumbo, hsize, hnext, ho], ?_⟩
              simpa [kv, List.drop_drop, jv', nextv', Nat.add_assoc] using out
    · have ge : finish.val ≤ i.val := by
        have : ¬ i.val < finish.val := go
        omega
      exact ⟨none, by simp [go], by simp [drop_past _ _ _ ge, findJumboPayload]⟩
  termination_by n => n
  decreasing_by all_goals omega

/-- The Jumbo Payload field is read within the complete Hop-by-Hop header. -/
theorem jumbo_field6_spec (p : Slice U8) :
    ∃ o, walk6.jumbo_field6 p = ok o ∧
      o.map (fun x => x.val) = IpSpec.jumboField6 (octets p.val) := by
  obtain ⟨nh, hnh, nhv⟩ := byte_at_spec p 6#usize
  obtain ⟨ext, hext, extv⟩ := byte_at_spec p 41#usize
  change nh.val = byteAt (octets p.val) 6 at nhv
  change ext.val = byteAt (octets p.val) 41 at extv
  have nb : ext.val < 256 := by scalar_tac
  obtain ⟨size, hsize, sv⟩ := ok_of_spec
    (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize ext) (by scalar_tac))
  obtain ⟨finish, hfinish, fv⟩ := ok_of_spec
    (Usize.add_spec (x := 48#usize) (y := size) (by simp at sv; scalar_tac))
  have fv' : finish.val = 48 + 8 * ext.val := by
    simp only [U8.cast_Usize_val_eq] at sv
    simp at sv fv
    omega
  unfold walk6.jumbo_field6 IpSpec.jumboField6 FictionetSpec.Ip.v6JumboField
  simp only [hnh, bind_ok, FictionetSpec.Ip.v6NextHeader]
  by_cases next : nh != 0#u8
  · have nz : byteAt (octets p.val) 6 ≠ 0 := by
      have : nh.val ≠ 0 := by simpa [u_eq] using next
      simpa using nhv ▸ this
    exact ⟨none, by simp [next], by simp [nz]⟩
  · have nz : byteAt (octets p.val) 6 = 0 := by
      have : nh.val = 0 := by simpa [u_eq] using next
      simpa using nhv ▸ this
    simp only [next, hext, lift, bind_ok, hsize, hfinish, nz, true_and]
    by_cases short : Slice.len p < finish
    · have sl : p.val.length < finish.val := short
      have no : ¬ (octets p.val).length ≥ 48 + 8 * byteAt (octets p.val) 41 := by
        rw [octets_length, ← extv]
        omega
      exact ⟨none, by simp [short], by simp [no]⟩
    · have fits : finish.val ≤ p.val.length := by
        have : ¬ p.val.length < finish.val := short
        omega
      have yes : (octets p.val).length ≥ 48 + 8 * byteAt (octets p.val) 41 := by
        rw [octets_length, ← extv]
        omega
      obtain ⟨o, ho, out⟩ := find_jumbo_loop_spec p finish fits (by omega) _ 42#usize rfl
        (by simp; omega)
      refine ⟨o, by simp [short, walk6.find_jumbo, ho], ?_⟩
      rw [ite_yes yes]
      convert out using 2
      rw [slice, List.drop_take]
      congr 2
      simp only [show (42#usize).val = 42 from rfl]
      rw [fv', extv]
      omega

/-- The payload length is the base length, or the Jumbo Payload value when zero. -/
theorem payload_length6_spec (p : Slice U8) :
    ∃ n, walk6.payload_length6 p = ok n ∧
      n.val = IpSpec.payloadLength6 (octets p.val) := by
  obtain ⟨base, hb, bv⟩ := ok_of_spec (be16_val p 4#usize (by simp))
  have basev : FictionetSpec.Ip.v6PayloadLength (octets p.val) = base.val := by
    simp [FictionetSpec.Ip.v6PayloadLength, FictionetSpec.Ip.be16, beNat,
      List.range_succ, bv]
  obtain ⟨o, ho, out⟩ := jumbo_field6_spec p
  change o.map (fun x => x.val) =
    (FictionetSpec.Ip.v6JumboField (octets p.val)).map Prod.snd at out
  unfold walk6.payload_length6 IpSpec.payloadLength6 FictionetSpec.Ip.v6PacketPayloadLength
  simp only [hb, bind_ok, basev, ← out]
  by_cases zero : base = 0#u16
  · have zv : base.val = 0 := by rw [zero]; rfl
    simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
    cases o with
    | none => exact ⟨0#usize, rfl, rfl⟩
    | some w =>
      refine ⟨UScalar.cast .Usize w, rfl, ?_⟩
      simp
  · have nz : base.val ≠ 0 := by simpa [u_eq] using zero
    exact ⟨UScalar.cast .Usize base, by simp [zero], by simp [nz]⟩

theorem a16_parts (x : U128) :
    a16 x = FictionetSpec.Ip.natBytes 13 (x.val / 16777216) ++
      FictionetSpec.Ip.natBytes 3 (x.val % 16777216) := by
  have hx : x.val < 2 ^ 128 := by scalar_tac
  simp only [a16, FictionetSpec.Ip.natBytes, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true,
    Nat.reducePow, Nat.reduceSub, Nat.sub_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)

theorem natBytes_inj (n x y : Nat) (hx : x < 256 ^ n) (hy : y < 256 ^ n) :
    FictionetSpec.Ip.natBytes n x = FictionetSpec.Ip.natBytes n y ↔ x = y := by
  constructor
  · intro eq
    have h := congrArg (fun l => beNat l 0 n) eq
    unfold beNat at h
    rw [beNat_natBytes_prefix n x n (le_refl _),
      beNat_natBytes_prefix n y n (le_refl _)] at h
    simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h
  · rintro rfl; rfl

theorem solicited_eq (a x : U128) :
    a16 a = solicitedPrefix ++ (a16 x).drop 13 ↔
      a.val / 16777216 = 20203800411157048776491156898303 ∧
        a.val % 16777216 = x.val % 16777216 := by
  have ab : a.val < 2 ^ 128 := by scalar_tac
  have pref : solicitedPrefix =
      FictionetSpec.Ip.natBytes 13 20203800411157048776491156898303 := by rfl
  have tail : (a16 x).drop 13 = FictionetSpec.Ip.natBytes 3 (x.val % 16777216) := by
    rw [a16_parts]
    simp [FictionetSpec.Ip.natBytes]
  rw [a16_parts, pref, tail]
  have len : (FictionetSpec.Ip.natBytes 13 (a.val / 16777216)).length =
      (FictionetSpec.Ip.natBytes 13 20203800411157048776491156898303).length := by
    simp [FictionetSpec.Ip.natBytes]
  constructor
  · intro h
    obtain ⟨high, low⟩ := List.append_inj h len
    exact ⟨(natBytes_inj 13 _ _ (by omega) (by decide)).mp high,
      (natBytes_inj 3 _ _ (by omega) (by omega)).mp low⟩
  · rintro ⟨high, low⟩
    rw [high, low]

theorem low24 (a : U128) : (a &&& 16777215#u128).val = a.val % 16777216 := by
  rw [UScalar.val_and, show (16777215#u128).val = 2 ^ 24 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem solicited_loop_spec (l : config.List U128) (a : U128) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      engine.Config.solicited_loop l a n i =
        ok (decide (∃ x ∈ (l.items.val.take n.val).drop i.val,
          a.val % 16777216 = x.val % 16777216)) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [engine.Config.solicited_loop]
    have stop : ¬ i < n := fun h => by have : i.val < n.val := h; omega
    simp [stop, drop_past _ n.val i.val (by omega)]
  | succ k ih =>
    intro i hk hi
    rw [engine.Config.solicited_loop]
    have go : i < n := by change i.val < n.val; omega
    obtain ⟨x, hx, xv⟩ := ok_of_spec
      (Array.index_usize_spec l.items i (by change i.val < l.items.val.length; omega))
    rw [split_at _ n.val i.val (by omega) (by omega), ← xv]
    simp only [go, ↓reduceIte, hx, bind_ok, lift]
    by_cases same : x &&& 16777215#u128 = a &&& 16777215#u128
    · have low : a.val % 16777216 = x.val % 16777216 := by
        have h := congrArg UScalar.val same
        simp only [low24] at h
        omega
      simp [same, low]
    · have low : a.val % 16777216 ≠ x.val % 16777216 := by
        intro h
        apply same
        apply UScalar.eq_of_val_eq
        simp only [low24]
        omega
      obtain ⟨j, hj, jv⟩ := ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have out := ih j (by simp at jv; omega) (by simp at jv; omega)
      simp only [same, ↓reduceIte, hj, bind_ok, out]
      congr 1
      simp [jv, low]

theorem solicited_spec (c : config.Config) (a : U128) :
    engine.Config.solicited c a =
      ok (decide (∃ x ∈ listed c.own6, a.val % 16777216 = x.val % 16777216)) := by
  obtain ⟨n, hn, nv⟩ := count_spec core.marker.CopyU128 c.own6
  have run := solicited_loop_spec c.own6 a n (by omega) _ 0#usize rfl (by simp)
  unfold engine.Config.solicited
  rw [hn, bind_ok, run]
  simp [listed_eq, nv]

theorem groups6_spec (c : config.Config) (Q S F H : Usize) (a : U128) :
    engine.Config.groups6 c a = ok ((conf c Q S F H).groups6 (a16 a)) := by
  obtain ⟨high, hh, hv⟩ := shr128 a 24#i32 (by decide) (by decide)
  have one : (a16 a == [255, 1] ++ List.replicate 13 0 ++ [1]) =
      decide (a = 338958331222012082418099330867817086977#u128) := by
    have bytes : [255, 1] ++ List.replicate 13 0 ++ [1] =
        a16 338958331222012082418099330867817086977#u128 := by rfl
    rw [bytes, Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨a16_inj, congrArg a16⟩
  have two : (a16 a == [255, 2] ++ List.replicate 13 0 ++ [1]) =
      decide (a = 338963523518870617245727861364146307073#u128) := by
    have bytes : [255, 2] ++ List.replicate 13 0 ++ [1] =
        a16 338963523518870617245727861364146307073#u128 := by rfl
    rw [bytes, Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨a16_inj, congrArg a16⟩
  have sol : (listed c.own6).any (fun x => a16 a == solicitedPrefix ++ (a16 x).drop 13) =
      (decide (high = 20203800411157048776491156898303#u128) &&
        decide (∃ x ∈ listed c.own6, a.val % 16777216 = x.val % 16777216)) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq, solicited_eq, Bool.and_eq_true,
      decide_eq_true_eq, u_eq, hv]
    aesop
  have joined : (listed c.groups6).any (fun x => a16 a == a16 x) =
      decide (a ∈ listed c.groups6) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun ⟨x, hx, eq⟩ => by rw [a16_inj eq]; exact hx,
      fun h => ⟨a, h, rfl⟩⟩
  unfold engine.Config.groups6
  simp only [hh, bind_ok, solicited_spec, has128_spec, conf, one, two, sol, joined]
  by_cases h1 : a = 338958331222012082418099330867817086977#u128
  · simp [h1]
  · by_cases h2 : a = 338963523518870617245727861364146307073#u128
    · simp [h2]
    · by_cases hp : high = 20203800411157048776491156898303#u128
      · simp only [h1, h2, hp, ↓reduceIte, decide_false, decide_true, Bool.false_or,
          Bool.true_and]
        split <;> simp_all
      · simp [h1, h2, hp]

/-- The address checks are the spec's IPv6 source and destination checks. -/
theorem addressed6_spec {B Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (p : List UInt8) (src dst : U128)
    (hs : IpSpec.source6 p = a16 src) (hd : IpSpec.destination6 p = a16 dst) :
    ∃ b, receive.Ip.addressed6 inst s src dst = ok b ∧
      (b = true ↔ IpSpec.Addressed6 (conf s.config Q S F H) p) := by
  have own : engine.Config.own6 s.config dst =
      ok ((conf s.config Q S F H).own6 (a16 dst)) := by
    unfold engine.Config.own6
    rw [has128_spec]
    congr 1
    rw [Bool.eq_iff_iff]
    simp [own6_listed]
  have loop : ∀ a : U128, IpSpec.loopback6 (a16 a) = decide (a = config.LOOPBACK6) := by
    intro a
    rw [Bool.eq_iff_iff]
    simp only [IpSpec.loopback6, beq_iff_eq, a16_loopback, decide_eq_true_eq]
    simp [config.LOOPBACK6, u_eq]
  obtain ⟨high, hh, hv⟩ := shift112 dst
  have scope : (high &&& 15#u128 = 0#u128) ↔ byteAt (a16 dst) 1 % 16 = 0 := by
    simp only [u_eq, UScalar.val_and, show (15#u128).val = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hv, byte1_a16]
    norm_num
  unfold receive.Ip.addressed6 IpSpec.Addressed6
  simp only [own, multicast6_spec, groups6_spec s.config Q S F H, bind_ok, hh, lift,
    hs, hd, loop, IpSpec.scopeZero6, scope]
  by_cases ld : dst = config.LOOPBACK6
  · simp [ld]
  · by_cases ls : src = config.LOOPBACK6
    · simp [ld, ls]
    · cases (conf s.config Q S F H).own6 (a16 dst) <;>
        cases IpSpec.multicast6 (a16 dst) <;>
        cases (conf s.config Q S F H).groups6 (a16 dst) <;>
        cases IpSpec.multicast6 (a16 src) <;>
        simp [ld, ls] <;> exact em _

end IpRust

#print axioms IpRust.be32_before_spec
#print axioms IpRust.jumbo_field6_spec
#print axioms IpRust.payload_length6_spec
#print axioms IpRust.addressed6_spec
