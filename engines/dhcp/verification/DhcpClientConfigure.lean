import DhcpClientTimes
import DhcpClientGiveUp

/-! # The configuration a message gives

Step 2 of the receive path: the parts of `configure`.

* `listed_spec`: `listed` is membership of the octets in a list.
* `vendor_recognized_spec`: the vendor class in effect
  (`m.vendorClass.orElse c.vendorClass`) is a recognized one (RFC 2132
  section 8.4).
* `has_add`: adding a code to a code set adds exactly that code.
* `covered_codes_spec`: the codes of the fallback parameters the message
  carries as kept configuration parameters, which are the codes
  `configured` drops from the defaults (RFC 2131 sections 3.5 and 4.4.1).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-! ## Lists of octet strings -/

theorem listed_loop_spec (l : Slice (alloc.vec.Vec U8)) (x : Slice U8) :
    ∀ (k : Nat) (found : Bool) (i : Usize), l.val.length - i.val ≤ k → i.val ≤ l.val.length →
      listed_loop l x found i =
        ok (found || ((l.val.drop i.val).map octs).contains (x.val.map DhcpRead.ofW)) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro k
  induction k with
  | zero =>
    intro found i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    rw [listed_loop]
    simp only [hge, ↓reduceIte]
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ k ih =>
    intro found i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : l.val.drop i.val = v :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hvv]
      have hderef : (alloc.vec.Vec.deref v).val = v.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [listed_loop]
      simp only [hlt, ↓reduceIte, hv, bind_ok, same_spec, hi2]
      rw [ih _ i2 (by omega) (by omega), hdrop, hi2', List.map_cons, List.contains_cons,
        Bool.or_assoc, hderef]
      have hvb : decide (v.val = x.val) = (x.val.map DhcpRead.ofW == octs v) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, octs]
        exact (octets_eq_iff _ _).symm.trans eq_comm
      rw [hvb]
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      rw [listed_loop]
      simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- `listed`: the octets are one of the list's. -/
theorem listed_spec (l : Slice (alloc.vec.Vec U8)) (x : Slice U8) :
    listed l x = ok ((l.val.map octs).contains (x.val.map DhcpRead.ofW)) := by
  unfold listed
  rw [listed_loop_spec l x l.val.length false 0#usize (by simp) (by simp)]
  simp

/-! ## Code sets -/

/-- `add`: the set with `code` added and nothing else. -/
theorem has_add (codes : Codes) (code : U8) :
    ∃ c', Codes.add codes code = ok c' ∧ ∀ y, has c' y = (has codes y || y == w8 code) := by
  have hlen : codes.val.length = 4 := by simp
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U8.div_spec code (y := 64#u8) (by simp))
  obtain ⟨j, hj, hjv⟩ := ok_of_spec (U8.rem_spec code (y := 64#u8) (by simp))
  have hiv' : i.val = code.val / 64 := by rw [hiv]; rfl
  have hjv' : j.val = code.val % 64 := by rw [hjv]; rfl
  have hc : code.val < 256 := by scalar_tac
  have hw : (UScalar.cast .Usize i).val = code.val / 64 := by
    rw [UScalar.cast_val_eq, hiv']; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hk : (UScalar.cast .U32 j).val = code.val % 64 := by
    rw [UScalar.cast_val_eq, hjv']; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨b, hb, hbv, -⟩ := ok_of_spec (U64.ShiftLeft_spec 1#u64 (UScalar.cast .U32 j)
    (by rw [hk]; omega))
  have hbv' : b.val = 2 ^ (code.val % 64) := by
    rw [hbv, hk]
    simp only [U64.size, Nat.shiftLeft_eq]
    have h64 : 2 ^ (code.val % 64) < 2 ^ U64.numBits := Nat.pow_lt_pow_right (by norm_num) (by rw [U64.numBits]; simp; omega)
    simp only [show (1#u64).val = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt h64
  have hwl : (UScalar.cast .Usize i).val < codes.length := by
    rw [hw]; simp; omega
  obtain ⟨w, hwi, hwv⟩ := ok_of_spec (Array.index_usize_spec codes (UScalar.cast .Usize i) hwl)
  obtain ⟨c', hc', hc'v⟩ := ok_of_spec (Array.update_spec codes (UScalar.cast .Usize i)
    (w ||| b) hwl)
  refine ⟨c', ?_, ?_⟩
  · unfold Codes.add
    simp only [hi, bind_ok, lift, hj, hb, hwi, hc']
  · intro y
    have hy := y.toNat_lt
    have hset : c'.val = codes.val.set (code.val / 64) (w ||| b) := by
      rw [hc'v]; simp [hw]
    simp only [has]
    rw [hset]
    by_cases hq : y.toNat / 64 = code.val / 64
    · have hget : (codes.val.set (code.val / 64) (w ||| b)).getD (y.toNat / 64) 0#u64 = w ||| b := by
        rw [hq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
      have hget' : codes.val.getD (y.toNat / 64) 0#u64 = w := by
        have hw2 : w = codes.val[code.val / 64]'(by omega) := by rw [hwv]; simp [hw]
        rw [hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), hw2]; rfl
      rw [hget, hget', UScalar.val_or, Nat.testBit_or, hbv', Nat.testBit_two_pow]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
      constructor
      · intro e
        have : y.toNat = code.val := by omega
        apply UInt8.toNat_inj.mp
        rw [this]; rfl
      · intro e
        have : y.toNat = code.val := by rw [e]; rfl
        omega
    · have hget : (codes.val.set (code.val / 64) (w ||| b)).getD (y.toNat / 64) 0#u64 =
          codes.val.getD (y.toNat / 64) 0#u64 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_set_ne (fun e => hq e.symm)]
      rw [hget]
      have : (y == w8 code) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        apply hq
        have : y.toNat = code.val := by rw [e]; rfl
        rw [this]
      rw [this, Bool.or_false]

/-! ## The fallback codes a message covers -/

section Covered

variable {B : Type} {inst : core.convert.AsRef B (Slice U8)} {bytes : B → Slice U8}

/-- Whether fallback parameter `p` is covered by a message with
configuration parameters `ps`: its code is among them, vendor
information (43) only when the vendor is recognized. -/
def coveredBy (ps : List DhcpEngineSpec.Parameter) (vendor : Bool) (p : Parameter) : Bool :=
  (p.code != 43#u8 || vendor) && ps.any (fun q => q.code == w8 p.code)

/-- The loop of `covered_codes` from row `i`: the set gains the code of
every remaining covered fallback parameter, and nothing else. -/
theorem covered_codes_loop_spec (hb : AsBytes inst bytes) (fb : Slice Parameter)
    (idx : fictionet_proto_dhcp.dhcp.Index) (m : Received B) (vendor : Bool)
    (hl : 240 ≤ (bytes m.payload).val.length)
    (hi : DhcpIndex.Indexes idx (bytes m.payload).val (instsOf bytes m)) :
    ∀ (k : Nat) (sc : Slice U8) (cov : Codes) (i : Usize),
      fb.val.length - i.val ≤ k → i.val ≤ fb.val.length →
      (bytes m.payload).val.length ≤ sc.val.length → sc.val.length ≤ 65507 →
      ∃ cov' sc', covered_codes_loop inst fb idx sc m vendor cov i = ok (cov', sc') ∧
        sc'.val.length = sc.val.length ∧
        ∀ y, has cov' y = (has cov y || (fb.val.drop i.val).any (fun p =>
          w8 p.code == y && coveredBy
            (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)) vendor p)) := by
  have hlen : (Slice.len fb).val = fb.val.length := by simp
  intro k
  induction k with
  | zero =>
    intro sc cov i hk hle hroom hmax
    have hge : ¬ i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨cov, sc, ?_, rfl, ?_⟩
    · rw [covered_codes_loop]; simp [hge]
    · intro y
      have : fb.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
  | succ k ih =>
    intro sc cov i hk hle hroom hmax
    by_cases hlt' : i.val < fb.val.length
    · have hlt : i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; exact hlt'
      obtain ⟨p, hp, hpv⟩ := ok_of_spec (Slice.index_usize_spec fb i hlt')
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : fb.val.drop i.val = p :: fb.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', ← hpv]
      -- One row: the scratch buffer and the set after it.
      obtain ⟨sc1, cov1, e, hl1, hc1⟩ : ∃ sc1 cov1,
          covered_codes_loop inst fb idx sc m vendor cov i =
            covered_codes_loop inst fb idx sc1 m vendor cov1 i2 ∧
          sc1.val.length = sc.val.length ∧
          ∀ y, has cov1 y = (has cov y || (w8 p.code == y && coveredBy
            (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)) vendor p)) := by
        by_cases hv : ((p.code != 43#u8) || vendor) = true
        · obtain ⟨sc', hpi, hpl⟩ := parameter_in_spec hb idx sc m p.code hl hroom hmax hi
          cases hany : (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
              (fun q => q.code == w8 p.code) with
          | true =>
            obtain ⟨c', hadd, hc'⟩ := has_add cov p.code
            refine ⟨sc', c', ?_, hpl, ?_⟩
            · rw [covered_codes_loop]
              simp only [hlt, ↓reduceIte, hp, bind_ok, hv]
              simp [hpi, hany, hadd, hi2]
            · intro y
              rw [hc', coveredBy, hv, hany]
              simp only [Bool.and_true]
              have e : (y == w8 p.code) = (w8 p.code == y) := by
                rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
              rw [e]
          | false =>
            refine ⟨sc', cov, ?_, hpl, ?_⟩
            · rw [covered_codes_loop]
              simp only [hlt, ↓reduceIte, hp, bind_ok, hv]
              simp [hpi, hany, hi2]
            · intro y
              simp [coveredBy, hany]
        · refine ⟨sc, cov, ?_, rfl, ?_⟩
          · rw [covered_codes_loop]
            simp only [Bool.not_eq_true] at hv
            simp only [hlt, ↓reduceIte, hp, bind_ok, hv, Bool.false_eq_true]
            simp [hi2]
          · intro y
            simp only [Bool.not_eq_true] at hv
            simp [coveredBy, hv]
      obtain ⟨cov', sc', h', hl', hc'⟩ := ih sc1 cov1 i2 (by omega) (by omega)
        (by rw [hl1]; exact hroom) (by rw [hl1]; exact hmax)
      refine ⟨cov', sc', by rw [e, h'], by rw [hl', hl1], ?_⟩
      intro y
      rw [hc', hc1, hdrop, hi2', List.any_cons, Bool.or_assoc]
    · have hge : ¬ i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨cov, sc, ?_, rfl, ?_⟩
      · rw [covered_codes_loop]; simp [hge]
      · intro y
        have : fb.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this]

/-- `covered_codes`: exactly the codes of the covered fallback parameters. -/
theorem covered_codes_spec (hb : AsBytes inst bytes) (fb : Slice Parameter)
    (idx : fictionet_proto_dhcp.dhcp.Index) (sc : Slice U8) (m : Received B) (vendor : Bool)
    (hl : 240 ≤ (bytes m.payload).val.length)
    (hroom : (bytes m.payload).val.length ≤ sc.val.length) (hmax : sc.val.length ≤ 65507)
    (hi : DhcpIndex.Indexes idx (bytes m.payload).val (instsOf bytes m)) :
    ∃ cov sc', covered_codes inst fb idx sc m vendor = ok (cov, sc') ∧
      sc'.val.length = sc.val.length ∧
      ∀ y, has cov y = fb.val.any (fun p => w8 p.code == y && coveredBy
        (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)) vendor p) := by
  obtain ⟨cov, sc', h, hl', hc⟩ := covered_codes_loop_spec hb fb idx m vendor hl hi
    fb.val.length sc Codes.NONE 0#usize (by simp) (by simp) hroom hmax
  refine ⟨cov, sc', h, hl', fun y => ?_⟩
  rw [hc y, has_none]
  simp

end Covered

/-! ## The vendor in effect -/

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8}

/-- Whether the vendor class in effect for `m` is one `c` recognizes
(RFC 2132 section 8.4; the test of `configured` and `vendorNotices`). -/
def vendorKnown (c : DhcpEngineSpec.ClientConfig) (m : DhcpEngineSpec.Message) : Bool :=
  (m.vendorClass.orElse (fun _ => c.vendorClass)).any (fun v => c.recognizedVendors.contains v)

/-- `vendor_recognized` is `vendorKnown`. Only the scratch buffer changes. -/
theorem vendor_recognized_spec {c : DhcpEngineSpec.ClientConfig} (hb : AsBytes inst bytes)
    (s : Client B OFFERS OUT) (hf : Fixed c s) (m : Received B) (hd : Decoded bytes m)
    (hr : Reads s bytes m) :
    ∃ sc, Client.vendor_recognized inst cl s m =
        ok (vendorKnown c (msgOf bytes m), { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length := by
  have hc := hf.config
  obtain ⟨r, sc, hloc, hlen, hv⟩ := client_locate_spec (cl := cl) hb s m 60#u8 hr
  have hvc : (msgOf bytes m).vendorClass = Dhcp.collect (instsOf bytes m) (DhcpRead.ofW 60#u8) := by
    rw [msgOf_eq hd]; rfl
  have hderef : ∀ v : alloc.vec.Vec U8, (alloc.vec.Vec.deref v).val = v.val := by
    intro v; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hrec : ∀ x : Slice U8, listed (alloc.vec.Vec.deref s.config.recognized_vendors) x =
      ok (c.recognizedVendors.contains (x.val.map DhcpRead.ofW)) := by
    intro x
    rw [listed_spec, hc.recognizedVendors]
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  unfold Client.vendor_recognized vendorKnown
  rw [hloc, bind_ok, hvc]
  refine ⟨sc, ?_, hlen⟩
  cases r with
  | NoRoom => exact hv.elim
  | Absent =>
    rw [hv, hc.vendorClass]
    cases hvv : s.config.vendor_class with
    | none => simp [hvv]
    | some v =>
      have := hrec (alloc.vec.Vec.deref v)
      rw [hderef] at this
      simp [hvv, this, octs]
      exact Iff.rfl
  | At pos n =>
    obtain ⟨hfit, hcv⟩ := hv
    rw [hcv]
    obtain ⟨i, hi', hiv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
    have hiv' : i.val = pos.val + n.val := hiv
    obtain ⟨sl, hsl, hslv⟩ := DhcpValues.range_index (bytes m.payload) pos i (by omega) (by omega)
    have hsl2 : core.slice.index.SliceIndexRangeUsizeSlice.index { start := pos, «end» := i }
        (bytes m.payload) = ok sl := hsl
    have := hrec sl
    rw [hslv, hiv'] at this
    simp [hb m.payload, hi', hsl2, this, DhcpValues.area]
  | Held n =>
    obtain ⟨hn, hcv⟩ := hv
    rw [hcv]
    obtain ⟨sl, hsl, hslv⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } sc.slice
        (by simpa [Slice.length, alloc.vec.Vec.val] using hn))
    have hsl' : sl.val = sc.val.take n.val := by
      rw [hslv.1, List.slice, Nat.sub_zero, List.drop_zero]; rfl
    have := hrec sl
    rw [hsl'] at this
    simp [alloc.vec.Vec.index, hsl, this]

/-! ## The subnet mask -/

/-- An address option's value is its address. -/
theorem value_addr (w : Dhcp.Message) (c : UInt8) (hk : Dhcp.kindOf c = some .addr) :
    w.value c = (w.addrOpt c).map Dhcp.Value.addr := by
  unfold Dhcp.Message.addrOpt Dhcp.Message.value
  cases ho : w.opts c with
  | none => simp
  | some v =>
    simp only [hk, Dhcp.Kind.decode, Dhcp.Kind.lengthOk]
    by_cases h4 : v.length = 4 <;> simp [h4]

/-- The subnet mask parameter of a message: the one row with code 1. -/
theorem parametersOfWire_find_mask (w : Dhcp.Message) :
    (DhcpEngineSpec.Interface.parametersOfWire w).find? (fun p => p.code == 1) =
      (w.addrOpt 1).map (fun x => ⟨1, .addr x⟩) := by
  unfold DhcpEngineSpec.Interface.parametersOfWire
  rw [List.range_eq_range', List.range'_succ, List.range'_succ]
  have h0 : DhcpEngineSpec.configurationCode (UInt8.ofNat 0) = false := by decide
  have h1 : DhcpEngineSpec.configurationCode (UInt8.ofNat 1) = true := by decide
  have hrest : ∀ x ∈ (List.range' 2 254).filterMap (fun n =>
      let c := UInt8.ofNat n
      if DhcpEngineSpec.configurationCode c = true then
        ((w.value c).bind DhcpEngineSpec.Interface.valueOfWire).map (DhcpEngineSpec.Parameter.mk c)
      else none), ¬ (x.code == 1) = true := by
    intro x hx
    obtain ⟨n, hn, hf⟩ := List.mem_filterMap.mp hx
    rw [List.mem_range'_1] at hn
    simp only at hf
    split at hf
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hf
      simp only [beq_iff_eq]
      intro e
      have := congrArg UInt8.toNat e
      simp [UInt8.toNat_ofNat] at this
      omega
    · cases hf
  simp only [List.filterMap_cons, Nat.reduceAdd, h0, Bool.false_eq_true, ↓reduceIte, h1]
  have hv1 : w.value (UInt8.ofNat 1) = (w.addrOpt 1).map Dhcp.Value.addr := value_addr w 1 (by decide)
  rw [hv1]
  cases hm : w.addrOpt 1 with
  | none =>
    simp only [Option.map_none, Option.bind_none]
    exact List.find?_eq_none.mpr hrest
  | some x =>
    simp [DhcpEngineSpec.Interface.valueOfWire]

/-- `mask`: the message's subnet mask parameter when it has one (its
address, or none for a value that is not one), else the first fallback
row with code 1 when it is an address (`broadcastDefault`'s mask). -/
theorem mask_spec {c : DhcpEngineSpec.ClientConfig} (hb : AsBytes inst bytes)
    (s : Client B OFFERS OUT) (hf : Fixed c s) (m : Received B) (hd : Decoded bytes m)
    (hr : Reads s bytes m) :
    ∃ o sc, Client.mask inst cl s m = ok (o, { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧
      o.map w32 = match (msgOf bytes m).parameters.find? (fun p => p.code == 1) with
        | some ⟨_, .addr x⟩ => some x
        | some _ => none
        | none => fallbackMask c.fallback := by
  rw [msgOf_parameters hd, parametersOfWire_find_mask]
  obtain ⟨sc1, hp, hl1⟩ := client_parameter_spec (cl := cl) hb s hf.scratch m 1#u8 hr
  have hany : (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
      (fun p => p.code == w8 1#u8) = ((wireOf bytes m).addrOpt 1).isSome := by
    have := congrArg Option.isSome (parametersOfWire_find_mask (wireOf bytes m))
    rw [Option.isSome_map] at this
    rw [← this, show w8 1#u8 = 1 from rfl, Bool.eq_iff_iff, List.find?_isSome, List.any_eq_true]
  unfold Client.mask
  rw [hp, hany, bind_ok]
  cases ha : (wireOf bytes m).addrOpt 1 with
  | none =>
    refine ⟨s.fallback_mask, sc1, by simp, hl1, ?_⟩
    simpa using hf.fallbackMask
  | some x =>
    obtain ⟨w, sc2, hw, hl2, hwv⟩ := word_spec (cl := cl) hb { s with scratch := sc1 } m 1#u8
      (hr.scratch sc1 hl1)
    refine ⟨w, sc2, by simpa using hw, by rw [hl2, hl1], ?_⟩
    rw [hwv, ← wireOf_opts, ← addrOpt_wordOf _ _ (by decide), show DhcpRead.ofW 1#u8 = 1 from rfl, ha]
    rfl

end Client

end DhcpClient

#print axioms DhcpClient.listed_spec
#print axioms DhcpClient.has_add
#print axioms DhcpClient.covered_codes_spec
#print axioms DhcpClient.vendor_recognized_spec
#print axioms DhcpClient.mask_spec
