import Ipv4Encode.OptionsAndWalk

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4Encode

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## The encoding of a header the emitter builds -/

/-- The header the emitter builds: the first ten octets, the checksum, the
addresses and the options. -/
def hdrList (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 : U8) (s dd O : List U8) : List U8 :=
  [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, c0, c1] ++ s ++ dd ++ O

theorem byteAt_app (l p : Bytes) (i : Nat) (h : i < l.length) : byteAt (l ++ p) i = byteAt l i := by
  simp [byteAt, List.getElem?_append_left h]

theorem beNat_congr (a b : Bytes) (i j n : Nat)
    (h : ∀ k, k < n → byteAt a (i + k) = byteAt b (j + k)) : beNat a i n = beNat b j n := by
  unfold beNat
  have : ∀ (l : List Nat), (∀ k ∈ l, k < n) → ∀ acc,
      l.foldl (fun acc k => acc * 256 + byteAt a (i + k)) acc =
        l.foldl (fun acc k => acc * 256 + byteAt b (j + k)) acc := by
    intro l
    induction l with
    | nil => intro _ acc; rfl
    | cons x l ih =>
      intro hl acc
      simp only [List.foldl_cons]
      rw [h x (hl x (List.mem_cons_self ..))]
      exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) _
  exact this _ (fun k hk => List.mem_range.mp hk) 0

theorem byteAt_lt (b : Bytes) (k : Nat) : byteAt b k < 256 := by
  unfold byteAt
  cases h : b[k]? with
  | none => simp
  | some x => simp only [Option.map_some, Option.getD_some]; exact x.toNat_lt

theorem beNat_succ (b : Bytes) (i n : Nat) : beNat b i (n + 1) = beNat b i n * 256 + byteAt b (i + n) := by
  simp [beNat, List.range_succ, List.foldl_append]

theorem beNat_lt (b : Bytes) (i n : Nat) : beNat b i n < 256 ^ n := by
  induction n with
  | zero => simp [beNat]
  | succ n ih =>
    rw [beNat_succ, pow_succ]
    have := byteAt_lt b (i + n)
    omega

theorem encodes_of (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 : U8) (s dd O : List U8)
    (payload : Bytes) (df mf : Bool) (frag : Nat)
    (hs : s.length = 4) (hd : dd.length = 4) (hO : O.length ≤ 40) (hO4 : O.length % 4 = 0)
    (h0 : z0.val = 64 + (20 + O.length) / 4)
    (h2 : z2.val * 256 + z3.val = 20 + O.length + payload.length)
    (h6 : z6.val * 256 + z7.val = (if df then 16384 else 0) + (if mf then 8192 else 0) + frag)
    (hfrag : frag ≤ 8191)
    (hmf : mf = true → payload.length % 8 = 0)
    (hc : c0.val * 256 + c1.val =
      Wire.internetChecksum (hdrList z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 0#u8 0#u8 s dd O))
    (fe : (frameIpv4Options 20 (wire O)).error = none)
    (fp : ∀ k, k < (frameIpv4Options 20 (wire O)).padding.length →
      byteAt (frameIpv4Options 20 (wire O)).padding k = 0)
    (hw : Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire O)).items = true) :
    ∃ d, Ipv4Encodes d ((wire (hdrList z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 s dd O)) ++ payload) ∧
      d.header.tos.toNat = z1.val ∧ d.header.identification.toNat = z4.val * 256 + z5.val ∧
      d.header.reservedFlag = false ∧ d.header.df = df ∧ d.header.mf = mf ∧
      d.header.fragmentOffset.toNat = frag ∧
      d.header.ttl.toNat = z8.val ∧ d.header.protocol.toNat = z9.val ∧
      d.header.src.toNat = beNat (wire s) 0 4 ∧ d.header.dst.toNat = beNat (wire dd) 0 4 ∧
      d.payload = payload ∧
      d.header.ihl.toNat * 4 = 20 + O.length ∧
      d.header.totalLength.toNat = 20 + O.length + payload.length ∧
      (interpretAll (frameIpv4Options 20 (wire O)).items true).map (List.map Prod.snd) =
        .ok d.header.options := by
  set H := hdrList z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 s dd O with hH
  set b := (wire H) ++ payload with hb
  have hlen : H.length = 20 + O.length := by simp [hH, hdrList, hs, hd]; omega
  have blen : b.length = 20 + O.length + payload.length := by simp [hb, hlen]
  -- The first twelve octets.
  have pre : ∀ i, i < 12 → byteAt b i =
      ([z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, c0, c1][i]!).val := by
    intro i hi
    rw [hb, byteAt_app _ _ _ (by simp [hlen]; omega), Ipv4HeaderRfc.byteAt_w _ _ (by omega)]
    simp only [hH, hdrList, List.append_assoc]
    rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by simp; omega),
      List.getElem_append_left (by simp; omega)]
  have b0 : byteAt b 0 = z0.val := pre 0 (by omega)
  have b1 : byteAt b 1 = z1.val := pre 1 (by omega)
  have b2 : byteAt b 2 = z2.val := pre 2 (by omega)
  have b3 : byteAt b 3 = z3.val := pre 3 (by omega)
  have b4 : byteAt b 4 = z4.val := pre 4 (by omega)
  have b5 : byteAt b 5 = z5.val := pre 5 (by omega)
  have b6 : byteAt b 6 = z6.val := pre 6 (by omega)
  have b7 : byteAt b 7 = z7.val := pre 7 (by omega)
  have b8 : byteAt b 8 = z8.val := pre 8 (by omega)
  have b9 : byteAt b 9 = z9.val := pre 9 (by omega)
  have two : ∀ (c : Bytes) (i : Nat), beNat c i 2 = byteAt c i * 256 + byteAt c (i + 1) := by
    intro c i; simp [beNat, List.range_succ]
  have z6l := z6.hBounds
  have z7l := z7.hBounds
  simp only [UScalarTy.U8_numBits_eq] at z6l z7l
  have ver : v4Version b = 4 := by unfold v4Version; rw [b0, h0]; omega
  have ihl : v4Ihl b = (20 + O.length) / 4 := by unfold v4Ihl; rw [b0, h0]; omega
  have hl : v4HeaderLen b = 20 + O.length := by unfold v4HeaderLen; rw [ihl]; omega
  have tl : v4TotalLength b = 20 + O.length + payload.length := by
    unfold v4TotalLength be16; rw [two, b2, b3, h2]
  have rsv : v4ReservedFlag b = false := by
    unfold v4ReservedFlag; rw [b6]; simp only [decide_eq_false_iff_not]
    cases df <;> cases mf <;> simp at h6 <;> omega
  have dfv : v4DF b = df := by
    unfold v4DF; rw [b6]; cases df <;> cases mf <;> simp at h6 ⊢ <;> omega
  have mfv : v4MF b = mf := by
    unfold v4MF; rw [b6]; cases df <;> cases mf <;> simp at h6 ⊢ <;> omega
  have fov : v4FragmentOffset b = frag := by
    unfold v4FragmentOffset be16; rw [two, b6, b7, h6]; cases df <;> cases mf <;> simp <;> omega
  have area : slice b 20 (v4HeaderLen b - 20) = wire O := by
    rw [hl, hb]
    unfold slice
    have : (wire H) = (wire ([z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, c0, c1] ++ s ++ dd)) ++ (wire O) := by
      simp [hH, hdrList]
    rw [this, List.append_assoc, List.drop_append_of_le_length (by simp [hs, hd]),
      List.drop_eq_nil_of_le (by simp [hs, hd]), List.nil_append,
      show 20 + O.length - 20 = O.length by omega, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  have head : b.take (v4HeaderLen b) = wire H := by
    rw [hl, hb, List.take_append_of_le_length (by simp [hlen]), List.take_of_length_le (by simp [hlen])]
  -- The checksum.
  have hA : ([z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] : List U8).length = 10 := rfl
  have hsplit : H = [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] ++ [c0, c1] ++ (s ++ dd ++ O) := by
    simp [hH, hdrList]
  have hc' : c0.val * 256 + c1.val = Wire.internetChecksum
      ([z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] ++ [0#u8, 0#u8] ++ (s ++ dd ++ O)) := by
    rw [hc]; simp [hdrList]
  have cv : ChecksumVerifies (b.take (v4HeaderLen b)) := by
    rw [head, ChecksumVerifies, toWire_wire, hsplit]
    exact cv_written _ _ (by simp) c0 c1 hc'
  have wc : b.take (v4HeaderLen b) = withChecksum (b.take (v4HeaderLen b)) 10 := by
    rw [head, hsplit, with_written _ _ hA c0 c1 hc']
  -- No option error.
  have noopt := send_no_option_error (wire O) fe fp hw
  have trusted : V4HeaderTrusted b := by
    refine ⟨by omega, ver, by omega, by omega, cv⟩
  have valid : Ipv4Valid b true := by
    intro e he
    by_cases k : Witness.optionKind e = true
    · rw [Witness.hasError_option k, area] at he
      exact noopt e he.2
    · cases e with
      | truncated =>
        rcases he with h | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      | badVersion => exact he.2 ver
      | badIhl => have := he.2; omega
      | badChecksum => exact he.2.2.2 cv
      | badTotalLength => have := he.2; omega
      | reservedFlag => have := he.2; rw [rsv] at this; cases this
      | fragmentMisaligned =>
        obtain ⟨-, -, hm, hmis⟩ := he
        rw [mfv] at hm
        have := hmf hm
        omega
      | _ => simp [Witness.optionKind] at k
  -- The meaning.
  obtain ⟨-, -, items_ok, -⟩ : True ∧ True ∧
      (∀ p r, (p, r) ∈ (frameIpv4Options 20 (wire O)).items → ipv4OptionErrors p r true = []) ∧
      True := ⟨trivial, trivial, fun p r m => (walk_all _ 0 (by omega) hw p r m).2.2.1, trivial⟩
  have interp := interpret_ok _ true items_ok
  have mean : ipv4Meaning b true = some
      { header :=
          { ihl := BitVec.ofNat 4 (v4Ihl b)
            tos := BitVec.ofNat 8 (v4Tos b)
            totalLength := BitVec.ofNat 16 (v4TotalLength b)
            identification := BitVec.ofNat 16 (v4Identification b)
            reservedFlag := v4ReservedFlag b
            df := v4DF b
            mf := v4MF b
            fragmentOffset := BitVec.ofNat 13 (v4FragmentOffset b)
            ttl := BitVec.ofNat 8 (v4Ttl b)
            protocol := BitVec.ofNat 8 (v4Protocol b)
            checksum := BitVec.ofNat 16 (v4Checksum b)
            src := BitVec.ofNat 32 (v4Src b)
            dst := BitVec.ofNat 32 (v4Dst b)
            options := ((frameIpv4Options 20 (wire O)).items.map
              (fun x => (x.1, decodeIpv4Option x.2))).map Prod.snd }
        payload := slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b) } := by
    unfold ipv4Meaning
    simp only
    have cond : b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ v4HeaderLen b ≤ v4TotalLength b ∧
        v4TotalLength b ≤ b.length ∧ (frameIpv4Options 20 (wire O)).error = none :=
      ⟨by omega, by omega, by omega, by omega, fe⟩
    rw [area]
    simp only [cond, true_and, ↓reduceIte, interp]
  refine ⟨_, ⟨valid, by omega, wc, ?_, mean⟩, ?_, ?_, rsv, dfv, mfv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact security_ok _ (fun p r m => (walk_all _ 0 (by omega) hw p r m).2.2.2)
  · show (BitVec.ofNat 8 (v4Tos b)).toNat = _
    rw [BitVec.toNat_ofNat]; unfold v4Tos; rw [b1]; have := z1.hBounds; simp at this; omega
  · show (BitVec.ofNat 16 (v4Identification b)).toNat = _
    rw [BitVec.toNat_ofNat]; unfold v4Identification be16; rw [two, b4, b5]
    have := z4.hBounds; have := z5.hBounds; simp at *; omega
  · show (BitVec.ofNat 13 (v4FragmentOffset b)).toNat = _
    rw [BitVec.toNat_ofNat, fov]; omega
  · show (BitVec.ofNat 8 (v4Ttl b)).toNat = _
    rw [BitVec.toNat_ofNat]; unfold v4Ttl; rw [b8]; have := z8.hBounds; simp at this; omega
  · show (BitVec.ofNat 8 (v4Protocol b)).toNat = _
    rw [BitVec.toNat_ofNat]; unfold v4Protocol; rw [b9]; have := z9.hBounds; simp at this; omega
  · show (BitVec.ofNat 32 (v4Src b)).toNat = _
    rw [BitVec.toNat_ofNat]
    have e : v4Src b = beNat (wire s) 0 4 := by
      unfold v4Src be32
      apply beNat_congr
      intro k hk
      rw [hb, byteAt_app _ _ _ (by simp [hlen]; omega), Ipv4HeaderRfc.byteAt_w _ _ (by omega),
        Ipv4HeaderRfc.byteAt_w _ _ (by omega)]
      simp only [hH, hdrList, List.append_assoc]
      rw [getElem!_pos _ _ (by simp [hs, hd]; omega), getElem!_pos _ _ (by omega)]
      rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
      simp
    rw [e, Nat.mod_eq_of_lt (by have := beNat_lt (wire s) 0 4; simpa using this)]
  · show (BitVec.ofNat 32 (v4Dst b)).toNat = _
    rw [BitVec.toNat_ofNat]
    have e : v4Dst b = beNat (wire dd) 0 4 := by
      unfold v4Dst be32
      apply beNat_congr
      intro k hk
      rw [hb, byteAt_app _ _ _ (by simp [hlen]; omega), Ipv4HeaderRfc.byteAt_w _ _ (by omega),
        Ipv4HeaderRfc.byteAt_w _ _ (by omega)]
      simp only [hH, hdrList, List.append_assoc]
      rw [getElem!_pos _ _ (by simp [hs, hd]; omega), getElem!_pos _ _ (by omega)]
      rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega),
        List.getElem_append_right (by simp [hs]; omega),
        List.getElem_append_left (by simp [hs]; omega)]
      simp [hs, show 16 + k - 12 - 4 = k from by omega]
    rw [e, Nat.mod_eq_of_lt (by have := beNat_lt (wire dd) 0 4; simpa using this)]
  · show slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b) = payload
    rw [hl, tl, hb]
    unfold slice
    rw [List.drop_append_of_le_length (by simp [hlen]), List.drop_eq_nil_of_le (by simp [hlen]),
      List.nil_append, show 20 + O.length + payload.length - (20 + O.length) = payload.length by omega,
      List.take_of_length_le (by simp)]
  · show (BitVec.ofNat 4 (v4Ihl b)).toNat * 4 = _
    rw [BitVec.toNat_ofNat, ihl]; omega
  · show (BitVec.ofNat 16 (v4TotalLength b)).toNat = _
    have z2l := z2.hBounds
    have z3l := z3.hBounds
    simp only [UScalarTy.U8_numBits_eq] at z2l z3l
    rw [BitVec.toNat_ofNat, tl]; omega
  · rw [interp]; rfl


/-! ## What `PutIpv4::new` builds -/

theorem be2 (x : U16) : ∃ a b : U8, (core.num.U16.to_be_bytes x).val = [a, b] ∧
    a.val * 256 + b.val = x.val := by
  have hl : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  match hv : (core.num.U16.to_be_bytes x).val, hl with
  | [a, b], _ =>
    refine ⟨a, b, rfl, ?_⟩
    have e : core.num.U16.to_be_bytes x = Std.Array.make 2#usize [a, b] := by
      apply Std.Array.ext
      rw [hv]
      simp [Std.Array.make]
    have := Pz.be16_val a b
    rw [← e, Pz.be16_from_to] at this
    exact this.symm

theorem setSlice_left {α : Type} (A R M : List α) (i : Nat) (h : i + M.length ≤ A.length) :
    (A ++ R).setSlice! i M = A.setSlice! i M ++ R := by
  simp only [List.setSlice!, List.length_append]
  rw [show min M.length (A.length + R.length - i) = M.length by omega,
    show min M.length (A.length - i) = M.length by omega,
    List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp

theorem setSlice_right {α : Type} (A R M : List α) (h : M.length ≤ R.length) :
    (A ++ R).setSlice! A.length M = A ++ (M ++ R.drop M.length) := by
  simp only [List.setSlice!, List.length_append]
  rw [show min M.length (A.length + R.length - A.length) = M.length by omega,
    List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _),
    List.take_of_length_le (le_refl _), List.drop_append]
  simp

theorem set_app {α : Type} (A R : List α) (i : Nat) (x : α) (h : i < A.length) :
    (A ++ R).set i x = A.set i x ++ R := by
  induction A generalizing i with
  | nil => simp at h
  | cons a A ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih i (by simpa using h)]

theorem or64 : ∀ x, x < 64 → 64 ||| x = 64 + x := by decide

/-- What the emitter holds once it has built a header. -/
def Built (h : ip.Ipv4) (backing : Slice U8) (put : ip.PutIpv4) : Prop :=
  ∃ (z0 z2 z3 z4 z5 z6 z7 c0 c1 : U8) (O : List U8),
    O = (Wire.Span.mk h.options.start.val h.options.end.val).of backing.val ∧
    put.at.val = 0 ∧ put.length.val = 20 + O.length ∧
    put.bytes.val.take put.length.val =
      hdrList z0 h.traffic_class z2 z3 z4 z5 z6 z7 h.ttl h.protocol c0 c1 h.source.val
        h.destination.val O ∧
    O.length ≤ 40 ∧ O.length % 4 = 0 ∧
    z0.val = 64 + (20 + O.length) / 4 ∧
    z2.val * 256 + z3.val = 20 + O.length + h.payload_length.val ∧
    z4.val * 256 + z5.val = h.identification.val ∧
    z6.val * 256 + z7.val = (if h.dont_fragment then 16384 else 0) +
      (if h.more_fragments then 8192 else 0) + h.fragment_offset.val ∧
    h.fragment_offset.val ≤ 8191 ∧
    (h.more_fragments = true → h.payload_length.val % 8 = 0) ∧
    c0.val * 256 + c1.val = Wire.internetChecksum (hdrList z0 h.traffic_class z2 z3 z4 z5 z6 z7
      h.ttl h.protocol 0#u8 0#u8 h.source.val h.destination.val O) ∧
    (frameIpv4Options 20 (wire O)).error = none ∧
    (∀ k, k < (frameIpv4Options 20 (wire O)).padding.length →
      byteAt (frameIpv4Options 20 (wire O)).padding k = 0) ∧
    Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire O)).items = true

/-- What the emitter needs to build a header: an options span within its
backing, at most forty octets and a whole number of words, that the spec frames
with zero padding and whose options pass the walk before sending; a fragment
offset of thirteen bits; data of a multiple of eight octets when More
Fragments is set; and a Total Length of sixteen bits. -/
def Accepts (h : ip.Ipv4) (backing : Slice U8) : Prop :=
  h.options.start.val ≤ h.options.end.val ∧ h.options.end.val ≤ backing.val.length ∧
  ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val).length ≤ 40 ∧
  ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val).length % 4 = 0 ∧
  h.fragment_offset.val ≤ 8191 ∧
  (h.more_fragments = true → h.payload_length.val % 8 = 0) ∧
  20 + ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val).length +
    h.payload_length.val ≤ 65535 ∧
  (frameIpv4Options 20 (wire ((Wire.Span.mk h.options.start.val h.options.end.val).of
    backing.val))).error = none ∧
  (∀ k, k < (frameIpv4Options 20 (wire ((Wire.Span.mk h.options.start.val
      h.options.end.val).of backing.val))).padding.length →
    byteAt (frameIpv4Options 20 (wire ((Wire.Span.mk h.options.start.val
      h.options.end.val).of backing.val))).padding k = 0) ∧
  Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire ((Wire.Span.mk h.options.start.val
    h.options.end.val).of backing.val))).items = true

theorem new_spec (h : ip.Ipv4) (backing : Slice U8) :
    ip.PutIpv4.new h backing ⦃ r => (∀ put, r = .Ok put → Built h backing put) ∧
      (Accepts h backing → ∃ put, r = .Ok put) ⦄ := by
  unfold ip.PutIpv4.new
  obtain ⟨o, ho, hsome, hval⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc h.options backing)
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    intro acc
    have := hsome.mpr ⟨acc.1, acc.2.1⟩
    simp at this
  | some val =>
    have hv := hval val rfl
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    · rename_i h40
      simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, exists_false, true_and]
      intro acc
      have := acc.2.2.1
      rw [← hv] at this
      simp [Slice.len] at h40
      scalar_tac
    rename_i h40
    step*
    · simp only [reduceCtorEq, false_implies, implies_true, exists_false, true_and]
      intro acc
      have := ‹h.fragment_offset > 8191#u16›
      have := acc.2.2.2.2.1
      scalar_tac
    · simp only [reduceCtorEq, false_implies, implies_true, exists_false, true_and]
      intro acc
      have hmf := ‹(h.more_fragments && decide ¬b1 = true) = true›
      have := acc.2.2.2.2.2.1
      cases hm : h.more_fragments <;> simp_all
    pick_goal 2
    · simp only [reduceCtorEq, false_implies, implies_true, exists_false, true_and]
      intro acc
      have := acc.2.2.2.1
      rw [← hv] at this
      have hb := ‹¬b = true›
      rw [b_post] at hb
      exact hb (by simpa [Slice.len] using this)
    have h4 : val.val.length % 4 = 0 := by
      have hb := ‹b = true›
      rw [b_post] at hb
      simpa [Slice.len] using hb
    have hfrag : h.fragment_offset.val ≤ 8191 := by
      have := ‹¬h.fragment_offset > 8191#u16›
      scalar_tac
    have hmf : h.more_fragments = true → h.payload_length.val % 8 = 0 := by
      intro m
      have := ‹¬(h.more_fragments && decide ¬b1 = true) = true›
      rw [m] at this
      cases hb1 : b1
      · rw [hb1] at this; simp at this
      · have := b1_post; rw [hb1] at this; simpa using this
    apply WP.spec_bind (opts_spec val)
    intro r1 hr1
    obtain ⟨hr1, hiff1⟩ := hr1
    rcases hr1 with rfl | rfl
    swap
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      intro acc
      obtain ⟨-, -, -, -, -, -, -, fe, fp, -⟩ := acc
      rw [← hv] at fe fp
      exact absurd (hiff1.mpr ⟨fe, fp⟩) (by simp)
    have clean := hiff1.mp rfl
    simp only [bind_ok]
    step*
    rcases o1 with _ | val1
    · simp at o1_post; scalar_tac
    obtain ⟨-, hv1, -⟩ := o1_post
    simp only [bind_ok]
    simp only [lift, bind_ok]
    have c2 := Usize.checked_add_bv_spec val1 (core.convert.num.FromUsizeU16.from h.payload_length)
    cases hc2 : val1.checked_add (core.convert.num.FromUsizeU16.from h.payload_length) with
    | none =>
      rw [hc2] at c2
      simp only [core.convert.num.FromUsizeU16.from_val_eq] at c2
      scalar_tac
    | some val2 =>
      rw [hc2] at c2
      obtain ⟨-, hv2, -⟩ := c2
      simp only [bind_ok]
      split
      · simp
        intro acc
        have := acc.2.2.2.2.2.2.1
        rw [← hv] at this
        have hm := ‹val2 > core.convert.num.FromUsizeU16.from core.num.U16.MAX›
        have hU : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
          rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
        rw [gt_iff_lt, UScalar.lt_equiv, hU] at hm
        rw [hv2, core.convert.num.FromUsizeU16.from_val_eq, hv1] at hm
        simp [Slice.len] at hm
        omega
      rename_i hmax
      step*
      · simp only [Slice.length] at s12_post1
        simp [Array.to_slice]
        omega
      -- The numbers the first twenty octets carry.
      obtain ⟨t0, t1, ht, htv⟩ := be2 (UScalar.cast .U16 val2)
      obtain ⟨i0, i1, hi, hiv⟩ := be2 h.identification
      obtain ⟨f0, f1, hf, hfv⟩ := be2 (i9 ||| i11 ||| h.fragment_offset)
      have hn : val.length ≤ 40 := by scalar_tac
      have hvl : val.val.length = val.length := rfl
      have hL : val1.val = 20 + val.length := by rw [hv1]; simp [Slice.len]
      have hUmax : 60 ≤ Usize.max := by scalar_tac
      -- The header array before the options.
      set z0 : U8 := 64#u8 ||| UScalar.cast .U8 i5 with hz0
      have r60 : List.replicate (60#usize : Usize).val (0#u8 : U8) =
          [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
            0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 (0#u8 : U8) := by
        rw [show (60#usize : Usize).val = 20 + 40 by simp, List.replicate_add]
        rfl
      have mid : ∀ (P N M S : List U8), M.length = N.length →
          (P ++ N ++ S).setSlice! P.length M = P ++ M ++ S := by
        intro P N M S hM
        rw [List.append_assoc, setSlice_right P (N ++ S) M (by simp; omega)]
        simp [hM]
      have B9 : b9.val = [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8,
          0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 (0#u8 : U8) := by
        have s2v : s2.val = [t0, t1] := by rw [s2_post]; simp [Array.to_slice, ht]
        have s5v : s5.val = [i0, i1] := by rw [s5_post]; simp [Array.to_slice, hi]
        have s8v : s8.val = [f0, f1] := by rw [s8_post]; simp [Array.to_slice, hf]
        have i0' : (0#usize : Usize).val = 0 := by simp
        have i1' : (1#usize : Usize).val = 1 := by simp
        have i8' : (8#usize : Usize).val = 8 := by simp
        have i9' : (9#usize : Usize).val = 9 := by simp
        rw [b9_post, Array.set_val_eq, b8_post, Array.set_val_eq, s6_post2, s8v, s3_post2, s5v,
          s_post2, s2v, b4_post, Array.set_val_eq, b3_post, Array.set_val_eq, Array.repeat_val, r60,
          i0', i1', i8', i9']
        generalize (0#u8 : U8) = zz
        rw [set_app _ _ _ _ (by simp), set_app _ _ _ _ (by simp), setSlice_left _ _ _ _ (by simp),
          setSlice_left _ _ _ _ (by simp), setSlice_left _ _ _ _ (by simp), set_app _ _ _ _ (by simp),
          set_app _ _ _ _ (by simp)]
        simp [List.setSlice!]
      have hsrc : h.source.val.length = 4 := h.source.property
      have hdst : h.destination.val.length = 4 := h.destination.property
      set P : List U8 := [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
        h.source.val ++ h.destination.val with hP
      have Plen : P.length = 20 := by simp [hP, hsrc, hdst]
      have B11 : (index_mut_back4 s14).val = P ++ List.replicate 40 (0#u8 : U8) := by
        rw [s12_post2, s14_post, s9_post2, s11_post, B9]
        simp only [Array.to_slice, Slice.from_val]
        have e1 := mid [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8]
          [0#u8, 0#u8, 0#u8, 0#u8] h.source.val ([0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8)
          (by simp [hsrc])
        simp only [List.length_cons, List.length_nil] at e1
        rw [show ([z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8, 0#u8,
            0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8) =
            [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
              [0#u8, 0#u8, 0#u8, 0#u8] ++ ([0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8) by rfl,
          e1]
        have e2 := mid ([z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
          h.source.val) [0#u8, 0#u8, 0#u8, 0#u8] h.destination.val (List.replicate 40 0#u8)
          (by simp [hdst])
        simp only [List.length_append, List.length_cons, List.length_nil, hsrc] at e2
        rw [show [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
            h.source.val ++ ([0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8) =
            [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
              h.source.val ++ [0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8 by simp, e2]
      simp only [Array.to_slice_mut, uncurry_apply_pair, core.slice.Slice.get_mut,
        core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
      split
      swap
      · simp
        rename_i hr
        exact fun _ => hr ⟨by scalar_tac, by simp [Array.to_slice, Slice.length]; omega⟩
      rename_i hrange
      simp only [bind_ok, uncurry_apply_pair]
      apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ val (by
        simp only [Slice.length, Slice.from_val, List.slice, Array.to_slice]
        simp; scalar_tac))
      intro target1 ht1
      subst target1
      have hlen20 : val.length = val1.val - (20#usize : Usize).val := by simp; omega
      simp only [hlen20, ↓reduceDIte]
      have hts : ((index_mut_back4 s14).to_slice).val = (index_mut_back4 s14).val := by
        simp [Array.to_slice]
      have i20 : (20#usize : Usize).val = 20 := by simp
      have sR : (P ++ List.replicate 40 (0#u8 : U8)).setSlice! 20 val.val =
          P ++ (val.val ++ (List.replicate 40 (0#u8 : U8)).drop val.length) := by
        rw [← Plen]; exact setSlice_right P _ val.val (by simp; omega)
      simp only [hts, B11, i20, sR]
      clear_value P
      have Dlen : ((List.replicate 40 (0#u8 : U8)).drop val.length).length = 40 - val.length := by simp
      set b12 := (index_mut_back4 s14).from_slice
        (Slice.from (P ++ (val.val ++ List.drop val.length (List.replicate 40 0#u8)))
          (by rw [List.length_append, Plen, List.length_append, List.length_drop, List.length_replicate]
              omega))
        with hb12def
      have B12 : b12.val = P ++ (val.val ++ List.drop val.length (List.replicate 40 0#u8)) := by
        rw [hb12def, Array.from_slice_val _ _ (by
          simp only [Slice.from_val, List.length_append, Plen, List.length_drop, List.length_replicate]
          simp; omega), Slice.from_val]
      have tk : b12.val.take val1.val = P ++ val.val := by
        rw [B12, hL, ← List.append_assoc, List.take_left' (by simp [Plen])]
      have hbL : (Ipv4Options.hb b12 val1.val).drop 20 = wire val.val := by
        unfold Ipv4Options.hb
        rw [← List.map_take, tk, List.map_append, List.drop_left' (by simp [Plen])]
      have hL60 : val1.val ≤ 60 := by omega
      apply WP.spec_bind (Ipv4Options.loop_spec b12 val1 .Send hL60 (val1.val - 20) 20#usize 0#u8
        (by simp) (by simp; omega) (by
          simp only [show (20#usize : Usize).val = 20 by simp]
          rw [hbL]; exact clean.1))
      intro r4 hr4
      obtain ⟨hr4, hiff4⟩ := hr4
      rcases hr4 with rfl | rfl
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        intro acc
        have aw := acc.2.2.2.2.2.2.2.2.2
        rw [← hv] at aw
        simp only [show (20#usize : Usize).val = 20 by simp, show (0#u8 : U8).val = 0 by simp, hbL,
          Ipv4Options.snd, Ipv4Options.dlv] at hiff4
        exact absurd (hiff4.mpr aw) (by simp)
      have walk := hiff4.mp rfl
      simp only [show (20#usize : Usize).val = 20 by simp, show (0#u8 : U8).val = 0 by simp, hbL,
        Ipv4Options.snd, Ipv4Options.dlv] at walk
      simp only [bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
      split
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        rename_i hr
        exact fun _ => hr (by simp [Array.to_slice, Slice.length]; omega)
      rename_i hto
      simp only [bind_ok]
      apply WP.spec_bind (CodecMeaning.internet_spec _)
      intro sum hsum
      have v3 : ∀ pr, (Slice.from (List.slice 0 val1.val b12.to_slice.val) pr : Slice U8).val =
          P ++ val.val := by
        intro pr
        rw [Slice.from_val]
        simp only [Array.to_slice, Slice.from_val, List.slice, Nat.sub_zero, List.drop_zero]
        exact tk
      rw [v3 _] at hsum
      obtain ⟨c0, c1, hc, hcv⟩ := be2 sum
      step*
      · simp only [Slice.length] at s18_post1
        simp [Array.to_slice]
        omega
      refine ⟨fun put hp => ?_, fun _ => ⟨_, rfl⟩⟩
      simp only [core.result.Result.Ok.injEq] at hp
      subst hp
      have s20v : s20.val = [c0, c1] := by rw [s20_post]; simp [Array.to_slice, hc]
      have mid' : ∀ (A N M S : List U8) (i : Nat), i = A.length → M.length = N.length →
          (A ++ N ++ S).setSlice! i M = A ++ M ++ S := by
        intro A N M S i hi hM
        subst hi
        exact mid A N M S hM
      have Psplit : P = [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol] ++
          [0#u8, 0#u8] ++ (h.source.val ++ h.destination.val) := by
        simp [hP]
      have fin : (index_mut_back5 s20).val.take val1.val =
          hdrList z0 h.traffic_class t0 t1 i0 i1 f0 f1 h.ttl h.protocol c0 c1 h.source.val
            h.destination.val val.val := by
        rw [s18_post2, s20v, B12, setSlice_left _ _ _ _ (by simp [Plen]), Psplit,
          mid' [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol] [0#u8, 0#u8] [c0, c1]
            (h.source.val ++ h.destination.val) 10 rfl rfl, hL]
        rw [show ([z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol] ++ [c0, c1] ++
              (h.source.val ++ h.destination.val)) ++
              (val.val ++ List.drop val.length (List.replicate 40 0#u8)) =
            hdrList z0 h.traffic_class t0 t1 i0 i1 f0 f1 h.ttl h.protocol c0 c1 h.source.val
              h.destination.val val.val ++ List.drop val.length (List.replicate 40 0#u8) by
              simp [hdrList],
          List.take_left' (by
            simp only [hdrList, List.length_append, List.length_cons, List.length_nil, hsrc, hdst, hvl])]
      have hz0v : z0.val = 64 + (20 + val.val.length) / 4 := by
        have c8 : (UScalar.cast .U8 i5).val = i5.val := by
          rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
        rw [hz0, UScalar.val_or, c8, i5_post, hL, show (64#u8 : U8).val = 64 by simp,
          or64 _ (by omega)]
      have htot : t0.val * 256 + t1.val = 20 + val.val.length + h.payload_length.val := by
        have hm := ‹¬val2 > core.convert.num.FromUsizeU16.from core.num.U16.MAX›
        have hU : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
          rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
        have hle : val2.val ≤ 65535 := by
          rw [gt_iff_lt, UScalar.lt_equiv, hU] at hm; omega
        rw [htv, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by
            simp only [UScalarTy.U16_numBits_eq, Nat.reducePow]; omega),
          hv2, core.convert.num.FromUsizeU16.from_val_eq, hL]
      have hflags : f0.val * 256 + f1.val = (if h.dont_fragment then 16384 else 0) +
          (if h.more_fragments then 8192 else 0) + h.fragment_offset.val := by
        rw [hfv, UScalar.val_or, UScalar.val_or, i9_post, i11_post]
        cases h.dont_fragment <;> cases h.more_fragments <;>
          simp [core.convert.num.FromU16Bool.from, U16.size, U16.numBits] <;>
          first
          | rw [show 16384 = 1 <<< 14 by rfl, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num; omega)]
          | rw [show 8192 = 1 <<< 13 by rfl, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num; omega)]
          | rw [show 24576 = 3 <<< 13 by rfl, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num; omega)]
      have hck : c0.val * 256 + c1.val = Wire.internetChecksum (hdrList z0 h.traffic_class t0 t1 i0 i1
          f0 f1 h.ttl h.protocol 0#u8 0#u8 h.source.val h.destination.val val.val) := by
        rw [hcv, hsum, hP]
        simp [hdrList]
      exact ⟨z0, t0, t1, i0, i1, f0, f1, c0, c1, val.val, hv, by simp, hL, fin, hn, h4, hz0v, htot, hiv,
        hflags, hfrag, hmf, hck, clean.1, clean.2, walk⟩

/-- An options span outside its backing is refused. -/
theorem new_outside {h : ip.Ipv4} {backing : Slice U8} (outside : backing.val.length < h.options.end.val) :
    ∃ why, ip.PutIpv4.new h backing = ok (.Err why) := by
  obtain ⟨o, ran, is_some, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc h.options backing)
  obtain rfl : o = none := by
    cases o with
    | none => rfl
    | some _ => exact absurd (is_some.mp rfl).2 (by omega)
  refine ⟨.Span, ?_⟩
  simp [ip.PutIpv4.new, ran, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-! ## The top theorem -/

/-- RFC 791 3.1 and 3.2, RFC 1122 3.2.1.8 and RFC 2113 2.1, sending a header:
`PutIpv4::new` gives an emitter at its start whose header ends with the
option octets its span gives; that header, followed by data of the length it
was given, is the encoding (`Ipv4Encodes`: no error when sending, Total Length,
the header checksum as `withChecksum` writes it, only the sixteen Security
levels, and the meaning) of a datagram with the given type of service,
identification, flags, fragment offset, time to live, protocol, addresses
and data, and the reserved flag clear. -/
theorem ipv4_header_encode (h : ip.Ipv4) (backing : Slice U8) :
    ip.PutIpv4.new h backing ⦃ r => ∀ put, r = .Ok put →
      put.at.val = 0 ∧
      (wire (put.bytes.val.take put.length.val)).drop 20 =
        (wire ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val)) ∧
      ∀ payload : Bytes, payload.length = h.payload_length.val →
        ∃ d, Ipv4Encodes d ((wire (put.bytes.val.take put.length.val)) ++ payload) ∧
          d.header.tos.toNat = h.traffic_class.val ∧
          d.header.identification.toNat = h.identification.val ∧
          d.header.reservedFlag = false ∧ d.header.df = h.dont_fragment ∧
          d.header.mf = h.more_fragments ∧
          d.header.fragmentOffset.toNat = h.fragment_offset.val ∧
          d.header.ttl.toNat = h.ttl.val ∧ d.header.protocol.toNat = h.protocol.val ∧
          d.header.src.toNat = beNat (wire h.source.val) 0 4 ∧
          d.header.dst.toNat = beNat (wire h.destination.val) 0 4 ∧
          d.payload = payload ⦄ := by
  apply WP.spec_mono (new_spec h backing)
  intro r hr put hp
  replace hr := hr.1
  obtain ⟨z0, z2, z3, z4, z5, z6, z7, c0, c1, O, hO, hat, hlen, hbytes, hOl, hO4, h0, h2, h4, h6,
    hfrag, hmf, hc, fe, fp, hw⟩ := hr put hp
  have hs : h.source.val.length = 4 := by simp
  have hd : h.destination.val.length = 4 := by simp
  refine ⟨hat, ?_, ?_⟩
  · rw [hbytes, ← hO]
    simp only [hdrList, List.map_append]
    rw [List.drop_left' (by simp [hs, hd])]
  · intro payload hpl
    rw [hbytes]
    obtain ⟨d, he, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, -, -, -⟩ :=
      encodes_of z0 h.traffic_class z2 z3 z4 z5 z6 z7 h.ttl h.protocol c0 c1 h.source.val
        h.destination.val O payload h.dont_fragment h.more_fragments h.fragment_offset.val hs hd hOl
        hO4 h0 (by rw [hpl]; exact h2) h6 hfrag (fun m => by rw [hpl]; exact hmf m) hc fe fp hw
    exact ⟨d, he, e1, by rw [e2, h4], e3, e4, e5, e6, e7, e8, e9, e10, e11⟩

end Ipv4Encode
