import IpRustWhole4

/-! # A whole IPv4 datagram through `whole4`

`whole4_end`: `whole4` with no reassembly to release hands `dispatch4` the
datagram's header (`header4`), data (`payload4`) and the datagram itself
(`datagram4`), with `mayReport4` and the header's addresses and protocol, so
any `dispatch4` result for such an input (`Dispatched`) is the result of the
whole datagram. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Whole

variable {B : Type} (bytes : B → List U8)

/-- The octets of a range of a buffer holding `p`: `p` cut to the range. -/
theorem held_range (b : B) (start stop : Usize) :
    held bytes { buf := b, span := { start := start, «end» := stop } } =
      ((octets (bytes b)).drop start.val).take (stop.val - start.val) := by
  simp [held, octets, List.map_take, List.map_drop]

/-- What `dispatch4` needs of a whole datagram's three ranges. -/
theorem whole_input4 (p : List UInt8) (ok_ : IpSpec.WellFormed4 p)
    (clean : IpSpec.optionsFault4 p = none) :
    20 ≤ (IpSpec.header4 p).length ∧
      (IpSpec.header4 p).length = FictionetSpec.Ip.v4Ihl (IpSpec.header4 p) * 4 ∧
      IpSpec.optionsFault4 (IpSpec.header4 p) = none ∧
      IpSpec.source4 (IpSpec.header4 p) = IpSpec.source4 p ∧
      IpSpec.destination4 (IpSpec.header4 p) = IpSpec.destination4 p ∧
      FictionetSpec.Ip.v4Protocol (IpSpec.header4 p) = FictionetSpec.Ip.v4Protocol p ∧
      20 ≤ (IpSpec.datagram4 p).length ∧
      (IpSpec.payload4 p).length + (IpSpec.datagram4 p).length < 2 ^ 17 := by
  obtain ⟨len20, -, ihl5, ihlTotal, totalLen, -⟩ := ok_
  have tl : FictionetSpec.Ip.v4TotalLength p < 65536 := by
    unfold FictionetSpec.Ip.v4TotalLength FictionetSpec.Ip.be16 FictionetSpec.Ip.beNat
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
      List.cons_append, Nat.add_zero, show (2 : Nat) + 1 = 3 from rfl]
    have a := IpSpec.Interface.byteAt_lt p 2
    have b := IpSpec.Interface.byteAt_lt p 3
    omega
  have hlen : (IpSpec.header4 p).length = FictionetSpec.Ip.v4Ihl p * 4 := by
    unfold IpSpec.header4; simp only [List.length_take]; omega
  have early : ∀ i, i < 20 → FictionetSpec.Ip.byteAt (IpSpec.header4 p) i = FictionetSpec.Ip.byteAt p i := by
    intro i hi
    simp [FictionetSpec.Ip.byteAt, IpSpec.header4,
      show i < FictionetSpec.Ip.v4Ihl p * 4 by omega]
  have ihl0 : FictionetSpec.Ip.v4Ihl (IpSpec.header4 p) = FictionetSpec.Ip.v4Ihl p := by
    unfold FictionetSpec.Ip.v4Ihl
    rw [early 0 (by omega)]
  have hh : IpSpec.header4 (IpSpec.header4 p) = IpSpec.header4 p := by
    show (IpSpec.header4 p).take (FictionetSpec.Ip.v4Ihl (IpSpec.header4 p) * 4) = _
    rw [ihl0, ← hlen, List.take_length]
  have sl : ∀ off, off + 4 ≤ 20 →
      FictionetSpec.Ip.slice (IpSpec.header4 p) off 4 = FictionetSpec.Ip.slice p off 4 := by
    intro off h
    simp only [FictionetSpec.Ip.slice, IpSpec.header4, List.drop_take]
    rw [List.take_take]
    congr 1
    omega
  refine ⟨by omega, by rw [hlen, ihl0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IpSpec.optionsFault4 at clean ⊢
    rw [hh, ihl0]
    exact clean
  · exact sl 12 (by omega)
  · exact sl 16 (by omega)
  · exact early 9 (by omega)
  · unfold IpSpec.datagram4; simp only [List.length_take]; omega
  · unfold IpSpec.payload4 IpSpec.datagram4 FictionetSpec.Ip.slice
    simp only [List.length_take, List.length_drop]
    omega

/-- `whole4` with no reassembly to release, on a well-formed datagram with
sound options, with the header length `ihl` and Total Length `total`
`well_formed4` returned: it hands `dispatch4` the datagram's header, data
and the datagram itself (RFC 791 3.1: octets past Total Length are not part
of it), with `mayReport4`, so whatever `dispatch4` gives for such an input
(`arms`) is the whole datagram's result. -/
theorem whole4_end {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (packet : B) (link : types.LinkCast)
    (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (clean : IpSpec.optionsFault4 (octets (bytes packet)) = none)
    (ihl total : Usize) (hihl : ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4)
    (htotal : total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet)))
    (arms : ∀ (src dst : U32) (proto : U8) (header payload invoking : types.Held B) (rep : Bool),
      Input4 bytes src dst proto header payload invoking →
      ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep false
          types.END = ok (r, s') ∧
        Dispatched bytes s m (held bytes header) (held bytes payload) false rep
          (held bytes invoking) r s') :
    ∃ r s', receive.Ip.whole4 inst s packet ihl total link types.END = ok (r, s') ∧
      Dispatched bytes s m (IpSpec.header4 (octets (bytes packet)))
        (IpSpec.payload4 (octets (bytes packet))) false
        (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
          (linkCast link))
        (IpSpec.datagram4 (octets (bytes packet))) r s' := by
  obtain ⟨sl, hsl, hv⟩ := laws.read packet
  have wf := ok_
  obtain ⟨len20, -, ihl5, ihlTotal, fits, -⟩ := wf
  obtain ⟨long, exact, clean', src4, dst4, proto4, quoted, small⟩ := whole_input4 _ ok_ clean
  have plen : (octets (bytes packet)).length = (bytes packet).length := octets_length _
  obtain ⟨s1, hs1, hs1v, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := total } sl
      (by simp [Slice.length, hv]; omega))
  have d1 : octets s1.val = IpSpec.datagram4 (octets (bytes packet)) := by
    rw [hs1v, hv]
    simp [octets, List.slice, IpSpec.datagram4, htotal, List.map_take]
  have long1 : 20 ≤ s1.val.length := by
    rw [← octets_length, d1, IpSpec.datagram4, List.length_take]; omega
  have ihl1 : ihl.val = FictionetSpec.Ip.v4Ihl (octets s1.val) * 4 := by
    rw [d1, ihl_datagram4 _ ok_]; exact hihl
  have mr := may_report4_spec (B := B) inst s s1 ihl link long1 ihl1
  rw [d1] at mr
  have slLong : 20 ≤ sl.val.length := by rw [hv]; omega
  obtain ⟨src, dst, hsrc, hdst, es, ed⟩ := addresses4 sl slLong
  rw [hv] at es ed
  obtain ⟨pr, hpr, hprv⟩ := ok_of_spec
    (Slice.index_usize_spec sl 9#usize (by simp [Slice.length]; omega))
  have prv : pr.val = FictionetSpec.Ip.v4Protocol (octets (bytes packet)) := by
    rw [← hv]
    simp [FictionetSpec.Ip.v4Protocol, FictionetSpec.Ip.byteAt, octets,
      List.getElem?_eq_getElem (show 9 < sl.val.length by omega), hprv, octet_toNat]
  obtain ⟨t, ht, htv⟩ := laws.clone packet
  let header : types.Held B := { buf := t, span := { start := 0#usize, «end» := ihl } }
  let payload : types.Held B := { buf := t, span := { start := ihl, «end» := total } }
  let invoking : types.Held B := { buf := packet, span := { start := 0#usize, «end» := total } }
  have hh : held bytes header = IpSpec.header4 (octets (bytes packet)) := by
    simp only [header, held_range, htv, IpSpec.header4, hihl]
    simp
  have hp : held bytes payload = IpSpec.payload4 (octets (bytes packet)) := by
    simp only [payload, held_range, htv, IpSpec.payload4, FictionetSpec.Ip.slice, hihl, htotal]
  have hi : held bytes invoking = IpSpec.datagram4 (octets (bytes packet)) := by
    simp only [invoking, held_range, IpSpec.datagram4, htotal]
    simp
  have inp : Input4 bytes src dst pr header payload invoking := by
    refine
      { headerIn := ⟨by simp [header], by simp [header, htv]; omega⟩
        payloadIn := ⟨by simp [payload]; omega, by simp [payload, htv]; omega⟩
        invokingIn := ⟨by simp [invoking], by simp [invoking]; omega⟩
        long := by rw [hh]; exact long
        exact := by rw [hh]; exact exact
        clean := by rw [hh]; exact clean'
        source := by rw [hh, src4, es]
        destination := by rw [hh, dst4, ed]
        protocol := by rw [hh, proto4, prv]
        quoted := by rw [hi]; exact quoted
        small := by rw [hp, hi]; exact small }
  obtain ⟨r, s', run, out⟩ := arms src dst pr header payload invoking
    (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
      (linkCast link)) inp
  rw [hh, hp, hi] at out
  refine ⟨r, s', ?_, out⟩
  unfold receive.Ip.whole4
  simp only [hsl, bind_ok, core.slice.index.Slice.index, hs1, mr, hsrc, hdst, hpr, ht]
  exact run

/-- RFC 791 3.2: a well-formed, unfragmented datagram for this host with
sound options and no open source route has only the `whole` successors:
dispatched from the machine, or (Don't Fragment clear) from the machine
with the reassembly of the same identity released. -/
theorem receive4_whole_only {cfg : IpSpec.Config} {m mid : IpSpec.Machine} {p : List UInt8}
    {b : IpSpec.LinkCast} (ok : IpSpec.WellFormed4 p) (addressed : IpSpec.Addressed4 cfg p b)
    (clean : IpSpec.Clean4 p)
    (unfragmented : FictionetSpec.Ip.v4MF p = false ∧ FictionetSpec.Ip.v4FragmentOffset p = 0)
    (h : IpSpec.Receive4 cfg m p b mid) :
    ∃ s1, (s1 = m ∨ (FictionetSpec.Ip.v4DF p = false ∧ s1 = m.put (IpSpec.key4 p) none)) ∧
      IpSpec.Dispatch4 cfg (IpSpec.header4 p) (IpSpec.payload4 p) false
        (IpSpec.mayReport4 cfg (IpSpec.datagram4 p) b) (IpSpec.datagram4 p) s1 mid := by
  cases h with
  | whole _ _ _ _ _ _ _ _ flush dispatch => exact ⟨_, flush, dispatch⟩
  | _ => simp_all [IpSpec.Clean4]

/-- The Flags and Fragment Offset word: its low 14 bits are zero exactly for
a datagram that is not a fragment (More Fragments clear, offset 0), and bit
14 is Don't Fragment (RFC 791 3.1). -/
theorem flags4_spec (p : List UInt8) (flags : U16)
    (hf : flags.val = FictionetSpec.Ip.be16 p 6) :
    ((flags &&& 16383#u16) = 0#u16 ↔
        FictionetSpec.Ip.v4MF p = false ∧ FictionetSpec.Ip.v4FragmentOffset p = 0) ∧
      ((flags &&& 16384#u16) = 0#u16 ↔ FictionetSpec.Ip.v4DF p = false) := by
  have b6 := IpSpec.Interface.byteAt_lt p 6
  have b7 := IpSpec.Interface.byteAt_lt p 7
  have word : FictionetSpec.Ip.be16 p 6 =
      FictionetSpec.Ip.byteAt p 6 * 256 + FictionetSpec.Ip.byteAt p 7 := by
    simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]
  have low : (flags &&& 16383#u16).val = flags.val % 16384 := by
    rw [UScalar.val_and, show (16383#u16).val = 2 ^ 14 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have dfBit : (flags &&& 16384#u16).val = 16384 * (flags.val / 16384 % 2) := by
    rw [UScalar.val_and, show (16384#u16).val = 2 ^ 14 from rfl, Nat.and_two_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (flags.val / 16384) with h | h <;> simp only [Nat.reducePow, h] <;> rfl
  have zero : ∀ x : U16, x = 0#u16 ↔ x.val = 0 := fun x =>
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  constructor
  · rw [zero, low]
    simp only [FictionetSpec.Ip.v4MF, FictionetSpec.Ip.v4FragmentOffset, hf, word,
      decide_eq_false_iff_not]
    omega
  · rw [zero, dfBit]
    simp only [FictionetSpec.Ip.v4DF, hf, word, decide_eq_false_iff_not]
    omega

/-- RFC 791 3.2, `Receive4.whole`: a well-formed, unfragmented datagram for
this host with sound options and no open source route, given what
`dispatch4` gives for a whole datagram's inputs (`arms`). The engine takes
it as the spec's step (accepted, or congested when no step fits), except in
the one case its retry is for: Don't Fragment clear and no dispatch from
the machine as it is fits. Then `Receive4.whole` may still release the
reassembly of the same identity (`flush`), and `packet4` tries again with
that slot released. -/
theorem packet4_whole {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (addressed : IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link))
    (clean : IpSpec.Clean4 (octets (bytes packet)))
    (unfragmented : FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
      FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0)
    (arms : ∀ (src dst : U32) (proto : U8) (header payload invoking : types.Held B) (rep : Bool),
      Input4 bytes src dst proto header payload invoking →
      ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep false
          types.END = ok (r, s') ∧
        Dispatched bytes s m (held bytes header) (held bytes payload) false rep
          (held bytes invoking) r s') :
    (∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s') ∨
    (FictionetSpec.Ip.v4DF (octets (bytes packet)) = false ∧
      ¬ ∃ mid after, IpSpec.Dispatch4 (conf s.config Q S F H)
          (IpSpec.header4 (octets (bytes packet))) (IpSpec.payload4 (octets (bytes packet))) false
          (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
            (linkCast link))
          (IpSpec.datagram4 (octets (bytes packet))) m mid ∧
        IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧ after.Fits (conf s.config Q S F H)) := by
  obtain ⟨sl, ihl, total, src, dst, flags, hsl, hv, hw, hihl, htotal, hsrc, hdst, ha, hf⟩ :=
    packet4_front bytes laws s packet link ok_ addressed
  have hfv : flags.val = FictionetSpec.Ip.be16 (octets (bytes packet)) 6 := by
    have w := be16_val sl 6#usize (by simp)
    rw [hf] at w
    simp only [WP.spec_ok] at w
    rw [w, ← hv]
    simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]
  obtain ⟨fragIff, dfIff⟩ := flags4_spec _ flags hfv
  have notFrag : (flags &&& 16383#u16) = 0#u16 := fragIff.mpr unfragmented
  have notFragN : flags.val &&& 16383 = 0 := by
    simpa [UScalar.val_and] using congrArg UScalar.val notFrag
  have hihl' : ihl.val = FictionetSpec.Ip.v4Ihl (octets sl.val) * 4 := by rw [hv]; exact hihl
  have h20 : 20 ≤ ihl.val := by have := ok_.2.2.1; omega
  have hlen : ihl.val ≤ sl.val.length := by
    have := ok_.2.2.2.1; have := ok_.2.2.2.2.1; rw [hv, ← octets_length]; omega
  obtain ⟨fr, hfr, hfrv⟩ := options_fault4_spec sl ihl hihl' h20 hlen
  rw [hv, clean.1] at hfrv
  have frnone : fr = none := by cases fr <;> simp_all
  have ro := route_open4_spec sl ihl hihl' h20 hlen (by rw [hv]; exact clean.1)
  rw [hv, clean.2] at ro
  obtain ⟨t, ht, htv⟩ := laws.clone packet
  obtain ⟨r, s1, run, cfg1, hs1, out⟩ := whole4_end bytes laws s m t link (by rw [htv]; exact ok_)
    (by rw [htv]; exact clean.1) ihl total (by rw [htv]; exact hihl) (by rw [htv]; exact htotal) arms
  simp only [htv] at out
  have mkStep : ∀ mid after, IpSpec.Dispatch4 (conf s.config Q S F H)
        (IpSpec.header4 (octets (bytes packet))) (IpSpec.payload4 (octets (bytes packet))) false
        (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
          (linkCast link))
        (IpSpec.datagram4 (octets (bytes packet))) m mid →
      IpSpec.IcmpDrain (conf s.config Q S F H) mid after →
      IpSpec.Transition (conf s.config Q S F H) m
        (.packet4 (octets (bytes packet)) (linkCast link)) after := fun mid after d drain =>
    .packet4 m mid after _ _ (.whole m m mid _ _ ok_ addressed clean unfragmented (.inl rfl) d) drain
  cases r with
  | true =>
    simp only [↓reduceIte] at out
    obtain ⟨mid, after, d, drain, fit, rel'⟩ := out
    refine .inl ⟨s1, ?_, cfg1, hs1, after, .accept (mkStep mid after d drain) fit, rel'⟩
    unfold receive.Ip.packet4
    by_cases ne20 : ihl.val = 20 <;>
      simp [hsl, hw, hsrc, hdst, ha, hf, ne20, hfr, frnone, ro, notFragN, ht, run, u_eq, lift]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨same, ⟨mid, after, d, drain⟩, none⟩ := out
    subst same
    have dfcN : flags.val &&& 16384 = 0 ↔ (flags &&& 16384#u16) = 0#u16 := by
      constructor
      · intro h; exact UScalar.eq_of_val_eq (by simpa [UScalar.val_and] using h)
      · intro h; simpa [UScalar.val_and] using congrArg UScalar.val h
    by_cases dfc : (flags &&& 16384#u16) = 0#u16
    · exact .inr ⟨dfIff.mp dfc, none⟩
    · refine .inl ⟨s1, ?_, rfl, HandlesStep.refl s1, m, .congested trivial
        ⟨after, mkStep mid after d drain⟩ ?_, rel⟩
      · unfold receive.Ip.packet4
        by_cases ne20 : ihl.val = 20 <;>
          simp [hsl, hw, hsrc, hdst, ha, hf, ne20, hfr, frnone, ro, notFragN, ht, run, dfc, dfcN, u_eq, lift]
      · rintro ⟨after', tr, fit⟩
        cases tr with
        | packet4 mid' _ _ _ receive' drain' =>
          obtain ⟨s1', flush, d'⟩ := receive4_whole_only ok_ addressed clean unfragmented receive'
          rcases flush with rfl | ⟨dff, -⟩
          · exact none ⟨mid', after', d', drain', fit⟩
          · exact dfc (dfIff.mpr dff)

end Whole

end IpRust

#print axioms IpRust.held_range
#print axioms IpRust.whole_input4
#print axioms IpRust.whole4_end
#print axioms IpRust.receive4_whole_only
#print axioms IpRust.flags4_spec
#print axioms IpRust.packet4_whole
