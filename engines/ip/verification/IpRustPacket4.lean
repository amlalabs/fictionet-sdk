import IpRustHeld4
import IpRustSlotOf
import IpRustStarts
import IpRustIcmpArms4b
import IpRustIcmpArms4c
import IpGood
import IpRustEchoOptions4

/-! # A whole IPv4 datagram through `whole4`

`whole4_at`: `whole4` with the row `release` hands `dispatch4` the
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

/-- `whole4` with the row `release` (`END`, or a held reassembly), on a
well-formed datagram with sound options, with the header length `ihl` and
Total Length `total` `well_formed4` returned: it hands `dispatch4` the
datagram's header, data and the datagram itself (RFC 791 3.1: octets past
Total Length are not part of it), with `mayReport4`, so whatever `dispatch4`
gives for such an input with that row (`arms`, from the start state `m`) is
the whole datagram's result. -/
theorem whole4_at {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (packet : B) (link : types.LinkCast)
    (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (clean : IpSpec.optionsFault4 (octets (bytes packet)) = none)
    (ihl total : Usize) (release : Usize) (hihl : ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4)
    (htotal : total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet)))
    (arms : ∀ (src dst : U32) (proto : U8) (header payload invoking : types.Held B) (rep : Bool),
      Input4 bytes src dst proto header payload invoking →
      ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep false
          release = ok (r, s') ∧
        Dispatched bytes s m (held bytes header) (held bytes payload) false rep
          (held bytes invoking) r s') :
    ∃ r s', receive.Ip.whole4 inst s packet ihl total link release = ok (r, s') ∧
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

/-- The key view is one-to-one on an IPv4 key. -/
theorem key_v4_eq {r : engine.Key} {src dst : U32} {pr : U8} {idn : U16}
    (h : key r = key (.V4 src dst pr idn)) : r = .V4 src dst pr idn := by
  cases r with
  | V4 s' d' p' i' =>
    simp only [key, IpSpec.Key.v4.injEq] at h
    obtain ⟨hs, hd, hp, hi⟩ := h
    rw [a4_inj hs, a4_inj hd, UScalar.eq_of_val_eq hp, UScalar.eq_of_val_eq hi]
  | V6 s' d' i' => simp [key] at h

/-- Erasing a key no reassembly has changes nothing. -/
theorem put_absent (m : IpSpec.Machine) (k : IpSpec.Key) (absent : ∀ e ∈ m.slots, e.1 ≠ k) :
    m.put k none = m := by
  rw [IpSpec.Machine.put_eq]
  have keep : m.slots.filter (fun e => e.1 != k) = m.slots :=
    List.filter_eq_self.mpr fun e he => by simpa using absent e he
  simp [keep]

/-- RFC 791 3.2, `Receive4.whole`: a well-formed, unfragmented datagram for
this host with sound options and no open source route, given what
`dispatch4` gives for a whole datagram's inputs from each start state
`Frees` names (`arms`), is the spec's `LowerStep`: accepted, or congested
when no step fits. With Don't Fragment clear and no dispatch from the
machine fitting, `packet4` releases the reassembly of the same identity
(`Receive4.whole`'s flush, RFC 791 3.2) and tries again from
`m.put (key4 p) none`; with no such reassembly that state is the machine
itself. -/
theorem packet4_whole {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (addressed : IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link))
    (clean : IpSpec.Clean4 (octets (bytes packet)))
    (unfragmented : FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
      FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0)
    (arms : Dispatch4Arms bytes inst s m) :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' := by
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
  obtain ⟨r, s1, run, cfg1, hs1, out⟩ := whole4_at bytes laws s m t link (by rw [htv]; exact ok_)
    (by rw [htv]; exact clean.1) ihl total types.END (by rw [htv]; exact hihl)
    (by rw [htv]; exact htotal)
    (fun a b c d e f g inp => arms types.END m (.inl ⟨rfl, rfl⟩) a b c d e f g false inp)
  simp only [htv] at out
  have mkStep : ∀ m1 mid after,
      (m1 = m ∨ (FictionetSpec.Ip.v4DF (octets (bytes packet)) = false ∧
        m1 = m.put (IpSpec.key4 (octets (bytes packet))) none)) →
      IpSpec.Dispatch4 (conf s.config Q S F H)
        (IpSpec.header4 (octets (bytes packet))) (IpSpec.payload4 (octets (bytes packet))) false
        (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
          (linkCast link))
        (IpSpec.datagram4 (octets (bytes packet))) m1 mid →
      IpSpec.IcmpDrain (conf s.config Q S F H) mid after →
      IpSpec.Transition (conf s.config Q S F H) m
        (.packet4 (octets (bytes packet)) (linkCast link)) after := fun m1 mid after flush d drain =>
    .packet4 m mid after _ _ (.whole m m1 mid _ _ ok_ addressed clean unfragmented flush d) drain
  have front : ∀ y, receive.Ip.packet4 inst s packet link = y ↔ (do
      let (b2, self1) ← receive.Ip.whole4 inst s t ihl total link types.END
      if b2 then ok (true, self1) else
        let i1 ← lift (flags &&& 16384#u16)
        if i1 = 0#u16 then
          let i2 ← Slice.index_usize sl 9#usize
          let i3 ← wire.be16 sl 4#usize
          let found ← reassembly.Ip.slot_of inst self1 (engine.Key.V4 src dst i2 i3)
          if found < S then
            let (_, self2) ← receive.Ip.whole4 inst self1 packet ihl total link found
            ok (true, self2)
          else ok (true, self1)
        else ok (true, self1)) = y := by
    intro y
    unfold receive.Ip.packet4
    by_cases ne20 : ihl.val = 20 <;>
      simp [hsl, hw, hsrc, hdst, ha, hf, ne20, hfr, frnone, ro, notFragN, ht, u_eq, lift]
  cases r with
  | true =>
    simp only [↓reduceIte] at out
    obtain ⟨mid, after, d, drain, fit, rel'⟩ := out
    refine ⟨s1, (front _).mpr (by simp [run]), cfg1, hs1, after,
      .accept (mkStep m mid after (.inl rfl) d drain) fit, rel'⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨same, ⟨mid, after, d, drain⟩, nofit⟩ := out
    subst s1
    -- Any step admitted from `m` is a dispatch from `m`, or with Don't
    -- Fragment clear from `m.put (key4 p) none`.
    have onlyFrom : ∀ after', IpSpec.Transition (conf s.config Q S F H) m
        (.packet4 (octets (bytes packet)) (linkCast link)) after' →
        after'.Fits (conf s.config Q S F H) →
        FictionetSpec.Ip.v4DF (octets (bytes packet)) = false ∧
          ∃ mid', IpSpec.Dispatch4 (conf s.config Q S F H)
            (IpSpec.header4 (octets (bytes packet))) (IpSpec.payload4 (octets (bytes packet)))
            false (IpSpec.mayReport4 (conf s.config Q S F H)
              (IpSpec.datagram4 (octets (bytes packet))) (linkCast link))
            (IpSpec.datagram4 (octets (bytes packet)))
            (m.put (IpSpec.key4 (octets (bytes packet))) none) mid' ∧
          IpSpec.IcmpDrain (conf s.config Q S F H) mid' after' := by
      intro after' tr fit
      cases tr with
      | packet4 mid' _ _ _ receive' drain' =>
        obtain ⟨s1', flush, d'⟩ := receive4_whole_only ok_ addressed clean unfragmented receive'
        rcases flush with rfl | ⟨dff, rfl⟩
        · exact absurd ⟨mid', after', d', drain', fit⟩ nofit
        · exact ⟨dff, mid', d', drain'⟩
      | finishFull4 =>
        exact absurd unfragmented ‹¬ (FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
          FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0)›
    have dfcN : flags.val &&& 16384 = 0 ↔ (flags &&& 16384#u16) = 0#u16 := by
      constructor
      · intro h; exact UScalar.eq_of_val_eq (by simpa [UScalar.val_and] using h)
      · intro h; simpa [UScalar.val_and] using congrArg UScalar.val h
    by_cases dfc : (flags &&& 16384#u16) = 0#u16
    swap
    · refine ⟨s, (front _).mpr (by simp [run, dfc, lift]), rfl, HandlesStep.refl s, m,
        .congested trivial ⟨after, mkStep m mid after (.inl rfl) d drain⟩ ?_, rel⟩
      rintro ⟨after', tr, fit⟩
      exact dfc (dfIff.mpr (onlyFrom after' tr fit).1)
    -- Don't Fragment clear: the key of the datagram's reassembly.
    have dff := dfIff.mp dfc
    have long : 20 ≤ sl.val.length := by
      have := ok_.1; rw [← hv, octets_length] at this; exact this
    obtain ⟨src', dst', hsrc', hdst', es, ed⟩ := addresses4 sl long
    rw [hsrc] at hsrc'
    rw [hdst] at hdst'
    simp only [ok.injEq] at hsrc' hdst'
    subst src' dst'
    rw [hv] at es ed
    obtain ⟨pr, hpr, hprv⟩ := ok_of_spec
      (Slice.index_usize_spec sl 9#usize (by simp [Slice.length]; omega))
    have prv : pr.val = FictionetSpec.Ip.v4Protocol (octets (bytes packet)) := by
      rw [← hv]
      simp [FictionetSpec.Ip.v4Protocol, FictionetSpec.Ip.byteAt, octets,
        List.getElem?_eq_getElem (show 9 < sl.val.length by omega), hprv, octet_toNat]
    obtain ⟨idn, hidn, hidv⟩ := ok_of_spec (be16_val sl 4#usize (by simp))
    have idv : idn.val = FictionetSpec.Ip.v4Identification (octets (bytes packet)) := by
      rw [hidv, ← hv]
      simp [FictionetSpec.Ip.v4Identification, FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat,
        List.range_succ]
    have hk : key (.V4 src dst pr idn) = IpSpec.key4 (octets (bytes packet)) := by
      simp only [key, IpSpec.key4, es, ed, prv, idv]
    obtain ⟨okS, xs, holdS, -, inSlots, -⟩ := rel.slots
    obtain ⟨found, hfound, where_⟩ := slot_of_spec inst s xs okS holdS (.V4 src dst pr idn)
    rcases where_ with ⟨rfl, absent⟩ | ⟨p, hp, hrow, hkey, -⟩
    · -- No reassembly has the datagram's identity: the flush changes nothing.
      have notS : ¬ (types.END : Usize).val < S.val := by
        have := (UScalar.le_equiv _ _).mp (end_ge rel)
        omega
      have putm : m.put (IpSpec.key4 (octets (bytes packet))) none = m := by
        apply put_absent
        intro e he same
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        have hjx : j < xs.length := by rw [inSlots.length_eq]; exact hj
        obtain ⟨fs, -, ⟨-, gs, -, -, -, ej⟩, -⟩ := inSlots.get hjx hj
        simp only [List.get_eq_getElem] at ej
        rw [ej, ← hk] at same
        exact absent _ (List.getElem_mem hjx) (key_v4_eq same)
      refine ⟨s, (front _).mpr (by simp [run, dfc, lift, hpr, hidn, hfound, notS]), rfl,
        HandlesStep.refl s, m, .congested trivial
          ⟨after, mkStep m mid after (.inl rfl) d drain⟩ ?_, rel⟩
      rintro ⟨after', tr, fit⟩
      obtain ⟨-, mid', d', drain'⟩ := onlyFrom after' tr fit
      rw [putm] at d'
      exact nofit ⟨mid', after', d', drain', fit⟩
    · -- The reassembly at position `p` goes, and `dispatch4` runs again.
      have hpm : p < m.slots.length := by rw [← inSlots.length_eq]; exact hp
      obtain ⟨fs, -, ⟨-, gs, -, -, -, ej⟩, -⟩ := inSlots.get hp hpm
      simp only [List.get_eq_getElem] at ej
      have frees : Frees s m found (m.put (IpSpec.key4 (octets (bytes packet))) none) := by
        refine .inr ⟨p, _, hrow, ?_, rfl⟩
        rw [List.getElem?_eq_getElem hpm, ej]
        simp only [Option.map_some]
        rw [← hk, ← hkey]
        rfl
      have lt : found.val < S.val := by
        have rows1 : [s.slot_chain].flatMap (rowsOf s.slots) = rowsOf s.slots s.slot_chain := by
          simp
        have := okS.below found.val (by rw [rows1]; exact List.mem_of_getElem? hrow)
        have := okS.fresh
        omega
      obtain ⟨r2, s2, run2, cfg2, hs2, out2⟩ := whole4_at bytes laws s
        (m.put (IpSpec.key4 (octets (bytes packet))) none) packet link ok_ clean.1 ihl total
        found hihl htotal (fun a b c d e f g inp => arms found _ frees a b c d e f g false inp)
      have runP : receive.Ip.packet4 inst s packet link = ok (true, s2) :=
        (front _).mpr (by simp [run, dfc, lift, hpr, hidn, hfound, lt, run2])
      cases r2 with
      | true =>
        simp only [↓reduceIte] at out2
        obtain ⟨mid2, after2, d2, drain2, fit2, rel2⟩ := out2
        exact ⟨s2, runP, cfg2, hs2, after2,
          .accept (mkStep _ mid2 after2 (.inr ⟨dff, rfl⟩) d2 drain2) fit2, rel2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at out2
        obtain ⟨same2, -, nofit2⟩ := out2
        subst s2
        refine ⟨s, runP, rfl, HandlesStep.refl s, m, .congested trivial
          ⟨after, mkStep m mid after (.inl rfl) d drain⟩ ?_, rel⟩
        rintro ⟨after', tr, fit⟩
        obtain ⟨-, mid', d', drain'⟩ := onlyFrom after' tr fit
        exact nofit2 ⟨mid', after', d', drain', fit⟩

/-- RFC 791 3.2, `Receive4`: every received IPv4 datagram, given what
`dispatch4` gives at every row `Frees` names (`arms`) and the fragment arm
(`frag`, fork C's `fragment4_refines` statement), is the spec's
`LowerStep`: malformed or misaddressed (discarded), bad options (Parameter
Problem, RFC 1122 3.2.2.5), an open source route (Source Route Failed, RFC
1122 3.3.5), a whole datagram (`packet4_whole`, with its retry), or a
fragment (`fragment4`). -/
theorem packet4_refines_of {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (arms : Dispatch4Arms bytes inst s m)
    (frag : ∀ (ihl total : Usize), IpSpec.WellFormed4 (octets (bytes packet)) →
      IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link) →
      IpSpec.Clean4 (octets (bytes packet)) →
      ¬ (FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
        FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0) →
      ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4 →
      total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet)) →
      ∃ s', reassembly.Ip.fragment4 inst s packet ihl total link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s') :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' := by
  by_cases wf : IpSpec.WellFormed4 (octets (bytes packet))
  swap
  · exact ⟨s, packet4_malformed bytes inst draft laws s m rel packet link wf⟩
  by_cases ad : IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link)
  swap
  · exact ⟨s, packet4_misaddressed bytes inst draft laws s m rel packet link wf ad⟩
  cases hk : IpSpec.optionsFault4 (octets (bytes packet)) with
  | some k => exact packet4_badOption bytes laws s m rel packet link wf ad k hk
  | none =>
    cases hro : IpSpec.routeOpen4 (octets (bytes packet)) with
    | true => exact packet4_routeFailed bytes laws s m rel packet link wf ad hk hro
    | false =>
      have clean : IpSpec.Clean4 (octets (bytes packet)) := ⟨hk, hro⟩
      by_cases un : FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
          FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0
      · exact packet4_whole bytes laws s m rel packet link wf ad clean un arms
      -- A fragment: `packet4` hands it to `fragment4`.
      obtain ⟨sl, ihl, total, src, dst, flags, hsl, hv, hw, hihl, htotal, hsrc, hdst, ha, hf⟩ :=
        packet4_front bytes laws s packet link wf ad
      have hfv : flags.val = FictionetSpec.Ip.be16 (octets (bytes packet)) 6 := by
        have w := be16_val sl 6#usize (by simp)
        rw [hf] at w
        simp only [WP.spec_ok] at w
        rw [w, ← hv]
        simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]
      obtain ⟨fragIff, -⟩ := flags4_spec _ flags hfv
      have isFragN : ¬ flags.val &&& 16383 = 0 := by
        intro h
        apply un
        apply fragIff.mp
        exact UScalar.eq_of_val_eq (by simpa [UScalar.val_and] using h)
      have hihl' : ihl.val = FictionetSpec.Ip.v4Ihl (octets sl.val) * 4 := by rw [hv]; exact hihl
      have h20 : 20 ≤ ihl.val := by have := wf.2.2.1; omega
      have hlen : ihl.val ≤ sl.val.length := by
        have := wf.2.2.2.1; have := wf.2.2.2.2.1; rw [hv, ← octets_length]; omega
      obtain ⟨fr, hfr, hfrv⟩ := options_fault4_spec sl ihl hihl' h20 hlen
      rw [hv, hk] at hfrv
      have frnone : fr = none := by cases fr <;> simp_all
      have rop := route_open4_spec sl ihl hihl' h20 hlen (by rw [hv]; exact hk)
      rw [hv, hro] at rop
      obtain ⟨s', run, step⟩ := frag ihl total wf ad clean un hihl htotal
      refine ⟨s', ?_, step⟩
      unfold receive.Ip.packet4
      by_cases ne20 : ihl.val = 20 <;>
        simp [hsl, hw, hsrc, hdst, ha, hf, ne20, hfr, frnone, rop, isFragN, run, u_eq, lift]

/-- What an ICMP arm of `dispatch4` gives, for the ICMP messages `kindOk`
names, at every row `Frees` names: a checked ICMP message (valid for every
specific destination, outside the group Echo case) whose octets `kindOk`
accepts is `Dispatched` from that row's start state. -/
def Icmp4Arm {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (kindOk : List UInt8 → Prop) : Prop :=
  ∀ release m1, Frees s m release m1 →
    ∀ (src dst : U32) (proto : U8) (header payload invoking : types.Held B)
      (rep fragmented : Bool),
    Input4 bytes src dst proto header payload invoking → proto.val = 1 →
    ¬ ((IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) || IpSpec.multicast4 (a4 dst)) = true ∧
      FictionetSpec.Ip.byteAt (held bytes payload) 0 = 8) →
    (∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m1.now spec (held bytes header)) (held bytes payload) fragmented spec)) →
    kindOk (held bytes payload) →
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s'

/-- An IPv4 ICMP message's checks read only its octets: the stamped header
and the specific destination do not enter them. -/
theorem valid_icmp4_any {now now' : Nat} {h payload : List UInt8} {fragmented : Bool}
    {spec spec' : Option (List UInt8)}
    (v : IpSpec.ValidIcmp (IpSpec.control4 (IpSpec.stampHeader4 now spec h) payload fragmented spec)) :
    IpSpec.ValidIcmp (IpSpec.control4 (IpSpec.stampHeader4 now' spec' h) payload fragmented spec') :=
  v

/-- The IPv4 ICMP types that pass the checks (RFC 1122 3.2.2; Source Quench
is discarded, RFC 6633). -/
theorem valid_icmp4_kinds {h payload : List UInt8} {fragmented : Bool} {spec : Option (List UInt8)}
    (v : IpSpec.ValidIcmp (IpSpec.control4 h payload fragmented spec)) :
    FictionetSpec.Ip.byteAt payload 0 = 0 ∨ FictionetSpec.Ip.byteAt payload 0 = 3 ∨
      FictionetSpec.Ip.byteAt payload 0 = 5 ∨ FictionetSpec.Ip.byteAt payload 0 = 8 ∨
      FictionetSpec.Ip.byteAt payload 0 = 11 ∨ FictionetSpec.Ip.byteAt payload 0 = 12 ∨
      FictionetSpec.Ip.byteAt payload 0 = 13 ∨ FictionetSpec.Ip.byteAt payload 0 = 14 ∨
      FictionetSpec.Ip.byteAt payload 0 = 17 ∨ FictionetSpec.Ip.byteAt payload 0 = 18 := by
  obtain ⟨-, -, k⟩ := v
  have hb : (IpSpec.control4 h payload fragmented spec).bytes = payload := rfl
  have hv : (IpSpec.control4 h payload fragmented spec).ipv6 = false := rfl
  simp only [hb, hv, Bool.false_eq_true, ↓reduceIte, IpSpec.icmpError4, Bool.or_eq_true,
    beq_iff_eq] at k
  omega

/-- The Echo Request arm in the `Icmp4Arm` form (`dispatch4_echo4_frees`):
outside the group Echo case an Echo Request is addressed to this host. -/
theorem echo4_arm {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (opts : EchoOptions4Contract) :
    Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 8) := by
  intro release m1 fr src dst proto header payload invoking rep fragmented inp ic ge valid k8
  have notGroup : (IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
      IpSpec.multicast4 (a4 dst)) = false := by
    cases g : (IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) || IpSpec.multicast4 (a4 dst))
    · rfl
    · exact absurd ⟨g, k8⟩ ge
  exact dispatch4_echo4_frees bytes laws s m rel release m1 fr inp fragmented rep ic k8 notGroup
    valid opts

/-- `Dispatch4Arms` from the arms: every whole IPv4 datagram's dispatch, at
every row `Frees` names, is `Dispatched`. IPsec, a known transport (with a
serial left to hand out, owner decision 1), an unknown protocol, the group
Echo, an ICMP message failing its checks, Echo and Timestamp Replies, the
silent ICMP types and the received errors are proved here; the Echo Request
(`echo4`), the Redirect (`redirect4`) and Fragmentation Needed with
discovery on (`tooBig4`) are taken in the `Icmp4Arm` form. -/
theorem dispatch4_arms {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (serial : s.next_serial.val + 1 < 2 ^ 64)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos)
    (echo4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 8))
    (redirect4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 5))
    (tooBig4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 3 ∧
      FictionetSpec.Ip.byteAt p 1 = 4 ∧ (conf s.config Q S F H).discover4 = true)) :
    Dispatch4Arms bytes inst s m := by
  intro release m1 fr src dst proto header payload invoking rep fragmented inp
  by_cases sec : proto.val = 50 ∨ proto.val = 51
  · exact dispatch4_ipsec_frees bytes laws s m rel release m1 fr inp fragmented rep sec
  by_cases ic : proto.val = 1
  · by_cases ge : (IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
        IpSpec.multicast4 (a4 dst)) = true ∧ FictionetSpec.Ip.byteAt (held bytes payload) 0 = 8
    · exact dispatch4_echo_group_frees bytes laws s m rel release m1 fr inp fragmented rep ic
        ge.1 ge.2
    by_cases v : IpSpec.ValidIcmp (IpSpec.control4
        (IpSpec.stampHeader4 m1.now none (held bytes header)) (held bytes payload) fragmented none)
    · have valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
          (IpSpec.stampHeader4 m1.now spec (held bytes header)) (held bytes payload)
          fragmented spec) := fun _ => valid_icmp4_any v
      rcases valid_icmp4_kinds v with k | k | k | k | k | k | k | k | k | k
      · exact dispatch4_user4_frees bytes laws s m rel release m1 fr inp fragmented rep ic
          (.inl k) valid
      · by_cases big : FictionetSpec.Ip.byteAt (held bytes payload) 1 = 4 ∧
            (conf s.config Q S F H).discover4 = true
        · exact tooBig4 release m1 fr src dst proto header payload invoking rep fragmented inp ic
            ge valid ⟨k, big⟩
        · exact dispatch4_error4_frees bytes laws s m rel release m1 fr inp fragmented rep ic
            (.inl ⟨k, big⟩) valid normal
      · exact redirect4 release m1 fr src dst proto header payload invoking rep fragmented inp ic
          ge valid k
      · exact echo4 release m1 fr src dst proto header payload invoking rep fragmented inp ic
          ge valid k
      · exact dispatch4_error4_frees bytes laws s m rel release m1 fr inp fragmented rep ic
          (.inr (.inl k)) valid normal
      · exact dispatch4_error4_frees bytes laws s m rel release m1 fr inp fragmented rep ic
          (.inr (.inr k)) valid normal
      · exact dispatch4_icmp_silent_frees bytes laws s m rel release m1 fr inp fragmented rep ic
          (.inl k) valid
      · exact dispatch4_user4_frees bytes laws s m rel release m1 fr inp fragmented rep ic
          (.inr k) valid
      · exact dispatch4_icmp_silent_frees bytes laws s m rel release m1 fr inp fragmented rep ic
          (.inr (.inl k)) valid
      · exact dispatch4_icmp_silent_frees bytes laws s m rel release m1 fr inp fragmented rep ic
          (.inr (.inr k)) valid
    · exact dispatch4_icmp_bad_frees bytes laws s m rel release m1 fr inp fragmented rep ic ge
        (fun _ h => v (valid_icmp4_any h))
  · have np : proto.val ≠ 1 ∧ proto.val ≠ 50 ∧ proto.val ≠ 51 :=
      ⟨ic, fun h => sec (.inl h), fun h => sec (.inr h)⟩
    cases up : (conf s.config Q S F H).upper4 proto.val
    · exact dispatch4_unknown_frees bytes laws s m rel release m1 fr inp fragmented rep np up
    · exact dispatch4_upper_frees bytes laws s m rel release m1 fr inp fragmented rep np up serial

/-- RFC 791 3.2, `Receive4`, with `dispatch4`'s arms assembled
(`dispatch4_arms`): every received IPv4 datagram is the spec's `LowerStep`,
given the three ICMP arms in the `Icmp4Arm` form (Echo Request, Redirect,
Fragmentation Needed with discovery on), the fragment arm (`frag`, the
`fragment4_refines` statement), a serial left to hand out (owner decision
1) and Path MTU rows keyed as `routeTos` makes them (`normal`). -/
theorem packet4_refines_of_arms {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (serial : s.next_serial.val + 1 < 2 ^ 64)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos)
    (echo4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 8))
    (redirect4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 5))
    (tooBig4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 3 ∧
      FictionetSpec.Ip.byteAt p 1 = 4 ∧ (conf s.config Q S F H).discover4 = true))
    (frag : ∀ (ihl total : Usize), IpSpec.WellFormed4 (octets (bytes packet)) →
      IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link) →
      IpSpec.Clean4 (octets (bytes packet)) →
      ¬ (FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
        FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0) →
      ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4 →
      total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet)) →
      ∃ s', reassembly.Ip.fragment4 inst s packet ihl total link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s') :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' :=
  packet4_refines_of bytes laws s m rel packet link
    (dispatch4_arms bytes laws s m rel serial normal echo4 redirect4 tooBig4) frag

/-- The Redirect arm in the `Icmp4Arm` form (I4's `dispatch4_redirect4` at
the row `Frees` names). -/
theorem redirect4_arm {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 5) := by
  intro release m1 fr src dst proto header payload invoking rep fragmented inp ic _ valid k5
  exact dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact dispatch4_redirect4 bytes laws _ m1 rel1 inp fragmented rep ic k5 valid

/-- RFC 791 3.2, `Receive4`, on a reachable machine (`Kept`, whose
`pathNormal` the received errors use): every received IPv4 datagram is the
spec's `LowerStep`, given a serial left to hand out (owner decision 1, I0
02:54), the `echo_options4` contract, the Fragmentation Needed arm and the
fragment arm. -/
theorem packet4_refines_of_kept {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (packet : B)
    (link : types.LinkCast) (serial : s.next_serial.val + 1 < 2 ^ 64)
    (opts : EchoOptions4Contract)
    (tooBig4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 3 ∧
      FictionetSpec.Ip.byteAt p 1 = 4 ∧ (conf s.config Q S F H).discover4 = true))
    (frag : ∀ (ihl total : Usize), IpSpec.WellFormed4 (octets (bytes packet)) →
      IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link) →
      IpSpec.Clean4 (octets (bytes packet)) →
      ¬ (FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
        FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0) →
      ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4 →
      total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet)) →
      ∃ s', reassembly.Ip.fragment4 inst s packet ihl total link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s') :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' :=
  packet4_refines_of_arms bytes laws s m rel packet link serial kept.pathNormal
    (echo4_arm bytes laws s m rel opts) (redirect4_arm bytes laws s m rel) tooBig4 frag

/-- The `echo_options4` contract, discharged (`echo_options4_spec`). -/
theorem echo_options4_contract : EchoOptions4Contract :=
  fun h sender me s c header now hdr src stamped long exact clean =>
    echo_options4_spec h sender me s c header now hdr src stamped long exact clean

/-- The Echo Request arm with its contract discharged. -/
theorem echo4_arm_proved {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 8) :=
  echo4_arm bytes laws s m rel echo_options4_contract

/-- `packet4_refines_of_kept` with the Echo Request arm proved: what is left
open is the Fragmentation Needed arm (`tooBig4`, I4) and the fragment arm
(`frag`, I5 and I6). -/
theorem packet4_refines_of_open {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (packet : B)
    (link : types.LinkCast) (serial : s.next_serial.val + 1 < 2 ^ 64)
    (tooBig4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 3 ∧
      FictionetSpec.Ip.byteAt p 1 = 4 ∧ (conf s.config Q S F H).discover4 = true))
    (frag : ∀ (ihl total : Usize), IpSpec.WellFormed4 (octets (bytes packet)) →
      IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link) →
      IpSpec.Clean4 (octets (bytes packet)) →
      ¬ (FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
        FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0) →
      ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4 →
      total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet)) →
      ∃ s', reassembly.Ip.fragment4 inst s packet ihl total link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s') :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' :=
  packet4_refines_of_kept bytes laws s m rel kept packet link serial echo_options4_contract
    tooBig4 frag

end Whole

end IpRust

#print axioms IpRust.held_range
#print axioms IpRust.whole_input4
#print axioms IpRust.whole4_at
#print axioms IpRust.receive4_whole_only
#print axioms IpRust.flags4_spec
#print axioms IpRust.key_v4_eq
#print axioms IpRust.put_absent
#print axioms IpRust.packet4_whole
#print axioms IpRust.packet4_refines_of
#print axioms IpRust.valid_icmp4_any
#print axioms IpRust.valid_icmp4_kinds
#print axioms IpRust.dispatch4_arms
#print axioms IpRust.packet4_refines_of_arms
#print axioms IpRust.echo4_arm
#print axioms IpRust.redirect4_arm
#print axioms IpRust.packet4_refines_of_kept
#print axioms IpRust.echo_options4_contract
#print axioms IpRust.echo4_arm_proved
#print axioms IpRust.packet4_refines_of_open
