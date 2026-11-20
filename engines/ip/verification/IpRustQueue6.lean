import IpRustDispatch6

/-! # The rest of `queue6`, once its tests pass

A fragment that is queueable (RFC 8200 4.5), fits EMTU_R, has a slot, is not
of an abandoned packet, meets no held fragment, agrees with the known end
and mixes no CE with Not-ECT (RFC 3168 5.3) goes on to `queue6`'s last
part: it builds the offset-zero record (for offset 0: the headers before the
Fragment header, the octet that named it, the packet for quoting, and
whether an error may be reported, `IpSpec.zero6of`), the end, and the new
fragment row, and either finishes the packet (`finish6`) or keeps the
fragment (`keep6`).

* `newZero6`, `newPiece6`: the record and the row `queue6` builds.
* `queue6Rest`: that last part.
* `queue6_rest`: `queue6` is `queue6Rest`.
* `newPiece6_view`, `newZero6_view`: the row is the spec's `piece6`, the
  record its `zero6of`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Queue6

variable {B : Type} (bytes : B → List U8)

/-- The offset-zero record `queue6` builds from a clone `t` of the packet:
the headers before the Fragment header at `fp`, the octet at `field` that
named it, its Next Header `nh`, the packet up to `limit` for quoting, and
whether an error about it may be reported. -/
def newZero6 (t : B) (fp limit : Usize) (field : U32) (nh : U8) (reportable linkGroup : Bool) :
    engine.Zero B :=
  { header := { buf := t, span := { start := 0#usize, «end» := fp } },
    next_header_field := field, next_header := nh,
    invoking := { buf := t, span := { start := 0#usize, «end» := limit } },
    reportable := reportable, link_group := linkGroup }

/-- The row `queue6` adds for the fragment: its start, M flag, codepoint,
arrival count and data (after the Fragment header, up to `limit`). -/
def newPiece6 (packet : B) (eight limit : Usize) (start : U32) (more : Bool) (code : U8)
    (arrival : U32) : engine.Fragment B :=
  { start := start, more := more, ecn := code, arrival := arrival,
    data := { buf := packet, span := { start := eight, «end» := limit } } }

/-- What `queue6` does after its tests: with a known end `n` that the data
reaches and an offset-zero record, `finish6` with the combined codepoint;
otherwise `keep6`, and the walk ends. -/
def queue6Rest {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (found : Usize) (k : engine.Key) (piece : engine.Fragment B)
    (zero : Option (engine.Zero B)) (last : Option U32) (hasZero : Bool)
    (sc : reassembly.Scan) (released : receive6.Released S) :
    Result (receive6.Next6 B S × engine.Ip B Q S F H) :=
  match last with
  | none => do
    let s1 ← reassembly6.Ip.keep6 inst s found k piece zero none sc.after released
    ok (receive6.Next6.Done, s1)
  | some n =>
    if n.val ≤ sc.reach.val ∧ hasZero = true then
      do
        let ecn ← if sc.seen &&& 8#u8 != 0#u8 then ok 3#u8 else ok piece.ecn
        reassembly6.Ip.finish6 inst s found piece zero n ecn released
    else do
      let s1 ← reassembly6.Ip.keep6 inst s found k piece zero (some n) sc.after released
      ok (receive6.Next6.Done, s1)

/-- `queue6` on a fragment that passes its tests is `queue6Rest`: the
offset-zero record is `newZero6` of a clone for offset 0 and none otherwise,
the end is the held one or, for a last fragment, its own, and the row is
`newPiece6`. Everything `queue6_setup` reads is returned with it. -/
theorem queue6_rest {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (room : IpSpec.Available (conf s.config Q S F H) m1
      (IpSpec.key6 (octets (bytes packet)) fp.val))
    (clean : ∀ r, m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r →
      r.abandoned = false ∧
      (∀ old ∈ r.fragments,
        ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    (unmixed : ¬ (0 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
          [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map IpSpec.Fragment.ecn ∧
        3 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
          [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map
            IpSpec.Fragment.ecn)) :
    ∃ (sl : Slice U8) (a b : U128) (i : U32) (found : Usize) (hd : reassembly.Hold)
      (fs : List (engine.Fragment B)) (start : U32) (eight : Usize) (finish : U32)
      (word : U16) (i13 : U8) (sc : reassembly.Scan) (t : B) (nh : U8),
      sl.val = bytes packet ∧ bytes t = bytes packet ∧
      nh.val = IpSpec.fragNext (octets (bytes packet)) fp.val ∧
      eight.val = fp.val + 8 ∧
      key (.V6 a b i) = IpSpec.key6 (octets (bytes packet)) fp.val ∧
      reassembly6.Ip.live_slot inst s (.V6 a b i) released = ok found ∧
      reassembly.Ip.hold inst s found = ok hd ∧
      reassembly.scan inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain
        (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8) = ok sc ∧
      start.val = (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).start ∧
      finish.val = (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish ∧
      decide (word &&& 1#u16 = 1#u16) =
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).more ∧
      (i13 &&& 3#u8).val % 4 = (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).ecn ∧
      ChainHolds s.fragments hd.chain fs ∧
      (fs.map (fragment bytes)).Perm
        (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val)) ∧
      hd.last.map (·.val) = (m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val)).bind (·.last) ∧
      hd.has_zero =
        ((m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val)).bind (·.zero)).isSome ∧
      (S.val ≤ found.val ↔ m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = none) ∧
      (∀ n, n ≤ sc.reach.val ↔ ∀ pos, pos < n →
        ∃ f ∈ heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
          [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val],
          f.start ≤ pos ∧ pos < f.finish) ∧
      ((sc.seen &&& 8#u8) ≠ 0#u8 ↔
        3 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
          [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map
            IpSpec.Fragment.ecn) ∧
      reassembly6.Ip.queue6 inst s packet at_ fp field released =
        queue6Rest inst s found (.V6 a b i)
          (newPiece6 packet eight at_.limit start (decide (word &&& 1#u16 = 1#u16))
            (i13 &&& 3#u8) (UScalar.cast .U32 hd.chain.len))
          (if start = 0#u32 then
            some (newZero6 t fp at_.limit (UScalar.cast .U32 field) nh
              (IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
                at_.group false) at_.group)
          else none)
          (if decide (word &&& 1#u16 = 1#u16) then hd.last else some finish)
          (decide (start = 0#u32) || hd.has_zero) sc released := by
  obtain ⟨room', inside, small, f40⟩ := call.sizes
  obtain ⟨sl, a, b, four, i, found, hd, fs, two, word, i7, start, eight, length, finish, data, c,
    i12, i13, sc, b1, hsl, hv, ha, hb, hfour, hi, hk, hfound, hhold, habd, htwo, hword, hi7,
    hstart, height, hlength, hfinish, hdata, hc, hi12, hi13, hscan, hb1, startV, finishV, moreV,
    holdF, perm, lastV, zeroV, foundV, dupV, ovlV, clrV, b1V, reachV, seenV, ceV⟩ :=
    queue6_setup bytes laws call kept.ecn kept.fragmentEnd
  have eightv : eight.val = fp.val + 8 := by
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := fp) (y := 8#usize) (by scalar_tac))
    rw [height] at he
    simp only [ok.injEq] at he
    subst he
    simpa using hev
  -- The ECN code of the new fragment, as `queue6` reads it.
  have codeV : (i13 &&& 3#u8).val % 4 =
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).ecn := by
    obtain ⟨i12', hi12', hi12v⟩ := ok_of_spec
      (Slice.index_usize_spec sl 1#usize (by simp [Slice.length]; rw [hv]; omega))
    rw [hi12] at hi12'
    simp only [ok.injEq] at hi12'
    subst hi12'
    obtain ⟨i13', hi13', hi13v⟩ := ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := i12) (y := 4#i32) (by decide) (by decide))
    rw [hi13] at hi13'
    simp only [ok.injEq] at hi13'
    subst hi13'
    have i13v : i13.val = i12.val / 16 := by rw [hi13v.1, Nat.shiftRight_eq_div_pow]; rfl
    have b1v : i12.val = byteAt (octets (bytes packet)) 1 := by
      rw [← hv]
      simp [FictionetSpec.Ip.byteAt, octets,
        List.getElem?_eq_getElem (show 1 < sl.val.length by rw [hv]; omega), hi12v, octet_toNat]
    rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [IpSpec.piece6, Nat.mod_mod, i13v, b1v]
  -- The tests pass.
  have notDup : c ≠ .Duplicate := by
    intro e
    obtain ⟨f, hf, same⟩ := dupV e
    cases look : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) with
    | none => simp [heldFrags6, look] at hf
    | some r =>
      simp only [heldFrags6, look, Option.map_some, Option.getD_some] at hf
      exact ((clean r look).2.1 f hf).2 same
  have notOvl : c ≠ .Overlap := by
    intro e
    obtain ⟨f, hf, o⟩ := ovlV e
    cases look : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) with
    | none => simp [heldFrags6, look] at hf
    | some r =>
      simp only [heldFrags6, look, Option.map_some, Option.getD_some] at hf
      exact ((clean r look).2.1 f hf).1 o
  have cc : c = .Clear := by
    cases c with
    | Clear => rfl
    | Duplicate => exact absurd rfl notDup
    | Overlap => exact absurd rfl notOvl
  subst cc
  have bt : b1 = true := by
    apply b1V.mpr
    cases look : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) with
    | none =>
      simp only [heldFrags6, look, Option.map_none, Option.getD_none, Option.bind_none]
      unfold IpSpec.EndFits; simp
    | some r =>
      simp only [heldFrags6, look, Option.map_some, Option.getD_some, Option.bind_some]
      exact (clean r look).2.2
  subst bt
  have notMixed : ¬ sc.seen &&& 9#u8 = 9#u8 := fun h => unmixed (seenV.mp h)
  have notAbd : (((m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val)).map
      (·.abandoned)).getD false) = false := by
    cases look : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) with
    | none => rfl
    | some r => simp only [Option.map_some, Option.getD_some]; exact (clean r look).1
  rw [notAbd] at habd
  -- A slot for a new packet.
  obtain ⟨ks, -, -, lenEq⟩ := Released6.keys bytes call.rel call.released
  have chainLen : s.slot_chain.len.val = m.slots.length := by
    obtain ⟨-, xs, holdS, -, inSlots, -⟩ := call.rel.slots
    rw [holdS.length, inSlots.length_eq]
  obtain ⟨lim, hlim, hlimv⟩ := slot_limit_spec inst s
  obtain ⟨held, hheld, hheldv⟩ := ok_of_spec (Usize.sub_spec (x := s.slot_chain.len)
    (y := released.count) (by omega))
  have notFull : found ≥ S → ¬ held ≥ lim := by
    intro big full
    have absent := foundV.mp ((UScalar.le_equiv _ _).mp big)
    have h1 := (UScalar.le_equiv _ _).mp full
    rw [hlimv, hheldv.1] at h1
    rcases room with present | free
    · exact present absent
    · omega
  -- The offset-zero record's parts.
  obtain ⟨L, hL, hLv⟩ := error_limit6_spec sl at_.limit
  have long : 40 ≤ sl.val.length := by rw [hv]; omega
  have mr := may_report6_spec inst s sl at_.limit L at_.group false long hLv
  rw [hv] at mr
  obtain ⟨t, ht, htv⟩ := laws.clone packet
  obtain ⟨nh, hnh, hnhv⟩ := byte_at_spec sl fp
  rw [hv] at hnhv
  have c64 : ∀ x : U32, (UScalar.cast .U64 x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]; have := x.hBounds; simp at this ⊢; omega
  refine ⟨sl, a, b, i, found, hd, fs, start, eight, finish, word, i13, sc, t, nh, hv, htv,
    by rw [hnhv]; rfl, eightv, hk, hfound, hhold, hscan, startV, finishV, moreV, codeV, holdF,
    perm, lastV, zeroV, foundV, reachV, ceV, ?_⟩
  unfold reassembly6.Ip.queue6
  by_cases big : found ≥ S
  · have nf := notFull big
    simp only [hsl, bind_ok, ha, hb, hfour, hi, hfound, big, ↓reduceIte, hheld, hlim, nf, habd,
      Bool.false_eq_true, htwo, hword, lift, hi7, hstart, height, hlength, hfinish, hhold, hdata,
      hc, hi12, hi13, hscan, hb1, notMixed, hL, mr, ht, hnh]
    by_cases z0 : start = 0#u32 <;>
      by_cases hm : word &&& 1#u16 = 1#u16 <;> cases hl : hd.last <;>
      simp [z0, hm, hl, queue6Rest, newPiece6, newZero6, c64, UScalar.le_equiv]
  · simp only [hsl, bind_ok, ha, hb, hfour, hi, hfound, big, ↓reduceIte, habd,
      Bool.false_eq_true, htwo, hword, lift, hi7, hstart, height, hlength, hfinish, hhold, hdata,
      hc, hi12, hi13, hscan, hb1, notMixed, hL, mr, ht, hnh]
    by_cases z0 : start = 0#u32 <;>
      by_cases hm : word &&& 1#u16 = 1#u16 <;> cases hl : hd.last <;>
      simp [z0, hm, hl, queue6Rest, newPiece6, newZero6, c64, UScalar.le_equiv]

/-- The row `queue6` adds is the spec's `piece6`. -/
theorem newPiece6_view (packet : B) (eight limit : Usize) (fp : Nat) (start : U32) (code : U8)
    (arrival : U32) (eightv : eight.val = fp + 8)
    (startV : start.val = (IpSpec.piece6 (octets (bytes packet)) limit.val fp).start)
    (codeV : code.val % 4 = (IpSpec.piece6 (octets (bytes packet)) limit.val fp).ecn)
    (code4 : code.val < 4) :
    fragment bytes (newPiece6 packet eight limit start
        (IpSpec.piece6 (octets (bytes packet)) limit.val fp).more code arrival) =
      IpSpec.piece6 (octets (bytes packet)) limit.val fp := by
  rw [Nat.mod_eq_of_lt code4] at codeV
  simp only [fragment, newPiece6, held_range, startV, codeV, eightv]
  simp only [IpSpec.piece6, FictionetSpec.Ip.slice]

/-- The offset-zero record `queue6` builds is the spec's (`zero6of`). -/
theorem newZero6_view {Q S F H : Usize} (s : engine.Ip B Q S F H) (packet t : B)
    (htv : bytes t = bytes packet) (fp limit field : Usize) (nh : U8) (at_group : Bool)
    (nhv : nh.val = IpSpec.fragNext (octets (bytes packet)) fp.val)
    (before : field.val < fp.val) (small : fp.val < 2 ^ 32) :
    zero bytes (newZero6 t fp limit (UScalar.cast .U32 field) nh
        (IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet)) limit.val
          at_group false) at_group) =
      IpSpec.zero6of (conf s.config Q S F H) (octets (bytes packet)) limit.val fp.val field.val
        at_group := by
  have fv : (UScalar.cast .U32 field).val = field.val := by
    rw [UScalar.cast_val_eq]; simp; omega
  have ov : octet nh = UInt8.ofNat (IpSpec.fragNext (octets (bytes packet)) fp.val) := by
    rw [← nhv]
    apply UInt8.toNat_inj.mp
    rw [octet_toNat]
    have := nh.hBounds
    simp at this ⊢
  simp only [zero, newZero6, held_range, htv, IpSpec.zero6of, fv, ov, nhv,
    show (0#usize).val = 0 from rfl, Nat.sub_zero, List.drop_zero]

end Queue6

end IpRust

#print axioms IpRust.queue6_rest
#print axioms IpRust.newPiece6_view
#print axioms IpRust.newZero6_view
