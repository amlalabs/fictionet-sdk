import IpRustPacket6
import IpRustFinish4
import IpRustFrame6

/-! # A fragment that completes its IPv6 packet: the walk goes on (RFC 8200 4.5)

`reassembly6::Ip::finish6` on a fragment that completes its packet within
65,535 octets of Payload Length and EMTU_R: the packet is rebuilt from the
offset-zero headers (`first6`) and the data of every fragment (`gather`,
then the new one), and the walk goes on in it, with the reassembly's row
released (`Receive6.finish`).

* `rebuilt_payload6`: the Payload Length of the rebuilt packet.
* `reassembles_unique`, `ecn_unique`: with no two fragments overlapping
  (`Kept.apart6`), the rebuilt data is unique, and so is the codepoint the
  engine's rule (`LastEcn`) picks.
* `receive6_finish_cases`: at such a fragment, every spec result is
  `Receive6.finish`'s.
* `finish6_run`: what `finish6` builds.
* `fragment6_open`: `Fragment6Open`, proved.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Rebuilt

/-- RFC 8200 4.5: "The Payload Length of the reassembled packet is computed
from the length of the Per-Fragment headers and the length and offset of the
last fragment": the offset-zero headers after the fixed header, then the
data. -/
theorem rebuilt_payload6 (z : IpSpec.Zero) (out : List UInt8) (code : Nat)
    (long : 40 ≤ z.header.length) (small : z.header.length - 40 + out.length ≤ 65535) :
    IpSpec.payloadLength6 (IpSpec.rebuildEcn6 z out code) = z.header.length - 40 + out.length := by
  have length := IpSpec.Reassembly6.rebuildEcn6_length z out code
  have base : FictionetSpec.Ip.v6PayloadLength (IpSpec.rebuildEcn6 z out code) =
      z.header.length - 40 + out.length := by
    rw [IpSpec.Reassembly6.rebuild_split z out code long]
    simp only [FictionetSpec.Ip.v6PayloadLength, IpSpec.Interface.be16_eq]
    rw [IpSpec.Reassembly6.byteAt_append _ _ 4 (by simp only [List.length_set]; omega),
      IpSpec.Reassembly6.byteAt_append _ _ 5 (by simp only [List.length_set]; omega),
      IpSpec.Reassembly6.byteAt_set_ne _ 1 4 _ (by omega),
      IpSpec.Reassembly6.byteAt_set_ne _ 1 5 _ (by omega),
      IpSpec.Reassembly6.byteAt_set_ne _ 5 4 _ (by omega),
      IpSpec.Reassembly6.byteAt_set_self _ 4 _ (by omega),
      IpSpec.Reassembly6.byteAt_set_self _ 5 _ (by simp only [List.length_set]; omega)]
    simp only [UInt8.toNat_ofNat']
    omega
  unfold IpSpec.payloadLength6 FictionetSpec.Ip.v6PacketPayloadLength
  by_cases empty : FictionetSpec.Ip.v6PayloadLength (IpSpec.rebuildEcn6 z out code) = 0
  · have qlength : (IpSpec.rebuildEcn6 z out code).length = 40 := by omega
    have missing : FictionetSpec.Ip.v6JumboField (IpSpec.rebuildEcn6 z out code) = none := by
      unfold FictionetSpec.Ip.v6JumboField
      rw [ite_eq_right (by rw [qlength]; omega)]
    rw [ite_eq_left empty, missing]
    simp only [Option.map_none, Option.getD_none]
    omega
  · rw [ite_eq_right empty, base]

/-- RFC 5722 4: no two fragments overlap, so every octet of a reassembly
comes from the one fragment that holds it, and the data is unique. -/
theorem reassembles_unique {frags : List IpSpec.Fragment} {n : Nat} {a b : List UInt8}
    (apart : frags.Pairwise (fun x y => ¬ IpSpec.Overlap x y))
    (ha : IpSpec.Reassembles frags n a) (hb : IpSpec.Reassembles frags n b) : a = b := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have ia : i < a.length := by rw [ha.1]; exact hi
    have ib : i < b.length := by rw [hb.1]; exact hi
    obtain ⟨f, hf, fx⟩ := ha.2 i (a[i]'ia) (List.getElem?_eq_getElem ia)
    obtain ⟨g, hg, gy⟩ := hb.2 i (b[i]'ib) (List.getElem?_eq_getElem ib)
    rw [List.getElem?_eq_getElem ia, List.getElem?_eq_getElem ib]
    by_cases fg : f = g
    · subst fg
      rw [fx] at gy
      exact gy
    · exfalso
      obtain ⟨fs, ff, -⟩ := IpSpec.Reassembly6.byteAt_some fx
      obtain ⟨gs, gf, -⟩ := IpSpec.Reassembly6.byteAt_some gy
      exact IpSpec.Reassembly6.apart_mem apart hf hg fg
        ⟨by omega, by omega, by omega, by omega⟩
  · rw [List.getElem?_eq_none (by rw [ha.1]; omega), List.getElem?_eq_none (by rw [hb.1]; omega)]

/-- RFC 3168 5.3 and the engine's rule for the mixes it leaves open
(`LastEcn`): with the last fragment's codepoint two bits, one codepoint
meets both. -/
theorem ecn_unique {frags : List IpSpec.Fragment} {c c' : Nat} {g : IpSpec.Fragment}
    (last : frags.getLast? = some g) (two : g.ecn < 4)
    (ha : IpSpec.ReassemblyEcn frags c) (la : IpSpec.LastEcn frags c)
    (hb : IpSpec.ReassemblyEcn frags c') (lb : IpSpec.LastEcn frags c') : c = c' := by
  by_cases three : 3 ∈ frags.map IpSpec.Fragment.ecn
  · rw [(ha.2.1 three).2, (hb.2.1 three).2]
  · rw [← la three g last two, lb three g last two]

end Rebuilt

section Cases

/-- RFC 8200 4.5 (`Receive6.finish`): at a Fragment header whose fragment is
queueable, fits EMTU_R, has room, meets no held fragment, agrees with the
known end, mixes no CE with Not-ECT, completes its packet, and leaves it
within 65,535 octets of Payload Length and EMTU_R, every spec result is the
result of going on in a rebuilt packet. -/
theorem receive6_finish_cases {cfg : IpSpec.Config} {s mid : IpSpec.Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool} {fp f : Nat}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented mid)
    (walked : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (queueable : IpSpec.Queueable cfg p limit fp) (fits : IpSpec.Fits6 cfg p limit fp)
    (room : IpSpec.Available cfg s (IpSpec.key6 p fp))
    (clean : ∀ r, s.lookup (IpSpec.key6 p fp) = some r → r.abandoned = false ∧
      (∀ old ∈ r.fragments, ¬ IpSpec.Overlap old (IpSpec.piece6 p limit fp) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 p limit fp)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp))
    (compatible : ∃ code, IpSpec.ReassemblyEcn
      (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
        (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))).fragments code)
    (complete : ∃ n z, IpSpec.Finished
      (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
        (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))) n z)
    (sized : ∀ n z, IpSpec.Finished
      (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
        (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))) n z →
      z.header.length - 40 + n ≤ 65535 ∧ z.header.length + n ≤ cfg.emtu6) :
    ∃ n z out code,
      IpSpec.Finished
        (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
          (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))) n z ∧
      IpSpec.Reassembles
        (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
          (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))).fragments n out ∧
      IpSpec.ReassemblyEcn
        (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
          (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))).fragments code ∧
      IpSpec.LastEcn
        (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
          (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))).fragments code ∧
      IpSpec.Receive6 cfg (s.put (IpSpec.key6 p fp) none) (IpSpec.rebuildEcn6 z out code)
        (z.header.length + n) z.nextHeader z.header.length z.nextHeaderField false z.linkGroup
        true mid := by
  obtain ⟨aligned, short, headers, notWhole⟩ := queueable
  cases h
  case upper w _ => rw [walked] at w; cases w
  case noNext w => rw [walked] at w; cases w
  case discard w => rw [walked] at w; rcases w with w | w <;> cases w
  case problem w => rw [walked] at w; cases w
  all_goals
    obtain ⟨rfl, rfl⟩ := walk_fragment_eq (b := walked)
      ‹IpSpec.walkFrom cfg p limit nh position field first = .fragment _ _›
  case unaligned => exact absurd aligned ‹¬ IpSpec.Aligned _›
  case tooLong => have := ‹65535 < _›; omega
  case headless =>
    have missing := ‹IpSpec.headersIncluded cfg p limit _ = false›
    rw [headers ‹IpSpec.fragOffset p _ = 0›] at missing; cases missing
  case atomic => exact absurd ‹IpSpec.fragOffset p _ = 0 ∧ IpSpec.fragMore p _ = false› notWhole
  case oversizeDrop => exact absurd fits ‹¬ IpSpec.Fits6 cfg p limit _›
  case oversizeRemove => exact absurd fits ‹¬ IpSpec.Fits6 cfg p limit _›
  case full =>
    have occupied := ‹cfg.slots ≤ s.slots.length›
    rcases room with present | free
    · exact absurd ‹s.lookup _ = none› present
    · omega
  case abandoned =>
    obtain ⟨r, found, gone⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧ r.abandoned = true :=
      ⟨_, ‹_›, ‹_›⟩
    rw [(clean r found).1] at gone; cases gone
  case overlap =>
    obtain ⟨r, found, old, ho, o⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ∃ old ∈ r.fragments, IpSpec.Overlap old (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd o ((clean r found).2.1 old ho).1
  case duplicate =>
    obtain ⟨r, found, old, ho, sm⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ∃ old ∈ r.fragments, IpSpec.SameFragment old (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd sm ((clean r found).2.1 old ho).2
  case inconsistentDrop =>
    obtain ⟨r, found, bad⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ¬ IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd (clean r found).2.2 bad
  case inconsistentRemove =>
    obtain ⟨r, found, bad⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ¬ IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd (clean r found).2.2 bad
  case keep =>
    exfalso
    obtain ⟨n, z, d⟩ := complete
    exact ‹∀ n z, ¬ IpSpec.Finished _ n z› n z d
  case ecnConflict =>
    obtain ⟨code, okc⟩ := compatible
    exact absurd okc (‹∀ code, ¬ IpSpec.ReassemblyEcn _ code› code)
  case finish => exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
  case finishTooLong =>
    exfalso
    have fit := sized _ _ ‹IpSpec.Finished _ _ _›
    have long := ‹65535 < _ ∨ _›
    omega

end Cases

section Run

variable {B : Type} (bytes : B → List U8)

/-- A one-octet write inside the first part of a draft. -/
theorem write_one (P R : List U8) (f : Nat) (v : U8) (hf : f < P.length) :
    (P ++ R).take f ++ [v] ++ (P ++ R).drop (f + [v].length) = P.set f v ++ R := by
  have e := write_inside [] P R f v hf
  simpa using e

/-- A two-octet write inside the first part of a draft. -/
theorem write_two (P R : List U8) (f : Nat) (a b : U8) (hf : f + 1 < P.length) :
    (P ++ R).take f ++ [a, b] ++ (P ++ R).drop (f + [a, b].length) =
      (P.set f a).set (f + 1) b ++ R := by
  have e := writeAt_get (P ++ R) f [a, b]
    (by simp only [List.length_cons, List.length_nil, List.length_append]; omega)
  apply List.ext_getElem?
  intro i
  have w := e i
  unfold writeAt at w
  rw [w]
  rcases Nat.lt_or_ge i P.length with hi | hi
  · rw [List.getElem?_append_left (l₁ := (P.set f a).set (f + 1) b) (l₂ := R)
      (by simp only [List.length_set]; exact hi)]
    by_cases h1 : i = f + 1
    · subst h1
      rw [List.getElem?_set_self (by simp only [List.length_set]; exact hi)]
      simp
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h0 : i = f
      · subst h0
        rw [List.getElem?_set_self hi]
        simp
      · rw [List.getElem?_set_ne (Ne.symm h0),
          ite_eq_right (by simp only [List.length_cons, List.length_nil]; omega),
          List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (l₁ := (P.set f a).set (f + 1) b) (l₂ := R)
      (by simp only [List.length_set]; omega),
      ite_eq_right (by simp only [List.length_cons, List.length_nil]; omega),
      List.getElem?_append_right hi]
    simp only [List.length_set]

theorem octet_ofNat (x : U8) (v : Nat) (h : x.val = v % 256) : octet x = UInt8.ofNat v := by
  apply UInt8.toNat_inj.mp
  simp only [octet_toNat, UInt8.toNat_ofNat']
  omega

/-- The second octet `finish6` writes: the Traffic Class's high bits and
the Flow Label's kept, the codepoint between them. -/
theorem ecn_byte (x c i7 : U8) (hc : c.val < 4) (hi7 : i7.val = c.val * 16) :
    (((x &&& 192#u8) ||| i7) ||| (x &&& 15#u8)).val = x.val / 64 * 64 + c.val * 16 + x.val % 16 := by
  have hx : x.val < 256 := by scalar_tac
  have all : ∀ a, a < 256 → ∀ b, b < 4 →
      ((a &&& 192) ||| b * 16) ||| (a &&& 15) = a / 64 * 64 + b * 16 + a % 16 := by
    decide +kernel
  rw [UScalar.val_or, UScalar.val_or, UScalar.val_and, UScalar.val_and, hi7]
  exact all x.val hx c.val hc

/-- The codepoint moved to the middle of the octet. -/
theorem ecn_shift (ecn : U8) (h : ecn.val < 4) :
    ∃ i7, ecn <<< 4#i32 = ok i7 ∧ i7.val = ecn.val * 16 := by
  obtain ⟨i7, hi7, i7v, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec ecn (4#i32) U8.size
    (by decide) (by decide) (by simp [U8.size, U8.numBits]))
  refine ⟨i7, hi7, ?_⟩
  rw [i7v, show (4#i32).toNat = 4 from rfl, Nat.shiftLeft_eq, show U8.size = 2 ^ 8 by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

theorem take_set_succ {α : Type} (l : List α) (c : Nat) (x : α) (h : c < l.length) :
    (l.set c x).take (c + 1) = l.take c ++ [x] := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take]
  rcases Nat.lt_trichotomy k c with lt | rfl | gt
  · rw [ite_eq_left (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take,
      ite_eq_left lt]
  · rw [ite_eq_left (by omega), List.getElem?_set_self h]
    rw [List.getElem?_append_right (by simp only [List.length_take]; omega)]
    simp [Nat.min_eq_left (Nat.le_of_lt h)]
  · rw [ite_eq_right (by omega), List.getElem?_eq_none
      (by simp only [List.length_append, List.length_take, List.length_singleton]; omega)]

/-- `with` adds a row below `S` while fewer than `S` are recorded. -/
theorem with_spec {S : Usize} (released : receive6.Released S) (row : Usize) :
    ∃ r', receive6.Released.with released row = ok r' ∧
      (row.val < S.val → released.count.val < S.val →
        r'.count.val = released.count.val + 1 ∧
        releasedRows r' = releasedRows released ++ [row]) := by
  unfold receive6.Released.with
  by_cases big : row ≥ S
  · refine ⟨released, by simp [big], fun lt _ => ?_⟩
    have := (UScalar.le_equiv _ _).mp big
    omega
  · by_cases full : released.count ≥ S
    · refine ⟨released, by simp [big, full], fun _ lt => ?_⟩
      have := (UScalar.le_equiv _ _).mp full
      omega
    · have cS : released.count.val < S.val := by
        have : ¬ S.val ≤ released.count.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
        omega
      obtain ⟨i, hi, hiv⟩ := ok_of_spec
        (Usize.add_spec (x := released.count) (y := 1#usize) (by scalar_tac))
      refine ⟨{ rows := Aeneas.Std.Array.set released.rows released.count row, count := i }, ?_,
        fun _ _ => ⟨?_, ?_⟩⟩
      · simp [big, full, update_ok released.rows released.count row cS, hi]
      · show i.val = released.count.val + 1
        rw [hiv]; rfl
      · simp only [releasedRows, Array.set_val_eq, hiv, show (1#usize : Usize).val = 1 from rfl]
        exact take_set_succ _ _ _ (by have := released.rows.property; omega)

/-- What `finish6` builds from the offset-zero record `zr` (the new one, or
the one row `found` holds), the held chain `fs` of that row and the new
fragment `piece`, all ending by octet `nn`, with the headers and the data
within 65,535 octets of Payload Length and EMTU_R: the rebuilt packet
(`rebuildEcn6`) of data `out` that reassembles `frags` (any list holding
exactly those fragments, covering every octet below `nn`), and the walk
goes on in it after the offset-zero headers, with `found` released. -/
theorem finish6_run {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (found : Usize) (piece : engine.Fragment B)
    (zero : Option (engine.Zero B)) (nn : U32) (ecn : U8) (released : receive6.Released S)
    (zr : engine.Zero B)
    (which : zero = some zr ∨ (zero = none ∧ ∃ r, types.Links.get s.slots found = ok (some r) ∧
      r.zero = some zr))
    (zin : HeldIn bytes zr.header) (long : 40 ≤ (held bytes zr.header).length)
    (named : zr.next_header_field.val < (held bytes zr.header).length)
    (six : 6 ≤ zr.next_header_field.val)
    (small : (held bytes zr.header).length - 40 + nn.val ≤ 65535)
    (emtu : (held bytes zr.header).length + nn.val ≤ s.config.emtu6.val)
    (ecn4 : ecn.val < 4)
    (r : engine.Reassembly B) (fs : List (engine.Fragment B))
    (get : types.Links.get s.slots found = ok (some r))
    (holdF : ChainHolds s.fragments r.fragments fs)
    (fragRows : ∀ row ∈ rowsOf s.fragments r.fragments, row < F.val)
    (inF : ∀ f ∈ fs, FragmentIn bytes f) (pieceIn : FragmentIn bytes piece)
    (fit : ∀ f ∈ fs ++ [piece], f.start.val + (held bytes f.data).length ≤ nn.val)
    (frags : List IpSpec.Fragment)
    (same : ∀ f ∈ fs ++ [piece], fragment bytes f ∈ frags)
    (onto : ∀ g ∈ frags, ∃ f ∈ fs ++ [piece], fragment bytes f = g)
    (cover : ∀ pos, pos < nn.val → ∃ g ∈ frags, g.start ≤ pos ∧ pos < g.finish) :
    ∃ (whole : B) (out : List UInt8) (at' : receive6.Walking) (r' : receive6.Released S),
      reassembly6.Ip.finish6 inst s found piece zero nn ecn released =
        ok (receive6.Next6.Again whole at' r', s) ∧
      receive6.Released.with released found = ok r' ∧
      octets (bytes whole) = IpSpec.rebuildEcn6 (IpRust.zero bytes zr) out ecn.val ∧
      IpSpec.Reassembles frags nn.val out ∧
      at'.limit.val = (held bytes zr.header).length + nn.val ∧ at'.nh = zr.next_header ∧
      at'.position.val = (held bytes zr.header).length ∧
      at'.field.val = zr.next_header_field.val ∧ at'.order = walk6.Order.Later ∧
      at'.group = zr.link_group ∧ at'.fragmented = true := by
  obtain ⟨first, hfirst, hfh, hfin, hff, hfn, hfg⟩ := first6_spec bytes laws s found zero zr which
  obtain ⟨head, hhead, headv⟩ := held_bytes bytes laws first.header (hfin zin)
  have headO : octets head.val = held bytes zr.header := by rw [headv, hfh]
  have hl : head.val.length = (held bytes zr.header).length := by
    rw [← octets_length, headO]
  have hlen : (Slice.len head).val = (held bytes zr.header).length := by
    rw [Slice.len_val, Slice.length, hl]
  have umax : 4294967295 ≤ Usize.max := by scalar_tac
  have cn : (UScalar.cast .Usize nn).val = nn.val := U32.cast_Usize_val_eq nn
  obtain ⟨outLen, hout, houtv⟩ := ok_of_spec
    (Usize.add_spec (x := Slice.len head) (y := UScalar.cast .Usize nn) (by rw [hlen, cn]; omega))
  have outv : outLen.val = (held bytes zr.header).length + nn.val := by rw [houtv, hlen, cn]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (Usize.sub_spec (x := Slice.len head) (y := 40#usize) (by rw [hlen]; simp; omega))
  have i1v : i1.val = (held bytes zr.header).length - 40 := by rw [hi1v.1, hlen]; simp
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
    (Usize.add_spec (x := i1) (y := UScalar.cast .Usize nn) (by rw [i1v, cn]; omega))
  have i3v : i3.val = (held bytes zr.header).length - 40 + nn.val := by rw [hi3v, i1v, cn]
  have c64o : (UScalar.cast .U64 outLen).val = outLen.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    rw [outv]; simp; omega
  have bigF : ((i3 > 65535#usize) ||
      (UScalar.cast .U64 outLen > UScalar.cast .U64 s.config.emtu6)) = false := by
    have a : ¬ (i3 > 65535#usize) := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      rw [i3v] at this
      simp at this
      omega
    have b : ¬ (UScalar.cast .U64 outLen > UScalar.cast .U64 s.config.emtu6) := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      rw [c64o, outv, U32.cast_U64_val_eq] at this
      omega
    simp [a, b]
  obtain ⟨length, hlength, hlengthv⟩ := ok_of_spec
    (Usize.sub_spec (x := outLen) (y := 40#usize) (by rw [outv]; simp; omega))
  have lengthv : length.val = (held bytes zr.header).length + nn.val - 40 := by
    rw [hlengthv.1, outv]; simp
  obtain ⟨second, hsecond, secondv⟩ := byte_at_spec head 1#usize
  rw [headO, show (1#usize : Usize).val = 1 from rfl] at secondv
  -- The draft: the offset-zero headers, then zeros.
  obtain ⟨d0, hd0, hd0v⟩ := laws.fresh outLen (by rw [outv]; unfold maxDraft; omega)
  obtain ⟨d1, hd1, hd1v⟩ := laws.write d0 0#usize head
    (by rw [hd0v, List.length_replicate, Slice.length, hl, outv,
      show (0#usize : Usize).val = 0 from rfl]; omega)
  have d1v : draft d1 = head.val ++ List.replicate nn.val 0#u8 := by
    rw [hd1v, hd0v, Slice.length, outv, show (0#usize : Usize).val = 0 from rfl]
    have e : (held bytes zr.header).length + nn.val - head.val.length = nn.val := by rw [hl]; omega
    simp [List.drop_replicate, e]
  have ff : first.field.val = zr.next_header_field.val := hff
  -- The Next Header that named the Fragment header.
  have sFv : (Array.make 1#usize [first.next]).to_slice.val = [first.next] := by
    simp [Array.val_to_slice, Array.make]
  obtain ⟨d2, hd2, hd2v⟩ := laws.write d1 first.field (Array.make 1#usize [first.next]).to_slice
    (by rw [d1v, Slice.length, sFv]
        simp only [List.length_append, List.length_replicate, List.length_singleton]; omega)
  have d2v : draft d2 = head.val.set first.field.val first.next ++ List.replicate nn.val 0#u8 := by
    rw [hd2v, d1v, Slice.length, sFv]
    exact write_one _ _ first.field.val first.next (by rw [hl, ff]; exact named)
  -- The codepoint (RFC 3168 5.3).
  obtain ⟨i7, hi7, i7v'⟩ := ecn_shift ecn ecn4
  set e := ((second &&& 192#u8) ||| i7) ||| (second &&& 15#u8) with he
  have ev : e.val = second.val / 64 * 64 + ecn.val * 16 + second.val % 16 :=
    ecn_byte second ecn i7 ecn4 i7v'
  have sEv : (Array.make 1#usize [e]).to_slice.val = [e] := by
    simp [Array.val_to_slice, Array.make]
  obtain ⟨d3, hd3, hd3v⟩ := laws.write d2 1#usize (Array.make 1#usize [e]).to_slice
    (by rw [d2v, Slice.length, sEv, show (1#usize : Usize).val = 1 from rfl]
        simp only [List.length_append, List.length_set, List.length_replicate,
          List.length_singleton]
        omega)
  have d3v : draft d3 =
      (head.val.set first.field.val first.next).set 1 e ++ List.replicate nn.val 0#u8 := by
    rw [hd3v, d2v, Slice.length, sEv, show (1#usize : Usize).val = 1 from rfl]
    exact write_one _ _ 1 e (by simp only [List.length_set]; omega)
  -- The Payload Length.
  obtain ⟨i11, hi11, hi11v⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := length)
    (y := 8#i32) (by simp) (by
      have nb : 32 ≤ UScalarTy.Usize.numBits := by
        simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp_all
      have e8 : (8#i32).val = 8 := rfl
      rw [e8]; omega))
  set a := UScalar.cast .U8 i11 with ha
  set b := UScalar.cast .U8 length with hb
  have av : a.val = ((held bytes zr.header).length + nn.val - 40) / 256 := by
    rw [ha, UScalar.cast_val_eq, hi11v.1, Nat.shiftRight_eq_div_pow, lengthv,
      show (8#i32).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have bv : b.val = ((held bytes zr.header).length + nn.val - 40) % 256 := by
    rw [hb, UScalar.cast_val_eq, lengthv]; simp
  have sLv : (Array.make 2#usize [a, b]).to_slice.val = [a, b] := by
    simp [Array.val_to_slice, Array.make]
  obtain ⟨d4, hd4, hd4v⟩ := laws.write d3 4#usize (Array.make 2#usize [a, b]).to_slice
    (by rw [d3v, Slice.length, sLv, show (4#usize : Usize).val = 4 from rfl]
        simp only [List.length_append, List.length_set, List.length_replicate, List.length_cons,
          List.length_nil]
        omega)
  set P3 := (((head.val.set first.field.val first.next).set 1 e).set 4 a).set 5 b with hP3
  have P3len : P3.length = (held bytes zr.header).length := by simp [hP3, hl]
  have d4v : draft d4 = P3 ++ List.replicate nn.val 0#u8 := by
    rw [hd4v, d3v, Slice.length, sLv, show (4#usize : Usize).val = 4 from rfl]
    exact write_two _ _ 4 a b (by simp only [List.length_set]; omega)
  have d4len : (draft d4).length = (held bytes zr.header).length + nn.val := by
    rw [d4v]; simp [P3len]
  -- Every fragment's data.
  have chainRun : reassembly.Ip.slot_fragments inst s found = ok r.fragments := by
    simp [reassembly.Ip.slot_fragments, get]
  set D4 := octets (draft d4) with hD4
  have D4len : D4.length = (held bytes zr.header).length + nn.val := by
    rw [hD4, octets_length, d4len]
  have fitAll : ∀ f ∈ fs ++ [piece], (held bytes zr.header).length + f.start.val +
      (held bytes f.data).length ≤ D4.length := by
    intro f hf; rw [D4len]; have := fit f hf; omega
  obtain ⟨d5, hd5, hd5v⟩ := gather_spec bytes laws s.fragments r.fragments fs holdF fragRows inF
    (Slice.len head) d4 (by rw [d4len]; unfold maxDraft; omega)
    (by intro f hf; rw [d4len, hlen]; have := fit f (List.mem_append_left _ hf); omega)
  have pStart : (UScalar.cast .Usize piece.start).val = piece.start.val :=
    U32.cast_Usize_val_eq _
  have pfit := fit piece (by simp)
  obtain ⟨i15, hi15, hi15v⟩ := ok_of_spec (Usize.add_spec (x := Slice.len head)
    (y := UScalar.cast .Usize piece.start) (by rw [pStart, hlen]; omega))
  have i15v : i15.val = (held bytes zr.header).length + piece.start.val := by
    rw [hi15v, pStart, hlen]
  obtain ⟨ps, hps, hpsv⟩ := held_bytes bytes laws piece.data pieceIn
  have psLen : ps.length = (held bytes piece.data).length := by
    rw [← hpsv, octets_length]
  have d5len : (octets (draft d5)).length = (held bytes zr.header).length + nn.val := by
    rw [hd5v, gathered_length bytes _ _ _ (by
      intro f hf; rw [D4len, hlen]; have := fit f (List.mem_append_left _ hf); omega), D4len]
  obtain ⟨d6, hd6, hd6v⟩ := laws.write d5 i15 ps
    (by rw [i15v, psLen, ← octets_length, d5len]; omega)
  have d6v : octets (draft d6) = gathered bytes (Slice.len head).val D4 (fs ++ [piece]) := by
    rw [hd6v, gathered_append, ← hd5v]
    have e := octets_writeAt (draft d5) i15.val ps.val
    unfold writeAt at e
    rw [e, i15v, hpsv, hlen]
    rfl
  rw [hlen] at d6v
  obtain ⟨whole, hwhole, hwholev⟩ := laws.finish d6
  obtain ⟨r', hwith, -⟩ := with_spec released found
  -- The packet: the rebuilt headers, then the data.
  set G := gathered bytes (held bytes zr.header).length D4 (fs ++ [piece]) with hG
  have GLen : G.length = (held bytes zr.header).length + nn.val := by
    rw [hG, gathered_length bytes _ _ _ fitAll, D4len]
  have D4v : D4 = octets P3 ++ List.replicate nn.val (octet 0#u8) := by
    simp only [hD4, d4v, octets, List.map_append, List.map_replicate]
  have Gtake : G.take (held bytes zr.header).length = octets P3 := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < (held bytes zr.header).length
    · rw [List.getElem?_take_of_lt hi, hG,
        (gathered_get bytes _ D4 (fs ++ [piece]) fitAll i).1
          (by intro f _ cov; simp only [Covers] at cov; omega),
        D4v, List.getElem?_append_left (by rw [octets_length, P3len]; exact hi)]
    · rw [List.getElem?_eq_none (by rw [List.length_take, GLen]; omega),
        List.getElem?_eq_none (by rw [octets_length, P3len]; omega)]
  set out := (G.drop (held bytes zr.header).length).take nn.val with hout'
  have outLen' : out.length = nn.val := by
    rw [hout', List.length_take, List.length_drop, GLen]; omega
  have Gsplit : G = octets P3 ++ out := by
    rw [hout', List.take_of_length_le (by rw [List.length_drop, GLen]; omega), ← Gtake,
      List.take_append_drop]
  -- The rebuilt headers are the spec's (`rebuildEcn6`).
  have zh : (IpRust.zero bytes zr).header =
      (held bytes zr.header).set zr.next_header_field.val (octet zr.next_header) := rfl
  have Zlen : (IpRust.zero bytes zr).header.length = (held bytes zr.header).length := by
    rw [zh, List.length_set]
  have z1 : byteAt (IpRust.zero bytes zr).header 1 = second.val := by
    rw [zh, IpSpec.Reassembly6.byteAt_set_ne _ _ 1 _ (by omega), secondv]
  have s256 : second.val < 256 := by
    have h := second.hBounds
    simp only [UScalarTy.numBits] at h
    omega
  have eE : octet e = UInt8.ofNat (byteAt (IpRust.zero bytes zr).header 1 / 64 * 64 +
      ecn.val * 16 + byteAt (IpRust.zero bytes zr).header 1 % 16) := by
    rw [z1]
    apply octet_ofNat
    rw [ev]
    omega
  have aA : octet a = UInt8.ofNat (((IpRust.zero bytes zr).header.length + out.length - 40) /
      256) := by
    rw [Zlen, outLen']
    apply octet_ofNat
    rw [av]
    omega
  have bB : octet b = UInt8.ofNat ((IpRust.zero bytes zr).header.length + out.length - 40) := by
    rw [Zlen, outLen']
    apply octet_ofNat
    rw [bv]
  have P3o : octets P3 = ((((held bytes zr.header).set zr.next_header_field.val
      (octet zr.next_header)).set 1 (octet e)).set 4 (octet a)).set 5 (octet b) := by
    rw [hP3, octets_set, octets_set, octets_set, octets_set, headO, ff, hfn]
  have rebuilt : octets (bytes whole) = IpSpec.rebuildEcn6 (IpRust.zero bytes zr) out ecn.val := by
    rw [IpSpec.Reassembly6.rebuild_split _ out ecn.val (by rw [Zlen]; exact long), ← eE, ← aA,
      ← bB, hwholev, d6v, Gsplit, P3o, ← zh,
      List.set_comm (octet e) (octet a) (by decide : (1 : Nat) ≠ 4),
      List.set_comm (octet e) (octet b) (by decide : (1 : Nat) ≠ 5)]
  -- The data reassembles the fragments.
  have reass : IpSpec.Reassembles frags nn.val out := by
    rw [hout', hG]
    exact gathered_reassembles bytes (held bytes zr.header).length nn.val D4 D4len (fs ++ [piece])
      frags fitAll same onto cover
  refine ⟨whole, out,
    { limit := outLen, nh := first.next, position := Slice.len head, field := first.field,
      order := walk6.Order.Later, group := first.group, fragmented := true },
    r', ?_, hwith, rebuilt, reass, outv, hfn, hlen, ff, rfl, hfg, rfl⟩
  unfold reassembly6.Ip.finish6
  simp only [hfirst, bind_ok, hhead, lift, hout, hi1, hi3, bigF, Bool.false_eq_true, ↓reduceIte,
    hlength, hsecond, hd0, hd1, hd2, hi7, ← he, hd3, hi11, ← ha, ← hb, hd4, chainRun, hd5, hi15,
    hps, hd6, hwhole, hwith]

end Run

section Open

variable {B : Type} (bytes : B → List U8)

theorem sum_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : p a <;> simp [List.filter_cons, h] <;> omega

/-- RFC 8200 4.5 (`Receive6.finish`): a fragment that completes its packet
within 65,535 octets of Payload Length and EMTU_R. The engine rebuilds the
packet from the offset-zero headers and every fragment's data and goes on
walking it after those headers, with the engine unchanged and the
reassembly's row released, from the spec state with the reassembly removed.
Every spec result of the whole packet is a result of that walk and back:
no two fragments of the packet overlap (`Kept.apart6`), so the rebuilt data
is unique, and the codepoint is the one the engine's rule names. -/
theorem fragment6_open {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) :
    Fragment6Open bytes inst s m := by
  refine ⟨?_⟩
  intro m1 p0 lm packet at_ fp field released call fewer queueable fits room clean compatible n z
    done sized emtu
  obtain ⟨found, piece, zero, nn, ecn, zr, eq, nnv, nSmall, rk, notRel, hzr, zin, z40, which,
    ecnOk, lastOk, pieceV, pieceIn, ⟨zNamed, zSix⟩, r, fs, r0, get, holdF, inF, permF, fragRows,
    look0, mem0⟩ :=
    queue6_finish_front bytes laws call kept queueable room clean compatible n z done
  subst hzr
  set p := octets (bytes packet) with hp
  set cfg := conf s.config Q S F H with hcfg
  set acc := accumulated6 cfg m1 p at_.limit.val fp.val field.val at_.group with hacc
  have accF := accumulated6_fragments cfg m1 p at_.limit.val fp.val field.val at_.group
  have heldR : heldFrags6 m1 (IpSpec.key6 p fp.val) = r0.fragments := by
    simp [heldFrags6, look0]
  rw [heldR] at accF permF
  have Zlen : (IpRust.zero bytes zr).header.length = (held bytes zr.header).length := by
    simp [IpRust.zero]
  obtain ⟨lastN, ⟨n', lastN', cover⟩, zeroZ⟩ := done
  rw [lastN] at lastN'
  cases lastN'
  have accL : acc.last = IpSpec.FinalEnd r0.last (IpSpec.piece6 p at_.limit.val fp.val) := by
    rw [hacc, accumulated6_last, look0]
    rfl
  have cleanR := clean r0 look0
  -- Every fragment of the packet ends by `n`.
  have heldFin : ∀ f ∈ r0.fragments, f.finish ≤ n := by
    intro f hf
    rw [accL] at lastN
    unfold IpSpec.FinalEnd at lastN
    cases hm : (IpSpec.piece6 p at_.limit.val fp.val).more with
    | true =>
      rw [hm] at lastN
      exact kept.ends _ mem0 n (by simpa using lastN) f hf
    | false =>
      rw [hm] at lastN
      have := cleanR.2.2.2 hm f hf
      simp at lastN
      omega
  have pieceFin : (IpSpec.piece6 p at_.limit.val fp.val).finish ≤ n := by
    rw [accL] at lastN
    unfold IpSpec.FinalEnd at lastN
    cases hm : (IpSpec.piece6 p at_.limit.val fp.val).more with
    | true =>
      rw [hm] at lastN
      exact (cleanR.2.2.1 n (by simpa using lastN)).1
    | false =>
      rw [hm] at lastN
      simp at lastN
      omega
  -- The engine's fragments are the spec's.
  have memFs : ∀ f ∈ fs, fragment bytes f ∈ r0.fragments := fun f hf =>
    permF.mem_iff.mp (List.mem_map.mpr ⟨f, hf, rfl⟩)
  have fit : ∀ f ∈ fs ++ [piece], f.start.val + (held bytes f.data).length ≤ nn.val := by
    intro f hf
    rw [nnv]
    rcases List.mem_append.mp hf with hf | hf
    · exact heldFin _ (memFs f hf)
    · rw [List.mem_singleton] at hf
      subst hf
      have := pieceFin
      rw [← pieceV] at this
      exact this
  have same : ∀ f ∈ fs ++ [piece], fragment bytes f ∈ acc.fragments := by
    intro f hf
    rw [hacc, accF]
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ (memFs f hf)
    · rw [List.mem_singleton] at hf
      subst hf
      rw [pieceV]
      simp
  have onto : ∀ g ∈ acc.fragments, ∃ f ∈ fs ++ [piece], fragment bytes f = g := by
    intro g hg
    rw [hacc, accF] at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (permF.mem_iff.mpr hg)
      exact ⟨f, List.mem_append_left _ hf, rfl⟩
    · rw [List.mem_singleton] at hg
      subst hg
      exact ⟨piece, by simp, pieceV⟩
  have small : (held bytes zr.header).length - 40 + nn.val ≤ 65535 := by
    rw [nnv, ← Zlen]; exact sized
  have emtu' : (held bytes zr.header).length + nn.val ≤ s.config.emtu6.val := by
    rw [nnv, ← Zlen]; simpa [hcfg, conf] using emtu
  obtain ⟨whole, out, at', r', run, hwith, wholeV, reass, atLimit, atNh, atPos, atField, atOrder,
    atGroup, atFrag⟩ :=
    finish6_run bytes laws s found piece zero nn ecn released zr which zin
      (by rw [← Zlen]; exact z40.1) (by rw [← Zlen]; exact zNamed) zSix small emtu' ecnOk.1
      r fs get holdF fragRows inF pieceIn fit acc.fragments same onto
      (fun pos hpos => cover pos (by rw [← nnv]; exact hpos))
  rw [nnv] at reass atLimit
  -- The released rows, with the reassembly's row.
  obtain ⟨cnt, nd, ks, rows, m1eq⟩ := call.released
  have foundS : found.val < S.val := released_row_lt bytes call.rel rk
  have lenR : (releasedRows released).length = released.count.val := by
    simp [releasedRows]
    have := released.rows.property
    omega
  have rowsLt : ∀ x ∈ releasedRows released, x.val < S.val := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact released_row_lt bytes call.rel
      (rows.get hi (by rw [← rows.length_eq]; exact hi))
  have ndAll : (releasedRows released ++ [found]).Nodup :=
    List.nodup_append.mpr ⟨nd, List.nodup_singleton _, fun a ha b hb e => by
      rw [List.mem_singleton] at hb
      subst hb
      subst e
      exact notRel ha⟩
  have countLt : released.count.val < S.val := by
    have ndV : ((releasedRows released ++ [found]).map (fun x => x.val)).Nodup := by
      unfold List.Nodup
      exact List.Pairwise.map _ (fun a b ne e => ne (UScalar.eq_of_val_eq e)) ndAll
    have sub : ((releasedRows released ++ [found]).map (fun x => x.val)) ⊆ List.range S.val := by
      intro x hx
      simp only [List.mem_map, List.mem_append, List.mem_singleton] at hx
      obtain ⟨y, hy | rfl, rfl⟩ := hx
      · exact List.mem_range.mpr (rowsLt y hy)
      · exact List.mem_range.mpr foundS
    have := List.Nodup.length_le_of_subset ndV sub
    simp only [List.length_map, List.length_append, List.length_singleton, List.length_range,
      lenR] at this
    omega
  obtain ⟨r'', hwith', more⟩ := with_spec released found
  rw [hwith] at hwith'
  simp only [ok.injEq] at hwith'
  subst hwith'
  obtain ⟨cnt', relRows⟩ := more foundS countLt
  have released' : Released6 s m r' (m1.put (IpSpec.key6 p fp.val) none) := by
    refine ⟨by omega, by rw [relRows]; exact ndAll, ks ++ [IpSpec.key6 p fp.val], ?_, ?_⟩
    · rw [relRows]; exact forall₂_concat rows rk
    · rw [m1eq, List.foldl_append]; rfl
  -- The reassembly held a fragment, so one fragment row fewer.
  have r0ne : r0.fragments ≠ [] := by
    intro empty
    rw [accL] at lastN
    unfold IpSpec.FinalEnd at lastN
    cases hm : (IpSpec.piece6 p at_.limit.val fp.val).more with
    | true =>
      rw [hm] at lastN
      exact kept.known _ mem0 n (by simpa using lastN) empty
    | false =>
      rw [hm] at lastN
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at lastN
      have notWhole := queueable.2.2.2
      have off : IpSpec.fragOffset p fp.val ≠ 0 := fun z0 =>
        notWhole ⟨z0, by rw [← piece6_more p at_.limit.val fp.val]; exact hm⟩
      have startPos : 8 ≤ (IpSpec.piece6 p at_.limit.val fp.val).start := by
        simp only [IpSpec.piece6]; omega
      have finPos : 8 ≤ n := by
        rw [← lastN]; simp only [IpSpec.Fragment.finish]; omega
      obtain ⟨g, hg, gs, -⟩ := cover 0 (by omega)
      rw [hacc, accF, empty, List.nil_append, List.mem_singleton] at hg
      subst hg
      omega
  have fewer' : ((m1.put (IpSpec.key6 p fp.val) none).slots.map
      (fun e => e.2.fragments.length)).sum + r'.count.val ≤
      (m.slots.map (fun e => e.2.fragments.length)).sum := by
    obtain ⟨e0, he0, ek, er⟩ := IpSpec.lookup_mem look0
    have split := sum_filter_split m1.slots (fun e => e.1 != IpSpec.key6 p fp.val)
      (fun e => e.2.fragments.length)
    have putS : (m1.put (IpSpec.key6 p fp.val) none).slots =
        m1.slots.filter (fun e => e.1 != IpSpec.key6 p fp.val) := by
      rw [IpSpec.Machine.put_eq]; simp
    have inOther : e0 ∈ m1.slots.filter (fun e => !(e.1 != IpSpec.key6 p fp.val)) := by
      rw [List.mem_filter]; exact ⟨he0, by simp [ek]⟩
    have le : e0.2.fragments.length ≤ ((m1.slots.filter
        (fun e => !(e.1 != IpSpec.key6 p fp.val))).map (fun e => e.2.fragments.length)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem inOther)
    have pos : 1 ≤ e0.2.fragments.length := by
      rw [er]; exact List.length_pos_iff.mpr r0ne
    rw [putS, cnt']
    omega
  -- The walk goes on in the rebuilt packet.
  have hw := call.walk
  have lim' : at'.limit.val = (IpRust.zero bytes zr).header.length + n := by
    rw [atLimit, Zlen]
  have cleanSpec : ∀ r, m1.lookup (IpSpec.key6 p fp.val) = some r → r.abandoned = false ∧
      (∀ old ∈ r.fragments, ¬ IpSpec.Overlap old (IpSpec.piece6 p at_.limit.val fp.val)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p at_.limit.val fp.val) :=
    fun r h => ⟨(clean r h).1, fun old ho => ((clean r h).2.1 old ho).1, (clean r h).2.2⟩
  have apart : acc.fragments.Pairwise (fun x y => ¬ IpSpec.Overlap x y) := by
    rw [hacc, accF]
    refine List.pairwise_append.mpr ⟨kept.apart6 _ mem0 _ _ _ rfl,
      List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact (cleanR.2.1 x hx).1
  have lastAcc : acc.fragments.getLast? = some (IpSpec.piece6 p at_.limit.val fp.val) := by
    rw [hacc, accF]; simp
  have doneZ : IpSpec.Finished acc n (IpRust.zero bytes zr) :=
    ⟨lastN, ⟨n, lastN, cover⟩, zeroZ⟩
  have walk' : Walk6 cfg m p0 lm (m1.put (IpSpec.key6 p fp.val) none) (octets (bytes whole))
      at' := by
    refine ⟨hw.wf, hw.addressed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [wholeV, IpSpec.Reassembly6.rebuildEcn6_length, reass.1, lim', le_refl]
    · rw [wholeV, rebuilt_payload6 _ out ecn.val z40.1
        (by rw [reass.1]; exact sized), reass.1, lim']
      have := z40.1
      omega
    · rw [atPos]; rw [← Zlen]; exact z40.1
    · rw [atPos, atField]; rw [← Zlen]; exact zNamed
    · rw [atPos, atLimit]; omega
    · intro mid hmid
      unfold ReceiveAt at hmid
      rw [wholeV, lim', atNh, atPos, atField, atOrder, atGroup, atFrag, ← Zlen] at hmid
      exact hw.into mid (IpSpec.Receive6.finish _ _ _ _ _ _ _ _ _ _ fp.val field.val n
        (IpRust.zero bytes zr) out ecn.val call.walked queueable fits room cleanSpec doneZ
        ⟨sized, emtu⟩ reass ecnOk lastOk hmid)
    · intro mid top
      have h0 := hw.back mid top
      unfold ReceiveAt at h0
      obtain ⟨n1, z1, out1, code1, done1, reass1, ecn1, last1, rest⟩ :=
        receive6_finish_cases h0 call.walked queueable fits room clean compatible
          ⟨n, _, doneZ⟩ (fun n2 z2 d2 => by
            have en : n2 = n := Option.some.inj (d2.1.symm.trans lastN)
            have ez : z2 = IpRust.zero bytes zr := Option.some.inj (d2.2.2.symm.trans zeroZ)
            subst en ez
            exact ⟨sized, emtu⟩)
      have en : n1 = n := Option.some.inj (done1.1.symm.trans lastN)
      have ez : z1 = IpRust.zero bytes zr := Option.some.inj (done1.2.2.symm.trans zeroZ)
      subst en ez
      have eo : out1 = out := reassembles_unique apart reass1 reass
      have ec : code1 = ecn.val :=
        ecn_unique lastAcc (IpSpec.piece6_ecn p at_.limit.val fp.val) ecn1 last1 ecnOk lastOk
      subst eo ec
      unfold ReceiveAt
      rw [wholeV, lim', atNh, atPos, atField, atOrder, atGroup, atFrag, ← Zlen]
      exact rest
    · rw [atField]; exact zSix
  refine ⟨whole, at', r', ?_, ⟨m1.put (IpSpec.key6 p fp.val) none, walk', released', ?_⟩, ?_⟩
  · rw [fragment6_queues bytes laws call queueable fits, eq]
    exact run
  · exact fewer'
  · exact walkMeasure_release cnt' (by omega)

/-- `packet6` takes every IPv6 packet and is a spec step, with the row of a
Fragment header that completes its packet proved (`fragment6_open`): the
Echo Request to a jumbogram (`Echo6Jumbo`) and the Packet Too Big arm
(`TooBig6Arm`) are taken as given. -/
theorem packet6_refines_of_arms {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (b : B) (group : Bool)
    (serial : s.next_serial.val + 1 < 2 ^ 64)
    (jumbo6 : ∀ (t : engine.Ip B Q S F H) (mt : IpSpec.Machine), Rel bytes t mt →
      Echo6Jumbo bytes inst t mt)
    (tooBig6 : TooBig6Arm bytes (Q := Q) (S := S) (F := F) (H := H) inst) :
    ∃ s', receive6.Ip.packet6 inst s b group = ok (true, s') ∧
      LowerStep bytes s m (.packet6 (octets (bytes b)) group) s' :=
  packet6_refines_of_open bytes laws s m rel kept b group serial jumbo6 tooBig6
    (fragment6_open bytes laws s m kept)

end Open

end IpRust

#print axioms IpRust.rebuilt_payload6
#print axioms IpRust.reassembles_unique
#print axioms IpRust.ecn_unique
#print axioms IpRust.receive6_finish_cases
#print axioms IpRust.with_spec
#print axioms IpRust.finish6_run
#print axioms IpRust.fragment6_open
#print axioms IpRust.packet6_refines_of_arms
