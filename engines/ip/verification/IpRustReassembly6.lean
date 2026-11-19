import IpRustFrees
import IpReassembly6

/-! # The IPv6 Fragment header: `reassembly6` and the walk around it

`receive6.Ip.receive6` walks a packet header by header (`step6`). The engine
is not changed until the walk ends: a Fragment header of a whole packet goes
on after it (`Receive6.atomic`), and a reassembly that completes goes on with
the rebuilt packet (`Receive6.finish`), its row recorded in `Released` and
left in the tables until the packet's last action (in the spec the
reassembly is gone already, `Machine.put key none`).

* `Walk6 cfg m p0 lm m1 p at`: the walk of the received packet `p0`
  (message `.packet6 p0 lm`) from the spec state `m` has come to the packet
  `p` at `at` (`IpSpec.Receive6`'s arguments) and the spec state `m1`: the
  spec results from here are exactly the results of the whole packet
  (`into`, `back`).
* `FreesAll inst s m rows m1`: freeing the rows `rows` in order from `s`,
  related to `m`, frees reassemblies of `m` and ends related to `m1`
  (each one `Frees`, `IpRustFrees.lean`).
* `free_released_spec`: `free_released` is that run.
* `walk6_drop`: a walk that ends with the spec state as it is (a silent
  discard, `Machine.drop`) after freeing the released rows is a `LowerStep`
  of the whole packet.
* `fragment6_front`: the checks `fragment6` makes before it queues a
  fragment, read as the spec's (RFC 8200 4.5).
* `fragment6_atomic`: a whole packet with a Fragment header goes on after it
  (`Receive6.atomic`, RFC 8200 4.5, RFC 6946 3).
* `fragment6_oversizeDrop`: a fragment that cannot belong to a packet within
  EMTU_R is dropped alone (`Receive6.oversizeDrop`, RFC 8200 5).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Reassembly6

variable {B : Type} (bytes : B → List U8)

/-! ## Where the walk stands -/

/-- `Receive6`'s `first`: straight after the IPv6 header. -/
def firstOf : walk6.Order → Bool
  | .First => true
  | .Later => false

/-- `IpSpec.Receive6` from where `at_` stands in the packet `p`, from `m`,
to `mid`. -/
def ReceiveAt (cfg : IpSpec.Config) (m : IpSpec.Machine) (p : List UInt8)
    (at_ : receive6.Walking) (mid : IpSpec.Machine) : Prop :=
  IpSpec.Receive6 cfg m p at_.limit.val at_.nh.val at_.position.val at_.field.val
    (firstOf at_.order) at_.group at_.fragmented mid

/-- `IpSpec.Receive6` of the whole received packet `p0` (`Transition.packet6`). -/
def TopReceive (cfg : IpSpec.Config) (m : IpSpec.Machine) (p0 : List UInt8) (lm : Bool)
    (mid : IpSpec.Machine) : Prop :=
  IpSpec.Receive6 cfg m p0 (40 + IpSpec.payloadLength6 p0) (byteAt p0 6) 40 6 true lm false mid

/-- The walk of the received packet `p0` (the message `.packet6 p0 lm`) from
`m` has come to the packet `p` at `at_`, from the spec state `m1`: the spec
results from here are exactly those of the whole packet. The packet holds
what the walk reads, the header walked from follows the IPv6 header, and the
octet that named it comes before it. -/
structure Walk6 (cfg : IpSpec.Config) (m : IpSpec.Machine) (p0 : List UInt8) (lm : Bool)
    (m1 : IpSpec.Machine) (p : List UInt8) (at_ : receive6.Walking) : Prop where
  wf : IpSpec.WellFormed6 p0
  addressed : IpSpec.Addressed6 cfg p0
  inside : at_.limit.val ≤ p.length
  limit : at_.limit.val = 40 + IpSpec.payloadLength6 p
  header : 40 ≤ at_.position.val
  before : at_.field.val < at_.position.val
  into : ∀ mid, ReceiveAt cfg m1 p at_ mid → TopReceive cfg m p0 lm mid
  back : ∀ mid, TopReceive cfg m p0 lm mid → ReceiveAt cfg m1 p at_ mid

/-- The rows a `Released` records, completed first to last. -/
def releasedRows {S : Usize} (r : receive6.Released S) : List Usize :=
  r.rows.val.take r.count.val

/-! ## Freeing the released rows -/

/-- `s'` is `s` with only the slot tables, the fragments table and the
storage changed. -/
def Freed {Q S F H : Usize} (s s' : engine.Ip B Q S F H) : Prop :=
  ∃ (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64),
    s' = { s with slots := l, slot_chain := ch, fragments := f, storage := v }

theorem Freed.refl {Q S F H : Usize} (s : engine.Ip B Q S F H) : Freed s s :=
  ⟨s.slots, s.slot_chain, s.fragments, s.storage, rfl⟩

theorem Freed.trans {Q S F H : Usize} {s s1 s2 : engine.Ip B Q S F H}
    (a : Freed s s1) (b : Freed s1 s2) : Freed s s2 := by
  obtain ⟨l, ch, f, v, rfl⟩ := a
  obtain ⟨l', ch', f', v', rfl⟩ := b
  exact ⟨l', ch', f', v', rfl⟩

theorem Freed.config {Q S F H : Usize} {s s' : engine.Ip B Q S F H} (h : Freed s s') :
    s'.config = s.config := by
  obtain ⟨l, ch, f, v, rfl⟩ := h
  rfl

theorem Freed.handles {Q S F H : Usize} {s s' : engine.Ip B Q S F H} (h : Freed s s') :
    HandlesStep s s' := by
  obtain ⟨l, ch, f, v, rfl⟩ := h
  exact HandlesStep.of_same rfl rfl rfl rfl

theorem Freed.of_freedAt {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s1 : engine.Ip B Q S F H} {row : Usize} (h : FreedAt inst s row s1) : Freed s s1 := by
  obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := h
  exact ⟨l, ch, f, v, rfl⟩

/-- Freeing `rows` in order from `s`, related to `m`, ends related to `m1`:
each row is held (or `END`) and names the reassembly `Frees` removes, and
the rest are freed from the engine with that row freed. -/
def FreesAll {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft) :
    engine.Ip B Q S F H → IpSpec.Machine → List Usize → IpSpec.Machine → Prop
  | _, m, [], m1 => m1 = m
  | s, m, row :: rows, m2 => ∃ m1, Frees s m row m1 ∧
      ∀ s1, FreedAt inst s row s1 → FreesAll inst s1 m1 rows m2

theorem take_count_drop_cons {α : Type} (l : List α) (c i : Nat) (hi : i < c) (hc : c ≤ l.length) :
    (l.take c).drop i = l[i] :: (l.take c).drop (i + 1) := by
  have hlt : i < (l.take c).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlt]
  simp

/-- `free_released`'s loop from the `i`-th released row. -/
theorem free_released_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (released : receive6.Released S) (cnt : released.count.val ≤ S.val) :
    ∀ (k : Nat) (i : Usize) (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine),
      i.val + k = released.count.val → Rel bytes s m →
      FreesAll inst s m ((releasedRows released).drop i.val) m1 →
      ∃ s', receive6.Ip.free_released_loop inst s released i = ok s' ∧ Rel bytes s' m1 ∧
        Freed s s'
  | 0, i, s, m, m1, hk, rel, fr => by
    rw [receive6.Ip.free_released_loop]
    have ni : ¬ i < released.count := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [ni, ↓reduceIte]
    have e : (releasedRows released).drop i.val = [] := by
      simp [releasedRows]; omega
    rw [e] at fr
    simp only [FreesAll] at fr
    subst fr
    exact ⟨s, rfl, rel, Freed.refl s⟩
  | k + 1, i, s, m, m1, hk, rel, fr => by
    rw [receive6.Ip.free_released_loop]
    have ilt : i < released.count := (UScalar.lt_equiv _ _).mpr (by omega)
    have iS : i < S := (UScalar.lt_equiv _ _).mpr (by omega)
    have len : released.rows.val.length = S.val := released.rows.property
    have inside : i.val < released.rows.length := by
      simp only [Array.length]; omega
    obtain ⟨row, hrow, hrowv⟩ := ok_of_spec (Array.index_usize_spec released.rows i inside)
    have e : (releasedRows released).drop i.val =
        row :: (releasedRows released).drop (i.val + 1) := by
      unfold releasedRows
      rw [take_count_drop_cons _ _ _ (by omega) (by omega), hrowv]
    rw [e] at fr
    obtain ⟨m', fm, rest⟩ := fr
    obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m' fm
    have run1 : reassembly.Ip.free_slot inst s row = ok s1 := by
      obtain ⟨c, l, ch, f, v, -, -, run, -, -⟩ := freed
      exact run
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨s', run, rel', fr'⟩ := free_released_loop_spec inst released cnt k i1 s1 m' m1
      (by simp at hi1v; omega) rel1 (by simp at hi1v; rw [hi1v]; exact rest s1 freed)
    refine ⟨s', ?_, rel', (Freed.of_freedAt freed).trans fr'⟩
    simp only [ilt, iS, ↓reduceIte, hrow, bind_ok, run1, hi1, run]

/-- `free_released` frees every released row in order: from `s`, related to
`m`, it ends related to the state `FreesAll` names, with only the slot
tables, the fragments table and the storage changed. -/
theorem free_released_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (cnt : released.count.val ≤ S.val) (m1 : IpSpec.Machine)
    (fr : FreesAll inst s m (releasedRows released) m1) :
    ∃ s', receive6.Ip.free_released inst s released = ok s' ∧ Rel bytes s' m1 ∧ Freed s s' :=
  free_released_loop_spec bytes inst released cnt released.count.val 0#usize s m m1
    (by simp) rel (by simpa using fr)

/-! ## A walk that ends in a silent discard -/

/-- The walk ends from `m1` with `m1` itself (`Machine.drop` keeps the
state), and the engine, its released rows freed, is related to `m1`: the
whole packet is a `LowerStep` (the spec's accepted transition, with no ICMP
work left). -/
theorem walk6_drop {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m m1 : IpSpec.Machine}
    {p0 p : List UInt8} {lm : Bool} {at_ : receive6.Walking}
    (w : Walk6 (conf s.config Q S F H) m p0 lm m1 p at_)
    (here : ReceiveAt (conf s.config Q S F H) m1 p at_ m1)
    (rel' : Rel bytes s' m1) (fr : Freed s s') :
    LowerStep bytes s m (.packet6 p0 lm) s' :=
  ⟨fr.config, fr.handles, m1,
    .accept (.packet6 m m1 m1 p0 lm w.wf w.addressed (w.into m1 here)
      (.done m1 rel'.controls rel'.errors)) (fr.config ▸ rel'.fits), rel'⟩

/-! ## The Fragment header's fields -/

theorem be16_any (p : Slice U8) (i : Usize) (hi : i.val + 1 ≤ Usize.max) :
    wire.be16 p i ⦃ v => v.val = byteAt (octets p.val) i.val * 256 +
      byteAt (octets p.val) (i.val + 1) ⦄ := by
  unfold wire.be16
  step*
  have hh : high.val = i1.val := by
    rw [high_post, UScalar.cast_val_eq]; have := i1.hBounds; simp at this ⊢; omega
  have hl : low.val = i3.val := by
    rw [low_post, UScalar.cast_val_eq]; have := i3.hBounds; simp at this ⊢; omega
  have b1 : i1.val < 256 := by have := i1.hBounds; simpa using this
  have b3 : i3.val < 2 ^ 8 := by have := i3.hBounds; simpa using this
  have h4 : i4.val = i1.val <<< 8 := by
    rw [i4_post, hh, Nat.shiftLeft_eq]
    have size : U16.size = 65536 := by simp [U16.size, U16.numBits]
    rw [size]
    apply Nat.mod_eq_of_lt
    omega
  rw [UScalar.val_or, h4, hl, shift_or _ _ _ b3, i1_post, i3_post, i2_post]
  rfl

theorem be16_spec_eq (p : List UInt8) (i : Nat) :
    FictionetSpec.Ip.be16 p i = byteAt p i * 256 + byteAt p (i + 1) := by
  simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]

/-- The fragment's data length: the packet holds the whole of it. -/
theorem piece6_length (p : List UInt8) (limit fp : Nat) (inside : limit ≤ p.length) :
    (IpSpec.piece6 p limit fp).bytes.length = limit - (fp + 8) := by
  simp [IpSpec.piece6, FictionetSpec.Ip.slice]
  omega

/-- Where the walk goes on after a Fragment header at `fp` of a whole
packet: its Next Header `nh`, from `eight` (`fp + 8`), named by the octet at
`fp`, no longer first, a Fragment header passed. -/
def afterFragment (at_ : receive6.Walking) (nh : U8) (eight fp : Usize) : receive6.Walking :=
  { limit := at_.limit, nh := nh, position := eight, field := fp, order := walk6.Order.Later,
    group := at_.group, fragmented := true }

/-- What `fragment6` decides before it queues a fragment, as the spec reads
the Fragment header at `fp` (RFC 8200 4.5): with M set and a length not a
multiple of 8, Parameter Problem at the Payload Length (`unaligned`); past
65,535 octets of payload, Parameter Problem at the Fragment Offset
(`tooLong`); at offset zero, a whole packet goes on after the header
(`atomic`) and a first fragment without its upper-layer header gets
Parameter Problem code 3 (`headless`); past EMTU_R the fragment is dropped
(`oversizeDrop`); else it is queued. -/
theorem fragment6_front {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (packet : B) (at_ : receive6.Walking) (fp field : Usize)
    (released : receive6.Released S)
    (room : fp.val + 8 ≤ at_.limit.val) (inside : at_.limit.val ≤ (bytes packet).length)
    (small : at_.limit.val ≤ 40 + 65535) (f40 : 40 ≤ fp.val) :
    ∃ (sl : Slice U8) (two eight : Usize) (finish : Usize) (nh : U8),
      sl.val = bytes packet ∧ two.val = fp.val + 2 ∧ eight.val = fp.val + 8 ∧
      finish.val = (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish ∧
      nh.val = IpSpec.fragNext (octets (bytes packet)) fp.val ∧
      reassembly6.Ip.fragment6 inst s packet at_ fp field released =
        if IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
            (at_.limit.val - (fp.val + 8)) % 8 ≠ 0 then do
          let (_, self1) ← receive6.Ip.problem6 inst s packet at_ 0#u8 4#usize false released
          ok (receive6.Next6.Done, self1)
        else if 65535 < (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0
            then fp.val - 40 else 0) + finish.val then do
          let (_, self1) ← receive6.Ip.problem6 inst s packet at_ 0#u8 two false released
          ok (receive6.Next6.Done, self1)
        else if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 then
          if IpSpec.fragMore (octets (bytes packet)) fp.val = true then do
            let b ← walk6.headers_included sl at_.limit fp
            if b = true then
              if s.config.emtu6.val < 40 + finish.val then do
                let self1 ← receive6.Ip.free_released inst s released
                ok (receive6.Next6.Done, self1)
              else reassembly6.Ip.queue6 inst s packet at_ fp field released
            else do
              let (_, self1) ← receive6.Ip.problem6 inst s packet at_ 3#u8 0#usize false released
              ok (receive6.Next6.Done, self1)
          else ok (receive6.Next6.Again packet (afterFragment at_ nh eight fp) released, s)
        else if s.config.emtu6.val < 40 + finish.val then do
          let self1 ← receive6.Ip.free_released inst s released
          ok (receive6.Next6.Done, self1)
        else reassembly6.Ip.queue6 inst s packet at_ fp field released := by
  obtain ⟨sl, hsl, hv⟩ := laws.read packet
  have plen : sl.val.length = (bytes packet).length := by rw [hv]
  have umax : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨two, htwo, htwov⟩ := ok_of_spec (Usize.add_spec (x := fp) (y := 2#usize) (by scalar_tac))
  have twov : two.val = fp.val + 2 := by simpa using htwov
  obtain ⟨word, hword, hwordv⟩ := ok_of_spec (be16_any sl two (by rw [twov]; scalar_tac))
  have wordv : word.val = FictionetSpec.Ip.be16 (octets (bytes packet)) (fp.val + 2) := by
    rw [be16_spec_eq, ← hv, ← twov]; exact hwordv
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (U16.ShiftRight_IScalar_spec (x := word) (y := 3#i32) (by decide) (by decide))
  have i1v : i1.val = word.val / 8 := by rw [hi1v.1, Nat.shiftRight_eq_div_pow]; rfl
  have w16 : word.val < 65536 := by have := word.hBounds; simpa using this
  have offv : (UScalar.cast .U32 i1).val = IpSpec.fragOffset (octets (bytes packet)) fp.val := by
    rw [U16.cast_U32_val_eq, i1v, IpSpec.fragOffset, ← wordv]
  have offlt : (UScalar.cast .U32 i1).val < 8192 := by
    rw [U16.cast_U32_val_eq, i1v]; omega
  have morev : (word &&& 1#u16 = 1#u16) ↔
      IpSpec.fragMore (octets (bytes packet)) fp.val = true := by
    rw [u_eq, UScalar.val_and, show (1#u16).val = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, IpSpec.fragMore, ← wordv]
    simp
  obtain ⟨start, hstart, hstartv⟩ := ok_of_spec
    (U32.mul_spec (x := UScalar.cast .U32 i1) (y := 8#u32) (by have := offlt; scalar_tac))
  have startv : start.val = 8 * IpSpec.fragOffset (octets (bytes packet)) fp.val := by
    rw [hstartv, offv]; simp; omega
  obtain ⟨eight, height, heightv⟩ := ok_of_spec
    (Usize.add_spec (x := fp) (y := 8#usize) (by scalar_tac))
  have eightv : eight.val = fp.val + 8 := by simpa using heightv
  obtain ⟨length, hlength, hlengthv⟩ := ok_of_spec
    (Usize.sub_spec (x := at_.limit) (y := eight) (by rw [eightv]; exact room))
  have lengthv : length.val = at_.limit.val - (fp.val + 8) := by rw [hlengthv.1, eightv]
  have castStart : (UScalar.cast .Usize start).val = start.val := U32.cast_Usize_val_eq start
  obtain ⟨finish, hfinish, hfinishv⟩ := ok_of_spec
    (Usize.add_spec (x := UScalar.cast .Usize start) (y := length)
      (by rw [castStart, lengthv, startv]; scalar_tac))
  have finishv : finish.val =
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish := by
    rw [hfinishv, castStart, lengthv, startv, IpSpec.Fragment.finish,
      piece6_length _ _ _ (by rw [octets_length]; exact inside)]
    simp [IpSpec.piece6]
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.rem_spec (x := length) (y := 8#usize) (by simp))
  have remv : (i5 != 0#usize) = decide ((at_.limit.val - (fp.val + 8)) % 8 ≠ 0) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, u_eq, hi5v, lengthv, decide_eq_true_eq]
    simp
  obtain ⟨nh, hnh, hnhv⟩ := byte_at_spec sl fp
  refine ⟨sl, two, eight, finish, nh, hv, twov, eightv, finishv,
    by rw [hnhv, hv]; rfl, ?_⟩
  have finSmall : finish.val ≤ 65535 + 65535 := by
    rw [hfinishv, castStart, lengthv, startv]
    have : IpSpec.fragOffset (octets (bytes packet)) fp.val < 8192 := by rw [← offv]; exact offlt
    omega
  have c1 : ((decide (word &&& 1#u16 = 1#u16) && i5 != 0#usize) = true) ↔
      (IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
        (at_.limit.val - (fp.val + 8)) % 8 ≠ 0) := by
    rw [remv]; simp [morev]
  have emtuv : ∀ x : Usize, x.val ≤ 65535 + 65535 → ∃ y, 40#u64 + UScalar.cast .U64 x = ok y ∧
      ((y > UScalar.cast .U64 s.config.emtu6) ↔ s.config.emtu6.val < 40 + x.val) := by
    intro x hx
    have cx : (UScalar.cast .U64 x).val = x.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
    obtain ⟨y, hy, hyv⟩ := ok_of_spec (U64.add_spec (x := 40#u64) (y := UScalar.cast .U64 x)
      (by rw [cx]; scalar_tac))
    refine ⟨y, hy, ?_⟩
    rw [gt_iff_lt, UScalar.lt_equiv, U32.cast_U64_val_eq, hyv, cx]
    simp
  obtain ⟨y8, hy8, hy8v⟩ := emtuv finish finSmall
  unfold reassembly6.Ip.fragment6
  simp only [hsl, bind_ok, htwo, hword, hi1, lift, hstart, height, hlength, hfinish, hi5]
  by_cases a1 : IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
      (at_.limit.val - (fp.val + 8)) % 8 ≠ 0
  · rw [ite_eq_left (c1.mpr a1), ite_eq_left a1]
  rw [ite_eq_right (mt c1.mp a1), ite_eq_right a1]
  by_cases o : IpSpec.fragOffset (octets (bytes packet)) fp.val = 0
  · have o' : UScalar.cast .U32 i1 = 0#u32 := UScalar.eq_of_val_eq (by rw [offv, o]; rfl)
    obtain ⟨sub40, hsub40, hsub40v⟩ := ok_of_spec
      (Usize.sub_spec (x := fp) (y := 40#usize) (by simp; omega))
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec
      (Usize.add_spec (x := sub40) (y := finish) (by scalar_tac))
    have big : (i6 > 65535#usize) ↔ 65535 < fp.val - 40 + finish.val := by
      rw [gt_iff_lt, UScalar.lt_equiv, hi6v, hsub40v.1]; simp
    simp only [o', ↓reduceIte, hsub40, bind_ok, hi6, o]
    by_cases b : 65535 < fp.val - 40 + finish.val
    · rw [ite_eq_left (big.mpr b), ite_eq_left b]
    rw [ite_eq_right (mt big.mp b), ite_eq_right b]
    by_cases more : IpSpec.fragMore (octets (bytes packet)) fp.val = true
    · simp only [morev.mpr more, ↓reduceIte, more]
      congr 1
      funext hb
      by_cases hbt : hb = true
      · simp only [hbt, ↓reduceIte, hy8, bind_ok]
        by_cases e : s.config.emtu6.val < 40 + finish.val
        · rw [ite_eq_left (hy8v.mpr e), ite_eq_left e]
        · rw [ite_eq_right (mt hy8v.mp e), ite_eq_right e]
      · simp only [hbt, ↓reduceIte, Bool.false_eq_true]
    · have nm : ¬ (word &&& 1#u16 = 1#u16) := fun h => more (morev.mp h)
      simp only [nm, ↓reduceIte, more, Bool.false_eq_true, hnh, bind_ok, afterFragment]
  · have o' : ¬ (UScalar.cast .U32 i1 = 0#u32) := fun h => o (by rw [← offv, h]; rfl)
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec
      (Usize.add_spec (x := 0#usize) (y := finish) (by scalar_tac))
    have big : (i6 > 65535#usize) ↔ 65535 < 0 + finish.val := by
      rw [gt_iff_lt, UScalar.lt_equiv, hi6v]; simp
    simp only [o', ↓reduceIte, bind_ok, hi6, o]
    by_cases b : 65535 < 0 + finish.val
    · rw [ite_eq_left (big.mpr b), ite_eq_left b]
    rw [ite_eq_right (mt big.mp b), ite_eq_right b, hy8, bind_ok]
    by_cases e : s.config.emtu6.val < 40 + finish.val
    · rw [ite_eq_left (hy8v.mpr e), ite_eq_left e]
    · rw [ite_eq_right (mt hy8v.mp e), ite_eq_right e]

/-- The walk at a Fragment header: what the walk says of `p` from where
`at_` stands. -/
def WalkedFragment (cfg : IpSpec.Config) (p : List UInt8) (at_ : receive6.Walking)
    (fp field : Usize) : Prop :=
  IpSpec.walkFrom cfg p at_.limit.val at_.nh.val at_.position.val at_.field.val
    (firstOf at_.order) = .fragment fp.val field.val

/-- A Fragment header lies after the walk's position, ends within the
packet, and is named by an octet before it. -/
theorem WalkedFragment.bounds {cfg : IpSpec.Config} {p : List UInt8} {at_ : receive6.Walking}
    {fp field : Usize} (h : WalkedFragment cfg p at_ fp field) (before : at_.field.val < at_.position.val) :
    at_.position.val ≤ fp.val ∧ field.val < fp.val ∧ fp.val + 8 ≤ at_.limit.val :=
  IpSpec.Reassembly6.walk_fragment cfg p at_.limit.val _ _ _ _ _ _ before h

/-- A Fragment header is reached only in a packet whose Payload Length
fits 16 bits (RFC 2675 3: a Jumbo packet has no Fragment header). -/
theorem WalkedFragment.short {cfg : IpSpec.Config} {p : List UInt8} {limit : Nat} {mc : Bool} :
    ∀ (fuel nh position field : Nat) (first : Bool) {fp f : Nat},
      IpSpec.walk cfg p limit mc fuel nh position field first = .fragment fp f →
      IpSpec.payloadLength6 p ≤ 65535 := by
  intro fuel
  induction fuel with
  | zero =>
    intro nh position field first fp f h
    simp only [IpSpec.walk] at h
    cases h
  | succ fuel ih =>
    intro nh position field first fp f h
    simp only [IpSpec.walk] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | omega
      | exact ih _ _ _ _ h

theorem piece6_more (p : List UInt8) (limit fp : Nat) :
    (IpSpec.piece6 p limit fp).more = IpSpec.fragMore p fp := rfl

/-- At a Fragment header with offset zero and M clear, within 65,535 octets
of payload, every spec result is the result of going on after the header:
`atomic` is the only case that applies (`unaligned` needs M, `tooLong` the
excess, `headless` M, and every queueing case a fragment that is not a whole
packet). -/
theorem receive6_atomic_inv {cfg : IpSpec.Config} {s mid : IpSpec.Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool} {fp f : Nat}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented mid)
    (walked : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (whole : IpSpec.fragOffset p fp = 0 ∧ IpSpec.fragMore p fp = false)
    (short : fp - 40 + (IpSpec.piece6 p limit fp).finish ≤ 65535) :
    IpSpec.Receive6 cfg s p limit (IpSpec.fragNext p fp) (fp + 8) fp false lm true mid := by
  cases h
  all_goals (try simp_all [IpSpec.Queueable, IpSpec.Aligned, piece6_more])
  all_goals omega

/-- RFC 8200 4.5, RFC 6946 3 (`Receive6.atomic`): a Fragment header with
offset zero and M clear, within 65,535 octets of payload, makes the packet a
whole one; the walk goes on after the header, with the engine unchanged and
nothing released. -/
theorem fragment6_atomic {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (p0 : List UInt8) (lm : Bool)
    (packet : B) (at_ : receive6.Walking) (fp field : Usize) (released : receive6.Released S)
    (w : Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at_)
    (walked : WalkedFragment (conf s.config Q S F H) (octets (bytes packet)) at_ fp field)
    (whole : IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 ∧
      IpSpec.fragMore (octets (bytes packet)) fp.val = false)
    (short : fp.val - 40 +
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish ≤ 65535) :
    ∃ at', reassembly6.Ip.fragment6 inst s packet at_ fp field released =
        ok (receive6.Next6.Again packet at' released, s) ∧
      at'.limit = at_.limit ∧ at_.position.val < at'.position.val ∧
      Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at' := by
  obtain ⟨posFp, fieldFp, room⟩ := walked.bounds w.before
  have inside : at_.limit.val ≤ (bytes packet).length := by
    have := w.inside; rwa [octets_length] at this
  have small : at_.limit.val ≤ 40 + 65535 := by
    have := WalkedFragment.short (cfg := conf s.config Q S F H) _ _ _ _ _ walked
    have := w.limit; omega
  obtain ⟨sl, two, eight, finish, nh, hv, twov, eightv, finishv, nhv, run⟩ :=
    fragment6_front bytes laws s packet at_ fp field released room inside small
      (by have := w.header; omega)
  have header := w.header
  refine ⟨afterFragment at_ nh eight fp, ?_, rfl, by simp only [afterFragment]; omega, ?_⟩
  · rw [run, ite_eq_right (by simp [whole]), ite_eq_right (by rw [finishv]; simp [whole]; omega),
      ite_eq_left whole.1, ite_eq_right (by simp [whole])]
  · refine ⟨w.wf, w.addressed, w.inside, w.limit, by simp only [afterFragment]; omega,
      by simp only [afterFragment]; omega, fun mid h => w.into mid ?_, fun mid top => ?_⟩
    · unfold ReceiveAt afterFragment at h
      simp only [firstOf] at h
      rw [nhv, eightv] at h
      exact .atomic _ _ _ _ _ _ _ _ _ _ fp.val field.val walked whole h
    · have h := receive6_atomic_inv (w.back mid top) walked whole short
      unfold ReceiveAt afterFragment
      simp only [firstOf]
      rw [nhv, eightv]
      exact h

end Reassembly6

end IpRust

#print axioms IpRust.free_released_spec
#print axioms IpRust.walk6_drop
#print axioms IpRust.fragment6_front
#print axioms IpRust.receive6_atomic_inv
#print axioms IpRust.fragment6_atomic
