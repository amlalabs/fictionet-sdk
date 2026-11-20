import IpRustFrees
import IpRustKeep
import IpRustFragment4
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
what the walk reads, the header walked from follows the IPv6 header and
starts within the packet's limit, and the octet that named it comes before
it. -/
structure Walk6 (cfg : IpSpec.Config) (m : IpSpec.Machine) (p0 : List UInt8) (lm : Bool)
    (m1 : IpSpec.Machine) (p : List UInt8) (at_ : receive6.Walking) : Prop where
  wf : IpSpec.WellFormed6 p0
  addressed : IpSpec.Addressed6 cfg p0
  inside : at_.limit.val ≤ p.length
  limit : at_.limit.val = 40 + IpSpec.payloadLength6 p
  header : 40 ≤ at_.position.val
  before : at_.field.val < at_.position.val
  bounded : at_.position.val ≤ at_.limit.val
  into : ∀ mid, ReceiveAt cfg m1 p at_ mid → TopReceive cfg m p0 lm mid
  back : ∀ mid, TopReceive cfg m p0 lm mid → ReceiveAt cfg m1 p at_ mid
  /-- The octet that named the header walked from is octet 6 or later. -/
  six : 6 ≤ at_.field.val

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
      by simp only [afterFragment]; omega, by simp only [afterFragment]; omega,
      fun mid h => w.into mid ?_, fun mid top => ?_, by simp only [afterFragment]; omega⟩
    · unfold ReceiveAt afterFragment at h
      simp only [firstOf] at h
      rw [nhv, eightv] at h
      exact .atomic _ _ _ _ _ _ _ _ _ _ fp.val field.val walked whole h
    · have h := receive6_atomic_inv (w.back mid top) walked whole short
      unfold ReceiveAt afterFragment
      simp only [firstOf]
      rw [nhv, eightv]
      exact h

/-! ## The first fragment's headers (RFC 8200 4.5) -/

theorem u8_is (x : U8) (n : Nat) (y : U8) (hy : y.val = n) : x = y ↔ x.val = n := by
  rw [← hy]
  exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

/-- `byte_after p at_ k` is the octet `k` after `at_` as the spec reads it
(`byteAt`: zero past the end), for every `at_` and `k`: the Rust never forms
`at_ + k` past the end of the slice. -/
theorem byte_after_spec (p : Slice U8) (at_ k : Usize) :
    ∃ b, walk6.byte_after p at_ k = ok b ∧
      b.val = byteAt (octets p.val) (at_.val + k.val) := by
  have past : ∀ i, p.val.length ≤ i → byteAt (octets p.val) i = 0 := by
    intro i hi
    have : (octets p.val)[i]? = none := by
      rw [List.getElem?_eq_none_iff, octets_length]; exact hi
    simp [FictionetSpec.Ip.byteAt, this]
  have lv : (Slice.len p).val = p.val.length := Slice.len_val p
  have cap := Slice.length_ineq p
  unfold walk6.byte_after
  by_cases h1 : at_.val < p.val.length
  · rw [ite_eq_left ((UScalar.lt_equiv _ _).mpr (by rw [lv]; exact h1))]
    obtain ⟨d, hd, hdv⟩ := ok_of_spec
      (Usize.sub_spec (x := Slice.len p) (y := at_) (by rw [lv]; omega))
    have dv : d.val = p.val.length - at_.val := by rw [hdv.1, lv]
    simp only [hd, bind_ok]
    by_cases h2 : k.val < p.val.length - at_.val
    · rw [ite_eq_left ((UScalar.lt_equiv _ _).mpr (by rw [dv]; exact h2))]
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := k) (by omega))
      have iv : i.val = at_.val + k.val := by simpa using hiv
      obtain ⟨x, hx, hxv⟩ := ok_of_spec
        (Slice.index_usize_spec p i (by simp only [Slice.length]; omega))
      refine ⟨x, by simp only [hi, bind_ok, hx], ?_⟩
      have il : i.val < (octets p.val).length := by rw [octets_length]; omega
      have ip : i.val < p.val.length := by rw [octets_length] at il; exact il
      rw [← iv, hxv]
      simp only [FictionetSpec.Ip.byteAt, octets]
      rw [List.getElem?_map, List.getElem?_eq_getElem ip]
      simp [octet_toNat]
    · rw [ite_eq_right (fun h => h2 (by have := (UScalar.lt_equiv _ _).mp h; rw [dv] at this; exact this))]
      exact ⟨_, rfl, by rw [past _ (by omega)]; rfl⟩
  · rw [ite_eq_right (fun h => h1 (by have := (UScalar.lt_equiv _ _).mp h; rw [lv] at this; exact this))]
    exact ⟨_, rfl, by rw [past _ (by omega)]; rfl⟩

/-- The length `passed_header` gives a header the first-fragment walk passes
through: the Fragment header 8, AH `4 * (Payload Len + 2)`, the options and
Routing headers `8 * (Hdr Ext Len + 1)`, anything else 0. -/
theorem passed_header_spec (area : Slice U8) (nh : U8) (at_ : Usize) :
    ∃ size, walk6.passed_header area nh at_ = ok size ∧
      size.val = (if nh.val = 44 then 8
        else if nh.val = 51 then 4 * (byteAt (octets area.val) (at_.val + 1) + 2)
        else if nh.val = 0 ∨ nh.val = 43 ∨ nh.val = 60 then
          8 * (byteAt (octets area.val) (at_.val + 1) + 1)
        else 0) := by
  obtain ⟨b, hb, hbv⟩ := byte_after_spec area at_ 1#usize
  have one : (1#usize).val = 1 := rfl
  rw [one] at hbv
  have bl : b.val < 256 := by rw [hbv]; exact IpSpec.Reassembly6.byteAt_lt _ _
  have cb : (UScalar.cast .Usize b).val = b.val := U8.cast_Usize_val_eq b
  unfold walk6.passed_header
  by_cases h44 : nh.val = 44
  · rw [ite_eq_left ((u8_is nh 44 44#u8 rfl).mpr h44)]
    exact ⟨_, rfl, by simp [h44]⟩
  rw [ite_eq_right (fun h => h44 ((u8_is nh 44 44#u8 rfl).mp h))]
  by_cases h51 : nh.val = 51
  · rw [ite_eq_left ((u8_is nh 51 51#u8 rfl).mpr h51)]
    obtain ⟨j, hj, hjv⟩ := ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize b) (y := 2#usize) (by rw [cb]; scalar_tac))
    obtain ⟨k, hk, hkv⟩ := ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := j) (by rw [hjv, cb]; scalar_tac))
    refine ⟨k, by simp only [hb, bind_ok, lift, hj, hk], ?_⟩
    rw [hkv, hjv, cb, hbv]
    simp [h51]
  rw [ite_eq_right (fun h => h51 ((u8_is nh 51 51#u8 rfl).mp h))]
  by_cases hx : nh.val = 0 ∨ nh.val = 43 ∨ nh.val = 60
  · have hc : (((nh = 0#u8) || (nh = 43#u8)) || (nh = 60#u8)) = true := by
      rcases hx with h | h | h <;> simp [u_eq, h]
    rw [ite_eq_left hc]
    obtain ⟨j, hj, hjv⟩ := ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize b) (y := 1#usize) (by rw [cb]; scalar_tac))
    obtain ⟨k, hk, hkv⟩ := ok_of_spec
      (Usize.mul_spec (x := 8#usize) (y := j) (by rw [hjv, cb]; scalar_tac))
    refine ⟨k, by simp only [hb, bind_ok, lift, hj, hk], ?_⟩
    rw [hkv, hjv, cb, hbv]
    simp [h44, h51, hx]
  · have hc : ¬ (((nh = 0#u8) || (nh = 43#u8)) || (nh = 60#u8)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rw [u8_is nh 0 0#u8 rfl, u8_is nh 43 43#u8 rfl, u8_is nh 60 60#u8 rfl]
      tauto
    rw [ite_eq_right hc]
    exact ⟨_, rfl, by simp [h44, h51, hx]⟩

theorem byteAt_slice_rest (l : List UInt8) (a i : Nat) :
    byteAt (FictionetSpec.Ip.slice l a (l.length - a)) i = byteAt l (a + i) := by
  have e : FictionetSpec.Ip.slice l a (l.length - a) = l.drop a := by
    simp [FictionetSpec.Ip.slice]
  rw [e]
  simp [byteAt, List.getElem?_drop]

/-- `upper_header_size` is the spec's `upperHeaderSize` of the octets from
`at_` on (RFC 9293 3.1 Data Offset, RFC 768, RFC 4443, RFC 4303 2, RFC 791
3.1, RFC 8200 3): the configuration names no other length. -/
theorem upper_header_size_spec (c : config.Config) (Q S F H : Usize) (area : Slice U8) (nh : U8)
    (at_ : Usize) :
    ∃ u, walk6.upper_header_size area nh at_ = ok u ∧
      u.val = FictionetSpec.Ip.upperHeaderSize
        (IpSpec.Interface.protocolConfig6 (conf c Q S F H)) nh.val
        (FictionetSpec.Ip.slice (octets area.val) at_.val ((octets area.val).length - at_.val)) := by
  have b0 := byteAt_slice_rest (octets area.val) at_.val 0
  have b12 := byteAt_slice_rest (octets area.val) at_.val 12
  simp only [Nat.add_zero] at b0
  generalize FictionetSpec.Ip.slice (octets area.val) at_.val ((octets area.val).length - at_.val) = rest
    at b0 b12 ⊢
  unfold walk6.upper_header_size
  by_cases h6 : nh.val = 6
  · rw [ite_eq_left ((u8_is nh 6 6#u8 rfl).mpr h6)]
    obtain ⟨b, hb, hbv⟩ := byte_after_spec area at_ 12#usize
    obtain ⟨t, ht, htv⟩ := ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b) (y := 4#i32) (by decide) (by decide))
    have tv : t.val = b.val / 16 := by rw [htv.1, Nat.shiftRight_eq_div_pow]; rfl
    have bl : b.val < 256 := by rw [hbv]; exact IpSpec.Reassembly6.byteAt_lt _ _
    have ct : (UScalar.cast .Usize t).val = t.val := U8.cast_Usize_val_eq t
    obtain ⟨o, ho, hov⟩ := ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := UScalar.cast .Usize t) (by rw [ct, tv]; scalar_tac))
    have ov : o.val = 4 * (byteAt rest 12 / 16) := by
      rw [hov, ct, tv, hbv, show (12#usize).val = 12 from rfl, b12]; simp
    simp only [hb, bind_ok, ht, lift, ho]
    refine ⟨if o > 20#usize then o else 20#usize, by split <;> rfl, ?_⟩
    simp only [FictionetSpec.Ip.upperHeaderSize, h6, ↓reduceIte]
    split
    · rename_i g; have := (UScalar.lt_equiv _ _).mp g; simp at this; omega
    · rename_i g
      have : ¬ 20 < o.val := fun h => g ((UScalar.lt_equiv _ _).mpr (by simpa using h))
      simp; omega
  rw [ite_eq_right (fun h => h6 ((u8_is nh 6 6#u8 rfl).mp h))]
  by_cases h8 : nh.val = 17 ∨ nh.val = 50 ∨ nh.val = 58
  · have hc : (((nh = 17#u8) || (nh = 50#u8)) || (nh = 58#u8)) = true := by
      rcases h8 with h | h | h <;> simp [u_eq, h]
    rw [ite_eq_left hc]
    refine ⟨_, rfl, ?_⟩
    simp only [FictionetSpec.Ip.upperHeaderSize, IpSpec.Interface.protocolConfig6, conf]
    rcases h8 with h | h | h <;> simp [h]
  have hc : ¬ (((nh = 17#u8) || (nh = 50#u8)) || (nh = 58#u8)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [u8_is nh 17 17#u8 rfl, u8_is nh 50 50#u8 rfl, u8_is nh 58 58#u8 rfl]
    tauto
  rw [ite_eq_right hc]
  by_cases h4 : nh.val = 4
  · rw [ite_eq_left ((u8_is nh 4 4#u8 rfl).mpr h4)]
    obtain ⟨b, hb, hbv⟩ := byte_at_spec area at_
    have bl : b.val < 256 := by rw [hbv]; exact IpSpec.Reassembly6.byteAt_lt _ _
    have av : (b &&& 15#u8).val = b.val % 16 := by
      rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have ct : (UScalar.cast .Usize (b &&& 15#u8)).val = b.val % 16 := by
      rw [U8.cast_Usize_val_eq, av]
    obtain ⟨o, ho, hov⟩ := ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := UScalar.cast .Usize (b &&& 15#u8))
        (by rw [ct]; scalar_tac))
    have ov : o.val = 4 * (byteAt rest 0 % 16) := by rw [hov, ct, hbv, b0]; simp
    simp only [hb, bind_ok, lift, ho]
    refine ⟨if o > 20#usize then o else 20#usize, by split <;> rfl, ?_⟩
    simp only [FictionetSpec.Ip.upperHeaderSize, h4]
    simp only [show ¬ (4 = 6) from by decide, show ¬ (4 = 17 ∨ 4 = 50) from by decide,
      show ¬ (4 = 58) from by decide, ↓reduceIte]
    split
    · rename_i g; have := (UScalar.lt_equiv _ _).mp g; simp at this; omega
    · rename_i g
      have : ¬ 20 < o.val := fun h => g ((UScalar.lt_equiv _ _).mpr (by simpa using h))
      simp; omega
  rw [ite_eq_right (fun h => h4 ((u8_is nh 4 4#u8 rfl).mp h))]
  by_cases h41 : nh.val = 41
  · rw [ite_eq_left ((u8_is nh 41 41#u8 rfl).mpr h41)]
    refine ⟨_, rfl, ?_⟩
    simp [FictionetSpec.Ip.upperHeaderSize, h41]
  rw [ite_eq_right (fun h => h41 ((u8_is nh 41 41#u8 rfl).mp h))]
  refine ⟨_, rfl, ?_⟩
  simp only [FictionetSpec.Ip.upperHeaderSize, IpSpec.Interface.protocolConfig6, conf]
  simp only [not_or] at h8
  simp [h6, h8, h4, h41]

/-- One header of the first-fragment walk, against one step of the spec's
`firstHeaderEnd`: done with the spec's answer, or the next header with the
spec walking on from it. -/
theorem header_step_spec (c : config.Config) (Q S F H : Usize) (p : Slice U8) (limit : Usize)
    (nh : U8) (at_ : Usize) (hl : limit.val ≤ p.val.length) (small : limit.val ≤ 65575)
    (hat : at_.val ≤ limit.val) (fuel : Nat) :
    ∃ hs, walk6.header_step p limit nh at_ = ok hs ∧
      match hs with
      | .Done b => (IpSpec.firstHeaderEnd (conf c Q S F H) (octets p.val) limit.val (fuel + 1)
          nh.val at_.val).isSome = b
      | .Next nh' pos => pos.val ≤ limit.val ∧
          IpSpec.firstHeaderEnd (conf c Q S F H) (octets p.val) limit.val (fuel + 1) nh.val at_.val =
            IpSpec.firstHeaderEnd (conf c Q S F H) (octets p.val) limit.val fuel nh'.val pos.val := by
  have umax : 4294967295 ≤ Usize.max := by scalar_tac
  unfold walk6.header_step
  have np : ¬ at_ > limit := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
  rw [ite_eq_right np]
  have np' : ¬ at_.val > limit.val := by omega
  simp only [IpSpec.firstHeaderEnd, np', ↓reduceIte]
  by_cases h59 : nh.val = 59
  · rw [ite_eq_left ((u8_is nh 59 59#u8 rfl).mpr h59)]
    exact ⟨_, rfl, by simp [h59]⟩
  rw [ite_eq_right (fun h => h59 ((u8_is nh 59 59#u8 rfl).mp h))]
  simp only [h59, ↓reduceIte]
  obtain ⟨size, hsize, hsizev⟩ := passed_header_spec p nh at_
  rw [hsize, bind_ok]
  have bb : byteAt (octets p.val) (at_.val + 1) < 256 := IpSpec.Reassembly6.byteAt_lt _ _
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := limit) (y := at_) hat)
  have dv : d.val = limit.val - at_.val := hdv.1
  by_cases ext : nh.val = 0 ∨ nh.val = 43 ∨ nh.val = 60 ∨ nh.val = 44 ∨ nh.val = 51
  · have nz : size.val ≠ 0 := by
      rw [hsizev]; split <;> (try split) <;> (try split) <;> omega
    rw [ite_eq_right (fun h => nz (by rw [h]; rfl)), ite_eq_left ext]
    have sizeEq : size.val = (if nh.val = 44 then 8 else if nh.val = 51 then
        4 * (byteAt (octets p.val) (at_.val + 1) + 2)
        else 8 * (byteAt (octets p.val) (at_.val + 1) + 1)) := by
      rw [hsizev]
      by_cases a : nh.val = 44 <;> by_cases b : nh.val = 51 <;> simp [a, b]
      omega
    simp only [hd, bind_ok]
    have gtv : ((d < 2#usize) || (d < size)) = true ↔
        (at_.val + 2 > limit.val ∨ at_.val + size.val > limit.val) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv, dv,
        show (2#usize).val = 2 from rfl]
      omega
    rw [← sizeEq]
    by_cases out : at_.val + 2 > limit.val ∨ at_.val + size.val > limit.val
    · rw [ite_eq_left (gtv.mpr out), ite_eq_left out]
      exact ⟨_, rfl, by simp⟩
    rw [ite_eq_right (mt gtv.mp out), ite_eq_right out]
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := size) (by omega))
    have jv : j.val = at_.val + size.val := by simpa using hjv
    by_cases a51 : nh.val = 51
    · rw [ite_eq_left ((u8_is nh 51 51#u8 rfl).mpr a51)]
      obtain ⟨r, hr, hrv⟩ := ok_of_spec (Usize.rem_spec (x := size) (y := 8#usize) (by simp))
      simp only [hr, bind_ok]
      have badv : ((size < 12#usize) || (r != 0#usize)) = true ↔
          (size.val < 12 ∨ size.val % 8 ≠ 0) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv, bne_iff_ne, ne_eq,
          u_eq, hrv]
        simp
      by_cases bad : size.val < 12 ∨ size.val % 8 ≠ 0
      · rw [ite_eq_left (badv.mpr bad), ite_eq_left ⟨a51, bad⟩]
        exact ⟨_, rfl, by simp⟩
      rw [ite_eq_right (mt badv.mp bad), ite_eq_right (fun h => bad h.2)]
      obtain ⟨b, hb, hbv⟩ := byte_at_spec p at_
      refine ⟨walk6.HeaderStep.Next b j, by simp only [hb, bind_ok, hj], by omega, ?_⟩
      rw [hbv, jv]
    · rw [ite_eq_right (fun h => a51 ((u8_is nh 51 51#u8 rfl).mp h)), ite_eq_right (fun h => a51 h.1)]
      obtain ⟨b, hb, hbv⟩ := byte_at_spec p at_
      refine ⟨walk6.HeaderStep.Next b j, by simp only [hb, bind_ok, hj], by omega, ?_⟩
      rw [hbv, jv]
  · have z : size.val = 0 := by
      rw [hsizev]; simp only [not_or] at ext; simp [ext]
    rw [ite_eq_left (UScalar.eq_of_val_eq (by rw [z]; rfl)), ite_eq_right ext]
    obtain ⟨area, harea, hareav, harealen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := limit } p
        (by simp [Slice.length]; omega))
    have harea' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
        { «end» := limit } = ok area := by simpa [core.slice.index.Slice.index] using harea
    obtain ⟨u, hu, huv⟩ := upper_header_size_spec c Q S F H area nh at_
    have rest : FictionetSpec.Ip.slice (octets area.val) at_.val ((octets area.val).length - at_.val) =
        FictionetSpec.Ip.slice (octets p.val) at_.val (limit.val - at_.val) := by
      have al : area.val.length = limit.val := by simpa [Slice.length] using harealen
      rw [octets_length, al, hareav]
      simp [FictionetSpec.Ip.slice, octets, List.slice, List.map_take,
        List.drop_take]
    rw [rest] at huv
    refine ⟨walk6.HeaderStep.Done (decide (u ≤ d)), by simp only [harea', bind_ok, hu, hd], ?_⟩
    simp only
    rw [← huv]
    by_cases le : at_.val + u.val ≤ limit.val
    · rw [ite_eq_left le]
      have : u ≤ d := (UScalar.le_equiv _ _).mpr (by rw [dv]; omega)
      simp [this]
    · rw [ite_eq_right le]
      have : ¬ u ≤ d := fun h => le (by have := (UScalar.le_equiv _ _).mp h; rw [dv] at this; omega)
      simp [this]

/-- `headers_end`'s loop with `left` steps to go after the one it takes,
against `firstHeaderEnd` with `left + 1` fuel. -/
theorem headers_end_loop_spec (c : config.Config) (Q S F H : Usize) (p : Slice U8)
    (limit : Usize) (hl : limit.val ≤ p.val.length) (small : limit.val ≤ 65575) :
    ∀ (fuel : Nat) (left : Usize) (nh : U8) (at_ : Usize), left.val = fuel → at_.val ≤ limit.val →
      walk6.headers_end_loop at_ p limit left nh =
        ok (IpSpec.firstHeaderEnd (conf c Q S F H) (octets p.val) limit.val (fuel + 1) nh.val
          at_.val).isSome
  | 0, left, nh, at_, hf, hat => by
    rw [walk6.headers_end_loop]
    obtain ⟨hs, hhs, hsv⟩ := header_step_spec c Q S F H p limit nh at_ hl small hat 0
    simp only [hhs, bind_ok]
    cases hs with
    | Done b => simp only at hsv; rw [hsv]
    | Next nh' pos' =>
      obtain ⟨-, e⟩ := hsv
      simp only
      rw [e]
      have z : left = 0#usize := UScalar.eq_of_val_eq (by rw [hf]; rfl)
      rw [ite_eq_left z]
      simp [IpSpec.firstHeaderEnd]
  | fuel + 1, left, nh, at_, hf, hat => by
    rw [walk6.headers_end_loop]
    obtain ⟨hs, hhs, hsv⟩ := header_step_spec c Q S F H p limit nh at_ hl small hat (fuel + 1)
    simp only [hhs, bind_ok]
    cases hs with
    | Done b => simp only at hsv; rw [hsv]
    | Next nh' pos' =>
      obtain ⟨le, e⟩ := hsv
      simp only
      rw [e]
      have nz : ¬ left = 0#usize := fun h => by rw [h] at hf; simp at hf
      rw [ite_eq_right nz]
      obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize)
        (by simp; omega))
      simp only [hl1, bind_ok]
      exact headers_end_loop_spec c Q S F H p limit hl small fuel l1 nh' pos'
        (by have := hl1v.1; simp at this; omega) le

/-- RFC 8200 4.5: `headers_included` is the spec's `headersIncluded`: the
offset-zero fragment holds every header through the upper-layer header. -/
theorem headers_included_spec (c : config.Config) (Q S F H : Usize) (p : Slice U8)
    (limit fp : Usize) (hl : limit.val ≤ p.val.length) (small : limit.val ≤ 65575)
    (room : fp.val + 8 ≤ limit.val) :
    walk6.headers_included p limit fp =
      ok (IpSpec.headersIncluded (conf c Q S F H) (octets p.val) limit.val fp.val) := by
  unfold walk6.headers_included walk6.headers_end
  have np : ¬ fp > limit := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
  rw [ite_eq_right np]
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := limit) (y := fp) (by omega))
  have short : ¬ d < 8#usize := fun h => by
    have := (UScalar.lt_equiv _ _).mp h; rw [hdv.1] at this; simp at this; omega
  obtain ⟨nh, hnh, hnhv⟩ := byte_at_spec p fp
  obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := fp) (y := 8#usize) (by scalar_tac))
  simp only [hd, bind_ok, short, ↓reduceIte, hnh, hat8]
  rw [headers_end_loop_spec c Q S F H p limit hl small limit.val limit nh at8 rfl
    (by simp at hat8v; omega)]
  simp only [IpSpec.headersIncluded, IpSpec.fragNext, hnhv]
  simp at hat8v
  rw [hat8v]

/-! ## The released rows, read directly -/

/-- The row `row` is on the slot chain and holds a reassembly whose key the
spec reads as `k`. -/
def RowKey {Q S F H : Usize} (s : engine.Ip B Q S F H) (row : Usize) (k : IpSpec.Key) : Prop :=
  row.val ∈ rowsOf s.slots s.slot_chain ∧
    ∃ r, s.slots.items.val[row.val]? = some (some r) ∧ key r.key = k

/-- The rows `released` records are distinct rows of the slot chain, at most
`S` of them, and the spec state the walk stands in is `m` with their
reassemblies removed in order (`Receive6.finish`'s `put key none`). -/
def Released6 {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (released : receive6.Released S) (m1 : IpSpec.Machine) : Prop :=
  released.count.val ≤ S.val ∧ (releasedRows released).Nodup ∧
    ∃ ks, List.Forall₂ (RowKey s) (releasedRows released) ks ∧
      m1 = ks.foldl (fun m k => m.put k none) m

/-- Nothing is released at the start of a walk. -/
theorem Released6.start {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine) :
    Released6 s m (receive6.Released.NONE S) m := by
  refine ⟨by simp [receive6.Released.NONE], by simp [releasedRows, receive6.Released.NONE],
    [], ?_, rfl⟩
  simp [releasedRows, receive6.Released.NONE]

/-- Freeing a held row: the spec removes its key, and every other row of the
chain keeps its key in the freed engine. -/
theorem free_one {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (row : Usize)
    (k : IpSpec.Key) (rk : RowKey s row k) :
    Frees s m row (m.put k none) ∧
      ∀ s1, FreedAt inst s row s1 → ∀ row' k', row' ≠ row → RowKey s row' k' →
        RowKey s1 row' k' := by
  obtain ⟨okS, xs, holdS, okF, inSlots, rin⟩ := rel.slots
  obtain ⟨mem, r, hr, hk⟩ := rk
  obtain ⟨p, hpr⟩ := List.mem_iff_getElem?.mp mem
  have rowsLen : (rowsOf s.slots s.slot_chain).length = xs.length := by
    simp [rowsOf, chainRows_length, holdS.length]
  have hpx : p < xs.length := by
    rw [← rowsLen]; exact (List.getElem?_eq_some_iff.mp hpr).1
  have len := inSlots.length_eq
  have hpm : p < m.slots.length := by omega
  have itemP : s.slots.items.val[row.val]? = some (some xs[p]) := by
    obtain ⟨r', hr', item⟩ := holdS.items p hpx
    rw [hpr] at hr'; cases hr'; exact item
  have rx : r = xs[p] := by rw [hr] at itemP; simpa using itemP
  have kp : m.slots[p].1 = k := by rw [slot_key bytes inSlots p hpx hpm, ← rx, hk]
  refine ⟨.inr ⟨p, k, hpr, by rw [List.getElem?_eq_getElem hpm]; simp [kp], rfl⟩, ?_⟩
  intro s1 freed row' k' ne rk'
  obtain ⟨c, l, ch, f, v, hc, le, run, rfl, hv⟩ := freed
  obtain ⟨fs, holdF, -, -⟩ := inSlots.get hpx hpm
  have rS : row.val < S.val := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp itemP
    have := s.slots.items.property
    omega
  have charge : engine.slot_storage inst.coreconvertAsRefSelfSliceU8Inst xs[p] = ok c := by
    unfold engine.Ip.slot_charge at hc
    rw [links_get_some s.slots row rS xs[p] itemP, bind_ok] at hc
    exact hc
  obtain ⟨l', ch', f', v', run', -, holdL, rowsL, -, -, -⟩ :=
    free_slot_spec inst s xs p hpx okS holdS okF fs holdF row hpr c charge le
  rw [run'] at run
  simp only [ok.injEq] at run
  have el : l' = l := by have := congrArg engine.Ip.slots run; simpa using this
  have ech : ch' = ch := by have := congrArg engine.Ip.slot_chain run; simpa using this
  subst el ech
  obtain ⟨mem', r1, hr1, hk1⟩ := rk'
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp mem'
  have hqx : q < xs.length := by rw [← rowsLen]; exact (List.getElem?_eq_some_iff.mp hq).1
  have qp : q ≠ p := by
    intro e; subst e; rw [hpr] at hq; exact ne (UScalar.eq_of_val_eq (Option.some.inj hq).symm)
  have itemQ : s.slots.items.val[row'.val]? = some (some xs[q]) := by
    obtain ⟨r', hr', item⟩ := holdS.items q hqx
    rw [hq] at hr'; cases hr'; exact item
  have r1x : r1 = xs[q] := by rw [hr1] at itemQ; simpa using itemQ
  obtain ⟨q', q'lt, atQ, exQ⟩ : ∃ q', ∃ h : q' < (xs.eraseIdx p).length,
      (rowsOf l' ch')[q']? = some row'.val ∧ (xs.eraseIdx p)[q'] = xs[q] := by
    have lenE := List.length_eraseIdx_of_lt hpx
    by_cases hqp : q < p
    · have h1 : q < (xs.eraseIdx p).length := by omega
      refine ⟨q, h1, ?_, ?_⟩
      · rw [rowsL, List.getElem?_eraseIdx, ite_eq_left hqp]; exact hq
      · have e := List.getElem?_eraseIdx (l := xs) (i := p) (j := q)
        rw [ite_eq_left hqp, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hqx] at e
        exact Option.some.inj e
    · have h1 : q - 1 < (xs.eraseIdx p).length := by omega
      have h2 : ¬ q - 1 < p := by omega
      refine ⟨q - 1, h1, ?_, ?_⟩
      · rw [rowsL, List.getElem?_eraseIdx, ite_eq_right h2, show q - 1 + 1 = q by omega]
        exact hq
      · have e := List.getElem?_eraseIdx (l := xs) (i := p) (j := q - 1)
        rw [ite_eq_right h2, show q - 1 + 1 = q by omega, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem hqx] at e
        exact Option.some.inj e
  obtain ⟨r2, hr2, item2⟩ := holdL.items q' q'lt
  rw [atQ] at hr2
  cases hr2
  refine ⟨List.mem_of_getElem? atQ, xs[q], ?_, by rw [← r1x, hk1]⟩
  rw [exQ] at item2
  exact item2

/-- A list relation kept by a change that keeps it on members. -/
theorem forall₂_imp_mem {α β : Type} {R R' : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      (∀ x ∈ xs, ∀ y, R x y → R' x y) → List.Forall₂ R' xs ys
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h t, f =>
    .cons (f _ (List.mem_cons_self) _ h)
      (forall₂_imp_mem t (fun x hx y r => f x (List.mem_cons_of_mem _ hx) y r))

/-- Distinct held rows with their keys are freed in order as `FreesAll`
says, to the spec state with those keys removed. -/
theorem frees_of_rows {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft) :
    ∀ (rows : List Usize) (ks : List IpSpec.Key) (s : engine.Ip B Q S F H) (m : IpSpec.Machine),
      Rel bytes s m → rows.Nodup → List.Forall₂ (RowKey s) rows ks →
      FreesAll inst s m rows (ks.foldl (fun m k => m.put k none) m) := by
  intro rows
  induction rows with
  | nil =>
    intro ks s m _ _ h
    cases h
    rfl
  | cons row rows ih =>
    intro ks s m rel nd h
    cases h with
    | cons rk rest =>
      rename_i k ks
      obtain ⟨fr, keep⟩ := free_one bytes inst s m rel row k rk
      refine ⟨m.put k none, fr, fun s1 freed => ?_⟩
      obtain ⟨s1', freed', rel1⟩ := frees_rel bytes inst s m rel row _ fr
      have e : s1' = s1 := by
        obtain ⟨-, -, -, -, -, -, -, r1, -, -⟩ := freed
        obtain ⟨-, -, -, -, -, -, -, r2, -, -⟩ := freed'
        rw [r1] at r2; simp only [ok.injEq] at r2; exact r2.symm
      subst e
      have nd' := List.nodup_cons.mp nd
      exact ih ks s1' (m.put k none) rel1 nd'.2
        (forall₂_imp_mem rest (fun x hx y r => keep s1' freed x y
          (by rintro rfl; exact nd'.1 hx) r))

/-- The released rows, read directly, are freed in order as `FreesAll` says. -/
theorem Released6.frees {Draft : Type} {Q S F H : Usize} {s : engine.Ip B Q S F H}
    {m m1 : IpSpec.Machine} {released : receive6.Released S}
    (h : Released6 s m released m1) (inst : buffer.Buffer B Draft) (rel : Rel bytes s m) :
    FreesAll inst s m (releasedRows released) m1 := by
  obtain ⟨-, nd, ks, rows, rfl⟩ := h
  exact frees_of_rows bytes inst _ ks s m rel nd rows

/-! ## The spec state the walk stands in -/


/-- Removing the keys `ks` in order keeps everything but the slots, and the
slots lose exactly those keys. -/
theorem fold_put_none (ks : List IpSpec.Key) (m : IpSpec.Machine) :
    ks.foldl (fun m k => m.put k none) m =
      { m with slots := m.slots.filter (fun e => decide (e.1 ∉ ks)) } := by
  induction ks generalizing m with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons, ih]
    simp only [IpSpec.Machine.put_eq, List.append_nil, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro e _
    by_cases h1 : e.1 = k <;> by_cases h2 : e.1 ∈ ks <;> simp [h1, h2]

set_option linter.unusedSimpArgs false in
theorem lookup_filter (l : List (IpSpec.Key × IpSpec.Reassembly)) (ks : List IpSpec.Key)
    (k : IpSpec.Key) :
    ((l.filter (fun e => decide (e.1 ∉ ks))).find? (fun e => e.1 == k)).map (·.2) =
      if k ∈ ks then none else (l.find? (fun e => e.1 == k)).map (·.2) := by
  induction l with
  | nil => split <;> rfl
  | cons e l ih =>
    rw [List.filter_cons]
    by_cases he : e.1 ∈ ks
    · rw [ite_eq_right (by simp [he]), ih]
      by_cases hk : k ∈ ks
      · rw [ite_eq_left hk, ite_eq_left hk]
      · have ne : (e.1 == k) = false := by
          simp only [beq_eq_false_iff_ne]; rintro rfl; exact hk he
        rw [ite_eq_right hk, ite_eq_right hk]
        simp only [List.find?_cons, ne]
    · rw [ite_eq_left (by simp [he])]
      by_cases ek : e.1 = k
      · have eq : (e.1 == k) = true := by simp [ek]
        have hk : k ∉ ks := by rw [← ek]; exact he
        rw [ite_eq_right hk]
        simp only [List.find?_cons, eq]
      · have ne : (e.1 == k) = false := by simpa using ek
        simp only [List.find?_cons, ne]
        exact ih

/-- A key the spec state lost is looked up as absent; any other as before. -/
theorem lookup_fold (ks : List IpSpec.Key) (m : IpSpec.Machine) (k : IpSpec.Key) :
    (ks.foldl (fun m k => m.put k none) m).lookup k = if k ∈ ks then none else m.lookup k := by
  rw [fold_put_none]
  exact lookup_filter m.slots ks k

/-- Removing distinct keys that the slots hold, once each, removes that many
slots. -/
theorem length_filter_keys :
    ∀ (ks : List IpSpec.Key) (l : List (IpSpec.Key × IpSpec.Reassembly)),
      (l.map Prod.fst).Nodup → ks.Nodup → (∀ k ∈ ks, k ∈ l.map Prod.fst) →
      (l.filter (fun e => decide (e.1 ∉ ks))).length + ks.length = l.length
  | [], l, _, _, _ => by simp
  | k :: ks, l, nd, ndk, sub => by
    have nk := List.nodup_cons.mp ndk
    have eq : l.filter (fun e => decide (e.1 ∉ k :: ks)) =
        (l.filter (fun e => e.1 != k)).filter (fun e => decide (e.1 ∉ ks)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases h1 : e.1 = k <;> by_cases h2 : e.1 ∈ ks <;> simp [h1, h2]
    obtain ⟨p, hp, hpk⟩ := List.getElem_of_mem (sub k (List.mem_cons_self))
    have hpl : p < l.length := by simpa using hp
    have hpk' : l[p].1 = k := by simpa using hpk
    have er : l.filter (fun e => e.1 != k) = l.eraseIdx p := by
      rw [← hpk']; exact filter_key_eraseIdx l p hpl nd
    have nd' : ((l.filter (fun e => e.1 != k)).map Prod.fst).Nodup :=
      nd.sublist ((List.filter_sublist).map _)
    have sub' : ∀ k' ∈ ks, k' ∈ (l.filter (fun e => e.1 != k)).map Prod.fst := by
      intro k' hk'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (sub k' (List.mem_cons_of_mem _ hk'))
      refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
      simp only [bne_iff_ne, ne_eq]
      intro h
      exact nk.1 (h ▸ hk')
    have ih := length_filter_keys ks _ nd' nk.2 sub'
    rw [eq, List.length_cons]
    rw [er, List.length_eraseIdx_of_lt hpl] at ih
    rw [er]
    omega

/-- Under `Rel`, a row with its key is at a position of the slot chain whose
spec slot has that key. -/
theorem rowKey_pos {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {row : Usize} {k : IpSpec.Key} (rk : RowKey s row k) :
    ∃ p, ∃ hp : p < m.slots.length, (rowsOf s.slots s.slot_chain)[p]? = some row.val ∧
      m.slots[p].1 = k := by
  obtain ⟨okS, xs, holdS, okF, inSlots, rin⟩ := rel.slots
  obtain ⟨mem, r, hr, hk⟩ := rk
  obtain ⟨p, hpr⟩ := List.mem_iff_getElem?.mp mem
  have rowsLen : (rowsOf s.slots s.slot_chain).length = xs.length := by
    simp [rowsOf, chainRows_length, holdS.length]
  have hpx : p < xs.length := by rw [← rowsLen]; exact (List.getElem?_eq_some_iff.mp hpr).1
  have hpm : p < m.slots.length := by have := inSlots.length_eq; omega
  obtain ⟨r', hr', item⟩ := holdS.items p hpx
  rw [hpr] at hr'; cases hr'
  have rx : r = xs[p] := by rw [hr] at item; simpa using item
  exact ⟨p, hpm, hpr, by rw [slot_key bytes inSlots p hpx hpm, ← rx, hk]⟩

/-- The released keys are distinct keys of `m`'s slots, and `m1` has the
others: as many fewer slots as rows were released. -/
theorem Released6.keys {Q S F H : Usize} {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine}
    {released : receive6.Released S} (rel : Rel bytes s m) (h : Released6 s m released m1) :
    ∃ ks, List.Forall₂ (RowKey s) (releasedRows released) ks ∧
      m1 = ks.foldl (fun m k => m.put k none) m ∧
      m1.slots.length + released.count.val = m.slots.length := by
  obtain ⟨cnt, nd, ks, rows, rfl⟩ := h
  refine ⟨ks, rows, rfl, ?_⟩
  have lenR : (releasedRows released).length = released.count.val := by
    simp [releasedRows]
    have := released.rows.property
    omega
  have lenK : ks.length = released.count.val := by rw [← rows.length_eq, lenR]
  -- Each key is a slot's, and distinct rows give distinct keys.
  have pos : ∀ row k, RowKey s row k → ∃ p, ∃ hp : p < m.slots.length,
      (rowsOf s.slots s.slot_chain)[p]? = some row.val ∧ m.slots[p].1 = k :=
    fun row k rk => rowKey_pos bytes rel rk
  have sub : ∀ k ∈ ks, k ∈ m.slots.map Prod.fst := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have hir : i < (releasedRows released).length := by rw [rows.length_eq]; exact hi
    obtain ⟨p, hp, -, kp⟩ := pos _ _ (rows.get hir hi)
    exact List.mem_map.mpr ⟨m.slots[p], List.getElem_mem hp, kp⟩
  have ndk : ks.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ e
    simp only [List.get_eq_getElem] at e
    have hir : i < (releasedRows released).length := by rw [rows.length_eq]; exact hi
    have hjr : j < (releasedRows released).length := by rw [rows.length_eq]; exact hj
    obtain ⟨p, hp, hpr, kp⟩ := pos _ _ (rows.get hir hi)
    obtain ⟨q, hq, hqr, kq⟩ := pos _ _ (rows.get hjr hj)
    have pq : p = q := by
      have d := rel.distinct
      unfold IpSpec.SlotsDistinct at d
      rw [List.nodup_iff_injective_get] at d
      have := @d ⟨p, by simpa using hp⟩ ⟨q, by simpa using hq⟩ (by simp [kp, kq, e])
      simpa using this
    subst pq
    rw [hpr] at hqr
    have rr := Option.some.inj hqr
    have := List.nodup_iff_injective_get.mp nd (a₁ := ⟨i, hir⟩) (a₂ := ⟨j, hjr⟩)
      (by simp only [List.get_eq_getElem]; exact UScalar.eq_of_val_eq rr)
    simpa using this
  rw [fold_put_none]
  have := length_filter_keys ks m.slots rel.distinct ndk sub
  simp only
  omega

/-! ## The row of a key -/

/-- The spec's view of reassembly keys tells keys apart. -/
theorem key_inj {a b : engine.Key} (h : key a = key b) : a = b := by
  cases a with
  | V4 s d p i =>
    cases b with
    | V4 s' d' p' i' => exact (key_v4_eq h.symm).symm
    | V6 s' d' i' => simp [key] at h
  | V6 s d i =>
    cases b with
    | V4 s' d' p' i' => simp [key] at h
    | V6 s' d' i' =>
      simp only [key, IpSpec.Key.v6.injEq] at h
      obtain ⟨hs, hd, hi⟩ := h
      rw [a16_inj hs, a16_inj hd, UScalar.eq_of_val_eq hi]

/-- `slot_of` with any key finds no row exactly when the spec has no
reassembly of that key, and otherwise the row of the spec's reassembly. -/
theorem slot_of_any {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (xs : List (engine.Reassembly B))
    (okS : LinksOk s.slots [s.slot_chain]) (holdS : ChainHolds s.slots s.slot_chain xs)
    (inSlots : List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
      Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) xs m.slots)
    (k : engine.Key) :
    ∃ found, reassembly.Ip.slot_of inst s k = ok found ∧
      ((found = types.END ∧ m.lookup (key k) = none) ∨
        ∃ p, ∃ hp : p < xs.length, ∃ hpm : p < m.slots.length,
          (rowsOf s.slots s.slot_chain)[p]? = some found.val ∧
          xs[p].key = k ∧ m.slots[p].1 = key k ∧ m.lookup (key k) = some m.slots[p].2) := by
  classical
  obtain ⟨found, hfound, where_⟩ := slot_of_spec inst s xs okS holdS k
  refine ⟨found, hfound, ?_⟩
  have len := inSlots.length_eq
  rcases where_ with ⟨rfl, absent⟩ | ⟨p, hp, hrow, hkey, before⟩
  · refine .inl ⟨rfl, ?_⟩
    simp only [IpSpec.Machine.lookup, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
    intro e he same
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hjx : j < xs.length := by rw [len]; exact hj
    rw [slot_key bytes inSlots j hjx hj] at same
    exact absent _ (List.getElem_mem hjx) (key_inj same)
  · have hpm : p < m.slots.length := by rw [← len]; exact hp
    have kp : m.slots[p].1 = key k := by rw [slot_key bytes inSlots p hp hpm, hkey]
    refine .inr ⟨p, hp, hpm, hrow, hkey, kp, ?_⟩
    have find : m.slots.find? (fun e => e.1 == key k) = some m.slots[p] := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp [kp], m.slots.take p, m.slots.drop (p + 1), ?_, ?_⟩
      · rw [← List.drop_eq_getElem_cons hpm, List.take_append_drop]
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        have hjp : j < p := by simp at hj; omega
        rw [List.getElem_take]
        have hjx : j < xs.length := by omega
        rw [slot_key bytes inSlots j hjx (by omega)]
        simp only [Bool.not_eq_true']
        rw [beq_eq_false_iff_ne]
        intro same
        exact before j hjp (key_inj same)
    simp [IpSpec.Machine.lookup, find]

/-- `Released::holds`: whether `row` is one of the released rows. -/
theorem holds_spec {S : Usize} (released : receive6.Released S) (cnt : released.count.val ≤ S.val)
    (row : Usize) :
    receive6.Released.holds released row = ok (decide (row ∈ releasedRows released)) := by
  have len : released.rows.val.length = S.val := released.rows.property
  have loop : ∀ (n : Nat) (i : Usize) (found : Bool), i.val + n = released.count.val →
      receive6.Released.holds_loop released row i found =
        ok (found || decide (row ∈ (releasedRows released).drop i.val)) := by
    intro n
    induction n with
    | zero =>
      intro i found hi
      rw [receive6.Released.holds_loop]
      have stop : ¬ i < released.count := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
      rw [ite_eq_right stop]
      have e : (releasedRows released).drop i.val = [] := by simp [releasedRows]; omega
      simp [e]
    | succ n ih =>
      intro i found hi
      rw [receive6.Released.holds_loop]
      have go : i < released.count := (UScalar.lt_equiv _ _).mpr (by omega)
      have iS : i < S := (UScalar.lt_equiv _ _).mpr (by omega)
      have inside : i.val < released.rows.length := by simp only [Array.length]; omega
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec released.rows i inside)
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      rw [ite_eq_left go, ite_eq_left iS]
      simp only [hx, bind_ok, hi1]
      rw [ih i1 _ (by simp at hi1v; omega)]
      have e : (releasedRows released).drop i.val =
          x :: (releasedRows released).drop (i.val + 1) := by
        unfold releasedRows
        rw [take_count_drop_cons _ _ _ (by omega) (by omega), hxv]
      simp only [hi1v, show (1#usize).val = 1 from rfl, e, List.mem_cons]
      by_cases h : row = x
      · simp [h]
      · have h' : ¬ x = row := fun e => h e.symm
        simp [h, h']
  rw [receive6.Released.holds, loop released.count.val 0#usize false (by simp)]
  simp

/-- Every row the walk released is a row of the slot chain, so below `S`. -/
theorem released_row_lt {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {row : Usize} {k : IpSpec.Key} (rk : RowKey s row k) :
    row.val < S.val := by
  obtain ⟨okS, -, -, -, -, -⟩ := rel.slots
  have rows1 : [s.slot_chain].flatMap (rowsOf s.slots) = rowsOf s.slots s.slot_chain := by simp
  have := okS.below row.val (by rw [rows1]; exact rk.1)
  have := okS.fresh
  omega

/-- `live_slot` in the walk's spec state `m1`: no live row exactly when `m1`
has no reassembly of the key (a released one counts as gone); otherwise the
row holds the reassembly `m1` has, its fragments held along their chain. -/
theorem live_slot_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rd : Released6 s m released m1) (k : engine.Key) :
    ∃ found, reassembly6.Ip.live_slot inst s k released = ok found ∧
      ((S.val ≤ found.val ∧ m1.lookup (key k) = none) ∨
        (found.val < S.val ∧ found ∉ releasedRows released ∧
          ∃ r e, s.slots.items.val[found.val]? = some (some r) ∧ r.key = k ∧
            m1.lookup (key k) = some e ∧
            ∃ fs, ChainHolds s.fragments r.fragments fs ∧ Arranged bytes r fs (key k, e) ∧
              (∀ f ∈ fs, FragmentIn bytes f) ∧ ReassemblyIn bytes r ∧ (key k, e) ∈ m.slots)) := by
  obtain ⟨ks, rows, m1eq, -⟩ := Released6.keys bytes rel rd
  obtain ⟨okS, xs, holdS, okF, inSlots, rin⟩ := rel.slots
  obtain ⟨found0, hfound, where_⟩ := slot_of_any bytes inst s m xs okS holdS inSlots k
  have endBig : types.END ≥ S := end_ge rel
  have endNot : types.END ∉ releasedRows released := by
    intro h
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h
    have rk := rows.get hi (by rw [← rows.length_eq]; exact hi)
    simp only [List.get_eq_getElem] at rk
    rw [hie] at rk
    have := released_row_lt bytes rel rk
    have := (UScalar.le_equiv _ _).mp endBig
    omega
  unfold reassembly6.Ip.live_slot
  rw [hfound, bind_ok, holds_spec released rd.1 found0]
  rcases where_ with ⟨rfl, absent⟩ | ⟨p, hp, hpm, hrow, hkey, kp, look⟩
  · refine ⟨types.END, by simp [endNot], .inl ⟨(UScalar.le_equiv _ _).mp endBig, ?_⟩⟩
    rw [m1eq, lookup_fold]
    split <;> simp [absent]
  · obtain ⟨r, hr, item⟩ := holdS.items p hp
    rw [hrow] at hr
    cases hr
    have rk0 : RowKey s found0 (key k) :=
      ⟨List.mem_of_getElem? hrow, xs[p], item, by rw [hkey]⟩
    by_cases mem : found0 ∈ releasedRows released
    · -- A released row: its key is gone from `m1`.
      refine ⟨types.END, by simp [mem], .inl ⟨(UScalar.le_equiv _ _).mp endBig, ?_⟩⟩
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem mem
      have hik : i < ks.length := by rw [← rows.length_eq]; exact hi
      have rk := rows.get hi hik
      simp only [List.get_eq_getElem] at rk
      rw [hie] at rk
      have same : ks[i] = key k := by
        obtain ⟨-, r1, h1, k1⟩ := rk
        rw [item] at h1
        cases h1
        rw [← k1, hkey]
      rw [m1eq, lookup_fold, ite_eq_left (by rw [← same]; exact List.getElem_mem hik)]
    · -- A live row: its key is not among the released ones.
      have notK : key k ∉ ks := by
        intro hk
        obtain ⟨i, hik, hie⟩ := List.getElem_of_mem hk
        have hi : i < (releasedRows released).length := by rw [rows.length_eq]; exact hik
        have rk := rows.get hi hik
        simp only [List.get_eq_getElem] at rk
        rw [hie] at rk
        obtain ⟨q, hq, hqr, kq⟩ := rowKey_pos bytes rel rk
        have pq : p = q := by
          have d := rel.distinct
          unfold IpSpec.SlotsDistinct at d
          rw [List.nodup_iff_injective_get] at d
          have := @d ⟨p, by simpa using hpm⟩ ⟨q, by simpa using hq⟩ (by simp [kp, kq])
          simpa using this
        subst pq
        rw [hrow] at hqr
        apply mem
        have e : (releasedRows released)[i] = found0 :=
          UScalar.eq_of_val_eq (Option.some.inj hqr).symm
        rw [← e]
        exact List.getElem_mem hi
      have below : found0.val < S.val := released_row_lt bytes rel rk0
      obtain ⟨fs, holdF, arr, inside⟩ := inSlots.get hp hpm
      simp only [List.get_eq_getElem] at holdF arr inside
      have eSlot : m.slots[p] = (key k, m.slots[p].2) := by
        rw [← kp]
      refine ⟨found0, by simp [mem], .inr ⟨below, mem, xs[p], m.slots[p].2, item, hkey, ?_, fs,
        holdF, ?_, inside, rin _ (List.getElem_mem hp), ?_⟩⟩
      · rw [m1eq, lookup_fold, ite_eq_right notK, look]
      · rw [← eSlot]; exact arr
      · rw [← eSlot]; exact List.getElem_mem hpm

/-! ## The arms of `fragment6` -/

/-- What every arm of `fragment6` takes: the engine `s` related to `m`, the
walk of `.packet6 p0 lm` at a Fragment header at `fp` named by the octet at
`field`, and the released rows, freed in order, giving the spec state `m1`
the walk stands in. -/
structure Fragment6Call {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (p0 : List UInt8) (lm : Bool) (packet : B)
    (at_ : receive6.Walking) (fp field : Usize) (released : receive6.Released S) : Prop where
  rel : Rel bytes s m
  walk : Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at_
  released : Released6 s m released m1
  walked : WalkedFragment (conf s.config Q S F H) (octets (bytes packet)) at_ fp field

/-- `fragment6` takes the fragment and ends the walk: a `LowerStep` of the
whole packet. -/
def Fragment6Done {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (p0 : List UInt8) (lm : Bool) (packet : B)
    (at_ : receive6.Walking) (fp field : Usize) (released : receive6.Released S) : Prop :=
  ∃ s', reassembly6.Ip.fragment6 inst s packet at_ fp field released =
      ok (receive6.Next6.Done, s') ∧
    LowerStep bytes s m (.packet6 p0 lm) s'

/-- The sizes a call at a Fragment header has. -/
theorem Fragment6Call.sizes {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released) :
    fp.val + 8 ≤ at_.limit.val ∧ at_.limit.val ≤ (bytes packet).length ∧
      at_.limit.val ≤ 40 + 65535 ∧ 40 ≤ fp.val := by
  obtain ⟨posFp, -, room⟩ := call.walked.bounds call.walk.before
  have := call.walk.inside
  rw [octets_length] at this
  have := WalkedFragment.short (cfg := conf s.config Q S F H) _ _ _ _ _ call.walked
  have := call.walk.limit
  have := call.walk.header
  omega

/-- The walk ends from `m1` with `m1` itself after `fragment6` freed the
released rows (`free_released`) and took nothing: a `LowerStep`. -/
theorem fragment6_drop_of {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (here : ReceiveAt (conf s.config Q S F H) m1 (octets (bytes packet)) at_ m1)
    (run : ∀ s', receive6.Ip.free_released inst s released = ok s' →
      reassembly6.Ip.fragment6 inst s packet at_ fp field released =
        ok (receive6.Next6.Done, s')) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨s', hs', rel', fr'⟩ :=
    free_released_spec bytes inst s m call.rel released call.released.1 m1
      (call.released.frees bytes inst call.rel)
  exact ⟨s', run s' hs', walk6_drop bytes call.walk here rel' fr'⟩

/-- RFC 8200 5 (`Receive6.oversizeDrop`): a fragment that passes the checks
of RFC 8200 4.5 but cannot belong to a packet within EMTU_R is dropped
alone; the walk ends with the released rows freed. -/
theorem fragment6_oversizeDrop {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (big : ¬ IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨room, inside, small, f40⟩ := call.sizes
  obtain ⟨sl, two, eight, finish, nh, hv, twov, eightv, finishv, nhv, front⟩ :=
    fragment6_front bytes laws s packet at_ fp field released room inside small f40
  obtain ⟨aligned, short, headers, notWhole⟩ := queueable
  have len := piece6_length (octets (bytes packet)) at_.limit.val fp.val
    (by rw [octets_length]; exact inside)
  have a1 : ¬ (IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
      (at_.limit.val - (fp.val + 8)) % 8 ≠ 0) := by
    rintro ⟨more, odd⟩
    have := aligned (by rw [piece6_more]; exact more)
    rw [len] at this
    exact odd this
  have big' : s.config.emtu6.val < 40 + finish.val := by
    unfold IpSpec.Fits6 at big
    rw [finishv]
    simp only [conf] at big
    omega
  refine fragment6_drop_of bytes call (.oversizeDrop _ _ _ _ _ _ _ _ _ fp.val field.val
    call.walked ⟨aligned, short, headers, notWhole⟩ big) (fun s' hs' => ?_)
  rw [front, ite_eq_right a1, ite_eq_right (by rw [← finishv] at short; omega)]
  by_cases o : IpSpec.fragOffset (octets (bytes packet)) fp.val = 0
  · have more : IpSpec.fragMore (octets (bytes packet)) fp.val = true := by
      cases h : IpSpec.fragMore (octets (bytes packet)) fp.val
      · exact absurd ⟨o, h⟩ notWhole
      · rfl
    have hl : at_.limit.val ≤ sl.val.length := by rw [hv]; exact inside
    rw [ite_eq_left o, ite_eq_left more,
      headers_included_spec s.config Q S F H sl at_.limit fp hl small room, hv, headers o,
      bind_ok, ite_eq_left rfl, ite_eq_left big', hs', bind_ok]
  · rw [ite_eq_right o, ite_eq_left big', hs', bind_ok]

/-! ## How a new fragment meets the held ones (RFC 8200 4.5, RFC 5722 4) -/

theorem octets_inj {a b : List U8} (h : octets a = octets b) : a = b := by
  apply List.map_injective_iff.mpr _ h
  intro x y e
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat e
  rwa [octet_toNat, octet_toNat] at this

/-- `same_octets` on two slices of one length: whether they hold the same
octets. -/
theorem same_octets_loop_spec (a b : Slice U8) (len : a.val.length = b.val.length) :
    ∀ (n : Nat) (k : Usize) (same : Bool), k.val + n = a.val.length →
      reassembly6.same_octets_loop a b k same =
        ok (same && decide (a.val.drop k.val = b.val.drop k.val))
  | 0, k, same, hk => by
    rw [reassembly6.same_octets_loop]
    have stop : ¬ k < Slice.len a := fun h => by
      have := (UScalar.lt_equiv _ _).mp h; simp [Slice.len] at this; omega
    rw [ite_eq_right stop]
    simp [List.drop_eq_nil_of_le (show a.val.length ≤ k.val by omega),
      List.drop_eq_nil_of_le (show b.val.length ≤ k.val by omega)]
  | n + 1, k, same, hk => by
    rw [reassembly6.same_octets_loop]
    have go : k < Slice.len a := (UScalar.lt_equiv _ _).mpr (by simp [Slice.len]; omega)
    rw [ite_eq_left go]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec a k (by simp [Slice.length]; omega))
    obtain ⟨y, hy, hyv⟩ := byte_at_spec b k
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    simp only [hx, bind_ok, hy, hk1]
    rw [same_octets_loop_spec a b len n k1 _ (by simp at hk1v; omega)]
    have ka : k.val < a.val.length := by omega
    have kb : k.val < b.val.length := by omega
    have yv : y = b.val[k.val] := by
      apply UScalar.eq_of_val_eq
      rw [hyv, ← val_of_octets b.val k.val kb]
    rw [List.drop_eq_getElem_cons ka, List.drop_eq_getElem_cons kb]
    simp only [hk1v, show (1#usize).val = 1 from rfl, List.cons.injEq, Bool.decide_and,
      Bool.and_assoc, hxv, yv]

theorem same_octets_spec (a b : Slice U8) (len : a.val.length = b.val.length) :
    reassembly6.same_octets a b = ok (decide (a.val = b.val)) := by
  rw [reassembly6.same_octets, same_octets_loop_spec a b len a.val.length 0#usize true (by simp)]
  simp

/-- The new fragment as the spec reads it: from `start`, the octets of
`data`, `more`. -/
def NewFragment (g : IpSpec.Fragment) (start : U64) (more : Bool) (data : Slice U8) : Prop :=
  g.start = start.val ∧ g.bytes = octets data.val ∧ g.more = more

instance sameFragmentDecidable (a b : IpSpec.Fragment) : Decidable (IpSpec.SameFragment a b) := by
  unfold IpSpec.SameFragment; infer_instance

instance overlapDecidable (a b : IpSpec.Fragment) : Decidable (IpSpec.Overlap a b) := by
  unfold IpSpec.Overlap; infer_instance

/-- `meets_fragment`: the held fragment `f` is the new one (an exact
duplicate, `SameFragment`), else shares an octet with it (`Overlap`), else
neither. -/
theorem meets_fragment_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (f : engine.Fragment B) (hin : FragmentIn bytes f)
    (small : (fragment bytes f).finish ≤ 65535) (g : IpSpec.Fragment) (start : U64)
    (more : Bool) (data : Slice U8) (new : NewFragment g start more data)
    (newSmall : start.val + data.val.length ≤ 2 * 65535) :
    reassembly6.meets_fragment inst.coreconvertAsRefSelfSliceU8Inst f start more data =
      ok (if IpSpec.SameFragment (fragment bytes f) g then reassembly6.Collision.Duplicate
        else if IpSpec.Overlap (fragment bytes f) g then reassembly6.Collision.Overlap
        else reassembly6.Collision.Clear) := by
  classical
  obtain ⟨gs, gb, gm⟩ := new
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws f.data hin
  have slLen : sl.val.length = (held bytes f.data).length := by
    rw [← hslv, octets_length]
  have fin : (fragment bytes f).finish = f.start.val + sl.val.length := by
    simp [fragment, IpSpec.Fragment.finish, slLen]
  have cs : (UScalar.cast .U64 f.start).val = f.start.val := U32.cast_U64_val_eq _
  have slSmall : sl.val.length ≤ 65535 := by omega
  have cl : (UScalar.cast .U64 (Slice.len sl)).val = sl.val.length := by
    rw [UScalar.cast_val_eq]; simp [Slice.len]; omega
  have cd : (UScalar.cast .U64 (Slice.len data)).val = data.val.length := by
    rw [UScalar.cast_val_eq]; simp [Slice.len]; omega
  obtain ⟨of, hof, hofv⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 f.start)
    (y := UScalar.cast .U64 (Slice.len sl)) (by rw [cs, cl]; scalar_tac))
  obtain ⟨nf, hnf, hnfv⟩ := ok_of_spec (U64.add_spec (x := start)
    (y := UScalar.cast .U64 (Slice.len data)) (by rw [cd]; scalar_tac))
  have ofv : of.val = (fragment bytes f).finish := by rw [hofv, cs, cl, fin]
  have nfv : nf.val = g.finish := by
    rw [hnfv, cd, IpSpec.Fragment.finish, gs, gb, octets_length]
  have ov : ((((UScalar.cast .U64 f.start < of) && (start < nf)) &&
      (UScalar.cast .U64 f.start < nf)) && (start < of)) = true ↔
      IpSpec.Overlap (fragment bytes f) g := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, cs, ofv, nfv,
      IpSpec.Overlap, gs]
    simp [fragment, and_assoc]
  have sameIff : (((UScalar.cast .U64 f.start = start) && (f.more = more)) &&
      (Slice.len sl = Slice.len data)) = true ∧ sl.val = data.val ↔
      IpSpec.SameFragment (fragment bytes f) g := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, IpSpec.SameFragment, gs, gb, gm]
    constructor
    · rintro ⟨⟨⟨a, b⟩, -⟩, e⟩
      refine ⟨?_, ?_, b⟩
      · simpa [fragment, cs] using congrArg UScalar.val a
      · simp [fragment, ← hslv, e]
    · rintro ⟨a, b, c⟩
      have e : sl.val = data.val := by
        apply octets_inj; rw [hslv]; simpa [fragment] using b
      refine ⟨⟨⟨UScalar.eq_of_val_eq (by rw [cs]; simpa [fragment] using a), c⟩, ?_⟩, e⟩
      apply UScalar.eq_of_val_eq; simp [Slice.len, e]
  unfold reassembly6.meets_fragment
  simp only [hsl, bind_ok, lift, hof, hnf]
  by_cases same : IpSpec.SameFragment (fragment bytes f) g
  · obtain ⟨c, e⟩ := sameIff.mpr same
    rw [ite_eq_left c, same_octets_spec sl data (by rw [e]), bind_ok]
    simp [e, same]
  · rw [ite_eq_right same]
    by_cases c : (((UScalar.cast .U64 f.start = start) && (f.more = more)) &&
        (Slice.len sl = Slice.len data)) = true
    · rw [ite_eq_left c]
      have lenEq : sl.val.length = data.val.length := by
        have c2 : Slice.len sl = Slice.len data := by simp at c; exact c.2.2
        have := congrArg UScalar.val c2
        simpa [Slice.len] using this
      rw [same_octets_spec sl data lenEq, bind_ok]
      have ne : ¬ sl.val = data.val := fun e => same (sameIff.mp ⟨c, e⟩)
      simp only [ne, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases o : IpSpec.Overlap (fragment bytes f) g
      · rw [ite_eq_left (ov.mpr o), ite_eq_left o]
      · rw [ite_eq_right (mt ov.mp o), ite_eq_right o]
    · rw [ite_eq_right c]
      by_cases o : IpSpec.Overlap (fragment bytes f) g
      · rw [ite_eq_left (ov.mpr o), ite_eq_left o]
      · rw [ite_eq_right (mt ov.mp o), ite_eq_right o]

/-- `collision` along a chain holding `fs`: `Duplicate` only when some held
fragment is the new one, `Overlap` only when some shares an octet with it,
and `Clear` only when none is or does. -/
theorem collision_spec {Draft : Type} {draft : Draft → List U8} {F : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (links : types.Links (engine.Fragment B) F) (chain : types.Chain)
    (fs : List (engine.Fragment B)) (hold : ChainHolds links chain fs)
    (inside : ∀ f ∈ fs, FragmentIn bytes f)
    (small : ∀ f ∈ fs, (fragment bytes f).finish ≤ 65535) (g : IpSpec.Fragment) (start : U64)
    (more : Bool) (data : Slice U8) (new : NewFragment g start more data)
    (newSmall : start.val + data.val.length ≤ 2 * 65535) :
    ∃ c, reassembly6.collision inst.coreconvertAsRefSelfSliceU8Inst links chain start more data =
        ok c ∧
      (c = .Duplicate → ∃ f ∈ fs, IpSpec.SameFragment (fragment bytes f) g) ∧
      (c = .Overlap → ∃ f ∈ fs, IpSpec.Overlap (fragment bytes f) g) ∧
      (c = .Clear → ∀ f ∈ fs, ¬ IpSpec.Overlap (fragment bytes f) g ∧
        ¬ IpSpec.SameFragment (fragment bytes f) g) := by
  classical
  have walk : ∀ (n : Nat) (k row : Usize) (overlap : Bool), k.val + n = fs.length →
      row.val = (nextOf links)^[k.val] chain.head.val →
      (overlap = true ↔ ∃ f ∈ fs.take k.val, IpSpec.Overlap (fragment bytes f) g) →
      (∀ f ∈ fs.take k.val, ¬ IpSpec.SameFragment (fragment bytes f) g) →
      ∃ c, reassembly6.collision_loop inst.coreconvertAsRefSelfSliceU8Inst links chain.len start
          more data row k overlap = ok c ∧
        (c = .Duplicate → ∃ f ∈ fs, IpSpec.SameFragment (fragment bytes f) g) ∧
        (c = .Overlap → ∃ f ∈ fs, IpSpec.Overlap (fragment bytes f) g) ∧
        (c = .Clear → ∀ f ∈ fs, ¬ IpSpec.Overlap (fragment bytes f) g ∧
          ¬ IpSpec.SameFragment (fragment bytes f) g) := by
    intro n
    induction n with
    | zero =>
      intro k row overlap hk hrow hov hsame
      have stop : ¬ k < chain.len := fun h => by
        have := (UScalar.lt_equiv _ _).mp h; rw [hold.length] at this; omega
      have all : fs.take k.val = fs := List.take_of_length_le (by omega)
      rw [all] at hov hsame
      rw [reassembly6.collision_loop, ite_eq_right stop]
      cases overlap with
      | true =>
        refine ⟨.Overlap, rfl, by simp, fun _ => hov.mp rfl, by simp⟩
      | false =>
        refine ⟨.Clear, rfl, by simp, by simp, fun _ f hf => ⟨?_, hsame f hf⟩⟩
        intro o; exact absurd (hov.mpr ⟨f, hf, o⟩) (by simp)
    | succ n ih =>
      intro k row overlap hk hrow hov hsame
      have klt : k.val < fs.length := by omega
      have go : k < chain.len := (UScalar.lt_equiv _ _).mpr (by rw [hold.length]; omega)
      obtain ⟨r, hr, item⟩ := hold.items k.val klt
      have atRow : (rowsOf links chain)[k.val]? = some ((nextOf links)^[k.val] chain.head.val) := by
        simp only [rowsOf, chainRows_get, hold.length, klt, ↓reduceIte]
      have eq : r = row.val := by rw [hrow]; exact Option.some.inj (hr.symm.trans atRow)
      rw [eq] at item
      have rowLt : row.val < F.val := by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp item
        have := links.items.property
        omega
      have hf := List.getElem_mem klt
      have meets : reassembly6.meets inst.coreconvertAsRefSelfSliceU8Inst links row start more
          data = ok (if IpSpec.SameFragment (fragment bytes fs[k.val]) g then .Duplicate
            else if IpSpec.Overlap (fragment bytes fs[k.val]) g then .Overlap else .Clear) := by
        unfold reassembly6.meets
        rw [links_get_some links row rowLt _ item, bind_ok]
        exact meets_fragment_spec bytes laws _ (inside _ hf) (small _ hf) g start more data new
          newSmall
      obtain ⟨nx, hnx, hnxv⟩ := links_next_spec links row rowLt
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
        (by scalar_tac))
      have k1v : k1.val = k.val + 1 := by simpa using hk1v
      have takeSucc : fs.take k1.val = fs.take k.val ++ [fs[k.val]] := by
        rw [k1v, List.take_add_one, List.getElem?_eq_getElem klt]; rfl
      have nxv : nx.val = (nextOf links)^[k1.val] chain.head.val := by
        rw [hnxv, k1v, Function.iterate_succ_apply', hrow]
      rw [reassembly6.collision_loop, ite_eq_left go, meets, bind_ok]
      by_cases same : IpSpec.SameFragment (fragment bytes fs[k.val]) g
      · rw [ite_eq_left same]
        exact ⟨.Duplicate, rfl, fun _ => ⟨_, hf, same⟩, by simp, by simp⟩
      rw [ite_eq_right same]
      have hsame' : ∀ f ∈ fs.take k1.val, ¬ IpSpec.SameFragment (fragment bytes f) g := by
        rw [takeSucc]; intro f hf'
        rcases List.mem_append.mp hf' with h | h
        · exact hsame f h
        · rw [List.mem_singleton.mp h]; exact same
      by_cases o : IpSpec.Overlap (fragment bytes fs[k.val]) g
      · rw [ite_eq_left o]
        simp only [hnx, hk1, bind_ok]
        refine ih k1 nx true (by omega) nxv ?_ hsame'
        simp only [true_iff]
        exact ⟨fs[k.val], by rw [takeSucc]; exact List.mem_append_right _ (List.mem_singleton_self _), o⟩
      · rw [ite_eq_right o]
        simp only [hnx, hk1, bind_ok]
        refine ih k1 nx overlap (by omega) nxv ?_ hsame'
        rw [hov, takeSucc]
        constructor
        · rintro ⟨f, hf', h⟩; exact ⟨f, List.mem_append_left _ hf', h⟩
        · rintro ⟨f, hf', h⟩
          rcases List.mem_append.mp hf' with h' | h'
          · exact ⟨f, h', h⟩
          · rw [List.mem_singleton.mp h'] at h; exact absurd h o
  exact walk fs.length 0#usize chain.head false (by simp) (by simp) (by simp) (by simp)

/-! ## `queue6`: the rows of a queueable fragment -/

theorem be32_any (p : Slice U8) (i : Usize) (hi : i.val + 3 ≤ Usize.max) :
    wire.be32 p i ⦃ v => v.val = byteAt (octets p.val) i.val * 16777216 +
      byteAt (octets p.val) (i.val + 1) * 65536 + byteAt (octets p.val) (i.val + 2) * 256 +
      byteAt (octets p.val) (i.val + 3) ⦄ := by
  unfold wire.be32
  step*
  have h1 := i1.hBounds; have h3 := i3.hBounds; have h5 := i5.hBounds; have h7 := i7.hBounds
  simp only [UScalar.val_or]
  rw [i12_post, UScalar.val_or, i10_post, UScalar.val_or, i8_post, i9_post, i11_post,
    a_post, b_post, c_post, d_post, cast8_32, cast8_32, cast8_32, cast8_32,
    small_shift _ _ (by simpa using h1) (by omega), small_shift _ _ (by simpa using h3) (by omega),
    small_shift _ _ (by simpa using h5) (by omega),
    bytes4_or _ _ _ _ (by simpa using h3) (by simpa using h5) (by simpa using h7),
    i1_post, i3_post, i5_post, i7_post, i2_post, i4_post, i6_post]

/-- A fragment that passes RFC 8200 4.5's checks and fits EMTU_R is queued. -/
theorem fragment6_queues {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val) :
    reassembly6.Ip.fragment6 inst s packet at_ fp field released =
      reassembly6.Ip.queue6 inst s packet at_ fp field released := by
  obtain ⟨room, inside, small, f40⟩ := call.sizes
  obtain ⟨sl, two, eight, finish, nh, hv, twov, eightv, finishv, nhv, front⟩ :=
    fragment6_front bytes laws s packet at_ fp field released room inside small f40
  obtain ⟨aligned, short, headers, notWhole⟩ := queueable
  have len := piece6_length (octets (bytes packet)) at_.limit.val fp.val
    (by rw [octets_length]; exact inside)
  have a1 : ¬ (IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
      (at_.limit.val - (fp.val + 8)) % 8 ≠ 0) := by
    rintro ⟨more, odd⟩
    have := aligned (by rw [piece6_more]; exact more)
    rw [len] at this
    exact odd this
  have fits' : ¬ s.config.emtu6.val < 40 + finish.val := by
    unfold IpSpec.Fits6 at fits
    rw [finishv]
    simp only [conf] at fits
    omega
  rw [front, ite_eq_right a1, ite_eq_right (by rw [← finishv] at short; omega)]
  by_cases o : IpSpec.fragOffset (octets (bytes packet)) fp.val = 0
  · have more : IpSpec.fragMore (octets (bytes packet)) fp.val = true := by
      cases h : IpSpec.fragMore (octets (bytes packet)) fp.val
      · exact absurd ⟨o, h⟩ notWhole
      · rfl
    have hl : at_.limit.val ≤ sl.val.length := by rw [hv]; exact inside
    rw [ite_eq_left o, ite_eq_left more,
      headers_included_spec s.config Q S F H sl at_.limit fp hl small room, hv, headers o,
      bind_ok, ite_eq_left rfl, ite_eq_right fits']
  · rw [ite_eq_right o, ite_eq_right fits']

/-- What `queue6` reads first: the fragment's key (RFC 8200 4.5: Source,
Destination, Identification), and the live row of that key in the walk's
spec state. -/
theorem queue6_front {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released) :
    ∃ (sl : Slice U8) (a b : U128) (four : Usize) (i : U32),
      inst.coreconvertAsRefSelfSliceU8Inst.as_ref packet = ok sl ∧ sl.val = bytes packet ∧
      wire.be128 sl 8#usize = ok a ∧ wire.be128 sl 24#usize = ok b ∧
      fp + 4#usize = ok four ∧ wire.be32 sl four = ok i ∧
      key (.V6 a b i) = IpSpec.key6 (octets (bytes packet)) fp.val := by
  obtain ⟨room, inside, small, f40⟩ := call.sizes
  obtain ⟨sl, hsl, hv⟩ := laws.read packet
  have len : 40 ≤ sl.val.length := by rw [hv]; omega
  obtain ⟨a, ha, hav⟩ := be128_spec sl 8#usize (by simp) (by simp; omega)
  obtain ⟨b, hb, hbv⟩ := be128_spec sl 24#usize (by simp) (by simp; omega)
  obtain ⟨four, hfour, hfourv⟩ := ok_of_spec (Usize.add_spec (x := fp) (y := 4#usize)
    (by scalar_tac))
  have fourv : four.val = fp.val + 4 := by simpa using hfourv
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (be32_any sl four (by rw [fourv]; scalar_tac))
  refine ⟨sl, a, b, four, i, hsl, hv, ha, hb, hfour, hi, ?_⟩
  have e1 : a16 a = IpSpec.source6 (octets (bytes packet)) := by rw [hav, hv]; rfl
  have e2 : a16 b = IpSpec.destination6 (octets (bytes packet)) := by rw [hbv, hv]; rfl
  have e3 : i.val = IpSpec.fragId (octets (bytes packet)) fp.val := by
    rw [hiv, fourv, hv]
    unfold IpSpec.fragId
    simp only [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, List.range_succ]
    simp
    omega
  show IpSpec.Key.v6 (a16 a) (a16 b) i.val = _
  rw [e1, e2, e3]
  rfl

/-- The spec's fragments of the reassembly of the key `k` in the walk's spec
state (none for a new packet). -/
def heldFrags6 (m : IpSpec.Machine) (k : IpSpec.Key) : List IpSpec.Fragment :=
  ((m.lookup k).map (·.fragments)).getD []

/-- `live_slot` and `hold` on the key `k`, read in the walk's spec state
`m1`: the fragments along the held chain `fs` (sorted by where they start,
inside their buffers) are the spec's fragments of `k` in some order, the
known end and the offset-zero record are the spec's, `abandoned_at` is the
spec's mark, and the row is past `S` exactly when `m1` has no reassembly of
`k`. Given every held codepoint has two bits (`Kept.ecn`) and every held
fragment ends by octet 65535 (`Kept.fragmentEnd`). -/
theorem queue6_held {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rd : Released6 s m released m1)
    (codes : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.ecn < 4)
    (fragmentEnd : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.finish ≤ 65535)
    (k : engine.Key) :
    ∃ found hd fs, reassembly6.Ip.live_slot inst s k released = ok found ∧
      reassembly.Ip.hold inst s found = ok hd ∧
      reassembly6.Ip.abandoned_at inst s found =
        ok (((m1.lookup (key k)).map (·.abandoned)).getD false) ∧
      ChainHolds s.fragments hd.chain fs ∧ (∀ f ∈ fs, FragmentIn bytes f) ∧
      fs.Pairwise (fun a b => a.start.val ≤ b.start.val) ∧
      (∀ f ∈ fs, pieceEnd bytes f ≤ 65535) ∧ (∀ f ∈ fs, f.ecn.val < 4) ∧
      (fs.map (fragment bytes)).Perm (heldFrags6 m1 (key k)) ∧
      hd.last.map (·.val) = (m1.lookup (key k)).bind (·.last) ∧
      hd.has_zero = ((m1.lookup (key k)).bind (·.zero)).isSome ∧
      (S.val ≤ found.val ↔ m1.lookup (key k) = none) := by
  obtain ⟨found, hfound, where_⟩ := live_slot_spec bytes inst s m m1 rel released rd k
  rcases where_ with ⟨big, absent⟩ | ⟨below, -, r, e, item, hkey, look, fs, holdF, arr, inside, -, mem⟩
  · have big' : found ≥ S := (UScalar.le_equiv _ _).mpr big
    refine ⟨found, reassembly.NO_HOLD, [], hfound, ?_, ?_, ?_, by simp, by simp, by simp,
      by simp, ?_, ?_, ?_, ?_⟩
    · simp [reassembly.Ip.hold, links_get_end s.slots _ big']
    · simp [reassembly6.Ip.abandoned_at, links_get_end s.slots _ big', absent]
    · simpa [reassembly.NO_HOLD] using chainHolds_empty s.fragments rel.sizes.2.2
    · simp [heldFrags6, absent]
    · simp [reassembly.NO_HOLD, absent]
    · simp [reassembly.NO_HOLD, absent]
    · simp only [absent, iff_true]; exact big
  · obtain ⟨sorted, gs, perm, -, -, ej⟩ := arr
    have ee : e = (slot bytes r gs).2 := congrArg Prod.snd ej
    have memF : ∀ f ∈ fs, fragment bytes f ∈ e.fragments := by
      intro f hf
      rw [ee]
      exact List.mem_map.mpr ⟨f, perm.symm.mem_iff.mp hf, rfl⟩
    have get : types.Links.get s.slots found = ok (some r) :=
      links_get_some s.slots found below r item
    refine ⟨found, reassembly.Hold.mk r.fragments r.last r.zero.isSome, fs, hfound, ?_, ?_,
      holdF, inside, sorted, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [reassembly.Ip.hold, get, reassembly.hold_of, core.option.Option.is_some]
    · simp [reassembly6.Ip.abandoned_at, get, look, ee, slot]
    · intro f hf
      exact fragmentEnd _ mem _ (memF f hf)
    · intro f hf
      exact codes _ mem _ (memF f hf)
    · simp only [heldFrags6, look, Option.map_some, Option.getD_some, ee, slot]
      exact perm.symm.map _
    · simp [look, ee, slot]
    · simp [look, ee, slot]
    · simp only [look, reduceCtorEq, iff_false, Nat.not_le]
      exact below

/-- `ends_fit` is the spec's `EndFits` of the new fragment against the
reassembly of its key in the walk's spec state (RFC 8200 4.5: a last
fragment fixes the end; nothing may lie past it). -/
theorem ends_fit6_spec (m : IpSpec.Machine) (k : IpSpec.Key) (g : IpSpec.Fragment)
    (hd : reassembly.Hold) (heldEnd : U64) (finish : U32) (more : Bool)
    (finishV : finish.val = g.finish) (moreV : more = g.more)
    (lastV : hd.last.map (·.val) = (m.lookup k).bind (·.last))
    (endV : g.finish < heldEnd.val ↔ ∃ f ∈ heldFrags6 m k, g.finish < f.finish) :
    ∃ b, reassembly6.ends_fit hd heldEnd finish more = ok b ∧
      (b = true ↔ IpSpec.EndFits (heldFrags6 m k) ((m.lookup k).bind (·.last)) g) := by
  have c64 : (UScalar.cast .U64 finish).val = finish.val := by
    rw [UScalar.cast_val_eq]; have := finish.hBounds; simp at this ⊢; omega
  have past : (heldEnd > UScalar.cast .U64 finish) ↔ ∃ f ∈ heldFrags6 m k, g.finish < f.finish := by
    rw [gt_iff_lt, UScalar.lt_equiv, c64, finishV]; exact endV
  have after : (g.more = false → ∀ old ∈ heldFrags6 m k, old.finish ≤ g.finish) ↔
      ¬ (g.more = false ∧ heldEnd > UScalar.cast .U64 finish) := by
    rw [past]
    constructor
    · rintro h ⟨mf, f, hf, lt⟩; exact Nat.not_le.mpr lt (h mf f hf)
    · intro h mf f hf; exact Nat.not_lt.mp fun lt => h ⟨mf, f, hf, lt⟩
  have tail : ((decide (¬ more = true)) && decide (heldEnd > UScalar.cast .U64 finish)) = true ↔
      (g.more = false ∧ heldEnd > UScalar.cast .U64 finish) := by
    subst moreV
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true]
  unfold IpSpec.EndFits
  cases hl : hd.last with
  | none =>
    rw [hl] at lastV
    rw [← lastV]
    simp only [reassembly6.ends_fit, hl, lift, bind_ok, Option.map_none, reduceCtorEq,
      false_implies, implies_true, true_and]
    rw [after]
    by_cases h : ((decide (¬ more = true)) && decide (heldEnd > UScalar.cast .U64 finish)) = true
    · rw [ite_eq_left h]
      exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, not_not]; exact tail.mp h⟩
    · rw [ite_eq_right h]
      exact ⟨true, rfl, by simp only [true_iff]; exact fun x => h (tail.mpr x)⟩
  | some n =>
    rw [hl] at lastV
    rw [← lastV]
    simp only [reassembly6.ends_fit, hl, Option.map_some, Option.some.injEq, forall_eq']
    have lt_iff : finish > n ↔ ¬ g.finish ≤ n.val := by
      rw [gt_iff_lt, UScalar.lt_equiv, finishV]; omega
    have ne_iff : ((decide (¬ more = true)) && (finish != n)) = true ↔ (g.more = false ∧ g.finish ≠ n.val) := by
      subst moreV
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, fun e => b (UScalar.eq_of_val_eq (by rw [finishV, e]))⟩
      · rintro ⟨a, b⟩; exact ⟨a, fun e => b (by rw [← finishV, e])⟩
    by_cases h1 : finish > n
    · rw [ite_eq_left h1]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨⟨le, -⟩, -⟩
      exact lt_iff.mp h1 le
    rw [ite_eq_right h1]
    by_cases h2 : ((decide (¬ more = true)) && (finish != n)) = true
    · rw [ite_eq_left h2]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨⟨-, at_⟩, -⟩
      obtain ⟨mf, ne⟩ := ne_iff.mp h2
      exact ne (at_ mf)
    rw [ite_eq_right h2]
    simp only [lift, bind_ok]
    have le : g.finish ≤ n.val := by
      by_contra x; exact h1 (lt_iff.mpr x)
    have at_ : g.more = false → g.finish = n.val := fun mf => by
      by_contra ne; exact h2 (ne_iff.mpr ⟨mf, ne⟩)
    by_cases h3 : ((decide (¬ more = true)) && decide (heldEnd > UScalar.cast .U64 finish)) = true
    · rw [ite_eq_left h3]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨-, rest⟩
      exact after.mp rest (tail.mp h3)
    · rw [ite_eq_right h3]
      exact ⟨true, rfl, by
        simp only [true_iff]; exact ⟨⟨le, at_⟩, after.mpr fun x => h3 (tail.mpr x)⟩⟩

/-- What `queue6` reads and computes before its rows decide, in the spec's
terms (the IPv6 `fragment4_setup`): the key (`queue6_front`), the live row
and what `hold` gives in the walk's spec state (`queue6_held`), the
fragment's start, end and M flag (`piece6`), how it meets the held fragments
(`collision_spec`: RFC 8200 4.5, RFC 5722 4), what `scan` finds (the reach is
past `n` exactly when the held and new fragments cover every octet below
`n`, `seen` has Not-ECT and CE exactly when they mix them), and `ends_fit`
as `EndFits`. -/
theorem queue6_setup {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (codes : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.ecn < 4)
    (fragmentEnd : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.finish ≤ 65535) :
    ∃ (sl : Slice U8) (a b : U128) (four : Usize) (i : U32) (found : Usize)
      (hd : reassembly.Hold) (fs : List (engine.Fragment B)) (two : Usize) (word i7 : U16)
      (start : U32) (eight length : Usize) (finish : U32) (data : Slice U8)
      (c : reassembly6.Collision) (i12 i13 : U8) (sc : reassembly.Scan) (b1 : Bool),
      inst.coreconvertAsRefSelfSliceU8Inst.as_ref packet = ok sl ∧ sl.val = bytes packet ∧
      wire.be128 sl 8#usize = ok a ∧ wire.be128 sl 24#usize = ok b ∧
      fp + 4#usize = ok four ∧ wire.be32 sl four = ok i ∧
      key (.V6 a b i) = IpSpec.key6 (octets (bytes packet)) fp.val ∧
      reassembly6.Ip.live_slot inst s (.V6 a b i) released = ok found ∧
      reassembly.Ip.hold inst s found = ok hd ∧
      reassembly6.Ip.abandoned_at inst s found =
        ok (((m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val)).map (·.abandoned)).getD
          false) ∧
      fp + 2#usize = ok two ∧ wire.be16 sl two = ok word ∧ word >>> 3#i32 = ok i7 ∧
      UScalar.cast .U32 i7 * 8#u32 = ok start ∧ fp + 8#usize = ok eight ∧
      at_.limit - eight = ok length ∧ start + UScalar.cast .U32 length = ok finish ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
        { start := eight, «end» := at_.limit } = ok data ∧
      reassembly6.collision inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain
        (UScalar.cast .U64 start) (decide (word &&& 1#u16 = 1#u16)) data = ok c ∧
      Slice.index_usize sl 1#usize = ok i12 ∧ i12 >>> 4#i32 = ok i13 ∧
      reassembly.scan inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain
        (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8) = ok sc ∧
      reassembly6.ends_fit hd sc.held_end finish (decide (word &&& 1#u16 = 1#u16)) = ok b1 ∧
      start.val = (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).start ∧
      finish.val = (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish ∧
      decide (word &&& 1#u16 = 1#u16) =
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).more ∧
      ChainHolds s.fragments hd.chain fs ∧
      (fs.map (fragment bytes)).Perm
        (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val)) ∧
      hd.last.map (·.val) = (m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val)).bind (·.last) ∧
      hd.has_zero =
        ((m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val)).bind (·.zero)).isSome ∧
      (S.val ≤ found.val ↔ m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = none) ∧
      (c = .Duplicate → ∃ f ∈ heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val),
        IpSpec.SameFragment f (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      (c = .Overlap → ∃ f ∈ heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val),
        IpSpec.Overlap f (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      (c = .Clear → ∀ f ∈ heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val),
        ¬ IpSpec.Overlap f (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment f (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      (b1 = true ↔ IpSpec.EndFits (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val))
        ((m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val)).bind (·.last))
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      (∀ n, n ≤ sc.reach.val ↔ ∀ pos, pos < n →
        ∃ f ∈ heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
          [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val],
          f.start ≤ pos ∧ pos < f.finish) ∧
      (sc.seen &&& 9#u8 = 9#u8 ↔
        0 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
          [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map IpSpec.Fragment.ecn ∧
        3 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
          [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map
            IpSpec.Fragment.ecn) ∧
      ((sc.seen &&& 8#u8) ≠ 0#u8 ↔
        3 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
          [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map
            IpSpec.Fragment.ecn) := by
  obtain ⟨room, inside, small, f40⟩ := call.sizes
  obtain ⟨sl, a, b, four, i, hsl, hv, ha, hb, hfour, hi, hk⟩ := queue6_front bytes laws call
  obtain ⟨found, hd, fs, hfound, hhold, habd, holdF, fin, sorted, ends, ecns, perm, lastV, zeroV,
    foundV⟩ := queue6_held bytes inst s m m1 call.rel released call.released codes fragmentEnd
      (.V6 a b i)
  rw [hk] at habd perm lastV zeroV foundV
  have umax : 4294967295 ≤ Usize.max := by scalar_tac
  -- The Fragment header's second word: offset and M (RFC 8200 4.5).
  obtain ⟨two, htwo, htwov⟩ := ok_of_spec (Usize.add_spec (x := fp) (y := 2#usize) (by scalar_tac))
  have twov : two.val = fp.val + 2 := by simpa using htwov
  obtain ⟨word, hword, hwordv⟩ := ok_of_spec (be16_any sl two (by rw [twov]; scalar_tac))
  have wordv : word.val = FictionetSpec.Ip.be16 (octets (bytes packet)) (fp.val + 2) := by
    rw [be16_spec_eq, ← hv, ← twov]; exact hwordv
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
    (U16.ShiftRight_IScalar_spec (x := word) (y := 3#i32) (by decide) (by decide))
  have i7v : i7.val = word.val / 8 := by rw [hi7v.1, Nat.shiftRight_eq_div_pow]; rfl
  have w16 : word.val < 65536 := by have := word.hBounds; simpa using this
  have offv : (UScalar.cast .U32 i7).val = IpSpec.fragOffset (octets (bytes packet)) fp.val := by
    rw [U16.cast_U32_val_eq, i7v, IpSpec.fragOffset, ← wordv]
  have offlt : (UScalar.cast .U32 i7).val < 8192 := by
    rw [U16.cast_U32_val_eq, i7v]; omega
  have morev : decide (word &&& 1#u16 = 1#u16) =
      IpSpec.fragMore (octets (bytes packet)) fp.val := by
    have e : (word &&& 1#u16 = 1#u16) ↔ IpSpec.fragMore (octets (bytes packet)) fp.val = true := by
      rw [u_eq, UScalar.val_and, show (1#u16).val = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, IpSpec.fragMore, ← wordv]
      simp
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact e
  obtain ⟨start, hstart, hstartv⟩ := ok_of_spec
    (U32.mul_spec (x := UScalar.cast .U32 i7) (y := 8#u32) (by have := offlt; scalar_tac))
  have startv : start.val = 8 * IpSpec.fragOffset (octets (bytes packet)) fp.val := by
    rw [hstartv, offv]; simp; omega
  obtain ⟨eight, height, heightv⟩ := ok_of_spec
    (Usize.add_spec (x := fp) (y := 8#usize) (by scalar_tac))
  have eightv : eight.val = fp.val + 8 := by simpa using heightv
  obtain ⟨length, hlength, hlengthv⟩ := ok_of_spec
    (Usize.sub_spec (x := at_.limit) (y := eight) (by rw [eightv]; exact room))
  have lengthv : length.val = at_.limit.val - (fp.val + 8) := by rw [hlengthv.1, eightv]
  have cl : (UScalar.cast .U32 length).val = length.val := by
    rw [UScalar.cast_val_eq]; simp; omega
  obtain ⟨finish, hfinish, hfinishv⟩ := ok_of_spec
    (U32.add_spec (x := start) (y := UScalar.cast .U32 length)
      (by rw [cl, lengthv, startv]; have := offv ▸ offlt; scalar_tac))
  have plen := piece6_length (octets (bytes packet)) at_.limit.val fp.val
    (by rw [octets_length]; exact inside)
  have startV : start.val = (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).start := by
    rw [startv]; rfl
  have finishV :
      finish.val = (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish := by
    rw [hfinishv, cl, lengthv, startV, IpSpec.Fragment.finish, plen]
  have moreV : decide (word &&& 1#u16 = 1#u16) =
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).more := by
    rw [morev]; rfl
  -- The fragment's data.
  have slen : sl.val.length = (bytes packet).length := by rw [hv]
  obtain ⟨data, hdata, hdatav⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := eight, «end» := at_.limit } sl
      ((UScalar.le_equiv _ _).mpr (by rw [eightv]; exact room))
      (by simp only [Slice.length]; omega))
  have hdata' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
      { start := eight, «end» := at_.limit } = ok data := by
    simpa [core.slice.index.Slice.index] using hdata
  have dataV : octets data.val =
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).bytes := by
    rw [hdatav.1]
    simp only [IpSpec.piece6, FictionetSpec.Ip.slice, octets, List.slice, hv, eightv]
    rw [List.map_take, List.map_drop]
  have c64 : (UScalar.cast .U64 start).val = start.val := by
    rw [UScalar.cast_val_eq]; have := start.hBounds; simp at this ⊢; omega
  have f64 : (UScalar.cast .U64 finish).val = finish.val := by
    rw [UScalar.cast_val_eq]; have := finish.hBounds; simp at this ⊢; omega
  have new : NewFragment (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)
      (UScalar.cast .U64 start) (decide (word &&& 1#u16 = 1#u16)) data :=
    ⟨by rw [c64, startV], dataV.symm, moreV.symm⟩
  have dl : data.val.length = at_.limit.val - (fp.val + 8) := by
    rw [← plen, ← dataV, octets_length]
  obtain ⟨c, hc, dup, ovl, clr⟩ := collision_spec bytes laws s.fragments hd.chain fs holdF fin
    ends _ _ _ data new (by rw [c64, startv, dl]; have := offv ▸ offlt; omega)
  -- The ECN codepoint (RFC 3168 5.3) and `scan`.
  have long : 40 ≤ sl.val.length := by omega
  obtain ⟨i12, hi12, hi12v⟩ := ok_of_spec
    (Slice.index_usize_spec sl 1#usize (by simp [Slice.length]; omega))
  obtain ⟨i13, hi13, hi13v⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := i12) (y := 4#i32) (by decide) (by decide))
  have i13v : i13.val = i12.val / 16 := by rw [hi13v.1, Nat.shiftRight_eq_div_pow]; rfl
  have b1v : i12.val = byteAt (octets (bytes packet)) 1 := by
    rw [← hv]
    simp [FictionetSpec.Ip.byteAt, octets,
      List.getElem?_eq_getElem (show 1 < sl.val.length by omega), hi12v, octet_toNat]
  have codeV : (i13 &&& 3#u8).val % 4 =
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).ecn := by
    rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [IpSpec.piece6, Nat.mod_mod, i13v, b1v]
  obtain ⟨sc, hscan, reachV, heldV, seenV, -, -, -⟩ := scan_spec bytes
    inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain fs holdF fin
    (fun f hf => Nat.lt_of_le_of_lt (ends f hf) (by decide))
    (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8)
  have gc : (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).ecn < 4 := by
    simp only [IpSpec.piece6]; omega
  have endV : (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish <
      sc.held_end.val ↔ ∃ f ∈ heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val),
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish < f.finish := by
    rw [heldV]
    exact scan_heldEnd_iff bytes fs _ perm _
  obtain ⟨b1, hb1, b1V⟩ := ends_fit6_spec m1 _ _ hd sc.held_end finish _ finishV moreV lastV endV
  -- Each held fragment, read through the permutation.
  have back : ∀ f ∈ heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val),
      ∃ f' ∈ fs, fragment bytes f' = f := fun f hf =>
    List.mem_map.mp (perm.symm.mem_iff.mp hf)
  refine ⟨sl, a, b, four, i, found, hd, fs, two, word, i7, start, eight, length, finish, data, c,
    i12, i13, sc, b1, hsl, hv, ha, hb, hfour, hi, hk, hfound, hhold, habd, htwo, hword, hi7,
    hstart, height, hlength, hfinish, hdata', hc, hi12, hi13, hscan, hb1, startV, finishV, moreV,
    holdF, perm, lastV, zeroV, foundV, ?_, ?_, ?_, b1V, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨f, hf, same⟩ := dup e
    exact ⟨_, perm.mem_iff.mp (List.mem_map_of_mem hf), same⟩
  · intro e
    obtain ⟨f, hf, o⟩ := ovl e
    exact ⟨_, perm.mem_iff.mp (List.mem_map_of_mem hf), o⟩
  · intro e f hf
    obtain ⟨f', hf', rfl⟩ := back f hf
    exact clr e f' hf'
  · intro n
    rw [reachV, c64, f64, startV, finishV]
    exact scan_reach_iff bytes fs sorted _ perm _ n
  · rw [← scan_seen_iff bytes fs _ perm ecns _ gc, Nat.mod_eq_of_lt gc, ← codeV, ← seenV]
    constructor
    · intro h; have := congrArg UScalar.val h; simpa [UScalar.val_and] using this
    · intro h; apply UScalar.eq_of_val_eq; simpa [UScalar.val_and] using h
  · -- RFC 3168 5.3: CE among the fragments, read from the scan.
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
    rw [bit, seenV, testBit_foldl_or, Nat.testBit_two_pow]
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

/-- RFC 8200 4.5, RFC 1122 3.2.2.3 (`Receive6.full`): a fragment of a new
packet with every reassembly slot of the walk's spec state taken is
dropped; the walk ends with the released rows freed. -/
theorem fragment6_full {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val)
    (absent : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = none)
    (occupied : (conf s.config Q S F H).slots ≤ m1.slots.length) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  refine fragment6_drop_of bytes call (.full _ _ _ _ _ _ _ _ _ fp.val field.val
    call.walked queueable fits absent occupied) (fun s' hs' => ?_)
  rw [fragment6_queues bytes laws call queueable fits]
  obtain ⟨sl, a, b, four, i, hsl, hv, ha, hb, hfour, hi, hk⟩ := queue6_front bytes laws call
  obtain ⟨found, hfound, where_⟩ :=
    live_slot_spec bytes inst s m m1 call.rel released call.released (.V6 a b i)
  rw [hk] at where_
  obtain ⟨ks, -, -, lenEq⟩ := Released6.keys bytes call.rel call.released
  have chainLen : s.slot_chain.len.val = m.slots.length := by
    obtain ⟨-, xs, holdS, -, inSlots, -⟩ := call.rel.slots
    rw [holdS.length, inSlots.length_eq]
  rcases where_ with ⟨big, -⟩ | ⟨below, -, r, e, -, -, live, -⟩
  · have ge : found ≥ S := (UScalar.le_equiv _ _).mpr big
    obtain ⟨held, hheld, hheldv⟩ := ok_of_spec (Usize.sub_spec (x := s.slot_chain.len)
      (y := released.count) (by omega))
    obtain ⟨lim, hlim, hlimv⟩ := slot_limit_spec inst s
    have full : held ≥ lim := (UScalar.le_equiv _ _).mpr (by rw [hlimv, hheldv.1]; omega)
    unfold reassembly6.Ip.queue6
    simp only [hsl, bind_ok, ha, hb, hfour, hi, hfound, ge, ↓reduceIte, hheld, hlim, full, hs']
  · rw [absent] at live
    cases live

/-- RFC 5722 4 (`Receive6.abandoned`): a fragment of a packet given up after
an overlap is silently discarded, "including those not yet received"; the
walk ends with the released rows freed. -/
theorem fragment6_abandoned {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val)
    (r : IpSpec.Reassembly) (found : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r)
    (gone : r.abandoned = true) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  refine fragment6_drop_of bytes call (.abandoned _ _ _ _ _ _ _ _ _ fp.val field.val r
    call.walked queueable fits found gone) (fun s' hs' => ?_)
  rw [fragment6_queues bytes laws call queueable fits]
  obtain ⟨sl, a, b, four, i, hsl, hv, ha, hb, hfour, hi, hk⟩ := queue6_front bytes laws call
  obtain ⟨row, hrow, where_⟩ :=
    live_slot_spec bytes inst s m m1 call.rel released call.released (.V6 a b i)
  rw [hk] at where_
  rcases where_ with ⟨-, none_⟩ | ⟨below, -, r', e, item, -, live, fs, -, arr, -, -, -⟩
  · rw [found] at none_; cases none_
  · rw [found] at live
    cases live
    have ab : r'.abandoned = true := by
      obtain ⟨-, gs, -, -, -, ej⟩ := arr
      have := congrArg (fun x => x.2.abandoned) ej
      simp only [slot] at this
      rw [← this]; exact gone
    have lt : ¬ row ≥ S := fun g => by have := (UScalar.le_equiv _ _).mp g; omega
    have abd : reassembly6.Ip.abandoned_at inst s row = ok true := by
      unfold reassembly6.Ip.abandoned_at
      rw [links_get_some s.slots row below r' item, bind_ok]; simp only [ab]
    unfold reassembly6.Ip.queue6
    simp only [hsl, bind_ok, ha, hb, hfour, hi, hrow, lt, ↓reduceIte, abd, hs']


/-- RFC 8200 4.5 (`Receive6.inconsistentDrop`): a fragment of a live
reassembly that overlaps none of its fragments but whose end disagrees with
what is held (`EndFits`) is dropped; the walk ends with the released rows
freed. When the fragment is also an exact copy of a held one the engine
drops it as that (`Receive6.duplicate`), which the spec allows too. -/
theorem fragment6_inconsistentDrop {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val)
    (r : IpSpec.Reassembly) (found : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r)
    (live : r.abandoned = false)
    (disjoint : ∀ old ∈ r.fragments,
      ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    (bad : ¬ IpSpec.EndFits r.fragments r.last
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨sl, a, b, four, i, row, hd, fs, two, word, i7, start, eight, length, finish, data, c,
    i12, i13, sc, b1, hsl, hv, ha, hb, hfour, hi, hk, hrow, hhold, habd, htwo, hword, hi7,
    hstart, height, hlength, hfinish, hdata, hc, hi12, hi13, hscan, hb1, startV, finishV, moreV,
    holdF, perm, lastV, zeroV, rowV, dupV, ovlV, clrV, b1V, reachV, seenV, -⟩ :=
    queue6_setup bytes laws call kept.ecn kept.fragmentEnd
  have frags : heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) = r.fragments := by
    simp [heldFrags6, found]
  have below : ¬ row ≥ S := fun g => by
    have := rowV.mp ((UScalar.le_equiv _ _).mp g)
    rw [found] at this
    cases this
  rw [found] at habd
  simp only [Option.map_some, Option.getD_some, live] at habd
  cases c with
  | Overlap =>
    exfalso
    obtain ⟨f, hf, o⟩ := ovlV rfl
    rw [frags] at hf
    exact disjoint f hf o
  | Duplicate =>
    have same := dupV rfl
    rw [frags] at same
    refine fragment6_drop_of bytes call (.duplicate _ _ _ _ _ _ _ _ _ fp.val field.val r
      call.walked queueable fits found live same) (fun s' hs' => ?_)
    rw [fragment6_queues bytes laws call queueable fits]
    unfold reassembly6.Ip.queue6
    simp only [hsl, bind_ok, ha, hb, hfour, hi, hrow, below, ↓reduceIte, habd, htwo, hword, hi7,
      lift, hstart, height, hlength, hfinish, hhold, hdata, hc, hs', Bool.false_eq_true]
  | Clear =>
    have nb : b1 = false := by
      cases h : b1
      · rfl
      · exfalso
        have := b1V.mp h
        simp only [frags, found, Option.bind_some] at this
        exact bad this
    refine fragment6_drop_of bytes call (.inconsistentDrop _ _ _ _ _ _ _ _ _ fp.val field.val r
      call.walked queueable fits found live disjoint bad) (fun s' hs' => ?_)
    rw [fragment6_queues bytes laws call queueable fits]
    unfold reassembly6.Ip.queue6
    simp only [hsl, bind_ok, ha, hb, hfour, hi, hrow, below, ↓reduceIte, habd, htwo, hword, hi7,
      lift, hstart, height, hlength, hfinish, hhold, hdata, hc, hi12, hi13, hscan, hb1, nb, hs',
      Bool.false_eq_true]


/-! ## Freeing the released rows, then the fragment's own reassembly -/

/-- `free_released`'s loop from the `i`-th released row, with more rows
`extra` to free after it: it ends related to a spec state from which
freeing `extra` reaches the end state. -/
theorem free_released_loop_then {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (released : receive6.Released S) (cnt : released.count.val ≤ S.val) (extra : List Usize) :
    ∀ (k : Nat) (i : Usize) (s : engine.Ip B Q S F H) (m m2 : IpSpec.Machine),
      i.val + k = released.count.val → Rel bytes s m →
      FreesAll inst s m ((releasedRows released).drop i.val ++ extra) m2 →
      ∃ s' m', receive6.Ip.free_released_loop inst s released i = ok s' ∧ Rel bytes s' m' ∧
        FreesAll inst s' m' extra m2 ∧ Freed s s'
  | 0, i, s, m, m2, hk, rel, fr => by
    rw [receive6.Ip.free_released_loop]
    have ni : ¬ i < released.count := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [ni, ↓reduceIte]
    have e : (releasedRows released).drop i.val = [] := by
      simp [releasedRows]; omega
    rw [e, List.nil_append] at fr
    exact ⟨s, m, rfl, rel, fr, Freed.refl s⟩
  | k + 1, i, s, m, m2, hk, rel, fr => by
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
    rw [e, List.cons_append] at fr
    obtain ⟨m', fm, rest⟩ := fr
    obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m' fm
    have run1 : reassembly.Ip.free_slot inst s row = ok s1 := by
      obtain ⟨c, l, ch, f, v, -, -, run, -, -⟩ := freed
      exact run
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨s', m'', run, rel', fr', fd⟩ := free_released_loop_then inst released cnt extra k i1
      s1 m' m2 (by simp at hi1v; omega) rel1 (by simp at hi1v; rw [hi1v]; exact rest s1 freed)
    refine ⟨s', m'', ?_, rel', fr', (Freed.of_freedAt freed).trans fd⟩
    simp only [ilt, iS, ↓reduceIte, hrow, bind_ok, run1, hi1, run]

/-- A list relation extended by one related pair at the end. -/
theorem forall₂_concat {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x y}, R x y →
      List.Forall₂ R (xs ++ [x]) (ys ++ [y])
  | [], [], .nil, _, _, r => .cons r .nil
  | _ :: _, _ :: _, .cons h t, _, _, r => .cons h (forall₂_concat t r)

/-- The walk's released rows freed, then the live row `row` of the key `k`
(not among them): the engine ends related to the walk's spec state without
`k`, with only the slot tables, the fragments table and the storage
changed. -/
theorem free_released_then_slot {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rd : Released6 s m released m1) (row : Usize)
    (k : IpSpec.Key) (rk : RowKey s row k) (fresh : row ∉ releasedRows released) :
    ∃ s1 s2, receive6.Ip.free_released inst s released = ok s1 ∧
      reassembly.Ip.free_slot inst s1 row = ok s2 ∧ Rel bytes s2 (m1.put k none) ∧
      Freed s s2 := by
  obtain ⟨cnt, nd, ks, rows, rfl⟩ := rd
  have all := frees_of_rows bytes inst (releasedRows released ++ [row]) (ks ++ [k]) s m rel
    (List.nodup_append.mpr ⟨nd, List.nodup_singleton _, by
      intro a ha b hb e; rw [List.mem_singleton] at hb; subst hb; subst e; exact fresh ha⟩)
    (forall₂_concat rows rk)
  rw [List.foldl_append] at all
  simp only [List.foldl_cons, List.foldl_nil] at all
  obtain ⟨s1, m', run, rel1, ⟨m'', fm, rest⟩, fd⟩ := free_released_loop_then bytes inst released
    cnt [row] released.count.val 0#usize s m ((ks.foldl (fun m k => m.put k none) m).put k none)
      (by simp) rel (by simp only [show (0#usize).val = 0 from rfl, List.drop_zero]; exact all)
  obtain ⟨s2, freed, rel2⟩ := frees_rel bytes inst s1 m' rel1 row m'' fm
  have e := rest s2 freed
  simp only [FreesAll] at e
  rw [e]
  have fd2 := Freed.of_freedAt freed
  obtain ⟨c, l, ch, f, v, -, -, run2, -, -⟩ := freed
  exact ⟨s1, s2, run, run2, rel2, fd.trans fd2⟩

/-- The walk ends from `m1` in `m2`, the engine (its rows freed) related to
`m2`: the whole packet is a `LowerStep`. -/
theorem walk6_end {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m m1 m2 : IpSpec.Machine}
    {p0 p : List UInt8} {lm : Bool} {at_ : receive6.Walking}
    (w : Walk6 (conf s.config Q S F H) m p0 lm m1 p at_)
    (here : ReceiveAt (conf s.config Q S F H) m1 p at_ m2)
    (rel' : Rel bytes s' m2) (fr : Freed s s') :
    LowerStep bytes s m (.packet6 p0 lm) s' :=
  ⟨fr.config, fr.handles, m2,
    .accept (.packet6 m m2 m2 p0 lm w.wf w.addressed (w.into m2 here)
      (.done m2 rel'.controls rel'.errors)) (fr.config ▸ rel'.fits), rel'⟩

/-- RFC 3168 5.3 (`Receive6.ecnConflict`): a fragment that passes RFC 8200
4.5's checks, meets no held fragment and agrees with the known end, and
makes its reassembly mix CE with Not-ECT gives the reassembly up at once;
the engine frees the released rows, then the reassembly with its fragments
and storage. The engine's other paths are not reached: a new reassembly of
one fragment cannot mix codepoints. -/
theorem fragment6_ecnConflict {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val)
    (clean : ∀ r, m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r →
      r.abandoned = false ∧
      (∀ old ∈ r.fragments,
        ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    (conflict : ∀ code, ¬ IpSpec.ReassemblyEcn
      (IpSpec.accumulate m1.now (m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val))
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)
        (IpSpec.zeroIf6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val
          field.val at_.group (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))).fragments
        code) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨sl, a, b, four, i, row, hd, fs, two, word, i7, start, eight, length, finish, data, c,
    i12, i13, sc, b1, hsl, hv, ha, hb, hfour, hi, hk, hrow, hhold, habd, htwo, hword, hi7,
    hstart, height, hlength, hfinish, hdata, hc, hi12, hi13, hscan, hb1, startV, finishV, moreV,
    holdF, perm, lastV, zeroV, rowV, dupV, ovlV, clrV, b1V, reachV, seenV, -⟩ :=
    queue6_setup bytes laws call kept.ecn kept.fragmentEnd
  have gc : (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).ecn < 4 := by
    simp only [IpSpec.piece6]; omega
  have accFrags : (IpSpec.accumulate m1.now (m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val))
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)
      (IpSpec.zeroIf6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val
        field.val at_.group (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))).fragments =
      heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
        [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val] := by
    unfold IpSpec.accumulate heldFrags6
    cases m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) <;> simp
  have sub : ∀ e ∈ m1.slots, e ∈ m.slots := by
    obtain ⟨ks, -, m1eq, -⟩ := Released6.keys bytes call.rel call.released
    intro e he
    rw [m1eq, fold_put_none] at he
    exact (List.mem_filter.mp he).1
  have heldCodes : ∀ f ∈ heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val), f.ecn < 4 := by
    intro f hf
    cases look : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) with
    | none => simp [heldFrags6, look] at hf
    | some r =>
      obtain ⟨e, he, -, rfl⟩ := IpSpec.lookup_mem look
      simp only [heldFrags6, look, Option.map_some, Option.getD_some] at hf
      exact kept.ecn e (sub e he) f hf
  -- The fragments with the new one mix CE and Not-ECT.
  have mixed : sc.seen &&& 9#u8 = 9#u8 := by
    apply seenV.mpr
    by_contra no
    obtain ⟨code, okc⟩ := IpSpec.reassemblyEcn_available _ (by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact heldCodes f hf
      · rw [List.mem_singleton] at hf; subst hf; exact gc) no
    exact conflict code (by rw [accFrags]; exact okc)
  cases look : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) with
  | none =>
    exfalso
    have := seenV.mp mixed
    simp only [heldFrags6, look, Option.map_none, Option.getD_none, List.nil_append,
      List.map_cons, List.map_nil, List.mem_singleton] at this
    omega
  | some r =>
    obtain ⟨live, disj, endOk⟩ := clean r look
    have below : ¬ row ≥ S := fun g => by
      have := rowV.mp ((UScalar.le_equiv _ _).mp g)
      rw [look] at this
      cases this
    rw [look] at habd
    simp only [Option.map_some, Option.getD_some, live] at habd
    have frags : heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) = r.fragments := by
      simp [heldFrags6, look]
    have cc : c = .Clear := by
      cases c with
      | Clear => rfl
      | Duplicate =>
        exfalso
        obtain ⟨f, hf, sm⟩ := dupV rfl
        rw [frags] at hf
        exact (disj f hf).2 sm
      | Overlap =>
        exfalso
        obtain ⟨f, hf, o⟩ := ovlV rfl
        rw [frags] at hf
        exact (disj f hf).1 o
    subst cc
    have bt : b1 = true := b1V.mpr (by simp only [frags, look, Option.bind_some]; exact endOk)
    subst bt
    -- The row is held, with the fragment's key, and not released.
    obtain ⟨row', hrow', where_⟩ :=
      live_slot_spec bytes inst s m m1 call.rel released call.released (.V6 a b i)
    rw [hrow] at hrow'
    have e0 : row' = row := by simp only [ok.injEq] at hrow'; exact hrow'.symm
    subst row'
    rw [hk] at where_
    obtain ⟨okS, -, -, -, -, -⟩ := call.rel.slots
    rcases where_ with ⟨-, none_⟩ | ⟨rowS, notRel, r', e, item, hkey, -, -⟩
    · rw [look] at none_; cases none_
    have mem : row.val ∈ rowsOf s.slots s.slot_chain := by
      have := (okS.held row.val rowS).mp ⟨r', item⟩
      simpa using this
    have rk : RowKey s row (IpSpec.key6 (octets (bytes packet)) fp.val) :=
      ⟨mem, r', item, by rw [hkey, hk]⟩
    obtain ⟨s1, s2, hs1, hs2, rel2, fd⟩ :=
      free_released_then_slot bytes inst s m m1 call.rel released call.released row _ rk notRel
    refine ⟨s2, ?_, walk6_end bytes call.walk (.ecnConflict _ _ _ _ _ _ _ _ _ fp.val field.val
      call.walked queueable fits conflict) rel2 fd⟩
    rw [fragment6_queues bytes laws call queueable fits]
    unfold reassembly6.Ip.queue6
    simp only [hsl, bind_ok, ha, hb, hfour, hi, hrow, below, ↓reduceIte, habd, htwo, hword, hi7,
      lift, hstart, height, hlength, hfinish, hhold, hdata, hc, hi12, hi13, hscan, hb1, mixed,
      hs1, hs2, Bool.false_eq_true]


/-! ## Giving a packet up after an overlap (RFC 5722 4) -/

/-- `free_released`'s loop from the `i`-th released row keeps the key of a
held row that is not among the rows it frees. -/
theorem free_released_loop_keeps {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (released : receive6.Released S)
    (cnt : released.count.val ≤ S.val) (row : Usize) (k : IpSpec.Key) :
    ∀ (n : Nat) (i : Usize) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
      (ks : List IpSpec.Key),
      i.val + n = released.count.val → Rel bytes s m →
      ((releasedRows released).drop i.val).Nodup →
      List.Forall₂ (RowKey s) ((releasedRows released).drop i.val) ks →
      row ∉ (releasedRows released).drop i.val → RowKey s row k →
      ∀ s', receive6.Ip.free_released_loop inst s released i = ok s' → RowKey s' row k
  | 0, i, s, m, ks, hk, rel, nd, rows, out, rk, s', run => by
    rw [receive6.Ip.free_released_loop] at run
    have ni : ¬ i < released.count := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [ni, ↓reduceIte, ok.injEq] at run
    subst run
    exact rk
  | n + 1, i, s, m, ks, hk, rel, nd, rows, out, rk, s', run => by
    rw [receive6.Ip.free_released_loop] at run
    have ilt : i < released.count := (UScalar.lt_equiv _ _).mpr (by omega)
    have iS : i < S := (UScalar.lt_equiv _ _).mpr (by omega)
    have len : released.rows.val.length = S.val := released.rows.property
    have inside : i.val < released.rows.length := by
      simp only [Array.length]; omega
    obtain ⟨row0, hrow, hrowv⟩ := ok_of_spec (Array.index_usize_spec released.rows i inside)
    have e : (releasedRows released).drop i.val =
        row0 :: (releasedRows released).drop (i.val + 1) := by
      unfold releasedRows
      rw [take_count_drop_cons _ _ _ (by omega) (by omega), hrowv]
    rw [e] at nd rows out
    cases rows with
    | cons rk0 rest =>
      rename_i k0 ks'
      obtain ⟨fr, keep⟩ := free_one bytes inst s m rel row0 k0 rk0
      obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row0 _ fr
      have run1 : reassembly.Ip.free_slot inst s row0 = ok s1 := by
        obtain ⟨c, l, ch, f, v, -, -, run, -, -⟩ := freed
        exact run
      obtain ⟨i1, hi1, hi1v⟩ :=
        ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have i1v : i1.val = i.val + 1 := by simpa using hi1v
      simp only [ilt, iS, ↓reduceIte, hrow, bind_ok, run1, hi1] at run
      have nd' := List.nodup_cons.mp nd
      have ne : row ≠ row0 := fun h => out (h ▸ List.mem_cons_self)
      exact free_released_loop_keeps inst released cnt row k n i1 s1 (m.put k0 none) ks'
        (by omega) rel1 (by rw [i1v]; exact nd'.2)
        (by
          rw [i1v]
          exact forall₂_imp_mem rest (fun x hx y r => keep s1 freed x y
            (by rintro rfl; exact nd'.1 hx) r))
        (by rw [i1v]; exact fun h => out (List.mem_cons_of_mem _ h))
        (keep s1 freed row k ne rk) s' run

/-- `free_released` frees the released rows and keeps the key of every
other held row: the engine ends related to the walk's spec state. -/
theorem free_released_keeps {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rd : Released6 s m released m1) (row : Usize)
    (k : IpSpec.Key) (rk : RowKey s row k) (fresh : row ∉ releasedRows released) :
    ∃ s1, receive6.Ip.free_released inst s released = ok s1 ∧ Rel bytes s1 m1 ∧
      RowKey s1 row k ∧ Freed s s1 := by
  obtain ⟨s1, run, rel1, fd⟩ :=
    free_released_spec bytes inst s m rel released rd.1 m1 (rd.frees bytes inst rel)
  obtain ⟨cnt, nd, ks, rows, -⟩ := rd
  refine ⟨s1, run, rel1, ?_, fd⟩
  unfold receive6.Ip.free_released at run
  exact free_released_loop_keeps bytes inst released cnt row k released.count.val 0#usize s m ks
    (by simp) rel (by simpa using nd) (by simpa using rows) (by simpa using fresh) rk s1 run

/-- `abandon6` on the held row of the key `k` (RFC 5722 4, `Receive6.overlap`):
the reassembly moves last in the slot chain, its fragments are freed, and it
stays, empty and marked, with its key and its first arrival; its charge
less the charge of the empty reassembly is released. The engine is related
to the spec's `m.put k (some (abandon r))`, with only the slot tables, the
fragments table and the storage changed. -/
theorem abandon6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (row : Usize)
    (k : IpSpec.Key) (rk : RowKey s row k) (r : IpSpec.Reassembly)
    (look : m.lookup k = some r) :
    ∃ s', reassembly6.Ip.abandon6 inst s row = ok s' ∧
      Rel bytes s' (m.put k (some (IpSpec.abandon r))) ∧ Freed s s' := by
  obtain ⟨p, hp, hrow, kp⟩ := rowKey_pos bytes rel rk
  have rowS : row.val < S.val := released_row_lt bytes rel rk
  obtain ⟨okS, xs, holdS, okF, inSlots, rin⟩ := rel.slots
  have lenx := inSlots.length_eq
  have hpx : p < xs.length := by omega
  have rv : r = m.slots[p].2 := by
    have := lookup_slot m p hp rel.distinct
    rw [kp, look] at this
    exact Option.some.inj this
  have keyEq : key xs[p].key = k := by rw [← slot_key bytes inSlots p hpx hp, kp]
  obtain ⟨fs, holdF, ⟨-, gs, -, -, held_, he⟩, -⟩ := inSlots.get hpx hp
  simp only [List.get_eq_getElem] at he held_ holdF
  obtain ⟨j, hj, item⟩ := holdS.items p hpx
  rw [hrow] at hj
  cases hj
  have rn : ¬ row ≥ S := fun g => by have := (UScalar.le_equiv _ _).mp g; omega
  -- The reassembly's charge.
  have st := rel.storage
  have oldCharge := storageList_eraseIdx (fun e : IpSpec.Key × IpSpec.Reassembly =>
    e.1.storage + e.2.storage) m.slots p hp
  have below : 1 + m.slots[p].1.storage + m.slots[p].2.storage ≤ s.storage.val := by
    unfold IpSpec.Machine.storage at st
    omega
  have small : 1 + (slot bytes xs[p] gs).1.storage + (slot bytes xs[p] gs).2.storage < 2 ^ 64 := by
    rw [← he]; have bounds : s.storage.val < 2 ^ 64 := s.storage.hBounds; omega
  obtain ⟨c, hc, cv⟩ := slot_storage_spec bytes inst.coreconvertAsRefSelfSliceU8Inst xs[p] gs
    (rin _ (List.getElem_mem hpx)) held_ small
  rw [← he] at cv
  have charge : engine.Ip.slot_charge inst s row = ok c := by
    unfold engine.Ip.slot_charge
    rw [links_get_some s.slots row rowS xs[p] item, bind_ok]
    exact hc
  -- The row moves last in the slot chain.
  obtain ⟨l, ch, move, goodS, storedS, rows, items, -, -, -⟩ :=
    move_to_back_spec s.slots s.slot_chain xs okS holdS rel.sizes.2.1 p hpx row hrow
  have frRun : reassembly.Ip.slot_fragments inst { s with slots := l, slot_chain := ch } row =
      ok xs[p].fragments := by
    simp [reassembly.Ip.slot_fragments,
      links_get_some l row rowS xs[p] (by rw [items]; exact item)]
  -- Its fragments are freed.
  have splitF := map_split (fun r : engine.Reassembly B => r.fragments) xs p hpx
  rw [splitF] at okF
  obtain ⟨f, hf, okF', others⟩ := free_chain_spec _ _ fs s.fragments xs[p].fragments okF holdF
  -- It is written back empty and marked.
  have lenE : (xs.eraseIdx p).length = xs.length - 1 := List.length_eraseIdx_of_lt hpx
  have hp' : (xs.eraseIdx p).length < (xs.eraseIdx p ++ [xs[p]]).length := by simp
  have rowAt : (rowsOf l ch)[(xs.eraseIdx p).length]? = some row.val := by
    rw [rows]
    have len : ((rowsOf s.slots s.slot_chain).eraseIdx p).length = (xs.eraseIdx p).length := by
      rw [List.length_eraseIdx_of_lt (by simpa [rowsOf, chainRows_length, holdS.length] using hpx),
        lenE]
      simp [rowsOf, chainRows_length, holdS.length]
    simp [← len]
  let x0 : engine.Reassembly B := xs[p]
  let y : engine.Reassembly B :=
    { x0 with
      fragments := types.Chain.EMPTY
      held := (0#u64)
      last := none
      zero := none
      abandoned := true }
  obtain ⟨back, gm, goodS', storedS', -, -, itemY, -⟩ :=
    get_mut_spec l [ch] ch (List.mem_singleton_self _) (xs.eraseIdx p ++ [xs[p]]) goodS storedS
      _ hp' row rowAt y
  have atLast : (xs.eraseIdx p ++ [xs[p]])[(xs.eraseIdx p).length] = xs[p] := by simp
  rw [atLast] at gm
  have setLast : (xs.eraseIdx p ++ [xs[p]]).set (xs.eraseIdx p).length y = xs.eraseIdx p ++ [y] := by
    simp
  rw [setLast] at storedS'
  -- The charge of the empty reassembly.
  have yKey : (slot bytes y []).1 = k := keyEq
  have yStore : (slot bytes y []).2.storage = 0 := by
    simp [slot, y, IpSpec.Reassembly.storage, IpSpec.storageList, Admission.charge]
  obtain ⟨kc, hkc, kcv⟩ := slot_storage_spec bytes inst.coreconvertAsRefSelfSliceU8Inst y []
    (fun z hz => by simp [y] at hz) (by simp [y, IpSpec.storageList, Admission.charge])
    (by rw [yKey, yStore, ← kp]; have bounds : s.storage.val < 2 ^ 64 := s.storage.hBounds; omega)
  rw [yKey, yStore] at kcv
  have newCharge : engine.Ip.slot_charge inst
      { s with slots := back (some y), slot_chain := ch, fragments := f } row = ok kc := by
    unfold engine.Ip.slot_charge
    rw [links_get_some (back (some y)) row rowS y itemY, bind_ok]
    exact hkc
  have kcLe : kc.val ≤ c.val := by rw [kcv, cv, ← kp]; omega
  obtain ⟨i, hi, iv⟩ := ok_of_spec (U64.sub_spec (x := c) (y := kc) kcLe)
  have iv : i.val = c.val - kc.val := iv.1
  obtain ⟨v, hrel, hvv⟩ := release_storage_spec inst
    { s with slots := back (some y), slot_chain := ch, fragments := f } i
    (by simp only; rw [iv, cv]; omega)
  have run : reassembly6.Ip.abandon6 inst s row =
      ok { s with slots := back (some y), slot_chain := ch, fragments := f, storage := v } := by
    unfold reassembly6.Ip.abandon6
    simp [rn, charge, move, frRun, hf, gm]
    simp only [y, x0] at newCharge hrel ⊢
    simp only [newCharge, bind_ok, hi, hrel]
  refine ⟨_, run, ?_, ⟨back (some y), ch, f, v, rfl⟩⟩
  -- The spec's slots: the others in order, then the empty reassembly.
  have filt : m.slots.filter (fun e => e.1 != k) = m.slots.eraseIdx p := by
    rw [← kp]; exact filter_key_eraseIdx _ p hp rel.distinct
  have put : (m.put k (some (IpSpec.abandon r))).slots =
      m.slots.eraseIdx p ++ [(k, IpSpec.abandon r)] := by
    rw [IpSpec.Machine.put_eq]; simp only [filt]
  have arranged : Arranged bytes y [] (k, IpSpec.abandon r) := by
    refine ⟨List.Pairwise.nil, [], List.Perm.nil, by simp,
      by simp [y, IpSpec.storageList, Admission.charge], ?_⟩
    rw [rv, he]
    simp only [slot, IpSpec.abandon, List.map_nil, Option.map_none, y, x0]
    rw [keyEq]
  have chains : ∀ x ∈ xs.eraseIdx p, x.fragments ∈
      (xs.take p).map (fun r : engine.Reassembly B => r.fragments) ++
        (xs.drop (p + 1)).map (fun r : engine.Reassembly B => r.fragments) := by
    intro x hx
    rw [← map_eraseIdx_split]
    exact List.mem_map_of_mem hx
  have inSlots' : List.Forall₂ (fun r e => ∃ fs, ChainHolds f r.fragments fs ∧
      Arranged bytes r fs e ∧ ∀ a ∈ fs, FragmentIn bytes a) (xs.eraseIdx p ++ [y])
      (m.put k (some (IpSpec.abandon r))).slots := by
    rw [put]
    refine forall₂_append (forall₂_imp_mem (forall₂_eraseIdx inSlots p) ?_)
      (.cons ⟨[], holds_empty f rel.sizes.2.2, arranged, by simp⟩ .nil)
    intro x hx e ⟨gs', hold', arr', fin'⟩
    exact ⟨gs', ((others _ (chains x hx)).2 gs' hold'), arr', fin'⟩
  have okF'' : LinksOk f ((xs.eraseIdx p ++ [y]).map (fun r => r.fragments)) := by
    have := linksOk_empty okF'
    rw [← map_eraseIdx_split] at this
    simpa [y] using this
  have rin' : ∀ a ∈ xs.eraseIdx p ++ [y], ReassemblyIn bytes a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact rin a (List.mem_of_mem_eraseIdx ha)
    · rw [List.mem_singleton] at ha
      subst ha
      intro z hz
      simp [y] at hz
  -- The storage.
  have bal : (m.put k (some (IpSpec.abandon r))).storage +
      IpSpec.storageList (fun e => e.1.storage + e.2.storage) m.slots =
      m.storage + IpSpec.storageList (fun e => e.1.storage + e.2.storage)
        (m.put k (some (IpSpec.abandon r))).slots := by
    unfold IpSpec.Machine.storage IpSpec.Machine.put
    dsimp only
    omega
  have newList : IpSpec.storageList (fun e : IpSpec.Key × IpSpec.Reassembly =>
      e.1.storage + e.2.storage) (m.put k (some (IpSpec.abandon r))).slots =
      IpSpec.storageList (fun e : IpSpec.Key × IpSpec.Reassembly => e.1.storage + e.2.storage)
        (m.slots.eraseIdx p) + (1 + (k.storage + 0)) := by
    rw [put]
    simp only [IpSpec.storageList, Admission.charge_append, Admission.charge_singleton]
    simp [IpSpec.abandon, IpSpec.Reassembly.storage, IpSpec.storageList, Admission.charge]
  have storage : v.val = (m.put k (some (IpSpec.abandon r))).storage := by
    rw [hvv]
    simp only at iv ⊢
    rw [iv, cv, kcv, ← kp]
    rw [newList, oldCharge, ← kp] at bal
    rw [st] at bal
    omega
  have budget : (m.put k (some (IpSpec.abandon r))).storage ≤ s.config.state_budget.val := by
    have := rel.fits.1
    simp only [conf] at this
    rw [← storage, hvv, iv]
    rw [rel.storage] at this
    omega
  have frags : ((m.put k (some (IpSpec.abandon r))).slots.map
      (fun e => e.2.fragments.length)).sum ≤ F.val := by
    let g : IpSpec.Key × IpSpec.Reassembly → Nat := fun e => e.2.fragments.length
    have old : (m.slots.map g).sum ≤ F.val := by
      have := rel.fits.2.2.2.2.2.1
      simpa only [conf] using this
    have split : (m.slots.map g).sum = ((m.slots.eraseIdx p).map g).sum + g m.slots[p] := by
      rw [((perm_eraseIdx_back m.slots p hp).map g).sum_eq, List.map_append, List.sum_append]
      simp
    have last : g (k, IpSpec.abandon r) = 0 := by simp [g, IpSpec.abandon]
    show (((m.put k (some (IpSpec.abandon r))).slots).map g).sum ≤ F.val
    rw [put, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, last]
    omega
  have mem : ∀ e ∈ (m.put k (some (IpSpec.abandon r))).slots,
      e ∈ m.slots ∨ e = (k, IpSpec.abandon r) := by
    intro e he
    rw [put] at he
    rcases List.mem_append.mp he with he | he
    · exact .inl (List.mem_of_mem_eraseIdx he)
    · exact .inr (List.mem_singleton.mp he)
  have atP : m.slots[p] ∈ m.slots := List.getElem_mem hp
  have fresh : IpSpec.Fresh (conf s.config Q S F H) (m.put k (some (IpSpec.abandon r))) := by
    intro e he
    rcases mem e he with he | rfl
    · exact rel.freshSlots e he
    · have := rel.freshSlots _ atP
      rw [kp, ← rv] at this
      exact this
  have headers : ∀ e ∈ (m.put k (some (IpSpec.abandon r))).slots, IpSpec.ZeroHasHeader e := by
    intro e he
    rcases mem e he with he | rfl
    · exact rel.zeroHeaders e he
    · intro z hz
      simp [IpSpec.abandon] at hz
  exact {
    now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
    errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
    sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
    icmp := rel.icmp, delivered := rel.delivered
    slots := ⟨goodS', xs.eraseIdx p ++ [y], storedS', okF'', inSlots', rin'⟩
    recent := rel.recent, sent := rel.sent, paths := rel.paths, routes := rel.routes
    failed := rel.failed, controls := rel.controls, errors := rel.errors
    storage := storage.symm
    fits := ⟨budget, rel.fits.2.1, rel.fits.2.2.1, rel.fits.2.2.2.1,
      rel.fits.2.2.2.2.1, frags, rel.fits.2.2.2.2.2.2⟩
    distinct := IpSpec.distinct_put _ _ _ rel.distinct
    oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
    routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
    freshSlots := fresh, zeroHeaders := headers, valid := rel.valid
    issued := rel.issued, ids := rel.ids }

/-- RFC 8200 4.5, RFC 5722 4 (`Receive6.duplicate`, `Receive6.overlap`): a
fragment of a live reassembly that is an exact copy of a held fragment, or
shares an octet with one, ends the walk. When the engine finds an exact copy
first it drops the fragment alone (`duplicate`, which RFC 8200 4.5 lets it
detect); otherwise the overlapping fragment gives the packet up: the
released rows are freed, the reassembly's fragments are freed, and the
reassembly stays, empty and marked, until its deadline (`overlap`). -/
theorem fragment6_collides {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val)
    (r : IpSpec.Reassembly) (found : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r)
    (live : r.abandoned = false)
    (collides :
      (∃ old ∈ r.fragments,
        IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∨
      (∃ old ∈ r.fragments,
        IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨sl, a, b, four, i, row, hd, fs, two, word, i7, start, eight, length, finish, data, c,
    i12, i13, sc, b1, hsl, hv, ha, hb, hfour, hi, hk, hrow, hhold, habd, htwo, hword, hi7,
    hstart, height, hlength, hfinish, hdata, hc, hi12, hi13, hscan, hb1, startV, finishV, moreV,
    holdF, perm, lastV, zeroV, rowV, dupV, ovlV, clrV, b1V, reachV, seenV, -⟩ :=
    queue6_setup bytes laws call kept.ecn kept.fragmentEnd
  have frags : heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) = r.fragments := by
    simp [heldFrags6, found]
  have below : ¬ row ≥ S := fun g => by
    have := rowV.mp ((UScalar.le_equiv _ _).mp g)
    rw [found] at this
    cases this
  rw [found] at habd
  simp only [Option.map_some, Option.getD_some, live] at habd
  cases c with
  | Duplicate =>
    have same := dupV rfl
    rw [frags] at same
    refine fragment6_drop_of bytes call (.duplicate _ _ _ _ _ _ _ _ _ fp.val field.val r
      call.walked queueable fits found live same) (fun s' hs' => ?_)
    rw [fragment6_queues bytes laws call queueable fits]
    unfold reassembly6.Ip.queue6
    simp only [hsl, bind_ok, ha, hb, hfour, hi, hrow, below, ↓reduceIte, habd, htwo, hword, hi7,
      lift, hstart, height, hlength, hfinish, hhold, hdata, hc, hs', Bool.false_eq_true]
  | Clear =>
    exfalso
    rcases collides with ⟨f, hf, sm⟩ | ⟨f, hf, o⟩
    · rw [← frags] at hf
      exact (clrV rfl f hf).2 sm
    · rw [← frags] at hf
      exact (clrV rfl f hf).1 o
  | Overlap =>
    obtain ⟨f, hf, o⟩ := ovlV rfl
    rw [frags] at hf
    have collision : ∃ old ∈ r.fragments,
        IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) :=
      ⟨f, hf, o⟩
    -- The row is held, with the fragment's key, and not released.
    obtain ⟨row', hrow', where_⟩ :=
      live_slot_spec bytes inst s m m1 call.rel released call.released (.V6 a b i)
    rw [hrow] at hrow'
    have e0 : row' = row := by simp only [ok.injEq] at hrow'; exact hrow'.symm
    subst row'
    rw [hk] at where_
    obtain ⟨okS, -, -, -, -, -⟩ := call.rel.slots
    rcases where_ with ⟨-, none_⟩ | ⟨rowS, notRel, r', e, item, hkey, -, -⟩
    · rw [found] at none_; cases none_
    have mem : row.val ∈ rowsOf s.slots s.slot_chain := by
      have := (okS.held row.val rowS).mp ⟨r', item⟩
      simpa using this
    have rk : RowKey s row (IpSpec.key6 (octets (bytes packet)) fp.val) :=
      ⟨mem, r', item, by rw [hkey, hk]⟩
    obtain ⟨s1, hs1, rel1, rk1, fd1⟩ :=
      free_released_keeps bytes inst s m m1 call.rel released call.released row _ rk notRel
    obtain ⟨s2, hs2, rel2, fd2⟩ := abandon6_spec bytes inst s1 m1 rel1 row _ rk1 r found
    refine ⟨s2, ?_, walk6_end bytes call.walk (.overlap _ _ _ _ _ _ _ _ _ fp.val field.val r
      call.walked queueable fits found live collision) rel2 (fd1.trans fd2)⟩
    rw [fragment6_queues bytes laws call queueable fits]
    unfold reassembly6.Ip.queue6
    simp only [hsl, bind_ok, ha, hb, hfour, hi, hrow, below, ↓reduceIte, habd, htwo, hword, hi7,
      lift, hstart, height, hlength, hfinish, hhold, hdata, hc, hs1, hs2, Bool.false_eq_true]
end Reassembly6

end IpRust

#print axioms IpRust.free_released_spec
#print axioms IpRust.walk6_drop
#print axioms IpRust.fragment6_front
#print axioms IpRust.receive6_atomic_inv
#print axioms IpRust.fragment6_atomic
#print axioms IpRust.byte_after_spec
#print axioms IpRust.headers_included_spec
#print axioms IpRust.fragment6_oversizeDrop
#print axioms IpRust.collision_spec
#print axioms IpRust.Released6.keys
#print axioms IpRust.slot_of_any
#print axioms IpRust.holds_spec
#print axioms IpRust.live_slot_spec
#print axioms IpRust.fragment6_full
#print axioms IpRust.fragment6_abandoned
#print axioms IpRust.queue6_held
#print axioms IpRust.ends_fit6_spec
#print axioms IpRust.queue6_setup
#print axioms IpRust.fragment6_inconsistentDrop
#print axioms IpRust.free_released_then_slot
#print axioms IpRust.fragment6_ecnConflict
#print axioms IpRust.free_released_keeps
#print axioms IpRust.abandon6_spec
#print axioms IpRust.fragment6_collides
