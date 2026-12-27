import FictionetLayerTcp.Groups.icmp_Reading
import Library
import FictionetLayerTcp.Groups.icmp_reading

/-! # `icmp::reading`, the one place proofs read it

`reading` says what an ICMP or `ICMPv6` error means to TCP. In `ICMPv6`
(`v6`), a Packet Too Big (type 2) reports the MTU in the four octets after
the checksum; a Destination Unreachable (type 1) with code 1 or 4 is hard;
anything else is soft. In ICMP, a Source Quench (type 4) is `Quench`; a
Destination Unreachable (type 3) with code 4 reports the Next-Hop MTU in the
last two of the four octets, and with code 2 or 3 it is hard; anything else
is soft. It always answers.

`reading_effect` states a run as `ReadingRun`. It is the only proof that
unfolds `icmp.reading`. Read a run with
`cases (reading_effect …).mp h with | quench … | tooBigV4 … | … => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Octet `i` of the four after the checksum, as a number. -/
def restAt (msg : fictionet_interface_datagrams.IcmpMessage) (i : Nat) : Nat :=
  (msg.rest.val.getD i 0#u8).val

/-- The MTU an `ICMPv6` Packet Too Big reports: all four octets, high first. -/
def mtuV6 (msg : fictionet_interface_datagrams.IcmpMessage) : U32 :=
  ⟨BitVec.ofNat 32 (restAt msg 0 * 2 ^ 24 + restAt msg 1 * 2 ^ 16 + restAt msg 2 * 2 ^ 8 + restAt msg 3)⟩

/-- The Next-Hop MTU an ICMP fragmentation needed reports: the last two
octets, high first. -/
def mtuV4 (msg : fictionet_interface_datagrams.IcmpMessage) : U32 :=
  ⟨BitVec.ofNat 32 (restAt msg 2 * 2 ^ 8 + restAt msg 3)⟩

/-- What a run of `reading` answered. -/
inductive ReadingRun (msg : fictionet_interface_datagrams.IcmpMessage) : Bool → icmp.Reading → Prop
  /-- ICMP Source Quench. -/
  | quench (kind : msg.kind = 4#u8) : ReadingRun msg false .Quench
  /-- ICMP fragmentation needed: the Next-Hop MTU. -/
  | tooBigV4 (kind : msg.kind = 3#u8) (code : msg.code = 4#u8) :
      ReadingRun msg false (.TooBig (mtuV4 msg))
  /-- ICMP protocol or port unreachable: hard. -/
  | hardV4 (kind : msg.kind = 3#u8) (code : msg.code = 2#u8 ∨ msg.code = 3#u8) :
      ReadingRun msg false .Hard
  /-- Any other ICMP error: soft. -/
  | softV4 (notQuench : msg.kind ≠ 4#u8)
      (notUnreachable : msg.kind = 3#u8 → msg.code ≠ 2#u8 ∧ msg.code ≠ 3#u8 ∧ msg.code ≠ 4#u8) :
      ReadingRun msg false .Soft
  /-- `ICMPv6` Packet Too Big: the MTU. -/
  | tooBigV6 (kind : msg.kind = 2#u8) : ReadingRun msg true (.TooBig (mtuV6 msg))
  /-- `ICMPv6` Destination Unreachable, code 1 or 4: hard. -/
  | hardV6 (kind : msg.kind = 1#u8) (code : msg.code = 1#u8 ∨ msg.code = 4#u8) :
      ReadingRun msg true .Hard
  /-- Any other `ICMPv6` error: soft. -/
  | softV6 (notTooBig : msg.kind ≠ 2#u8)
      (notHard : msg.kind = 1#u8 → msg.code ≠ 1#u8 ∧ msg.code ≠ 4#u8) :
      ReadingRun msg true .Soft

private theorem rest_index (msg : fictionet_interface_datagrams.IcmpMessage) (i : Usize)
    (bound : i.val < 4) :
    Array.index_usize msg.rest i = ok (msg.rest.val.getD i.val 0#u8) := by
  obtain ⟨value, read, atIndex⟩ := Library.ok_of_spec
    (Array.index_usize_spec msg.rest i (by simpa using bound))
  rw [read, atIndex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using bound)]
  rfl

private theorem shift_run (x : U8) (k : I32) (bits : Nat) (positive : 0 ≤ k.val)
    (small : k.val < 32) (toNat : k.toNat = bits) (fits : x.val * 2 ^ bits < 2 ^ 32) :
    ∃ y : U32, (UScalar.cast .U32 x <<< k) = ok y ∧ y.val = x.val * 2 ^ bits := by
  obtain ⟨y, run, value, -⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 x) k (UScalar.size .U32) positive small rfl)
  refine ⟨y, run, ?_⟩
  rw [value, U8.cast_U32_val_eq]
  change x.val <<< k.toNat % _ = _
  rw [toNat, Nat.shiftLeft_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt fits

private theorem or_add (a b k : Nat) (below : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt below]

private theorem or_mul (x y k : Nat) : x * 2 ^ k ||| y * 2 ^ k = (x ||| y) * 2 ^ k := by
  simp only [← Nat.shiftLeft_eq, Nat.shiftLeft_or_distrib]

/-- `mtuV6` as a number. -/
theorem mtuV6_val (msg : fictionet_interface_datagrams.IcmpMessage) :
    (mtuV6 msg).val = restAt msg 0 * 2 ^ 24 + restAt msg 1 * 2 ^ 16 + restAt msg 2 * 2 ^ 8 + restAt msg 3 := by
  have a : restAt msg 0 < 2 ^ 8 := (msg.rest.val.getD 0 0#u8).hBounds
  have b : restAt msg 1 < 2 ^ 8 := (msg.rest.val.getD 1 0#u8).hBounds
  have c : restAt msg 2 < 2 ^ 8 := (msg.rest.val.getD 2 0#u8).hBounds
  have d : restAt msg 3 < 2 ^ 8 := (msg.rest.val.getD 3 0#u8).hBounds
  rw [mtuV6, CodecMeaning.uscalar_mk_val]
  change (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- `mtuV4` as a number. -/
theorem mtuV4_val (msg : fictionet_interface_datagrams.IcmpMessage) :
    (mtuV4 msg).val = restAt msg 2 * 2 ^ 8 + restAt msg 3 := by
  have c : restAt msg 2 < 2 ^ 8 := (msg.rest.val.getD 2 0#u8).hBounds
  have d : restAt msg 3 < 2 ^ 8 := (msg.rest.val.getD 3 0#u8).hBounds
  rw [mtuV4, CodecMeaning.uscalar_mk_val]
  change (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem v6_run (msg : fictionet_interface_datagrams.IcmpMessage) :
    (do
      let i ← Array.index_usize msg.rest 0#usize
      let i1 ← lift (UScalar.cast .U32 i)
      let i2 ← i1 <<< 24#i32
      let i3 ← Array.index_usize msg.rest 1#usize
      let i4 ← lift (UScalar.cast .U32 i3)
      let i5 ← i4 <<< 16#i32
      let i6 ← lift (i2 ||| i5)
      let i7 ← Array.index_usize msg.rest 2#usize
      let i8 ← lift (UScalar.cast .U32 i7)
      let i9 ← i8 <<< 8#i32
      let mtu ← lift (i6 ||| i9)
      let i10 ← Array.index_usize msg.rest 3#usize
      let i11 ← lift (UScalar.cast .U32 i10)
      let i12 ← lift (mtu ||| i11)
      ok (icmp.Reading.TooBig i12)) = ok (.TooBig (mtuV6 msg)) := by
  have a : restAt msg 0 < 2 ^ 8 := (msg.rest.val.getD 0 0#u8).hBounds
  have b : restAt msg 1 < 2 ^ 8 := (msg.rest.val.getD 1 0#u8).hBounds
  have c : restAt msg 2 < 2 ^ 8 := (msg.rest.val.getD 2 0#u8).hBounds
  have d : restAt msg 3 < 2 ^ 8 := (msg.rest.val.getD 3 0#u8).hBounds
  obtain ⟨high, highRun, highVal⟩ := shift_run (msg.rest.val.getD 0 0#u8) 24#i32 24
    (by decide) (by decide) (by decide) (by unfold restAt at a; omega)
  obtain ⟨middle, middleRun, middleVal⟩ := shift_run (msg.rest.val.getD 1 0#u8) 16#i32 16
    (by decide) (by decide) (by decide) (by unfold restAt at b; omega)
  obtain ⟨low, lowRun, lowVal⟩ := shift_run (msg.rest.val.getD 2 0#u8) 8#i32 8
    (by decide) (by decide) (by decide) (by unfold restAt at c; omega)
  simp only [rest_index msg 0#usize (by decide), rest_index msg 1#usize (by decide),
    rest_index msg 2#usize (by decide), rest_index msg 3#usize (by decide), lift, bind_ok]
  simp only [show (0#usize).val = 0 by decide, show (1#usize).val = 1 by decide,
    show (2#usize).val = 2 by decide, show (3#usize).val = 3 by decide, highRun, middleRun,
    lowRun, bind_ok]
  congr 2
  apply UScalar.eq_of_val_eq
  rw [mtuV6_val]
  simp only [UScalar.val_or, highVal, middleVal, lowVal, U8.cast_U32_val_eq]
  change restAt msg 0 * 2 ^ 24 ||| restAt msg 1 * 2 ^ 16 ||| restAt msg 2 * 2 ^ 8 ||| restAt msg 3 = _
  rw [show restAt msg 0 * 2 ^ 24 = (restAt msg 0 * 2 ^ 8) * 2 ^ 16 by omega, or_mul,
    or_add _ _ 8 b, show (restAt msg 0 * 2 ^ 8 + restAt msg 1) * 2 ^ 16 =
      ((restAt msg 0 * 2 ^ 8 + restAt msg 1) * 2 ^ 8) * 2 ^ 8 by omega, or_mul, or_add _ _ 8 c,
    or_add _ _ 8 d]
  omega

private theorem v4_run (msg : fictionet_interface_datagrams.IcmpMessage) :
    (do
      let i ← Array.index_usize msg.rest 2#usize
      let i1 ← lift (UScalar.cast .U32 i)
      let i2 ← i1 <<< 8#i32
      let i3 ← Array.index_usize msg.rest 3#usize
      let i4 ← lift (UScalar.cast .U32 i3)
      let i5 ← lift (i2 ||| i4)
      ok (icmp.Reading.TooBig i5)) = ok (.TooBig (mtuV4 msg)) := by
  have c : restAt msg 2 < 2 ^ 8 := (msg.rest.val.getD 2 0#u8).hBounds
  have d : restAt msg 3 < 2 ^ 8 := (msg.rest.val.getD 3 0#u8).hBounds
  obtain ⟨low, lowRun, lowVal⟩ := shift_run (msg.rest.val.getD 2 0#u8) 8#i32 8
    (by decide) (by decide) (by decide) (by unfold restAt at c; omega)
  simp only [rest_index msg 2#usize (by decide), rest_index msg 3#usize (by decide), lift, bind_ok]
  simp only [show (2#usize).val = 2 by decide, show (3#usize).val = 3 by decide, lowRun, bind_ok]
  congr 2
  apply UScalar.eq_of_val_eq
  rw [mtuV4_val]
  simp only [UScalar.val_or, lowVal, U8.cast_U32_val_eq]
  change restAt msg 2 * 2 ^ 8 ||| restAt msg 3 = _
  rw [or_add _ _ 8 d]

/-- `reading`, stated once: every run is one `ReadingRun`, and every
`ReadingRun` is a run. -/
theorem reading_effect (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (said : icmp.Reading) : icmp.reading msg v6 = ok said ↔ ReadingRun msg v6 said := by
  constructor
  · intro run
    unfold icmp.reading at run
    cases v6 <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · split at run
      · rename_i four
        cases Library.ok_inj run
        exact .quench (kind := four)
      · rename_i four
        split at run
        · rename_i three
          split at run
          · rename_i code
            rw [v4_run] at run
            cases Library.ok_inj run
            exact .tooBigV4 (kind := three) (code := code)
          · rename_i notFour
            split at run
            · rename_i code
              cases Library.ok_inj run
              exact .hardV4 (kind := three) (code := by simpa using code)
            · rename_i code
              cases Library.ok_inj run
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at code
              obtain ⟨notTwo, notThree⟩ := code
              exact .softV4 (notQuench := four)
                (notUnreachable := fun _ => ⟨notTwo, notThree, notFour⟩)
        · rename_i three
          cases Library.ok_inj run
          exact .softV4 (notQuench := four) (notUnreachable := fun h => absurd h three)
    · split at run
      · rename_i two
        rw [v6_run] at run
        cases Library.ok_inj run
        exact .tooBigV6 (kind := two)
      · rename_i notTwo
        split at run
        · rename_i one
          split at run
          · rename_i code
            cases Library.ok_inj run
            exact .hardV6 (kind := one) (code := by simpa using code)
          · rename_i code
            cases Library.ok_inj run
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at code
            exact .softV6 (notTooBig := notTwo) (notHard := fun _ => code)
        · rename_i notOne
          cases Library.ok_inj run
          exact .softV6 (notTooBig := notTwo) (notHard := fun one => absurd one notOne)
  · intro run
    unfold icmp.reading
    match run with
    | .quench (kind := kind) => simp [kind]
    | .tooBigV4 (kind := kind) (code := code) => simp [kind, code, v4_run]
    | .hardV4 (kind := kind) (code := code) => rcases code with code | code <;> simp [kind, code]
    | .softV4 (notQuench := notQuench) (notUnreachable := notUnreachable) =>
      by_cases three : msg.kind = 3#u8
      · obtain ⟨two, third, four⟩ := notUnreachable three
        simp [three, two, third, four]
      · simp [notQuench, three]
    | .tooBigV6 (kind := kind) => simp [kind, v6_run]
    | .hardV6 (kind := kind) (code := code) => rcases code with code | code <;> simp [kind, code]
    | .softV6 (notTooBig := notTooBig) (notHard := notHard) =>
      by_cases one : msg.kind = 1#u8
      · obtain ⟨first, four⟩ := notHard one
        simp [one, first, four]
      · simp [notTooBig, one]

/-- Every ICMP message has one of the native reading outcomes. -/
theorem reading_answers (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) :
    ∃ said, ReadingRun msg v6 said := by
  cases v6 with
  | false =>
    by_cases quench : msg.kind = 4#u8
    · exact ⟨_, .quench (kind := quench)⟩
    · by_cases unreachable : msg.kind = 3#u8
      · by_cases tooBig : msg.code = 4#u8
        · exact ⟨_, .tooBigV4 (kind := unreachable) (code := tooBig)⟩
        · by_cases hard : msg.code = 2#u8 ∨ msg.code = 3#u8
          · exact ⟨_, .hardV4 (kind := unreachable) (code := hard)⟩
          · exact ⟨_, .softV4 (notQuench := quench)
              (notUnreachable := fun _ => ⟨fun h => hard (.inl h), fun h => hard (.inr h), tooBig⟩)⟩
      · exact ⟨_, .softV4 (notQuench := quench)
          (notUnreachable := fun h => absurd h unreachable)⟩
  | true =>
    by_cases tooBig : msg.kind = 2#u8
    · exact ⟨_, .tooBigV6 (kind := tooBig)⟩
    · by_cases unreachable : msg.kind = 1#u8
      · by_cases hard : msg.code = 1#u8 ∨ msg.code = 4#u8
        · exact ⟨_, .hardV6 (kind := unreachable) (code := hard)⟩
        · exact ⟨_, .softV6 (notTooBig := tooBig)
            (notHard := fun _ => ⟨fun h => hard (.inl h), fun h => hard (.inr h)⟩)⟩
      · exact ⟨_, .softV6 (notTooBig := tooBig) (notHard := fun h => absurd h unreachable)⟩

end TcpEffect
