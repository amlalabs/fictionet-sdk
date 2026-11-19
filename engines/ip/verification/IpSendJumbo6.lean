import IpRustSend6

/-! # A sendable request's own Jumbo option, as a receiver reads it

RFC 2675 2-3. `Sendable6` asks of a request past 65,535 octets that brings
its own Hop-by-Hop header (protocol 0) that the header lies whole in the
payload and that its options pass `suppliedOptions6` with one Jumbo option
naming the payload's length (`jumboOk6`). A receiver reads the Jumbo option
with the protocol's `findJumboPayload` (`suppliedJumbo6`, which is
`jumboField6` of any packet carrying the payload after a base header with
Next Header 0: `jumboField6_supplied`). `sendable6_suppliedJumbo6`: the two
agree, so such a request carries the Jumbo length `transmit6_spec` asks
for. This is the content of `SuppliedJumbo6Holds`. -/

namespace IpSpec

open FictionetSpec.Ip

theorem sj_slice_cons (p : List UInt8) (a n : Nat) (h : a < p.length) (hn : 0 < n) :
    slice p a n = p[a] :: slice p (a + 1) (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold slice
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons, Nat.add_sub_cancel]

theorem sj_byteAt (p : List UInt8) (a : Nat) (h : a < p.length) : byteAt p a = p[a].toNat := by
  simp [byteAt, List.getElem?_eq_getElem h]

theorem sj_slice_length (p : List UInt8) (a n : Nat) (h : a + n ≤ p.length) :
    (slice p a n).length = n := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem sj_slice_drop (p : List UInt8) (a n k : Nat) :
    (slice p a n).drop k = slice p (a + k) (n - k) := by
  simp only [slice, List.drop_take, List.drop_drop]

theorem sj_byteAt_slice (p : List UInt8) (a n k : Nat) (h : k < n) :
    byteAt (slice p a n) k = byteAt p (a + k) := by
  simp [byteAt, slice, h, List.getElem?_drop]

theorem sj_be32_slice (p : List UInt8) (a n : Nat) (h : 4 ≤ n) :
    be32 (slice p a n) 0 = be32 p a := by
  rw [Interface.be32_eq, Interface.be32_eq, sj_byteAt_slice p a n 0 (by omega),
    sj_byteAt_slice p a n 1 (by omega), sj_byteAt_slice p a n 2 (by omega),
    sj_byteAt_slice p a n 3 (by omega), Nat.add_zero]

set_option linter.unusedSimpArgs false in
/-- The first Jumbo option `findJumboPayload` meets among the options from
`position` to `finish` is the one `suppliedOptions6` accepted, with its
value: the packet's length. -/
theorem sj_find (p : List UInt8) : ∀ (fuel position finish pos : Nat), finish ≤ p.length →
    suppliedOptions6 p fuel position finish false = some true →
    (findJumboPayload pos (slice p position (finish - position))).map Prod.snd =
      some p.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro position finish pos _ h
    simp only [suppliedOptions6] at h
    split at h <;> simp at h
  | succ fuel ih =>
    intro position finish pos fits h
    by_cases done : finish ≤ position
    · simp [suppliedOptions6, done] at h
    have inside : position < p.length := by omega
    have kind := sj_byteAt p position inside
    rw [sj_slice_cons p position (finish - position) inside (by omega)]
    rw [FictionetSpec.Ip.findJumboPayload.eq_def]
    dsimp only
    by_cases pad : byteAt p position = 0
    · have next : suppliedOptions6 p fuel (position + 1) finish false = some true := by
        simpa [suppliedOptions6, done, pad] using h
      have rest := ih (position + 1) finish (pos + 1) fits next
      have zero : p[position].toNat = 0 := by rw [← kind]; exact pad
      simp only [zero, ↓reduceIte]
      rw [show finish - position - 1 = finish - (position + 1) by omega]
      exact rest
    · by_cases over : finish < position + 2 + byteAt p (position + 1)
      · simp [suppliedOptions6, done, pad, over] at h
      have second : position + 1 < p.length := by omega
      have lenKind := sj_byteAt p (position + 1) second
      rw [sj_slice_cons p (position + 1) (finish - position - 1) second (by omega)]
      have nonzero : ¬ p[position].toNat = 0 := by rw [← kind]; exact pad
      have dataLength : (slice p (position + 1 + 1) (finish - position - 1 - 1)).length =
          finish - position - 2 := by
        rw [sj_slice_length p _ _ (by omega)]
        omega
      have fitsData : ¬ p[position + 1].toNat > (slice p (position + 1 + 1)
          (finish - position - 1 - 1)).length := by
        rw [dataLength, ← lenKind]
        omega
      simp only [nonzero, fitsData, ↓reduceIte]
      by_cases jumbo : byteAt p position = 194
      · have is194 : p[position].toNat = 194 := by rw [← kind]; exact jumbo
        simp only [is194, ↓reduceIte, Option.map_some]
        simp [suppliedOptions6, done, over, jumbo] at h
        obtain ⟨four, -, -, value, -⟩ := h
        rw [show position + 1 + 1 = position + 2 by omega,
          sj_be32_slice p (position + 2) _ (by omega), value]
      · have is : ¬ p[position].toNat = 194 := by rw [← kind]; exact jumbo
        simp only [is, ↓reduceIte]
        have next : suppliedOptions6 p fuel (position + 2 + byteAt p (position + 1)) finish false =
            some true := by
          simpa [suppliedOptions6, done, pad, over, jumbo] using h
        have rest := ih (position + 2 + byteAt p (position + 1)) finish
          (pos + 2 + p[position + 1].toNat) fits next
        rw [sj_slice_drop, ← lenKind]
        rw [show position + 1 + 1 + byteAt p (position + 1) = position + 2 + byteAt p (position + 1)
          by omega,
          show finish - position - 1 - 1 - byteAt p (position + 1) =
            finish - (position + 2 + byteAt p (position + 1)) by omega]
        rw [lenKind] at rest ⊢
        exact rest

end IpSpec

namespace IpRust

open FictionetSpec.Ip

/-- RFC 2675 2-3: a `Sendable6` request past 65,535 octets that brings its
own Hop-by-Hop header carries a Jumbo option that a receiver reads as the
payload's length (`suppliedJumbo6`). With `fun _ _ ok large hbh =>
sendable6_suppliedJumbo6 ok large hbh` this is `SuppliedJumbo6Holds cfg`. -/
theorem sendable6_suppliedJumbo6 {cfg : IpSpec.Config} {m : IpSpec.Machine} {req : IpSpec.Send}
    (ok : IpSpec.Sendable6 cfg m req) (large : 65535 < req.payload.length)
    (hbh : req.protocol = 0) : suppliedJumbo6 req.payload = some req.payload.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, jumbo, -⟩ := ok
  simp [IpSpec.jumboOk6, hbh, large] at jumbo
  obtain ⟨_, whole, options⟩ := jumbo
  have found := IpSpec.sj_find req.payload req.payload.length 2 (8 + 8 * byteAt req.payload 1) 42
    whole options
  unfold suppliedJumbo6
  simp only [whole, ↓reduceIte]
  rw [show 8 + 8 * byteAt req.payload 1 - 2 = 6 + 8 * byteAt req.payload 1 by omega] at found
  exact found

end IpRust

#print axioms IpSpec.sj_find
#print axioms IpRust.sendable6_suppliedJumbo6
