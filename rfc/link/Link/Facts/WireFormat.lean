import Link.Facts.Core
import Link.Spec.WireFormat

section

namespace Link
theorem byteAt_append_left {a : Bytes} (b : Bytes) {i : Nat} (h : i < a.length) :
    byteAt (a ++ b) i = byteAt a i := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem byteAt_append_right (a b : Bytes) (i : Nat) :
    byteAt (a ++ b) (a.length + i) = byteAt b i := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem be16At_append_right (a b : Bytes) (i : Nat) :
    be16At (a ++ b) (a.length + i) = be16At b i := by
  simp only [be16At, byteAt_append_right, Nat.add_assoc]

theorem be16At_u16 (n : Nat) (h : n < 65536) (rest : Bytes) : be16At (u16 n ++ rest) 0 = n := by
  rw [u16_eq]
  simp [be16At, byteAt]
  omega

theorem macAt_append (m : Eth.Mac) (rest : Bytes) : Eth.macAt (m.toList ++ rest) 0 = m := by
  ext j hj
  have hl : j < m.toList.length := by simpa using hj
  simp [Eth.macAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hl, getElem?_pos m j hj]

theorem macAt_append_right (a b : Bytes) (i : Nat) :
    Eth.macAt (a ++ b) (a.length + i) = Eth.macAt b i := by
  ext j hj
  simp [Eth.macAt, List.getD_eq_getElem?_getD, Nat.add_assoc, List.getElem?_append_right]

namespace Eth

/-- The value of a TCI's two octets. -/
theorem tciBytes_value (t : Tci) :
    t.pcp.val * 8192 + (if t.dei then 4096 else 0) + t.vid.val < 65536 := by
  have := t.pcp.isLt; have := t.vid.isLt; split <;> omega

theorem tciOf_tciBytes (t : Tci) (rest : Bytes) :
    tciOf (byteAt (tciBytes t ++ rest) 0) (byteAt (tciBytes t ++ rest) 1) = t := by
  obtain ⟨⟨p, hp⟩, dei, ⟨v, hv⟩⟩ := t
  simp only [tciBytes, u16_eq, tciOf, byteAt]
  cases dei <;> simp <;> refine ⟨?_, ?_, ?_⟩ <;> omega


/-- The header length: 18 with a C-tag, 14 without. -/
theorem header_length (r : Request) :
    (header r).length = if r.tag.isSome then 18 else 14 := by
  cases h : r.tag <;> simp [header, h, tciBytes]

theorem header_eq (r : Request) :
    header r = r.dst.toList ++ r.src.toList ++ tagBytes r.tag ++ u16 r.body.lengthType := by
  cases h : r.tag <;> simp [header, tagBytes, h]

/-- `decodeFor` on a frame laid out as addresses, optional C-tag, Length/Type
and the rest: the fields read back are the ones written. -/
theorem decodeFor_layout (limit : FrameLimit) (enforce : Bool) (dst src : Mac)
    (tag : Option Tci) (lt : Nat) (data : Bytes) (hlt : lt < 65536)
    (hTag : tag = none → lt ≠ tpidCTag) :
    decodeFor limit enforce (dst.toList ++ src.toList
        ++ tagBytes tag
        ++ u16 lt ++ data) =
      let b := dst.toList ++ src.toList
        ++ tagBytes tag
        ++ u16 lt ++ data
      let h := if tag.isSome then 18 else 14
      if b.length < minFrameNoFcs then .error .tooShort else
      if enforce ∧ b.length > limit.withoutFcs then .error .tooLong else
      if (tag.map (·.vid.val)) = some reservedVid then .error .reservedVid else
      if lt ≤ maxClientData then
        if lt > data.length then .error .lengthMismatch
        else if lt < data.length ∧ ¬ padAllowed h lt b.length then .error .lengthMismatch
        else .ok { dst, src, tag, payload := .llc (data.take lt) }
      else if lt < minType then .error .undefinedLengthType
      else .ok { dst, src, tag, payload := .typed lt data } := by
  have hd6 : dst.toList.length = 6 := by simp
  have hs6 : src.toList.length = 6 := by simp
  cases tag with
  | none =>
    have ne := hTag rfl
    have eq : dst.toList ++ src.toList ++ tagBytes none ++ u16 lt ++ data
        = dst.toList ++ (src.toList ++ (u16 lt ++ data)) := by simp [tagBytes]
    simp only [eq]
    have m0 := macAt_append dst (src.toList ++ (u16 lt ++ data))
    have m6 := macAt_append_right dst.toList (src.toList ++ (u16 lt ++ data)) 0
    rw [macAt_append, hd6] at m6
    have o12 := be16At_append_right dst.toList (src.toList ++ (u16 lt ++ data)) 6
    have o12' := be16At_append_right src.toList (u16 lt ++ data) 0
    rw [hs6, be16At_u16 lt hlt] at o12'
    rw [hd6, o12'] at o12
    have dr : (dst.toList ++ (src.toList ++ (u16 lt ++ data))).drop 14 = data := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.drop_left' (by simp)
    unfold decodeFor decodeLeast
    simp only [m0, m6, o12, ne, ite_false, dr, Option.isSome_none, Option.map_none]
    rfl
  | some t =>
    have eq : dst.toList ++ src.toList ++ tagBytes (some t) ++ u16 lt ++ data
        = dst.toList ++ (src.toList ++ (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data)))) := by
      simp [tagBytes]
    simp only [eq]
    have ht2 : (tciBytes t).length = 2 := by simp [tciBytes]
    have hp2 : (u16 tpidCTag).length = 2 := by simp
    have m0 := macAt_append dst (src.toList ++ (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data))))
    have m6 := macAt_append_right dst.toList
      (src.toList ++ (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data)))) 0
    rw [macAt_append, hd6] at m6
    have o12 := be16At_append_right dst.toList
      (src.toList ++ (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data)))) 6
    have o12a := be16At_append_right src.toList (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data))) 0
    rw [hs6, be16At_u16 tpidCTag (by decide)] at o12a
    rw [hd6, o12a] at o12
    have b14 := byteAt_append_right dst.toList
      (src.toList ++ (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data)))) 8
    have b14a := byteAt_append_right src.toList (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data))) 2
    have b14b := byteAt_append_right (u16 tpidCTag) (tciBytes t ++ (u16 lt ++ data)) 0
    rw [hp2] at b14b
    rw [hs6, b14b] at b14a
    rw [hd6, b14a] at b14
    have b15 := byteAt_append_right dst.toList
      (src.toList ++ (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data)))) 9
    have b15a := byteAt_append_right src.toList (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data))) 3
    have b15b := byteAt_append_right (u16 tpidCTag) (tciBytes t ++ (u16 lt ++ data)) 1
    rw [hp2] at b15b
    rw [hs6, b15b] at b15a
    rw [hd6, b15a] at b15
    have tci := tciOf_tciBytes t (u16 lt ++ data)
    have o16 := be16At_append_right dst.toList
      (src.toList ++ (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data)))) 10
    have o16a := be16At_append_right src.toList (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data))) 4
    have o16b := be16At_append_right (u16 tpidCTag) (tciBytes t ++ (u16 lt ++ data)) 2
    have o16c := be16At_append_right (tciBytes t) (u16 lt ++ data) 0
    rw [ht2, be16At_u16 lt hlt] at o16c
    rw [hp2, o16c] at o16b
    rw [hs6, o16b] at o16a
    rw [hd6, o16a] at o16
    have dr : (dst.toList ++ (src.toList ++ (u16 tpidCTag ++ (tciBytes t ++ (u16 lt ++ data))))).drop 18
        = data := by
      rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
      exact List.drop_left' (by simp [ht2])
    unfold decodeFor decodeLeast
    simp only [m0, m6, o12, b14, b15, tci, ite_true, dr, Option.isSome_some, Option.map_some]
    simp only [show (18 : Nat) - 2 = 16 from rfl, o16]

/-- RFC 894, IEEE 802.3 clauses 3.2 and 4.2.4: every frame a sender may emit
for request `r` is read back by every receiver choice that admits its size
as the request's addresses, tag and client data (a type frame's data with the
pad, which only the client protocol can tell apart). -/
theorem decodeFor_of_encodes {r : Request} {b : Bytes} (h : Encodes r b) (limit : FrameLimit)
    (enforce : Bool) (fits : enforce = true → b.length ≤ limit.withoutFcs) :
    ∃ pad, b = header r ++ r.body.data ++ pad ∧ decodeFor limit enforce b = .ok (received r pad) := by
  obtain ⟨-, size, llcLe, typedRange, noTpid, vidOk, pad, padOk, rfl⟩ := h
  refine ⟨pad, rfl, ?_⟩
  obtain ⟨dst, src, tag, body⟩ := r
  have hlt : body.lengthType < 65536 := by
    cases body with
    | typed et d => exact (typedRange et d rfl).2
    | llc d => have := llcLe d rfl; simp [Client.lengthType, maxClientData] at *; omega
  have hTag : tag = none → body.lengthType ≠ tpidCTag := by
    intro ht e
    cases body with
    | typed et d => exact noTpid ht d (by simp [Client.lengthType] at e; rw [e])
    | llc d => have := llcLe d rfl; simp [Client.lengthType, maxClientData, tpidCTag] at *; omega
  have eq : header ⟨dst, src, tag, body⟩ ++ body.data ++ pad = dst.toList ++ src.toList
      ++ tagBytes tag
      ++ u16 body.lengthType ++ (body.data ++ pad) := by
    simp [header_eq]
  rw [eq]
  rw [decodeFor_layout limit enforce dst src tag body.lengthType (body.data ++ pad) hlt hTag]
  simp only [header] at padOk size
  have lenEq : (dst.toList ++ src.toList
      ++ tagBytes tag
      ++ u16 body.lengthType ++ (body.data ++ pad)).length
      = (if tag.isSome then 18 else 14) + body.data.length + pad.length := by
    cases tag <;> simp [tagBytes, tciBytes] at padOk size ⊢ <;> omega
  have fits' : enforce = true → (if tag.isSome then 18 else 14) + body.data.length + pad.length
      ≤ limit.withoutFcs := by
    intro e; have := fits e; rw [eq, lenEq] at this; exact this
  dsimp only
  rw [lenEq]
  have vid : (tag.map (·.vid.val)) ≠ some reservedVid := by
    cases tag with
    | none => simp
    | some t => simpa using vidOk t rfl
  have long : ¬ ((if tag.isSome then 18 else 14) + body.data.length + pad.length < minFrameNoFcs) := by
    intro hl; unfold padLengthOk at padOk; simp only [minFrameNoFcs] at hl padOk; omega
  have small : ¬ (enforce = true ∧ (if tag.isSome then 18 else 14) + body.data.length + pad.length
      > limit.withoutFcs) := fun ⟨e, g⟩ => absurd (fits' e) (by omega)
  simp only [long, small, vid, ite_false]
  cases body with
  | typed et d =>
    obtain ⟨lo, -⟩ := typedRange et d rfl
    have n1 : ¬ et ≤ maxClientData := by simp [minType, maxClientData] at *; omega
    have n2 : ¬ et < minType := by omega
    simp [Client.lengthType, Client.data, n1, n2, received]
  | llc d =>
    have le := llcLe d rfl
    have pa : ¬ (d.length < (d ++ pad).length ∧ ¬ padAllowed (if tag.isSome then 18 else 14)
        d.length ((if tag.isSome then 18 else 14) + d.length + pad.length)) := by
      rintro ⟨lt, np⟩
      apply np
      simp only [List.length_append] at lt
      unfold padLengthOk at padOk; unfold padAllowed
      simp only [Client.data, minFrameNoFcs] at padOk ⊢
      omega
    have ng : ¬ d.length > (d ++ pad).length := by simp
    simp only [Client.lengthType, Client.data, le, ite_true, ng, pa, ite_false, received,
      List.take_left']


/-- A frame a sender may emit is at least minFrameSize and at most the
envelope size, without FCS (IEEE 802.3 clauses 3.2.7, 3.2.8 and 4.4.2). -/
theorem Encodes.length_bounds {r : Request} {b : Bytes} (h : Encodes r b) :
    minFrameNoFcs ≤ b.length ∧ b.length ≤ FrameLimit.envelope.withoutFcs := by
  obtain ⟨-, size, -, -, -, -, pad, padOk, rfl⟩ := h
  have hl := header_length r
  simp only [List.length_append, padLengthOk, minFrameNoFcs, FrameLimit.withoutFcs] at size padOk ⊢
  rw [hl] at size ⊢
  omega

/-- `decodeFor_of_encodes` at the envelope capacity with the maximum enforced
(`decode`): no frame a sender may emit is too long for it. -/
theorem decode_of_encodes {r : Request} {b : Bytes} (h : Encodes r b) :
    ∃ pad, b = header r ++ r.body.data ++ pad ∧ decode b = .ok (received r pad) :=
  decodeFor_of_encodes h .envelope true (fun _ => h.length_bounds.2)

theorem macAt_toList (b : Bytes) (i : Nat) (h : i + 6 ≤ b.length) :
    (macAt b i).toList = (b.drop i).take 6 := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp at h1
    simp [macAt, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

theorem tciBytes_tciOf (x y : UInt8) : tciBytes (tciOf x.toNat y.toNat) = [x, y] := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  rw [← u16_be16]
  simp only [tciBytes, tciOf]
  refine congrArg u16 ?_
  by_cases d : x.toNat / 16 % 2 = 1
  · simp only [d, beq_self_eq_true, ite_true]; omega
  · have : (x.toNat / 16 % 2 == 1) = false := by simpa using d
    simp only [this, Bool.false_eq_true, ite_false]; omega

theorem tciBytes_at (b : Bytes) (i : Nat) (h : i + 2 ≤ b.length) :
    tciBytes (tciOf (byteAt b i) (byteAt b (i + 1))) = (b.drop i).take 2 := by
  rw [take_two b i h, ← tciBytes_tciOf]
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < b.length by omega),
    List.getElem?_eq_getElem (show i + 1 < b.length by omega)]

theorem be16At_lt (b : Bytes) (i : Nat) : be16At b i < 65536 := by
  unfold be16At byteAt
  have := (b.getD i 0).toNat_lt; have := (b.getD (i + 1) 0).toNat_lt
  omega

/-- The frame `b` whose first `H` octets are the header for `tag` and `lt` is
one a sender may emit for the request with `b`'s client data. -/
private theorem encodes_of_layout {b : Bytes} {tag : Option Tci} {lt : Nat}
    (hdr : b.take (if tag.isSome then 18 else 14)
      = (macAt b 0).toList ++ (macAt b 6).toList ++ tagBytes tag ++ u16 lt)
    (long : 60 ≤ b.length) (fits : b.length ≤ FrameLimit.envelope.withoutFcs)
    (individual : isGroup (macAt b 6) = false)
    (vid : ∀ t, tag = some t → t.vid.val ≠ reservedVid)
    (noTpid : tag = none → lt ≠ tpidCTag) :
    (minType ≤ lt → lt < 65536 →
      Encodes ⟨macAt b 0, macAt b 6, tag, .typed lt (b.drop (if tag.isSome then 18 else 14))⟩ b)
    ∧ (lt ≤ maxClientData → lt ≤ (b.drop (if tag.isSome then 18 else 14)).length →
      (lt < (b.drop (if tag.isSome then 18 else 14)).length →
        padAllowed (if tag.isSome then 18 else 14) lt b.length) →
      Encodes ⟨macAt b 0, macAt b 6, tag,
        .llc ((b.drop (if tag.isSome then 18 else 14)).take lt)⟩ b) := by
  have hH : (if tag.isSome then 18 else 14) ≤ b.length := by split <;> omega
  simp only [FrameLimit.withoutFcs] at *
  generalize hHdef : (if tag.isSome then 18 else 14) = H at *
  have hH' : H = 14 ∨ H = 18 := by split at hHdef <;> omega
  constructor
  · intro lo hi
    have hd : header ⟨macAt b 0, macAt b 6, tag, .typed lt (b.drop H)⟩
        = b.take H := by
      rw [hdr, header_eq]; rfl
    refine ⟨individual, ?_, ?_, ?_, ?_, vid, [], ?_, ?_⟩
    · rw [hd]; simp [Client.data, FrameLimit.withoutFcs]; omega
    · intro d e; simp at e
    · intro et d e; simp at e; obtain ⟨rfl, -⟩ := e; exact ⟨lo, hi⟩
    · intro ht d e; simp at e; exact noTpid ht e.1
    · dsimp only; simp only [Client.data, List.length_nil, List.length_drop, hHdef]
      unfold padLengthOk; simp only [minFrameNoFcs, and_true]; omega
    · rw [hd]; simp [Client.data]
  · intro le inRange padOk
    simp only [List.length_drop] at inRange padOk
    simp only [maxClientData] at le
    have tl : ((b.drop H).take lt).length = lt := by simp; omega
    have hd : header ⟨macAt b 0, macAt b 6, tag, .llc ((b.drop H).take lt)⟩
        = b.take H := by
      rw [hdr, header_eq]
      simp only [Client.lengthType, tl]
    refine ⟨individual, ?_, ?_, ?_, ?_, vid, (b.drop H).drop lt, ?_, ?_⟩
    · rw [hd]; simp only [Client.data, tl, List.length_take, FrameLimit.withoutFcs]; omega
    · intro d e; simp at e; rw [← e, tl, maxClientData]; exact le
    · intro et d e; simp at e
    · intro ht d e; simp at e
    · dsimp only; simp only [Client.data, tl, List.length_drop, hHdef]
      unfold padLengthOk; simp only [minFrameNoFcs]
      by_cases more : lt < b.length - H
      · have pa := padOk more
        unfold padAllowed at pa; simp only [minFrameNoFcs] at pa
        omega
      · omega
    · rw [hd]; simp [Client.data]

/-- IEEE 802.3 clauses 3.2 and 4.2.4: a frame a receiver accepts is a frame a
sender may emit for the request it reads, when its source is an individual
address (receivers do not check the I/G bit of the source) and it fits the
envelope capacity. -/
theorem encodes_of_decodeFor {limit : FrameLimit} {enforce : Bool} {b : Bytes} {f : Frame}
    (h : decodeFor limit enforce b = .ok f) (individual : isGroup f.src = false)
    (fits : b.length ≤ FrameLimit.envelope.withoutFcs) : Encodes f.request b := by
  unfold decodeFor decodeLeast at h
  by_cases short : b.length < minFrameNoFcs
  · simp [short] at h
  simp only [short, ite_false] at h
  simp only [minFrameNoFcs] at short
  have t6 : b.take 6 = (macAt b 0).toList := by rw [macAt_toList b 0 (by omega)]; simp
  have t12 : b.take 12 = (macAt b 0).toList ++ (macAt b 6).toList := by
    rw [macAt_toList b 0 (by omega), macAt_toList b 6 (by omega), show 12 = 6 + 6 from rfl,
      List.take_add]; simp
  by_cases ht : be16At b 12 = tpidCTag
  · simp only [ht, ite_true] at h
    have hdr : b.take (if (some (tciOf (byteAt b 14) (byteAt b 15))).isSome then 18 else 14)
        = (macAt b 0).toList ++ (macAt b 6).toList ++ tagBytes (some (tciOf (byteAt b 14) (byteAt b 15)))
          ++ u16 (be16At b 16) := by
      simp only [Option.isSome_some, ite_true, tagBytes]
      rw [← ht, u16_be16At b 12 (by omega), tciBytes_at b 14 (by omega), u16_be16At b 16 (by omega),
        show 18 = 12 + 2 + 2 + 2 from rfl, List.take_add, List.take_add, List.take_add, t12]
      simp
    simp only [show (18 : Nat) - 2 = 16 from rfl] at h
    by_cases big : enforce = true ∧ b.length > limit.withoutFcs
    · simp [big] at h
    simp only [big, ite_false] at h
    by_cases rv : (tciOf (byteAt b 14) (byteAt b 15)).vid.val = reservedVid
    · simp [rv] at h
    simp only [Option.map_some, Option.some.injEq, rv, ite_false] at h
    have src : f.src = macAt b 6 := by
      split at h
      · split at h; · simp at h
        split at h; · simp at h
        cases h; rfl
      · split at h; · simp at h
        cases h; rfl
    have lay := encodes_of_layout hdr (by omega) fits (src ▸ individual)
      (fun t e => by simp at e; subst e; exact rv) (fun e => by simp at e)
    simp only [Option.isSome_some, ite_true] at lay
    split at h
    · rename_i le
      split at h; · simp at h
      rename_i ng
      split at h; · simp at h
      rename_i pa
      cases h
      exact lay.2 le (by omega) (fun lt => by by_contra np; exact pa ⟨lt, np⟩)
    · rename_i nle
      split at h; · simp at h
      rename_i nlo
      cases h
      exact lay.1 (by omega) (by have := be16At_lt b 16; omega)
  · simp only [ht, ite_false] at h
    have hdr : b.take (if (none : Option Tci).isSome then 18 else 14)
        = (macAt b 0).toList ++ (macAt b 6).toList ++ tagBytes none ++ u16 (be16At b 12) := by
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, tagBytes, List.append_nil]
      rw [u16_be16At b 12 (by omega), show 14 = 12 + 2 from rfl, List.take_add, t12]
    simp only [show (14 : Nat) - 2 = 12 from rfl] at h
    by_cases big : enforce = true ∧ b.length > limit.withoutFcs
    · simp [big] at h
    simp only [big, ite_false, Option.map_none, reduceCtorEq] at h
    have src : f.src = macAt b 6 := by
      split at h
      · split at h; · simp at h
        split at h; · simp at h
        cases h; rfl
      · split at h; · simp at h
        cases h; rfl
    have lay := encodes_of_layout hdr (by omega) fits (src ▸ individual)
      (fun t e => by simp at e) (fun _ => ht)
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at lay
    split at h
    · rename_i le
      split at h; · simp at h
      rename_i ng
      split at h; · simp at h
      rename_i pa
      cases h
      exact lay.2 le (by omega) (fun lt => by by_contra np; exact pa ⟨lt, np⟩)
    · rename_i nle
      split at h; · simp at h
      rename_i nlo
      cases h
      exact lay.1 (by omega) (by have := be16At_lt b 12; omega)


/-! ### Frame check sequence -/

theorem octet_bits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    octetBits (UInt8.ofNat ((List.range 8).foldl
      (fun acc i => acc + (if [b0, b1, b2, b3, b4, b5, b6, b7].getD i false then 2 ^ i else 0)) 0))
      = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide

theorem divStep_length (r : List Bool) (m : Bool) (h : r.length = 32) : (divStep r m).length = 32 := by
  unfold divStep
  split <;> simp [generatorLow, h]

theorem polyRem_length (p : List Bool) : (polyRem p).length = 32 := by
  unfold polyRem
  suffices ∀ r : List Bool, r.length = 32 → (p.foldl divStep r).length = 32 from this _ (by simp)
  induction p with
  | nil => intro r h; simpa using h
  | cons m p ih => intro r h; exact ih _ (divStep_length r m h)

theorem crcBits_length (b : Bytes) : (crcBits b).length = 32 := by
  simp [crcBits, polyRem_length]

theorem bitsOf_fcsOctets (b : Bytes) : bitsOf (fcsOctets b) = crcBits b := by
  have hl := crcBits_length b
  unfold fcsOctets
  generalize crcBits b = c at hl ⊢
  have octet : ∀ k, octetBits (UInt8.ofNat ((List.range 8).foldl
      (fun acc i => acc + (if c.getD (8 * k + i) false then 2 ^ i else 0)) 0))
      = (List.range 8).map (fun i => c.getD (8 * k + i) false) := by
    intro k
    have := octet_bits (c.getD (8 * k) false) (c.getD (8 * k + 1) false) (c.getD (8 * k + 2) false)
      (c.getD (8 * k + 3) false) (c.getD (8 * k + 4) false) (c.getD (8 * k + 5) false)
      (c.getD (8 * k + 6) false) (c.getD (8 * k + 7) false)
    simp [List.range_succ] at this ⊢
    exact this
  simp only [bitsOf, List.flatMap_map, octet]
  have spread : (List.range 4).flatMap (fun k => (List.range 8).map fun i => c.getD (8 * k + i) false)
      = (List.range 32).map (fun j => c.getD j false) := by
    simp [List.range_succ]
  rw [spread]
  apply List.ext_getElem
  · simp [hl]
  · intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]


theorem fcsOctets_length (b : Bytes) : (fcsOctets b).length = 4 := by simp [fcsOctets]

/-- IEEE 802.3 clause 3.2.9: a frame with the FCS its sender appends decodes,
under every receive choice, as the frame without it. -/
theorem decodeWithFcsFor_append (limit : FrameLimit) (enforce : Bool) (f : Bytes)
    (long : minFrameNoFcs ≤ f.length) :
    decodeWithFcsFor limit enforce (f ++ fcsOctets f) = decodeFor limit enforce f := by
  unfold decodeWithFcsFor
  have l4 := fcsOctets_length f
  simp only [List.length_append, l4, Nat.add_sub_cancel, List.take_left', List.drop_left',
    bitsOf_fcsOctets, ne_eq, not_true_eq_false, ite_false]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [minFrameNoFcs] at long ⊢; omega))]
  by_cases big : enforce = true ∧ f.length > limit.withoutFcs
  · rw [ite_eq_left_of_eq_true _ _ (eq_true big)]
    unfold decodeFor decodeLeast
    simp only [show ¬ f.length < minFrameNoFcs by omega, ite_false]
    simp [big]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false big)]

/-- IEEE 802.3 clause 3.2.9 with clauses 3.2 and 4.2.4: a frame with FCS a
sender may emit is read back, by every receive choice that admits its size, as
the request's addresses, tag and client data. -/
theorem decodeWithFcsFor_of_encodesWithFcs {r : Request} {b : Bytes} (h : EncodesWithFcs r b)
    (limit : FrameLimit) (enforce : Bool)
    (fits : enforce = true → b.length - 4 ≤ limit.withoutFcs) :
    ∃ f pad, b = f ++ fcsOctets f ∧ f = header r ++ r.body.data ++ pad
      ∧ decodeWithFcsFor limit enforce b = .ok (received r pad) := by
  obtain ⟨f, enc, rfl⟩ := h
  have lf := fcsOctets_length f
  obtain ⟨pad, hf, dec⟩ := decodeFor_of_encodes enc limit enforce
    (fun e => by have := fits e; simp [lf] at this; exact this)
  exact ⟨f, pad, rfl, hf, by rw [decodeWithFcsFor_append limit enforce f enc.length_bounds.1, dec]⟩

set_option maxRecDepth 4096 in
theorem short_arp_read :
    Receives shortArpFrame (.ok ⟨broadcast, Examples.xMac, none, .typed etherTypeArp Examples.requestWire⟩) :=
  ⟨.envelope, false, Or.inr rfl⟩

/-- A frame read as `.ok` holds at least its header. -/
theorem Receives.header_le {b : Bytes} {f : Frame} (h : Receives b (.ok f)) :
    headerSize b ≤ b.length := by
  obtain ⟨limit, enforce, h | h⟩ := h
  · unfold decodeFor decodeLeast at h
    split_ifs at h
    unfold headerSize minFrameNoFcs at *
    split <;> omega
  · unfold decodeLeast at h
    split_ifs at h
    omega

/-- Two readings that both decode give one frame: the readings differ only
in the fewest octets they read. -/
theorem decodeLeast_ok_unique {l1 l2 : Nat} {lim1 lim2 : FrameLimit} {e1 e2 : Bool} {b : Bytes}
    {f1 f2 : Frame} (h1 : decodeLeast l1 lim1 e1 b = .ok f1) (h2 : decodeLeast l2 lim2 e2 b = .ok f2) :
    f1 = f2 := by
  unfold decodeLeast at h1 h2
  split_ifs at h1 h2
  simp_all

/-- A frame has one `.ok` reading. -/
theorem Receives.ok_unique {b : Bytes} {f1 f2 : Frame} (h1 : Receives b (.ok f1))
    (h2 : Receives b (.ok f2)) : f1 = f2 := by
  obtain ⟨_, _, h1 | h1⟩ := h1 <;> obtain ⟨_, _, h2 | h2⟩ := h2 <;> exact decodeLeast_ok_unique h1 h2

theorem short_header_refused (f : Frame) : ¬ Receives (List.replicate 13 0) (.ok f) := by
  intro h
  have := h.header_le
  simp [headerSize] at this
  split at this <;> omega

end Eth
namespace Arp

theorem bytes_length (p : Packet) :
    (bytes p).length = 8 + p.sha.length + p.spa.length + p.tha.length + p.tpa.length := by
  simp [bytes]; omega

/-- RFC 826, Packet format: a well-formed packet is read back from its octets,
whatever the Ethernet pad after them. -/
theorem decode_bytes (p : Packet) (hp : WellFormed p) (pad : Bytes) :
    decode (bytes p ++ pad) = .ok p := by
  obtain ⟨hl, pl, hs, ps, hh, hpr, ho⟩ := hp
  obtain ⟨hrd, pro, op, sha, spa, tha, tpa⟩ := p
  simp only at hl pl hs ps hh hpr ho
  have eq : bytes ⟨hrd, pro, op, sha, spa, tha, tpa⟩ ++ pad
      = u16 hrd ++ (u16 pro ++ ([UInt8.ofNat sha.length, UInt8.ofNat spa.length]
        ++ (u16 op ++ (sha ++ (spa ++ (tha ++ (tpa ++ pad))))))) := by simp [bytes]
  rw [eq]
  simp only [u16_eq, List.cons_append, List.nil_append]
  unfold decode
  simp only [List.length_cons, List.length_append, be16At, byteAt, slice]
  simp
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ps]
  split
  · exfalso; omega
  split
  · exfalso; omega
  simp only [Except.ok.injEq, Packet.mk.injEq]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [show 8 + sha.length + spa.length - 1 = sha.length + spa.length + 7 by omega]
    simp only [List.drop_succ_cons]
    rw [← List.append_assoc, List.drop_left' (by simp), List.take_left' hl]
  · rw [show 8 + 2 * sha.length + spa.length - 1 = (sha.length + spa.length + tha.length) + 7 by omega]
    simp only [List.drop_succ_cons]
    rw [← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp; omega), List.take_left' pl]

/-- RFC 826, Packet format: a packet the decoder reads is well formed, and the
octets it was read from are its octets followed by the frame's pad. -/
theorem decode_exact {b : Bytes} {p : Packet} (h : decode b = .ok p) :
    WellFormed p ∧ ∃ pad, b = bytes p ++ pad := by
  unfold decode at h
  split at h
  · simp at h
  rename_i long
  dsimp only at h
  split at h
  · simp at h
  rename_i fits
  cases h
  have h4 : byteAt b 4 < 256 := (b.getD 4 0).toNat_lt
  have h5 : byteAt b 5 < 256 := (b.getD 5 0).toNat_lt
  refine ⟨⟨?_, ?_, ?_, ?_, Eth.be16At_lt b 0, Eth.be16At_lt b 2, Eth.be16At_lt b 6⟩, ?_⟩
  · simp [slice]; omega
  · simp [slice]; omega
  · simp [slice]; omega
  · simp [slice]; omega
  refine ⟨b.drop (8 + 2 * byteAt b 4 + 2 * byteAt b 5), ?_⟩
  have sl : ∀ i n, i + n ≤ b.length → (slice b i n).length = n := by
    intro i n hi; simp [slice]; omega
  have b45 : [UInt8.ofNat (slice b 8 (byteAt b 4)).length, UInt8.ofNat (slice b (8 + byteAt b 4) (byteAt b 5)).length]
      = (b.drop 4).take 2 := by
    rw [sl 8 _ (by omega), sl _ _ (by omega), Eth.take_two b 4 (by omega)]
    simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < b.length by omega),
      List.getElem?_eq_getElem (show 5 < b.length by omega)]
  conv_lhs => rw [← List.take_append_drop (8 + 2 * byteAt b 4 + 2 * byteAt b 5) b]
  congr 1
  rw [show 8 + 2 * byteAt b 4 + 2 * byteAt b 5
      = 2 + 2 + 2 + 2 + byteAt b 4 + byteAt b 5 + byteAt b 4 + byteAt b 5 by omega]
  simp only [List.take_add]
  simp only [bytes, b45, Eth.u16_be16At b 0 (by omega), Eth.u16_be16At b 2 (by omega),
    Eth.u16_be16At b 6 (by omega), List.append_assoc]
  simp only [slice, List.drop_zero,
    show 2 + 2 = 4 from rfl, show 2 + 2 + 2 = 6 from rfl, show 2 + 2 + 2 + 2 = 8 from rfl,
    show 8 + byteAt b 4 + byteAt b 5 + byteAt b 4 = 8 + 2 * byteAt b 4 + byteAt b 5 by omega]

end Arp
namespace Nd
theorem Body.kind_ra {hop : Option Nat} {m o : Bool} {life : Nat} {reach retrans : Option Nat} :
    (Body.ra hop m o life reach retrans).kind = .routerAdvertisement := rfl

/-- A valid message has one meaning: the decoded message is unique. -/
theorem Valid.unique {rx : Receiver} {ip : IpFields} {icmp : Bytes} {m m' : Message}
    (h : Valid rx ip icmp m) (h' : Valid rx ip icmp m') : m = m' := by
  obtain ⟨-, k, hk, -, -, hm⟩ := h
  obtain ⟨-, k', hk', -, -, hm'⟩ := h'
  rw [hk] at hk'; cases hk'
  rw [hm] at hm'; exact Option.some.inj hm'

/-- RFC 4861 sections 4.6, 6.1, 7.1, 8.1 and 9: a receiver the sender's message
is addressed to may act on the sender's fixed part and on every used option
it is not told to ignore. -/
theorem Encodes.receives {s : Sender} {cause : Cause} {body : Body} {opts : List RawOption}
    {ip : IpFields} {icmp : Bytes} (h : Encodes s cause body opts ip icmp) {rx : Receiver}
    (hrx : rx.WellFormed) (adm : Admits rx ip body) :
    Receives rx ip icmp (.accept body ((usedOptions ⟨body, opts.map interpret⟩).filter
      fun o => !unusableOnEthernet o && !mustIgnore rx o)) := by
  have v := h.valid hrx adm
  obtain ⟨-, -, ty, -⟩ := h
  refine ⟨hrx, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
  · refine Or.inr ⟨_, v, Or.inl ⟨fun _ => false, fun _ e => absurd e (by simp), ?_⟩⟩
    simp
  · rintro ⟨router, b⟩
    cases body <;> simp_all [Admits, Body.kind, Kind.type]

/-- RFC 4861 sections 6.1, 7.1, 8.1 and 9: a valid message whose used options
are all usable is acted on; silently discarding it is not allowed (the
router's opaque Redirect handling of section 8.2 aside). -/
theorem Receives.not_discard {rx : Receiver} {ip : IpFields} {icmp : Bytes} {m : Message}
    (hv : Valid rx ip icmp m) (good : (usedOptions m).any unusableOnEthernet = false)
    (notRouterRedirect : ¬ (rx.role = .router ∧ byteAt icmp 0 = Kind.redirect.type)) :
    ¬ Receives rx ip icmp .discard := by
  rintro ⟨-, hr⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false notRouterRedirect)] at hr
  rcases hr with ⟨nv, -⟩ | ⟨m', v', ⟨ign, -, e⟩ | ⟨bad, -⟩⟩
  · exact nv ⟨m, hv⟩
  · cases e
  · rw [hv.unique v'] at good; simp_all

theorem Encodes.zeroed {s : Sender} {cause : Cause} {body : Body} {opts : List RawOption}
    {ip : IpFields} {icmp : Bytes} (h : Encodes s cause body opts ip icmp) :
    icmp.take 2 ++ [0, 0] ++ icmp.drop 4 = unsummed body opts := by
  have ac := h.afterChecksum
  obtain ⟨-, long, ty, code, -, hopts, -⟩ := h
  have L8 := body.kind.fixedLen_ge
  have t2 : icmp.take 2 = [UInt8.ofNat body.kind.type, 0] := by
    rw [show icmp.take 2 = (icmp.drop 0).take 2 by simp, Eth.take_two icmp 0 (by omega)]
    simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < icmp.length by omega),
      List.getElem?_eq_getElem (show 0 + 1 < icmp.length by omega), Option.getD_some] at ty code
    simp only [List.cons.injEq, and_true]
    constructor
    · rw [← ty]; simp
    · apply UInt8.toNat_inj.mp; simpa using code
  have d4 : icmp.drop 4 = (icmp.drop 4).take (body.kind.fixedLen - 4) ++ icmp.drop body.kind.fixedLen := by
    conv_lhs => rw [← List.take_append_drop (body.kind.fixedLen - 4) (icmp.drop 4)]
    rw [List.drop_drop, show 4 + (body.kind.fixedLen - 4) = body.kind.fixedLen by omega]
  rw [t2, d4, ac, hopts]
  simp [unsummed]

theorem unsummed_zeroed (body : Body) (opts : List RawOption) :
    (unsummed body opts).take 2 ++ [0, 0] ++ (unsummed body opts).drop 4 = unsummed body opts := by
  simp [unsummed]

/-- RFC 4861 section 4 and RFC 4443 section 2.3: a message has one encoding.
Whatever octets a sender may emit for a fixed part, options and IP fields are
`build`'s: the type, code zero, the checksum over the pseudo-header, the
fixed part with zero reserved fields, then the options in order. -/
theorem Encodes.eq_build {s : Sender} {cause : Cause} {body : Body} {opts : List RawOption}
    {ip : IpFields} {icmp : Bytes} (h : Encodes s cause body opts ip icmp) :
    icmp = build ip body opts := by
  have z := h.zeroed
  obtain ⟨-, long, -, -, -, -, -, sum, -⟩ := h
  have L8 := body.kind.fixedLen_ge
  have len : icmp.length = (unsummed body opts).length := by
    rw [← z]; simp; omega
  have cs : checksumFor ip icmp = checksumFor ip (unsummed body opts) := by
    unfold checksumFor
    rw [len, z, unsummed_zeroed]
  have t2 : (unsummed body opts).take 2 = icmp.take 2 := by
    rw [← z, List.append_assoc, List.take_left' (by simp; omega)]
  have d4 : (unsummed body opts).drop 4 = icmp.drop 4 := by
    rw [← z, List.drop_left' (by simp; omega)]
  dsimp only [build]
  rw [t2, d4, ← cs, ← sum, Eth.u16_be16At icmp 2 (by omega)]
  conv_lhs => rw [← List.take_append_drop 2 icmp, ← List.take_append_drop 2 (icmp.drop 2), List.drop_drop]
  simp

end Nd
end Link

end
