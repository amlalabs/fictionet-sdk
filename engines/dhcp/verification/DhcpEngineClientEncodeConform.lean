import DhcpEngineClientEncodeAccept

/-! # The octets of a client send conform

`DhcpEncode.conforms_of_encoded_areas` proves a message conforms from an
option list held as `OptionEntry` rows over a values buffer. A client send
writes its options from the configuration instead, so `entriesOf P` and
`valuesOf P` hold the send's (code, value) pairs `P` in that form.
`conforms_of_pairs`: octets that hold the header, the instances of `P`,
'end' and pad octets are a `Conforms` encoding of `pairsMessage`, the
message of the fixed fields and the values of `P`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter DhcpSpecFacts DhcpOptionKind

namespace DhcpClientEncode

/-- The value octets of the pairs `P`, one after another. -/
def valuesOf (P : List (UInt8 × Dhcp.Bytes)) : List U8 := P.flatMap (fun p => p.2.map toW)

/-- The rows of the pairs `P`, their values from offset `st` on. -/
def entriesFrom : Nat → List (UInt8 × Dhcp.Bytes) → List dhcp.OptionEntry
  | _, [] => []
  | st, p :: r =>
    { code := toW p.1, start := DhcpArea.Usn st, len := DhcpArea.Usn p.2.length } ::
      entriesFrom (st + p.2.length) r

theorem valuesOf_length (P : List (UInt8 × Dhcp.Bytes)) :
    (valuesOf P).length = (P.map (fun p => p.2.length)).sum := by
  induction P with
  | nil => rfl
  | cons p r ih =>
    simp only [valuesOf, List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- What the rows from `st` on say, when the buffer `V` holds their values
there. -/
theorem entriesFrom_facts (V : Slice U8) :
    ∀ (P : List (UInt8 × Dhcp.Bytes)) (st : Nat),
      V.val.drop st = valuesOf P → st ≤ V.val.length → st + (valuesOf P).length < 2 ^ 16 →
      (∀ e ∈ entriesFrom st P, e.start.val + e.len.val ≤ V.val.length ∧
        ∃ p ∈ P, e.code = toW p.1 ∧ entryBytes e V = p.2) ∧
      (∀ p ∈ P, ∃ e ∈ entriesFrom st P, e.code = toW p.1 ∧ entryBytes e V = p.2) ∧
      (entriesFrom st P).map (·.code) = P.map (fun p => toW p.1) ∧
      directInsts (entriesFrom st P) V = P.flatMap (fun p => chunksInsts p.1 p.2) ∧
      ((entriesFrom st P).map (fun e => minTlvCost e.len.val)).sum =
        (P.map (fun p => minTlvCost p.2.length)).sum ∧
      (∀ c, ((entriesFrom st P).find? (fun e => ofW e.code == c)).map (fun e => entryBytes e V) =
        (P.find? (fun p => p.1 == c)).map (·.2)) := by
  intro P
  induction P with
  | nil =>
    intro st _ _ _
    simp [entriesFrom, directInsts]
  | cons p r ih =>
    intro st hd hst hb
    have hvl : (valuesOf (p :: r)).length = p.2.length + (valuesOf r).length := by
      simp [valuesOf]
    have hd' : V.val.drop (st + p.2.length) = valuesOf r := by
      rw [← List.drop_drop, hd]
      simp [valuesOf]
    have hlen : st + (valuesOf (p :: r)).length ≤ V.val.length := by
      have := congrArg List.length hd
      simp only [List.length_drop] at this
      omega
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih (st + p.2.length) hd' (by omega) (by omega)
    have hs : (DhcpArea.Usn st).val = st := DhcpArea.Usn_val_lt st (by omega)
    have hl : (DhcpArea.Usn p.2.length).val = p.2.length := DhcpArea.Usn_val_lt _ (by omega)
    set e0 : dhcp.OptionEntry :=
      { code := toW p.1, start := DhcpArea.Usn st, len := DhcpArea.Usn p.2.length } with he0
    have hbytes : entryBytes e0 V = p.2 := by
      simp only [entryBytes, he0, hs, hl, List.slice]
      rw [hd, Nat.add_sub_cancel_left]
      simp [valuesOf, List.take_left', Function.comp_def]
    have hbound : e0.start.val + e0.len.val ≤ V.val.length := by
      simp only [he0, hs, hl]; omega
    have hcons : entriesFrom st (p :: r) = e0 :: entriesFrom (st + p.2.length) r := rfl
    rw [hcons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hbound, p, List.mem_cons_self, rfl, hbytes⟩
      · obtain ⟨hb1, q, hq, hq1, hq2⟩ := ih1 e he
        exact ⟨hb1, q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨e0, List.mem_cons_self, rfl, hbytes⟩
      · obtain ⟨e, he, h1, h2⟩ := ih2 q hq
        exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
    · simp [ih3, he0]
    · have : directInsts (e0 :: entriesFrom (st + p.2.length) r) V =
          chunksInsts (ofW e0.code) (entryBytes e0 V) ++
            directInsts (entriesFrom (st + p.2.length) r) V := rfl
      rw [this, ih4, hbytes]
      simp [he0]
    · simp [ih5, he0, hl]
    · intro c
      rw [List.find?_cons, List.find?_cons]
      have hc : ofW e0.code = p.1 := by simp [he0]
      rw [hc]
      split
      · simp [hbytes]
      · exact ih6 c

end DhcpClientEncode
