import DnsEngine.Inv.Responder.Run
import DnsEngine.Record.Responder.Arena
import DnsEncOne

/-! # `Server::encodable`

What `add_record` asks of `Server::encodable`: it writes the stage, in
place, and the scratch, and nothing else; and when it accepts a record whose
owner is a valid name written in line, the RDATA is one the spec decodes
(`Dns.decodeRData`, the sender profile, no table), its octets are as the
encoder writes them (`Dns.flatRData`), and it is under 2^16 octets. The
codec half is `DnsEncBack.one_record_rdata`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderEncodable

open DnsResponderRun DnsEncWalk

theorem octet_getD (x : Slice U8) (i : Usize) (v : U8) (h : responder.names.octet x i = ok v) :
    (spec x).getD i.val 0 = UInt8.ofBitVec v.bv := by
  unfold responder.names.octet at h
  by_cases hi : i < Slice.len x
  · simp only [hi, ↓reduceIte] at h
    rw [UScalar.lt_equiv, Slice.len_val] at hi
    obtain ⟨y, hy, rfl⟩ := Library.ok_of_spec (Slice.index_usize_spec x i hi)
    rw [h] at hy
    simp only [ok.injEq] at hy
    subst hy
    simp only [spec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show i.val < x.val.length from hi), Option.map_some, Option.getD_some]
  · simp only [hi, ↓reduceIte, ok.injEq] at h
    rw [UScalar.lt_equiv, Slice.len_val] at hi
    subst h
    have : x.val.length ≤ i.val := by simp only [Slice.length] at hi; omega
    simp only [spec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (show x.val.length ≤ i.val from this), Option.map_none, Option.getD_none]
    rfl

/-- `same_octets_loop` returning true: the octets from `i` on agree. -/
theorem same_loop_true (x y : Slice U8) (a alen b : Usize) :
    ∀ (m : Nat) (i : Usize), alen.val - i.val = m →
      responder.store.same_octets_loop x a alen y b i = ok true →
      ∀ j, i.val ≤ j → j < alen.val →
        (spec x).getD (a.val + j) 0 = (spec y).getD (b.val + j) 0 := by
  intro m
  induction m with
  | zero => intro i hm _ j hj hj'; omega
  | succ m ih =>
    intro i hm h j hj hj'
    rw [responder.store.same_octets_loop] at h
    have hi : i < alen := by rw [UScalar.lt_equiv]; omega
    simp only [hi, ↓reduceIte] at h
    obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨i4, hi4, h⟩ := DnsNameRun.bind_ok_inv h
    by_cases hne : i2 != i4
    · simp only [hne, ↓reduceIte, ok.injEq] at h; exact absurd h (by decide)
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i5, hi5, h⟩ := DnsNameRun.bind_ok_inv h
    have hv1 := DnsEncBack.usz_add_inv hi1
    have hv3 := DnsEncBack.usz_add_inv hi3
    have hv5 := DnsEncBack.usz_add_inv hi5
    rcases Nat.lt_or_ge i.val j with hlt | hle
    · exact ih i5 (by have : (1#usize).val = 1 := rfl; omega) h j (by have : (1#usize).val = 1 := rfl; omega) hj'
    · have hji : j = i.val := by omega
      subst hji
      have e2 := octet_getD x i1 i2 hi2
      have e4 := octet_getD y i3 i4 hi4
      have heq : i2 = i4 := UScalar.eq_of_val_eq (by simpa using hne)
      rw [hv1] at e2; rw [hv3] at e4
      rw [e2, e4, heq]

theorem listOf_val {A T : Type} (r : core.convert.AsRef A (Slice T)) (x : A) (s : Slice T)
    (h : r.as_ref x = ok s) : listOf r x = s.val := by
  unfold listOf
  split
  · rename_i he
    have := (Classical.choose_spec he).symm.trans h
    rw [ok.injEq] at this
    rw [this]
  · rename_i hn; exact absurd ⟨s, h⟩ hn

section Encodable

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- **`Server::encodable`.** It writes the stage, in place, and the scratch,
and nothing else. When it accepts a record whose owner is a valid name
written in line in the octets, the RDATA is one the spec decodes with no
table, its octets are as the encoder writes them, and it is under 2^16
octets. -/
theorem encodable_spec (hlaw : DnsResponderArena.MemoryLawful MI)
    (s s' : responder.Server M Z R B O S X) (owner owner_len : Usize) (kind cls : U16)
    (data data_len : Usize) (b : Bool)
    (h : responder.store.Server.encodable MI s owner owner_len kind cls data data_len = ok (b, s')) :
    (∃ t sc,
      s' = { s with arenas := { s.arenas with stage := t, sections := s.arenas.sections }, scratch := sc } ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length) ∧
    (b = true → ∀ n : Dns.Name, n.Valid → owner_len.val = n.flat.length →
      Dns.slice (octetsOf MI s) owner.val owner_len.val = n.flat →
      owner.val + owner_len.val ≤ (octetsOf MI s).length →
      (octetsOf MI s).length + 32 ≤ Usize.max →
      ∃ rd tbl, Dns.decodeRData (octetsOf MI s) false [] (Dns.rdataFormat kind.val cls.val) data.val
          (data.val + data_len.val) = .ok (rd, tbl) ∧
        Dns.slice (octetsOf MI s) data.val data_len.val = Dns.flatRData rd ∧ data_len.val < 2 ^ 16) := by
  unfold responder.store.Server.encodable at h
  obtain ⟨i, hi, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨sq, hsq, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨sa, hsa, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨sn, hsn, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨sd, hsd, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨bytes, hbytes, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨⟨out, back⟩, hout, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨⟨r, sc⟩, hem, h⟩ := DnsNameRun.bind_ok_inv h
  simp only at h
  obtain ⟨st0, back0, hm0, _hr2⟩ := hlaw.stage s.arenas.stage; obtain ⟨hr0, hback⟩ := _hr2
  rw [hm0, ok.injEq, Prod.mk.injEq] at hout
  obtain ⟨rfl, rfl⟩ := hout
  have hframe : ∀ out1 : Slice U8, out1.length = st0.length →
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref (back0 out1) = ok st' ∧
          st'.length = st.length := by
    intro out1 hl st hst
    rw [hr0, ok.injEq] at hst
    subst hst
    exact ⟨out1, hback out1 hl, hl⟩
  cases r with
  | Err e =>
    have h' : (ok (false, { s with arenas := { s.arenas with stage := back0 st0 }, scratch := sc }) :
        Result (Bool × responder.Server M Z R B O S X)) = ok (b, s') := h
    rw [ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨⟨_, _, rfl, hframe st0 rfl⟩, fun hb => absurd hb (by decide)⟩
  | Ok wm =>
  obtain ⟨⟨⟨len, done1⟩, wm', out1⟩, hemit, h⟩ := DnsNameRun.bind_ok_inv h
  have hl1 := DnsEncBack.emit_len _ _ _ _ _ _ hemit
  obtain ⟨i2, hi2, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨at_, hat, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := DnsNameRun.bind_ok_inv h
  have hst : ({ s with arenas := { s.arenas with stage := back0 out1 }, scratch := sc } :
      responder.Server M Z R B O S X) =
      { s with arenas := { s.arenas with stage := back0 out1, sections := s.arenas.sections }, scratch := sc } :=
    rfl
  by_cases hc : (decide ¬done1 = true || len != i3) = true
  · simp only [hc, ↓reduceIte] at h
    have h' : (ok (false, { s with arenas := { s.arenas with stage := back0 out1 }, scratch := sc }) :
        Result (Bool × responder.Server M Z R B O S X)) = ok (b, s') := h
    rw [ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨⟨_, _, hst, hframe out1 hl1⟩, fun hb => absurd hb (by decide)⟩
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b0, hb0, h⟩ := DnsNameRun.bind_ok_inv h
  have h' : (ok (b0, { s with arenas := { s.arenas with stage := back0 out1 }, scratch := sc }) :
      Result (Bool × responder.Server M Z R B O S X)) = ok (b, s') := h
  rw [ok.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  refine ⟨⟨_, _, hst, hframe out1 hl1⟩, fun hb n hv hnl hsl hle hmax => ?_⟩
  subst hb
  have ho : octetsOf MI s = spec bytes := by
    simp only [octetsOf, listOf_val _ _ _ hbytes, wireOf, spec]
  rw [ho] at hsl hle hmax ⊢
  have hiv := DnsEncBack.usz_add_inv hi
  have hi1v := DnsEncBack.usz_add_inv hi1
  have hi2v := DnsEncBack.usz_add_inv hi2
  have hatv := DnsEncBack.usz_add_inv hat
  have hi3v := DnsEncBack.usz_add_inv hi3
  have h12 : (12#usize).val = 12 := rfl
  have h10 : (10#usize).val = 10 := rfl
  have hd1 : done1 = true := by
    by_contra hd; apply hc; simp [hd]
  have hlen : len = i3 := by
    by_contra hd; apply hc; simp [hd]
  subst hd1 hlen
  -- the octets compared
  unfold responder.store.same_octets at hb0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hb0
  have hcmp := same_loop_true out1 bytes at_ data_len data _ 0#usize rfl hb0
  -- the message
  simp only [lift, ok.injEq] at hsq hsa
  subst hsq hsa
  have hbl : (spec bytes).length = bytes.length := by simp [spec, Slice.length]
  obtain ⟨tn, hown⟩ := Dns.Wire.decodeName_flat (spec bytes) [] hv (p := owner.val) (limit := i.val)
    ⟨(spec bytes).drop (owner.val + owner_len.val), by
      rw [← hsl, Dns.slice, ← List.drop_drop, List.take_append_drop]⟩ (by omega)
  rw [← hnl, ← hiv] at hown
  obtain ⟨hse, hel, rd, _hr1⟩ := DnsEncBack.one_record_rdata _
    { responder.write.EMPTY with
      «name».wire.start := owner, «name».wire.«end» := i, kind := kind, «class» := cls,
      ttl := 0#u32, data.start := data, data.«end» := i1 } bytes s.scratch sc wm wm' st0 out1 len
    (by simp [Array.to_slice, Std.Array.empty]) (by simp [Array.to_slice, Array.make]) hem hemit hown
    (by show i.val ≤ bytes.length; rw [← hbl]; omega)
    (by show len.val = _; simp only; omega)
    (fun j hj => by
      have := hcmp j (by simp only at hj; have : (0#usize).val = 0 := rfl; omega)
        (by simp only at hj; omega)
      rw [← this]; simp only; congr 1; omega)
    (by rw [← hbl]; exact hmax)
  obtain ⟨t, hdec, hfl, hsz⟩ := _hr1
  simp only at hdec hfl hsz
  rw [hi1v] at hdec hfl hsz
  refine ⟨rd, t, hdec, ⟨?_, by omega⟩⟩
  rw [show data.val + data_len.val - data.val = data_len.val by omega] at hfl
  exact hfl

end Encodable

end DnsResponderEncodable
