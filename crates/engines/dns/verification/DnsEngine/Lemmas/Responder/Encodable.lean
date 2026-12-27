import DnsEngine.Inv.Responder.Run
import DnsEngine.Record.Responder.Arena
import DnsEncOne
import DnsEngine.Effect.Responder.Names.Octet
import DnsEngine.Effect.Responder.Store.Encodable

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
  rw [DnsEffect.Responder.Names.octet_eq, ok.injEq] at h
  subst h
  by_cases hi : i.val < x.val.length
  · simp only [spec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
  · have hle : x.val.length ≤ i.val := by omega
    simp only [spec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hle,
      Option.map_none, Option.getD_none]
    all_goals rfl

/-- The walk of `same_octets`'s loop answering true: the octets from `i` on agree. -/
theorem same_loop_true (x y : Slice U8) (a alen b i : Usize) {v : Bool}
    (h : DnsEffect.Responder.Store.SameOctets x a alen y b i v) (hv : v = true) :
    ∀ j, i.val ≤ j → j < alen.val →
      (spec x).getD (a.val + j) 0 = (spec y).getD (b.val + j) 0 := by
  unfold DnsEffect.Responder.Store.SameOctets at h
  induction h with
  | found _ answer =>
    rw [answer.1] at hv; cases hv
  | @next i i1 v _ pass succ _ ih =>
    intro j hj hj'
    rcases Nat.lt_or_ge i.val j with hlt | hle
    · exact ih hv j (by omega) hj'
    · have hji : j = i.val := by omega
      subst hji
      cases pass with
      | mk posA atA posB atB same =>
        have e2 := octet_getD x _ _ atA
        have e4 := octet_getD y _ _ atB
        have heq := UScalar.eq_of_val_eq (by simpa using same)
        rw [DnsEncBack.usz_add_inv posA] at e2
        rw [DnsEncBack.usz_add_inv posB] at e4
        rw [e2, e4, heq]
  | done _ => intro j hj hj'; omega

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
  obtain ⟨st0, back0, hLw4⟩ := hlaw.stage s.arenas.stage; have hm0 := hLw4.as_mut; have hr0 := hLw4.as_ref; have hback := hLw4.write_back
  have hframe : ∀ out1 : Slice U8, out1.length = st0.length →
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref (back0 out1) = ok st' ∧
          st'.length = st.length := by
    intro out1 hl st hst
    rw [hr0, ok.injEq] at hst
    subst hst
    exact ⟨out1, hback out1 hl, hl⟩
  have hview : ∀ {out : Slice U8} {back : Slice U8 → S},
      MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (out, back) →
        out = st0 ∧ back = back0 := by
    intro out back h
    rw [hm0, ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  match (DnsEffect.Responder.Store.encodable_effect MI s owner owner_len kind cls data data_len
    (b, s')).mp h with
  | .refused (setup := setup) .. =>
    obtain ⟨rfl, rfl⟩ := hview setup.stage
    exact ⟨⟨_, _, rfl, hframe _ rfl⟩, fun hb => absurd hb (by decide)⟩
  | .unequal (setup := setup) (written := written) .. =>
    obtain ⟨rfl, rfl⟩ := hview setup.stage
    obtain ⟨_, hemit⟩ := written.emit
    exact ⟨⟨_, _, rfl, hframe _ (DnsEncBack.emit_len _ _ _ _ _ _ hemit)⟩,
      fun hb => absurd hb (by decide)⟩
  | .compared (oend := i) (dend := i1) (bytes := bytes) (out1 := out1) (wm := wm) (sc := sc)
      (len := len) (done := done1) (at_ := at_) (fin := i3) (setup := setup) (emitter := hem)
      (written := written) (whole := hc) (compare := hb0) .. =>
  obtain ⟨rfl, rfl⟩ := hview setup.stage
  obtain ⟨wm', hemit⟩ := written.emit
  have hl1 := DnsEncBack.emit_len _ _ _ _ _ _ hemit
  obtain ⟨i2, hi2, hat⟩ := written.rdata
  obtain ⟨r, hr, row⟩ := setup.message.answers
  refine ⟨⟨_, _, rfl, hframe _ hl1⟩, fun hb n hv hnl hsl hle hmax => ?_⟩
  subst hb
  have ho : octetsOf MI s = spec bytes := by
    simp only [octetsOf, listOf_val _ _ _ setup.octets, wireOf, spec]
  rw [ho] at hsl hle hmax ⊢
  have hiv := DnsEncBack.usz_add_inv setup.ownerEnd
  have hi1v := DnsEncBack.usz_add_inv setup.dataEnd
  have hi2v := DnsEncBack.usz_add_inv hi2
  have hatv := DnsEncBack.usz_add_inv hat
  have hi3v := DnsEncBack.usz_add_inv written.past
  have h12 : (12#usize).val = 12 := rfl
  have h10 : (10#usize).val = 10 := rfl
  have hd1 : done1 = true := by
    by_contra hd; apply hc; simp [hd]
  have hlen : len = i3 := by
    by_contra hd; apply hc; simp [hd]
  subst hd1 hlen
  -- the octets compared
  obtain walk : DnsEffect.Responder.Store.SameOctets out1 at_ data_len bytes data 0#usize true := by
    cases (DnsEffect.Responder.Store.same_octets_effect _ _ _ _ _ _ _).mp hb0 with
    | walk _ w => exact w
  have hcmp := same_loop_true out1 bytes at_ data_len data 0#usize walk rfl
  -- the message
  have hbl : (spec bytes).length = bytes.length := by simp [spec, Slice.length]
  obtain ⟨tn, hown⟩ := Dns.Wire.decodeName_flat (spec bytes) [] hv (p := owner.val) (limit := i.val)
    ⟨(spec bytes).drop (owner.val + owner_len.val), by
      rw [← hsl, Dns.slice, ← List.drop_drop, List.take_append_drop]⟩ (by omega)
  rw [← hnl, ← hiv] at hown
  obtain ⟨-, -, rd, _hr1⟩ := DnsEncBack.one_record_rdata _ r bytes s.scratch sc wm wm' _ out1 len
    setup.message.questions hr hem hemit (by rw [row.nameEnd, row.nameStart]; exact hown)
    (by rw [row.nameEnd]; show i.val ≤ bytes.length; rw [← hbl]; omega)
    (by rw [row.nameEnd, row.nameStart, row.dataEnd, row.dataStart]; omega)
    (fun j hj => by
      rw [row.nameEnd, row.nameStart]
      rw [row.dataEnd, row.dataStart] at hj
      have := hcmp j (by have : (0#usize).val = 0 := rfl; omega) (by omega)
      rw [row.dataStart, ← this]; congr 1; omega)
    (by rw [← hbl]; exact hmax)
  obtain ⟨t, hdec, hfl, hsz⟩ := _hr1
  simp only [row.kind, row.klass, row.dataStart, row.dataEnd, hi1v] at hdec hfl hsz
  refine ⟨rd, t, hdec, ⟨?_, by omega⟩⟩
  rw [show data.val + data_len.val - data.val = data_len.val by omega] at hfl
  exact hfl

end Encodable

end DnsResponderEncodable
