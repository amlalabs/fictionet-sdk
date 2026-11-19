import DnsEngineRust.ZoneFields

/-! # The apex NS clause of `Zone.Valid` (step 5)

`has_apex_ns_spec`: on the records of a zone, `zones::has_apex_ns`
decides `Zone.Valid`'s clause that some record is an NS record owned by
the origin (RFC 1034 section 4.2.1, RFC 2181 section 6). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

/-- The TYPE of the record at `at'`, read after its owner. -/
theorem record_type_at (x : Slice U8) (at' : Usize) {r : Dns.RR} (hr : RecordAt x.val at'.val r) :
    ∃ e : Usize, zones.name_end x at' = ok e ∧
      ∃ k : U16, message.be16 x e = ok k ∧ k.val = r.type.val := by
  have hb := hr.bound
  have hlen : x.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨e, he, hev⟩ := name_end_spec x at' hr.name
  have hf : ∀ i, i < 12 → x.val.getD (e.val + i) 0#u8 = (fieldsWire r).getD i 0#u8 := by
    intro i hi; rw [hev]; exact hr.field hi
  obtain ⟨kind, hk, hkv⟩ := be16_at x e r.type.isLt
    (by simpa [fieldsWire, be16W] using hf 0 (by omega))
    (by simpa [fieldsWire, be16W] using hf 1 (by omega)) (by omega)
  exact ⟨e, he, kind, hk, hkv⟩

/-- `has_apex_ns`'s loop over the records still to look at. -/
theorem has_apex_ns_loop_spec (x : Slice U8) (count : U32) (origin : Usize) {o : Dns.Name}
    (ho : FlatAt x.val origin.val o) :
    ∀ (rs : List Dns.RR) (here : Usize) (k : U32), RecordsAt x.val here.val rs →
      count.val = k.val + rs.length →
      zones.has_apex_ns_loop x count origin here k =
        ok (decide (∃ r ∈ rs, DnsEngine.sameName r.name o = true ∧ r.type.val = 2)) := by
  intro rs
  induction rs with
  | nil =>
    intro here k _ hc
    rw [zones.has_apex_ns_loop]
    have hnot : ¬ k < count := by scalar_tac
    simp [hnot]
  | cons r rs ih =>
    intro here k hrs hc
    obtain ⟨hr, hlen, hrest⟩ := hrs
    rw [zones.has_apex_ns_loop]
    have hlt : k < count := by simp at hc; scalar_tac
    obtain ⟨e, he, kind, hk, hkv⟩ := record_type_at x here hr
    obtain ⟨e', he', hev'⟩ := record_end_spec x here hr hlen
    obtain ⟨k1, hk1, hk1v⟩ := TableProofs.ok_of_spec
      (U32.add_spec (x := k) (y := 1#u32) (by simp at hc; scalar_tac))
    have hnext := ih e' k1 (by rw [hev']; exact hrest) (by simp at hc hk1v ⊢; omega)
    simp only [hlt, ite_true, he, hk, he', hk1, bind_ok, same_name_spec x x here origin hr.name ho,
      hnext]
    by_cases h2 : r.type.val = 2
    · have hk2 : kind = 2#u16 := UScalar.eq_of_val_eq (by rw [hkv, h2]; rfl)
      by_cases hs : DnsEngine.sameName r.name o = true
      · simp only [hk2, hs, ite_true]
        congr 1; symm
        simp only [decide_eq_true_eq]
        exact ⟨r, List.mem_cons_self .., hs, h2⟩
      · simp only [hk2, hs, ite_true, Bool.false_eq_true, ite_false]
        congr 1
        simp [hs]
    · have hk2 : ¬ kind = 2#u16 := fun h => h2 (by rw [← hkv, h]; rfl)
      simp only [hk2, ite_false]
      congr 1
      simp [h2]

/-- `has_apex_ns` on the records of the zone at `at'`: `Zone.Valid`'s apex
NS clause. -/
theorem has_apex_ns_spec (x : Slice U8) (at' here : Usize) (count : U32) {z : DnsEngine.Zone}
    (hz : ZoneAt x.val at'.val z)
    (hhere : here.val = at'.val + (nameWire z.origin).length + 2 + (nameWire z.primary).length + 4)
    (hcount : count.val = z.records.length) :
    zones.has_apex_ns x here count at' =
      ok (decide (∃ r ∈ z.records, DnsEngine.sameName r.name z.origin = true ∧ r.type.val = 2)) := by
  unfold zones.has_apex_ns
  exact has_apex_ns_loop_spec x count at' hz.1 z.records here 0#u32
    (by rw [hhere]; exact hz.2.2.2.2.2) (by rw [hcount]; simp)

end DnsEngineRust
