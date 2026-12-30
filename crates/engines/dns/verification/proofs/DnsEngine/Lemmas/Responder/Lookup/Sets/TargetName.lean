import DnsEngine.Effect.Responder.Resolve.Target
import DnsEngine.Effect.Responder.Store.Kinds
import DnsEngine.Lemmas.Responder.Finish.Stage
import DnsEngine.Lemmas.Responder.Lookup.Format
import DnsEngine.Lemmas.Responder.Store.SameData

/-! # The name that `target` finds in a record

It is the name whose addresses additional section processing looks up (`Dns.additionalTarget`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderFinish
open DnsEffect.Responder.Resolve (target_effect octet_eq octet_val octetAt mailKind)
open DnsEffect.Responder.Store (MX_val SRV_val)

namespace DnsResponderLookupSets

/-- A name starts with the octet 0 when it is the root, and with the length of a label when it is not. -/
theorem octet_root {st : Slice U8} {t : Usize} {n : Dns.Name} (valid : n.Valid) (at_ : Dns.Wire.At (wireOf st.val) t.val n.flat) :
    octetAt st t.val = 0 ↔ n = [] := by
  obtain ⟨c, read, isC⟩ := DnsResponderStore.octet_spec st t
  rw [octet_eq] at read
  rw [← octet_val st t.val c (DnsEffect.Lib.ok_inj read).symm, isC]
  cases n with
  | nil => simpa [Dns.Name.flat] using Dns.Wire.at_octet at_ (i := 0) (by simp [Dns.Name.flat])
  | cons label labels =>
    have first := Dns.Wire.at_octet at_ (i := 0) (by simp [Dns.Name.flat])
    have length : 1 ≤ label.length ∧ label.length ≤ 63 := valid.1 label (List.mem_cons_self ..)
    simp only [Nat.add_zero, Dns.Name.flat, List.map_cons, List.flatten_cons, List.cons_append, List.getElem_cons_zero] at first
    rw [first, Dns.Wire.toUInt8_toNat (by omega)]
    simp only [reduceCtorEq, iff_false]
    omega

/-- What `target` finds in a record of `bytes` that stands for the RR `x`: nothing, or where the name is and whether AAAA is wanted too. -/
def TargetName (bytes : List U8) (x : Dns.RR) : Option (Usize × Bool) → Prop
  | none => Dns.additionalTarget x = none
  | some (t, six) => ∃ n, Dns.additionalTarget x = some (n, six) ∧ n.Valid ∧ Dns.Wire.At (wireOf bytes) t.val n.flat

theorem target_name {st : Slice U8} {k : Nat} {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR}
    (flat : RowFlat (st.val.take k) r x) {found : Option (Usize × Bool)}
    (run : responder.resolve.target r.kind r.class st r.data.start = ok found) : TargetName (st.val.take k) x found := by
  have fits := flat.rdata_fits
  have data := flat.data_at
  cases (target_effect ..).mp run with
  | ns kind =>
    rw [flat.type_eq, kind, NS_val] at fits
    cases rdata : x.rdata <;> rw [rdata] at fits data <;>
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.Wire.RData.Fits, Dns.Wire.ExtFits, Dns.Wire.ExtLayout] at fits
    exact ⟨_, by rw [Dns.additionalTarget, rdata], fits, data⟩
  | mail _ kind =>
    obtain kind | kind | kind := kind <;> rw [flat.type_eq, kind] at fits <;>
      cases rdata : x.rdata <;> rw [rdata] at fits data <;>
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb,
        Dns.Wire.RData.Fits, Dns.Wire.ExtFits, Dns.Wire.ExtLayout] at fits <;>
      exact ⟨_, by rw [Dns.additionalTarget, rdata], fits, data⟩
  | mx _ _ kind start =>
    rw [flat.type_eq, kind, MX_val] at fits
    cases rdata : x.rdata <;> rw [rdata] at fits data <;>
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb,
        Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx,
        Dns.Wire.RData.Fits, Dns.Wire.ExtFits, Dns.Wire.ExtLayout] at fits
    have after := (Dns.Wire.at_append.mp data).2
    rw [Dns.Wire.length_beBytes, ← start] at after
    exact ⟨_, by rw [Dns.additionalTarget, rdata], fits, after⟩
  | srv _ _ _ kind inet start named =>
    have type : x.type.val = 33 := by rw [flat.type_eq, kind, SRV_val]
    rw [type, rdataFormat_srv, ite_eq_left (by rw [flat.class_eq, inet, DnsEffect.Responder.Resolve.IN_val]; rfl)] at fits
    cases rdata : x.rdata <;> rw [rdata] at fits data <;> simp only [Dns.Wire.RData.Fits] at fits
    obtain ⟨valid, ⟨six, one⟩, rfl⟩ := fits
    obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp one
    have valid := valid n (List.mem_singleton_self n)
    simp only [Dns.flatRData, List.flatMap_cons, List.flatMap_nil, List.append_nil] at data
    have after := (Dns.Wire.at_append.mp data).2
    rw [six, ← start] at after
    exact ⟨n, by simp [Dns.additionalTarget, rdata, type, mt (octet_root valid (at_prefix (List.take_prefix _ _) after)).mpr named], valid, after⟩
  | none notNs notMail notMx start noTarget =>
    have kinds := fmt_kind x.type.val x.rclass.val
    have ns : x.type.val ≠ 2 := fun type => notNs (UScalar.eq_of_val_eq (by rw [← flat.type_eq, type, NS_val]))
    have mx : x.type.val ≠ 15 := fun type => notMx (UScalar.eq_of_val_eq (by rw [← flat.type_eq, type, MX_val]))
    unfold mailKind at notMail
    rw [← flat.type_eq] at notMail
    change Dns.additionalTarget x = none
    unfold Dns.additionalTarget
    split
    case h_6 f n rdata =>
      refine ite_eq_right ?_
      rintro ⟨type, named⟩
      rw [type, rdataFormat_srv, rdata] at fits
      split at fits
      swap
      · simp [Dns.Wire.RData.Fits, Dns.Wire.ExtFits, Dns.Wire.ExtLayout] at fits
      obtain ⟨valid, ⟨six, -⟩, -⟩ := fits
      simp only [rdata, Dns.flatRData, List.flatMap_cons, List.flatMap_nil, List.append_nil] at data
      have after := (Dns.Wire.at_append.mp data).2
      rw [six, ← start] at after
      exact noTarget ⟨UScalar.eq_of_val_eq (by rw [← flat.type_eq, type, SRV_val]),
        UScalar.eq_of_val_eq (by rw [← flat.class_eq, ‹x.rclass.val = _›, DnsEffect.Responder.Resolve.IN_val]; rfl),
        mt (octet_root (valid n (List.mem_singleton_self n)) (at_prefix (List.take_prefix _ _) after)).mp named⟩
    case h_7 => rfl
    all_goals
      rename_i rdata
      rw [rdata] at fits
      generalize format : Dns.rdataFormat x.type.val x.rclass.val = fmt at fits
      cases fmt <;> simp only [Dns.Wire.RData.Fits] at fits
      grind [kinds.ns, kinds.md, kinds.mf, kinds.mb, kinds.mx]

end DnsResponderLookupSets
