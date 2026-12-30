import DnsEngine.Effect.Responder.Resolve.Target
import DnsEngine.Effect.Responder.Store.Kinds
import DnsEngine.Lemmas.Responder.Finish.Stage
import DnsEngine.Lemmas.Responder.Lookup.Format
import DnsEngine.Lemmas.Responder.Store.SameData

/-! # Records of one TYPE and CLASS name their targets alike -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderFinish
open DnsEffect.Responder.Resolve (target_effect mailKind octet_eq octet_val)
open DnsEffect.Responder.Store (NS_val MX_val)

namespace DnsResponderLookupSets

/-- A row in which `target` finds a name stands for an RR with a target, if some RR of its TYPE and CLASS has one. -/
theorem target_of_same_kind {st : Slice U8} {k : Nat} {r : fictionet_proto_dns.dns_message.Record} {x y : Dns.RR}
    (flat : RowFlat (st.val.take k) r x) {found : Usize × Bool} (run : responder.resolve.target r.kind st r.data.start = ok (some found))
    (type : x.type.val = y.type.val) (cls : x.rclass.val = y.rclass.val)
    (fits : Dns.Wire.RData.Fits (Dns.rdataFormat y.type.val y.rclass.val) y.rdata) {nm : Dns.Name} {six : Bool}
    (named : Dns.additionalTarget y = some (nm, six)) : ∃ other, Dns.additionalTarget x = some (other, six) := by
  have own := flat.rdata_fits
  rw [type, cls] at own
  unfold Dns.additionalTarget at named
  split at named
  case h_6 f n data =>
    split at named
    swap
    · cases named
    rename_i srv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj named)
    rw [srv.1, rdataFormat_srv] at own fits
    split at own
    swap
    · rw [ite_eq_right ‹_›, data] at fits
      simp [Dns.Wire.RData.Fits, Dns.Wire.ExtFits, Dns.Wire.ExtLayout] at fits
    cases rdata : x.rdata <;> rw [rdata] at own <;> simp only [Dns.Wire.RData.Fits] at own
    obtain ⟨-, ⟨six, one⟩, rfl⟩ := own
    obtain ⟨other, rfl⟩ := List.length_eq_one_iff.mp one
    refine ⟨other, by simp only [Dns.additionalTarget, rdata]; rw [ite_eq_left ⟨type.trans srv.1, ?_⟩]⟩
    -- `target` finds no root
    rintro rfl
    have kind : r.kind.val = 33 := by rw [← flat.type_eq, type, srv.1]
    have at_data := at_prefix (List.take_prefix _ _) flat.data_at
    rw [rdata] at at_data
    have zero := Dns.Wire.at_octet at_data (i := 6) (by simp [Dns.flatRData, Dns.Name.flat, six])
    cases (target_effect ..).mp run with
    | ns isNs => simp [isNs, NS_val] at kind
    | mail _ isMail => unfold mailKind at isMail; omega
    | mx _ _ isMx => simp [isMx, MX_val] at kind
    | @srv t _ _ _ _ at_ named =>
      obtain ⟨c, read, isC⟩ := DnsResponderStore.octet_spec st t
      rw [octet_eq] at read
      apply named
      rw [← octet_val st t.val c (DnsEffect.Lib.ok_inj read).symm, isC, at_, zero]
      simp [Dns.flatRData, Dns.Name.flat, six]
  case h_7 => cases named
  all_goals
    rename_i data
    rw [data] at fits
    generalize Dns.rdataFormat y.type.val y.rclass.val = fmt at own fits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at fits
    cases rdata : x.rdata <;> rw [rdata] at own <;>
      simp_all [Dns.Wire.RData.Fits, Dns.Wire.ExtFits, Dns.Wire.ExtLayout, Dns.additionalTarget]

end DnsResponderLookupSets
