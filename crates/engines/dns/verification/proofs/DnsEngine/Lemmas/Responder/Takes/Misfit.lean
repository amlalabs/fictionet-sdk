import DnsEngine.Lemmas.Responder.Takes.Record

/-! # What is not appended does not fit

The converse of `append_takes` and `encodable_takes`: a server that refuses octets has no room for them, or they are not the data of a record. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsResponderTakes

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {w : Option Nat}
  {s s1 s2 : responder.Server M Z R B O S X} {x y : Slice U8} {at1 at2 : Usize} {why : responder.Refusal}

theorem append_misfit (hlaw : DnsResponderArena.MemoryLawful MI) (run : responder.store.Server.append MI s x = ok (.Err why, s1)) :
    why = .NoRoom ∧ (octetsOf MI s).length < s.octets_len.val + x.length := by
  obtain ⟨_, _, rfl, out⟩ := append_spec MI hlaw.octets s _ x _ run
  exact ⟨out.result.1, out.full _ rfl⟩

/-- There is room for the first slice and not for both. -/
theorem second_misfit (hlaw : DnsResponderArena.MemoryLawful MI) (first : responder.store.Server.append MI s x = ok (.Ok at1, s1))
    (second : responder.store.Server.append MI s1 y = ok (.Err why, s2)) :
    why = .NoRoom ∧ (octetsOf MI s).length < s.octets_len.val + (x.length + y.length) := by
  obtain ⟨rfl, full⟩ := append_misfit hlaw second
  obtain ⟨_, _, rfl, out⟩ := append_spec MI hlaw.octets s _ x _ first
  obtain ⟨-, len_eq, -⟩ := out.result
  rw [out.length_eq] at full
  simp only at full len_eq
  exact ⟨rfl, by omega⟩

/-- The octets `y` are the data of no record of this TYPE and CLASS. -/
theorem not_encodable (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) {n : Dns.Name} {kind cls : U16}
    (valid : n.Valid) (wire : wireOf x.val = n.flat) (type : ZoneType kind.val) (class_ne : cls.val ≠ Dns.RRClass.any)
    (first : responder.store.Server.append MI s x = ok (.Ok at1, s1)) (second : responder.store.Server.append MI s1 y = ok (.Ok at2, s2))
    {s3 : responder.Server M Z R B O S X}
    (refused : responder.store.Server.encodable MI s2 at1 (Slice.len x) kind cls at2 (Slice.len y) = ok (false, s3)) (short : y.length < 2 ^ 16)
    {rd : Dns.RData} (flat : wireOf y.val = Dns.flatRData rd) : ¬ Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) rd := fun fits => by
  have both := two_appends MI hlaw good x y at1 at2 first second
  have most := both.octets_len_le
  have mark := both.octets_len_val
  have at_eq := both.at2_val
  obtain ⟨_, taken⟩ := encodable_takes MI hlaw both.good (data := at2) (data_len := Slice.len y) type class_ne (owner_named both valid wire)
    (by rw [Slice.len_val]; omega) (by rw [Slice.len_val]; omega) (by rw [Slice.len_val, both.slice_y, flat]) fits
  cases DnsEffect.Lib.ok_inj (taken.symm.trans refused)

end DnsResponderTakes
