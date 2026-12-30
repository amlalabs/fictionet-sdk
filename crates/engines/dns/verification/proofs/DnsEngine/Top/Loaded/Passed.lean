import DnsEngine.Top.Loaded.Clashes
import DnsEngine.Top.Loaded.Outside

/-! # The checks of a record that is accepted

The zones that hold the record show that most rules are met. `Passed` is what they do not show: the checks of `add_record` that look at what is
no rule of a zone, or that the server need not keep. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- `s` has nothing against a record of this owner and TYPE in its zone `zone`. -/
structure Passed (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (zone : Nat) (n : Dns.Name) (kind : U16) : Prop where
  inUse : zone < (zoneRows MI s).length
  notSoa : kind ≠ responder.store.SOA
  partner : ∃ pair, PartnerOut MI s zone n kind pair
  noDname : Below n (orgOf MI s zone) → ∀ y ∈ zoneRRs MI s zone, Dns.Name.Equiv y.name n →
    ¬ (kind.val = Dns.RRType.ns ∧ y.type.val = 39) ∧ ¬ (kind.val = 39 ∧ y.type.val = Dns.RRType.ns)

variable {config : responder.Config} {w : Option Nat} {s s' : responder.Server M Z R B O S X} {zone : Usize} {n : Dns.Name} {kind : U16}

theorem Passed.of_kept (good : StoreGoodW MI w config s) (kept : Kept MI s s') {k : Nat} (passed : Passed MI s' k n kind) : Passed MI s k n kind := by
  have view := SameView.of_kept MI good kept
  obtain ⟨org, cls, -, rrs⟩ := view.funs
  obtain ⟨inUse, notSoa, ⟨pair, partner⟩, noDname⟩ := passed
  rw [view.rows] at inUse
  rw [org, rrs] at noDname
  refine ⟨inUse, notSoa, ⟨pair, ?_⟩, noDname⟩
  cases pair with
  | none => simpa only [PartnerOut, dsParent_iff, org, cls, rrs, view.rows] using partner
  | some other =>
    obtain ⟨isNs, inUse, ne, rclass, place⟩ := partner
    exact ⟨isNs, by rwa [view.rows] at inUse, ne, by rwa [cls] at rclass, by rwa [org, rrs] at place⟩

/-- A record that is accepted has no text that is too long, and passed the checks. -/
theorem add_record_passed (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) {record : records.Record}
    (named : IsName record.owner n) (isKind : record.data.kind = ok kind)
    (run : responder.store.Server.add_record MI s zone record = ok (.Ok (), s')) :
    ¬ DnsEffect.Responder.Store.LongText record.data ∧ Passed MI s zone.val n kind := by
  cases (DnsEffect.Responder.Store.add_record_effect MI s zone record _ s').mp run with
  | @staged _ _ _ s1 _ wrote isKind' add =>
    obtain rfl := DnsEffect.Lib.ok_inj (isKind.symm.trans isKind')
    have kept := wrote_kept MI hlaw good (DnsEffect.Responder.Store.write_data_fills record.data) wrote
    obtain ⟨data, -, front⟩ := wrote_front MI hlaw (DnsEffect.Responder.Store.write_data_fills record.data) wrote
    refine ⟨?_, .of_kept good kept ?_⟩
    · obtain ⟨_, write⟩ := wrote
      exact DnsEffect.Responder.Store.write_data_short write
    have good := good_of_kept MI good kept
    have checked : ∃ zr pair, DnsEffect.Responder.Store.AddRecord.Checked MI s1 zone
        { owner := DnsEffect.Names.nameBytes record.owner, kind, ttl := record.ttl_s, data } zr pair := by
      cases (DnsEffect.Responder.Store.add_staged_effect MI front ..).mp add with
      | already checked | added checked | addedPair checked => exact ⟨_, _, checked⟩
    obtain ⟨_, pair, held, _, partner, checks, delegation⟩ := checked
    have held : zone.val < s1.zones_len.val := by scalar_tac
    have inUse := (zoneRows_length MI good).symm ▸ held
    refine ⟨inUse, DnsEffect.Responder.Store.record_ok_not_soa MI checks,
      ⟨pair, cut_partner_ok MI hlaw good zone held _ kind n named.1 named.2 pair partner⟩, ?_⟩
    cases delegation_ok_answer hlaw good inUse (r := ⟨n, fin16 kind, 0, 0, .txt []⟩) named.1 named.2 rfl delegation with
    | taken noDname => simpa only [fin16_val] using noDname

end DnsLoaded
