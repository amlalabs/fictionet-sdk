import DnsEngine.Lemmas.Responder.Lookup.Exact.Node
import DnsEngine.Lemmas.Responder.Names.Selects

/-! # What `node` reads of one record row

`node` walks over the record rows and takes those of the zone that the name owns and the QTYPE selects. `node_cell` says that of one row
with its RR. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt

namespace DnsResponderLookupExact
variable {M Z R B O S X : Type}
variable (MI : responder.Memory M Z R B O S X)

/-- Record row `i` is `row` and stands for the RR `y`. It is `taken` if it is of zone `z`, the QTYPE selects its TYPE, and its owner is the
name `m`. -/
structure Cell (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (m : Dns.Name) (i : Usize) (row : responder.RecordRow)
    (taken : Bool) (hil : i.val < (recordRows MI s).length) (y : Dns.RR) : Prop where
  lt : i.val < s.records_len.val
  is_row : row = (recordRows MI s)[i.val]'hil
  read : responder.store.Server.record MI s i = ok row
  row_ok : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y
  taken_iff : taken = true ↔ row.zone = z ∧ Dns.QuestionSelectsType qtype.val row.kind.val ∧ Dns.Name.Equiv y.name m

theorem node_cell (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (good : StoreGood MI config s) {z at_ : Usize} {qtype : U16} {m : Dns.Name} (valid : m.Valid)
    (named : StagedName MI s rp at_ m) {i : Usize} {row : responder.RecordRow} {taken : Bool}
    (cell : DnsEffect.Responder.Resolve.Node.At MI s z at_ qtype i row taken) : ∃ hil y, Cell MI s z qtype m i row taken hil y := by
  cases cell with
  | untaken lt read selects untaken =>
    obtain ⟨hil, y, read', row_ok⟩ := row_view MI hlaw (good.toW MI none) i lt
    rw [read', ok.injEq] at read; subst read
    obtain ⟨_, selects', selected⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [selects', ok.injEq] at selects; subst selects
    exact ⟨hil, y, { lt, is_row := rfl, read := read', row_ok, taken_iff := by grind }⟩
  | taken lt read selects taken octets view owner =>
    obtain ⟨hil, y, read', row_ok⟩ := row_view MI hlaw (good.toW MI none) i lt
    rw [read', ok.injEq] at read; subst read
    obtain ⟨_, selects', selected⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [selects', ok.injEq] at selects; subst selects
    obtain ⟨_, octets', same⟩ := octets_ok MI hlaw s
    rw [octets', ok.injEq] at octets; subst octets
    obtain ⟨_, at_name⟩ := drop_of_at (named _ view)
    obtain ⟨_, owner', owned⟩ := DnsEngineNames.zones_same_name_rfc _ _ _ at_ y.name m _ _ row_ok.owner.1 valid
      (drop_of_nameAt _ same row_ok.owner) at_name
    rw [owner', ok.injEq] at owner; subst owner
    exact ⟨hil, y, { lt, is_row := rfl, read := read', row_ok, taken_iff := by grind }⟩

end DnsResponderLookupExact
