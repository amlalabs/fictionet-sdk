import DnsEngine.Effect.Responder.Resolve.Wildcard
import DnsEngine.Lemmas.Responder.Lookup.Exact.Node
import DnsEngine.Lemmas.Responder.Names.Selects

/-! # What `node` and `wildcard` read of one record row

`node` walks over the record rows and takes those of the zone that the name owns and the QTYPE selects. `node_cell` says that of one row
with its RR, and `star_cell` says it for a wildcard's walk, which can take a CNAME as well. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt

namespace DnsResponderLookupExact
variable {M Z R B O S X : Type}
variable (MI : responder.Memory M Z R B O S X)

/-- Record row `i` is `row` and stands for the RR `y`. It is `taken` if it is of zone `z`, the walk `wants` its TYPE, and its owner is the
name `m`. -/
structure Cell (s : responder.Server M Z R B O S X) (z : Usize) (wants : Nat → Prop) (m : Dns.Name) (i : Usize) (row : responder.RecordRow)
    (taken : Bool) (hil : i.val < (recordRows MI s).length) (y : Dns.RR) : Prop where
  lt : i.val < s.records_len.val
  is_row : row = (recordRows MI s)[i.val]'hil
  read : responder.store.Server.record MI s i = ok row
  row_ok : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y
  taken_iff : taken = true ↔ row.zone = z ∧ wants row.kind.val ∧ Dns.Name.Equiv y.name m

/-- A walk looks at the owner's name only of a row that it wants. -/
theorem cell_of_wanted (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (good : StoreGood MI config s) {z at_ : Usize} {wants : Nat → Prop} {m : Dns.Name} (valid : m.Valid)
    (named : StagedName MI s rp at_ m) {i : Usize} {row : responder.RecordRow} {taken wanted : Bool} (lt : i.val < s.records_len.val)
    (read : responder.store.Server.record MI s i = ok row) (is_wanted : wanted = true ↔ row.zone = z ∧ wants row.kind.val)
    (owned : (wanted = false ∧ taken = false) ∨ (wanted = true ∧ ∃ o st, responder.store.Server.octets MI s = ok o ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧ zones.same_name o row.owner st at_ = ok taken)) :
    ∃ hil y, Cell MI s z wants m i row taken hil y := by
  obtain ⟨hil, y, read', row_ok⟩ := row_view MI hlaw (good.toW MI none) i lt
  rw [read', ok.injEq] at read; subst read
  refine ⟨hil, y, { lt, is_row := rfl, read := read', row_ok, taken_iff := ?_ }⟩
  obtain ⟨out, untaken⟩ | ⟨isIn, o, st, octets, view, owner⟩ := owned
  · grind
  · obtain ⟨_, octets', same⟩ := octets_ok MI hlaw s
    rw [octets', ok.injEq] at octets; subst octets
    obtain ⟨_, at_name⟩ := drop_of_at (named _ view)
    obtain ⟨_, owner', owned⟩ := DnsEngineNames.zones_same_name_rfc _ _ _ at_ y.name m _ _ row_ok.owner.1 valid
      (drop_of_nameAt _ same row_ok.owner) at_name
    rw [owner', ok.injEq] at owner; subst owner
    grind

theorem node_cell (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (good : StoreGood MI config s) {z at_ : Usize} {qtype : U16} {m : Dns.Name} (valid : m.Valid)
    (named : StagedName MI s rp at_ m) {i : Usize} {row : responder.RecordRow} {taken : Bool}
    (cell : DnsEffect.Responder.Resolve.Node.At MI s z at_ qtype i row taken) :
    ∃ hil y, Cell MI s z (Dns.QuestionSelectsType qtype.val) m i row taken hil y := by
  obtain ⟨_, selects, selected⟩ := DnsResponderNames.selects_rfc qtype row.kind
  cases cell with
  | untaken lt read selects' untaken =>
    obtain rfl := DnsEffect.Lib.ok_inj (selects'.symm.trans selects)
    exact cell_of_wanted MI hlaw good valid named lt read (by simp [selected]) (.inl ⟨untaken, rfl⟩)
  | taken lt read selects' taken octets view owner =>
    obtain rfl := DnsEffect.Lib.ok_inj (selects'.symm.trans selects)
    exact cell_of_wanted MI hlaw good valid named lt read (by simp [selected]) (.inr ⟨taken, _, _, octets, view, owner⟩)

/-- What a wildcard's walk wants: the TYPEs that `qtype` selects, and CNAME when `cname`. -/
def StarWants (qtype : U16) (cname : Bool) (type : Nat) : Prop :=
  Dns.QuestionSelectsType qtype.val type ∨ type = Dns.RRType.cname ∧ cname = true

theorem star_cell (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (good : StoreGood MI config s) {z star : Usize} {qtype : U16} {cname : Bool} {m : Dns.Name} (valid : m.Valid)
    (named : StagedName MI s rp star m) {i : Usize} {row : responder.RecordRow} {taken : Bool}
    (cell : DnsEffect.Responder.Resolve.Wildcard.At MI s z star qtype cname i row taken) :
    ∃ hil y, Cell MI s z (StarWants qtype cname) m i row taken hil y := by
  obtain ⟨_, selects, selected⟩ := DnsResponderNames.selects_rfc qtype row.kind
  have kind : row.kind = responder.store.CNAME ↔ row.kind.val = Dns.RRType.cname := by
    rw [UScalar.eq_equiv, CNAME_val]; rfl
  cases cell with
  | untaken lt read selects' untaken =>
    obtain rfl := DnsEffect.Lib.ok_inj (selects'.symm.trans selects)
    exact cell_of_wanted MI hlaw good valid named lt read (by simp [DnsEffect.Responder.Resolve.takesB, StarWants, selected, kind])
      (.inl ⟨untaken, rfl⟩)
  | taken lt read selects' taken octets view owner =>
    obtain rfl := DnsEffect.Lib.ok_inj (selects'.symm.trans selects)
    exact cell_of_wanted MI hlaw good valid named lt read (by simp [DnsEffect.Responder.Resolve.takesB, StarWants, selected, kind])
      (.inr ⟨taken, _, _, octets, view, owner⟩)

end DnsResponderLookupExact
