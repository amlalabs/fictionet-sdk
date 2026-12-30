import DnsEngine.Top.Loaded.Holds
import DnsEngine.Lemmas.Responder.Lookup.Exact.Cell
import DnsEngine.Lemmas.Responder.Lookup.Built.Fits
import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes

/-! # The walk over the records puts the addresses in the answer

`node` walks over the record rows and puts those that answer the question in the reply. For the TYPE A they are the addresses that the zone
holds for the name, in the order of the rows, and there is room for them all (`walk_answers`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupExact DnsResponderLookupFrame
open DnsEffect.Responder.Resolve (doneOr)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- A reply with an answer section and nothing else. -/
def onlyAnswer (answer : List Dns.RR) : Secs := { Secs.empty with an := answer }

/-! ## The addresses in the rows still to come -/

/-- The addresses of `n` that zone 0 holds in the record rows from row `i` on. -/
noncomputable def addressesFrom (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (n : Dns.Name) (i : Nat) :
    List Dns.RR :=
  addressRRs n ((((recordRows MI s).drop i).filter fun r => r.zone.val = 0).filterMap (rrOf (octetsOf MI s)))

theorem addressesFrom_past {s : responder.Server M Z R B O S X} {n : Dns.Name} {i : Nat} (past : (recordRows MI s).length ≤ i) :
    addressesFrom MI s n i = [] := by
  simp [addressesFrom, addressRRs, List.drop_eq_nil_of_le past]

/-- A question for the TYPE A selects it alone. -/
theorem selects_address {qtype kind : U16} (isA : qtype.val = Dns.RRType.a) :
    Dns.QuestionSelectsType qtype.val kind.val ↔ kind.val = Dns.RRType.a := by
  simp only [Dns.QuestionSelectsType, isA, Dns.RRType.a, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila]
  omega

/-- One row: its RR is an address of the name or not, as `node` finds. -/
theorem addressesFrom_cell {s : responder.Server M Z R B O S X} {n : Dns.Name} {z qtype i row taken hil y}
    (cell : Cell MI s z qtype n i row taken hil y) (first : z.val = 0) (isA : qtype.val = Dns.RRType.a) :
    addressesFrom MI s n i.val = (if taken then [y] else []) ++ addressesFrom MI s n (i.val + 1) := by
  have type := (rrOf_fields cell.row_ok.rr).1
  have rr := cell.row_ok.rr
  have zone : row.zone = z ↔ row.zone.val = 0 := by rw [← first]; exact UScalar.eq_equiv _ _
  have taken_iff := cell.taken_iff
  rw [selects_address isA, zone] at taken_iff
  unfold addressesFrom addressRRs
  rw [List.drop_eq_getElem_cons hil, ← cell.is_row]
  by_cases here : row.zone.val = 0
  · by_cases address : row.kind.val = Dns.RRType.a ∧ Dns.Name.Equiv y.name n
    · simp [here, rr, type, fin16_val, address, taken_iff.mpr ⟨here, address⟩]
    · have : taken = false := by grind
      simp [here, rr, type, fin16_val, address, this]
  · have : taken = false := by grind
    simp [here, this]

/-! ## After the walk -/

/-- An address names no other host, so `additional` adds nothing to an answer of addresses. -/
theorem additional_idle {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {answer : List Dns.RR} {r}
    (built : Built MI s rp (onlyAnswer answer)) (addresses : ∀ x ∈ answer, x.type.val = Dns.RRType.a)
    (run : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) : r = .Ok () ∧ s' = s ∧ rp' = rp := by
  have length : answer.length = rp.answers.val := by obtain ⟨_, _, at_⟩ := built; exact at_.answers_len
  have none_ : ∀ {n rec target}, DnsEffect.Responder.Resolve.Addresses.At MI s rp.answers n rec (some target) → False := by
    intro n rec target cell
    cases cell with
    | some lt read view targeted =>
      obtain ⟨_, rows, at_⟩ := id built
      obtain ⟨inRows, inAnswer, flat⟩ := DnsResponderLookupSets.row_of_secs view at_.sections_ref built n.val
        (by simp only [onlyAnswer, Secs.empty, List.length_nil]; omega)
      rw [DnsResponderFinish.row_spec MI s rows at_.sections_ref n inRows, ok.injEq] at read
      subst read
      have isA := flat.type_eq
      rw [addresses _ (by simp [onlyAnswer, Secs.empty])] at isA
      cases (DnsEffect.Responder.Resolve.target_effect _ _ _ _).mp targeted <;>
        simp_all [DnsEffect.Responder.Resolve.mailKind, NS_val, DnsEffect.Responder.Store.MX_val,
          DnsEffect.Responder.Store.SRV_val, Dns.RRType.a]
  rw [DnsEffect.Responder.Resolve.additional_eq] at run
  have walk := (DnsEffect.Responder.Resolve.addresses_effect MI s rp _ _ _ r s' rp').mp run
  clear run built length
  generalize 0#usize = start at walk
  generalize rp.answers = stop at walk none_
  induction walk with
  | done => exact ⟨rfl, rfl, rfl⟩
  | noTarget _ _ _ ih => exact ih none_
  | notTaken cell | taken cell | full cell => exact (none_ cell).elim

/-! ## The walk -/

/-- Between two rows: the answer has the addresses of the rows so far, and there is room for those of the rows from `i` on. -/
structure Filling (MI : responder.Memory M Z R B O S X) (most : Nat) (zone : responder.store.Zone) (handle : Usize)
    (loads : List records.Record) (n : Dns.Name) (at_ : Usize) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (added : I32) (i : Nat) (answer : List Dns.RR) : Prop where
  held : Holds MI most zone handle loads s
  named : StagedName MI s rp at_ n
  built : Built MI s rp (onlyAnswer answer)
  addresses : ∀ x ∈ answer, x.type.val = Dns.RRType.a
  counted : added.val = answer.length
  staged : rp.staged.val ≤ 255 + 259 * answer.length
  room : (answer ++ addressesFrom MI s n i).length ≤ most

/-- The name and the data of an address have at most 259 octets. -/
theorem address_octets {s : responder.Server M Z R B O S X} {zone : responder.store.Zone} {handle : Usize} {loads : List records.Record}
    {most : Nat} (held : Holds MI most zone handle loads s) (inet : zone.class = 1#u16) {n : Dns.Name} {z qtype i row hil y}
    (cell : Cell MI s z qtype n i row true hil y) (first : z.val = 0) (isA : row.kind.val = Dns.RRType.a) :
    row.owner_len.val + row.data_len.val ≤ 259 := by
  obtain ⟨_, good⟩ := held.good
  have mem : y ∈ zoneRRs MI s 0 := (DnsResponderStore.mem_zoneRRs MI s 0 y).mpr
    ⟨i, hil, by rw [← cell.is_row, (cell.taken_iff.mp rfl).1, first], by rw [← cell.is_row]; exact cell.row_ok.rr⟩
  have rclass := (held.in_zone mem).1
  have type := (rrOf_fields cell.row_ok.rr).1
  have fits := (rowOk_rrFits cell.row_ok good.sizes.octets).1.2.2.1
  rw [type, rclass, inet, fin16_val, isA] at fits
  obtain ⟨address, isAddress⟩ := address_of_fits fits
  obtain ⟨valid, owner, -, -⟩ := cell.row_ok.owner
  have octets := cell.row_ok.flat
  have within := cell.row_ok.data
  have used := good.sizes.octets
  have := congrArg List.length octets
  rw [isAddress] at this
  simp only [Dns.slice, List.length_take, List.length_drop, Dns.flatRData, Dns.Wire.length_beBytes] at this
  have := valid.2
  rw [Dns.Wire.length_flat] at owner
  omega

/-- There is room for one more address. -/
theorem Filling.room_for {most zone handle loads n at_ added answer} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {z qtype i row hil y} (filling : Filling MI most zone handle loads n at_ s rp added i.val answer) (inet : zone.class = 1#u16)
    (cell : Cell MI s z qtype n i row true hil y) (first : z.val = 0) (isA : qtype.val = Dns.RRType.a)
    (selected : row.kind.val = Dns.RRType.a) : RoomFor MI s rp row := by
  obtain ⟨_, good⟩ := filling.held.good
  obtain ⟨sec, st, ready⟩ := good.sizes.arenas
  have octets := address_octets filling.held inet cell first selected
  have room := filling.room
  have staged := filling.staged
  have sections := filling.held.room
  rw [listOf_ok _ _ _ ready.sections_ref] at sections
  have stage := ready.stage_room
  rw [addressesFrom_cell cell first isA] at room
  simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil] at room
  have length : sec.length = most + 1 := sections
  constructor
  · intro st' view
    rw [ready.stage_ref, ok.injEq] at view; subst view
    omega
  · intro rows view
    rw [ready.sections_ref, ok.injEq] at view; subst view
    obtain ⟨_, _, at_⟩ := filling.built
    have := at_.answers_len; have := at_.authorities_len; have := at_.glue_len; have := at_.extra_len
    simp only [onlyAnswer, Secs.empty, List.length_nil] at *
    simp only [DnsEffect.Responder.Resolve.needed, DnsEffect.Responder.Resolve.optRow]
    split <;> omega

/-- `node`'s walk ends with the addresses of all rows in the answer. -/
theorem walk_answers (hlaw : DnsResponderArena.MemoryLawful MI) {most zone handle loads} {n : Dns.Name} {z at_ : Usize} {qtype : U16}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {added : I32} {i : Usize} {res} (valid : n.Valid)
    (inet : zone.class = 1#u16) (first : z.val = 0) (isA : qtype.val = Dns.RRType.a)
    (walk : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype true s rp added i res s' rp') :
    ∀ answer, Filling MI most zone handle loads n at_ s rp added i.val answer → answer ++ addressesFrom MI s n i.val ≠ [] →
      res = .Ok .Done ∧ Built MI s' rp' (onlyAnswer (answer ++ addressesFrom MI s n i.val)) ∧ SameHead rp rp' := by
  induction walk with
  | @pass s _ _ _ _ i i1 _ _ cell step _ ih =>
    intro answer filling some
    obtain ⟨_, good⟩ := filling.held.good
    obtain ⟨_, _, cell⟩ := node_cell MI hlaw good valid filling.named cell
    have same : addressesFrom MI s n i.val = addressesFrom MI s n i1.val := by
      rw [addressesFrom_cell cell first isA, step]; rfl
    rw [same] at some ⊢
    exact ih answer { filling with room := same ▸ filling.room } some
  | @put s s1 s' rp rp1 rp' added added1 i i1 row res cell put count step rest ih =>
    intro answer filling some
    obtain ⟨_, good⟩ := id filling.held.good
    obtain ⟨_, y, cell⟩ := node_cell MI hlaw good valid filling.named cell
    have selected := (selects_address isA).mp (cell.taken_iff.mp rfl).2.1
    cases put with
    | once isOld => cases isOld
    | add _ add =>
      have octets := address_octets filling.held inet cell first selected
      obtain ⟨-, staged⟩ := add_fits hlaw good filling.built cell.read cell.row_ok (filling.room_for inet cell first isA selected) add
      obtain ⟨length, isLength⟩ := stageLen_of MI hlaw s
      obtain ⟨moves, -⟩ := add_moves MI hlaw s rp .Answer i .Own rp.staged.val le_rfl length isLength add
      have added := add_built MI hlaw good rp _ .Answer i .Own [] cell.lt filling.built ⟨rfl, rfl, rfl⟩ (fun _ _ h => nomatch h) add
      obtain ⟨_, y', at_⟩ := added.on_ok _ rfl
      obtain rfl : y' = y := Option.some.inj (at_.rr.symm.trans (cell.is_row ▸ cell.row_ok.rr))
      obtain ⟨rows, octets', -, -⟩ := keeps_rows MI moves.keeps
      have next : addressesFrom MI s n i.val = y' :: addressesFrom MI s1 n i1.val := by
        rw [addressesFrom_cell cell first isA, step]; simp only [addressesFrom, rows, octets']; rfl
      have all : answer ++ addressesFrom MI s n i.val = (answer ++ [y']) ++ addressesFrom MI s1 n i1.val := by rw [next]; simp
      rw [all] at some ⊢
      obtain ⟨isOk, built, head⟩ := ih (answer ++ [y']) {
        held := filling.held.frame moves.keeps.frame
        named := filling.named.moves MI hlaw moves
        built := at_.built
        addresses := fun x mem => by
          rcases List.mem_append.mp mem with mem | mem
          · exact filling.addresses x mem
          · rw [List.mem_singleton.mp mem, (rrOf_fields cell.row_ok.rr).1, fin16_val, selected]
        counted := by rw [count, filling.counted]; simp
        staged := by have := filling.staged; simp only [List.length_append, List.length_singleton]; omega
        room := all ▸ filling.room } some
      exact ⟨isOk, built, .trans ⟨added.rcode, added.aa, added.blocked⟩ head⟩
  | full cell put =>
    intro answer filling
    obtain ⟨_, good⟩ := id filling.held.good
    obtain ⟨_, _, cell⟩ := node_cell MI hlaw good valid filling.named cell
    have selected := (selects_address isA).mp (cell.taken_iff.mp rfl).2.1
    cases put with
    | addFull _ add =>
      obtain ⟨⟨_, isOk⟩, _⟩ := add_fits hlaw good filling.built cell.read cell.row_ok
        (filling.room_for inet cell first isA selected) add
      cases isOk
    | once isOld => cases isOld
  | @nodata s _ _ _ i _ past =>
    intro answer filling some
    obtain ⟨_, good⟩ := filling.held.good
    have empty := filling.counted
    rw [addressesFrom_past (by rw [recordRows_length MI (good.toW MI none)]; exact past), List.append_nil] at some
    exact absurd (List.eq_nil_of_length_eq_zero (by simpa using empty.symm)) some
  | @answered s _ _ _ _ i _ past _ addl =>
    intro answer filling _
    obtain ⟨_, good⟩ := filling.held.good
    obtain ⟨rfl, rfl, rfl⟩ := additional_idle filling.built filling.addresses addl
    rw [addressesFrom_past (by rw [recordRows_length MI (good.toW MI none)]; exact past), List.append_nil]
    exact ⟨rfl, filling.built, .refl _⟩

end DnsLoaded
