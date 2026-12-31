import DnsEngine.Lemmas.Responder.Lookup.Misc.Ttl
import DnsEngine.Lemmas.Responder.Lookup.Full.Name

/-! # The records of a wildcard fail to go in only when too many are due

`wildcard` answers for the name `m` with the RRs of the wildcard `star`, each with `m` as its owner. The stage holds the wildcard's name beside the
name `m` then, which takes up to 255 octets. The first record makes up for them, because the owner's name is on the stage already. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupExact DnsResponderLookupNegative
  DnsResponderLookupSets
open DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most extra : Nat} {demand : Demand}
  {L : Secs} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}

/-- What the wildcard's name and the data of the rows before `i` take of the stage. An `alias` is a CNAME, whose data is a name. -/
noncomputable def starExtra (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize) («alias» : Bool) (i : Nat)
    (added : Int) : Nat :=
  (if added = 0 then 255 else 0) + if «alias» then 0 else spent MI s z i

theorem starExtra_mono {z : Usize} {«alias» : Bool} {i i' : Nat} {added : Int} (le : i ≤ i') :
    starExtra MI s z «alias» i added ≤ starExtra MI s z «alias» i' added := by
  unfold starExtra
  split <;> split <;> simp [spent_mono le]

theorem starExtra_le (good : StoreGood MI config s) (z : Usize) («alias» : Bool) (i : Nat) (added : Int) :
    starExtra MI s z «alias» i added ≤ (if added = 0 then 255 else 0) + (octetsOf MI s).length := by
  unfold starExtra
  exact Nat.add_le_add_left (by split; exacts [Nat.zero_le _, spent_le good z i]) _

/-- What stays the same while `wildcard` goes through the rows: the name `m` and the wildcard's name `star` on the stage, the zone, and the
records that are due. `alias` says that the wildcard has a CNAME for this QTYPE. -/
structure StarAt (MI : responder.Memory M Z R B O S X) (demand : Demand) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (z at_ len star : Usize) (m source : Dns.Name) (wants : Nat → Prop) (qtype : U16) («alias» : Bool) (old : Dns.RR → Prop) : Prop where
  named : NameIs MI s rp at_ len m
  starNamed : StagedName MI s rp star source
  isZone : z.val < s.zones_len.val
  olds : ∀ x, old x → ∀ y ∈ zoneRRs MI s z.val, ¬ Dns.SameRR x { y with «name» := m }
  isAlias : ∀ y ∈ zoneRRs MI s z.val, AtName source wants y → y.type.val = Dns.RRType.cname →
    qtype ≠ responder.store.CNAME → qtype ≠ responder.resolve.ANY → «alias» = true
  onlyAlias : «alias» = true → ∀ y ∈ zoneRRs MI s z.val, AtName source wants y → y.type.val = Dns.RRType.cname
  owed : OwedAt MI demand s z.val (AtName source wants) (fun y => { y with «name» := m })

theorem StarAt.moves (law : DnsResponderArena.MemoryLawful MI) {z at_ len star : Usize} {m source : Dns.Name} {wants : Nat → Prop} {qtype : U16}
    {«alias» : Bool} {old : Dns.RR → Prop} (at_star : StarAt MI demand s rp z at_ len star m source wants qtype «alias» old)
    (moves : Moves MI rp.staged.val s rp s' rp') : StarAt MI demand s' rp' z at_ len star m source wants qtype «alias» old := by
  obtain ⟨rows, octets, -, zones⟩ := keeps_rows MI moves.keeps
  have same : zoneRRs MI s' z.val = zoneRRs MI s z.val := by unfold zoneRRs; rw [rows, octets]
  exact ⟨at_star.named.moves moves law, at_star.starNamed.moves MI law moves, zones ▸ at_star.isZone, same ▸ at_star.olds, same ▸ at_star.isAlias,
    same ▸ at_star.onlyAlias, at_star.owed.keeps moves.keeps⟩

/-- One more record of the wildcard goes in the answer. -/
theorem star_row_full (law : DnsResponderArena.MemoryLawful MI) {z at_ len star : Usize} {m source : Dns.Name} {wants : Nat → Prop} {qtype : U16}
    {«alias» : Bool} {old : Dns.RR → Prop} {i : Usize} {added : I32} {row : responder.RecordRow} {inUse : i.val < (recordRows MI s).length}
    {y : Dns.RR} (saying : Saying MI config most demand .Answer L s rp (starExtra MI s z «alias» i.val added.val))
    (at_star : StarAt MI demand s rp z at_ len star m source wants qtype «alias» old)
    (scan : Scan MI s z (AtName source wants) (fun y => { y with «name» := m }) old L.an i.val added)
    (cell : Cell MI s z wants source i row true inUse y)
    {r : core.result.Result Usize responder.resolve.Full} (add : responder.resolve.Server.add MI s rp .Answer i (.Staged at_ len) = ok (r, s', rp')) :
    Comes most demand (fun _ => Moves MI rp.staged.val s rp s' rp' ∧
      Saying MI config most demand .Answer (L.add .Answer { y with «name» := m }) s' rp'
        (starExtra MI s' z «alias» (i.val + 1) (added.val + 1))) r := by
  obtain ⟨holds, isTaken⟩ := (cell_takes cell).mp rfl
  have good := saying.good
  obtain rfl := cell.is_row
  have := scan.count
  have := spent_row inUse (cell.taken_iff.mp rfl).1
  have := spent_le good z (i.val + 1)
  have short (is : «alias» = true) := cname_short cell.row_ok good.sizes.octets (by
    rw [UScalar.eq_equiv, CNAME_val, ← fin16_val, ← (rrOf_fields cell.row_ok.rr).1]
    exact at_star.onlyAlias is y holds.held isTaken)
  have new := scan.new good (fun _ _ isA isB same => ⟨DnsResponderLookupMisc.srs_copy same.1 (eqv_trans isA.1 (eqv_symm isB.1)), same.2⟩)
    holds isTaken
    (at_star.olds · · y holds.held)
  rcases saying.add law le_rfl (owner := .Staged at_ len) (m := m) (extra' := starExtra MI s z «alias» (i.val + 1) (added.val + 1)) cell.read
    cell.row_ok
    cell.lt (fun a l is => by obtain ⟨rfl, rfl⟩ := responder.resolve.Owner.Staged.inj is; exact at_star.named)
    (.answer (at_star.owed.rows y holds.held isTaken) new)
    (by simp only [ownerLen, starExtra]; split_ifs <;> grind) (by simp only [starExtra]; split_ifs <;> grind) add with ⟨moves, saying⟩ | ⟨due, many⟩
  · refine .on ⟨moves, ?_⟩
    rw [starExtra, spent_keeps moves.keeps z _]
    exact saying
  · exact .full due many

theorem star_walk_full (law : DnsResponderArena.MemoryLawful MI) {z at_ len star : Usize} {qtype wanted : U16} {cname «alias» : Bool}
    {m source : Dns.Name} (valid : source.Valid) {old : Dns.RR → Prop} {next : Option (Usize × Usize)} {i : Usize} {added : I32}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (walk : Wildcard.Walk MI z at_ len star qtype wanted cname s rp next added i r s' rp')
    (saying : Saying MI config most demand .Answer L s rp (starExtra MI s z «alias» i.val added.val))
    (at_star : StarAt MI demand s rp z at_ len star m source (StarWants wanted cname) qtype «alias» old)
    (scan : Scan MI s z (AtName source (StarWants wanted cname)) (fun y => { y with «name» := m }) old L.an i.val added)
    (follows : next ≠ none → «alias» = true ∧ added.val ≠ 0) :
    Comes most demand (After MI config most demand s' rp') r := by
  induction walk generalizing L with
  | pass cell step _ ih =>
    obtain ⟨inUse, y, cell⟩ := star_cell MI law saying.good valid at_star.starNamed cell
    refine ih (saying.mono (starExtra_mono (by omega))) at_star (scan.pass step fun y' row isTaken => ?_) follows
    obtain rfl := Option.some.inj (cell.row_ok.rr.symm.trans (cell.is_row ▸ row.2.2))
    exact nomatch (cell_takes cell).mpr ⟨row, isTaken⟩
  | added cell add count step _ ih =>
    obtain ⟨inUse, y, cell⟩ := star_cell MI law saying.good valid at_star.starNamed cell
    obtain ⟨holds, isTaken⟩ := (cell_takes cell).mp rfl
    cases star_row_full law saying at_star scan cell add with
    | on one =>
      obtain ⟨moves, saying⟩ := one
      refine ih (step ▸ count ▸ saying) (at_star.moves law moves) ((scan.take step count holds isTaken (by simp [Secs.add])).keeps moves.keeps)
        fun follow => ?_
      have := scan.count
      refine ⟨?_, by omega⟩
      unfold nextOf at follow
      split_ifs at follow with isAlias
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at isAlias
        refine at_star.isAlias y holds.held isTaken ?_ isAlias.1.2 isAlias.2
        rw [(rrOf_fields cell.row_ok.rr).1, fin16_val, isAlias.1.1, CNAME_val]; rfl
      · exact (follows follow).1
  | full cell add =>
    obtain ⟨inUse, y, cell⟩ := star_cell MI law saying.good valid at_star.starNamed cell
    cases star_row_full law saying at_star scan cell add with
    | full due many => exact .full due many
  | follow past =>
    obtain ⟨isAlias, some_⟩ := follows nofun
    exact .on ⟨L, by simpa [starExtra, isAlias, some_] using saying⟩
  | nodata past run =>
    refine .done (negative_full law saying (starExtra_le saying.good ..) at_star.isZone (at_star.owed.soa (scan.nothing saying.good past)) run)
  | answered _ some_ run =>
    refine .done (additional_full law saying ((starExtra_le saying.good ..).trans_eq ?_) at_star.owed.addresses run)
    simpa using fun none_ => some_ (IScalar.eq_of_val_eq none_)

end DnsResponderFull
