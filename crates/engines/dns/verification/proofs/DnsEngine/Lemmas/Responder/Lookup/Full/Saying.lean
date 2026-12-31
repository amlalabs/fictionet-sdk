import DnsEngine.Lemmas.Responder.Lookup.Full.Due
import DnsEngine.Lemmas.Responder.Lookup.Full.Push
import DnsEngine.Lemmas.Responder.Lookup.Exact.Node

/-! # The next record that is demanded fits, or there are too many

`Saying` is what holds while a lookup puts together its reply: the records so far are all demanded (`Due`), and they took no more
of the stage than they may. A record takes at most 510 octets of the stage for its two names. What it takes for longer data is counted in `extra`,
which never passes the size of the store (`spent_le`).

`Saying.add` is the one step. When the next record is demanded as well, `add` puts it in the reply, or it fails, and then more records are demanded
than the `most` that a reply may hold. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupNegative

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- The arenas have room for `most` records: the stage for two names of each, and for the store's octets twice. -/
structure RoomFor (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (most : Nat) : Prop where
  seats : Seats MI s most
  stage : ∃ size, StageLen MI s size ∧ 510 * most + 271 + 2 * (octetsOf MI s).length ≤ size

theorem RoomFor.keeps (law : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X} {most k : Nat}
    (room : RoomFor MI s most) (keeps : Keeps MI k s s') : RoomFor MI s' most := by
  obtain ⟨size, stage, large⟩ := room.stage
  exact ⟨room.seats.keeps keeps, size, keeps.stageLen stage law, (DnsResponderLookupExact.keeps_rows MI keeps).2.1 ▸ large⟩

/-- The reply so far has the records `L`, and each of them is due. The next one goes to `part` or a later section. -/
structure Saying (MI : responder.Memory M Z R B O S X) (config : responder.Config) (most : Nat) (demand : Demand)
    (part : responder.resolve.Part) (L : Secs) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (extra : Nat) : Prop where
  good : StoreGood MI config s
  room : RoomFor MI s most
  built : Built MI s rp L
  isOpen : L.Open part
  due : Due demand L
  few : L.all.length ≤ most
  staged : rp.staged.val ≤ 255 + 510 * L.all.length + extra

/-- The octets that an owner's name takes. -/
theorem owner_short {o : Dns.Bytes} {limit : Nat} {zones : List responder.ZoneRow} {row : responder.RecordRow} {y : Dns.RR}
    (rowOk : RowOk o limit zones row y) : row.owner_len.val ≤ 255 := by
  rw [rowOk.owner.2.1, Dns.Wire.length_flat]
  exact rowOk.owner.1.2

/-- The octets that a name takes as a record's data. -/
theorem target_short {o : Dns.Bytes} {limit : Nat} {zones : List responder.ZoneRow} {row : responder.RecordRow} {y : Dns.RR}
    (rowOk : RowOk o limit zones row y) (inside : limit ≤ o.length) {target : Dns.Name} (valid : target.Valid)
    (is : Dns.flatRData y.rdata = target.flat) : row.data_len.val ≤ 255 := by
  have flat := congrArg List.length rowOk.flat
  have := rowOk.data
  simp only [is, Dns.slice, List.length_take, List.length_drop, Dns.Wire.length_flat] at flat
  have := valid.2
  omega

/-- The data of a CNAME is a name. -/
theorem cname_short {o : Dns.Bytes} {limit : Nat} {zones : List responder.ZoneRow} {row : responder.RecordRow} {y : Dns.RR}
    (rowOk : RowOk o limit zones row y) (inside : limit ≤ o.length) (kind : row.kind = responder.store.CNAME) : row.data_len.val ≤ 255 := by
  obtain ⟨target, is, valid, -⟩ := cname_target rowOk inside kind
  exact target_short rowOk inside valid (by rw [is]; rfl)

theorem count_eq {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} (built : Built MI s rp L) :
    L.all.length = recordCount rp := by
  obtain ⟨_, _, at_⟩ := built
  simp only [Secs.all, recordCount, List.length_append, at_.answers_len, at_.authorities_len, at_.glue_len, at_.extra_len]

theorem all_add_length (L : Secs) (part : responder.resolve.Part) (x : Dns.RR) : (L.add part x).all.length = L.all.length + 1 := by
  cases part <;> simp [Secs.all, Secs.add] <;> omega

variable {config : responder.Config} {most extra : Nat} {demand : Demand} {part : responder.resolve.Part} {L : Secs}
  {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}

theorem Saying.mono (saying : Saying MI config most demand part L s rp extra) {extra' : Nat} (le : extra ≤ extra') :
    Saying MI config most demand part L s rp extra' :=
  { saying with staged := saying.staged.trans (Nat.add_le_add_left le _) }

/-- A reply with no records after its answer is known by its answer. -/
theorem open_unique {L L' : Secs} (isOpen : L.Open .Answer) (isOpen' : L'.Open .Answer) (an : L'.an = L.an) : L' = L := by
  obtain ⟨_, _, _⟩ := isOpen
  obtain ⟨_, _, _⟩ := isOpen'
  cases L; cases L'; simp_all

/-- The stage has room yet for the OPT record. -/
def Ends (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) : Prop :=
  ∃ size, StageLen MI s size ∧ rp.staged.val + 16 ≤ size

theorem Saying.ends (saying : Saying MI config most demand part L s rp extra) (within : extra ≤ 2 * (octetsOf MI s).length) : Ends MI s rp := by
  obtain ⟨size, stage, large⟩ := saying.room.stage
  have := saying.staged
  have := saying.few
  exact ⟨size, stage, by omega⟩

/-- What a step of the lookup comes to: it goes on with `next`, or it fails when more records are demanded than a reply may hold, or
when the name has no record of the TYPE that it tries. -/
inductive Comes {α : Type} (most : Nat) (demand : Demand) (next : α → Prop) : core.result.Result α responder.resolve.Full → Prop
  | on {a : α} (holds : next a) : Comes most demand next (.Ok a)
  | full {L : Secs} (due : Due demand L) (many : demand.tried → most < L.all.length) : Comes most demand next (.Err ())

theorem Saying.add (law : DnsResponderArena.MemoryLawful MI) {before : responder.resolve.Part}
    (saying : Saying MI config most demand before L s rp extra)
    (order : rank before ≤ rank part) {i : Usize} {owner : responder.resolve.Owner} {m : Dns.Name} {y : Dns.RR} {row : responder.RecordRow}
    {extra' : Nat} (read : responder.store.Server.record MI s i = ok row)
    (rowOk : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) (lt : i.val < s.records_len.val)
    (named : ∀ a l, owner = .Staged a l → NameIs MI s rp a l m) (fresh : Fresh demand L { y with «name» := ownerName owner y.name m } part)
    (cost : ownerLen owner row + row.data_len.val + extra ≤ 510 + extra') (within : extra' ≤ 2 * (octetsOf MI s).length)
    {r : core.result.Result Usize responder.resolve.Full} (run : responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp')) :
    Comes most demand (fun _ => Moves MI rp.staged.val s rp s' rp' ∧
      Saying MI config most demand part (L.add part { y with «name» := ownerName owner y.name m }) s' rp' extra') r := by
  have isOpen := open_mono saying.isOpen order
  have due := saying.due.add isOpen fresh
  have count := count_eq saying.built
  obtain ⟨size, stage, large⟩ := saying.room.stage
  cases r with
  | Err =>
    refine .full due fun _ => ?_
    rw [all_add_length, count]
    by_contra few
    obtain ⟨octets, view, same⟩ := octets_ok MI law s
    have length : octets.length = (octetsOf MI s).length := by rw [same, wireOf_length]
    have inside := saying.good.sizes.octets
    have ownerIn := rowOk.owner.2.2.1
    have dataIn := rowOk.data
    have := saying.staged
    have := add_full law saying.room.seats stage read ⟨octets, view, by omega⟩ ⟨octets, view, by omega⟩ (by omega) run
    omega
  | Ok d =>
    have moves := (add_moves MI law s rp part i owner rp.staged.val le_rfl size stage run).1
    obtain ⟨hil, y', added⟩ := (add_built MI law saying.good rp L part i owner m lt saying.built isOpen named run).on_ok d rfl
    obtain ⟨_, y2, read', rowOk'⟩ := row_view MI law (saying.good.toW MI none) i lt
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
    obtain rfl := Option.some.inj (added.rr.symm.trans rowOk.rr)
    refine .on ⟨moves, (keeps_good MI moves.keeps saying.good).1, saying.room.keeps law moves.keeps, added.built, open_add _ isOpen, due, ?_, ?_⟩
    · rw [all_add_length, count]
      exact (add_ok law saying.room.seats stage read run).2
    · have := saying.staged
      have := (add_ok law saying.room.seats stage read run).1
      rw [all_add_length]
      omega

/-- What a name leaves: the walk goes on from an answer that took no more of the stage than its names, or the reply has all of its records. -/
def After (MI : responder.Memory M Z R B O S X) (config : responder.Config) (most : Nat) (demand : Demand) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : responder.resolve.Step → Prop
  | .Next _ _ => ∃ L, Saying MI config most demand .Answer L s rp 0
  | _ => Ends MI s rp

theorem Saying.after {step : responder.resolve.Step} (saying : Saying MI config most demand .Answer L s rp 0) :
    After MI config most demand s rp step := by
  cases step with
  | Next => exact ⟨L, saying⟩
  | _ => exact saying.ends (Nat.zero_le _)

theorem Comes.done {r : core.result.Result Unit responder.resolve.Full} (comes : Comes most demand (fun _ => Ends MI s rp) r) :
    Comes most demand (After MI config most demand s rp) (DnsEffect.Responder.Resolve.doneOr r) := by
  cases comes with
  | on ends => exact .on ends
  | full due many => exact .full due many

end DnsResponderFull
