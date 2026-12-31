import DnsEngine.Lemmas.Responder.Lookup.All.Allowed
import DnsEngine.Lemmas.Responder.Lookup.Full.Tells
import DnsEngine.Lemmas.Responder.Writes.Cause
import DnsEngine.Top.Loaded.OutOfRoom
import DnsEngine.Top.Loaded.Silence
import DnsEngine.Top.Loaded.Tables

/-! # An owed reply has more records than a lookup that fails has room for

A lookup that fails has put in its reply, or was about to put there, more than `most` records that `full` has too (`ByZones.many`). For ANY over
UDP `full` may have one RRset of the name alone. The lookup has tried the TYPE of that RRset too, and failed (`TooMany.each`). -/

open Aeneas Aeneas.Std fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderFull DnsResponderWrites DnsResponderEchoed

set_option autoImplicit false

namespace DnsLoaded

section Zones

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question} {n m : Dns.Name} {minimalAny : Bool} {most : Nat}
  {any : responder.write.AnyAnswer} {said : List Dns.RR} {use : Dns.RR → Prop}

theorem HasRows.congr (has : HasRows p q full qn any n) (same : Dns.Name.Equiv n m) : HasRows p q full qn any m := fun z speaks x said owner chosen =>
  has z (SpeaksFor.congr speaks same.symm) x (InAnswer.congr said same.symm) (owner.trans same.symm) fun kind asksAny one ⟨y, said, owner, type⟩ =>
    chosen kind asksAny one ⟨y, InAnswer.congr said same, owner.trans same, type⟩

theorem HasTried.congr (has : HasTried any p.zones q qn n) (same : Dns.Name.Equiv n m) : HasTried any p.zones q qn m :=
  fun kind asksAny one z speaks =>
    let ⟨x, said, owner, type⟩ := has kind asksAny one z (SpeaksFor.congr speaks same.symm)
    ⟨x, InAnswer.congr said same, owner.trans same, type⟩

/-- A lookup that tries no TYPE of its own has nothing to find. -/
theorem hasTried_first (on : responder.Transport) : HasTried (anyOf on) p.zones q qn n := by
  cases on <;> exact fun _ _ one => nomatch one

theorem ByZones.many (by_ : ByZones p q full qn minimalAny) (formed : Formed p.zones) (addresses : Dns.AdditionalAddresses use full)
    (rows : minimalAny = true → qn.qtype.val = Dns.RRType.any → HasRows p q full qn any qn.qname) (tried : HasTried any p.zones q qn qn.qname)
    (stops : Stops most p.zones q qn use any said n) :
    most < (recordsOf full).length := by
  -- a query for ANY follows no alias
  have here {m} (reaches : Reaches p.zones q qn m) (asksAny : qn.qtype.val = Dns.RRType.any) : Dns.Name.Equiv qn.qname m := by
    obtain ⟨_, way, same⟩ := reaches
    rcases way.cases_head with rfl | ⟨_, ⟨_, _, _, is, _⟩, _⟩
    · exact same
    · exact absurd asksAny is.notAny
  have asks {m} (reaches : Reaches p.zones q qn m) : Asks (demandOf full) p.zones use q qn any m :=
    by_.asks (by_.reaches reaches) formed (fun minimal asksAny => (rows minimal asksAny).congr (here reaches asksAny)) addresses
      fun kind asksAny => HasTried.congr tried (here reaches asksAny) kind asksAny
  obtain ⟨_, due, many⟩ := stops.many (demandOf full) trivial nofun
    (fun x mem => let ⟨_, z, reaches, speaks, asked⟩ := stops.asked x mem; (asks reaches).answer z speaks x asked) (asks stops.reaches)
  exact many.trans_le due.count

end Zones

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
  {on : responder.Transport} {q : Dns.Message} {qn : Dns.Question} {most udp : Nat} {loads : Loads}

theorem Tables.zone_of (tables : Tables MI udp loads s) {loaded : responder.ZoneId × responder.store.Zone} (mem : loaded ∈ loads.zones) :
    ∃ z ∈ (dataOf MI s).zones, z.1.origin = nameOf loaded.2.origin ∧ z.2.1 = fin16 loaded.2.class := by
  obtain ⟨z, isZone, same⟩ := List.mem_map.mp (tables.zones ▸ List.mem_map_of_mem mem)
  exact ⟨z, isZone, Prod.mk.inj same⟩

/-- The server refuses only what it does not give. -/
theorem Tables.not_given (tables : Tables MI udp loads s) (refuses : Refuses (dataOf MI s).zones qn) : NotGiven loads qn := by
  cases refuses with
  | transfer type => exact .transfer type.symm
  | noData rclass =>
    refine .outside fun _ mem same _ => rclass ?_
    obtain ⟨_, isZone, -, isClass⟩ := tables.zone_of mem
    obtain ⟨_, good, -⟩ := tables.good
    obtain ⟨p, inUse, rfl⟩ := DnsResponderLookupExact.mem_zones MI s isZone
    rw [← same, ← isClass]
    simpa [zoneOf, fin16_val] using (good.zoneRowsOk p inUse).cls
  | outside none =>
    refine .outside fun _ mem same below => ?_
    obtain ⟨z, isZone, origin, isClass⟩ := tables.zone_of mem
    exact none z isZone (isClass.trans same) (origin ▸ below)

/-- The server refuses all that it does not give. -/
theorem Tables.refuses (tables : Tables MI udp loads s) (notGiven : NotGiven loads qn) : Refuses (dataOf MI s).zones qn := by
  cases notGiven with
  | transfer type => exact .transfer type.symm
  | everyClass rclass => exact .noData fun data => data.ne_any rclass
  | outside none =>
    refine .outside fun z isZone rclass below => ?_
    obtain ⟨loaded, mem, same⟩ := List.mem_map.mp (tables.zones ▸ List.mem_map_of_mem (f := fun z : HeldZone => (z.1.origin, z.2.1)) isZone)
    obtain ⟨origin, isClass⟩ := Prod.mk.inj same
    exact none loaded mem (isClass.trans rclass) (origin ▸ below)

/-- A query whose lookup fails asks for what the server gives, and for more than there is room for. -/
theorem Tables.out_of_room (tables : Tables MI udp loads s) (seats : Seats MI s most) (standard : q.header.opcode.val = Dns.Opcode.query)
    (version : ∀ opt, q.opt? = some opt → opt.version.val = 0) (one : q.question = [qn]) (valid : qn.qname.Valid)
    (noLoop : ¬ Loops (dataOf MI s).zones q qn) (tooMany : TooMany MI s on q qn) :
    OutOfRoom loads (authority (dataOf MI s) udp) most (transportOf on) q := by
  obtain ⟨_, good, -⟩ := tables.good
  have kept : WellKept (authority (dataOf MI s) udp).zones := wellKept_of good
  have formed : Formed (authority (dataOf MI s) udp).zones := formed_of good
  obtain ⟨said, n, stops⟩ := tooMany.stops seats
  have isQuestion : qn ∈ q.question := by simp [one]
  refine ⟨standard, fun qn' mem => ?_, stops.leads kept formed one (hasTried_first on), ?_, fun full owed => ?_⟩
  · obtain rfl := List.mem_singleton.mp (one ▸ mem)
    exact fun notGiven => tooMany.gives seats kept (tables.refuses notGiven)
  · obtain ⟨full, all⟩ := exists_all (p := authority (dataOf MI s) udp) kept formed isQuestion valid.2
    exact ⟨full, all.full_ok (stocked_of good) one valid.2 tooMany.rclass.ne_any (fun is => tooMany.notTransfer (.inr is)) noLoop rfl
      (by simp [authority, standard]) _, all.tells kept isQuestion, all.answers⟩
  · have by_ := owed.byZones kept standard one version
    have addresses := (DnsResponderSpec.responderFullOk_iff.mp owed.rules).addresses.1
    by_cases single : on = .Udp ∧ qn.qtype.val = Dns.RRType.any
    · obtain ⟨rfl, asksAny⟩ := single
      rcases by_.one_rrset (.question _ (eqv_refl _)) asksAny with rows | ⟨z, isZone, y, mem, chosen⟩
      · exact by_.many formed addresses (fun _ _ => rows _) (hasTried_first _) stops
      · obtain ⟨row, isRow, -, kind⟩ := row_of good isZone mem
        obtain ⟨_, _, stops⟩ := tooMany.each seats rfl asksAny row isRow
        exact by_.many formed addresses (fun _ _ => (chosen row.kind kind).1) (chosen row.kind kind).2 stops
    · refine by_.many formed addresses (fun minimal asksAny => (single ⟨?_, asksAny⟩).elim) (hasTried_first on) stops
      cases on with
      | Udp => rfl
      | Tcp => cases minimal

end DnsLoaded
