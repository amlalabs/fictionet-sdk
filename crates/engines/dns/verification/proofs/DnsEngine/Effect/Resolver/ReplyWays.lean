import DnsEngine.Effect.Resolver.Fault
import DnsEngine.Lemmas.Resolver.Header

/-! # The ways that `reply` goes -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}

/-- `remember` keeps the size of the table. -/
theorem remember_length {rows rows' : Slice round_trips.RoundTrip} {oldest oldest' : Usize}
    {host : fictionet_core.addresses.Address}
    {remote : fictionet_core.addresses.Endpoint} {time : U64}
    (run : round_trips.remember rows oldest host remote time = ok (oldest', rows')) :
    rows'.val.length = rows.val.length := by
  obtain ⟨place, -, run⟩ := bind_ok_inv run
  cases place with
  | none =>
    obtain ⟨_, writes, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    dsimp only at run
    split at run <;> cases ok_inj run <;> simp [(slice_update_ok writes).2]
  | some i =>
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨_, place, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    cases ok_inj run
    simp [(slice_index_mut_ok place).2]

/-- What `reply` does with what the answer section says (`Message::found`). -/
def use (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P)
    (slot place : Usize) : message.Found → Result (Taken × resolver.Resolver M L S T C R D P)
  | .Data «name» => do
    let (rows, back) ← mem.coreconvertAsMutSelf_LookupsSliceLookupRowInst.as_mut r.lookups
    let (row, puts) ← Slice.index_mut_usize rows slot
    ok (.Answer row.handle «name», { r with lookups := back (puts { row with state := .Free }) })
  | .NameError => resolver.Resolver.end mem r slot .NameError
  | .NoData => resolver.Resolver.end mem r slot .NoData
  | .Loop => resolver.Resolver.end mem r slot .AliasLoop
  | .LeadsTo «name» => resolver.Resolver.follow mem r slot «name»
  | .Bizarre => resolver.Resolver.server_fault mem r slot place

/-- The reply `m` says that its server does not take the EDNS of the lookup `row`, or leaves
out the EDNS that the lookup needs (RFC 6891 6.1.3 and 6.2.2). -/
def Refuses (row : lookup.LookupRow) (m : Dns.Message) : Prop :=
  row.edns = true ∧ (m.rcode = Dns.Rcode.badVers ∨ m.opt? = none ∧
    (m.rcode = Dns.Rcode.formErr ∨ m.rcode = Dns.Rcode.notImp ∨ row.mode = .Required))

/-- What `reply` calls for the reply `m`, read as `msg`, to the query `a` of the lookup `row`,
and when: `out` is the result of that call. -/
inductive ReplyWay (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P)
    (t : Tables) (slot place : Usize) (row : lookup.LookupRow) (a : lookup.Attempt)
    (m : Dns.Message) (msg : message.Message) (out : Taken × resolver.Resolver M L S T C R D P) :
    Prop
  | overTcp (host remote : fictionet_core.addresses.Endpoint) (cut : m.header.tc = true)
      (route : a.route = .Udp host remote)
      (run : resolver.Resolver.again_over_tcp mem r slot a.server = ok out)
  | cut (key : U64) (cut : m.header.tc = true) (route : a.route = .Tcp key)
      (run : resolver.Resolver.end mem r slot .Truncated = ok out)
  | noEdns (whole : m.header.tc = false) (refuses : Refuses row m) (needs : row.mode = .Required)
      (run : resolver.Resolver.end mem r slot .EdnsUnavailable = ok out)
  | withoutEdns (whole : m.header.tc = false) (refuses : Refuses row m)
      (needs : row.mode ≠ .Required)
      (run : resolver.Resolver.again_without_edns mem r slot a.server = ok out)
  | fault (whole : m.header.tc = false) (well : ¬ Refuses row m)
      (bad : m.rcode ≠ Dns.Rcode.noError ∧ m.rcode ≠ Dns.Rcode.nxDomain)
      (run : resolver.Resolver.server_fault mem r slot place = ok out)
  | measured (host remote : fictionet_core.addresses.Endpoint) (time : U64) (oldest : Usize)
      (trips : R) (rows : Slice round_trips.RoundTrip) (found : message.Found)
      (route : a.route = .Udp host remote) (whole : m.header.tc = false) (well : ¬ Refuses row m)
      (fine : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain)
      (finds : message.Message.found msg row.question = ok found)
      (minus : r.now.val = time.val + a.sent.val)
      (remembers : round_trips.remember t.roundTrips r.oldest host.address remote time =
        ok (oldest, rows))
      (tables : TablesOf mem { r with oldest, round_trips := trips } { t with roundTrips := rows })
      (run : use mem { r with oldest, round_trips := trips } slot place found = ok out)
  | read (key : U64) (found : message.Found) (route : a.route = .Tcp key)
      (whole : m.header.tc = false) (well : ¬ Refuses row m)
      (fine : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain)
      (finds : message.Message.found msg row.question = ok found)
      (run : use mem r slot place found = ok out)

theorem reply_ways (lawful : MemoryLawful mem) {r : resolver.Resolver M L S T C R D P} {t : Tables}
    (tables : TablesOf mem r t) {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) {slot place : Usize} {row : lookup.LookupRow}
    (here : t.lookups.val[slot.val]? = some row) {a : lookup.Attempt}
    (asked : (t.attemptsOf r.settings slot row)[place.val]? = some a)
    {out : Taken × resolver.Resolver M L S T C R D P}
    (run : resolver.Resolver.reply mem r slot place msg = ok out) :
    ReplyWay mem r t slot place row a m msg out := by
  simp only [resolver.Resolver.reply, tables.lookups, bind_ok,
    (slice_index_iff _ _ _).2 here] at run
  obtain ⟨required, requires, run⟩ := bind_ok_inv run
  obtain ⟨attempts, gives, run⟩ := bind_ok_inv run
  obtain ⟨a', reads, run⟩ := bind_ok_inv run
  obtain rfl : a = a' := Option.some.inj (asked.symm.trans
    (attempts_of_val tables here gives ▸ (slice_index_iff _ _ _).1 reads))
  obtain ⟨code, codes, code_⟩ := full_rcode_ok read
  have required_ : required = true ↔ row.mode = .Required := by
    cases mode : row.mode <;> rw [mode] at requires <;> cases ok_inj requires <;> simp
  simp only [truncated_ok read, codes, has_opt_ok read, bind_ok] at run
  by_cases short : m.header.tc = true
  · simp only [short, ↓reduceIte] at run
    cases route : a.route with
    | Udp host remote =>
      simp only [route, Route.is_udp, bind_ok, ↓reduceIte] at run
      exact .overTcp host remote short route run
    | Tcp key =>
      simp only [route, Route.is_udp, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      exact .cut key short route run
  have whole := Bool.eq_false_iff.2 short
  simp only [whole, Bool.false_eq_true, ↓reduceIte] at run
  have refuses : (row.edns && (decide (code = 16#u16) || (decide ¬m.opt?.isSome = true) &&
      ((decide (code = 1#u16) || decide (code = 4#u16)) || required)) = true) ↔ Refuses row m := by
    simp [Refuses, ← code_, ← required_, Dns.Rcode.badVers, Dns.Rcode.formErr, Dns.Rcode.notImp,
      or_assoc, UScalar.eq_equiv]
  split at run <;> rename_i refused
  · split at run <;> rename_i needs
    · exact .noEdns whole (refuses.1 refused) (required_.1 needs) run
    · exact .withoutEdns whole (refuses.1 refused) (mt required_.2 needs) run
  have well := mt refuses.2 refused
  split at run <;> rename_i failed
  · exact .fault whole well (by
      simpa [← code_, Dns.Rcode.noError, Dns.Rcode.nxDomain] using failed) run
  have fine : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain := by
    simpa [← code_, Dns.Rcode.noError, Dns.Rcode.nxDomain, UScalar.eq_equiv,
      or_iff_not_imp_left] using failed
  cases route : a.route with
  | Udp host remote =>
    simp only [route] at run
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨time, minus, run⟩ := bind_ok_inv run
    obtain ⟨⟨oldest, rows⟩, remembers, run⟩ := bind_ok_inv run
    obtain ⟨found, finds, run⟩ := bind_ok_inv run
    obtain ⟨rfl, stored⟩ := viewed lawful.roundTrips tables.roundTrips takes
    exact .measured host remote time oldest (back rows) rows found route whole well fine finds
      (sub_val minus) remembers
      { tables with roundTrips := stored _ (remember_length remembers) }
      (by cases found <;> exact run)
  | Tcp key =>
    simp only [route] at run
    obtain ⟨found, finds, run⟩ := bind_ok_inv run
    exact .read key found route whole well fine finds (by cases found <;> exact run)

/-- The servers after `again_without_edns`: what `f` reads of one is as before, when it reads
neither its round nor its wait. -/
theorem fresh_same {α : Type} {f : lookup.ServerRow → α} {servers : List lookup.ServerRow}
    {k : Nat} {s : lookup.ServerRow} {next : U64} (at_ : servers[k]? = some s)
    (same : ∀ s next, f { s with tried := false, next } = f s) :
    ((servers.map fresh).set k { fresh s with next }).map f = servers.map f := by
  have (s : lookup.ServerRow) : f (fresh s) = f s := same s s.next
  refine List.ext_getElem? fun j => ?_
  rcases eq_or_ne k j with rfl | other
  · obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.1 at_
    simpa [inside, value, fresh] using same s next
  · simp [List.getElem?_set_ne other, Function.comp_def, this]

end DnsResolver
