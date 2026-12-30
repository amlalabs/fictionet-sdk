import DnsEngine.Effect.Resolver.ReplyWays
import DnsEngine.Lemmas.Resolver.Replied
import DnsEngine.Top.Resolver.Reply
import DnsEngine.Top.Resolver.RoundTrip
import DnsEngine.Top.Resolver.Wrong.Message
import DnsEngine.Top.Resolver.Wrong.Sample

/-! # Resolvers that use a reply as they may not

`UsesReply` refuses a resolver that

* goes on over UDP after a reply that was cut short (`over_udp_refuted`);
* goes on without EDNS when the lookup needs it (`without_edns_refuted`);
* keeps a server that failed (`kept_server_refuted`);
* measures the round trip from when it was opened (`from_opening_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsLoaded.Witness (table)

set_option autoImplicit false

namespace DnsResolver.Wrong

private theorem asked (mode : EdnsMode) :
    ((sample (row mode false) udp).tables.attemptsOf (sample (row mode false) udp).settings 0#usize
      (row mode false))[(0#usize).val]? = some udp := by
  rw [show (sample _ udp).settings = settings from rfl, attempts_are _ rfl]; rfl

private theorem from_ (mode : EdnsMode) :
    ((sample (row mode false) udp).tables.serversOf (sample (row mode false) udp).settings 0#usize
      (row mode false))[udp.server.val]? = some server := by
  rw [show (sample _ udp).settings = settings from rfl, servers_are _ rfl]; rfl

/-- The engine uses the reply, whatever it says. -/
private theorem replies (mode : EdnsMode) {tc : Bool} {rcode : Fin 16}
    (decodes : Dns.decodeLenient ((Dns.Encode.message (reply 30 tc rcode [])).take 512) =
      .ok (reply 30 tc rcode [])) :
    ∃ octets msg taken r', ReadFrom octets msg (reply 30 tc rcode []) ∧
      resolver.Resolver.reply sliceMemory (sample (row mode false) udp) 0#usize 0#usize msg =
        ok (taken, r') := by
  obtain ⟨octets, msg, -, read⟩ := reads decodes
  obtain ⟨⟨taken, r'⟩, run, -⟩ := ok_of_spec (reply_shape (place := 0#usize) sliceMemory_lawful
    (Sample.tables_of _) shape read going.1 (by simp [row])
    (asked mode))
  exact ⟨octets, msg, taken, r', read, run⟩

/-- Uses a reply, and then sets a part of its lookups. -/
def thenSets (change : lookup.LookupRow → lookup.LookupRow) (r : Sample) (slot place : Usize)
    (msg : message.Message) : Result (Taken × Sample) := do
  let (taken, r') ← resolver.Resolver.reply sliceMemory r slot place msg
  ok (taken, { r' with lookups := each change r'.lookups })

private theorem set_ {change : lookup.LookupRow → lookup.LookupRow} {mode : EdnsMode} {tc : Bool}
    {rcode : Fin 16} (meets : UsesReply sliceMemory (thenSets change))
    (decodes : Dns.decodeLenient ((Dns.Encode.message (reply 30 tc rcode [])).take 512) =
      .ok (reply 30 tc rcode [])) :
    ∃ taken before, (∃ again, Dns.TcReplyHandling (reply 30 tc rcode []) (replyLimit udp)
        (usedReply taken (change before)) again ∧
        ∀ limit, again = some limit → taken = .Again ∧ (change before).tcp = true ∧ limit = 65535) ∧
      ∀ needs : Bool, (needs = true ↔ mode = .Required) →
        Dns.EdnsFallbackRecommended needs (!(change before).edns) := by
  obtain ⟨octets, msg, taken, r', read, run⟩ := replies mode decodes
  obtain ⟨after, at_, cut, edns, -⟩ := meets _ { r' with lookups := each change r'.lookups } _ _
    (Sample.tables_of _) (Sample.tables_of _) octets msg _ read 0#usize 0#usize _
    going _ (asked mode) _ (from_ mode) (apart _ rfl) taken
    (by rw [thenSets, run, bind_ok]; rfl)
  simp only [Sample.tables, each, Slice.from_val, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨before, -, rfl⟩ := at_
  exact ⟨taken, before, cut, edns⟩

/-- It goes on over UDP. -/
theorem over_udp_refuted : ¬ UsesReply sliceMemory (thenSets ({ · with tcp := false })) := by
  intro meets
  obtain ⟨_, _, ⟨_, ⟨-, -, cut⟩, tcp⟩, -⟩ :=
    set_ (mode := .Optional) (tc := true) (rcode := 0) meets (by decide +kernel)
  obtain ⟨_, again, -⟩ := (cut rfl).2 (by simp [replyLimit, query, udp])
  simpa using (tcp _ again).2.1

/-- It goes on without EDNS. -/
theorem without_edns_refuted : ¬ UsesReply sliceMemory (thenSets ({ · with edns := false })) := by
  intro meets
  obtain ⟨_, _, -, edns⟩ :=
    set_ (mode := .Required) (tc := false) (rcode := 0) meets (by decide +kernel)
  simpa using edns true (by simp) rfl

/-- Uses a reply, and keeps each server. -/
def keepsServers (r : Sample) (slot place : Usize) (msg : message.Message) :
    Result (Taken × Sample) := do
  let (taken, r') ← resolver.Resolver.reply sliceMemory r slot place msg
  ok (taken, { r' with servers := each ({ · with removed := false }) r'.servers })

theorem kept_server_refuted : ¬ UsesReply sliceMemory keepsServers := by
  intro meets
  obtain ⟨octets, msg, taken, r', read, run⟩ := replies .Optional (tc := false) (rcode := 2)
    (by decide +kernel)
  have well : ¬ Refuses (row .Optional false) (reply 30 false 2 []) := by
    rintro ⟨-, bad | ⟨-, bad | bad | bad⟩⟩ <;> cases bad
  have fails : ∃ t after, Changes sliceMemory (sample (row .Optional false) udp) r'
      (sample (row .Optional false) udp).tables t 0#usize (row .Optional false) after ∧
      t.serversOf settings 0#usize (row .Optional false) = [{ server with removed := true }] := by
    cases reply_ways sliceMemory_lawful (Sample.tables_of _) read going.1 (asked _) run with
    | fault _ _ _ run =>
      obtain ⟨t, after, changes, servers, -⟩ := server_fault_ok sliceMemory_lawful
        (Sample.tables_of _) going.1 (asked _) (from_ _) run
      exact ⟨t, after, changes, servers.trans (by
        rw [show (sample _ udp).settings = settings from rfl, servers_are _ rfl]; rfl)⟩
    | noEdns _ refuses | withoutEdns _ refuses =>
      exact absurd refuses well
    | measured _ _ _ _ _ _ _ _ _ _ fine | read _ _ _ _ _ fine =>
      exact absurd fine (by decide)
    | overTcp _ _ cut | cut _ cut => cases cut
  obtain ⟨t, after, changes, failed⟩ := fails
  obtain ⟨after', at_, -, -, prune, -⟩ := meets _
    { r' with servers := each ({ · with removed := false }) r'.servers } _ _
    (Sample.tables_of _) (Sample.tables_of _) octets msg _ read 0#usize 0#usize _
    going _ (asked _) _ (from_ _) (apart _ rfl) taken
    (by rw [keepsServers, run, bind_ok]; rfl)
  obtain rfl := changes.tables.unique (Sample.tables_of r')
  obtain rfl := Option.some.inj (changes.at_.symm.trans at_)
  have gone := (prune true (iff_of_true rfl ⟨rfl, well, .inl (by decide)⟩)).1 rfl
  have kept : Tables.serversOf (Sample.tables
      { r' with servers := each ({ · with removed := false }) r'.servers }) settings 0#usize after =
      [server] := by
    have : (Sample.tables r').serversOf settings 0#usize after = [{ server with removed := true }] := by
      rw [Tables.serversOf, changes.room]; exact failed
    simp only [Tables.serversOf, Sample.tables, each, Slice.from_val, ← List.map_drop,
      ← List.map_take] at this ⊢
    rw [this]; rfl
  simp only [show (sample _ udp).settings = settings from rfl, servers_are (sample _ _) rfl, kept] at gone
  simp [endpoints, server] at gone

/-- Uses a reply, and remembers the time since it was opened as the round trip. -/
def fromOpening (r : Sample) (slot place : Usize) (msg : message.Message) :
    Result (Taken × Sample) := do
  let (taken, r') ← resolver.Resolver.reply sliceMemory r slot place msg
  let attempts ← resolver.Resolver.attempts_of sliceMemory r slot
  let query ← Slice.index_usize attempts place
  match query.route with
  | .Udp host remote =>
    let (oldest, round_trips) ←
      round_trips.remember r.round_trips r.oldest host.address remote r.now
    ok (taken, { r' with oldest, round_trips })
  | .Tcp _ => ok (taken, r')

/-- A round trip of `time` is remembered as such: there was none before. -/
private theorem remembered (time : U64) : ∃ rows,
    round_trips.remember (table .EMPTY round_trips.ROUND_TRIPS) 0#usize (address 1#u8)
      server.remote time = ok (1#usize, rows) ∧ (rows.val[0]?).map (·.mean) = some time := by
  have length : 1 < (table round_trips.RoundTrip.EMPTY round_trips.ROUND_TRIPS).val.length := by
    simp only [table, Slice.from_val, List.length_replicate]
    simp [round_trips.ROUND_TRIPS]
  obtain ⟨place, run, is_⟩ := place_ok (table .EMPTY round_trips.ROUND_TRIPS) (address 1#u8)
    server.remote
  match place, is_ with
  | some _, ⟨pair, at_, same⟩ =>
    cases List.eq_of_mem_replicate (a := round_trips.RoundTrip.EMPTY)
      (n := round_trips.ROUND_TRIPS.val) (by simpa [table] using List.mem_of_getElem? at_)
    exact absurd (congrArg (·.port) same.2)
      (by simp [round_trips.RoundTrip.EMPTY, NO_ENDPOINT, server])
  | none, _ =>
    have spec : round_trips.remember (table .EMPTY round_trips.ROUND_TRIPS) 0#usize (address 1#u8)
        server.remote time ⦃ oldest rows => oldest = 1#usize ∧
          (rows.val[0]?).map (·.mean) = some time ⦄ := by
      simp only [round_trips.remember, run, bind_ok]
      step as ⟨rows, set⟩
      step as ⟨next, one⟩
      rw [ite_eq_left (by simp [set, one]; exact length)]
      exact (WP.spec_ok _).2 ⟨UScalar.eq_of_val_eq one, by
        simp [set, List.getElem?_set_self (Nat.lt_of_succ_lt length)]⟩
    obtain ⟨⟨_, rows⟩, run, rfl, mean⟩ := ok_of_spec spec
    exact ⟨rows, run, mean⟩

theorem from_opening_refuted : ¬ UsesReply sliceMemory fromOpening := by
  intro meets
  obtain ⟨octets, msg, taken, r', read, run⟩ := replies .Optional (tc := false) (rcode := 0)
    (by decide +kernel)
  obtain ⟨rows, remember, mean⟩ := remembered 3000#u64
  have wrong : fromOpening (sample (row .Optional false) udp) 0#usize 0#usize msg =
      ok (taken, { r' with oldest := 1#usize, round_trips := rows }) := by
    obtain ⟨attempts, gives, is_⟩ := ok_of_spec (attempts_of_returns
      (Sample.tables_of (sample (row .Optional false) udp)) shape going.1)
    have remember : round_trips.remember (sample (row .Optional false) udp).round_trips
      (sample (row .Optional false) udp).oldest (address 1#u8) server.remote
      (sample (row .Optional false) udp).now = _ := remember
    simp only [fromOpening, run, bind_ok, gives, (slice_index_iff _ _ _).2 (is_ ▸ asked _),
      show udp.route = .Udp ⟨address 1#u8, 4096#u16⟩ server.remote from rfl, remember]
    rfl
  obtain ⟨_, -, -, -, -, sample_, measured, is_⟩ := meets _ _ _ _ (Sample.tables_of _)
    (Sample.tables_of _) octets msg _ read 0#usize 0#usize _ going _ (asked _)
    _ (from_ _) (apart _ rfl) taken wrong
  match sample_, is_ with
  | none, same =>
    obtain rfl : rows = table .EMPTY round_trips.ROUND_TRIPS := same
    simp only [table, Slice.from_val, List.getElem?_replicate, Option.map_eq_some_iff] at mean
    split at mean <;> simp [round_trips.RoundTrip.EMPTY] at mean
  | some time, ⟨_, _, way, remember'⟩ =>
    cases way
    obtain ⟨_, remember'', mean'⟩ := remembered time
    cases ok_inj (remember'.symm.trans remember'')
    cases Option.some.inj (mean.symm.trans mean')
    rw [show (sample _ udp).settings = settings from rfl, attempts_are (sample _ _) rfl] at measured
    simpa [udp, query, sample] using measured _ rfl

end DnsResolver.Wrong
