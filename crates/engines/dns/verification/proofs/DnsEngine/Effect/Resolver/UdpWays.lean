import DnsEngine.Effect.Resolver.Changes
import DnsEngine.Effect.Resolver.Ports
import DnsEngine.Top.Resolver.Choice
import DnsEngine.Top.Resolver.RoundTrip

/-! # The ways a lookup acts -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {row : lookup.LookupRow}

/-- `act`: a lookup that no server is left for fails, and its row is free. Another one goes
on over TCP or over UDP. -/
theorem act_ways (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (at_ : t.lookups.val[slot.val]? = some row)
    (apart : (endpoints (t.serversOf r.settings slot row)).Nodup) {out : Option Output}
    (run : resolver.Resolver.act mem r slot = ok (out, r')) :
    ((∀ k s, ¬ Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s) ∧
      out = some (.Failed row.handle .NoServers) ∧
      ∃ t', Changes mem r r' t t' slot row { row with state := .Free } ∧
        t'.servers = t.servers ∧ t'.attempts = t.attempts) ∨
    (∃ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s) ∧
    ∃ servers over, resolver.Resolver.servers_of mem r slot = ok servers ∧
      lookup.round_over servers row.tcp r.settings.sends_per_server = ok over ∧
      (if row.tcp then resolver.Resolver.act_tcp mem r slot over
        else resolver.Resolver.act_udp mem r slot over) = ok (out, r') := by
  simp only [resolver.Resolver.act, tables.lookups, bind_ok, (slice_index_iff _ _ _).2 at_] at run
  obtain ⟨servers, gives, run⟩ := bind_ok_inv run
  have is_ := servers_of_val tables at_ gives
  obtain ⟨over, first, -, round, firsts, -, first_, -⟩ :=
    next_rfc row servers r.settings.sends_per_server r.now (is_ ▸ apart)
  simp only [round, firsts, bind_ok] at run
  cases first with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
    obtain rfl := Option.some.inj
      (at_.symm.trans (row_put lawful.lookups tables.lookups takes place).1)
    cases ok_inj run
    exact .inl ⟨is_ ▸ first_, rfl, _, changes_row lawful tables takes place rfl, rfl, rfl⟩
  | some k =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte] at run
    exact .inr ⟨⟨k, is_ ▸ first_⟩, servers, over, gives, round, run⟩

/-- A lookup that goes on has a query in flight from this port. -/
def PortTaken (t : Tables) (set : resolver.Settings) (port : U16) : Prop :=
  ∃ slot row a host server, t.Going slot row ∧ a ∈ t.attemptsOf set slot row ∧
    a.route = .Udp host server ∧ host.port = port

/-- A query can go from this port. -/
def PortFits (t : Tables) (set : resolver.Settings) (port : U16) : Prop :=
  Dns.QueryPortRange (DnsQueryWire.u16Fin port) ∧ port ∉ t.ports.val ∧ ¬ PortTaken t set port

/-- What `act_udp` does for the lookup `row` at `slot`: it waits on, has no draw, drops a draw
that does not fit, or sends a query. -/
inductive UdpWay (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P)
    (t : Tables) (slot : Usize) (row : lookup.LookupRow) :
    Option Output → resolver.Resolver M L S T C R D P → Prop
  | waits {r' : resolver.Resolver M L S T C R D P} {t' : Tables} (next : U64)
      (later : r.now.val < next.val)
      (none_ : ∀ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s →
        r.now.val < s.next.val)
      (changes : Changes mem r r' t t' slot row { row with next })
      (servers : t'.servers = t.servers) (attempts : t'.attempts = t.attempts) :
      UdpWay mem r t slot row none r'
  | noDraw (k : Usize) (s : lookup.ServerRow)
      (chosen : Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s)
      (due : s.next.val ≤ r.now.val) (none_ : r.draw = none) : UdpWay mem r t slot row none r
  | drops (k : Usize) (s : lookup.ServerRow) (draw : Draw)
      (chosen : Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s)
      (due : s.next.val ≤ r.now.val) (holds : r.draw = some draw)
      (unfit : ¬ PortFits t r.settings draw.port) :
      UdpWay mem r t slot row none { r with draw := none }
  | sends {r' : resolver.Resolver M L S T C R D P} {out : Output} (k : Usize)
      (s : lookup.ServerRow) (draw : Draw) (mean : Option U64) (wait : U64)
      (chosen : Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s)
      (due : s.next.val ≤ r.now.val) (holds : r.draw = some draw)
      (fits : PortFits t r.settings draw.port)
      (means : round_trips.mean t.roundTrips s.local s.remote = ok mean)
      (waits : let expected := (mean.getD r.settings.first_round_trip_ms).val
        wait.val = 300000 ∧ 300000 < (3 * expected + 1) / 2 ∨
          Dns.Resolver.TimeoutOk r.settings.retry_least_ms.val expected wait.val)
      (sent : resolver.Resolver.send mem r slot k (.Udp ⟨s.local, draw.port⟩ s.remote) draw wait =
        ok (out, r')) : UdpWay mem r t slot row (some out) r'

/-- The wait `act_udp` gives a query. -/
private theorem wait_ok {expected plus half sum wait least : U64} (one : expected + 1#u64 = ok plus)
    (two : plus / 2#u64 = ok half) (add : expected + half = ok sum)
    (run : (if sum < least then ok least
      else if sum > resolver.RETRY_MOST_MS then ok resolver.RETRY_MOST_MS else ok sum) = ok wait) :
    wait.val = 300000 ∧ 300000 < (3 * expected.val + 1) / 2 ∨
      Dns.Resolver.TimeoutOk least.val expected.val wait.val := by
  have one := add_val one
  have add := add_val add
  have two : half.val = plus.val / 2 := by
    obtain ⟨z, is_, value⟩ := UScalar.div_spec plus (y := 2#u64) (by simp)
    rw [is_] at two
    cases ok_inj two
    simpa using value
  simp only [resolver.RETRY_MOST_MS] at run
  simp only [Dns.Resolver.TimeoutOk]
  simp at one
  split at run <;> rename_i less
  · cases ok_inj run; right; simp [UScalar.lt_equiv] at less; omega
  · split at run <;> rename_i more <;> cases ok_inj run <;>
      simp [UScalar.lt_equiv] at less more ⊢ <;> omega

/-- `act_udp` goes one of these ways. -/
theorem udp_ways (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (at_ : t.lookups.val[slot.val]? = some row)
    (apart : (endpoints (t.serversOf r.settings slot row)).Nodup)
    {servers : Slice lookup.ServerRow} {over : Bool}
    (gives : resolver.Resolver.servers_of mem r slot = ok servers)
    (round : lookup.round_over servers row.tcp r.settings.sends_per_server = ok over)
    (some_ : ∃ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s)
    {out : Option Output} (run : resolver.Resolver.act_udp mem r slot over = ok (out, r')) :
    UdpWay mem r t slot row out r' := by
  have is_ := servers_of_val tables at_ gives
  obtain ⟨_, _, ready, round', -, readies, -, ready_⟩ :=
    next_rfc row servers r.settings.sends_per_server r.now (is_ ▸ apart)
  obtain rfl := ok_inj (round'.symm.trans round)
  rw [is_] at ready_
  simp only [resolver.Resolver.act_udp, tables.lookups, (slice_index_iff _ _ _).2 at_, gives,
    readies, bind_ok] at run
  cases ready with
  | Err earliest =>
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
    obtain rfl := Option.some.inj
      (at_.symm.trans (row_put lawful.lookups tables.lookups takes place).1)
    cases ok_inj run
    refine .waits earliest ?_ (fun k s is_ => (ready_.1 k s is_).1)
      (changes_row lawful tables takes place rfl) rfl rfl
    rcases ready_.2 with rfl | ⟨k, s, chosen, rfl⟩
    · obtain ⟨k, s, chosen⟩ := some_
      exact (ready_.1 k s chosen).1.trans_le (Nat.le_of_lt_succ s.next.hmax)
    · exact (ready_.1 k s chosen).1
  | Ok k =>
  obtain ⟨s, chosen, due⟩ := ready_
  cases drawn : r.draw with
  | none =>
    simp only [drawn] at run
    cases ok_inj run
    exact .noDraw k s chosen due drawn
  | some draw =>
  simp only [drawn, tables.ports, bind_ok] at run
  obtain ⟨excluded, holds, run⟩ := bind_ok_inv run
  obtain ⟨taken, takes, run⟩ := bind_ok_inv run
  have fits : PortFits t r.settings draw.port ↔
      ((((draw.port != 53#u16) && decide (draw.port < 1024#u16)) || excluded) || taken) =
        false := by
    simp only [PortFits, Dns.QueryPortRange, Bool.or_eq_false_iff, and_assoc]
    refine and_congr ?_ (and_congr ?_ ?_)
    · simp [DnsQueryWire.u16Fin, UScalar.lt_equiv, or_iff_not_imp_left]
    · rw [← Bool.not_eq_true, holds_ok holds]
    · rw [← Bool.not_eq_true, port_taken_ok tables takes]
      simp only [PortTaken, exists_and_left, exists_and_right]
  split at run <;> rename_i unfit
  · cases ok_inj run
    exact .drops k s draw chosen due drawn (by rw [fits, unfit]; simp)
  · rw [show Slice.index_usize servers k = ok s from
      (slice_index_iff _ _ _).2 (is_ ▸ chosen.1)] at run
    simp only [tables.roundTrips, bind_ok] at run
    obtain ⟨mean, means, run⟩ := bind_ok_inv run
    obtain ⟨expected, expects, run⟩ := bind_ok_inv run
    obtain ⟨_, one, run⟩ := bind_ok_inv run
    obtain ⟨_, two, run⟩ := bind_ok_inv run
    obtain ⟨_, add, run⟩ := bind_ok_inv run
    obtain ⟨wait, waits, run⟩ := bind_ok_inv run
    obtain ⟨_, sends, run⟩ := bind_ok_inv run
    cases ok_inj run
    have expected_ : expected = mean.getD r.settings.first_round_trip_ms := by
      cases mean <;> cases ok_inj expects <;> rfl
    exact .sends k s draw mean wait chosen due drawn (fits.2 (Bool.eq_false_iff.2 unfit)) means
      (expected_ ▸ wait_ok one two add waits) sends

end DnsResolver
