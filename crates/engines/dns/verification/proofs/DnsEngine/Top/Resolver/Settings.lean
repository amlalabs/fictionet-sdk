import Dns.Spec.Resolver
import CoreProofs.Lemmas.AddressSame
import DnsEngine.Effect.Lib.Search
import DnsEngine.Effect.Resolver.Build
import DnsEngine.Record.Notation
import Library

/-! # What a program can set -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- An address one host can have: not the unspecified one, and no multicast or IPv4
broadcast one (RFC 1122 3.2.1.3, RFC 4291 2.4). -/
def Unicast (a : Address) : Prop :=
  (∃ o ∈ addrOf(a), o ≠ 0) ∧ match a with
    | .V4 octets => ∀ first, octets.val[0]? = some first → first.val < 224
    | .V6 octets => ∀ first, octets.val[0]? = some first → first.val ≠ 255

private theorem octets_ne {n : Usize} (octets : Array U8 n) :
    ∃ r, core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 octets (Array.repeat n 0#u8) =
      ok r ∧ (r = true ↔ ∃ o ∈ wire(octets.val), o ≠ 0) := by
  refine ⟨!decide (octets = Array.repeat n 0#u8), ?_, ?_⟩
  · have same := AddressSame.octets_eq octets (Array.repeat n 0#u8)
    simp [core.array.equality.PartialEqArray.ne, same]
  · rw [Bool.not_eq_true', decide_eq_false_iff_not, not_iff_comm]
    have zero : ∀ b : U8, UInt8.ofBitVec b.bv = 0 ↔ b = 0#u8 := fun b =>
      ⟨fun h => UScalar.eq_of_val_eq (by simpa using congrArg UInt8.toNat h), fun h => by rw [h]; rfl⟩
    simp only [List.mem_map, ne_eq, not_exists, not_and, not_not, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, zero]
    refine ⟨fun all => Aeneas.Std.Array.ext _ _ ?_, fun is => by simp [is, Array.repeat_val]⟩
    rw [Array.repeat_val]
    exact List.eq_replicate_iff.mpr ⟨octets.property, all⟩

private theorem unicast_ok (a : Address) :
    ∃ r, builder.unicast a = ok r ∧ (r = true ↔ Unicast a) := by
  cases a with
  | V4 octets =>
    obtain ⟨r, answer, iff⟩ := octets_ne octets
    obtain ⟨first, read, is⟩ := Library.ok_of_spec (Array.index_usize_spec octets 0#usize (by simp))
    refine ⟨r && decide (first < 224#u8), by simp [builder.unicast, answer, read], ?_⟩
    simp [Unicast, iff, is]
  | V6 octets =>
    obtain ⟨r, answer, iff⟩ := octets_ne octets
    obtain ⟨first, read, is⟩ := Library.ok_of_spec (Array.index_usize_spec octets 0#usize (by simp))
    refine ⟨r && (first != 255#u8), by simp [builder.unicast, answer, read], ?_⟩
    simp [Unicast, iff, is]

private theorem shared_ok (addresses : Slice Address) :
    ∃ r, builder.shared addresses = ok r ∧ (r = none ↔ ∀ a ∈ addresses.val, Unicast a) := by
  obtain ⟨r, answer, found⟩ := search (n := Slice.len addresses)
    (fits := fun j => ∃ a, addresses.val[j]? = some a ∧ ¬ Unicast a)
    (hit := fun i => addresses.val[i.val]?) (miss := none) (loop := builder.shared_loop addresses)
    (turn := fun i below => by
      have below : i.val < addresses.val.length := by simpa using below
      obtain ⟨r, answer, iff⟩ := unicast_ok addresses.val[i.val]
      rw [builder.shared_loop.eq_def]
      cases r <;>
        simp [show i < Slice.len addresses by simpa using below, index_eq addresses i below, answer,
          List.getElem?_eq_getElem below, ← iff])
    (stop := fun i past => by
      rw [builder.shared_loop.eq_def]
      simp [show ¬ i < Slice.len addresses by simpa using past]) 0#usize
  refine ⟨r, answer, ?_⟩
  rcases found with ⟨k, _, _, ⟨a, at_, unfit⟩, _, rfl⟩ | ⟨none_, rfl⟩
  · exact iff_of_false (by simp [at_]) fun all => unfit (all a (List.mem_of_getElem? at_))
  · refine iff_of_true rfl fun a mem => ?_
    obtain ⟨j, lt, is⟩ := List.getElem_of_mem mem
    by_contra unfit
    exact none_ j (by simp) (by simpa using lt) ⟨a, by simp [lt, is], unfit⟩

/-- What a resolver's settings keep, whatever a program asks for: the work and the
tries of a lookup are limited but not zero (RFC 1035 7.1), a reply of 512 octets fits
(RFC 6891 6.2.3), the least wait over UDP is 2 to 5 seconds and the first guess of a
round trip more than 0 and at most 10 seconds (RFC 1035 4.2.1 and 7.2), the wait over TCP is
not zero, and queries go only from addresses that one host can have. -/
def SettingsOk {A : Type} (b : builder.Builder A) : Prop :=
  0 < b.limits.lookups.val ∧ 0 < b.limits.servers.val ∧ 0 < b.limits.work.val ∧
  0 < b.limits.connections.val ∧
  b.limits.lookups.val * b.limits.work.val + b.excluded_ports.val.length < 64512 ∧
  (∀ a ∈ b.addresses.val, Unicast a) ∧ 512 ≤ b.udp_reply_bytes.val ∧
  0 < b.sends_per_server.val ∧
  Dns.Resolver.MinIntervalOk .millisecond b.retry_least_ms.val ∧
  Dns.Resolver.NoHistoryRttOk .millisecond b.first_round_trip_ms.val ∧
  0 < b.tcp_wait_ms.val

private theorem span_ok {which : builder.Span} {time : U64} {bounds : U64 × U64}
    {r : core.result.Result Unit builder.BuildError} (run : builder.span which time bounds = ok r) :
    r = .Ok () ∧ bounds.1.val ≤ time.val ∧ time.val ≤ bounds.2.val ∨ ∃ e, r = .Err e := by
  obtain ⟨least, most⟩ := bounds
  unfold builder.span at run
  change (if (decide (time ≥ least) && decide (time ≤ most)) = true then _ else _) = _ at run
  split at run
  · next within => exact .inl ⟨(ok_injective run).symm, by simpa using within⟩
  · exact .inr ⟨_, (ok_injective run).symm⟩

theorem checked_ok {A : Type} (b : builder.Builder A)
    (run : builder.Builder.checked b = ok (.Ok ())) :
    SettingsOk b ∧ b.tcp_wait_ms.val ≤ 2 ^ 61 := by
  obtain ⟨shared, answer, iff⟩ := shared_ok b.addresses
  obtain ⟨queries, each, count⟩ := of_each_ok b.limits.lookups b.limits.work
  unfold builder.Builder.checked at run
  simp only [answer, each, lift, bind_ok] at run
  split at run
  · simp at run
  next some_ =>
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_eq_ok.mp run
    simp at run
  next room =>
  cases shared with
  | some a => simp at run
  | none =>
    simp only at run
    split at run
    · simp at run
    next bytes =>
    split at run
    · simp at run
    next sends =>
    obtain ⟨_, one, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨rfl, least⟩ | ⟨e, rfl⟩ := span_ok one
    swap
    · simp [Library.result_branch_err, Library.result_residual_same] at run
    obtain ⟨_, two, run⟩ := Library.bind_eq_ok.mp (by simpa [Library.result_branch_ok] using run)
    obtain ⟨rfl, first⟩ | ⟨e, rfl⟩ := span_ok two
    swap
    · simp [Library.result_branch_err, Library.result_residual_same] at run
    obtain ⟨_, most, run⟩ := Library.bind_eq_ok.mp (by simpa [Library.result_branch_ok] using run)
    obtain ⟨-, tcp⟩ | ⟨e, wrong⟩ := span_ok run
    swap
    · cases wrong
    have ports := Library.usize_sat_add_val queries (Slice.len b.excluded_ports)
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at some_
    simp only [builder.HIGH_PORTS, builder.REPLY_LEAST, builder.RETRY_LEAST, builder.FIRST_ROUND_TRIP] at room bytes least first
    refine ⟨⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, ?_, iff.mp rfl,
      by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩,
      limit_ok most ▸ tcp.2⟩
    · generalize b.limits.lookups.val * b.limits.work.val = places at count
      have room : (core.num.Usize.saturating_add queries (Slice.len b.excluded_ports)).val < 64512 := by
        scalar_tac
      have most : 64512 ≤ Usize.max := by scalar_tac
      simp only [Slice.len_val, Slice.length] at ports
      omega
    · simp only [Dns.Resolver.MinIntervalOk, TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp only [Dns.Resolver.NoHistoryRttOk, TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]
      exact ⟨by scalar_tac, by scalar_tac⟩

theorem checked_returns {A : Type} (b : builder.Builder A) :
    ∃ answer, builder.Builder.checked b = ok answer := by
  obtain ⟨shared, answer, -⟩ := shared_ok b.addresses
  obtain ⟨_, each, -⟩ := of_each_ok b.limits.lookups b.limits.work
  have span (which) (time least most : U64) :
      ∃ r, builder.span which time (least, most) = ok r := by
    by_cases within : (decide (time ≥ least) && decide (time ≤ most)) = true
    · exact ⟨_, ite_eq_left within⟩
    · exact ⟨_, ite_eq_right within⟩
  obtain ⟨least, one⟩ := span .RetryLeast b.retry_least_ms 2000#u64 5000#u64
  obtain ⟨first, two⟩ := span .FirstRoundTrip b.first_round_trip_ms 5000#u64 10000#u64
  obtain ⟨last, three⟩ := span .TcpWait b.tcp_wait_ms 1#u64 2305843009213693952#u64
  have ports : ∃ most, builder.HIGH_PORTS - 1#usize = ok most :=
    (Library.ok_of_spec (Usize.sub_spec (by simp [builder.HIGH_PORTS]))).imp fun _ => And.left
  obtain ⟨_, ports⟩ := ports
  unfold builder.Builder.checked
  cases shared <;> cases least <;> cases first <;>
    simp only [answer, each, lift, bind_ok, limit_eq, builder.RETRY_LEAST, builder.FIRST_ROUND_TRIP,
      one, two, three, ports,
      Library.result_branch_ok, Library.result_branch_err, Library.result_residual_same] <;>
    repeat' split
  all_goals exact ⟨_, rfl⟩

/-- A builder that keeps `SettingsOk` passes, with a first guess of at least 5 seconds (RFC 1035
7.2) and a wait over TCP of at most 2^61 milliseconds, the longest time that a resolver counts. -/
theorem checked_passes {A : Type} {b : builder.Builder A} (sound : SettingsOk b)
    (guess : 5000 ≤ b.first_round_trip_ms.val) (long : b.tcp_wait_ms.val ≤ 2 ^ 61) : builder.Builder.checked b = ok (.Ok ()) := by
  obtain ⟨lookups, servers, work, conns, ports, own, bytes, sends, ⟨least, most⟩, ⟨first, first'⟩,
    waits⟩ := sound
  obtain ⟨shared, run, none_⟩ := shared_ok b.addresses
  obtain rfl := none_.2 own
  obtain ⟨queries, each, product⟩ := of_each_ok b.limits.lookups b.limits.work
  have sum := Library.usize_sat_add_val queries (Slice.len b.excluded_ports)
  have most_ : 64512 ≤ Usize.max := by scalar_tac
  simp only [TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond] at least most first first'
  simp only [Slice.len_val, Slice.length] at sum
  have room : (core.num.Usize.saturating_add queries (Slice.len b.excluded_ports)).val < 64512 := by
    generalize b.limits.lookups.val * b.limits.work.val = places at product ports
    omega
  have span (which) (time least most : U64) (low : least.val ≤ time.val)
      (high : time.val ≤ most.val) : builder.span which time (least, most) = ok (.Ok ()) :=
    ite_eq_left (by simpa using ⟨low, high⟩)
  have limits : ¬ (decide (b.limits.lookups = 0#usize) || decide (b.limits.servers = 0#usize) ||
      decide (b.limits.work = 0#usize) || decide (b.limits.connections = 0#usize)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rintro is_ <;> simp [is_] at *
  unfold builder.Builder.checked
  rw [ite_eq_right limits]
  simp only [each, lift, bind_ok, run, builder.RETRY_LEAST, builder.FIRST_ROUND_TRIP, limit_eq]
  rw [ite_eq_right (by simp only [builder.HIGH_PORTS]; scalar_tac),
    ite_eq_right (by simp only [builder.REPLY_LEAST]; scalar_tac),
    ite_eq_right (by rintro is_; simp [is_] at sends),
    span _ _ _ _ (by scalar_tac) (by scalar_tac), bind_ok, Library.result_branch_ok, bind_ok]
  simp only
  rw [span _ _ _ _ (by scalar_tac) (by scalar_tac), bind_ok, Library.result_branch_ok, bind_ok]
  exact span _ _ _ _ (by scalar_tac) (by scalar_tac)

variable {A M L S T C R D P : Type} (mem : resolver.Memory M L S T C R D P)

/-- A resolver has the settings of its builder, and `SettingsOk` holds of them. -/
def Builds (build : builder.Builder A → fictionet_core.Time →
    resolver.Arenas M L S T C R D P →
    Result (core.result.Result (resolver.Resolver M L S T C R D P) builder.BuildError)) : Prop :=
  ∀ (b : builder.Builder A) (now : fictionet_core.Time)
    (arenas : resolver.Arenas M L S T C R D P) (r : resolver.Resolver M L S T C R D P),
    build b now arenas = ok (.Ok r) →
    SettingsOk b ∧ r.settings =
      { servers := b.limits.servers, work := b.limits.work, udp_reply_bytes := b.udp_reply_bytes,
        retry_least_ms := b.retry_least_ms, first_round_trip_ms := b.first_round_trip_ms,
        sends_per_server := b.sends_per_server, tcp_wait_ms := b.tcp_wait_ms }

theorem built_rfc : Builds (A := A) (builder.Builder.build_in mem) := by
  intro b now arenas r run
  obtain ⟨checked, -, new⟩ := build_in_ok run
  exact ⟨(checked_ok b checked).1, new_settings new⟩

end DnsResolver
