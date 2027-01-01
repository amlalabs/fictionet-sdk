import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Resolver.Layout
import FictionetEngineDns

/-! # What a builder makes a resolver of -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

theorem limit_eq : LIMIT = ok 2305843009213693952#u64 := by unfold LIMIT; rfl

theorem limit_ok {limit : U64} (run : LIMIT = ok limit) : limit.val = 2 ^ 61 := by
  obtain rfl := ok_inj (limit_eq.symm.trans run)
  rfl

private theorem table_ok {which : builder.Table} {length needed : Usize}
    {r : core.result.Result Unit builder.BuildError}
    (run : builder.table which length needed = ok r) :
    r = .Ok () ∧ length = needed ∨ ∃ e, r = .Err e := by
  unfold builder.table at run
  split at run
  · exact .inl ⟨(ok_inj run).symm, by assumption⟩
  · exact .inr ⟨_, (ok_inj run).symm⟩

variable {A M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {now : fictionet_core.Time} {arenas : resolver.Arenas M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P}

theorem new_settings {set : resolver.Settings} {addresses : Slice fictionet_core.addresses.Address}
    {ports : Slice U16} (run : resolver.Resolver.new mem now set addresses ports arenas = ok r) :
    r.settings = set := by
  unfold resolver.Resolver.new at run
  iterate 11 obtain ⟨_, _, run⟩ := bind_ok_inv run
  exact ok_inj run ▸ rfl

/-- `build_in`: the limits have a layout, the settings were checked, the tables have the lengths of the
layout, and `new` makes the resolver. -/
theorem build_in_ok {b : builder.Builder A}
    (run : builder.Builder.build_in mem b now arenas = ok (.Ok r)) :
    ∃ n, LimitsFit b ∧ Sized b n ∧ builder.Builder.checked b = ok (.Ok ()) ∧
    ((∃ rows, mem.coreconvertAsRefSelf_LookupsSliceLookupRowInst.as_ref arenas.lookups = ok rows ∧
        rows.len = n.lookups) ∧
      (∃ rows, mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref arenas.servers =
          ok rows ∧ rows.len = n.servers) ∧
      (∃ rows, mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst.as_ref arenas.attempts =
          ok rows ∧ rows.len = n.attempts) ∧
      ∃ rows, mem.coreconvertAsRefSelf_RoundTripsSliceRoundTripInst.as_ref arenas.round_trips =
        ok rows ∧ rows.len = n.round_trips) ∧
    resolver.Resolver.new mem now
      { servers := b.limits.servers, work := b.limits.work, udp_reply_bytes := b.udp_reply_bytes,
        retry_least_ms := b.retry_least_ms, first_round_trip_ms := b.first_round_trip_ms,
        sends_per_server := b.sends_per_server, tcp_wait_ms := b.tcp_wait_ms }
      b.addresses b.excluded_ports arenas = ok r := by
  unfold builder.Builder.build_in at run
  obtain ⟨-, layout⟩ | ⟨-, -, _, _, layout⟩ | ⟨fits, n, layout, sized⟩ := layout_answers b
  · simp [layout, Library.result_branch_err, Library.result_residual_same] at run
  · simp [layout, Library.result_branch_err, Library.result_residual_same] at run
  simp only [layout, Library.result_branch_ok, bind_ok] at run
  obtain ⟨settings, checked, run⟩ := bind_ok_inv run
  cases settings with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok _ =>
    simp only [Library.result_branch_ok, bind_ok] at run
    iterate 7
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain ⟨_, table, run⟩ := bind_ok_inv run
      obtain ⟨rfl, _⟩ | ⟨e, rfl⟩ := table_ok table
      swap
      · simp [Library.result_branch_err, Library.result_residual_same] at run
      simp only [Library.result_branch_ok, bind_ok] at run
    obtain ⟨made, new, run⟩ := bind_ok_inv run
    obtain rfl := core.result.Result.Ok.inj (ok_inj run)
    exact ⟨n, fits, sized, checked,
      ⟨⟨_, ‹_›, ‹_›⟩, ⟨_, ‹_›, ‹_›⟩, ⟨_, ‹_›, ‹_›⟩, _, ‹_›, ‹_›⟩, new⟩

end DnsResolver
