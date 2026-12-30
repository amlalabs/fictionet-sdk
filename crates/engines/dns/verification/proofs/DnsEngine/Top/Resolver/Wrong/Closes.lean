import DnsEngine.Lemmas.Resolver.Gives
import DnsEngine.Top.Resolver.Idle
import DnsEngine.Top.Resolver.Wrong.Sample

/-! # A resolver that closes a connection in use

`ClosesIdle` refuses a resolver that does not see that a lookup uses a connection
(`in_use_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsLoaded.Witness (table)

set_option autoImplicit false

namespace DnsResolver.Wrong

/-- Closes connections as if every lookup went over UDP. -/
def closesUsed (r : Sample) : Result (Option Output × Sample) := do
  let (out, r') ← resolver.Resolver.next_close sliceMemory
    { r with lookups := each ({ · with tcp := false }) r.lookups }
  ok (out, { r' with lookups := r.lookups })

/-- With no lookup over TCP, the engine closes the connection. -/
private theorem closes {flight : lookup.Attempt} (shape : Shape
    (sample (row .Optional false) flight) (sample (row .Optional false) flight).tables) :
    ∃ r', resolver.Resolver.next_close sliceMemory
      (sample (row .Optional false) flight) = ok (some (.Close 1#u64), r') := by
  have returns : resolver.Resolver.next_close sliceMemory (sample (row .Optional false) flight)
      ⦃ _ => True ⦄ := WP.spec_bind (next_close_loop_shape sliceMemory_lawful (Sample.tables_of _)
    shape 0#usize) fun _ _ => (WP.spec_ok _).2 trivial
  obtain ⟨⟨out, r'⟩, run, -⟩ := ok_of_spec returns
  have right := close_rfc sliceMemory _ _ _ (Sample.tables_of _) _ run
  rw [connections_are] at right
  match out, right with
  | some (.Close key), ⟨_, member, link⟩ =>
    cases List.mem_singleton.1 member
    obtain ⟨⟨⟩⟩ | ⟨⟨⟩, -⟩ := link
    exact ⟨r', run⟩
  | none, open_ =>
    obtain ⟨slot, row', ⟨going, tcp, -⟩ | ⟨_, going, tcp, -⟩⟩ :=
      (open_ _ (List.mem_singleton_self _)).2 1#u64 rfl <;>
    cases (going_is going).2 ▸ tcp

theorem in_use_refuted : ¬ ClosesIdle sliceMemory closesUsed := by
  intro meets
  obtain ⟨r', run⟩ := closes (flight := query 30#u16 (.Tcp 1#u64)) shape
  have wrong : closesUsed (sample (row .Optional true) (query 30#u16 (.Tcp 1#u64))) =
      ok (some (.Close 1#u64), { r' with lookups := table (row .Optional true) 1#usize }) := by
    let used : Sample := sample (row .Optional true) (query 30#u16 (.Tcp 1#u64))
    have run : resolver.Resolver.next_close sliceMemory
        { used with lookups := each ({ · with tcp := false }) used.lookups } =
        ok (some (.Close 1#u64), r') := by
      rw [← run]; simp only [used, sample, each_table]; rfl
    rw [closesUsed, run, bind_ok]; rfl
  obtain ⟨conn, member, link⟩ := meets _ _ _ (Sample.tables_of _) _ wrong
  rw [connections_are] at member
  cases List.mem_singleton.1 member
  obtain ⟨⟨⟩⟩ | ⟨-, idle⟩ := link
  obtain ⟨name_, cased, named⟩ := cased (qtype := 1#u16)
  have := (idle [] [_] (by simp) fun q member => ⟨0#usize, _, query 30#u16 (.Tcp 1#u64),
    ⟨going, rfl, by
      rw [show (sample _ (query _ _)).settings = settings from rfl, attempts_are _ rfl]; simp, rfl⟩,
    _, [[97]], ⟨name_, cased, rfl⟩, named, List.mem_singleton.1 member⟩).2
  cases this

end DnsResolver.Wrong
