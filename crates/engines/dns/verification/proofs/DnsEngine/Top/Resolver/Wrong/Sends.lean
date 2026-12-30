import DnsEngine.Lemmas.Resolver.Acts
import DnsEngine.Top.Resolver.SendUdp
import DnsEngine.Top.Resolver.Wrong.Sample

/-! # Resolvers that send as they may not

`SendsOnlyWhatItMay` refuses a resolver that

* sends from a port that is not in the range for queries (`any_port_refuted`);
* sends from a port that the program excluded (`excluded_port_refuted`);
* asks again at once, without a wait for the reply (`no_wait_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsLoaded.Witness (table)

set_option autoImplicit false

namespace DnsResolver.Wrong

/-- The resolver of `Sample.lean`, about to ask its server again with a draw of this port. -/
def due (port : U16) : Sample :=
  { sample (row .Optional false) udp with draw := some (draw 31#u16 port) }

/-- From port 2000 the engine sends. -/
private theorem sends : ∃ handle route id question opt r',
    resolver.Resolver.act sliceMemory (due 2000#u16) 0#usize =
      ok (some (.Query handle route id question opt), r') := by
  have going := going (mode := .Optional) (tcp := false) (qtype := 1#u16) (flight := udp)
  have servers := servers_are (mode := .Optional) (tcp := false) (qtype := 1#u16) (due 2000#u16) rfl
  have attempts := attempts_are (mode := .Optional) (tcp := false) (qtype := 1#u16) (flight := udp)
    (due 2000#u16) rfl
  have asks : Next (row .Optional false) [server] 2#u32 0#usize server := by
    simp [Next, server, askable, row, endpoints, Dns.Resolver.NextAddressRecommended]
  obtain ⟨⟨out, r'⟩, run, -⟩ := ok_of_spec (act_shape sliceMemory_lawful (due 2000#u16).tables_of
    (shape.of_same rfl) going.1 (by simp [row]))
  have said := udp_rfc sliceMemory sliceMemory_lawful _ r' _ _ (due 2000#u16).tables_of
    (Sample.tables_of r') 0#usize _ going rfl (apart _ rfl) out run
  simp only [show (due _).settings = settings from rfl, servers] at said
  match out, said with
  | some (.Query ..), _ => exact ⟨_, _, _, _, _, _, run⟩
  | some (.Failed ..), said => exact absurd asks (said.2.2 _ _)
  | none, .inl late => exact absurd (late _ _ asks) (by simp [server])
  | none, .inr ⟨_, .inr ⟨_, rfl, unfit, _⟩⟩ =>
    refine (unfit ⟨.inr (by simp [draw, DnsQueryWire.u16Fin]), ?_, ?_⟩).elim
    · simp only [Dns.PortExclusionsUnavailable, Sample.tables, due, sample, table, draw,
        Slice.from_val, List.map_replicate, List.mem_replicate, DnsQueryWire.u16Fin]
      simp
    · rintro ⟨slot, row', a, host, _, there, member, way, same⟩
      obtain ⟨rfl, rfl⟩ := row_is there.1
      rw [attempts, List.mem_singleton] at member
      cases member ▸ way
      simp [draw] at same

/-- Sends from the port of its draw, whatever that is, when `lets` is true of it. -/
def lax (lets : Sample → U16 → Bool) (r : Sample) (slot : Usize) :
    Result (Option Output × Sample) :=
  match r.draw with
  | none => resolver.Resolver.act sliceMemory r slot
  | some draw =>
    if lets r draw.port then do
      let (out, r') ← resolver.Resolver.act sliceMemory
        { r with draw := some { draw with port := 2000#u16 } } slot
      match out with
      | some (.Query handle (.Udp host remote) id question opt) =>
        ok (some (.Query handle (.Udp { host with port := draw.port } remote) id question opt), r')
      | _ => ok (out, r')
    else resolver.Resolver.act sliceMemory r slot

/-- Asks again at once: it has no wait for the reply. -/
def noWait (r : Sample) (slot : Usize) : Result (Option Output × Sample) := do
  let (out, r') ← resolver.Resolver.act sliceMemory r slot
  ok (out, { r' with lookups := each ({ · with next := r.now }) r'.lookups })

/-- It sends from such a port, so the port has to fit. -/
private theorem port_fits {lets : Sample → U16 → Bool} {port : U16}
    (meets : SendsOnlyWhatItMay sliceMemory (lax lets)) (let_ : lets (due port) port = true) :
    Dns.QueryPortRange (DnsQueryWire.u16Fin port) ∧
      Dns.PortExclusionsUnavailable [DnsQueryWire.u16Fin 5000#u16]
        (· ≠ DnsQueryWire.u16Fin port) := by
  obtain ⟨_, _, _, _, _, r', run⟩ : ∃ handle route id question opt r',
      lax lets (due port) 0#usize = ok (some (.Query handle route id question opt), r') := by
    obtain ⟨handle, route, id, question, opt, r', run⟩ := sends
    have run : resolver.Resolver.act sliceMemory
      { due port with draw := some { draw 31#u16 port with port := 2000#u16 } } 0#usize = _ := run
    simp only [lax, show (due port).draw = some (draw 31#u16 port) from rfl,
      show (draw 31#u16 port).port = port from rfl, let_, ↓reduceIte, run, bind_ok]
    cases route <;> exact ⟨_, _, _, _, _, _, rfl⟩
  obtain ⟨_, -, -, -, -, -, holds, -, fits, -⟩ := meets (due port) r' _ _ (Sample.tables_of _)
    (Sample.tables_of r') 0#usize _ going rfl (apart _ rfl) _ run
  cases holds
  exact ⟨fits.1, fits.2.1⟩

/-- It does not look whether the port is in the range. -/
theorem any_port_refuted : ¬ SendsOnlyWhatItMay sliceMemory (lax fun _ port => port < 1024#u16) :=
  fun meets => by
    simpa [Dns.QueryPortRange, DnsQueryWire.u16Fin] using
      (port_fits (port := 80#u16) meets (by simp)).1

/-- It does not look whether the port is excluded. -/
theorem excluded_port_refuted :
    ¬ SendsOnlyWhatItMay sliceMemory (lax fun r port => r.ports.val.contains port) := fun meets =>
  (port_fits (port := 5000#u16) meets (by simp [due, sample, table])).2 _ (by simp) rfl

theorem no_wait_refuted : ¬ SendsOnlyWhatItMay sliceMemory noWait := by
  intro meets
  obtain ⟨handle, route, id, question, opt, r', run⟩ := sends
  have asked : noWait (due 2000#u16) 0#usize = ok (some (.Query handle route id question opt),
      { r' with lookups := each ({ · with next := 3000#u64 }) r'.lookups }) := by
    rw [noWait, run, bind_ok]; rfl
  obtain ⟨_, _, _, after, _, wait, -, -, -, -, -, -, -, -, -, -, -, -, -, at_, next, waits⟩ :=
    meets (due 2000#u16) _ _ _ (Sample.tables_of _) (Sample.tables_of _) 0#usize _
      going rfl (apart _ rfl) _ asked
  simp only [Sample.tables, each, Slice.from_val, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨_, -, rfl⟩ := at_
  change 3000 = 3000 + wait at next
  obtain rfl : wait = 0 := by omega
  simp [Dns.Resolver.TimeoutOk, due, sample, settings] at waits

end DnsResolver.Wrong
