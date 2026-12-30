import DnsEngine.Top.Loaded.Loads
import DnsEngine.Top.Loaded.Example

/-! # What `ReturnsFromEveryLoad` refuses

Each server below refuses what it is given, which returns (`refusing_returns`), but one of its three calls never returns, or stops with a
panic. For `add_record` it is enough that this happens for one record, whose data is a name that points to itself. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongLoads

open Example

/-- `add_zone` ends as `zone`, `block` as `block`, and `add_record` as `record` says of the record. -/
def server (zone block : Result Unit) (record : records.Record → Result Unit) : Calls Unit where
  New _ _ _ := True
  addZone _ _ := do
    zone
    ok (.Err .Data, ())
  addRecord _ _ given := do
    record given
    ok (.Err .Data, ())
  block _ _ := do
    block
    ok (.Err .Blocked, ())
  answer _ _ _ out _ := ok (.Dropped, (), out)
  answerTruncated _ _ out _ := ok (.Dropped, (), out)
  serve _ _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, (), out, buffer)

theorem refusing_returns : ReturnsFromEveryLoad (server (ok ()) (ok ()) fun _ => ok ()) where
  zone _ _ _ := by simp [server]
  record _ _ _ _ := by simp [server]
  block _ _ _ := by simp [server]

private theorem made {zone block : Result Unit} {record : records.Record → Result Unit} : Reached (server zone block record) () :=
  .made (limits := room) (udp := 0) trivial

/-- The octets of an NS record's data that are a pointer to the first of them. -/
def loop : records.Data := .Other 2#u16 (octets [0xC0, 0])

open Classical in
/-- The call ends as `ends` for a record with this data, and returns for all others. -/
noncomputable def forLoop (ends : Result Unit) (record : records.Record) : Result Unit :=
  if record.data = loop then ends else ok ()

theorem zone_refuted {ends : Result Unit} (never : ends ≠ ok ()) : ¬ ReturnsFromEveryLoad (server ends (ok ()) fun _ => ok ()) := by
  intro returns
  obtain ⟨_, call⟩ := returns.zone made (zone := zone) origin_ok
  exact never (Library.bind_eq_ok.mp call).choose_spec.1

theorem record_refuted {ends : Result Unit} (never : ends ≠ ok ()) : ¬ ReturnsFromEveryLoad (server (ok ()) (ok ()) (forLoop ends)) := by
  intro returns
  obtain ⟨_, call⟩ := returns.record made 0#usize (record := { host 60#u32 1#u8 with data := loop }) origin_ok
  simp only [server, forLoop, ↓reduceIte] at call
  exact never (Library.bind_eq_ok.mp call).choose_spec.1

theorem block_refuted {ends : Result Unit} (never : ends ≠ ok ()) : ¬ ReturnsFromEveryLoad (server (ok ()) ends fun _ => ok ()) := by
  intro returns
  obtain ⟨_, call⟩ := returns.block made origin_ok
  exact never (Library.bind_eq_ok.mp call).choose_spec.1

theorem endless_zone_refuted : ¬ ReturnsFromEveryLoad (server div (ok ()) fun _ => ok ()) := zone_refuted (by simp)

theorem panic_in_zone_refuted : ¬ ReturnsFromEveryLoad (server (fail .panic) (ok ()) fun _ => ok ()) := zone_refuted (by simp)

theorem endless_record_refuted : ¬ ReturnsFromEveryLoad (server (ok ()) (ok ()) (forLoop div)) := record_refuted (by simp)

theorem panic_in_record_refuted : ¬ ReturnsFromEveryLoad (server (ok ()) (ok ()) (forLoop (fail .panic))) := record_refuted (by simp)

theorem endless_block_refuted : ¬ ReturnsFromEveryLoad (server (ok ()) div fun _ => ok ()) := block_refuted (by simp)

theorem panic_in_block_refuted : ¬ ReturnsFromEveryLoad (server (ok ()) (fail .panic) fun _ => ok ()) := block_refuted (by simp)

end DnsLoaded.WrongLoads
