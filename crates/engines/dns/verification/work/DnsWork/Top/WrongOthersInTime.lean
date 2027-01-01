import DnsWork.Top.StreamInTime
import DnsWork.Top.TruncatedInTime
import DnsWork.Top.WrongInTime

/-! # What `TruncatesInTime` and `ServesInTime` refuse

* A server that goes through the whole query once for each octet of it, before it sends a truncated reply.
* A server that goes through the whole stream once for each octet of it, and takes nothing.
* A server that goes through the whole stream once for each message that it takes.

Nothing but the steps is wrong with them: with one step for each call they pass. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsLoaded.WrongInTime

/-- A query, a stream or a buffer of 1,000,000,000 octets. -/
noncomputable def long : Slice U8 := Slice.from (List.replicate 1_000_000_000 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem long_length : long.length = 1_000_000_000 := by rw [Slice.length, long, Slice.from_val, List.length_replicate]

theorem long_rust : RustSlice long := by rw [RustSlice, long_length]; scalar_tac

/-- The server holds nothing, and a reply of it has one record. -/
theorem empty_given : Given server (limits 1#usize) 512 ⟨[], [], []⟩ ⟨[], [], []⟩ := .made rfl

/-- It takes `steps` steps for a truncated reply to a query of so many octets. -/
def truncated (steps : Nat → Nat) (loads : Loads) (query out : Slice U8) (_ : responder.Ask) :
    Counted.C (responder.Outcome × Loads × Slice U8) :=
  Counted.costed (ok (.Dropped, loads, out)) (steps query.length)

theorem truncated_run (steps : Nat → Nat) (loads : Loads) (query out : Slice U8) (ask : responder.Ask) :
    (truncated steps loads query out ask).run = ok ((.Dropped, loads, out), steps query.length) := by
  simp [truncated, Counted.costed, Counted.C.run]

theorem truncated_in_time : TruncatesInTime server (truncated fun _ => 1) where
  counts _ _ _ _ := Counted.Erases.of (Counted.Up.costed _ _) (Counted.Down.costed _ _)
  inTime _ _ _ _ _ _ := ⟨_, _, _, _, truncated_run .., Nat.zero_le _, by rw [answerSteps, octetSteps]; omega⟩

theorem truncated_refuted : ¬ TruncatesInTime server (truncated fun query => query * query) := by
  intro inTime
  obtain ⟨_, _, _, _, run, -, le⟩ := inTime.inTime empty_given .Never long_rust long_rust
  rw [truncated_run] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨-, rfl⟩ := run
  rw [long_length] at le
  exact absurd le (by decide +kernel)

/-- A server that says it took `taken` octets of a stream, and wrote nothing. -/
def taking (taken : Slice U8 → Usize) : Calls Loads :=
  { server with
    serve := fun loads stream out buffer _ => ok ({ consumed := taken stream, written := 0#usize, stop := .Incomplete }, loads, out, buffer) }

/-- It takes `steps` steps for a stream of so many octets. -/
def served (taken : Slice U8 → Usize) (steps : Nat → Nat) (loads : Loads) (stream out buffer : Slice U8) (_ : responder.Ask) :
    Counted.C (responder.stream.Served × Loads × Slice U8 × Slice U8) :=
  Counted.costed (ok ({ consumed := taken stream, written := 0#usize, stop := .Incomplete }, loads, out, buffer)) (steps stream.length)

theorem served_run (taken : Slice U8 → Usize) (steps : Nat → Nat) (loads : Loads) (stream out buffer : Slice U8) (ask : responder.Ask) :
    (served taken steps loads stream out buffer ask).run =
      ok (({ consumed := taken stream, written := 0#usize, stop := .Incomplete }, loads, out, buffer), steps stream.length) := by
  simp [served, Counted.costed, Counted.C.run]

theorem served_in_time {taken : Slice U8 → Usize} (inStream : ∀ stream, (taken stream).val ≤ stream.length) :
    ServesInTime (taking taken) (served taken fun _ => 1) where
  counts _ _ _ _ _ := Counted.Erases.of (Counted.Up.costed _ _) (Counted.Down.costed _ _)
  inTime _ _ _ _ _ _ _ _ := ⟨_, _, _, _, _, served_run .., inStream _, by rw [serveSteps]; omega⟩

/-- A server that takes more steps than are allowed for the long stream is refused. -/
theorem served_refuted {taken : Slice U8 → Usize} {steps : Nat → Nat}
    (late : serveSteps (limits 1#usize) ⟨[], [], []⟩ long.length (taken long).val < steps long.length) :
    ¬ ServesInTime (taking taken) (served taken steps) := by
  intro inTime
  have given : Given (taking taken) (limits 1#usize) 512 ⟨[], [], []⟩ ⟨[], [], []⟩ := .made rfl
  obtain ⟨_, _, _, _, _, run, -, le⟩ := inTime.inTime given .Never long_rust long_rust long_rust
  rw [served_run] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨⟨rfl, -⟩, rfl⟩ := run
  exact absurd le (Nat.not_le.mpr late)

theorem each_octet_refuted : ¬ ServesInTime (taking fun _ => 0#usize) (served (fun _ => 0#usize) fun stream => stream * stream) :=
  served_refuted (by rw [long_length]; decide +kernel)

/-- Each message has a whole header, and takes 14 octets of the stream. -/
theorem each_message_refuted : ¬ ServesInTime (taking Slice.len) (served Slice.len fun stream => stream / 14 * stream) :=
  served_refuted (by rw [Slice.len_val, long_length]; decide +kernel)

end DnsLoaded.WrongInTime
