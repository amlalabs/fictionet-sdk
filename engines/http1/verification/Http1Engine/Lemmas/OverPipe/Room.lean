module
public import Http1Engine.Lemmas.LengthBody.Entry
public import StreamsProofs.Top.Over
@[expose] public section

/-! # The engine takes the one event `Over` steps it with

`Over::poll` steps its user only after the user's `Room` said yes, with a
source of one event, and drops the source the step hands back
(`Streams.Over.RoomLaw`). `room_law`: the HTTP/1 engine's step from below
takes that event. Its `Room` is `room_below`, which the clock step that
opens every step leaves as it was, so the step's loop pulls the event.

`one_step`: such a step is the engine's own steps (`entry_below`) with that
event taken once, by one `take_below`, and nothing else taken. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineOverPipe

open Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The source of one event `Over` steps its user with. -/
abbrev One (B : Type) := fictionet_interface_streams.over.One
  (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B))

theorem one_next_some (ev : fictionet_interface_byte_stream.Event B) :
    fictionet_interface_streams.over.One.Insts.Fictionet_codecMachineSource.next (some ev : One B) =
      ok (some ev, none) := rfl

theorem one_next_none :
    fictionet_interface_streams.over.One.Insts.Fictionet_codecMachineSource.next (none : One B) =
      ok (none, none) := rfl

theorem one_next_some' (ev : fictionet_interface_byte_stream.Event B) :
    (Streams.Over.one B).next (some ev : One B) = ok (some ev, none) := rfl

theorem one_next_none' : (Streams.Over.one B).next (none : One B) = ok (none, none) := rfl

/-- The clock step leaves the engine's `Room` as it was. -/
theorem time_room (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    rules.Http1.room_below aR aM cB hH kK cC s' = rules.Http1.room_below aR aM cB hH kK cC s := by
  unfold rules.Http1.time at h
  split at h <;> (rw [ok_eq_ok] at h; subst h; rfl)

/-- With no event left, the step's loop leaves the source empty. -/
theorem step_loop_none (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (did : Bool)
    (r : Http1 B H K C HEAD LINES PENDING USER WIRE × One B × Bool)
    (h : Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop aR aM cB hH kK cC (Streams.Over.one B)
      s (none : One B) did = ok r) : r.2.1 = none := by
  rw [Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop.eq_1] at h
  simp only [bind_eq_ok] at h
  obtain ⟨b, -, h⟩ := h
  split at h
  · rw [one_next_none] at h
    simp only [bind_ok] at h
    have h' := Result.ok_injective h
    subst h'
    rfl
  · rw [ok_eq_ok] at h
    subst h
    rfl

/-- **The `Room` law.** A step from below of an engine whose `Room` said yes,
with a source of one event, takes the event: the source comes back empty. -/
theorem room_law :
    Streams.Over.RoomLaw
      (Http1.Insts.Fictionet_codecMachineSMUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineRoomUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC) := by
  intro u now ev x u₁ rest hroom hstep
  change rules.Http1.room_below aR aM cB hH kK cC u = ok true at hroom
  change Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC (Streams.Over.one B) u now
    (some ev : One B) = ok (x, u₁, rest) at hstep
  unfold Http1.Insts.Fictionet_codecMachineSMUpEvent.step at hstep
  simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at hstep
  obtain ⟨s1, htime, s2, src2, did0, hloop, b, s3, -, did1, -, h⟩ := hstep
  have hrest : rest = src2 := by
    split at h
    · rw [ok_eq_ok] at h
      simp only [Prod.mk.injEq] at h
      exact h.2.2.symm
    · simp only [bind_eq_ok, ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨_, -, -, -, h2⟩ := h
      exact h2.symm
  subst hrest
  have hroom1 : rules.Http1.room_below aR aM cB hH kK cC s1 = ok true := by
    rw [time_room aR aM cB hH kK cC u s1 now htime]; exact hroom
  rw [Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop.eq_1] at hloop
  simp only [bind_eq_ok] at hloop
  obtain ⟨b1, hb1, hloop⟩ := hloop
  rw [hroom1, ok_eq_ok] at hb1
  subst hb1
  simp only [↓reduceIte] at hloop
  rw [one_next_some] at hloop
  simp only [bind_ok] at hloop
  simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at hloop
  obtain ⟨s4, -, -, s5, -, hloop⟩ := hloop
  exact step_loop_none aR aM cB hH kK cC s5 true _ hloop

/-- A step from below with one event that it took is the engine's own steps
(`entry_below`) in which exactly that event is taken. -/
theorem one_step (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (ev : fictionet_interface_byte_stream.Event B) (x : Option fictionet_core.Time)
    (h : Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC (Streams.Over.one B) u
      now (some ev : One B) = ok (x, u₁, (none : One B))) :
    ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
      (tm : Nat → fictionet_core.Time) (evs : Nat → fictionet_interface_byte_stream.Event B)
      (did : Nat → Bool),
      st 0 = u ∧ st L = u₁ ∧
      (∀ i < L, match kind i with
        | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (tm i) = ok (st (i + 1))
        | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
               rules.Http1.take_below aR aM cB hH kK cC (st i) (evs i) = ok (st (i + 1))
        | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
        | _ => False) ∧
      ((List.range L).filter fun i => kind i = 1).map evs = [ev] := by
  obtain ⟨L, st, kind, tm, evs, did, items, ss, -, h0, hL, -, -, hrun, hitems, hs0, hss, hend⟩ :=
    entry_below aR aM cB hH kK cC u u₁ now (One B) (Streams.Over.one B) (some ev) none x h
  refine ⟨L, st, kind, tm, evs, did, h0, hL, hrun, ?_⟩
  rw [hitems]
  -- What a source of one event hands out: that event, once.
  match items, hss, hend with
  | [], _, hend =>
    exfalso
    simp only [List.length_nil] at hend
    rcases hend with h' | h'
    · rw [hs0] at h'; cases h'
    · rw [hs0, one_next_some] at h'; simp at h'
  | [a], hss, _ =>
    have h1 := hss 0 (by simp)
    rw [hs0, one_next_some'] at h1
    simp only [ok_eq_ok, Prod.mk.injEq, Option.some.injEq] at h1
    simp [h1.1]
  | a :: b :: rest, hss, _ =>
    exfalso
    have h1 := hss 0 (by simp)
    have h2 := hss 1 (by simp)
    rw [hs0, one_next_some'] at h1
    simp only [ok_eq_ok, Prod.mk.injEq] at h1
    rw [← h1.2, one_next_none'] at h2
    simp at h2

end Http1EngineOverPipe
