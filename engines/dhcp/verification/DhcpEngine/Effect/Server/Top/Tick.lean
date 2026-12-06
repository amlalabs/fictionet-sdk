import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `Server::tick`, the one place proofs read it

`tick elapsed_ms`: refused, changing nothing, when the clock would pass
`LIMIT`; else the clock moves on by `elapsed_ms`, the held offers whose hold
has ended go (`drop_offers`) and so do the declined addresses whose
probation is over (`drop_declined`).

Form: branching (two outcomes). `TickRun` has one constructor per outcome
and `tick_effect` is the iff; `tick_late` and `tick_moves` build a run,
`TickRun.now_val` and `TickRun.seconds_val` read the clock off one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerSound

set_option autoImplicit false

namespace DhcpEffect.Server

variable {M B O D J : Type}

/-- A run of `tick`, one constructor per outcome. -/
inductive TickRun (inst : server.Memory M B O D J) (s : server.Server M B O D J) (ms : U64) :
    Bool → server.Server M B O D J → Prop
  /-- The clock would pass `LIMIT`: refused, nothing changes. -/
  | late {left : U64} (room : 4611686018427387904#u64 - s.now_ms = ok left) (past : ms > left) :
      TickRun inst s ms false s
  /-- The clock moves to `now`; the offers and the declined rows are compacted
  at `now` and at `now` in seconds. -/
  | moves {left now : U64} {offs offs' : Slice server.Offer} {back : Slice server.Offer → O}
      {kept : Usize} {decl decl' : Slice server.Declined} {back1 : Slice server.Declined → D}
      {secs : U64} {keptDeclined : Usize}
      (room : 4611686018427387904#u64 - s.now_ms = ok left) (within : ¬ ms > left)
      (clock : s.now_ms + ms = ok now)
      (offers : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
        s.arenas.offers = ok (offs, back))
      (dropOffers : server.table.drop_offers offs s.offers_len now = ok (kept, offs'))
      (declined : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst
        s.arenas.declined = ok (decl, back1))
      (seconds : now / 1000#u64 = ok secs)
      (dropDeclined : server.table.drop_declined decl s.declined_len secs
        s.config.decline_probation_s = ok (keptDeclined, decl')) :
      TickRun inst s ms true { s with
        now_ms := now
        offers_len := kept
        declined_len := keptDeclined
        arenas := { s.arenas with offers := back offs', declined := back1 decl' } }

theorem tick_to_run (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (ms : U64) (b : Bool) (s' : server.Server M B O D J)
    (h : server.Server.tick inst s ms = ok (b, s')) : TickRun inst s ms b s' := by
  unfold server.Server.tick at h
  rw [DhcpEngineClient.limit_eq, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  split_ifs at h with hgt
  · have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .late hi1 hgt
  · obtain ⟨now, hz, h⟩ := bind_ok_inv h
    obtain ⟨⟨offs, back⟩, hof, h⟩ := bind_ok_inv h
    obtain ⟨⟨k2, offs'⟩, hdo, h⟩ := bind_ok_inv h
    obtain ⟨⟨decl, back1⟩, hde, h⟩ := bind_ok_inv h
    obtain ⟨y, hy, h⟩ := bind_ok_inv h
    obtain ⟨⟨k4, decl'⟩, hdd, h⟩ := bind_ok_inv h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .moves hi1 hgt hz hof hdo hde hy hdd

theorem tick_of_run (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (ms : U64) (b : Bool) (s' : server.Server M B O D J) (hr : TickRun inst s ms b s') :
    server.Server.tick inst s ms = ok (b, s') := by
  unfold server.Server.tick
  rw [DhcpEngineClient.limit_eq, bind_ok]
  cases hr with
  | late hi1 hgt =>
    rw [hi1, bind_ok]
    simp only [hgt, ↓reduceIte]
  | moves hi1 hle hz hom hdo hdm hy hdd =>
    rw [hi1, bind_ok]
    simp only [hle, ↓reduceIte]
    rw [hz, bind_ok, hom, DhcpServerDraft.bind_ok₂, hdo, DhcpServerDraft.bind_ok₂, hdm,
      DhcpServerDraft.bind_ok₂, hy, bind_ok, hdd, DhcpServerDraft.bind_ok₂]

/-- The effect lemma of `Server::tick`. -/
theorem tick_effect (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (ms : U64) (b : Bool) (s' : server.Server M B O D J) :
    server.Server.tick inst s ms = ok (b, s') ↔ TickRun inst s ms b s' :=
  ⟨tick_to_run inst s ms b s', tick_of_run inst s ms b s'⟩

/-- `tick` past `LIMIT`: refused, nothing changes. -/
theorem tick_late (inst : server.Memory M B O D J) (s : server.Server M B O D J) (ms i1 : U64)
    (hi1 : 4611686018427387904#u64 - s.now_ms = ok i1) (hgt : ms > i1) :
    server.Server.tick inst s ms = ok (false, s) :=
  (tick_effect inst s ms false s).mpr (.late hi1 hgt)

/-- `tick` within `LIMIT`: the clock moves to `now` and the offers and the
declined rows are compacted. -/
theorem tick_moves (inst : server.Memory M B O D J) (s : server.Server M B O D J) (ms i1 now : U64)
    (offs offs' : Slice server.Offer) (back : Slice server.Offer → O) (k2 : Usize)
    (decl decl' : Slice server.Declined) (back1 : Slice server.Declined → D) (y : U64) (k4 : Usize)
    (hi1 : 4611686018427387904#u64 - s.now_ms = ok i1) (hle : ¬ ms > i1)
    (hz : s.now_ms + ms = ok now)
    (hom : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
      s.arenas.offers = ok (offs, back))
    (hdo : server.table.drop_offers offs s.offers_len now = ok (k2, offs'))
    (hdm : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst
      s.arenas.declined = ok (decl, back1))
    (hy : now / 1000#u64 = ok y)
    (hdd : server.table.drop_declined decl s.declined_len y s.config.decline_probation_s =
      ok (k4, decl')) :
    server.Server.tick inst s ms = ok (true, { s with
      now_ms := now
      offers_len := k2
      declined_len := k4
      arenas := { s.arenas with offers := back offs', declined := back1 decl' } }) :=
  (tick_effect inst s ms true _).mpr (.moves hi1 hle hz hom hdo hdm hy hdd)

/-- The clock a moving tick sets: the old clock plus `ms`, within `LIMIT`. -/
theorem now_val {s : server.Server M B O D J} {ms left now : U64}
    (room : 4611686018427387904#u64 - s.now_ms = ok left) (within : ¬ ms > left)
    (clock : s.now_ms + ms = ok now) :
    now.val = s.now_ms.val + ms.val ∧ now.val ≤ 2 ^ 62 := by
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  have he := UScalar.sub_equiv (4611686018427387904#u64) s.now_ms
  rw [room] at he
  simp only [Result.match.ok] at he
  obtain ⟨hle, hv, -⟩ := he
  have hms : ms.val ≤ left.val := val_le_of_not_lt within
  have hz := UScalar.add_equiv s.now_ms ms
  rw [clock] at hz
  simp only [Result.match.ok] at hz
  obtain ⟨-, hzv, -⟩ := hz
  omega

/-- The seconds a moving tick compacts the declined rows at. -/
theorem seconds_val {now secs : U64} (seconds : now / 1000#u64 = ok secs) :
    secs.val = now.val / 1000 := by
  obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.div_spec now (y := 1000#u64) (by simp))
  rw [hy, Result.ok.injEq] at seconds
  subst seconds
  simpa using hyv

end DhcpEffect.Server
