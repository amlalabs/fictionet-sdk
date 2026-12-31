import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `Server::tick`, the one place proofs read it

`tick elapsed_ms`: refused, changing nothing, when the clock would pass
`LIMIT`; else the clock moves on by `elapsed_ms`, expired leases are unmarked
(`unmark_expired`), ended offers are unmarked (`unmark_ended_offers`) and
compacted (`drop_offers`), and declined addresses past probation are unmarked
(`unmark_probation_over`) and compacted (`drop_declined`).

Form: branching (two outcomes). `TickRun` has one constructor per outcome
and `tick_effect` is the iff; `tick_late` and `tick_moves` build a run,
`TickRun.now_val` and `TickRun.seconds_val` read the clock off one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerSound

set_option autoImplicit false

namespace DhcpEffect.Server

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `tick`, one constructor per outcome. -/
inductive TickRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (ms : U64) :
    Bool → server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  /-- The clock would pass `LIMIT`: refused, nothing changes. -/
  | late {left : U64} (room : 4611686018427387904#u64 - s.now_ms = ok left) (past : ms > left) :
      TickRun inst s config ms false s
  /-- The clock moves to `now`; the places are unmarked and the offers and
  declined rows are compacted at `now` and at `now` in seconds. -/
  | moves {left before_s now secs : U64}
      {s1 s2 s3 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {offs offs' : Slice server.Offer} {back : Slice server.Offer → O} {kept : Usize}
      {decl decl' : Slice server.Declined} {back1 : Slice server.Declined → D}
      {keptDeclined : Usize}
      (room : 4611686018427387904#u64 - s.now_ms = ok left) (within : ¬ ms > left)
      (before : s.now_ms / 1000#u64 = ok before_s)
      (clock : s.now_ms + ms = ok now)
      (seconds : now / 1000#u64 = ok secs)
      (unmark_exp : server.upkeep.State.unmark_expired inst { s with now_ms := now } config
        before_s secs = ok s1)
      (unmark_off : server.upkeep.State.unmark_ended_offers inst s1 config now = ok s2)
      (offers : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
        s2.offers = ok (offs, back))
      (dropOffers : server.table.drop_offers offs s2.offers_len now = ok (kept, offs'))
      (unmark_prob : server.upkeep.State.unmark_probation_over inst
        { s2 with offers_len := kept, offers := back offs' } config
        secs config.rules.decline_probation_s = ok s3)
      (declined : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst
        s3.declined = ok (decl, back1))
      (dropDeclined : server.table.drop_declined decl s3.declined_len secs
        config.rules.decline_probation_s = ok (keptDeclined, decl')) :
      TickRun inst s config ms true { s3 with
        declined_len := keptDeclined
        declined := back1 decl' }

theorem tick_to_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (ms : U64) (b : Bool) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (h : server.State.tick inst s config ms = ok (b, s')) : TickRun inst s config ms b s' := by
  unfold server.State.tick at h
  rw [DhcpEngineClient.limit_eq, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  split_ifs at h with hgt
  · have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .late hi1 hgt
  · obtain ⟨bef, hbef, h⟩ := bind_ok_inv h
    obtain ⟨now, hz, h⟩ := bind_ok_inv h
    obtain ⟨y, hy, h⟩ := bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    obtain ⟨⟨offs, back⟩, hof, h⟩ := bind_ok_inv h
    obtain ⟨⟨k2, offs'⟩, hdo, h⟩ := bind_ok_inv h
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
    obtain ⟨⟨decl, back1⟩, hde, h⟩ := bind_ok_inv h
    obtain ⟨⟨k4, decl'⟩, hdd, h⟩ := bind_ok_inv h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .moves hi1 hgt hbef hz hy hs1 hs2 hof hdo hs3 hde hdd

theorem tick_of_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (ms : U64) (b : Bool) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (hr : TickRun inst s config ms b s') :
    server.State.tick inst s config ms = ok (b, s') := by
  unfold server.State.tick
  rw [DhcpEngineClient.limit_eq, bind_ok]
  cases hr with
  | late hi1 hgt =>
    rw [hi1, bind_ok]
    simp only [hgt, ↓reduceIte]
  | moves hi1 hle hbef hz hy hs1 hs2 hom hdo hs3 hdm hdd =>
    rw [hi1, bind_ok]
    simp only [hle, ↓reduceIte]
    rw [hbef, bind_ok, hz, bind_ok, hy, bind_ok, hs1, bind_ok, hs2, bind_ok,
      hom, DhcpServerDraft.bind_ok₂, hdo, DhcpServerDraft.bind_ok₂, hs3, bind_ok,
      hdm, DhcpServerDraft.bind_ok₂, hdd, DhcpServerDraft.bind_ok₂]

/-- The effect lemma of `Server::tick`. -/
theorem tick_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (ms : U64) (b : Bool) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.State.tick inst s config ms = ok (b, s') ↔ TickRun inst s config ms b s' :=
  ⟨tick_to_run inst s config ms b s', tick_of_run inst s config ms b s'⟩

/-- `tick` past `LIMIT`: refused, nothing changes. -/
theorem tick_late (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (ms i1 : U64)
    (hi1 : 4611686018427387904#u64 - s.now_ms = ok i1) (hgt : ms > i1) :
    server.State.tick inst s config ms = ok (false, s) :=
  (tick_effect inst s config ms false s).mpr (.late hi1 hgt)

/-- The clock a moving tick sets: the old clock plus `ms`, within `LIMIT`. -/
theorem now_val {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} {ms left now : U64}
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

/-- `tick` moves the clock when it stays within `LIMIT`, and at no other time. -/
theorem TickRun.moved_iff {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config} {ms : U64}
    {moved : Bool} (run : TickRun inst s config ms moved s') :
    moved = true ↔ s.now_ms.val + ms.val ≤ 2 ^ 62 := by
  cases run with
  | late room past =>
    have := (UScalar.lt_equiv _ _).1 past
    have := DhcpEffect.sub_val room
    have := DhcpEngineClient.limit_val
    simp
    omega
  | moves room within _ clock =>
    obtain ⟨sum, most⟩ := now_val room within clock
    simpa [sum] using most

/-- The seconds a moving tick compacts the declined rows at. -/
theorem seconds_val {now secs : U64} (seconds : now / 1000#u64 = ok secs) :
    secs.val = now.val / 1000 := by
  obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.div_spec now (y := 1000#u64) (by simp))
  rw [hy, Result.ok.injEq] at seconds
  subst seconds
  simpa using hyv

end DhcpEffect.Server
