import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `State::step`, the one place proofs read it

`step now`: refused, changing nothing, when `now` is before the clock; else
the clock moves on to `now`, expired leases are unmarked
(`unmark_expired`), ended offers are unmarked (`unmark_ended_offers`) and
compacted (`drop_offers`), and declined addresses past probation are unmarked
(`unmark_probation_over`) and compacted (`drop_declined`).

Form: branching (two outcomes). `TickRun` has one constructor per outcome
and `tick_effect` is the iff; `seconds_val` reads the clock off one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerSound

set_option autoImplicit false

namespace DhcpEffect.Server

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `step`, one constructor per outcome. -/
inductive TickRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (ms : U64) :
    Bool → server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  /-- The time is before the clock: refused, nothing changes. -/
  | late (before : ms < s.now_ms) :
      TickRun inst s config ms false s
  /-- The clock moves to `ms`; the places are unmarked and the offers and
  declined rows are compacted at `ms` and at `ms` in seconds. -/
  | moves {before_s secs : U64}
      {s1 s2 s3 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {offs offs' : Slice server.Offer} {back : Slice server.Offer → O} {kept : Usize}
      {decl decl' : Slice server.Declined} {back1 : Slice server.Declined → D}
      {keptDeclined : Usize}
      (forward : ¬ ms < s.now_ms)
      (before : s.now_ms / 1000#u64 = ok before_s)
      (seconds : ms / 1000#u64 = ok secs)
      (unmark_exp : server.upkeep.State.unmark_expired inst { s with now_ms := ms } config
        before_s secs = ok s1)
      (unmark_off : server.upkeep.State.unmark_ended_offers inst s1 config ms = ok s2)
      (offers : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
        s2.offers = ok (offs, back))
      (dropOffers : server.table.drop_offers offs s2.offers_len ms = ok (kept, offs'))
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
    (h : server.State.step inst s config ms = ok (b, s')) : TickRun inst s config ms b s' := by
  unfold server.State.step at h
  split_ifs at h with hgt
  · have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .late hgt
  · obtain ⟨bef, hbef, h⟩ := bind_ok_inv h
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
    exact .moves hgt hbef hy hs1 hs2 hof hdo hs3 hde hdd

theorem tick_of_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (ms : U64) (b : Bool) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (hr : TickRun inst s config ms b s') :
    server.State.step inst s config ms = ok (b, s') := by
  unfold server.State.step
  cases hr with
  | late hgt =>
    simp only [hgt, ↓reduceIte]
  | moves hle hbef hy hs1 hs2 hom hdo hs3 hdm hdd =>
    simp only [hle, ↓reduceIte]
    rw [hbef, bind_ok, hy, bind_ok, hs1, bind_ok, hs2, bind_ok,
      hom, DhcpServerDraft.bind_ok₂, hdo, DhcpServerDraft.bind_ok₂, hs3, bind_ok,
      hdm, DhcpServerDraft.bind_ok₂, hdd, DhcpServerDraft.bind_ok₂]

/-- The effect lemma of `State::step`. -/
theorem tick_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (ms : U64) (b : Bool) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.State.step inst s config ms = ok (b, s') ↔ TickRun inst s config ms b s' :=
  ⟨tick_to_run inst s config ms b s', tick_of_run inst s config ms b s'⟩

/-- `step` moves the clock when the time given is not before it, and at no other time. -/
theorem TickRun.moved_iff {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config} {ms : U64}
    {moved : Bool} (run : TickRun inst s config ms moved s') :
    moved = true ↔ s.now_ms.val ≤ ms.val := by
  cases run with
  | late before => simpa using (UScalar.lt_equiv _ _).1 before
  | moves forward => simpa using val_le_of_not_lt forward

/-- The seconds a moving `step` compacts the declined rows at. -/
theorem seconds_val {now secs : U64} (seconds : now / 1000#u64 = ok secs) :
    secs.val = now.val / 1000 := by
  obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.div_spec now (y := 1000#u64) (by simp))
  rw [hy, Result.ok.injEq] at seconds
  subst seconds
  simpa using hyv

end DhcpEffect.Server
