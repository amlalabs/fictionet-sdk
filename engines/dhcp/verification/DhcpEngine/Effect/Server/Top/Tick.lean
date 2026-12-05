import DhcpEngine.Effect.Server.Sound
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Effect.Server.Select.Items

/-! # `Server::tick`, the one place proofs read it

`tick elapsed_ms`: refused, changing nothing, when the clock would pass
`LIMIT`; else the clock moves on by `elapsed_ms`, the held offers whose hold
has ended go (`drop_offers`) and so do the declined addresses whose
probation is over (`drop_declined`). `tick_inv` reads a run; `tick_late`
and `tick_moves` build one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerSound

set_option autoImplicit false

namespace DhcpServerTick

variable {M B O D J : Type}

/-- `tick` either refuses, changing nothing, or moves the clock to `now`
and compacts the offers and the declined rows. -/
theorem tick_inv (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (ms : U64) (b : Bool) (s' : server.Server M B O D J)
    (h : server.Server.tick inst s ms = ok (b, s')) :
    (b = false ∧ s' = s) ∨
    (b = true ∧ ∃ (now : U64) (offs : Slice server.Offer) (back : Slice server.Offer → O)
      (offs' : Slice server.Offer) (k2 : Usize) (decl : Slice server.Declined)
      (back1 : Slice server.Declined → D) (decl' : Slice server.Declined) (i3 : U64) (k4 : Usize),
      now.val = s.now_ms.val + ms.val ∧ now.val ≤ 2 ^ 62 ∧ i3.val = now.val / 1000 ∧
      core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
        s.arenas.offers = ok (offs, back) ∧
      server.table.drop_offers offs s.offers_len now = ok (k2, offs') ∧
      core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst
        s.arenas.declined = ok (decl, back1) ∧
      server.table.drop_declined decl s.declined_len i3 s.config.decline_probation_s =
        ok (k4, decl') ∧
      s' = { s with
        now_ms := now
        offers_len := k2
        declined_len := k4
        arenas := { s.arenas with offers := back offs', declined := back1 decl' } }) := by
  unfold server.Server.tick at h
  rw [DhcpEngineClient.limit_eq, bind_ok] at h
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have he := UScalar.sub_equiv (4611686018427387904#u64) s.now_ms
  rw [hi1] at he
  simp only [Result.match.ok] at he
  obtain ⟨hle, hv, -⟩ := he
  split_ifs at h with hgt
  · left
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · right
    have hms : ms.val ≤ i1.val := val_le_of_not_lt hgt
    obtain ⟨now, hnow, h⟩ := bind_ok_inv h
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
      (U64.add_spec (x := s.now_ms) (y := ms) (by scalar_tac))
    rw [hz, Result.ok.injEq] at hnow
    subst hnow
    obtain ⟨⟨offs, back⟩, hof, h⟩ := bind_ok_inv h
    dsimp only at h
    obtain ⟨⟨k2, offs'⟩, hdo, h⟩ := bind_ok_inv h
    obtain ⟨⟨decl, back1⟩, hde, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.div_spec z (y := 1000#u64) (by simp))
    rw [hy, Result.ok.injEq] at hi3
    subst hi3
    obtain ⟨⟨k4, decl'⟩, hdd, h⟩ := bind_ok_inv h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    refine ⟨h.1.symm, z, offs, ⟨back, offs', k2, ⟨decl, back1, decl', ⟨y, k4, hzv, ⟨by omega,
      by simpa using hyv, hof, ⟨hdo, hde, hdd, h.2.symm⟩⟩⟩⟩⟩⟩

/-- `tick` past `LIMIT`: refused, nothing changes. -/
theorem tick_late (inst : server.Memory M B O D J) (s : server.Server M B O D J) (ms i1 : U64)
    (hi1 : 4611686018427387904#u64 - s.now_ms = ok i1) (hgt : ms > i1) :
    server.Server.tick inst s ms = ok (false, s) := by
  unfold server.Server.tick
  rw [DhcpEngineClient.limit_eq, bind_ok, hi1, bind_ok]
  simp only [hgt, ↓reduceIte]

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
      arenas := { s.arenas with offers := back offs', declined := back1 decl' } }) := by
  unfold server.Server.tick
  rw [DhcpEngineClient.limit_eq, bind_ok, hi1, bind_ok]
  simp only [hle, ↓reduceIte]
  rw [hz, bind_ok, hom, DhcpServerDraft.bind_ok₂, hdo, DhcpServerDraft.bind_ok₂, hdm,
    DhcpServerDraft.bind_ok₂, hy, bind_ok, hdd, DhcpServerDraft.bind_ok₂]

end DhcpServerTick
