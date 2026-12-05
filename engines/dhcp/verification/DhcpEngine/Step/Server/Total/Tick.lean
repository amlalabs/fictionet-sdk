import DhcpEngine.Effect.Server.Sound
import DhcpEngine.Effect.Server.Table.DropDeclined
import DhcpEngine.Effect.Server.Table.DropOffers
import DhcpEngine.Effect.Server.Table.DropKeyOffers
import DhcpEngine.Lemmas.Server.Step
import DhcpEngine.Lemmas.Server.Draft

/-! # `tick` never panics

`tick_total`: from every state the invariant holds in, `Server::tick`
returns, whatever the milliseconds passed. Its one subtraction that could
fail is `table::probation_over`'s `now_s - d.at_s`, computed before its test
`d.at_s <= now_s` (a non-short-circuit `&`): it returns because the
invariant records that no declined row is marked after the clock
(`Inv.declTimes`), and the clock only moves forward. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerDrop
open DhcpServerSound (bind_ok_inv)

namespace DhcpServerTotalTick

variable {M B O D J : Type}

/-- `tick` returns from every invariant state. -/
theorem tick_total (inst : server.Memory M B O D J) (laws : Laws inst)
    (config : server.config.Config) (s : server.Server M B O D J) (hinv : Inv inst config s)
    (ms : U64) : ∃ r, server.Server.tick inst s ms = ok r := by
  unfold server.Server.tick
  rw [DhcpEngineClient.limit_eq, bind_ok]
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (U64.sub_spec (x := 4611686018427387904#u64) (y := s.now_ms) (by have := hinv.now; omega))
  rw [hi1, bind_ok]
  split_ifs with hgt
  · exact ⟨_, rfl⟩
  · have hms : ms.val ≤ i1.val := DhcpServerSound.val_le_of_not_lt hgt
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
      (U64.add_spec (x := s.now_ms) (y := ms) (by scalar_tac))
    obtain ⟨offs, back, hor, ⟨hom, -⟩⟩ := laws.offers s.arenas.offers
    obtain ⟨decl, back1, hdr, ⟨hdm, -⟩⟩ := laws.declined s.arenas.declined
    have hvo : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers =
        offs.val := by simp [viewOf, hor]
    have hvd : viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined =
        decl.val := by simp [viewOf, hdr]
    obtain ⟨k2, offs', hdo, -⟩ := drop_offers_spec offs s.offers_len z
      (by rw [← hvo]; exact hinv.olen)
    obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.div_spec z (y := 1000#u64) (by simp))
    obtain ⟨⟨k4, decl'⟩, hdd⟩ := drop_declined_total decl s.declined_len y
      s.config.decline_probation_s (by rw [← hvd]; exact hinv.dlen) (by
        intro d hd
        have hd' : d ∈ declinedOf inst s := by simpa [declinedOf, hvd] using hd
        have := hinv.declTimes d hd'
        simp only [nowOf] at this
        have hyz : y.val = z.val / 1000 := by simpa using hyv
        rw [hyz]
        exact this.trans (Nat.div_le_div_right (by omega)))
    rw [hz, bind_ok, hom, DhcpServerDraft.bind_ok₂, hdo, DhcpServerDraft.bind_ok₂, hdm,
      DhcpServerDraft.bind_ok₂, hy, bind_ok, hdd, DhcpServerDraft.bind_ok₂]
    exact ⟨_, rfl⟩

end DhcpServerTotalTick
