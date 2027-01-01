import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Server.Table.DropDeclined
import DhcpEngine.Effect.Server.Table.DropOffers
import DhcpEngine.Effect.Server.Table.DropKeyOffers
import DhcpEngine.Lemmas.Server.Step
import DhcpEngine.Lemmas.Server.Draft
import DhcpEngine.Effect.Server.Top.Tick
import DhcpEngine.Lemmas.Server.Places.Inv

/-! # `step` never panics

`tick_total`: from every state the invariant holds in, `Server::step`
returns, whatever the milliseconds passed. Its subtractions (`now_s - d.at_s`
in `table::probation_over`) and places unmarks (`unmark_expired`,
`unmark_ended_offers`, `unmark_probation_over`) all return from `Inv`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerDrop

namespace DhcpServerTotalTick

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `step` returns from every invariant state. -/
theorem tick_total (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (laws : Laws inst)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (hinv : Inv inst config s)
    (ms : U64) : ∃ r, server.State.step inst s config ms = ok r := by
  by_cases early : ms < s.now_ms
  · exact ⟨_, (DhcpEffect.Server.tick_effect inst s config ms _ _).mpr (.late early)⟩
  · have hms : s.now_ms.val ≤ ms.val := DhcpServerSound.val_le_of_not_lt early
    obtain ⟨bef, hbef, hbefv⟩ := Library.ok_of_spec
        (U64.div_spec s.now_ms (y := 1000#u64) (by simp))
    obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.div_spec ms (y := 1000#u64) (by simp))
    have hbef_val : bef.val = nowOf s := by simpa [nowOf] using hbefv
    have hyz : y.val = ms.val / 1000 := by simpa using hyv
    have hle_s : bef.val ≤ y.val := by
      rw [hbef_val, hyz]; simp only [nowOf]; exact Nat.div_le_div_right hms
    obtain ⟨p1, hue, hgeom1, hcnt1⟩ :=
      DhcpServerPlacesInv.unmark_expired_inv inst laws s config bef ms y
        hbef_val hyz hle_s hinv.blen hinv.placesGeom hinv.placesCounts
    obtain ⟨p2, huo, hgeom2, hcnt2⟩ :=
      DhcpServerPlacesInv.unmark_ended_offers_inv inst laws
        { s with now_ms := ms, places := p1 } config ms
        hinv.olen hgeom1 hcnt1
    obtain ⟨offs, back, hor, ⟨hom, -⟩⟩ := laws.offers s.offers
    obtain ⟨decl, back1, hdr, ⟨hdm, -⟩⟩ := laws.declined s.declined
    have hvo : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers =
        offs.val := by simp [viewOf, hor]
    have hvd : viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined =
        decl.val := by simp [viewOf, hdr]
    obtain ⟨k2, offs', hdo, -⟩ := drop_offers_spec offs s.offers_len ms
      (by rw [← hvo]; exact hinv.olen)
    obtain ⟨p3, hup, -, -⟩ :=
      DhcpServerPlacesInv.unmark_probation_over_inv inst laws
        { s with
          now_ms := ms
          offers_len := k2
          offers := back offs', places := p2 } config y
        config.rules.decline_probation_s hinv.dlen
        (fun d hd => (hinv.declTimes d hd).trans (by rw [← hbef_val]; exact hle_s))
        ⟨hgeom2.sum, hgeom2.len, hgeom2.links⟩ ⟨hcnt2.recorded, hcnt2.live⟩
    obtain ⟨⟨k4, decl'⟩, hdd⟩ := drop_declined_total decl s.declined_len y
      config.rules.decline_probation_s (by rw [← hvd]; exact hinv.dlen) (by
        intro d hd
        have hd' : d ∈ declinedOf inst s := by simpa [declinedOf, hvd] using hd
        have := hinv.declTimes d hd'
        simp only [nowOf] at this
        rw [hyz]
        exact this.trans (Nat.div_le_div_right (by omega)))
    exact ⟨_, (DhcpEffect.Server.tick_effect inst s config ms true _).mpr
      (.moves early hbef hy hue huo hom hdo hup hdm hdd)⟩

end DhcpServerTotalTick
