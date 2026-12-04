import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRfc
open TcpLayerTopRecoverable (extendLast total total_cons total_append incAt_append incAt_pair_extend
  incAt_new key current_cons_ne current_key_extend current_last stateOf_congr linked_congr_last
  pairsLinked_congr_last evOk_congr)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickShared

theorem incReopens_extendLast {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {pre : List (Inc Msg)} {c : Inc Msg} {e : Entry Msg} {t : Nat}
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hlinked : Linked none ((pre ++ [c]).map Inc.toConn))
    (hpairs : PairsLinked (pre ++ [c]))
    (hpt : ∀ d ∈ pre, ∀ ev ∈ d.proto, ev.time ≤ t)
    (he_t : e.time = t)
    (he_nt : ∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r))
    (he_not_toListen : ∀ t0, e.event? ≠ some (.closed t0 .toListenTimeout))
    (hvalid' : ∀ net, network c.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendLast c (.entry e)).proto) :
    IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (.entry e)]) := by
  have hproto_eq :
      (extendLast c (.entry e)).proto =
        match e.event? with
        | some ev => c.proto ++ [ev]
        | none => c.proto := by
    unfold Conn.proto Conn.log extendLast; dsimp only
    rw [← List.append_assoc, entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
    cases he : e.event? <;> simp [proj, he]
  have haux : ∀ (prev : Option (Conn Msg)) (xs : List (Inc Msg)),
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      Linked prev ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      (∀ d ∈ xs, ∀ ev ∈ d.proto, ev.time ≤ t) →
      IncReopens cfgOf secret tolPpm (xs ++ [extendLast c (.entry e)]) := by
    intro prev xs
    induction xs generalizing prev with
    | nil => intro _ _ _ _; trivial
    | cons a rest ih =>
      intro hre_x hlk_x hpl_x hpt_x
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
        simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
        refine ⟨fun hst net hnet => ?_, trivial⟩
        dsimp only [extendLast] at hst
        have hpair_eq : c.pair = a.pair := by
          rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
          · exact h
          · rw [hst] at h1; cases h1
          · rw [hst] at h2; cases h2
        have hro := hre_x.1 hst net hnet
        obtain ⟨hva, hvc, ⟨x, y, tail, hx, hact, hopen, hyt, hyb, hya⟩, hisn, hret⟩ := hro
        have hvc' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendLast c (.entry e)).proto :=
          hvalid' net (by rw [hpair_eq]; exact hnet)
        refine ⟨hva, hvc', ?_, ?_, ?_⟩
        · cases he : e.event? with
          | none =>
            have hp : (extendLast c (.entry e)).proto = c.proto := by rw [hproto_eq, he]
            rw [hp]; exact ⟨x, y, tail, hx, hact, hopen, hyt, hyb, hya⟩
          | some ev =>
            have hp : (extendLast c (.entry e)).proto = c.proto ++ [ev] := by rw [hproto_eq, he]
            rw [hp, hopen]; exact ⟨x, y, tail ++ [ev], hx, hact, rfl, hyt, hyb, hya⟩
        · intro iss hiss
          apply hisn iss
          change (sndState c.agreed (extendLast c (.entry e)).proto).iss = some iss at hiss
          cases he : e.event? with
          | none =>
            have hp : (extendLast c (.entry e)).proto = c.proto := by rw [hproto_eq, he]
            rwa [hp] at hiss
          | some ev =>
            have hp : (extendLast c (.entry e)).proto = c.proto ++ [ev] := by rw [hproto_eq, he]
            rw [hp, sndState_snoc_nonTxRx c.agreed c.proto ev (he_nt ev he)] at hiss
            exact hiss
        · refine ⟨?_, hret.2⟩
          intro hlast
          cases he : e.event? with
          | none =>
            have hp : (extendLast c (.entry e)).proto = c.proto := by rw [hproto_eq, he]
            rw [hp] at hlast ⊢
            exact hret.1 hlast
          | some ev =>
            have hp : (extendLast c (.entry e)).proto = c.proto ++ [ev] := by rw [hproto_eq, he]
            rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton] at hlast
            rcases hlast with ⟨z, hev, _⟩ | ⟨t0, hev⟩
            · exact absurd (Option.some.inj hev) ((he_nt ev he).2 z)
            · exact absurd (by rw [he, Option.some.inj hev]) (he_not_toListen t0)
      | cons b rest' =>
        cases rest' with
        | nil =>
          simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at hlk_x
          simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
          refine ⟨fun hst_b net hnet => ?_, ?_⟩
          · have hro := hre_x.1 hst_b net hnet
            cases hres : c.start.isResumed with
            | false =>
              simpa [resumedOwn, extendLast, hres] using hro
            | true =>
              cases hcs : c.start with
              | fresh | listen | reopened => rw [hcs] at hres; cases hres
              | resumed r =>
                have hpair_ba : b.pair = a.pair := by
                  rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
                  · exact h
                  · rw [hst_b] at h1; cases h1
                  · rw [hst_b] at h2; cases h2
                have hpair_cb : c.pair = b.pair := by
                  rcases hpl_x.2.1 with h | ⟨h1 | h2, _⟩
                  · exact h
                  · rw [hcs] at h1; cases h1
                  · rw [hcs] at h2; cases h2
                have hfol_ab := hlk_x.1
                have hfol_bc := hlk_x.2.1
                have hbc_car := hfol_bc.2.2
                rw [hcs] at hbc_car
                obtain ⟨a', ha'_eq, hc_car, hc_ag, _⟩ := hbc_car
                obtain rfl : a' = a.toConn := Option.some.inj ha'_eq.symm
                have hab_car := hfol_ab.2.2
                rw [hst_b] at hab_car
                obtain ⟨x0, y0, m0, ha_last, _⟩ := hab_car
                have hvalid_c' : ValidTraceUntimed cfgOf secret net tolPpm a.agreed
                    (a.proto.dropLast ++ proj (entries (extendLast c (.entry e)).own)) := by
                  have h1 := hvalid' net (by rw [hpair_cb, hpair_ba]; exact hnet)
                  rw [hc_ag] at h1
                  have hpeq : (extendLast c (.entry e)).proto =
                      a.proto.dropLast ++ proj (entries (extendLast c (.entry e)).own) := by
                    unfold Conn.proto Conn.log extendLast; dsimp only
                    rw [hc_car, TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append,
                      resumeCarried_proj, proj_entries_dropLast_of_getLast_received ha_last]
                    rfl
                  rwa [hpeq] at h1
                obtain ⟨hva, hvb, hopen, hisn, hret⟩ := hro
                refine ⟨hva, hvb, hopen, hisn, ⟨fun hlast => ?_, hret.2⟩⟩
                refine ⟨by simpa [resumedOwn, extendLast, hcs, Start.isResumed] using hvalid_c', ?_⟩
                intro last hgl ev hev
                simp only [List.map_cons, List.map_nil, resumedOwn, extendLast, hcs, Start.isResumed,
                  ↓reduceIte] at hev
                rw [entries_snoc_entry, TcpLayerTopDataRfc.proj_append, List.mem_append] at hev
                rcases hev with h1 | h2
                · exact (hret.1 hlast).2 last hgl ev (by simpa [resumedOwn, hcs, Start.isResumed] using h1)
                · unfold proj at h2
                  simp only [List.filterMap_cons, List.filterMap_nil] at h2
                  cases he : e.event? with
                  | none => rw [he] at h2; cases h2
                  | some ev0 =>
                    rw [he, List.mem_singleton] at h2; subst h2
                    rw [entry_event?_time he, he_t]
                    exact hpt_x b (List.mem_cons_of_mem a List.mem_cons_self) last (List.mem_of_getLast? hgl)
          · exact ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
              (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))
        | cons d rest'' =>
          simp only [List.cons_append, IncReopens] at hre_x ⊢
          simp only [List.cons_append, List.map_cons, Linked] at hlk_x
          simp only [List.cons_append, PairsLinked] at hpl_x
          exact ⟨hre_x.1, ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
            (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))⟩
  exact haux none pre hre hlinked hpairs hpt

end TcpLayerTopTimersTickShared
