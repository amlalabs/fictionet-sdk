import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.OnTime.ExtendOwn
import TcpLayer.Lemmas.Recoverable.ConnLogs

/-! # `IncReopens` after a live burst (`TcpLayerTopDataGeneralGoReadsReopens`)

`IncReopens` of a record's logs reads each log through its protocol log
(`proto`), its start, agreement and pair, and, for a log resumed after a
reopened one, the protocol events of its own (`resumedOwn`). Extending the
last log `c` by events `evs` adds `proj (entries evs)` to both.

`incReopens_extendOwn_live`: when those protocol events are at a time `t`
no earlier than any earlier log's, leave `c`'s ISS alone and do not end the
log back into LISTEN (`toListen`, `toListenTimeout`), and the extended log
meets the untimed trace rules (`ValidTraceUntimed`), `IncReopens` holds of
the extended logs.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopRecoverable
open TcpLayerTopDataOnTime (extendOwn)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReadsReopens

variable {Message : Type}

theorem proto_extendOwn (c : Inc Message) (evs : List (Ev Message)) :
    (extendOwn c evs).proto = c.proto ++ proj (entries evs) := by
  show proj (entries (c.carried ++ (c.own ++ evs))) =
    proj (entries (c.carried ++ c.own)) ++ proj (entries evs)
  rw [← List.append_assoc, entries_append, Uniq.proj_append]

theorem ownProto_extendOwn (c : Inc Message) (evs : List (Ev Message)) :
    proj (entries (extendOwn c evs).own) = proj (entries c.own) ++ proj (entries evs) := by
  show proj (entries (c.own ++ evs)) = _
  rw [entries_append, Uniq.proj_append]

theorem proj_entries_dropLast_of_received {lg : List (Ev Message)} {x : Rx} {m : RecvMore}
    (hlast : lg.getLast? = some (.entry (.received x m))) :
    proj (entries lg.dropLast) = (proj (entries lg)).dropLast := by
  obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp hlast
  rw [hsplit, List.dropLast_concat, entries_append, Uniq.proj_append]
  simp [entries, proj, Entry.event?]

/-- Extending the last of the logs `pre ++ [c]` by `evs` keeps `IncReopens`
when the protocol events `evs` add are at time `t` (`hevt`), no earlier than
any earlier log's (`hpt`), do not end the log back into LISTEN (`hntl`,
`hntlt`), leave `c`'s ISS alone (`hiss`), and the extended log meets the
untimed trace rules over its pair's IP layer (`hvalid'`). -/
theorem incReopens_extendOwn_live {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {pre : List (Inc Message)} {c : Inc Message}
    {evs : List (Ev Message)} {t : Nat}
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hlinked : Linked none ((pre ++ [c]).map Inc.toConn))
    (hpairs : PairsLinked (pre ++ [c]))
    (hpt : ∀ d ∈ pre, ∀ ev ∈ d.proto, ev.time ≤ t)
    (hevt : ∀ ev ∈ proj (entries evs), ev.time = t)
    (hntl : ∀ z, (proj (entries evs)).getLast? = some (.received z) → z.d.action ≠ .toListen)
    (hntlt : ∀ t0, (proj (entries evs)).getLast? ≠ some (.closed t0 .toListenTimeout))
    (hiss : (sndState c.agreed (c.proto ++ proj (entries evs))).iss = (sndState c.agreed c.proto).iss)
    (hvalid' : ∀ net, network c.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendOwn c evs).proto) :
    IncReopens cfgOf secret tolPpm (pre ++ [extendOwn c evs]) := by
  have hproto := proto_extendOwn c evs
  have haux : ∀ (prev : Option (Conn Message)) (xs : List (Inc Message)),
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      Linked prev ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      (∀ d ∈ xs, ∀ ev ∈ d.proto, ev.time ≤ t) →
      IncReopens cfgOf secret tolPpm (xs ++ [extendOwn c evs]) := by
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
        dsimp only [extendOwn] at hst
        have hpair_eq : c.pair = a.pair := by
          rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
          · exact h
          · rw [hst] at h1; cases h1
          · rw [hst] at h2; cases h2
        have hro := hre_x.1 hst net hnet
        obtain ⟨hva, hvc, ⟨x, y, tail, hx, hact, hopen, hyt, hyb, hya⟩, hisn, hret, hTie⟩ := hro
        have hvc' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendOwn c evs).proto :=
          hvalid' net (by rw [hpair_eq]; exact hnet)
        refine ⟨hva, hvc', ?_, ?_, ?_, hTie⟩
        · rw [hproto, hopen]
          exact ⟨x, y, tail ++ proj (entries evs), hx, hact, rfl, hyt, hyb, hya⟩
        · intro iss hiss'
          apply hisn iss
          change (sndState c.agreed (extendOwn c evs).proto).iss = some iss at hiss'
          rw [hproto, hiss] at hiss'
          exact hiss'
        · intro hlast
          cases hP : proj (entries evs) with
          | nil =>
            rw [hproto, hP, List.append_nil] at hlast ⊢
            exact hret hlast
          | cons e0 es0 =>
            have hgl : (extendOwn c evs).proto.getLast? = (proj (entries evs)).getLast? := by
              rw [hproto, hP, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            exfalso
            rw [hgl] at hlast
            rcases hlast with ⟨z, hz, hzl⟩ | ⟨t0, hz⟩
            · exact hntl z hz hzl
            · exact hntlt t0 hz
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
              simpa [resumedOwn, extendOwn, hres] using hro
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
                    (a.proto.dropLast ++ proj (entries (extendOwn c evs).own)) := by
                  have h1 := hvalid' net (by rw [hpair_cb, hpair_ba]; exact hnet)
                  rw [hc_ag] at h1
                  have hpeq : (extendOwn c evs).proto =
                      a.proto.dropLast ++ proj (entries (extendOwn c evs).own) := by
                    show proj (entries (c.carried ++ (c.own ++ evs))) =
                      (proj (entries (a.carried ++ a.own))).dropLast ++ proj (entries (c.own ++ evs))
                    rw [hc_car, entries_append, Uniq.proj_append, resumeCarried_proj,
                      proj_entries_dropLast_of_received ha_last]
                    rfl
                  rwa [hpeq] at h1
                obtain ⟨hva, hvb, hopen, hisn, hret, hTie⟩ := hro
                refine ⟨hva, hvb, hopen, hisn, fun hlast => ?_, hTie⟩
                refine ⟨by simpa [resumedOwn, extendOwn, hcs, Start.isResumed] using hvalid_c', ?_⟩
                intro last hgl ev hev
                have hst' : (extendOwn c evs).toConn.start = .resumed r := hcs
                simp only [List.map_cons, List.map_nil, resumedOwn, hst', Start.isResumed,
                  ↓reduceIte] at hev
                rw [ownProto_extendOwn, List.mem_append] at hev
                rcases hev with h1 | h2
                · exact (hret hlast).2 last hgl ev
                    (by simpa [resumedOwn, hcs, Start.isResumed] using h1)
                · rw [hevt ev h2]
                  exact hpt_x b (List.mem_cons_of_mem a List.mem_cons_self) last
                    (List.mem_of_getLast? hgl)
          · exact ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
              (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))
        | cons d rest'' =>
          simp only [List.cons_append, IncReopens] at hre_x ⊢
          simp only [List.cons_append, List.map_cons, Linked] at hlk_x
          simp only [List.cons_append, PairsLinked] at hpl_x
          exact ⟨hre_x.1, ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
            (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))⟩
  exact haux none pre hre hlinked hpairs hpt

end TcpLayerTopDataGeneralGoReadsReopens
