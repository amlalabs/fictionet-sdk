import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore
open TcpLayerAcceptable (lifted dist)
open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! # TcpLayerTopDataArriveRfcCore: the TcpTopRel, At and OnTime step for a non-process open-row arrival -/

/-- Before the peer's SYN is taken the phase is `.start` or `.synSent`. -/
theorem peerSyn_none_of_phase {a : Agreed} {p : List Event}
    (hph : phase a p = .synSent ∨ phase a p = .start) : (peerSyn p).isSome = true → False := by
  intro hps
  unfold phase at hph
  simp only [hps, Bool.true_and] at hph
  split_ifs at hph <;> simp at hph

/-! ## Master `TcpTopRel` + `At` + `OnTime` step for non-process open-row arrivals -/

theorem incReopens_snoc_last_nonProcess {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Msg)} {last : Inc Msg} {x : Rx} {m : RecvMore}
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [last]))
    (hlk : Linked none ((init ++ [last]).map Inc.toConn))
    (hpl : PairsLinked (init ++ [last]))
    (hact : IsNonProcessReply x.d.action)
    (hvalid' : ∀ net, network last.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm last.agreed (last.proto ++ [.received x]))
    (htime_prev : ∀ prev ∈ init, ∀ e0, prev.proto.getLast? = some e0 → e0.time ≤ x.t) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]) := by
  have hne := isNonProcessReply_ne_process hact
  have hne_tl : x.d.action ≠ .toListen := by rcases hact with h | h <;> simp [h]
  let last' : Inc Msg := { last with own := last.own ++ [.entry (.received x m)] }
  have hproto_eq : last'.proto = last.proto ++ [.received x] := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
      proj (entries (last.carried ++ last.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
  have hown_eq : proj (entries last'.own) = proj (entries last.own) ++ [.received x] := by
    show proj (entries (last.own ++ [.entry (.received x m)])) = _
    rw [entries_snoc_entry, proj_snoc_received]
  -- Walk `init` cleanly down to length 0, 1, 2:
  have hwalk : ∀ (before : Option (Conn Msg)) (xs : List (Inc Msg)),
      IncReopens cfgOf secret tolPpm (xs ++ [last]) →
      Linked before ((xs ++ [last]).map Inc.toConn) →
      PairsLinked (xs ++ [last]) →
      (∀ prev ∈ xs, ∀ e0, prev.proto.getLast? = some e0 → e0.time ≤ x.t) →
      IncReopens cfgOf secret tolPpm (xs ++ [last']) := by
    intro before xs
    induction xs generalizing before with
    | nil => intro _ _ _ _; trivial
    | cons a t ih =>
      intro hr hl hp ht
      cases t with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hr hl hp ⊢
        refine ⟨fun hs net hnet => ?_, trivial⟩
        have hpair_eq : last.pair = a.pair := by
          rcases hp.1 with h1 | ⟨h1 | h1, _⟩
          · exact h1
          · rw [hs] at h1; cases h1
          · rw [hs] at h1; cases h1
        obtain ⟨hv1, _, ⟨xr, yr, tail, hgl_a, hlast_p, ht_y, hbs_y, har_y⟩, hisn, _, hTie⟩ := hr.1 hs net hnet
        refine ⟨hv1, ?_, ⟨xr, yr, tail ++ [.received x], hgl_a, hlast_p, ?_, hbs_y, har_y⟩, ?_, ?_, hTie⟩
        · rw [hproto_eq]; exact hvalid' net (by rw [hpair_eq]; exact hnet)
        · rw [hproto_eq, ht_y]; simp
        · intro iss hiss
          rw [hproto_eq, sndState_snoc_nonProcess _ _ _ hne] at hiss
          exact hisn iss hiss
        · rintro (⟨z, hz, hztl⟩ | ⟨t0, hcl⟩)
          · rw [hproto_eq] at hz; simp at hz; subst hz
            exact absurd hztl hne_tl
          · rw [hproto_eq] at hcl; simp at hcl
      | cons b t' =>
        cases t' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hr hl hp ⊢
          refine ⟨fun hs net hnet => ?_, ?_⟩
          · obtain ⟨hv1, hv2, hhead, hisn, htl, hTie⟩ := hr.1 hs net hnet
            by_cases hres : last.start.isResumed = true
            · obtain ⟨r_flag, hr_eq⟩ : ∃ r, last.start = .resumed r := by
                cases hs0 : last.start <;> simp [Start.isResumed, hs0] at hres ⊢
              have hpair_ab : b.pair = a.pair := by
                rcases hp.1 with h1 | ⟨h1 | h1, _⟩
                · exact h1
                · rw [hs] at h1; cases h1
                · rw [hs] at h1; cases h1
              have hpair_bl : last.pair = b.pair := by
                rcases hp.2.1 with h1 | ⟨h1 | h1, _⟩
                · exact h1
                · rw [hr_eq] at h1; cases h1
                · rw [hr_eq] at h1; cases h1
              have hfol_l : Follows (some a.toConn) b.toConn last.toConn := hl.2.1
              have hcar_l : last.carried = resumeCarried a.log b.own ∧ last.agreed = a.agreed := by
                obtain ⟨_, _, hmatch⟩ := hfol_l
                rw [show last.toConn.start = .resumed r_flag from hr_eq] at hmatch
                obtain ⟨b0, hb0, hcar, hag, -⟩ := hmatch
                obtain rfl := Option.some.inj hb0
                exact ⟨hcar, hag⟩
              have hfol_b : Follows before a.toConn b.toConn := hl.1
              have ha_drop : proj (entries a.log.dropLast) = a.proto.dropLast := by
                obtain ⟨_, _, hmb⟩ := hfol_b
                rw [show b.toConn.start = .reopened from hs] at hmb
                obtain ⟨xr, _, mr, hgl_a, _⟩ := hmb
                have hne_a : a.log ≠ [] := by intro h0; rw [h0] at hgl_a; simp at hgl_a
                have hsp : a.log = a.log.dropLast ++ [.entry (.received xr mr)] := by
                  have h1 := List.dropLast_append_getLast hne_a
                  have h2 := List.getLast?_eq_some_getLast hne_a
                  rw [hgl_a] at h2
                  have hlast_eq := Option.some.inj h2
                  rw [hlast_eq]; exact h1.symm
                have hp_sp : a.proto = proj (entries a.log.dropLast) ++ [.received xr] := by
                  show proj (entries a.log) = _
                  conv_lhs => rw [hsp, entries_snoc_entry, proj_snoc_received]
                rw [hp_sp, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
              have hres_eq : proj (entries (resumedOwn [last'.toConn])) = proj (entries last.own) ++ [.received x] := by
                simp only [resumedOwn, show last'.toConn.start.isResumed = true from hres, ↓reduceIte]
                exact hown_eq
              simp only [List.map_cons, List.map_nil]
              rw [hres_eq]
              refine ⟨hv1, hv2, hhead, hisn, fun hzb => ⟨?_, ?_⟩, hTie⟩
              · have htot : a.proto.dropLast ++ (proj (entries last.own) ++ [.received x]) = last.proto ++ [.received x] := by
                  have carriedProjection : proj (entries last.carried) = a.proto.dropLast := by
                    rw [hcar_l.1, resumeCarried_proj, ha_drop]
                  rw [← List.append_assoc, ← carriedProjection]
                  show proj (entries last.carried) ++ proj (entries last.own) ++ [.received x] =
                    proj (entries (last.carried ++ last.own)) ++ [.received x]
                  rw [entries_append, proj_append]
                rw [htot, ← hcar_l.2]
                exact hvalid' net (by rw [hpair_bl, hpair_ab]; exact hnet)
              · intro last_b hglb e he
                rcases List.mem_append.mp he with he | he
                · have hres0 : proj (entries (resumedOwn [last.toConn])) = proj (entries last.own) := by
                    simp only [resumedOwn, show last.toConn.start.isResumed = true from hres, ↓reduceIte]
                  exact (htl hzb).2 last_b hglb e (by simp only [List.map_cons, List.map_nil, hres0]; exact he)
                · simp only [List.mem_singleton] at he; subst he
                  exact ht b (by simp) last_b hglb
            · have hres_eq : resumedOwn [last'.toConn] = resumedOwn [last.toConn] := by
                simp [resumedOwn, show last'.toConn.start.isResumed = false from Bool.eq_false_iff.mpr hres,
                  show last.toConn.start.isResumed = false from Bool.eq_false_iff.mpr hres]
              simp only [List.map_cons, List.map_nil]
              rw [hres_eq]; exact hr.1 hs net hnet
          · exact ih (some a.toConn) hr.2 hl.2 hp.2 (fun prev hprev => ht prev (List.mem_cons_of_mem _ hprev))
        | cons c t'' =>
          simp only [List.cons_append] at hr hl hp ⊢
          refine ⟨hr.1, ih (some a.toConn) hr.2 hl.2 hp.2 (fun prev hprev => ht prev (List.mem_cons_of_mem _ hprev))⟩
  exact hwalk none init hreop hlk hpl htime_prev

end TcpLayerTopDataArriveRfcCore
