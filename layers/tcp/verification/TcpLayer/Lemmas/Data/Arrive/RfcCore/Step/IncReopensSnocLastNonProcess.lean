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
              have follows : Follows (some a.toConn) b.toConn last.toConn := hl.2.1
              have impossible := follows.2.2
              rw [show last.toConn.start = .resumed r_flag from hr_eq] at impossible
              exact impossible.elim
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
