import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.OpensFrame

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOnTime

/-! ## Cleaning a `HostReads` witness outside `names log` -/

theorem hostReads_clean {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies) :
    HostReads cfgOf secret tolPpm cfg log (fun n => if n ∈ names log then cs n else []) cookies := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, htoL, hpw⟩ := hreads
  set cs' : Nat → List (Inc M) := fun n => if n ∈ names log then cs n else []
  have hrec_mem : ∀ k n, n ∈ names log → recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k n hn; simp [recordAt, cs', hn]
  have hrec_nmem : ∀ k n, n ∉ names log → recordAt cs' (log.take k) n = ⟨[], []⟩ := by
    intro k n hn; simp [recordAt, stateOf, current, cs', hn]
  have hheld : ∀ k, held cs' (log.take k) = held cs (log.take k) := by
    intro k
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n hn
      rw [hrec_mem k n (mem_names_take hn)]
    · apply List.flatMap_congr; intro n hn
      rw [hrec_mem k n (mem_names_take hn)]
  have keptName (nm : Nat) (named : nm ∈ names log) : cs' nm = cs nm :=
    ite_eq_left named
  have handoffs : HandOffsOk log cs' := by
    intro i nm x t atClose closes
    obtain ⟨c, evs, currentRead, waiting, successor⟩ := hpw.2.1 i nm x t atClose closes
    refine ⟨c, evs, ?_, ?_, ?_⟩
    · rwa [keptName nm (mem_names_of_getElem?_conn atClose)]
    · rwa [hheld]
    · intro present
      obtain ⟨next, tag, r, m, different, atReceive, receives, pair, time, fresh, floor⟩ := successor present
      refine ⟨next, tag, r, m, different, atReceive, receives, pair, time, fresh, ?_⟩
      rw [keptName next (mem_names_of_getElem?_conn atReceive)]
      exact floor
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpw.1, handoffs,
    TcpLayerCookie.cookieOpensOk_congr hpw.2.2 (fun i _ n named => hrec_mem i n (mem_names_take named))⟩
  · intro nm hnm
    have unchanged := keptName nm hnm
    have stale := recReads_congr_staleOffer (s₂ := hostStaleOffer log cs' nm) (fun _ _ _ _ _ _ _ =>
      hostStaleOffer_congr unchanged.symm (fun i _ recordId named => by
        have same := keptName recordId (mem_names_take named)
        exact ⟨congrArg (·.listening) (hrec_mem i recordId (mem_names_take named)).symm,
          by simp only [tsForNewAt, same]⟩)) (hrecs nm hnm)
    rw [unchanged]
    refine recReads_replace_handedOff (fun c member cleared => ?_) stale
    have exactRead := hostHandedOff_append_same (suf := []) unchanged
      (fun _ _ _ _ _ _ _ atReceive => by
        rw [List.append_nil] at atReceive
        exact (List.getElem?_eq_some_iff.mp atReceive).1)
      (fun _ donor _ _ _ atClose _ => by rw [keptName donor (mem_names_of_getElem?_conn atClose)])
      (fun i _ recordId named => congrArg (·.listening) (hrec_mem i recordId (mem_names_take named)))
      c (unchanged.symm ▸ member)
    rw [List.append_nil] at exactRead
    exact exactRead.symm.trans cleared
  · intro i e hi
    have hev0 := hev_all i e hi
    cases e with
    | conn nm x =>
      have hmem := mem_names_of_getElem?_conn hi
      rcases x with ⟨xp, xo, xev⟩
      unfold EvOk at hev0 ⊢; dsimp only at hev0 ⊢
      cases xev with
      | entry ent =>
        cases ent with
        | received r m =>
          cases xp with
          | none => exact hev0
          | some p =>
            obtain ⟨w, hd, hh, hl⟩ := hev0
            refine ⟨w, by rwa [hheld], ?_, hl⟩
            cases w with
            | tcb q => unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem]
            | listen l => unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem]
            | _ => exact hh
        | icmp t ie =>
          obtain ⟨p, h1, h2, hh, h3⟩ := hev0
          exact ⟨p, h1, h2, by unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem], h3⟩
        | wire event =>
          cases event with
          | closed t cause =>
            cases cause with
            | hardIcmp passive => simpa only [HardIcmpCloseOk, cs', hmem, ↓reduceIte] using hev0
            | _ => trivial
          | _ => trivial
        | _ => exact hev0
      | dropped _ _ _ =>
        cases xp with
        | none => exact hev0
        | some p => unfold Holds at hev0 ⊢; rwa [hrec_mem i nm hmem]
      | reset _ _ _ =>
        cases xp with
        | none => exact hev0
        | some p => unfold Holds at hev0 ⊢; rwa [hrec_mem i nm hmem]
      | rebuilt _ => exact hev0
    | closed t a r => unfold EvOk at hev0 ⊢; rwa [hheld]
    | listen t nm a r =>
      unfold EvOk at hev0 ⊢
      obtain ⟨h1, h2, h3, l, hd, hh, hok⟩ := hev0
      have hmem : nm ∈ names log := by
        apply mem_names_take (i := i)
        unfold Holds recordAt stateOf at hh
        cases hc : current (cs nm) (subLog nm (log.take i)).length with
        | none => rw [hc] at hh; simp at hh
        | some p =>
          rcases p with ⟨c, lv⟩
          rw [hc] at hh; dsimp only at hh
          split at hh
          · simp at hh
          · split at hh
            · cases haw : awaitsAt nm (log.take i) with
              | none =>
                rw [haw] at hh
                split at hh
                · simp at hh
                · split at hh <;> simp at hh
              | some w => exact mem_names_of_awaitsAt_some haw
            · simp at hh
      refine ⟨h1, h2, h3, l, by rwa [hheld], by unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem], ?_⟩
      simpa only [tsForNewAt, cs', hmem, ↓reduceIte] using hok
    | ignored t a => unfold EvOk at hev0 ⊢; rwa [hheld]
    | discarded _ _ _ _ _ => exact hev0
    | refused _ _ _ _ => exact hev0
    | cookie t a r =>
      unfold EvOk at hev0 ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hev0
      have hk : kept cs' (log.take i) = kept cs (log.take i) :=
        TcpLayerCookie.kept_eq_of_current (fun n named => by rw [keptName n (mem_names_take named)])
      exact ⟨h1, h2, h3, h4, by rwa [hheld], by rwa [hheld], by rwa [hk], h8⟩
    | cookieHeld t a =>
      unfold EvOk at hev0 ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hev0
      have hk : kept cs' (log.take i) = kept cs (log.take i) :=
        TcpLayerCookie.kept_eq_of_current (fun n named => by rw [keptName n (mem_names_take named)])
      exact ⟨h1, h2, h3, by rwa [hheld], by rwa [hheld], by rwa [hk], h7⟩
    | dropped t a why =>
      cases why with
      | mappedSyn =>
        unfold EvOk at hev0 ⊢
        have hk : kept cs' (log.take i) = kept cs (log.take i) :=
          TcpLayerCookie.kept_eq_of_current (fun n named => by rw [keptName n (mem_names_take named)])
        rw [hheld, hk]
        exact hev0
  · refine ⟨hopen_ok.1, fun i t0 l la hi => ?_⟩
    obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
    have hmem : nm ∈ names log := mem_names_take hnm
    exact ⟨nm, hnm, c, evs, by simp only [cs', hmem, ↓reduceIte]; exact hcur, hend, hns, hnr, hdisj⟩
  · intro i nm₁ nm₂ p hne hp1
    by_cases h1 : nm₁ ∈ names log
    · rw [hrec_mem i nm₁ h1] at hp1
      by_cases h2 : nm₂ ∈ names log
      · rw [hrec_mem i nm₂ h2]
        exact huniq_all i nm₁ nm₂ p hne hp1
      · rw [hrec_nmem i nm₂ h2]; simp
    · rw [hrec_nmem i nm₁ h1] at hp1; simp at hp1
  · intro i nm x t0 l b r p hi hx hp nm' hne
    have hmem := mem_names_of_getElem?_conn hi
    simp only [cs', hmem, ↓reduceIte] at hp
    by_cases h2 : nm' ∈ names log
    · rw [hrec_mem i nm' h2]
      exact hact_all i nm x t0 l b r p hi hx hp nm' hne
    · rw [hrec_nmem i nm' h2]; simp
  · exact TcpLayerTopFrameToListen.toListenOk_same htoL (fun _ hn => hn)
      (fun n hn => by simp only [cs', hn, ↓reduceIte])

end TcpLayerTopHandshakeOnTime
