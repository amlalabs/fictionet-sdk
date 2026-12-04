import RfcFormTcpCalls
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

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOnTime

/-! ## Cleaning a `HostReads` witness outside `names log` -/

theorem hostReads_clean {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs) :
    HostReads cfgOf secret tolPpm cfg log (fun n => if n ∈ names log then cs n else []) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisU, htoL, hpw⟩ := hreads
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpw⟩
  · intro nm hnm; simp only [cs', hnm, ↓reduceIte]; exact hrecs nm hnm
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
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hn1 : n1 ∈ names log
    · by_cases hn2 : n2 ∈ names log
      · rw [hrec_mem i n1 hn1] at h1; rw [hrec_mem i n2 hn2] at h2
        exact hlisU i n1 n2 aw1 aw2 hne h1 h2
      · rw [hrec_nmem i n2 hn2] at h2; cases h2
    · rw [hrec_nmem i n1 hn1] at h1; cases h1
  · intro n hn idx c hget hend hns
    have hcs : cs' n = cs n := by simp [cs', hn]
    rw [hcs] at hget ⊢
    have h0 := htoL n hn idx c hget hend hns
    dsimp only at h0 ⊢
    obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log
      (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
    rw [htk] at h0 ⊢
    have hbe : ((∃ aw, awaitsAt n (log.take m) = some aw ∧ otherListenerAt cs' (log.take m) n aw) ↔
        (∃ aw, awaitsAt n (log.take m) = some aw ∧ otherListenerAt cs (log.take m) n aw)) := by
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_mem m nm' (mem_names_take hnm')], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_mem m nm' (mem_names_take hnm')], hov⟩
    cases h2 : (cs n)[idx + 1]? with
    | none => rw [h2] at h0; exact hbe.mpr h0
    | some d =>
      rw [h2] at h0
      exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩

end TcpLayerTopHandshakeOnTime
