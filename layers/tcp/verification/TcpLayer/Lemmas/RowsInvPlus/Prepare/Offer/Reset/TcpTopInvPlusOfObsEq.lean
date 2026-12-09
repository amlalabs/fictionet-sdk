import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.OweWithTs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section ResetLifecycle
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopRowsInvPlusPrepare: offer_reset and the offer tail's reset or quiet case -/

/-- Transfer `TcpTopInvPlus` across `TcpObsEq`. -/
theorem tcpTopInvPlus_of_obsEq {a b : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem a b)
    (H : TcpTopInvPlus mem laws config key b l h) :
    TcpTopInvPlus mem laws config key a l h := by
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := H.witness
  obtain ⟨relA, rowsA, nbA, dueA⟩ :=
    TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus hobs H.toRel hR hRows hNB hDue
  exact ⟨relA.kept, relA.clock_inv, relA.host_queue, ⟨cs, hR, rowsA, nbA, dueA⟩,
    relA.no_wire_close, relA.no_rtt_cleared, relA.open_first⟩

private theorem mem_of_mem_eraseFirstAbort_local (nm : Nat) :
    ∀ (l : List (Nat × QueuedReply)) (p : Nat × QueuedReply),
      p ∈ eraseFirstAbort nm l → p ∈ l
  | [], _, hp => by cases hp
  | q :: qs, p, hp => by
    unfold eraseFirstAbort at hp
    by_cases hq : (q.1 == nm) = true
    · simp only [hq, ↓reduceIte] at hp; exact List.mem_cons_of_mem q hp
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem q (mem_of_mem_eraseFirstAbort_local nm qs p hp)

theorem eraseFirstAbort_nodup_local (nm : Nat) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup →
      ((eraseFirstAbort nm l).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (n, e) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases h : (n == nm) = true
    · simp only [h, ↓reduceIte]; exact hnd.2
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, eraseFirstAbort_nodup_local nm rest hnd.2⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
      exact List.mem_map.2 ⟨p, mem_of_mem_eraseFirstAbort_local nm rest p hp, rfl⟩

theorem mem_eraseFirstAbort_iff_local (nm : Nat) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup →
      ∀ nm' e, (nm', e) ∈ eraseFirstAbort nm l ↔ (nm', e) ∈ l ∧ nm' ≠ nm
  | [], _, _, _ => by simp [eraseFirstAbort]
  | (n, e0) :: rest, hnd, nm', e => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases h : (n == nm) = true
    · have hneq : n = nm := by simpa using h
      subst hneq
      simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · intro hmem
        refine ⟨Or.inr hmem, fun heq => hnd.1 ?_⟩
        subst heq; exact List.mem_map.2 ⟨(nm', e), hmem, rfl⟩
      · rintro ⟨hmem | hmem, hne⟩
        · cases hmem; exact absurd rfl hne
        · exact hmem
    · have hne_n : n ≠ nm := by simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [mem_eraseFirstAbort_iff_local nm rest hnd.2 nm' e]
      constructor
      · rintro (heq | ⟨hmem, hne⟩)
        · cases heq; exact ⟨Or.inl rfl, hne_n⟩
        · exact ⟨Or.inr hmem, hne⟩
      · rintro ⟨heq | hmem, hne⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hmem, hne⟩

theorem find_aborts_of_mem_nodup_local (nm : Nat) (e : QueuedReply) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup → (nm, e) ∈ l →
      l.find? (fun p => p.1 == nm) = some (nm, e)
  | [], _, hmem => by cases hmem
  | (n, e0) :: rest, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    rcases List.mem_cons.1 hmem with heq | hrest
    · cases heq; simp
    · have hne : n ≠ nm := fun heq => by
        subst heq; exact hnd.1 (List.mem_map.2 ⟨(n, e), hrest, rfl⟩)
      have hb : (n == nm) = false := by simp [hne]
      simp only [hb]
      exact find_aborts_of_mem_nodup_local nm e rest hnd.2 hrest

theorem owe_with_reset_exact_local
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let cap := ((owedLaw laws).view s.owed).length
    let idx := (s.owed_start.val + s.owed_len.val) % cap
    ∃ s2, Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 ∧
      s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.turn = s.turn ∧
      s2.key = s.key ∧ s2.reports_owed = s.reports_owed ∧ s2.advice_owed = s.advice_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.owed_start = s.owed_start ∧
      s2.owed_len.val = s.owed_len.val + 1 ∧
      ((owedLaw laws).view s2.owed).length = cap ∧
      ∀ j, j < cap →
        ((owedLaw laws).view s2.owed).val[j]? =
          if j = idx then some (abortResetOwed ends sq tos hop ts_present ts_val ts_ecr)
          else ((owedLaw laws).view s.owed).val[j]? := by
  set cap := ((owedLaw laws).view s.owed).length
  set idx := (s.owed_start.val + s.owed_len.val) % cap
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  have hlen_places : (Slice.len ((owedLaw laws).view s.owed)).val = cap := Slice.len_val _
  have hnge : ¬ (s.owed_len ≥ Slice.len ((owedLaw laws).view s.owed)) := by
    intro hge; have : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hge; omega
  obtain ⟨at_, hat, hatv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by scalar_tac))
  have hat1_ex : ∃ at1 : Usize,
      (if at_ ≥ Slice.len ((owedLaw laws).view s.owed)
        then at_ - Slice.len ((owedLaw laws).view s.owed) else ok at_) = ok at1 ∧
      at1.val = idx := by
    by_cases hge : at_ ≥ Slice.len ((owedLaw laws).view s.owed)
    · have hgev : cap ≤ at_.val := by rw [← hlen_places]; exact hge
      obtain ⟨d, hd, _⟩ :=
        ok_of_spec (UScalar.sub_spec (x := at_) (y := Slice.len ((owedLaw laws).view s.owed)) (by omega))
      have hdv : d.val = at_.val - (Slice.len ((owedLaw laws).view s.owed)).val :=
        (TcpLayerScoreboard.sub_ok _ _ d hd).2
      refine ⟨d, by simp only [hge, ↓reduceIte, hd], ?_⟩
      rw [hdv, hlen_places, hatv]
      have hlt2 : s.owed_start.val + s.owed_len.val < 2 * cap := by omega
      have hmod : (s.owed_start.val + s.owed_len.val) % cap =
          s.owed_start.val + s.owed_len.val - cap := by
        have h1 : (s.owed_start.val + s.owed_len.val - cap) % cap =
            s.owed_start.val + s.owed_len.val - cap := Nat.mod_eq_of_lt (by omega)
        have h2 : s.owed_start.val + s.owed_len.val =
            (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
        conv_lhs => rw [h2, Nat.add_mod_right, h1]
      exact hmod.symm
    · have hltv : at_.val < cap := by
        have : ¬ (Slice.len ((owedLaw laws).view s.owed)).val ≤ at_.val := hge; omega
      refine ⟨at_, by simp only [hge, ↓reduceIte], ?_⟩
      rw [hatv]; exact (Nat.mod_eq_of_lt (by omega)).symm
  obtain ⟨at1, hat1, hat1v⟩ := hat1_ex
  have hat1_lt : at1.val < ((owedLaw laws).view s.owed).length := by
    rw [hat1v]; exact Nat.mod_lt _ (by omega)
  let item : Owed := abortResetOwed ends sq tos hop ts_present ts_val ts_ecr
  obtain ⟨places1, hupd, hupd_eq⟩ :=
    ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
  have hlen1 : places1.length = cap := by rw [hupd_eq]; simp [Slice.length, cap]
  obtain ⟨i, hi, hiv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  have hiv' : i.val = s.owed_len.val + 1 := by simpa using hiv
  let s2 : Tcp M Bf Rn Rw Ow := { s with owed := back places1, owed_len := i }
  have howe : Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 :=
    (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_present ts_val ts_ecr _).mpr
      (.reset (r := (true, s2)) rfl
        (.queued hmut (show s.owed_len < Slice.len ((owedLaw laws).view s.owed) from
          (show s.owed_len.val < (Slice.len ((owedLaw laws).view s.owed)).val by
            have := hnge; simp only [ge_iff_le, not_le] at this; exact this)) hat (by unfold TcpEffect.wrapAt; exact hat1) hupd hi))
  refine ⟨s2, howe, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hiv', ?_, ?_⟩
  · change ((owedLaw laws).view (back places1)).length = cap
    rw [hback places1 hlen1]; exact hlen1
  · intro j hj
    change ((owedLaw laws).view (back places1)).val[j]? = _
    rw [hback places1 hlen1, hupd_eq, Slice.set_val_eq]
    by_cases hjeq : j = (s.owed_start.val + s.owed_len.val) % cap
    · simp only [hjeq, ↓reduceIte]
      have hat1v' : at1.val = (s.owed_start.val + s.owed_len.val) % cap := hat1v
      rw [← hat1v']
      exact List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)
    · simp only [hjeq, ↓reduceIte]
      have hat1v' : at1.val = (s.owed_start.val + s.owed_len.val) % cap := hat1v
      exact List.getElem?_set_ne (by rw [hat1v']; exact Ne.symm hjeq)

end ResetLifecycle
end TcpLayerTopRowsInvPlusPrepare
