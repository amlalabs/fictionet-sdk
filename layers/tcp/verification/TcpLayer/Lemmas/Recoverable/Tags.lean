import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.AbortSeg
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Host.Lists

/-! # TcpLayerTopRecoverable: the reclaim, report and sent tags and entry times from HostReads -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

/-! ## Host-level finisher for live records and master `Recoverable` / `OnTime` theorems -/

section FinishRecords

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

/-- Reclaim entry tag (`pair := none, opens := none`). -/
def reclaimTag (t : Nat) : Tagged Msg :=
  { pair := none, opens := none, ev := .entry (.reclaimed t) }

/-- Report entry tag (`pair := none, opens := none`). -/
def reportTag (t : Nat) (r : Report) : Tagged Msg :=
  { pair := none, opens := none, ev := .entry (.report t r) }

/-- Sent segment tag (`pair := some p, opens := none`). -/
def sentTag (p : Pair Address) (tx : Tx) (m : SendMore) : Tagged Msg :=
  { pair := some p, opens := none, ev := .entry (.sent tx m) }

theorem tagOk_reclaim (p : Pair Address) (t : Nat) : TagOk p (reclaimTag t) := by
  unfold TagOk Fits
  refine ⟨fun _ h => by simp [reclaimTag] at h, fun h => by simp [reclaimTag, Ev.addressed] at h,
    fun _ _ _ h => by simp [reclaimTag, Ev.ends] at h, by simp [reclaimTag, Ev.openCall, OpensOk]⟩

theorem tagOk_report (p : Pair Address) (t : Nat) (r : Report) : TagOk p (reportTag t r) := by
  unfold TagOk Fits
  refine ⟨fun _ h => by simp [reportTag] at h, fun h => by simp [reportTag, Ev.addressed] at h,
    fun _ _ _ h => by simp [reportTag, Ev.ends] at h, by simp [reportTag, Ev.openCall, OpensOk]⟩

theorem tagOk_abortRst (net : Network) (cfg : EndpointConfig) (tr : List (Entry Msg))
    (p : Pair Address) (seqNo : UInt32) (t : Nat) :
    TagOk p (sentTag p (abortTx net p seqNo t) (abortMore cfg tr p)) := by
  unfold TagOk Fits
  refine ⟨fun q hq => by simp [sentTag] at hq; exact hq.symm,
    fun _ => rfl,
    fun lp rp la h => by
      simp only [sentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩,
    by simp [sentTag, Ev.openCall, OpensOk]⟩

/-- Every `Entry` in `entries c.log` of any `c ∈ cs nm` in a `HostReads` has its
timestamp bounded by `t` whenever every host event in `L` has time `≤ t`. -/
theorem entries_time_le_of_hostReads {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {t : Nat} (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    {nm : Nat} (hnm : nm ∈ names L) :
    ∀ c ∈ cs nm, ∀ x ∈ entries c.log, x.time ≤ t := by
  obtain ⟨⟨c0, r0, hcs, -, hcar0⟩, hL, -, hRe, -, hfl, -, -, hOkAll⟩ := hR.1 nm hnm
  have hown_le : ∀ c ∈ cs nm, ∀ x ∈ entries c.own, x.time ≤ t := by
    intro c hc x hx
    have hex : ∃ ev ∈ c.own, ev.time = some x.time := by
      have hgo : ∀ (es : List (Ev Msg)), x ∈ entries es → ∃ ev ∈ es, ev.time = some x.time := by
        intro es
        induction es with
        | nil => intro h; cases h
        | cons a r ih =>
          intro h
          cases a with
          | entry e0 =>
            simp only [entries, List.mem_cons] at h
            rcases h with rfl | hr
            · exact ⟨.entry x, List.mem_cons_self, rfl⟩
            · obtain ⟨ev, hev, ht'⟩ := ih hr
              exact ⟨ev, List.mem_cons_of_mem _ hev, ht'⟩
          | dropped _ _ _ =>
            obtain ⟨ev, hev, ht'⟩ := ih h
            exact ⟨ev, List.mem_cons_of_mem _ hev, ht'⟩
          | reset t0 s err =>
            simp only [entries, List.mem_cons] at h
            rcases h with rfl | hr
            · exact ⟨.reset t0 s err, List.mem_cons_self, rfl⟩
            · obtain ⟨ev, hev, ht'⟩ := ih hr
              exact ⟨ev, List.mem_cons_of_mem _ hev, ht'⟩
      exact hgo c.own hx
    obtain ⟨ev, hev_own, hev_t⟩ := hex
    have hev_flat : ev ∈ ((cs nm).map fun d => d.own).flatten := by
      rw [List.mem_flatten]
      exact ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, hev_own⟩
    rw [← hfl] at hev_flat
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp hev_flat
    exact ht (HostEv.conn nm y) (mem_subLog hy) x.time (by rw [HostEv.time, hye]; exact hev_t)
  have hgo : ∀ (b? : Option (Inc Msg)) (ys : List (Inc Msg)),
      (∀ b, b? = some b → ∀ x ∈ entries b.log, x.time ≤ t) →
      (∀ c ∈ ys, c ∈ cs nm) →
      Linked (b?.map Inc.toConn) (ys.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm ys →
      (∀ a r, ys = a :: r → ∀ x ∈ entries a.carried, x.time ≤ t) →
      ∀ c ∈ ys, ∀ x ∈ entries c.log, x.time ≤ t := by
    intro b? ys
    induction ys generalizing b? with
    | nil => intro _ _ _ _ _ _ hc; cases hc
    | cons a rest ih =>
      intro hb hsub hLy hRey hcar_a
      have ha_mem := hsub a List.mem_cons_self
      have ha_log : ∀ x ∈ entries a.log, x.time ≤ t := by
        intro x hx
        unfold Conn.log at hx
        rw [entries_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hcar_a a rest rfl x h1
        · exact hown_le a ha_mem x h2
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact ha_log
      · cases rest with
        | nil => cases hcr
        | cons d rest' =>
          refine ih (some a) (fun b hb' => by cases hb'; exact ha_log)
            (fun e he => hsub e (List.mem_cons_of_mem _ he)) hLy.2 hRey.2 ?_ c hcr
          intro a' r' heq x hx
          cases heq
          have hfol := hLy.1.2.2
          rw [show d.toConn.start = d.start from rfl] at hfol
          cases hds : d.start with
          | fresh => rw [hds] at hfol; rw [hfol] at hx; cases hx
          | listen =>
            rw [hds] at hfol; rw [hfol] at hx
            have hsub_sp : x ∈ entries a.log := by
              unfold listenCarried startPrefix at hx
              rw [entries_append, List.mem_append] at hx
              rcases hx with h1 | h2
              · have h1' : a.log = a.log.take (((List.range (a.log.length + 1)).filter fun n =>
                    phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0) ++
                    a.log.drop (((List.range (a.log.length + 1)).filter fun n =>
                    phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0) :=
                  (List.take_append_drop _ _).symm
                rw [h1', entries_append]; exact List.mem_append_left _ h1
              · have hgo_ent : ∀ (es : List (Ev Msg)), x ∈ entries es → ∃ ev ∈ es, x ∈ entries [ev] := by
                  intro es
                  induction es with
                  | nil => intro h; cases h
                  | cons u v ihv =>
                    intro h
                    rw [show u :: v = [u] ++ v from rfl, entries_append, List.mem_append] at h
                    rcases h with h1 | h2
                    · exact ⟨u, List.mem_cons_self, h1⟩
                    · obtain ⟨ev, hev, hx'⟩ := ihv h2
                      exact ⟨ev, List.mem_cons_of_mem _ hev, hx'⟩
                obtain ⟨ev, hev, hx'⟩ := hgo_ent _ h2
                have hev_log : ev ∈ a.log := List.mem_of_mem_drop (List.mem_filter.mp hev).1
                obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hev_log
                rw [hsp, entries_append, show ev :: l2 = [ev] ++ l2 from rfl, entries_append]
                exact List.mem_append_right _ (List.mem_append_left _ hx')
            exact ha_log x hsub_sp
          | reopened =>
            rw [hds] at hfol
            obtain ⟨x0, y0, m0, ha_gl, hcar_d⟩ := hfol
            obtain ⟨net_a, hnet_a, -, -⟩ := hOkAll a ha_mem
            have hrop := hRey.1 hds net_a hnet_a
            obtain ⟨x', y', tl', hx', -, hop, ht1, -, -⟩ := hrop.2.2.1
            have hye : y' = y0 := by
              have hd_p : d.proto = .received y0 :: proj (entries d.own) := by
                unfold Conn.proto Conn.log
                rw [hcar_d.2, entries_append, Uniq.proj_append, reopenCarried_proj]
                rfl
              rw [hd_p] at hop; cases hop; rfl
            subst hye
            rw [hcar_d.2, reopenCarried, entries_append, List.mem_append] at hx
            rcases hx with hx | hx
            · exact ha_log x (mem_entries_settingsCarried hx)
            · simp only [entries, List.mem_singleton] at hx
              subst hx
              have hx'_t := Uniq.proto_event_time_le hR ht hnm ha_mem (List.mem_of_getLast? hx')
              simpa [Entry.time, Event.time, ht1] using hx'_t
          | resumed =>
            rw [hds] at hfol
            obtain ⟨b_c, hb_eq, hcar_d, -⟩ := hfol
            cases b? with
            | none => simp at hb_eq
            | some b =>
              simp only [Option.map_some, Option.some.injEq] at hb_eq
              subst hb_eq
              rw [hcar_d, resumeCarried, entries_append, List.mem_append] at hx
              rcases hx with hx | hx
              · exact hb b rfl x (entries_mem_mono (fun _ he => List.mem_of_mem_dropLast he) hx)
              · exact ha_log x (entries_mem_mono
                  (fun e he => List.mem_append_right a.carried he) (mem_entries_settingsCarried hx))
  exact hgo none (cs nm) (fun _ h => by cases h) (fun _ h => h) hL hRe
    (fun a r heq x hx => by rw [hcs] at heq; cases heq; rw [hcar0] at hx; cases hx)

end FinishRecords

end TcpLayerTopRecoverable
