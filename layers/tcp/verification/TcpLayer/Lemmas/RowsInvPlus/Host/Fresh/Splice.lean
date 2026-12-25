import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.OnTime.HostReadsClean
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusHost: TcpTopInvPlus after splicing in a fresh opened row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section OpenCalls

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A name the host log has not used takes no TIME-WAIT hand-off with its first event:
the record's only log starts with nothing carried, so it is not a listener's. -/
theorem hostHandedOff_fresh_false {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {tg : Tagged Msg} {inc : Inc Msg} (fresh : nm ∉ names L) (records : cs nm = [inc])
    (carried : inc.carried = []) (c : Inc Msg) :
    hostHandedOff (L ++ [.conn nm tg]) cs nm c = false := by
  cases handed : hostHandedOff (L ++ [.conn nm tg]) cs nm c
  · rfl
  · exfalso
    obtain ⟨present, all⟩ := hostHandedOff_eq_true_iff.mp handed
    obtain ⟨prior, member⟩ := List.exists_mem_of_ne_nil _ present
    obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp (all prior member)
    have bound := receipt.hasRecipient
    rw [List.length_append, List.length_singleton] at bound
    have offset := receipt.offset
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ bound),
      TcpLayerTopHandshakeHostLog.subLog_eq_nil_of_not_mem_names
        (fun inTake => fresh (TcpLayerTopHandshakeHostLog.mem_names_take inTake))] at offset
    have zero : prior + receipt.ownIndex = 0 := by
      simp only [List.length_nil] at offset
      omega
    have read := receipt.listenerCurrent
    rw [records, zero] at read
    simp only [current, List.take_zero, List.append_nil, Option.some.injEq, Prod.mk.injEq] at read
    have listening := receipt.listenerPassivelyOpen
    rw [← read.2, carried] at listening
    simp [listens, lastCall, entries] at listening

/-- **Fresh-open witness splice**: given `H : TcpTopInvPlus ... s l h` (witness `cs`)
and a plain `hRel' : TcpTopRel ... s' (l ++ [ev]) h'` (witness `cs_rel'`) for a fresh
single-slot open (`ev = .host (.conn nm' tg)`, `nm' ∉ names (toHostLog l)`, slot `at_`
replaces `.Closed` `row` with `row'` where `slotRecordId at_ row' = nm'`, and `cs_rel' nm' = [inc']`),
splicing `cs_comb n := if n = nm' then [inc'] else cs n` lifts `hRel'` to `TcpTopInvPlus`
given `HostReads` on `cs_comb` and `LastRecords` on `(row', [inc'])`. -/
theorem tcpTopInvPlus_of_fresh_open_splice
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h h' : List LayerEv}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {nm' : Nat} {tg : Tagged Msg}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [.host (.conn nm' tg)]) h')
    (hslot : SlotSome mem s at_ row) (hcl : row.state = .Closed)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hid' : slotRecordId at_ row' = nm') (opened : row'.state ≠ .Closed)
    (hfresh : nm' ∉ names (toHostLog l))
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hnot_open_other : ∀ n, n ≠ nm' → awaitsAt n (toHostLog l ++ [.conn nm' tg]) = awaitsAt n (toHostLog l))
    (hsplice : ∀ cs cs_rel',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
        (fun n => if n ∈ names (toHostLog l) then cs n else []) (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.host (.conn nm' tg)])) cs_rel' (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s' cs_rel' (l ++ [.host (.conn nm' tg)]) →
      ∃ inc', cs_rel' nm' = [inc'] ∧
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ [.host (.conn nm' tg)]))
          (fun n => if n = nm' then [inc'] else if n ∈ names (toHostLog l) then cs n else []) (tcpCookieTags cookieKey) ∧
        LastRecords deviceMtu (runsLaw laws) row' [inc']) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [.host (.conn nm' tg)]) h' := by
  let ev : CallsEv Msg := .host (.conn nm' tg)
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  obtain ⟨cs_rel', hR_rel', hRows_rel', hNB_rel', hDue_rel'⟩ := hRel'.witness
  have hR_clean : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      (fun n => if n ∈ names (toHostLog l) then cs n else []) (tcpCookieTags cookieKey) :=
    TcpLayerTopHandshakeOnTime.hostReads_clean hR
  obtain ⟨inc', hcs_rel'_nm, hR_comb, hlast_new⟩ := hsplice cs cs_rel' hR_clean hRows hR_rel' hRows_rel'
  let cs_comb : Nat → List (Inc Msg) := fun n =>
    if n = nm' then [inc'] else if n ∈ names (toHostLog l) then cs n else []
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm' tg] := by rw [toHostLog_append]; rfl
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj
    obtain ⟨n_cnt, hcnt_s, hat_lt, _⟩ := hslot
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hcnt, hcnt_s] at hn'; obtain rfl := ok_inj hn'
      rw [hrow j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr')⟩
      · simp only [hj, ↓reduceIte] at hr'; exact Or.inr ⟨hj, n_cnt, hcnt_s, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hj, n', hn', hjlt, hr'⟩)
      · exact ⟨n_cnt, hcnt.trans hcnt_s, hat_lt, by rw [hrow at_]; simp⟩
      · exact ⟨n', hcnt.trans hn', hjlt, by rw [hrow j]; simp [hj, hr']⟩
  have hslot_at' : SlotSome mem s' at_ row' := (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩)
  have hother_ne : ∀ j rj, j ≠ at_ → slotRecordId j rj ≠ nm' := fun j rj hja heq =>
    hja (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff (heq.trans hid'.symm))
  have hrm_other : ∀ n r0 c0, n ≠ nm' → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by rw [hthl, TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, hnot_open_other n hne]; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
      passive_binding_sync := by rw [hthl, hnot_open_other n hne]; exact hm.passive_binding_sync
      syn_recv_listen_carried := fun hsr hop => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop
        exact ⟨b1, b2, b3, b4, by rw [hthl, hnot_open_other n hne]; exact b5, b6, b7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm' → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by
        have hm0 := hm.in_names
        rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hm0
        rcases hm0 with hm0 | hm0
        · exact hm0
        · simp only [names, List.mem_singleton] at hm0; exact absurd hm0 hne
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, hnot_open_other n hne] at a4; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
      passive_binding_sync := by have h' := hm.passive_binding_sync; rw [hthl, hnot_open_other n hne] at h'; exact h'
      syn_recv_listen_carried := fun hsr hop => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop
        exact ⟨b1, b2, b3, b4, by rw [hthl, hnot_open_other n hne] at b5; exact b5, b6, b7⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs_comb (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ ActiveRowInc deviceMtu mem laws s' cs_rel' (l ++ [ev]) at_ row' c0) ∨
      (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0) := by
    intro j rj c0 ⟨hsj, hne_j, hlast_j, hrm_j⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
    · rw [hid'] at hlast_j; simp only [cs_comb, ↓reduceIte] at hlast_j
      exact Or.inl ⟨rfl, rfl, hslot_at', hne_j, by rw [hid', hcs_rel'_nm]; exact hlast_j, hrm_j⟩
    · have hne_n := hother_ne j rj hja
      have hrm0 := hrm_other_back _ _ _ hne_n hrm_j
      simp only [cs_comb, hne_n, hrm0.in_names, ↓reduceIte] at hlast_j
      exact Or.inr ⟨hja, hsj0, hne_j, hlast_j, hrm0⟩
  have hRec' : RecordsInv deviceMtu laws s' cs_comb := by
    refine .of ?_ ?_ <;> intro j rj hsj
    rotate_left
    · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
      · exact .of_open opened
      · have old := hRec.ends j rj hsj0
        simp only [cs_comb, hother_ne j rj hja, ↓reduceIte]
        split
        · exact old
        · exact old.of_empty
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
    · rw [hid']; simp only [cs_comb, ↓reduceIte]; exact hlast_new
    · by_cases hft : HasFourTuple rj.state
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, hm, _⟩ := (hRows.slot_wf j rj hsj0).connected hft
        simp only [cs_comb, hother_ne j rj hja, hm.in_names, ↓reduceIte]
        exact hRec.records j rj hsj0
      · exact LastRecords.of_not_four hft
  have hreop' : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllReopenClean (cs_comb n) := by
    intro n hn
    by_cases hnn : n = nm'
    · subst hnn; simp only [cs_comb, ↓reduceIte]; rw [← hcs_rel'_nm]; exact hRows_rel'.reopen_no_syn_data n hn
    · have hn0 : n ∈ names (toHostLog l) := by
        rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
        exact hn.resolve_right (by simp [names, hnn])
      simp only [cs_comb, hnn, hn0, ↓reduceIte]
      exact hRows.reopen_no_syn_data n hn0
  have hlis' : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllListenStartClean (cs_comb n) := by
    intro n hn
    by_cases hnn : n = nm'
    · subst hnn; simp only [cs_comb, ↓reduceIte]; rw [← hcs_rel'_nm]; exact hRows_rel'.listen_start_clean n hn
    · have hn0 : n ∈ names (toHostLog l) := by
        rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
        exact hn.resolve_right (by simp [names, hnn])
      simp only [cs_comb, hnn, hn0, ↓reduceIte]
      exact hRows.listen_start_clean n hn0
  have hws' : ∀ n ∈ names (toHostLog (l ++ [ev])), ∀ c0 ∈ cs_comb n, Uniq.SynsWsConsistent c0.proto := by
    intro n hn c0 hc0
    by_cases hnn : n = nm'
    · subst hnn; simp only [cs_comb, ↓reduceIte] at hc0
      rw [← hcs_rel'_nm] at hc0; exact hRows_rel'.all_syns_ws n hn c0 hc0
    · have hn0 : n ∈ names (toHostLog l) := by
        rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
        exact hn.resolve_right (by simp [names, hnn])
      simp only [cs_comb, hnn, hn0, ↓reduceIte] at hc0
      exact hRows.all_syns_ws n hn0 c0 hc0
  have hcomb_old : ∀ n, n ∈ names (toHostLog l) → cs_comb n = cs n := by
    intro n hn
    have hne : n ≠ nm' := fun same => hfresh (same ▸ hn)
    simp only [cs_comb, hne, hn, ↓reduceIte]
  have hfirst_carried : inc'.carried = [] := by
    have named : nm' ∈ names (toHostLog (l ++ [ev])) := by
      rw [hthl, TcpLayerTopRecoverable.names_append]
      exact List.mem_append_right _ (by simp [names])
    obtain ⟨⟨c0, rest, hshape, -, hcar⟩, -⟩ := hR_rel'.1 nm' named
    rw [hcs_rel'_nm] at hshape
    rw [(List.cons.inj hshape).1]
    exact hcar
  have hrecipient' : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs_comb (l ++ [ev]) j rj c0 →
      rj.reopen.from_tw = true →
      hostHandedOff (toHostLog (l ++ [ev])) cs_comb (slotRecordId j rj) c0 = true := by
    intro j rj c0 ha hftw
    rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨hja, ha0⟩
    · exfalso
      have handed := hRows_rel'.handoff_recipient at_ row' c0 ha_rel hftw
      rw [hid'] at handed
      have fresh := hostHandedOff_fresh_false (tg := tg) hfresh hcs_rel'_nm hfirst_carried c0
      rw [← hthl] at fresh
      exact Bool.false_ne_true (fresh.symm.trans handed)
    · have hne_n := hother_ne j rj hja
      have same := hcomb_old _ ha0.2.2.2.in_names
      have kept := hostHandedOff_append_same (log := toHostLog l) (suf := [HostEv.conn nm' tg]) same
        (fun i donor close t recipient _ _ atNext => by
          by_contra outside
          rw [List.getElem?_append_right (Nat.le_of_not_lt outside)] at atNext
          have member := List.mem_of_getElem? atNext
          rw [List.mem_singleton] at member
          exact hne_n (HostEv.conn.inj member).1)
        (fun i twNm x t _ got _ => by
          rw [hcomb_old twNm (mem_names_of_conn_mem (List.mem_of_getElem? got))])
        (fun hIdx _ m hm => by
          unfold recordAt
          rw [hcomb_old m (TcpLayerTopHandshakeHostLog.mem_names_take hm)])
        c0 (by rw [same]; exact List.mem_of_getLast? ha0.2.2.1)
      rw [hthl, kept]
      exact hRows.handoff_recipient j rj c0 ha0 hftw
  have hfloor' : HandoffIsnFloor deviceMtu mem laws s' cs_comb (l ++ [ev]) := by
    refine TcpLayerTopRecoverable.handoffIsnFloor_append_cases (suffix := [HostEv.conn nm' tg])
      hRows.handoff_isn_floor hRows.handOffs_complete hthl
      (fun i n x t got _ => by
        rw [hcomb_old n (mem_names_of_conn_mem (List.mem_of_getElem? got))]) ?_ ?_
    · intro j rj c0 ha i donor x t y _ _ paired chosen _
      rcases hact_cases j rj c0 ha with ⟨rfl, rfl, _⟩ | ⟨hja, ha0⟩
      · rw [hid'] at paired
        exact (hfresh (mem_names_of_conn_mem (List.mem_of_getElem? paired))).elim
      · rw [hcomb_old _ ha0.2.2.2.in_names] at chosen
        exact ⟨j, rj, c0, ha0, rfl, rfl, id, chosen⟩
    · intro i after donor x t at0 row0 inc0 y _ _ _ bound
      rw [hthl, List.length_append, List.length_singleton] at bound
      omega
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs_comb (l ++ [ev]) :=
    (hRows_rel'.keep (complete := hRows_rel'.handOffs_complete) (recipient := hrecipient')
      (floor := hfloor')
      (paws := hRows.paws_used.fresh (nm := nm') (inc := inc')
        (fun n named => by
          rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at named
          exact named.symm.imp_left (fun new => by simpa [names] using new))
        (by simp [cs_comb]) (fun n _ old => hcomb_old n old)
        (hRows_rel'.paws_used nm'
          (by rw [hthl, TcpLayerTopRecoverable.names_append]; exact List.mem_append_right _ (by simp [names]))
          inc' (by rw [hcs_rel'_nm]; simp)))
      (sends := hRows.sends_covered.fresh (nm := nm') (inc := inc')
        (fun n named => by
          rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at named
          exact named.symm.imp_left (fun new => by simpa [names] using new))
        (by simp [cs_comb]) (fun n _ old => hcomb_old n old)
        (hRows_rel'.sends_covered nm'
          (by rw [hthl, TcpLayerTopRecoverable.names_append]; exact List.mem_append_right _ (by simp [names]))
          inc' (by rw [hcs_rel'_nm]; simp)))
      (firsts := hRows.first_values.fresh (nm := nm') (inc := inc')
        (fun n named => by
          rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at named
          exact named.symm.imp_left (fun new => by simpa [names] using new))
        (by simp [cs_comb]) (fun n _ old => hcomb_old n old)
        (hRows_rel'.first_values nm'
          (by rw [hthl, TcpLayerTopRecoverable.names_append]; exact List.mem_append_right _ (by simp [names]))
          inc' (by rw [hcs_rel'_nm]; simp))) (fun _ hg => hg)
    { count_ok := hRows_rel'.count_ok
      rows := hRows_rel'.rows
      reopen_no_syn_data := hreop'
      listen_start_clean := hlis'
      all_syns_ws := hws'
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
        · have hwf := hRows_rel'.slot_wf at_ row' hslot_at'
          simpa only [hid', cs_comb, ↓reduceIte, ← hcs_rel'_nm] using hwf
        · have hne_n := hother_ne j rj hja
          have hwf := hRows.slot_wf j rj hsj0
          refine { hwf with
              listener := fun hl => ?_
              connected := fun hf => ?_ }
          · obtain ⟨w, c0, hlast, hm, hg⟩ := hwf.listener hl
            exact ⟨w, c0, by simp [cs_comb, hne_n, hm.in_names, hlast], hrm_other _ _ _ hne_n hm, hg⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hg⟩ :=
              hwf.connected hf
            exact { (hwf.connected hf) with
                matched := ⟨c0, by simp [cs_comb, hne_n, hm.in_names, hlast], hrm_other _ _ _ hne_n hm, hg⟩ }
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        by_cases hnn : n = nm'
        · subst hnn
          simp only [cs_comb, ↓reduceIte] at hc0
          rw [← hcs_rel'_nm] at hc0
          obtain ⟨hend, hrest, _⟩ := hRows_rel'.closed_inc_ended n hn c0 hc0 hnot_own
          exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest_local hR_comb
            (hreop' n hn) (hlis' n hn) (hws' n hn c0 (by simp only [cs_comb, ↓reduceIte]; rw [← hcs_rel'_nm]; exact hc0))
            (fun e he' ta hta => by rw [← hRel'.clock_inv.clock_eq]; exact hRel'.clock_inv.host_time_le e he' ta hta)
            hrec' hn (by simp only [cs_comb, ↓reduceIte]; rw [← hcs_rel'_nm]; exact hc0) hend⟩
        · have hn0 : n ∈ names (toHostLog l) := by
            rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
            exact hn.resolve_right (by simp [names, hnn])
          simp only [cs_comb, hnn, hn0, ↓reduceIte] at hc0
          have hnot_own0 : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
            rintro ⟨j, rj, hsj, hne_j, hid, hrm_j⟩
            by_cases hja : j = at_
            · subst hja
              have hr_eq : rj = row := Option.some.inj (ok_inj ((slotSome_row hsj).symm.trans (slotSome_row hslot)))
              subst hr_eq; exact absurd hcl hne_j
            · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
                hrm_other _ _ _ hnn hrm_j⟩
          obtain ⟨hend, hrest, _⟩ := hRows.closed_inc_ended n hn0 c0 hc0 hnot_own0
          exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest_local hR_comb
            (hreop' n hn) (hlis' n hn) (hws' n hn c0 (by simp [cs_comb, hnn, hn0, hc0]))
            (fun e he' ta hta => by rw [← hRel'.clock_inv.clock_eq]; exact hRel'.clock_inv.host_time_le e he' ta hta)
            hrec' hn (by simp [cs_comb, hnn, hn0, hc0]) hend⟩
      unique_tcb := hRows_rel'.unique_tcb
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨hja, ha0⟩
        · exact hRows_rel'.reopen_saved_sync at_ row' c0 ha_rel hftw
        · exact hRows.reopen_saved_sync j rj c0 ha0 hftw })
  have hNB' : NotBeforeInv deviceMtu mem laws s' cs_comb (l ++ [ev]) :=
    { rto_floor := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hNB_rel'.rto_floor at_ row' c0 ha_rel
        · exact hNB.rto_floor j rj c0 ha0
      persist_floor := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hNB_rel'.persist_floor at_ row' c0 ha_rel
        · exact hNB.persist_floor j rj c0 ha0
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hNB_rel'.persist_at_una at_ row' c0 ha_rel
        · exact (hNB.persist_at_una j rj c0 ha0).clock_mono hclk_le
      time_wait_exact := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hNB_rel'.time_wait_exact at_ row' c0 ha_rel
        · exact hNB.time_wait_exact j rj c0 ha0
      time_wait_only := hNB_rel'.time_wait_only
      user_timeout_valid := hNB_rel'.user_timeout_valid
      idle_positive_and_eligible := hNB_rel'.idle_positive_and_eligible
      idle_deadlines_exact := hNB_rel'.idle_deadlines_exact
      rtt_min_floor := hNB_rel'.rtt_min_floor
      timers_wake_eq := hNB_rel'.timers_wake_eq }
  have hDue' : DueInv deviceMtu mem laws s' cs_comb (l ++ [ev]) :=
    { owed_conn_replies := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.owed_conn_replies at_ row' c0 ha_rel
        · intro hne
          exact owedHeld_mono (hDue.owed_conn_replies j rj c0 ha0 hne) hclk_le
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.active_open_syn_due at_ row' c0 ha_rel hss hnx
        · exact (hDue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hrx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.ack_deadline_armed at_ row' c0 idx rx ha_rel hrx hna hno
        · obtain ⟨a1, a2, a3, hdisj⟩ := hDue.ack_deadline_armed j rj c0 idx rx ha0 hrx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha ht0 => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.unacked_rto_armed at_ row' c0 t0 ha_rel ht0
        · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed j rj c0 t0 ha0 ht0
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.unacked_retransmit_armed at_ row' c0 ha_rel hlt
        · rcases hDue.unacked_retransmit_armed j rj c0 ha0 hlt with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl (d2.clock_mono hclk_le))
          · exact Or.inr (Or.inr d3)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.zwp_armed at_ row' c0 b ha_rel hpw hlen
        · obtain ⟨h1, h2⟩ := hDue.zwp_armed j rj c0 b ha0 hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
      window_waits := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact (hDue_rel'.window_waits at_ row' c0 ha_rel).of_frame id
        · exact hDue.window_waits j rj c0 ha0
      fin_queued_ready := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.fin_queued_ready at_ row' c0 ha_rel
        · exact hDue.fin_queued_ready j rj c0 ha0
      text_kept := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact (hDue_rel'.text_kept at_ row' c0 ha_rel).of_frame id
        · exact hDue.text_kept j rj c0 ha0
      resend_kept := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact (hDue_rel'.resend_kept at_ row' c0 ha_rel).of_frame id
        · exact (hDue.resend_kept j rj c0 ha0).mono hclk_le
      fin_queued_progress := fun j rj c0 ha hq => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.fin_queued_progress at_ row' c0 ha_rel hq
        · rcases hDue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
      unsent_progress := fun j rj c0 ha hft hns hpos hum => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.unsent_progress at_ row' c0 ha_rel hft hns hpos hum
        · rcases hDue.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
      pending_reset_tracked := hDue_rel'.pending_reset_tracked
      pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }
  exact ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs_comb, hR_comb, ⟨hRows', hRec'⟩, hNB', hDue'⟩,
    hRel'.only_logged, hRel'.opened⟩

/-- Helper: a `RecReads` on a singleton `[tg]` whose event is a non-protocol user call
forces `cs_rel' nm' = [inc']` with `inc'.start = .fresh`, `inc'.carried = []`, `inc'.own = [tg.ev]`. -/
theorem recReads_singleton_open
    {cfgOf : Std.Array U8 32#usize → LocalConfig} {secret : Std.Array U8 32#usize}
    {tolPpm : Nat} {cfg : EndpointConfig} {tg : Tagged Msg} {xs : List (Inc Msg)}
    {offers : Inc Msg → Nat → List (Option Bool)} {handoffs : Inc Msg → Bool}
    (hrec : RecReads cfgOf secret tolPpm cfg [tg] xs offers handoffs)
    (hno_proto : proj (entries [tg.ev]) = []) :
    ∃ inc', xs = [inc'] ∧ inc'.start = .fresh ∧ inc'.carried = [] ∧ inc'.own = [tg.ev] ∧
      TagOk inc'.pair tg ∧ inc'.Ok cfgOf secret tolPpm cfg (offers inc') (handoffs inc') := by
  obtain ⟨⟨c0, rest, hxs, hstart, hcar⟩, hlink, -, -, -, hflat, -, htag, hok⟩ := hrec
  rw [hxs] at hlink hflat htag hok
  cases rest with
  | nil =>
    simp only [List.map_singleton, List.flatten_singleton] at hflat
    have hown : c0.own = [tg.ev] := hflat.symm
    have htag0 : TagOk c0.pair tg := by
      obtain ⟨c, hc, htc⟩ := htag 0 tg (by simp)
      simp [incAt, hown] at hc; subst hc; exact htc
    exact ⟨c0, hxs, hstart, hcar, hown, htag0, hok c0 List.mem_cons_self⟩
  | cons d ds =>
    exfalso
    simp only [List.map_cons, Linked] at hlink
    have hend : ended c0.proto = true := hlink.1.1
    have hpref : c0.own = [] ∨ c0.own = [tg.ev] := by
      simp only [List.map_cons, List.flatten_cons] at hflat
      cases hco : c0.own with
      | nil => exact Or.inl rfl
      | cons a rest' =>
        rw [hco] at hflat
        cases rest' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hflat
          obtain ⟨rfl, _⟩ := List.cons.inj hflat
          exact Or.inr rfl
        | cons _ _ => simp at hflat
    have hp0 : c0.proto = [] := by
      show proj (entries (c0.carried ++ c0.own)) = []
      rw [hcar, List.nil_append]
      rcases hpref with h0 | h0 <;> rw [h0]
      · rfl
      · exact hno_proto
    rw [hp0] at hend; cases hend

end OpenCalls

end TcpLayerTopRowsInvPlusHost
