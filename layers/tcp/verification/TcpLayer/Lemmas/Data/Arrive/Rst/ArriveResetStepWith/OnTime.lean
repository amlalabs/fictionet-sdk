import RfcFormTcpCalls.PathAndReceive
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Data.Arrive.Rst.NoPendingEndpointObligationsSnocResetReport
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows
open TcpLayerTopDataRelOnTime TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataArriveRfcCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRst

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

theorem arrive_reset_step_on_time
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs2 : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    {x : Rx} {m : RecvMore} {rep : Report} {t : Nat}
    (hclk : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrst : x.d.action = .reset)
    (hne : x.d.action ≠ .process)
    (hxt : x.t = t)
    (hle_l : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (hother_id_ne : ∀ i (r0 : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r0 ≠ slotRecordId at_ row)
    (hcs2_eq : ∀ n, cs2 n = if n = slotRecordId at_ row then init ++ [inc2] else cs n)
    (hinc2_agreed : inc2.agreed = inc.agreed)
    (hproto2 : inc2.proto = inc.proto ++ [.received x])
    (hinc_mem : inc ∈ cs (slotRecordId at_ row))
    (hR2 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩),
        .queueReport (slotRecordId at_ row) t rep])) cs2 (tcpCookieTags cookieKey))
    (hclk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s'
      (l ++ [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩),
        .queueReport (slotRecordId at_ row) t rep]))
    (hq' : HostQueueInv mem laws s'
      (l ++ [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩),
        .queueReport (slotRecordId at_ row) t rep]))
    (hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs2
      (l ++ [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩),
        .queueReport (slotRecordId at_ row) t rep]))
    (hlat2 : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
      (l ++ [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩),
        .queueReport (slotRecordId at_ row) t rep]) = t)
    (hnames_eq : ∀ n,
      n ∈ names (toHostLog (l ++ [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩),
        .queueReport (slotRecordId at_ row) t rep])) ↔ n ∈ names (toHostLog l))
    (hact_to_old : ∀ i r0 inc0,
      ActiveRowInc deviceMtu mem laws s' cs2
        (l ++ [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩),
          .queueReport (slotRecordId at_ row) t rep]) i r0 inc0 →
      i ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc0)
    (unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩),
        .queueReport (slotRecordId at_ row) t rep]) (tcpCookieTags cookieKey)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t rep
    OnTime r l [ev1, ev2] t t := by
  intro r nm ev1 ev2 hrec
  have hsub : ∀ z ∈ l, z ∈ l ++ [ev1, ev2] := fun _ hz => List.mem_append_left _ hz
  refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR2 hRows'
    hsub hle_l (by rw [hlat2]) ?_ ?_ unmatched
    (pathAndReceiveOk_append (TcpLayerTopRecoverable.pathAndReceiveOk_of_recoverable hrec) (by
      intro z hz
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> rfl) (by
      intro z hz
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> rfl))
  · intro i r0 inc0 hact_i
    have hne_i := (hact_to_old i r0 inc0 hact_i).1
    left
    exact ⟨by rw [hcs2_eq]; simp [hother_id_ne i r0 hne_i], (hnames_eq _).mp hact_i.2.2.2.in_names⟩
  · intro nm0 hnm0 inc0 hinc0 hno
    have hnm_l := (hnames_eq nm0).mp hnm0
    by_cases hcase : nm0 = nm ∧ inc0 = inc2
    · obtain ⟨rfl, rfl⟩ := hcase
      right
      have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
        intro ev0 hev0
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem ev0 hev0
        rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
      obtain ⟨hd0, hfr0⟩ := TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR hmatch0.in_names
        hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data nm hmatch0.in_names)
        (hRows.listen_start_clean nm hmatch0.in_names) hproto_le_l
      rw [hinc2_agreed, hproto2]
      refine ⟨?_, ?_⟩
      · intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
        have hlt_idx : idx < inc.proto.length := by
          have hle_i : idx ≤ inc.proto.length := by
            have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
          rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
          · exact hlt
          · subst heq; simp at hidx; subst hidx
            unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
        rw [getElem?_snoc_lt hlt_idx] at hidx
        rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
        have hle_j : j ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_j with hltj | heqj
        · rw [getElem?_snoc_lt hltj] at hej
          rcases hd0 idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩ with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hdb
          · left
            exact ⟨k, tx, hik, hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk, htk,
              by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
          · exact Or.inr (ackDeferredBelow_mono hsub hdb)
        · subst heqj; simp at hej; subst hej
          have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, hxt] using hle_ej
          rcases hfr0 idx rx hidx hneeds hxt_le with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
          · left
            exact ⟨k, tx, hik, hkl, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
              by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
          · exact Or.inr (ackDeferredBelow_mono hsub hdb)
      · intro idx rx hidx hneeds
        have hlt_idx : idx < inc.proto.length := by
          have hle_i : idx ≤ inc.proto.length := by
            have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
          rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
          · exact hlt
          · subst heq; simp at hidx; subst hidx
            unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
        rw [getElem?_snoc_lt hlt_idx] at hidx
        rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
        by_cases hle_t : rx.t + ackDelayMs ≤ t
        · rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
          · left
            exact ⟨k, tx, hik, by rw [getElem?_snoc_lt hkl]; exact hk, Or.inl htk,
              by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
          · right
            refine ⟨inc.proto.length, .received x, hlt_idx, by simp, Or.inr (ackDeferredBelow_mono hsub hdb), ?_⟩
            rw [List.take_of_length_le (by simp)]
            exact ended_snoc_reset inc.proto x hrst
        · right
          refine ⟨inc.proto.length, .received x, hlt_idx, by simp,
            Or.inl (by simp only [Event.time, hxt]; omega), ?_⟩
          rw [List.take_of_length_le (by simp)]
          exact ended_snoc_reset inc.proto x hrst
    · have hinc_l : inc0 ∈ cs nm0 := by
        rw [hcs2_eq] at hinc0
        by_cases heq : nm0 = slotRecordId at_ row
        · subst heq
          simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨rfl, rfl⟩ hcase
        · simpa [heq] using hinc0
      have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, _, _, _, hm0⟩
        have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
        rw [hm0.not_ended] at hend_t; cases hend_t
      exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩

end TcpLayerTopDataArriveRst
