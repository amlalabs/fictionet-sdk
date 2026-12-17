import RfcFormTcpCalls.PathAndReceive
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Host
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Rows
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # A record's log ends and the next one starts: the `TcpTopRel` step

`endNext_step_rel`: from `EndNextStep` (the SYN-RECEIVED row's `toListen`
arrival, the ended log, the next log `d`, the host state after and the
LISTEN or TIME-WAIT row after), the invariant holds after the arrival's host
event, the event is at the arrival's time, and the step is on time
(`TcpTopRel`, `At`, `OnTime`). The next log's ACK deadlines (`hd_ack`) come
with the case: none for the LISTEN log, the TIME-WAIT log's own for the
resumed one.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvEndNextHost
open TcpLayerTopHandshakeSynRecvEndNextRows TcpLayerTopHandshakeSynRecvToListen
open TcpLayerTopDataKept TcpLayerTopDataRfc TcpLayerTopDataRelOnTime

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextRel

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem endNext_step_rel {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {d : Inc Msg}
    (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hd_ack : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      AckDeadlinesOkCalls (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) (slotRecordId at_ row)
        d.agreed d.proto ∧
      ∀ idx r, d.proto[idx]? = some (.received r) →
        needsAck d.agreed (d.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < d.proto.length ∧ d.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx d.agreed (d.proto.take idx) r tx = true) ∨
        AckDeferredBelow (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) (slotRecordId at_ row) r) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev
  set nm := slotRecordId at_ row with hnm_def
  have hclk := hrel.clock_inv
  have hq := hrel.host_queue
  have hR' := endNext_hostReads H hR hRows.handOffs_complete hclk
  have hclk' := endNext_clock H hclk
  have hq' := endNext_queue H hRows hq
  have hreop' := endNext_reopClean H hRows
  have htimed : ∀ nm0 ∈ names (toHostLog (l ++ [ev])), ∀ inc0 ∈ endCs cs nm init inc x m d nm0,
      ended inc0.proto = true →
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ [ev])
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev])) →
        AckDeadlinesOkCalls (l ++ [ev]) nm0 inc0.agreed inc0.proto ∧
        FinishedAckOkCalls (l ++ [ev]) nm0 inc0.agreed inc0.proto) :=
    fun nm0 hnm0 inc0 hinc0 hend => closed_inc_ended_timed_of_rowsInv hclk' hR' hreop'
      (endNext_listenClean H hRows) hnm0 hinc0 hend
  have hRows' := endNext_rowsInv H hR hRows htimed
  have hNB' := endNext_notBefore H hRows hNB
  have hDue' := endNext_due H hRows hDue
  have hne : x.d.action ≠ .process := by rw [H.act]; intro h0; cases h0
  have notTaken : x.taken = false := by
    simp [Rx.taken, H.act]
  have hle_l : r.latest l ≤ t := Nat.le_max_right _ _
  have hev_time : ev.time = some t := by
    simp only [ev, endEv, CallsEv.time, HostEv.time, Ev.time, Entry.time, H.xt]; rfl
  have hlat' : r.latest (l ++ [ev]) = t := by
    rw [← hclk'.clock_eq, H.clk]
    show max (callTime now) s.clock.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
    rw [← hclk.clock_eq]
  have hicmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig (l ++ [ev]) (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro x0 hx ti err
    rw [List.mem_singleton] at hx
    subst x0
    exact fun impossible => nomatch impossible
  -- `Allowed` and `Kept`:
  have hall : r.Allowed (l ++ [ev]) := by
    obtain ⟨ost, host, -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨endCs cs nm init inc x m d, hR'⟩, ⟨ost, host⟩, ⟨prs, hprs⟩,
      hclk'.non_decreasing, hicmp,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append hrel.kept.allowed.2.2.2.2.2.2
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rfl)
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rfl)⟩
  have hkept' : Kept r tcpReading (l ++ [ev]) (h ++ [.below b]) :=
    kept_snoc_arrive_burst (burst := []) hrel.kept b nm inc.pair x m hb rfl rfl rfl rfl hall
  -- `At`:
  have hat' : r.At t [ev] := by
    intro e0 he0 te hte
    simp only [List.mem_singleton] at he0; subst he0
    rw [show r.time ev = some t from hev_time] at hte; exact (Option.some.inj hte).symm
  -- `OnTime`:
  have hot' : OnTime r l [ev] t t := by
    intro hrec
    have hsub : ∀ z ∈ l, z ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
    refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR' hRows'
      hsub hle_l (by rw [hlat']) ?_ ?_ hicmp
      (pathAndReceiveOk_append (TcpLayerTopRecoverable.pathAndReceiveOk_of_recoverable hrec)
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rfl)
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rfl))
    · intro i r0 inc0 hact_i
      rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨hne_i, _⟩
      · right
        rw [endNext_recId H]
        exact hd_ack hrec
      · left
        exact ⟨endCs_ne cs (endNext_other_id_ne H i r0 hne_i),
          (endNext_names H _).mp hact_i.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (endNext_names H nm0).mp hnm0
      rcases endNext_mem_cases H hinc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hold, _⟩
      · -- the ended log
        right
        have hcs_nm := H.cs_nm
        have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
          intro ev0 hev0
          have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le H.match0.in_names inc
            (by rw [hcs_nm]; simp) ev0 hev0
          rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
        obtain ⟨hd0, hfr0⟩ := TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR
          H.match0.in_names hcs_nm H.match0.not_ended (hRows.reopen_no_syn_data nm H.match0.in_names)
          (hRows.listen_start_clean nm H.match0.in_names)
          hproto_le_l
        rw [endInc_proto]
        refine ⟨?_, ?_⟩
        · intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
            · exact hlt
            · subst heq; simp at hidx; subst hidx
              unfold needsAck at hneeds; rw [notTaken] at hneeds; cases hneeds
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
            have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, H.xt] using hle_ej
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
              unfold needsAck at hneeds; rw [notTaken] at hneeds; cases hneeds
          rw [getElem?_snoc_lt hlt_idx] at hidx
          rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
          by_cases hle_t : rx.t + ackDelayMs ≤ t
          · rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
            · left
              exact ⟨k, tx, hik, by rw [getElem?_snoc_lt hkl]; exact hk, Or.inl htk,
                by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
            · right
              refine ⟨inc.proto.length, .received x, hlt_idx, by simp,
                Or.inr (ackDeferredBelow_mono hsub hdb), ?_⟩
              rw [List.take_of_length_le (by simp)]
              exact ended_snoc_toListen inc.proto x H.act
          · right
            refine ⟨inc.proto.length, .received x, hlt_idx, by simp,
              Or.inl (by simp only [Event.time, H.xt]; change t < rx.t + ackDelayMs; omega), ?_⟩
            rw [List.take_of_length_le (by simp)]
            exact ended_snoc_toListen inc.proto x H.act
      · -- the next log is the row's
        exact absurd ⟨at_, row', endNext_slot_at H, H.not_closed, endNext_recId H, endNext_match H⟩ hno
      · -- a log the step does not touch
        have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm0 inc0 := by
          rintro ⟨i, r0, _, _, _, hm0⟩
          have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
          rw [hm0.not_ended] at hend_t; cases hend_t
        exact Or.inl ⟨hnm_l, hold, hno_l⟩
  have noWireClose : NoWireClose (toHostLog [ev]) :=
    NoWireClose.conn (by intro _ equal; cases equal)
  have noWireClose_nrc : NoRttClearLog (toHostLog [ev]) :=
    NoRttClearLog.conn (by intro _ equal; cases equal)
  have noActiveOpen : NoActiveOpen (toHostLog [ev]) :=
    NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)
  exact ⟨⟨hkept', hclk', hq', ⟨endCs cs nm init inc x m d, hR', hRows', hNB', hDue'⟩,
    hrel.no_wire_close.appendCalls noWireClose, hrel.no_rtt_cleared.appendCalls noWireClose_nrc,
    hrel.open_first.appendCalls noActiveOpen⟩, hat', hot'⟩

end TcpLayerTopHandshakeSynRecvEndNextRel
