import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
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
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # A SYN-RECEIVED record's log ended by an arrival

* `incReopens_snoc_end`: the record's logs with the ended log keep
  `IncReopens` when the log was neither reopened nor resumed.
* `ended_ack_of_arrival`: the log ended by a `toListen` arrival meets its ACK
  deadlines when the host log before the arrival is recoverable (`OnTime`'s
  case of a log no row owns after the step).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRfc

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndedLog

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem incReopens_snoc_end {M Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} (inc inc1 : Inc M) :
    ∀ (init : List (Inc M)),
    IncReopens cfgOf secret tolPpm (init ++ [inc]) →
    inc.start.isResumed = false →
    inc1.start = inc.start →
    inc.start ≠ .reopened →
    IncReopens cfgOf secret tolPpm (init ++ [inc1])
  | [], _, _, _, _ => trivial
  | [_], _, _, hs1, hnr => ⟨fun h => absurd (hs1 ▸ h) hnr, trivial⟩
  | a :: b :: t, h, hnres, hs1, hnr => by
    simp only [List.cons_append] at h ⊢
    refine ⟨fun hb net hnet => ?_, ?_⟩
    · have hown : resumedOwn ((t ++ [inc1]).map Inc.toConn) =
          resumedOwn ((t ++ [inc]).map Inc.toConn) := by
        cases t with
        | nil =>
          simp only [List.nil_append, List.map_cons, List.map_nil, resumedOwn, hs1, hnres]
          simp
        | cons c t' => simp [resumedOwn]
      rw [hown]
      exact h.1 hb net hnet
    · have := incReopens_snoc_end inc inc1 (b :: t) h.2 hnres hs1 hnr
      simpa only [List.cons_append] using this

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}

/-- The ended log meets its ACK deadlines (`OnTime`'s case of a log no row
owns after the step). -/
theorem ended_ack_of_arrival {l' : List (CallsEv Msg)}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (oldRecord : cs (slotRecordId at_ row) = init ++ [inc])
    (action : x.d.action = .toListen)
    (stamp : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hsub : ∀ event ∈ l, event ∈ l')
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hclk : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hrec : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    AckDeadlinesOkCalls l' (slotRecordId at_ row) inc.agreed (inc.proto ++ [.received x]) ∧
    FinishedAckOkCalls l' (slotRecordId at_ row) inc.agreed (inc.proto ++ [.received x]) := by
  set t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have hle_l : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t :=
    TcpLayerTopDataKept.latest_le_clock l now
  have htaken : x.taken = false := by unfold Rx.taken; simp [action]
  have hend_x : ended (inc.proto ++ [.received x]) = true :=
    TcpLayerTopHandshakeSynRecvToListen.ended_snoc_toListen inc.proto x action
  have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
    intro ev0 hev0
    have h1' := TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hclk.host_time_le
      matched.in_names inc (by rw [oldRecord]; simp) ev0 hev0
    rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
  obtain ⟨hd0, hfr0⟩ := TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR
    matched.in_names oldRecord matched.not_ended (hRows.reopen_no_syn_data _ matched.in_names)
    (hRows.listen_start_clean _ matched.in_names) hproto_le_l
  have hlt_of : ∀ {idx rx}, (inc.proto ++ [Event.received x])[idx]? = some (.received rx) →
      needsAck inc.agreed ((inc.proto ++ [Event.received x]).take idx) rx = true →
      idx < inc.proto.length := by
    intro idx rx hidx hneeds
    have hle_i : idx ≤ inc.proto.length := by
      have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
    rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
    · exact hlt
    · subst heq; simp at hidx; subst hidx
      unfold needsAck at hneeds; rw [htaken] at hneeds; cases hneeds
  refine ⟨?_, ?_⟩
  · intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
    have hlt_idx := hlt_of hidx hneeds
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
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
    · subst heqj; simp at hej; subst hej
      have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, stamp] using hle_ej
      rcases hfr0 idx rx hidx hneeds hxt_le with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx, hik, hkl, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
          by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
  · intro idx rx hidx hneeds
    have hlt_idx := hlt_of hidx hneeds
    rw [getElem?_snoc_lt hlt_idx] at hidx
    rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
    by_cases hle_t : rx.t + ackDelayMs ≤ t
    · rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx, hik, by rw [getElem?_snoc_lt hkl]; exact hk, Or.inl htk,
          by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
      · right
        refine ⟨inc.proto.length, .received x, hlt_idx, by simp,
          Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb), ?_⟩
        rw [List.take_of_length_le (by simp)]
        exact hend_x
    · right
      refine ⟨inc.proto.length, .received x, hlt_idx, by simp,
        Or.inl (by simp only [Event.time, stamp]; omega), ?_⟩
      rw [List.take_of_length_le (by simp)]
      exact hend_x

#print axioms incReopens_snoc_end
#print axioms ended_ack_of_arrival

end TcpLayerTopHandshakeSynRecvEndedLog
