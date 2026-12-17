import RfcFormTcpCalls.PathAndReceive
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseUserRfc
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Master `OnTime` discharger for `call_close` and `call_abort`: works both when
slot `nm.row` stays live (`inc'.proto = inc.proto ++ ext` with non-received events
at time `t`, including `ext = []` or `[.closeRequested t]`) and when slot `nm.row`
closes (`inc'.proto = inc.proto ++ ext` with all events in `ext` non-received at
time `t` and `ended inc'.proto = true`). -/
theorem onTime_of_close_abort_step_path {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {cs cs' : Nat → List (Inc Msg)} {t : Nat}
    {nmRow : Usize} {r : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc inc' : Inc Msg}
    (hClk : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey))
    (hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (hact0 : ActiveRowInc deviceMtu mem laws s cs l nmRow r inc)
    (hcs_eq : cs (slotRecordId nmRow r) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId nmRow r) = pre ++ [inc'])
    (hcs'_ne : ∀ n, n ≠ slotRecordId nmRow r → cs' n = cs n)
    (hnames_sub : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l))
    (hagree_eq : inc'.agreed = inc.agreed)
    (hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
      (j = nmRow ∧ c = inc' ∧
        (∃ ext, inc'.proto = inc.proto ++ ext ∧ (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx)) ∧
        slotRecordId j r' = slotRecordId nmRow r) ∨
      (j ≠ nmRow ∧ slotRecordId j r' ≠ slotRecordId nmRow r ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c))
    (hself_proto :
      ((∃ ext, inc'.proto = inc.proto ++ ext ∧
          (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧
          (∀ e ∈ ext, e.time = t)) ∧
        ActiveRowOwns deviceMtu mem laws s' (l ++ es) (slotRecordId nmRow r) inc') ∨
      (∃ ext, inc'.proto = inc.proto ++ ext ∧
        (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧
        (∀ e ∈ ext, e.time = t) ∧ ext ≠ [] ∧ ended inc'.proto = true))
    (noUnmatched : ∀ e ∈ es, ∀ t err, e ≠ .unmatchedIcmp t err)
    (pathOk : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
        (tcpCookieTags cookieKey) →
      PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es)
        (tcpCookieTags cookieKey)) :
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t := by
  intro hrec
  set nmId := slotRecordId nmRow r
  obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
    TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows ht hrec
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  have hself_ack_fin : AckDeadlinesOkCalls (l ++ es) nmId inc'.agreed inc'.proto ∧
      (¬ ActiveRowOwns deviceMtu mem laws s' (l ++ es) nmId inc' →
        FinishedAckOkCalls (l ++ es) nmId inc'.agreed inc'.proto) := by
    rw [hagree_eq]
    rcases hself_proto with ⟨⟨ext, hp_eq, hno_rx, hext_t⟩, hown'⟩ | ⟨ext, hp_eq, hno_rx, hext_t, hext_ne, hend'⟩
    · rw [hp_eq]
      exact ⟨ackDeadlines_snoc_nonrx_at_t (es := es)
          (hack_l nmId hact0.2.2.2.in_names inc hinc_mem)
          (hlive_l nmRow r inc hact0) hno_rx hext_t,
        fun hnot => absurd hown' hnot⟩
    · rw [hp_eq] at hend' ⊢
      have hpair := ack_and_fin_snoc_close_at_t (es := es)
        (hack_l nmId hact0.2.2.2.in_names inc hinc_mem)
        (hlive_l nmRow r inc hact0) hno_rx hext_t hext_ne hend'
      exact ⟨hpair.1, fun _ => hpair.2⟩
  have hmem_other : ∀ n c, n ∈ names (toHostLog (l ++ es)) → c ∈ cs' n →
      ¬ (n = nmId ∧ c = inc') → c ∈ cs n := by
    intro n c _ hc' hne
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · rw [hcs_eq]; exact List.mem_append_left _ hpre
      · exact absurd ⟨rfl, rfl⟩ hne
    · rwa [hcs'_ne n hnn] at hc'
  refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' ht' ?_ ?_ ?_
    (unmatchedIcmpOk_append (TcpLayerTopRecoverable.unmatchedIcmpOk_of_recoverable hrec) noUnmatched)
    (pathOk (TcpLayerTopRecoverable.pathAndReceiveOk_of_recoverable hrec))
  · intro n hn c hc'
    by_cases hself : n = nmId ∧ c = inc'
    · obtain ⟨rfl, rfl⟩ := hself; exact hself_ack_fin.1
    · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
        (hack_l n (hnames_sub n hn) c (hmem_other n c hn hc' hself))
  · intro n hn c hc' hna'
    by_cases hself : n = nmId ∧ c = inc'
    · obtain ⟨rfl, rfl⟩ := hself; exact hself_ack_fin.2 hna'
    · have hc0 := hmem_other n c hn hc' hself
      have hend_c : ended c.proto = true := (hRows'.closed_inc_ended n hn c hc' hna').1
      have hna0 : ¬ ActiveRowOwns deviceMtu mem laws s l n c := by
        rintro ⟨_, _, _, _, _, hrmi⟩; rw [hrmi.not_ended] at hend_c; cases hend_c
      exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right
        (hfin_l n (hnames_sub n hn) c hc0 hna0)
  · intro j r' c hact' idx rx hri hna
    rcases hactBack j r' c hact' with ⟨_, hc_eq, ⟨ext, hp_eq, hno_rx⟩, hid_eq⟩ | ⟨_, _, hact0'⟩
    · rw [hc_eq] at hri hna ⊢
      rw [hp_eq] at hri hna ⊢
      rw [hagree_eq] at hna ⊢
      rw [hid_eq]
      have hidx_lt : idx < inc.proto.length := by
        by_contra hge
        rw [List.getElem?_append_right (by omega)] at hri
        exact hno_rx _ (List.mem_of_getElem? hri) rx rfl
      rw [List.getElem?_append_left hidx_lt] at hri
      rw [List.take_append_of_le_length (Nat.le_of_lt hidx_lt)] at hna ⊢
      rcases hlive_l nmRow r inc hact0 idx rx hri hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · have hk_lt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
        exact Or.inl ⟨k, tx, hik, by rw [List.getElem?_append_left hk_lt]; exact hk,
          htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt_t)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
    · rcases hlive_l j r' c hact0' idx rx hri hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt_t)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))

/-- `OnTime` of a close or abort step whose events are size refusals lawful
under every reading (`sized`): `onTime_of_close_abort_step_path` with the
path limits of the log extended event by event. -/
theorem onTime_of_close_abort_step {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {cs cs' : Nat → List (Inc Msg)} {t : Nat}
    {nmRow : Usize} {r : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc inc' : Inc Msg}
    (hClk : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey))
    (hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (hact0 : ActiveRowInc deviceMtu mem laws s cs l nmRow r inc)
    (hcs_eq : cs (slotRecordId nmRow r) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId nmRow r) = pre ++ [inc'])
    (hcs'_ne : ∀ n, n ≠ slotRecordId nmRow r → cs' n = cs n)
    (hnames_sub : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l))
    (hagree_eq : inc'.agreed = inc.agreed)
    (hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
      (j = nmRow ∧ c = inc' ∧
        (∃ ext, inc'.proto = inc.proto ++ ext ∧ (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx)) ∧
        slotRecordId j r' = slotRecordId nmRow r) ∨
      (j ≠ nmRow ∧ slotRecordId j r' ≠ slotRecordId nmRow r ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c))
    (hself_proto :
      ((∃ ext, inc'.proto = inc.proto ++ ext ∧
          (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧
          (∀ e ∈ ext, e.time = t)) ∧
        ActiveRowOwns deviceMtu mem laws s' (l ++ es) (slotRecordId nmRow r) inc') ∨
      (∃ ext, inc'.proto = inc.proto ++ ext ∧
        (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧
        (∀ e ∈ ext, e.time = t) ∧ ext ≠ [] ∧ ended inc'.proto = true))
    (noUnmatched : ∀ e ∈ es, ∀ t err, e ≠ .unmatchedIcmp t err)
    (sized : ∀ e ∈ es, ∀ (cs : Nat → List (Inc Msg)) (pre : List (HostEv Msg)),
      sizeRefusalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs pre e := by size_ok)
    (quiet : ∀ e ∈ es, e.receiveQuiet = true := by receive_quiet) :
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t :=
  onTime_of_close_abort_step_path hClk hR hRows hClk' hQ' hR' hRows' ht ht' hact0 hcs_eq hcs'_nm hcs'_ne hnames_sub hagree_eq hactBack hself_proto noUnmatched
    (fun h => pathAndReceiveOk_append_sized h sized quiet)

end TcpLayerTopCloseHelpers
