import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs Inc.appendOwn appendOwn_entries appendOwn_proto)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowUnsentCond

variable {cookieKey : Option TcpCookieKey}

section UnsentCondAndTimerRowUnsent

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- Discharge `UnsentSentCond.ack_deadlines_live` unconditionally from
`Recoverable (l ++ es) s'.clock.val` (via `ackDeadlines_and_live_of_rel_recoverable`). -/
theorem ackDeadlinesLive_of_recoverable
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {init : List (Inc Msg)} {l es : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {tx : Tx} {more : SendMore} {f : Nr}
    (hci : ClockInv mem laws config.receive_bytes key cookieKey s' (l ++ es))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s' cs (l ++ es))
    (hslot : SlotSome mem s' at_ row)
    (hlive : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc)
    (htx_t : tx.t = s'.clock.val)
    (hclk'' : s''.clock = s'.clock)
    (hrec : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable (l ++ es) s'.clock.val) :
    let ev : CallsEv Msg :=
      CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
    ∀ idx r, inc2.proto[idx]? = some (.received r) →
      needsAck inc2.agreed (inc2.proto.take idx) r = true →
      r.t + ackDelayMs ≤ s''.clock.val →
      (∃ k tx0, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx0) ∧
        tx0.t < r.t + ackDelayMs ∧
        acksRx inc2.agreed (inc2.proto.take idx) r tx0 = true) ∨
      AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r := by
  dsimp only
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair tx more (tcpIpRefusalOf f)
  have hne_cl : row.state ≠ .Closed := fun hc => by rw [hc] at hlive; exact hlive
  have hgl : (cs nm).getLast? = some inc := by rw [hcs_nm]; simp
  have hact0 : ActiveRowInc mem laws s' cs (l ++ es) at_ row inc :=
    ⟨hslot, hne_cl, hgl, hrm0⟩
  obtain ⟨hack_all, _, hlive_dl⟩ :=
    TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
      hci hR hRows (le_refl s'.clock.val) hrec
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hack0 : AckDeadlinesOkCalls (l ++ es) nm inc.agreed inc.proto :=
    hack_all nm hrm0.in_names inc hinc_mem
  have hproto2 : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] :=
    (appendOwn_proto inc [.entry (.sent tx more)]).trans rfl
  have hag2 : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  refine ⟨?_, ?_⟩
  · rw [hag2, hproto2]
    exact TcpLayerTopCloseHelpers.ackDeadlines_snoc_nonrx_at_t (es := [ev])
      hack0 (hlive_dl at_ row inc hact0)
      (fun e he rx => by simp only [List.mem_singleton] at he; subst he; intro hc; cases hc)
      (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htx_t)
  · intro idx r hidx hna hdue
    rw [hproto2] at hidx
    rw [hag2, hproto2] at hna ⊢
    rw [hclk''] at hdue
    have hlt : idx < inc.proto.length := by
      by_contra hge
      rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hidx
      cases hsub : idx - inc.proto.length with
      | zero => rw [hsub] at hidx; simp at hidx
      | succ n => rw [hsub] at hidx; simp at hidx
    rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hna ⊢
    rcases hlive_dl at_ row inc hact0 idx r hidx hna with
      ⟨k, tx0, hik, hk, htime, hacks⟩ | hlt_clk | hdef
    · rcases htime with hkt | hdef
      · have hk_lt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
        exact Or.inl ⟨k, tx0, hik, by simp; omega,
          by rw [List.getElem?_append_left hk_lt]; exact hk, hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · omega
    · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)

end UnsentCondAndTimerRowUnsent

#print axioms ackDeadlinesLive_of_recoverable

end TcpLayerTopTimersRowUnsentCond
