import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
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
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopDataGeneralGo: the ACK deadlines of the slice's record -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The ACK deadlines of the slice's record -/

section SliceAcks

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The ACK deadlines of a record's log after one arrival `x` at the call's
clock `t`, in `ProcOut.acks`'s form: the log before meets
`AckDeadlinesOkCalls` (`hack0`) and every owed ACK of it whose deadline has
passed at `t` was sent before its deadline or deferred by the layer below
(`hfresh`); the new arrival's own deadline is still ahead (`x.t = t`). -/
theorem ackDeadlines_snoc_rx_at_t
    {l es : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {p : List Event} {x : Rx} {t : Nat}
    (hack0 : AckDeadlinesOkCalls l nm a p)
    (hfresh : ∀ idx r, p[idx]? = some (.received r) → needsAck a (p.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a (p.take idx) r tx = true) ∨
      AckDeferredBelow l nm r)
    (hxt : x.t = t) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ [Event.received x]) ∧
    ∀ idx r, (p ++ [Event.received x])[idx]? = some (.received r) →
      needsAck a ((p ++ [Event.received x]).take idx) r = true → r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (p ++ [Event.received x]).length ∧
        (p ++ [Event.received x])[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((p ++ [Event.received x]).take idx) r tx = true) ∨
      AckDeferredBelow (l ++ es) nm r := by
  have htake_lt : ∀ i, i < p.length → (p ++ [Event.received x]).take i = p.take i := fun i hi => by
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
  have hlast : ∀ i r, (p ++ [Event.received x])[i]? = some (.received r) → p.length ≤ i → r = x := by
    intro i r hi hle
    rw [List.getElem?_append_right hle] at hi
    rcases hk : i - p.length with _ | k
    · rw [hk] at hi; simp at hi; exact hi.symm
    · rw [hk] at hi; simp at hi
  refine ⟨?_, ?_⟩
  · intro i j r hij hri hna ⟨ej, hej, hge⟩
    have hjlen : j < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
    have hi_lt : i < p.length := by omega
    rw [List.getElem?_append_left hi_lt] at hri
    rw [htake_lt i hi_lt] at hna ⊢
    by_cases hj_lt : j < p.length
    · rw [List.getElem?_append_left hj_lt] at hej
      rcases hack0 i j r hij hri hna ⟨ej, hej, hge⟩ with ⟨k, tx, hik, hkj, hkp, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hkp,
          hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · have hj_eq : j = p.length := by omega
      subst hj_eq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hej
      simp at hej
      subst hej
      have hge' : r.t + ackDelayMs ≤ t := by rw [← hxt]; exact hge
      rcases hfresh i r hri hna hge' with ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hk_lt, by rw [List.getElem?_append_left hk_lt]; exact hkp,
          hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
  · intro idx r hri hna hle
    by_cases hi_lt : idx < p.length
    · rw [List.getElem?_append_left hi_lt] at hri
      rw [htake_lt idx hi_lt] at hna ⊢
      rcases hfresh idx r hri hna hle with ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, by simp; omega, by rw [List.getElem?_append_left hk_lt]; exact hkp,
          hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · have hrx := hlast idx r hri (by omega)
      subst hrx
      have : ackDelayMs > 0 := by decide
      omega

variable {M Bf Rn Rw Ow : Type}

/-- The ACK deadline certificate for the receive and its native optional
urgent report. The report adds no protocol event or transmission credit. -/
theorem go_slice_acks_urgent {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let es : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    let rest : List (CallsEv Msg) := match optUrg with
      | none => []
      | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)]
    let inc' := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)
    let l' := l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ c) inc.pair x m :: rest
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t →
      AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow l' (slotRecordId at_ c) r := by
  intro t es rest inc' l' hrec
  have ht : s.clock.val ≤ t := by
    rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨hdl, -, -⟩ := TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
    hrel.clock_inv hR hRows ht hrec
  have hp : inc'.proto = inc.proto ++ [Event.received x] := by
    rw [show inc' = TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto]
    cases optUrg <;> simp [es, proj, Entry.event?]
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hres := ackDeadlines_snoc_rx_at_t (es := TcpLayerTopDataGeneralProcEvs.procEv
      (slotRecordId at_ c) inc.pair x m :: rest) (hdl _ hmatch0.in_names inc hmem) (hfresh hrec) hxt
  show AckDeadlinesOkCalls l' (slotRecordId at_ c) inc.agreed inc'.proto ∧ _
  rw [hp]
  exact hres

/-- `ProcOut.acks` for the slice's arrival with no reaction, from
`Recoverable` before the step (which gives `AckDeadlinesOkCalls` of the
record's log) and the strict historic timing premise `hfresh` of the record's
log before the arrival: every owed ACK whose deadline has passed at the
call's clock was sent before its deadline. The new arrival is at the call's
clock, so its own deadline is still ahead. -/
theorem go_slice_acks {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let inc' := TcpLayerTopDataGeneralGoLog.procInc inc [Entry.received x m]
    let l' := l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ c) inc.pair x m]
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t →
      AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow l' (slotRecordId at_ c) r := by
  have h := go_slice_acks_urgent (m := m) (optUrg := none) hrel hR hRows hcs_nm hmatch0 hxt hfresh
  simpa [TcpLayerTopDataProcBurst.optEntry] using h

#print axioms go_slice_acks_urgent

end SliceAcks

end TcpLayerTopDataGeneralGo
