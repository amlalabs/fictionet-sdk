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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopDataGeneralGo: Karn's state on the slice: third duplicate, write-back and RTT reactions -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section SliceTrace
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec in
/-- The ACK writer clears Karn on a fresh loss. Every original send in the
extended history has that loss entry after it. -/
theorem go_slice_third_duplicate_karn {before after : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64} {ece reduced : Bool}
    {tr : List (Entry Msg)} (t : Nat)
    (hdup : (((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true)
    (hguard : DuplicateFirstGuard before seg.window)
    (hout : AckDuplicateOutcome before after seg ack ece) :
    after.karn.active = false ∧
      let y := UInt32.ofNat before.send.una.val
      let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
        after.congestion.mss.val⟩
      let tr' := tr ++ (Entry.lossDetected t y ::
        TcpLayerTopDataProcBurst.optEntry (some cv) (Entry.congestion t) ++
        TcpLayerTopDataProcBurst.optCwnd reduced t)
      ∀ i sx m, tr'[i]? = some (.sent sx m) →
        ∃ k, i < k ∧ k < tr'.length ∧ tr'[k]? = some (.lossDetected t y) := by
  refine ⟨(hout.2.2.2.1 hdup hguard).2.1, ?_⟩
  dsimp only
  let y := UInt32.ofNat before.send.una.val
  let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
    after.congestion.mss.val⟩
  let rest : List (Entry Msg) := Entry.lossDetected t y ::
    TcpLayerTopDataProcBurst.optEntry (some cv) (Entry.congestion t) ++
    TcpLayerTopDataProcBurst.optCwnd reduced t
  intro i sx m hi
  change (tr ++ rest)[i]? = some (.sent sx m) at hi
  have hlt : i < tr.length := by
    by_contra h
    rw [List.getElem?_append_right (Nat.le_of_not_gt h)] at hi
    have hmem := List.mem_of_getElem? hi
    cases reduced <;>
      simp [rest, TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] at hmem
  change ∃ k, i < k ∧ k < (tr ++ rest).length ∧ (tr ++ rest)[k]? = some (.lossDetected t y)
  refine ⟨tr.length, hlt, ?_, ?_⟩
  · simp [rest]
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

#print axioms go_slice_third_duplicate_karn

open TcpLayerTopDataProcText in
/-- The acknowledged row's Karn marker survives the remaining writes on
the established, pre-FIN receive path. -/
theorem go_slice_karn_writeback (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) {c c2 c3 c4 c5 c6 row : conn.Conn B E}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {bytes : Slice U8}
    (env : OpenEnv lwB lwE c a p rs) (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg })
    (hpost : ArriveTextOpenPost lwB lwE c5 c6 sg bytes)
    (htail : c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
      row = { c6 with owes := c6.owes || tailOwes c6 u }) :
    row.karn = c2.karn := by
  obtain ⟨hk, _, _, _, hstage⟩ := go_stage_rx_with_karn lwB lwE env (Or.inl hest) hgo (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 hc4a hc4b hc5a hc5b
  have hstate : c6.state = .Established := by rw [hpost.1]; exact (hk.2.2.2.1.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest
  obtain ⟨_, _, heq⟩ := htail (by rw [hstate]; intro h; cases h)
  rw [heq]
  change c6.karn = c2.karn
  rw [hpost.1]
  exact hstage.1

#print axioms go_slice_karn_writeback

open TcpLayerTopDataGeneralGoAckObs in
private theorem reaction_not_sent {e : Entry Msg} (reaction : ReactEntry e) (sent : Tx)
    (more : SendMore) : e ≠ .sent sent more := by
  intro selected
  rcases reaction with ⟨_, _, same⟩ | ⟨_, _, same⟩ | ⟨_, _, same⟩ |
    ⟨_, same⟩ | ⟨_, _, same⟩ <;> rw [same] at selected <;> cases selected

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
private theorem karn_reaction_append (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {es : List (Entry Msg)} (reaction : ∀ e ∈ es, ReactEntry e)
    (prior : Fld.karn_sync.holds lwB lwE l nm row inc) :
    Fld.karn_sync.holds lwB lwE l nm row (procInc inc es) := by
  induction es generalizing inc with
  | nil =>
    simpa only [procInc, List.map_nil, List.append_nil] using prior
  | cons e es ih =>
    have frame : FieldKept .karn_sync nm l l inc (Inc.appendOwn inc [.entry e]) :=
      karn_kept_snoc (fun sent more selected =>
        (reaction_not_sent (reaction e List.mem_cons_self) sent more selected).elim)
    have next := frame B E iR iM eR eM lwB lwE row prior
    have result := ih (inc := Inc.appendOwn inc [.entry e])
      (fun elt inTail => reaction elt (List.mem_cons_of_mem _ inTail)) next
    simpa only [procInc, Inc.appendOwn, List.map_cons, List.append_assoc,
      List.singleton_append] using result

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopDataGeneralGoLog
  TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in

/-- When an advancing ACK keeps a Karn marker or starts with none, its
shifted send range keeps the Karn history field across the receive and reaction. -/
theorem advancing_ack_karn_received (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c after row : conn.Conn B E} {l l' : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {ack : U64}
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (four : HasFourTuple c.state)
    (native : AckAdvancingKarn c after ack) (marker : row.karn = after.karn)
    (una : row.send.una.val = ack.val) (advancing : c.send.una.val ≤ ack.val)
    (maxSeq : row.send.max = c.send.max) (stamps : row.agreed.stamps = c.agreed.stamps)
    (inactive : row.agreed.stamps = .Off → row.karn.active = false → c.karn.active = false)
    {es : List (Entry Msg)} (reaction : ∀ e ∈ es, ReactEntry e) :
    Fld.karn_sync.holds lwB lwE l' nm row (procInc inc (.received x m :: es)) := by
  have before : Fld.karn_sync.holds lwB lwE l nm row inc := by
    dsimp only [Fld.holds]
    intro _
    obtain ⟨activeBefore, inactiveBefore, onBefore⟩ := matched.karn_sync four
    refine ⟨?_, ?_, ?_⟩
    · intro active
      have ⟨wasActive, beyond, _⟩ := native.2.2 (by rw [← marker]; exact active)
      obtain ⟨_, upper, i, sent, more, index, entry, time, stream, once, occupies⟩ :=
        activeBefore wasActive
      have seqEq : row.karn.seq = c.karn.seq := by rw [marker, native.1]
      have timeEq : row.karn.sent_at = c.karn.sent_at := by rw [marker, native.2.1]
      rw [una, seqEq, timeEq, maxSeq]
      exact ⟨beyond, upper, i, sent, more, index, entry, time, stream, once, occupies⟩
    · intro ts stopped i sent more index entry stream once y lower upper occupies
      exact inactiveBefore (stamps ▸ ts) (inactive ts stopped) i sent more index entry stream once y
        (by rw [una] at lower; exact advancing.trans lower)
        (by rw [maxSeq] at upper; exact upper) occupies
    · intro active
      have ⟨wasActive, _, _⟩ := native.2.2 (by rw [← marker]; exact active)
      exact stamps ▸ onBefore wasActive
  have kept : FieldKept .karn_sync nm l l' inc (procInc inc [.received x m]) :=
    rxQuiet_karn (nm := nm) (l := l) (l' := l') (inc := inc) (x := x) (m := m)
  have received := kept B E iR iM eR eM lwB lwE row before
  have result := karn_reaction_append lwB lwE reaction received
  simpa only [procInc, List.map_cons, List.map_nil, List.nil_append, List.append_assoc,
    List.singleton_append] using result

#print axioms advancing_ack_karn_received

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
/-- A recorded RTT sample follows every original send when the reaction clears
the Karn marker. -/
theorem karn_cleared_by_rtt_reaction (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {row : conn.Conn B E} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (cleared : row.karn.active = false)
    (reaction : ∀ e ∈ es, ReactEntry e)
    {j t delay : Nat} (sample : es[j]? = some (.rtt t delay)) :
    Fld.karn_sync.holds lwB lwE l nm row (procInc inc (.received x m :: es)) := by
  dsimp only [Fld.holds]
  intro _
  refine ⟨?_, ?_, fun active => by rw [cleared] at active; cases active⟩
  · rw [cleared]
    intro active
    cases active
  · rw [procInc_entries, ← List.singleton_append, ← List.append_assoc]
    intro _ _ i sent more _ entry _ _ _ _ _ _
    let prefixLog := entries inc.log ++ [Entry.received x m]
    have sendBefore : i < prefixLog.length := by
      by_contra late
      have outside : prefixLog.length ≤ i := Nat.le_of_not_gt late
      change (prefixLog ++ es)[i]? = _ at entry
      rw [List.getElem?_append_right outside] at entry
      exact reaction_not_sent (reaction (.sent sent more) (List.mem_of_getElem? entry))
        sent more rfl
    let point := prefixLog.length + j
    have pointGe : prefixLog.length ≤ point := Nat.le_add_right _ _
    have pointEntry : (prefixLog ++ es)[point]? = some (.rtt t delay) := by
      rw [List.getElem?_append_right pointGe, Nat.add_sub_cancel_left]
      exact sample
    have pointBound := (List.getElem?_eq_some_iff.mp pointEntry).1
    exact Or.inl ⟨point, t, delay, Nat.lt_of_lt_of_le sendBefore pointGe, pointBound, pointEntry⟩

#print axioms karn_cleared_by_rtt_reaction

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec
  TcpLayerTopDataGeneralGoLog TcpLayerTopFrame in

/-- The fresh loss and final row frame establish Karn's matched-row field
for the receive log, including an optional urgent report. -/
theorem go_slice_third_duplicate_karn_field (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {before after row : conn.Conn B E} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {urgent : Option Nat}
    {seg : arrive.Seg} {ack : U64} {ece reduced : Bool}
    (hdup : (((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true)
    (hguard : DuplicateFirstGuard before seg.window)
    (hout : AckDuplicateOutcome before after seg ack ece)
    (hrow : row.karn = after.karn) :
    let ur : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry urgent (fun n => Entry.report x.t (.urgent n))
    let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
      after.congestion.mss.val⟩
    let rest := Entry.lossDetected x.t (UInt32.ofNat before.send.una.val) ::
      TcpLayerTopDataProcBurst.optEntry (some cv) (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd reduced x.t
    Fld.karn_sync.holds lwB lwE l nm row (procInc inc ((Entry.received x m :: ur) ++ rest)) := by
  let ur : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry urgent (fun n => Entry.report x.t (.urgent n))
  have ⟨hclear, hwitness⟩ :=
    go_slice_third_duplicate_karn (tr := entries inc.log ++ Entry.received x m :: ur)
      (reduced := reduced) x.t hdup hguard hout
  have hclear' : row.karn.active = false := by rw [hrow, hclear]
  dsimp only [Fld.holds]
  intro _
  refine ⟨?_, ?_, fun h => by rw [hclear'] at h; cases h⟩
  · intro h
    rw [hclear'] at h
    cases h
  · rw [TcpLayerTopDataGeneralGoLog.procInc_entries, ← List.append_assoc]
    intro _ _ i sx more _ hsent _ _ _ _ _ _
    obtain ⟨k, hik, hlen, hk⟩ := hwitness i sx more hsent
    exact Or.inr ⟨k, .lossDetected x.t _, hik, hlen, hk, trivial⟩

#print axioms go_slice_third_duplicate_karn_field

end SliceTrace

end TcpLayerTopDataGeneralGo
