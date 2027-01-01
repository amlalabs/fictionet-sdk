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
import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Frame.ButKarn
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore TcpLayerTopDataProcPos
open TcpLayerArrive (ofNat32 le32_nat)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextSpec

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # The receive side of a processed row: clause bodies and pure lemmas (`TcpLayerTopDataGeneralGoTextSpec`)

The receive-side clauses of `RowMatchesInc`, stated for any row `row` and
any log (agreement `a`, protocol log `p`, octets the user has received
`delivered`), so the text stage of an arrival can be stated from the row
`arrive_text` starts from to the row it leaves, whoever ran the steps
before it (the open-row path after the ACK check, or SYN-SENT's):

* `RcvSyncAt`: `RowMatchesInc.rcv_sync`'s body;
* `RecvBufAt`: `RowMatchesInc.recv_buf_bytes`'s body;
* `RecvEarlyAt`: `RowMatchesInc.recv_early_bytes`'s body;
* `RxUrgentAt`: `RowMatchesInc.rx_urgent_sync`'s body.

Each is the field's body word for word, so `hm.rcv_sync hft hnss` is a
`RcvSyncAt` of the row and its record's last log.

Pure lemmas:

* `sentAcks_advance`: after a segment taken at RCV.NXT `nxt`, every window
  the receiver announced is still inside `[nxt', edge)` for the new RCV.NXT
  `nxt'` (RFC 9293 section 3.10.7.4's first check against the windows RFC
  7323 section 2.4 keeps), given it was inside `[nxt, edge)` before;
* `queued_iff_board`: the positions the receive state holds are exactly
  the ones the row's out-of-order runs cover;
* `and_zero_of_flag`: a control bit the decoded flags do not carry is zero
  in the row's flag octet.
-/

/-- `RowMatchesInc.rcv_sync`'s body for row `row` and log `p`. -/
def RcvSyncAt (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E) (a : Agreed)
    (p : List Event) : Prop :=
  ∃ rs, receiveState a p = some rs ∧
    rs.next = UInt32.ofNat row.recv.next.val ∧
    rs.finDone = row.recv.fin ∧
    (row.recv.fin = false → rs.fin = keptPeerFin row) ∧
    (peerFinSeq a p).isSome = row.recv.fin ∧
    (∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat row.recv.next.val) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat row.recv.next.val) (row.recv.edge.val - row.recv.next.val) y = true) ∧
    (∀ sa ∈ TcpProtoSpec.sentAcks a p, ∀ w,
      TcpProtoSpec.remainingWindow (UInt32.ofNat row.recv.next.val) sa = some w →
      w.1 = UInt32.ofNat row.recv.next.val ∧ w.2 ≤ row.recv.edge.val - row.recv.next.val) ∧
    (∀ y ∈ rs.queued,
      (∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
        ∃ p, r.1 ≤ p ∧ p < r.2 ∧ y = UInt32.ofNat p) ∨ rs.fin = some y)

/-- `RowMatchesInc.recv_buf_bytes`'s body for row `row`, log `p` and the
`delivered` octets the user has received. -/
def RecvBufAt (lwB : PoolProofs.Lawful iR iM) (row : conn.Conn B E) (a : Agreed)
    (p : List Event) (delivered : Nat) : Prop :=
  rcvdData a p = delivered + row.recv_buffer.len.val ∧
  row.recv.next.val - (if row.recv.fin then 1 else 0) =
    row.recv.irs.val + 1 + rcvdData a p ∧
  (row.recv_cold.urgent_signaled = true → row.recv.fin = false →
    row.recv_cold.consumed.val = row.recv.irs.val + 1 + delivered) ∧
  ∀ k, k < row.recv_buffer.len.val →
    let b := ringByteAt lwB row.recv_buffer k
    (peerOctets a p)[delivered + k]? = some (some b) ∧
    (delivered + k, b) ∈ acceptedBytes a p

/-- `RowMatchesInc.recv_buf_bytes` of a row that holds what `RecvBufAt` says. -/
theorem RecvBufAt.clause {lwB : PoolProofs.Lawful iR iM} {row : conn.Conn B E} {a : Agreed} {p : List Event}
    {delivered : Nat} (held : RecvBufAt lwB row a p delivered) :
    rcvdData a p = delivered + row.recv_buffer.len.val ∧
    row.recv.next.val - (if row.recv.fin then 1 else 0) = row.recv.irs.val + 1 + rcvdData a p ∧
    (row.recv_cold.urgent_signaled = true → row.recv.fin = false →
      row.recv_cold.consumed.val = row.recv.irs.val + 1 + delivered) ∧
    (¬ LetGo row → ∀ k, k < row.recv_buffer.len.val →
      let b := ringByteAt lwB row.recv_buffer k
      (peerOctets a p)[delivered + k]? = some (some b) ∧ (delivered + k, b) ∈ acceptedBytes a p) :=
  ⟨held.1, held.2.1, held.2.2.1, fun _ => held.2.2.2⟩

/-- A row that is not let go holds what `RecvBufAt` says. -/
theorem _root_.TcpLayerTopFrame.RowMatchesIncButKarn.recv_buf_at {deviceMtu : U32} {lwB : PoolProofs.Lawful iR iM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (HostCalls.CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : HostForm.Inc Msg}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state) (sent : row.state ≠ .SynSent)
    (held : ¬ LetGo row := by not_let_go) :
    RecvBufAt lwB row inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
  have clause := hm.recv_buf_bytes four sent
  ⟨clause.1, clause.2.1, clause.2.2.1, clause.2.2.2 held⟩

theorem _root_.TcpLayerTopInv.RowMatchesInc.recv_buf_at {deviceMtu : U32} {lwB : PoolProofs.Lawful iR iM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (HostCalls.CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : HostForm.Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state) (sent : row.state ≠ .SynSent)
    (held : ¬ LetGo row := by not_let_go) :
    RecvBufAt lwB row inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
  hm.butKarn.recv_buf_at four sent held

/-- `RowMatchesInc.recv_early_bytes`'s body for row `row` and log `p`. -/
def RecvEarlyAt (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (a : Agreed) (p : List Event) : Prop :=
  ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
    ∀ p', r.1 ≤ p' → p' < r.2 →
      let k := row.recv_buffer.len.val + (p' - row.recv.next.val)
      let b := ringByteAt lwB row.recv_buffer k
      (recvOctets a p).held.lookup (UInt32.ofNat p') = some b ∧
      (p' - (row.recv.irs.val + 1), b) ∈ acceptedBytes a p

/-- `RowMatchesInc.rx_urgent_sync`'s body for row `row`, log `p` and the
`delivered` octets the user has received. -/
def RxUrgentAt (row : conn.Conn B E) (a : Agreed) (p : List Event) (delivered : Nat) : Prop :=
  (rcvUpOffset a p = none →
    row.recv_cold.urgent_signaled = false ∧ row.recv.urgent.val ≤ row.recv.irs.val + 1) ∧
  (∀ v, rcvUpOffset a p = some v →
    row.recv.urgent.val = row.recv.irs.val + 1 + v ∧
    (v ≤ delivered → row.recv_cold.urgent_signaled = false))

/-! ## The announced windows after RCV.NXT advances -/

/-- After a segment taken at RCV.NXT `nxt` (`x.d.rcvNxt`), RCV.NXT moves to
`nxt'` inside `[nxt, edge]`: the windows the receiver announced, trimmed at
`nxt` by the arrival (`sentAcks`), lie inside `[nxt', edge)` and their
remainder at `nxt'` starts there. -/
theorem sentAcks_advance (a : Agreed) (p : List Event) (x : Rx) (nxt nxt' edge : Nat)
    (hpeer : (peerSyn p).isSome = true) (hnxt : x.d.rcvNxt = UInt32.ofNat nxt)
    (hle : nxt ≤ nxt') (hle' : nxt' ≤ edge) (hspan : edge - nxt ≤ 1073741824)
    (h2 : ∀ sa ∈ sentAcks a p, ∀ w, remainingWindow (UInt32.ofNat nxt) sa = some w →
      w.1 = UInt32.ofNat nxt ∧ w.2 ≤ edge - nxt) :
    (∀ w ∈ sentAcks a (p ++ [.received x]), ∀ y,
      le32 (UInt32.ofNat nxt') y = true → inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt') (edge - nxt') y = true) ∧
    (∀ sa ∈ sentAcks a (p ++ [.received x]), ∀ w,
      remainingWindow (UInt32.ofNat nxt') sa = some w →
      w.1 = UInt32.ofNat nxt' ∧ w.2 ≤ edge - nxt') := by
  rw [sentAcks_snoc_rx]
  simp only [hpeer, ↓reduceIte]
  rw [hnxt]
  have hmem : ∀ w ∈ (sentAcks a p).filterMap (remainingWindow (UInt32.ofNat nxt)),
      w.1 = UInt32.ofNat nxt ∧ w.2 ≤ edge - nxt := by
    intro w hw
    obtain ⟨sa, hsa, hrw⟩ := List.mem_filterMap.mp hw
    exact h2 sa hsa w hrw
  refine ⟨?_, ?_⟩
  · intro w hw y hy hin
    obtain ⟨hw1, hw2⟩ := hmem w hw
    rw [hw1, TcpLayerAcceptable.inRange32_eq, ofNat32] at hin
    rw [TcpLayerAcceptable.inRange32_eq, ofNat32]
    rw [le32_nat, ofNat32] at hy
    simp only [decide_eq_true_eq] at hin hy ⊢
    have hyl : y.toNat < 4294967296 := y.toNat_lt
    omega
  · intro sa hsa w hrw
    obtain ⟨hs1, hs2⟩ := hmem sa hsa
    unfold remainingWindow at hrw
    rw [hs1] at hrw
    have hle32 : le32 (UInt32.ofNat nxt) (UInt32.ofNat nxt') = true :=
      le32_ofNat_true hle (by omega)
    have hsub : (UInt32.ofNat nxt' - UInt32.ofNat nxt).toNat = nxt' - nxt :=
      ofNat32_sub_toNat hle (by omega)
    simp only [hle32, ↓reduceIte, hsub] at hrw
    split at hrw
    · obtain rfl := Option.some.inj hrw
      exact ⟨rfl, by dsimp only; omega⟩
    · cases hrw

/-! ## Held positions and the out-of-order runs -/

theorem lookup_some_exists {l : List (UInt32 × UInt8)} {k : UInt32} {v : UInt8}
    (h : l.lookup k = some v) : ∃ e ∈ l, e.1 = k := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · exact ⟨(k', v'), List.mem_cons_self, hk.symm⟩
    · have e : List.lookup k ((k', v') :: tl) = tl.lookup k := by
        have hb : (k == k') = false := by simp [hk]
        simp only [List.lookup, hb]
      rw [e] at h
      obtain ⟨e', he, he1⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ he, he1⟩

theorem mem_boardSeqs_of {b : Board} {r : Nat × Nat} (hr : r ∈ b) {q : Nat}
    (h1 : r.1 ≤ q) (h2 : q < r.2) : UInt32.ofNat q ∈ boardSeqs b := by
  simp only [boardSeqs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨r, hr, q - r.1, by omega, by congr 1; omega⟩

theorem exists_of_mem_boardSeqs {b : Board} {y : UInt32} (hy : y ∈ boardSeqs b) :
    ∃ r ∈ b, ∃ q, r.1 ≤ q ∧ q < r.2 ∧ y = UInt32.ofNat q := by
  simp only [boardSeqs, List.mem_flatMap, List.mem_map, List.mem_range] at hy
  obtain ⟨r, hr, k, hk, rfl⟩ := hy
  exact ⟨r, hr, r.1 + k, by omega, by omega, rfl⟩

/-- The pending receive state holds the byte runs and any queued FIN. -/
theorem queued_iff_board_or_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState)
    (hrs : receiveState a p = some rs) (pending : rs.finDone = false)
    (hqu : ∀ y ∈ rs.queued,
      (∃ r ∈ boardOf (lwE.view row.early.rows) row.early.len,
        ∃ q, r.1 ≤ q ∧ q < r.2 ∧ y = UInt32.ofNat q) ∨ rs.fin = some y)
    (hearly : RecvEarlyAt lwB lwE row a p) :
    ∀ y, y ∈ rs.queued ↔
      y ∈ boardSeqs (boardOf (lwE.view row.early.rows) row.early.len) ∨ rs.fin = some y := by
  intro y
  constructor
  · intro hy
    rcases hqu y hy with ⟨r, hr, q, h1, h2, rfl⟩ | fin
    · exact Or.inl (mem_boardSeqs_of hr h1 h2)
    · exact Or.inr fin
  · rintro (hy | fin)
    · obtain ⟨r, hr, q, h1, h2, rfl⟩ := exists_of_mem_boardSeqs hy
      obtain ⟨hlk, -⟩ := hearly r hr q h1 h2
      obtain ⟨e, he, he1⟩ := lookup_some_exists hlk
      have hc := recvOctets_held_subset_queued a p rs hrs e he
      rw [he1, List.contains_eq_mem, decide_eq_true_eq] at hc
      exact hc
    · rcases receiveState_fin_contained a p rs hrs y fin with completed | held
      · rw [pending] at completed
        cases completed
      · exact List.contains_iff_mem.mp held

/-! ## Control bits -/

/-- A bit `arrive.has` reads as unset is zero in the flag octet. -/
theorem and_zero_of_flag {f b : U8} {v : Bool} (hh : arrive.has f b = ok v) (hv : v = false) :
    (f &&& b) = 0#u8 := by
  obtain ⟨r, hr, hp⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.has_spec f b)
  rw [hh] at hr
  have hvr : v = r := TcpLayerArrive.ok_inj hr
  rw [← hvr, hv] at hp
  have h0 : f.val &&& b.val = 0 := by
    by_contra hne
    simp [hne] at hp
  exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact h0)

/-- A bit `arrive.has` reads as set is nonzero in the flag octet. -/
theorem ne_zero_of_flag {f b : U8} {v : Bool} (hh : arrive.has f b = ok v) (hv : v = true) :
    ((f &&& b) != 0#u8) = true := by
  obtain ⟨r, hr, hp⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.has_spec f b)
  rw [hh] at hr
  have hvr : v = r := TcpLayerArrive.ok_inj hr
  rw [← hvr, hv] at hp
  have h0 : f.val &&& b.val ≠ 0 := by simpa using hp.symm
  simp only [bne_iff_ne, ne_eq]
  intro e
  apply h0
  have := congrArg UScalar.val e
  simpa [UScalar.val_and] using this

#print axioms sentAcks_advance
#print axioms queued_iff_board_or_fin
#print axioms and_zero_of_flag

end TcpLayerTopDataGeneralGoTextSpec
