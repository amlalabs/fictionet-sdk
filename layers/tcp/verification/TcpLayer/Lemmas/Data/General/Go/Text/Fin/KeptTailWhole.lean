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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Rfc.Fin.ReceiveArrivalOpenFinTaken
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoTextFin

/-! # The receive queue of an accepted FIN segment (`TcpLayerTopDataGeneralGoTextFin`)

`text_fin_queue`: on a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that has
not taken the peer's FIN and keeps none, an acceptable segment without SYN,
with FIN, processed, runs `arrive_text` from row `c` to row `c'`. The decision
that queues the positions `c'` holds and the FIN `c'` keeps
(`boardSeqs` of its runs, then `keptPeerFin c'`) meets `ReceiveQueueOk`
(RFC 9293 section 3.10.7.4: text from RCV.NXT is taken in order, the rest
held; the eighth check takes a FIN only in order; RFC 2018 section 8).

The Rust facts follow from `TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`,
by case:

* (A) the FIN taken in order: the held runs are cleared and no FIN is kept,
  so nothing is queued;
* (B) the text whole at the receive edge: the FIN is at the edge, not offered
  (`FinNotOffered`), and the queue is the FIN-free run's
  (`TcpLayerTopDataProcRfc.receiveArrival_open_nofin`);
* (C) not in order: not offered, as (B); or offered, with RCV.NXT of the
  FIN-free run below the FIN, and `hold_fin` keeps the queue at or before the
  FIN (`TcpLayerTopDataProcRfcFin.receiveQueueOk_open_fin_offered`): every held
  run ending below it, or the run reaching it cut at it with the FIN kept, or
  the runs from it dropped.

`text_open_queue`: the same for an acceptable segment without FIN, whose
run keeps no FIN (`arrive_text_nofin_open_bytes_with_fin_frame`), so the
queue is the held runs' (`receiveArrival_open_nofin`).

`text_fin_zero_queue`: the FIN segment let through by the zero-window
allowance (not acceptable, RCV.WND = 0): the window `[RCV.NXT, RCV.EDGE)` is
empty, so (A) queues nothing, and in (B) and (C) the row is the FIN-free one
(the FIN is never kept below an empty edge), which holds no run; the decision
queues nothing and takes nothing.
-/

/-! ## Boards of a cut or shortened run table -/

theorem mem_take_map {l : List assemble.Run} {len : Nat} {r : Nat × Nat}
    (h : r ∈ List.map (fun r : assemble.Run => (r.start.val, r.«end».val)) (List.take len l)) :
    ∃ k, ∃ hk : k < l.length, k < len ∧
      r = ((l[k]'hk).start.val, (l[k]'hk).«end».val) := by
  obtain ⟨run, hrun, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hrun
  have hk' : k < min len l.length := by rwa [List.length_take] at hk
  refine ⟨k, by omega, by omega, ?_⟩
  rw [← hget, List.getElem_take]

theorem getElem_mem_take_map {l : List assemble.Run} {len k : Nat}
    (hk : k < l.length) (hkl : k < len) :
    ((l[k]'hk).start.val, (l[k]'hk).«end».val) ∈
      List.map (fun r : assemble.Run => (r.start.val, r.«end».val)) (List.take len l) := by
  have hk' : k < (List.take len l).length := by rw [List.length_take]; omega
  have hmem := List.getElem_mem hk'
  rw [List.getElem_take] at hmem
  exact List.mem_map.mpr ⟨_, hmem, rfl⟩

theorem mem_boardSeqs_inBoard {b : Board} {y : UInt32} (hy : y ∈ boardSeqs b) :
    ∃ q, inBoard b q ∧ y = UInt32.ofNat q := by
  simp only [boardSeqs, List.mem_flatMap, List.mem_map, List.mem_range] at hy
  obtain ⟨r, hr, k, hk, rfl⟩ := hy
  exact ⟨r.1 + k, ⟨r, hr, by omega, by omega⟩, rfl⟩

/-- Every active run ends below `fin`: so does every position the board holds. -/
theorem inBoard_below {l : List assemble.Run} {len fin : Nat}
    (hbefore : ∀ k (h : k < l.length), k < len → (l[k]'h).«end».val < fin)
    {q : Nat}
    (hq : ∃ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.«end».val)) (List.take len l),
      r.1 ≤ q ∧ q < r.2) :
    q < fin := by
  obtain ⟨r, hr, -, h2⟩ := hq
  obtain ⟨k, hk, hkl, rfl⟩ := mem_take_map hr
  dsimp only at h2
  have := hbefore k hk hkl
  omega

/-- The runs before `index`, each ending below `fin`: their positions are the
old board's, below `fin`. -/
theorem inBoard_prefix {l : List assemble.Run} {len index fin : Nat}
    (hidx : index < len)
    (hbefore : ∀ k (h : k < l.length), k < index → (l[k]'h).«end».val < fin)
    {q : Nat}
    (hq : ∃ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.«end».val)) (List.take index l),
      r.1 ≤ q ∧ q < r.2) :
    (∃ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.«end».val)) (List.take len l),
      r.1 ≤ q ∧ q < r.2) ∧ q < fin := by
  obtain ⟨r, hr, h1, h2⟩ := hq
  obtain ⟨k, hk, hkl, rfl⟩ := mem_take_map hr
  dsimp only at h1 h2
  have := hbefore k hk hkl
  exact ⟨⟨_, getElem_mem_take_map hk (by omega), h1, h2⟩, by omega⟩

/-- The run at `index` cut at `fin` (inside it) and the runs up to it kept:
their positions are the old board's, below `fin`. -/
theorem inBoard_cut {l l' : List assemble.Run} {len index m fin : Nat}
    {run : assemble.Run} {finU : U64}
    (hidx : index < len) (hlen : len ≤ l.length)
    (hget : l[index]? = some run) (hfv : finU.val = fin)
    (hview : l' = l.set index { run with «end» := finU })
    (hend : fin ≤ run.«end».val)
    (hbefore : ∀ k (h : k < l.length), k < index → (l[k]'h).«end».val < fin)
    (hm : m = index + 1)
    {q : Nat}
    (hq : ∃ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.«end».val)) (List.take m l'),
      r.1 ≤ q ∧ q < r.2) :
    (∃ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.«end».val)) (List.take len l),
      r.1 ≤ q ∧ q < r.2) ∧ q < fin := by
  obtain ⟨r, hr, h1, h2⟩ := hq
  obtain ⟨k, hk, hkm, rfl⟩ := mem_take_map hr
  dsimp only at h1 h2
  have hil : index < l.length := by omega
  have hkl : k < l.length := by
    have h := hk
    rw [hview, List.length_set] at h
    exact h
  have hrun : l[index]'hil = run := by
    rw [List.getElem?_eq_getElem hil] at hget
    exact Option.some.inj hget
  have hcell : l'[k]'hk = if index = k then { run with «end» := finU } else l[k]'hkl := by
    subst hview
    rw [List.getElem_set]
  by_cases same : index = k
  · rw [ite_eq_left same] at hcell
    rw [hcell] at h1 h2
    dsimp only at h1 h2
    have hm' := getElem_mem_take_map (len := len) hil hidx
    rw [hrun] at hm'
    refine ⟨⟨_, hm', h1, ?_⟩, by omega⟩
    show q < run.«end».val
    omega
  · rw [ite_eq_right same] at hcell
    rw [hcell] at h1 h2
    have := hbefore k hkl (by omega)
    exact ⟨⟨_, getElem_mem_take_map hkl (by omega), h1, h2⟩, by omega⟩

theorem not_offered {n f e : Nat} (h : ¬ (n ≤ f ∧ f < e)) : f < n ∨ e ≤ f := by
  omega

/-- Two positions in one window below 2^30 that agree mod 2^32 are equal; so a
position below the FIN cannot be the FIN's. -/
private theorem mod_window_ne {n m q f e : Nat} (hnm : n ≤ m) (hmq : m ≤ q) (hqf : q < f)
    (hfe : f < e) (hspan : e - n ≤ 1073741824) (hmod : f % 4294967296 = q % 4294967296) :
    False := by
  omega

private theorem lt32_window {n q f e : Nat} (hnq : n ≤ q) (hqf : q < f) (hfe : f < e)
    (hspan : e - n ≤ 1073741824) : lt32 (UInt32.ofNat q) (UInt32.ofNat f) = true := by
  rw [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  simp only [decide_eq_true_eq]
  omega

private theorem add_lt_of_lt_sub_aux {a b c : Nat} (h : b < c - a) : a + b < c := by
  omega

section Queue

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The receive side after an offered FIN not reached** (arm (C) of
`arrive_text_fin_board` with the FIN's place in the window): RCV.NXT stops at
the FIN-free run's, below the FIN; the FIN is kept at the run reaching it, or
discarded with the runs from it, or every held run ends below it. The row
after the run meets the receive-side clauses against the log with the
arrival appended. -/
theorem text_fin_held (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hpeer : (peerSyn p).isSome = true)
    (hest : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hpost0 : ArriveTextOpenPost lwB lwE c c0 (TcpLayerTopCloseArriveFinTake.finFree sg) bytes)
    (hnk0 : ¬ TcpLayerArrive.KeptFin c0)
    (hoff_lo : c.recv.next.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val)
    (hoff_hi : lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val)
    (hlt : c0.recv.next.val < lifted c.recv.next.val sg.seq.val + sg.text.val)
    (hheld : TcpLayerTopCloseArriveFinTake.FinHeldBoard iR iM eR eM lwE c0 c'
      (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val) :
    RcvSyncAt lwE c' a (p ++ [.received x]) ∧
    RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  -- The FIN-free run `c0`.
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, hcons1, hcons2, hsig, -, -, htake⟩ := hpost
  dsimp only [TcpLayerTopCloseArriveFinTake.finFree] at htake
  have hn_ge := htake.next_lower
  have hn_le := htake.next_upper
  have hlen' := htake.length
  have hruns' := htake.runs
  have hcov := htake.covered
  have hstop := htake.first_gap
  have hb1sub := htake.retained
  have hold := htake.old_bytes
  have hnew := htake.new_bytes
  have hb1bytes := htake.queued_bytes
  dsimp only at hn_ge hn_le hlen' hruns' hcov hstop hb1sub hold hnew hb1bytes
  have hedge0 : c0.recv.edge = c.recv.edge := by rw [heq]
  have hfin0' : c0.recv.fin = c.recv.fin := by rw [heq]
  have hirs0 : c0.recv.irs = c.recv.irs := by rw [heq]
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, hsa2, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have hrfin' : rs.fin = none := (hrfin hfin0).trans
    ((keptPeerFin_none_iff c).2 (fun ⟨_, lo, hi⟩ => hnoKept ⟨lo, hi⟩))
  obtain ⟨hrcvd, hnxt_rcvd, hsig0, hbytes0⟩ := hbuf
  have hnxt_rcvd' : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by
    rw [hfin0] at hnxt_rcvd; simpa using hnxt_rcvd
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  set b1 := boardOf (lwE.view c0.early.rows) c0.early.len with hb1
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hb1_win : ∀ seg ∈ b1, c0.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns'.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 := by
    intro y
    simpa only [hb0, hrfin', reduceCtorEq, or_false] using
      queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly y
  -- The cases of the held FIN: the row's runs lie in the FIN-free run's, below the FIN; the
  -- FIN is kept or not; the receiving side is the FIN-free run's.
  obtain ⟨hsubq, hkept, hrecv', hbuf', hsig', hcons'⟩ :
      (∀ q, inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) q → inBoard b1 q ∧ q < (lifted c.recv.next.val sg.seq.val + sg.text.val)) ∧
      (keptPeerFin c' = none ∨ keptPeerFin c' = some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val))) ∧
      c'.recv = c0.recv ∧ c'.recv_buffer = c0.recv_buffer ∧
      c'.recv_cold.urgent_signaled = c0.recv_cold.urgent_signaled ∧
      c'.recv_cold.consumed = c0.recv_cold.consumed := by
    obtain ⟨ao, -, ⟨hc1A, hreason⟩ |
      ⟨hlo, hhi, index, run, hidx, hget, hend, hbefore, ⟨-, fin, tbl, n, hfv, hn, hview, hc1K⟩ |
        ⟨-, mask, -, hc1D⟩⟩⟩ := hheld
    · rw [hc1A]
      refine ⟨fun q hq => ⟨hq, ?_⟩, Or.inl ((keptPeerFin_none_iff _).2
        (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)), rfl, rfl, rfl, rfl⟩
      rcases hreason with h | h | h
      · omega
      · omega
      · exact inBoard_below h hq
    · have hcond : c0.recv.fin = false ∧ c0.recv.next.val ≤ fin.val ∧
          fin.val < c0.recv.edge.val :=
        ⟨by rw [hfin0', hfin0], by rw [hfv]; exact Nat.le_of_lt hlo, by rw [hedge0, hfv]; exact hhi⟩
      have hk : keptPeerFin c' = some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) := by
        rw [hc1K]
        show (if c0.recv.fin = false ∧ c0.recv.next.val ≤ fin.val ∧ fin.val < c0.recv.edge.val then
          some (UInt32.ofNat fin.val) else none) = _
        rw [ite_eq_left hcond, hfv]
      refine ⟨?_, Or.inr hk, by rw [hc1K], by rw [hc1K], by rw [hc1K], by rw [hc1K]⟩
      intro q hq
      rw [hc1K] at hq
      exact inBoard_cut (l := (lwE.view c0.early.rows).val) (len := c0.early.len.val) hidx
        hruns'.len_le hget hfv hview hend hbefore hn hq
    · have hk : keptPeerFin c' = none := by rw [hc1D]; exact keptPeerFin_fresh _ rfl
      refine ⟨?_, Or.inl hk, by rw [hc1D], by rw [hc1D], by rw [hc1D], by rw [hc1D]⟩
      intro q hq
      rw [hc1D] at hq
      exact inBoard_prefix (l := (lwE.view c0.early.rows).val) (len := c0.early.len.val) hidx
        hbefore hq
  set b' := boardOf (lwE.view c'.early.rows) c'.early.len with hb'
  have hb'_win : ∀ q, inBoard b' q → c0.recv.next.val ≤ q ∧ q < c.recv.edge.val := by
    intro q hq
    obtain ⟨⟨r, hr, h1, h2⟩, -⟩ := hsubq q hq
    have := hb1_win r hr
    omega
  -- The FIN's place is queued exactly when it is kept.
  have hfinEq : (if x.d.queued.contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) then some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) else none) =
      keptPeerFin c' := by
    rcases hkept with hk | hk
    · have hnot : x.d.queued.contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        rw [hq, hk, Option.toList_none, List.append_nil] at hc
        obtain ⟨r, hr, q, h1, h2, heqq⟩ := exists_of_mem_boardSeqs (List.contains_iff_mem.mp hc)
        have hinb : inBoard b' q := ⟨r, hr, h1, h2⟩
        have hqf := (hsubq q hinb).2
        have hqw := hb'_win q hinb
        have hmod : (lifted c.recv.next.val sg.seq.val + sg.text.val) % 4294967296 = q % 4294967296 := by
          have := congrArg UInt32.toNat heqq; simpa [TcpLayerArrive.ofNat32] using this
        exact mod_window_ne hn_ge hqw.1 hqf hoff_hi hspan hmod
      rw [hnot, hk]; rfl
    · have hyes : x.d.queued.contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) = true := by
        rw [hq, hk]; simp
      rw [hyes, hk]; rfl
  -- The log after the arrival.
  have hfin_lo' : c.recv.next.val ≤
      lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
    rw [hpos_eq, hlen_eq]; exact hoff_lo
  have hfin_hi' : lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length <
      c.recv.edge.val := by
    rw [hpos_eq, hlen_eq]; exact hoff_hi
  have hnxt'_lt : c0.recv.next.val <
      lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
    rw [hpos_eq, hlen_eq]; exact hlt
  have hcov'' : ∀ q, c.recv.next.val ≤ q → q < c0.recv.next.val →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length) := by
    rw [hpos_eq, hlen_eq]
    intro q h1 h2
    exact (hcov q h1 h2).imp id (fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.min_le_left _ _)⟩)
  have hstop'' : ¬ (inBoard b0 c0.recv.next.val ∨
      (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ c0.recv.next.val ∧
       c0.recv.next.val < lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)) := by
    rw [hpos_eq, hlen_eq]
    rintro (h | ⟨h1, h2⟩)
    · exact hstop (Or.inl h)
    · exact hstop (Or.inr ⟨h1, Nat.lt_min.mpr ⟨h2, Nat.lt_trans h2 hoff_hi⟩⟩)
  obtain ⟨hrs', hrcvd'⟩ := TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_held a p x rs b0
    c.recv.next.val c0.recv.next.val c.recv.edge.val hverd hact hnosyn hfin hpeer hest hrs hrn
    hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hfin_lo' hfin_hi' hn_ge
    hnxt'_lt hcov'' hstop''
  rw [hpos_eq, hlen_eq] at hrs'
  rw [hfinEq] at hrs'
  have beforeFin : ∀ q, c.recv.next.val ≤ q → (q < c0.recv.next.val ∨ inBoard b' q) →
      (match (generalizing := false) keptPeerFin c' with
        | none => true | some f => lt32 (UInt32.ofNat q) f) = true := by
    intro q lo sc
    have hqf : q < lifted c.recv.next.val sg.seq.val + sg.text.val := by
      rcases sc with h | h
      · exact Nat.lt_trans h hlt
      · exact (hsubq q h).2
    rcases hkept with hk | hk
    · rw [hk]
    · rw [hk]
      change lt32 (UInt32.ofNat q)
        (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) = true
      exact lt32_window lo hqf hoff_hi hspan
  have queuedBytes : ∀ q, inBoard b' q → UInt32.ofNat q ∈ x.d.queued := by
    intro q hq'
    rw [hq]
    apply List.mem_append_left
    obtain ⟨run, member, lower, upper⟩ := hq'
    simp only [boardSeqs, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨run, member, q - run.1, by omega, by congr 1; omega⟩
  have boardAt : ∀ q, c.recv.next.val ≤ q → q < c.recv.edge.val →
      (q < c0.recv.next.val ∨ inBoard b' q) → (UInt32.ofNat q ∈ rs.queued ↔ inBoard b0 q) := by
    intro q lo hi _
    rw [hq0, mem_boardSeqs_iff hb0_win (by omega) lo hi]
  have hcovX : ∀ q, c.recv.next.val ≤ q → q < c0.recv.next.val →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hcov
  have hb'sub : ∀ q, inBoard b' q →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]
    intro q hq'
    exact hb1sub q (hsubq q hq').1
  have hoct := TcpLayerTopDataProcRfc.recvOctets_and_acceptedBytes_snoc_process_text a p x rs b0 b'
    c.recv.irs.val c.recv.next.val c0.recv.next.val c.recv.edge.val
    (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val))) false
    (fin' := keptPeerFin c') hverd hact hnosyn hpeer hrs hrn hrfd' (fun h => by cases h)
    (fun _ => hrfin') beforeFin (queue := x.d.queued) (by simpa using hrs') queuedBytes boardAt
    hnxt hwnd hnext_lo hle hspan hdlen hsa1 hn_ge hn_le hcovX hb'_win hb'sub hnxt_rcvd'
    (fun q hin => by
      obtain ⟨r, hr, h1, h2⟩ := hin
      exact hearly r hr q h1 h2)
  dsimp only at hoct
  rw [hpos_eq] at hoct
  obtain ⟨hab_mono, hpo_old, hpo_new, hheld⟩ := hoct
  have hseg_byte : ∀ q, ¬ inBoard b0 q →
      (max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
        q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val) →
      x.seg.data.getD (q - lifted c.recv.next.val sg.seq.val) 0 =
        UInt8.ofNat (bytes.val.getD (sg.at.val + (q - lifted c.recv.next.val sg.seq.val))
          0#u8).val := by
    intro q _ hacc
    exact hdata _ (by have := Nat.max_le.mp hacc.1; have := Nat.lt_min.mp hacc.2; omega)
  have hfc' : c'.recv.fin = false := by rw [hrecv', hfin0', hfin0]
  refine ⟨?_, ?_, ?_⟩
  · -- `rcv_sync`
    obtain ⟨hs1, hs2⟩ := sentAcks_advance a p x c.recv.next.val c0.recv.next.val c.recv.edge.val
      hpeer hnxt hn_ge hn_le hspan (fun sa hsa w hw => hsa2 sa hsa w hw)
    refine ⟨_, hrs', (by rw [hrecv']), (by rw [hfc']), (fun _ => rfl), ?_, ?_, ?_, ?_⟩
    · rw [hfc']; unfold peerFinSeq; rw [hrs']; rfl
    · rw [hrecv', hedge0]; exact hs1
    · rw [hrecv', hedge0]; exact hs2
    · intro y hy
      rw [hq] at hy
      rcases List.mem_append.mp hy with hb | hk'
      · exact Or.inl (exists_of_mem_boardSeqs hb)
      · right
        cases hkk : keptPeerFin c' with
        | none => rw [hkk] at hk'; cases hk'
        | some v =>
          rw [hkk] at hk'
          simp at hk'
          simp [hk']
  · -- `recv_buf_bytes`
    unfold RecvBufAt
    rw [hrecv', hbuf', hsig', hcons']
    refine ⟨by rw [hrcvd']; omega, ?_, ?_, ?_⟩
    · rw [hfin0', hfin0, hirs0, hrcvd']; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      rw [← Nat.add_assoc, ← hnxt_rcvd', Nat.add_sub_cancel' hn_ge]
    · intro hs _
      rw [hirs0]
      cases hu : (((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.URG) != 0#u8)
      · have hc := hcons2 hu
        rw [hsig, hu] at hs
        simp only [Bool.false_and, Bool.false_or] at hs
        rw [hc]
        exact hsig0 hs hfin0
      · rw [hcons1 hu]; omega
    · intro k hk
      dsimp only
      by_cases hkl : k < c.recv_buffer.len.val
      · rw [hold k hkl]
        obtain ⟨h1, h2⟩ := hbytes0 k hkl
        refine ⟨?_, hab_mono _ h2⟩
        rw [hpo_old (dl + k) (by omega)]
        exact h1
      · obtain ⟨j, rfl⟩ : ∃ j, k = c.recv_buffer.len.val + j :=
          ⟨k - c.recv_buffer.len.val, by omega⟩
        have hj : j < c0.recv.next.val - c.recv.next.val := by omega
        obtain ⟨h1, h2⟩ := hpo_new j hj
        have hidx : rcvdData a p + j = dl + (c.recv_buffer.len.val + j) := by omega
        have hbyte := hnew j hj
        rw [hbyte]
        rw [hidx] at h1 h2
        by_cases hin : inBoard b0 (c.recv.next.val + j)
        · simp only [hin, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2 ⊢
          exact ⟨h1, h2⟩
        · simp only [hin, ↓reduceIte] at h1 h2 ⊢
          have hacc : max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤
                c.recv.next.val + j ∧
              c.recv.next.val + j < min (lifted c.recv.next.val sg.seq.val + sg.text.val)
                c.recv.edge.val := by
            rcases hcov (c.recv.next.val + j) (Nat.le_add_right _ _) (add_lt_of_lt_sub_aux hj) with h | h
            · exact absurd h hin
            · exact h
          rw [← hseg_byte _ hin hacc]
          exact ⟨h1, h2⟩
  · -- `recv_early_bytes`
    intro r hr q h1 h2
    dsimp only
    have hinb' : inBoard b' q := ⟨r, hr, h1, h2⟩
    have hinb1 := (hsubq q hinb').1
    obtain ⟨hl, hm⟩ := hheld q hinb'
    have hbyte := hb1bytes q hinb1
    rw [hbuf', hrecv', hbyte, hirs0]
    by_cases hin : inBoard b0 q
    · simp only [hin, ↓reduceIte] at hl hm ⊢
      exact ⟨hl, hm⟩
    · simp only [hin, ↓reduceIte] at hl hm ⊢
      have hacc : max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
          q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val := by
        rcases hb1sub q hinb1 with h | h
        · exact absurd h hin
        · exact h
      rw [← hseg_byte _ hin hacc]
      exact ⟨hl, hm⟩

/-! ## A FIN segment on a row keeping the peer's FIN beyond RCV.NXT -/

theorem sub_le_text {kf n pos t : Nat} (h1 : kf < pos + t) (h2 : pos ≤ n) :
    kf - n ≤ t - (n - pos) := by
  omega

/-- The FIN step and limit check on a row that has taken the peer's FIN and
holds no run: the FIN stays taken and no run is held. -/
theorem kept_tail_done (lwE : PoolProofs.Lawful eR eM) (X c' : conn.Conn B E) (sg : arrive.Seg)
    (pos : U64) (whole : Bool)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true) (hfit : pos.val + sg.text.val < 2 ^ 64)
    (hXf : X.recv.fin = true) (hXe : X.early.len = 0#usize)
    (hlim : X.recv.next.val < seq.LIMIT.val)
    (hrun : (do
      let c3 ← TcpLayerTopCloseArriveFinTake.finStep iR iM eR eM X whole sg pos
      TcpLayerTopCloseArriveFinTake.limitStep iR iM eR eM c3) = ok c') :
    c'.recv.fin = true ∧ c'.early.len = 0#usize := by
  cases whole with
  | true =>
    rw [TcpLayerTopCloseArriveFinTake.finStep_whole iR iM eR eM X sg pos hfin] at hrun
    obtain ⟨c3, h3, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM X hlim
    have hc3 : c3.recv.fin = true ∧ c3.early.len = 0#usize ∧ c3.recv.next = X.recv.next := by
      by_cases htw : X.incarnation.state = .TimeWait
      · obtain ⟨tm, rfl, -⟩ := (hdup hXf).1 htw
        exact ⟨hXf, hXe, rfl⟩
      · rw [(hdup hXf).2 htw]
        exact ⟨hXf, hXe, rfl⟩
    have hcond : (X.incarnation.recv.fin || decide (X.incarnation.recv.next < X.incarnation.recv.edge)) =
        true := by
      change (X.recv.fin || _) = true
      rw [hXf]; rfl
    have hnl : ¬ (c3.incarnation.recv.next >= seq.LIMIT) := by
      intro hge
      have : seq.LIMIT.val ≤ c3.recv.next.val := hge
      rw [hc3.2.2] at this
      omega
    unfold TcpLayerTopCloseArriveFinTake.finTail at hrun
    simp only [hcond, ↓reduceIte, h3, bind_ok, hnl] at hrun
    obtain rfl := TcpLayerArrive.ok_inj hrun
    exact ⟨hc3.1, hc3.2.1⟩
  | false =>
    obtain ⟨fin, -, hst⟩ := TcpLayerTopCloseArriveFinTake.finStep_held iR iM eR eM X sg pos hfin hfit
    rw [hst] at hrun
    have hlen0 : X.early.len.val ≤ (lwE.view X.early.rows).length := by
      rw [hXe]; exact Nat.zero_le _
    obtain ⟨final, hhold, hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE X fin hlen0
    rw [hhold, bind_ok] at hrun
    have hfx : final.early.len = 0#usize ∧ final.recv.fin = true ∧ final.recv.next = X.recv.next := by
      rcases hcases with ⟨rfl, -⟩ | ⟨-, -, -, index, run, hidx, -⟩
      · exact ⟨hXe, hXf, rfl⟩
      · exfalso
        have h0 : X.early.len.val = 0 := by rw [hXe]; rfl
        omega
    rw [TcpLayerTopCloseArriveFinTake.limitStep_ok iR iM eR eM final
      (by rw [hfx.2.2]; exact hlim)] at hrun
    obtain rfl := TcpLayerArrive.ok_inj hrun
    exact ⟨hfx.2.1, hfx.1⟩

/-- The FIN step and limit check after whole text below the edge on an open
row before the peer's FIN: `arrive_fin` takes the FIN and clears the runs. -/
theorem kept_tail_whole (X c' : conn.Conn B E) (sg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hstate : X.state = .Established ∨ X.state = .FinWait1 ∨ X.state = .FinWait2)
    (hXf : X.recv.fin = false) (hroom : X.recv.next.val < X.recv.edge.val)
    (hlim : X.recv.edge.val < seq.LIMIT.val)
    (hrun : (do
      let c3 ← TcpLayerTopCloseArriveFinTake.finStep iR iM eR eM X true sg pos
      TcpLayerTopCloseArriveFinTake.limitStep iR iM eR eM c3) = ok c') :
    c'.recv.fin = true ∧ c'.early.len = 0#usize := by
  rw [TcpLayerTopCloseArriveFinTake.finStep_whole iR iM eR eM X sg pos hfin] at hrun
  obtain ⟨c'', hfr, htl⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin iR iM eR eM X hroom hXf (by omega)
  rw [htl] at hrun
  obtain rfl := TcpLayerArrive.ok_inj hrun
  exact ⟨(TcpLayerArrive.arrive_fin_fin_edge iR iM eR eM _ _ hfr).1,
    (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_storage hstate hXf (by omega) hfr).2⟩

/-- **`hold_fin` on a row keeping the peer's FIN `kf` of `c`** (`KeptFin c`,
RCV.NXT, the edge and the FIN bit of `c`), whose runs lie past RCV.NXT and
below `kf` and whose kept FIN is `kf` or none: the FIN step of a FIN segment
not taken whole, at `fp`, leaves runs among them (each below `fp` when `fp` is
past RCV.NXT and below `kf`), and keeps `kf`, `fp` below `kf`, or no FIN. -/
theorem kept_hold_fin_step (lwE : PoolProofs.Lawful eR eM) (c R c3 : conn.Conn B E)
    (sg : arrive.Seg) (pos : U64) (P : Nat → Prop)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true) (hfit : pos.val + sg.text.val < 2 ^ 64)
    (hRn : R.recv.next = c.recv.next) (hRe : R.recv.edge = c.recv.edge) (hRf : R.recv.fin = false)
    (hRk : R.recv_cold.early_fin = c.recv_cold.early_fin ∨ R.recv_cold.early_fin = seq.FAR)
    (hRlen : R.early.len.val ≤ (lwE.view R.early.rows).length)
    (hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hRb : ∀ q, inBoard (boardOf (lwE.view R.early.rows) R.early.len) q →
      c.recv.next.val < q ∧ q < c.recv_cold.early_fin.val ∧ P q)
    (hstep : TcpLayerTopCloseArriveFinTake.finStep iR iM eR eM R false sg pos = ok c3) :
    c3.recv.next = c.recv.next ∧
    (∀ q, inBoard (boardOf (lwE.view c3.early.rows) c3.early.len) q →
      c.recv.next.val < q ∧ q < c.recv_cold.early_fin.val ∧ P q) ∧
    (∀ f, keptPeerFin c3 = some f → f = UInt32.ofNat c.recv_cold.early_fin.val ∨
      (f = UInt32.ofNat (pos.val + sg.text.val) ∧ c.recv.next.val < pos.val + sg.text.val ∧
        pos.val + sg.text.val < c.recv_cold.early_fin.val)) ∧
    (c.recv.next.val < pos.val + sg.text.val → pos.val + sg.text.val < c.recv_cold.early_fin.val →
      ∀ q, inBoard (boardOf (lwE.view c3.early.rows) c3.early.len) q → q < pos.val + sg.text.val) := by
  have hfar : seq.LIMIT.val ≤ seq.FAR.val := by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
  obtain ⟨fin, hfinv, hst⟩ := TcpLayerTopCloseArriveFinTake.finStep_held iR iM eR eM R sg pos hfin hfit
  rw [hst] at hstep
  obtain ⟨final, hhold, hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE R fin hRlen
  rw [hhold] at hstep
  obtain rfl := TcpLayerArrive.ok_inj hstep
  have hRnv : R.incarnation.recv.next.val = c.recv.next.val := by
    change R.recv.next.val = _; rw [hRn]
  have hRev : R.incarnation.recv.edge.val = c.recv.edge.val := by
    change R.recv.edge.val = _; rw [hRe]
  have hRkv : R.incarnation.recv_cold.early_fin.val = c.recv_cold.early_fin.val ∨
      R.incarnation.recv_cold.early_fin.val = seq.FAR.val := by
    rcases hRk with h | h
    · exact Or.inl (by change R.recv_cold.early_fin.val = _; rw [h])
    · exact Or.inr (by change R.recv_cold.early_fin.val = _; rw [h])
  rcases hcases with ⟨rfl, reason⟩ |
    ⟨hlo, hhi, hnk, index, run, hidx, hget, hend, hbefore,
      ⟨hstart, tbl, n, hn, hview, hc3⟩ | ⟨hstart, mask, -, hc3⟩⟩
  · -- Unchanged.
    refine ⟨hRn, hRb, ?_, ?_⟩
    · intro f hf
      unfold keptPeerFin at hf
      split at hf
      · rename_i hcond
        left
        rcases hRk with h | h
        · rw [← Option.some.inj hf, h]
        · exfalso
          have h2 := hcond.2.2
          rw [h, hRe] at h2
          omega
      · cases hf
    · intro h1 h2 q hq
      rw [hfinv] at reason
      rcases reason with low | high | ⟨k1, k2⟩ | absent
      · omega
      · omega
      · rcases hRkv with h | h <;> omega
      · exact inBoard_below absent hq
  · -- Cut at the FIN, kept there.
    subst hc3
    have hrunIn : ∀ q, run.start.val ≤ q → q < run.«end».val →
        inBoard (boardOf (lwE.view R.early.rows) R.early.len) q := by
      intro q h1 h2
      have hil : index.val < (lwE.view R.early.rows).val.length := by
        change index.val < (lwE.view R.early.rows).length; omega
      have hrun : (lwE.view R.early.rows).val[index.val]'hil = run := by
        rw [List.getElem?_eq_getElem hil] at hget
        exact Option.some.inj hget
      have hm := getElem_mem_take_map (len := R.early.len.val) hil hidx
      rw [hrun] at hm
      exact ⟨_, hm, h1, h2⟩
    have hend_kf : run.«end».val ≤ c.recv_cold.early_fin.val := by
      have := (hRb (run.«end».val - 1) (hrunIn _ (by omega) (by omega))).2.1
      omega
    refine ⟨hRn, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨hin, -⟩ := inBoard_cut (l := (lwE.view R.early.rows).val) (len := R.early.len.val)
        hidx hRlen hget rfl hview hend hbefore hn hq
      exact hRb q hin
    · intro f hf
      unfold keptPeerFin at hf
      split at hf
      · obtain rfl := Option.some.inj hf
        by_cases heq : fin.val = c.recv_cold.early_fin.val
        · left
          change UInt32.ofNat fin.val = _
          rw [heq]
        · right
          refine ⟨by change UInt32.ofNat fin.val = _; rw [hfinv], by omega, by omega⟩
      · cases hf
    · intro _ _ q hq
      obtain ⟨-, hlt⟩ := inBoard_cut (l := (lwE.view R.early.rows).val) (len := R.early.len.val)
        hidx hRlen hget rfl hview hend hbefore hn hq
      omega
  · -- The runs from the one reaching the FIN dropped, no FIN kept.
    subst hc3
    refine ⟨hRn, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨hin, -⟩ := inBoard_prefix (l := (lwE.view R.early.rows).val)
        (len := R.early.len.val) hidx hbefore hq
      exact hRb q hin
    · intro f hf
      rw [keptPeerFin_fresh _ rfl] at hf
      cases hf
    · intro _ _ q hq
      obtain ⟨-, hlt⟩ := inBoard_prefix (l := (lwE.view R.early.rows).val)
        (len := R.early.len.val) hidx hbefore hq
      omega

end Queue
end TcpLayerTopDataGeneralGoTextFin
