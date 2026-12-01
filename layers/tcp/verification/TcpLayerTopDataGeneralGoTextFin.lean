import TcpLayerTopCloseArriveFinTake
import TcpLayerTopDataProcRfcFin
import TcpLayerTopDataGeneralGoTextStay
import TcpLayerTopDataGeneralGoTextZero
import TcpLayerTopCloseArriveTextSpecKeptFinSplit

/-! # The receive queue of an accepted FIN segment (`TcpLayerTopDataGeneralGoTextFin`)

`text_fin_queue`: on a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that has
not taken the peer's FIN and keeps none, an acceptable segment without SYN,
with FIN, processed, runs `arrive_text` from row `c` to row `c'`. The decision
that queues the positions `c'` holds and the FIN `c'` keeps
(`boardSeqs` of its runs, then `keptPeerFin c'`) meets `ReceiveQueueOk`
(RFC 9293 section 3.10.7.4: text from RCV.NXT is taken in order, the rest
held; the eighth check takes a FIN only in order; RFC 2018 section 8).

The Rust facts are N1's `TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`,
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

private theorem mem_boardSeqs_inBoard {b : Board} {y : UInt32} (hy : y ∈ boardSeqs b) :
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

private theorem not_offered {n f e : Nat} (h : ¬ (n ≤ f ∧ f < e)) : f < n ∨ e ≤ f := by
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

/-! ## The queue -/

section Queue

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`ReceiveQueueOk` of an accepted FIN segment** (see the module comment):
the decision queues the positions the row after `arrive_text` holds and the
FIN it keeps. -/
theorem text_fin_queue (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hpeer : (peerSyn p).isSome = true)
    (hest : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hearly : RecvEarlyAt lwB lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x := by
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  -- The Rust run, by case (N1).
  obtain ⟨c0, c1, -, hpost0, ⟨hnk0, -⟩, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hnosyn) hcms hwf hruns hroom hle
      hedge hnot_at_next hbytes (Nat.lt_of_le_of_lt hseg.text_le (by decide)) hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [hc1] at hq
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, -, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have hrfin' : rs.fin = none := (hrfin hfin0).trans
    ((keptPeerFin_none_iff c).2 (fun ⟨_, lo, hi⟩ => hnoKept ⟨lo, hi⟩))
  -- The FIN-free run `c0`.
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost, TcpLayerTopCloseArriveFinTake.finFree] at htake
  obtain ⟨-, -, -, -, hn_ge, hn_le, -, hruns', -, -, -, -, -, -, -, -, hcov, hstop, hb1sub,
    -, -, -⟩ := htake
  have hedge0 : c0.recv.edge = c.recv.edge := by rw [heq]
  have hfin0' : c0.recv.fin = c.recv.fin := by rw [heq]
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  set b1 := boardOf (lwE.view c0.early.rows) c0.early.len
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hb1_win : ∀ seg ∈ b1, c0.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns'.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 := by
    intro y
    simpa only [hb0, hrfin', reduceCtorEq, or_false] using
      queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly y
  -- The FIN not offered: the queue is the FIN-free run's.
  have hnoOff : (lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.next.val ∨
      c.recv.edge.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val) →
      FinNotOffered x c.recv.next.val c.recv.edge.val := by
    intro h
    unfold FinNotOffered
    rw [hpos_eq, hlen_eq]
    exact Or.inr h
  have viaNofin : FinNotOffered x c.recv.next.val c.recv.edge.val →
      x.d.queued = boardSeqs b1 → ReceiveQueueOk a p x := by
    intro hno hq1
    have hcov' : ∀ q, c.recv.next.val ≤ q → q < c0.recv.next.val →
        inBoard b0 q ∨
          (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
           q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
             c.recv.edge.val) := by
      rw [hpos_eq, hlen_eq]; exact hcov
    have hstop' : ¬ (inBoard b0 c0.recv.next.val ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ c0.recv.next.val ∧
         c0.recv.next.val <
           min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
             c.recv.edge.val)) := by
      rw [hpos_eq, hlen_eq]; exact hstop
    have hb1sub' : ∀ q, inBoard b1 q →
        inBoard b0 q ∨
          (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
           q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
             c.recv.edge.val) := by
      rw [hpos_eq, hlen_eq]; exact hb1sub
    exact (receiveArrival_open_nofin a p x rs b0 b1 c.recv.next.val c0.recv.next.val
      c.recv.edge.val hverd hact hnosyn hno hpeer hest hrs hrn hrfd' hrfin' hb0_win hq0 hnxt hwnd
      hnext_lo hle hspan hdlen hsa1 hn_ge hn_le hcov' hstop' hb1_win hb1sub' hq1).1
  -- The FIN offered and RCV.NXT of `c0` below it: the queue lies at or before the FIN.
  have viaOffered : c.recv.next.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val →
      lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
      c0.recv.next.val < lifted c.recv.next.val sg.seq.val + sg.text.val →
      (∀ y ∈ x.d.queued, ∃ q, c0.recv.next.val ≤ q ∧
        q ≤ lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        (inBoard b0 q ∨ max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q) ∧
        y = UInt32.ofNat q) →
      ReceiveQueueOk a p x := by
    intro hlo hhi hlt hqq
    have hfin_lo : c.recv.next.val ≤
        lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
      rw [hpos_eq, hlen_eq]; exact hlo
    have hfin_hi : lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length <
        c.recv.edge.val := by
      rw [hpos_eq, hlen_eq]; exact hhi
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
      · exact hstop (Or.inr ⟨h1, Nat.lt_min.mpr ⟨h2, Nat.lt_trans h2 hhi⟩⟩)
    have hqq' : ∀ y ∈ x.d.queued, ∃ q, c0.recv.next.val ≤ q ∧
        q ≤ lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length ∧
        (inBoard b0 q ∨ max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q) ∧
        y = UInt32.ofNat q := by
      rw [hpos_eq, hlen_eq]; exact hqq
    exact TcpLayerTopDataProcRfcFin.receiveQueueOk_open_fin_offered a p x rs b0 c.recv.next.val
      c0.recv.next.val c.recv.edge.val hverd hact hnosyn hfin hpeer hest hrs hrn hrfd' hrfin'
      hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hfin_lo hfin_hi hn_ge hnxt'_lt hcov''
      hstop'' hqq'
  -- The cases of the FIN tail.
  rcases hcases with ⟨_X, -, -, -, -, -, -, hfinT, hlen0, -⟩ | ⟨hc0n, hc0e, hc1B⟩ |
    ⟨-, hNew, _ao, -, ⟨hc1A, hreason⟩ |
      ⟨hlo, hhi, index, run, hidx, hget, hend, hbefore, ⟨-, fin, tbl, n, hfv, hn, hview, hc1K⟩ |
        ⟨-, _mask, -, hc1D⟩⟩⟩
  · -- (A) the FIN taken in order: nothing queued.
    have hk : keptPeerFin c1 = none :=
      (keptPeerFin_none_iff c1).2 (fun ⟨h, _, _⟩ => by rw [hfinT] at h; cases h)
    have e1 : boardOf (lwE.view c1.early.rows) c1.early.len = [] := by
      rw [hlen0]; exact boardOf_zero
    have hqnil : x.d.queued = [] := by
      rw [hq, e1, hk]; rfl
    unfold ReceiveQueueOk
    rw [hqnil]
    cases receiveArrival a p (receiveState a p) x with
    | none => exact rfl
    | some _ => intro y hy; cases hy
  · -- (B) the text whole at the receive edge: the FIN at the edge, not offered.
    have hk : keptPeerFin c1 = none := by
      rw [hc1B]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
    apply viaNofin (hnoOff (Or.inr (Nat.le_of_eq (hc0e.symm.trans hc0n))))
    rw [hq, hk, hc1B]
    exact List.append_nil _
  · -- (C), the row the FIN-free one up to its ACK bit.
    have hk : keptPeerFin c1 = none := by
      rw [hc1A]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
    have hq1 : x.d.queued = boardSeqs b1 := by
      rw [hq, hk, hc1A]
      exact List.append_nil _
    by_cases hoff : c.recv.next.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val
    · -- Offered and not kept: every held run ends below the FIN.
      have hlt := hNew hoff.1 hoff.2
      apply viaOffered hoff.1 hoff.2 hlt
      intro y hy
      rw [hq1] at hy
      obtain ⟨q, h1, -, hinb, rfl⟩ := mem_boardSeqs_exists hb1_win hy
      have hqfp : q < lifted c.recv.next.val sg.seq.val + sg.text.val := by
        rcases hreason with h | h | h
        · exact absurd h (Nat.not_le.mpr hlt)
        · exact absurd h (Nat.not_le.mpr hoff.2)
        · exact inBoard_below h hinb
      exact ⟨q, h1, Nat.le_of_lt hqfp, (hb1sub q hinb).imp id (fun h => h.1), rfl⟩
    · exact viaNofin (hnoOff (not_offered hoff)) hq1
  · -- (C), the FIN kept at the run reaching it, cut there.
    have hcond : c0.recv.fin = false ∧ c0.recv.next.val ≤ fin.val ∧
        fin.val < c0.recv.edge.val :=
      ⟨by rw [hfin0', hfin0], by rw [hfv]; exact Nat.le_of_lt hlo, by rw [hedge0, hfv]; exact hhi⟩
    have hk : keptPeerFin c1 =
        some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) := by
      rw [hc1K]
      show (if c0.recv.fin = false ∧ c0.recv.next.val ≤ fin.val ∧ fin.val < c0.recv.edge.val then
        some (UInt32.ofNat fin.val) else none) = _
      rw [ite_eq_left hcond, hfv]
    rw [hk, hc1K] at hq
    apply viaOffered (Nat.le_trans hn_ge (Nat.le_of_lt hlo)) hhi hlo
    intro y hy
    rw [hq] at hy
    rcases List.mem_append.mp hy with hyb | hyf
    · obtain ⟨q, hinb, rfl⟩ := mem_boardSeqs_inBoard hyb
      obtain ⟨hin1, hqfp⟩ := inBoard_cut (l := (lwE.view c0.early.rows).val)
        (len := c0.early.len.val) hidx hruns'.len_le hget hfv hview hend hbefore hn hinb
      have hin1' := hin1
      obtain ⟨r, hr, h1, -⟩ := hin1'
      have hw := hb1_win r hr
      exact ⟨q, Nat.le_trans hw.1 h1, Nat.le_of_lt hqfp, (hb1sub q hin1).imp id (fun h => h.1), rfl⟩
    · have hyv : y = UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val) :=
        List.mem_singleton.mp hyf
      refine ⟨lifted c.recv.next.val sg.seq.val + sg.text.val, Nat.le_of_lt hlo, Nat.le_refl _,
        Or.inr ?_, hyv⟩
      exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans hn_ge (Nat.le_of_lt hlo)⟩
  · -- (C), the runs from the one reaching the FIN dropped, no FIN kept.
    have hk : keptPeerFin c1 = none := by rw [hc1D]; exact keptPeerFin_fresh _ rfl
    rw [hk, hc1D] at hq
    apply viaOffered (Nat.le_trans hn_ge (Nat.le_of_lt hlo)) hhi hlo
    intro y hy
    rw [hq] at hy
    rcases List.mem_append.mp hy with hyb | hyn
    · obtain ⟨q, hinb, rfl⟩ := mem_boardSeqs_inBoard hyb
      obtain ⟨hin1, hqfp⟩ := inBoard_prefix (l := (lwE.view c0.early.rows).val)
        (len := c0.early.len.val) hidx hbefore hinb
      have hin1' := hin1
      obtain ⟨r, hr, h1, -⟩ := hin1'
      have hw := hb1_win r hr
      exact ⟨q, Nat.le_trans hw.1 h1, Nat.le_of_lt hqfp, (hb1sub q hin1).imp id (fun h => h.1), rfl⟩
    · simp at hyn

/-- **`ReceiveQueueOk` of an accepted segment without FIN** (see the module
comment): the decision queues the positions the row after `arrive_text` holds
(and the FIN it keeps, none). -/
theorem text_open_queue (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hnofin : x.seg.header.flags.fin = false)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hpeer : (peerSyn p).isSome = true)
    (hest : established a (p ++ [.received x]) = true)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hearly : RecvEarlyAt lwB lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x := by
  -- The Rust run: no FIN kept.
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) (by rw [← hseg.flags]; exact hnosyn)
  have hfin0' : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hseg.flags]; exact hnofin)
  obtain ⟨c0, hc0, hpost, hnk0, -⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c sg bytes
    hstate hfin0 hsyn0 hfin0' hwf hruns hroom hle hedge hnot_at_next hbytes hnoKept
  have e0 : c' = c0 := TcpLayerArrive.ok_inj (hrun.symm.trans hc0)
  rw [e0] at hq
  have hk0 : keptPeerFin c0 = none := (keptPeerFin_none_iff c0).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
  rw [hk0] at hq
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost] at htake
  obtain ⟨-, -, -, -, hn_ge, hn_le, -, hruns', -, -, -, -, -, -, -, -, hcov, hstop, hb1sub,
    -, -, -⟩ := htake
  -- The segment's place and length in the log's terms.
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by have := hseg.text_le; omega
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, -, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have hrfin' : rs.fin = none := (hrfin hfin0).trans
    ((keptPeerFin_none_iff c).2 (fun ⟨_, lo, hi⟩ => hnoKept ⟨lo, hi⟩))
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  set b1 := boardOf (lwE.view c0.early.rows) c0.early.len
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hb1_win : ∀ seg ∈ b1, c0.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns'.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 := by
    intro y
    simpa only [hb0, hrfin', reduceCtorEq, or_false] using
      queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly y
  have hcov' : ∀ q, c.recv.next.val ≤ q → q < c0.recv.next.val →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hcov
  have hstop' : ¬ (inBoard b0 c0.recv.next.val ∨
      (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ c0.recv.next.val ∧
       c0.recv.next.val <
         min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val)) := by
    rw [hpos_eq, hlen_eq]; exact hstop
  have hb1sub' : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hb1sub
  have hq1 : x.d.queued = boardSeqs b1 := hq.trans (List.append_nil _)
  exact (receiveArrival_open_nofin a p x rs b0 b1 c.recv.next.val c0.recv.next.val
    c.recv.edge.val hverd hact hnosyn (Or.inl hnofin) hpeer (Bool.or_eq_true_iff.mpr (Or.inl hest)) hrs hrn hrfd' hrfin' hb0_win hq0
    hnxt hwnd hnext_lo hle hspan hdlen hsa1 hn_ge hn_le hcov' hstop' hb1_win hb1sub' hq1).1

/-- **`ReceiveQueueOk` of a FIN segment let through by the zero-window
allowance** (see the module comment): nothing is queued, nothing taken. -/
theorem text_fin_zero_queue (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict ≠ .accept)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hzero : c.recv.edge.val = c.recv.next.val)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x := by
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  obtain ⟨c0, c1, -, hpost0, ⟨hnk0, -⟩, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hnosyn) hcms hwf hruns hroom hle
      hedge hnot_at_next hbytes (Nat.lt_of_le_of_lt hseg.text_le (by decide)) hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [hc1] at hq
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost, TcpLayerTopCloseArriveFinTake.finFree] at htake
  obtain ⟨-, -, -, -, hn_ge, -, -, hruns', -⟩ := htake
  -- The FIN-free run holds nothing: its window is empty.
  have hb1_nil : boardSeqs (boardOf (lwE.view c0.early.rows) c0.early.len) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨r, hr, q, h1, h2, -⟩ := exists_of_mem_boardSeqs hy
    have hw : c0.recv.next.val ≤ r.1 ∧ r.2 ≤ c.recv.edge.val := hruns'.within r hr
    omega
  have hqnil : x.d.queued = [] := by
    rcases hcases with ⟨_X, -, -, -, -, -, -, hfinT, hlen0, -⟩ | ⟨-, -, hc1B⟩ |
      ⟨-, -, _ao, -, ⟨hc1A, -⟩ | ⟨hlo, hhi, -⟩⟩
    · -- (A) the FIN taken: no run held, no FIN kept.
      have hk : keptPeerFin c1 = none :=
        (keptPeerFin_none_iff c1).2 (fun ⟨h, _, _⟩ => by rw [hfinT] at h; cases h)
      have e1 : boardOf (lwE.view c1.early.rows) c1.early.len = [] := by
        rw [hlen0]; exact boardOf_zero
      rw [hq, e1, hk]; rfl
    · -- (B) the FIN-free row up to its ACK bit.
      have hk : keptPeerFin c1 = none := by
        rw [hc1B]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
      rw [hq, hk, hc1B]
      exact (List.append_nil _).trans hb1_nil
    · -- (C) the FIN-free row up to its ACK bit.
      have hk : keptPeerFin c1 = none := by
        rw [hc1A]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
      rw [hq, hk, hc1A]
      exact (List.append_nil _).trans hb1_nil
    · -- (C) a FIN kept strictly inside an empty window: impossible.
      exfalso
      omega
  -- The receive state before holds nothing either.
  obtain ⟨rs, hrs, -, -, hrfin, -, -, -, hqu⟩ := hrcv
  have modelMarker : rs.fin = none := (hrfin hfin0).trans
    ((keptPeerFin_none_iff c).2 (fun ⟨_, lo, hi⟩ => hnoKept ⟨lo, hi⟩))
  have hrs_nil : rs.queued = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    rcases hqu y hy with ⟨r, hr, q, h1, h2, -⟩ | finish
    · have := hruns.within r hr
      omega
    · rw [modelMarker] at finish
      cases finish
  have htk : x.taken = false := by
    unfold Rx.taken
    rw [beq_false_of_ne hverd]; rfl
  exact TcpLayerTopDataGeneralGoTextStay.receiveQueueOk_untaken a p x rs htk hrs
    (hqnil.trans hrs_nil.symm)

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
  dsimp only [TakeTextBytesPost, TcpLayerTopCloseArriveFinTake.finFree] at htake
  obtain ⟨-, -, -, -, hn_ge, hn_le, hlen', hruns', -, -, -, -, -, -, -, -, hcov, hstop, hb1sub,
    hold, hnew, hb1bytes⟩ := htake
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

/-- **The receive side after a FIN taken in order** (case (A) of
`TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`, and its twin on a row keeping a FIN at or
after this one, `TcpLayerTopCloseArriveFinTakeKept.arrive_text_fin_taken_kept`): from the row
`X` the text stage leaves, RCV.NXT at the FIN below the edge, `arrive_fin` gives `c'`. RCV.NXT
moves past the FIN, the FIN is done, the text before it is delivered
(`TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_taken`,
`recvOctets_and_acceptedBytes_snoc_process_fin_taken`; a FIN the log retains is at or after
this one, `receiveArrival`'s earliest FIN), and no run is held. -/
theorem text_fin_taken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' X : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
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
    (hdirect : ¬ TcpLayerArrive.KeptFin c ∨
      lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv_cold.early_fin.val)
    (hXrun : arrive.Conn.arrive_fin iR iM eR eM X = ok c')
    (hXn : X.recv.next.val = lifted c.recv.next.val sg.seq.val + sg.text.val)
    (hXlt : X.recv.next.val < c.recv.edge.val) (hXe : X.recv.edge = c.recv.edge)
    (hXf : X.recv.fin = false)
    (hXs : X.state = .Established ∨ X.state = .FinWait1 ∨ X.state = .FinWait2)
    (hc1f : c'.recv.fin = true) (hc1l : c'.early.len = 0#usize)
    (hXtf : TcpLayerTopCloseArriveFinTake.TextFrame c X)
    (hXbytes : TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
      (lifted c.recv.next.val sg.seq.val) X.recv.next.val X.recv_buffer) :
    RcvSyncAt lwE c' a (p ++ [.received x]) ∧
    RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hXbytes
  obtain ⟨hX_ge, hcovF, -, -, -, hXlen, hXold, hXnew⟩ := hXbytes
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, hsa2, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  -- A FIN the row keeps is at or after this one (`hdirect`).
  have hrfin' : ∀ f, rs.fin = some f → ∃ k, f = UInt32.ofNat k ∧
      lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length ≤ k ∧
      k < c.recv.edge.val := by
    intro f hf
    rw [hrfin hfin0] at hf
    unfold keptPeerFin at hf
    split at hf
    · rename_i hk
      obtain ⟨-, hk1, hk2⟩ := hk
      refine ⟨c.recv_cold.early_fin.val, (Option.some.inj hf).symm, ?_, hk2⟩
      rw [hpos_eq, hlen_eq]
      rcases hdirect with h | h
      · exact (h ⟨hk1, hk2⟩).elim
      · exact h
    · cases hf
  obtain ⟨hrcvd, hnxt_rcvd, -, hbytes0⟩ := hbuf
  have hnxt_rcvd' : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by
    rw [hfin0] at hnxt_rcvd; simpa using hnxt_rcvd
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 ∨ rs.fin = some y :=
    queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly
  -- The row after `arrive_fin`.
  have hn1 := (TcpLayerArrive.arrive_fin_next iR iM eR eM X c' hXrun).1
  change c'.recv.next.val = X.recv.next.val + (if X.recv.fin then 0 else 1) at hn1
  rw [hXf] at hn1
  simp only [Bool.false_eq_true, ↓reduceIte] at hn1
  obtain ⟨hbuf1, -, hedge1, hirs1⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame
      hXs hXf (by omega) hXrun
  have hirsX : X.recv.irs = c.recv.irs := by
    unfold TcpLayerTopCloseArriveFinTake.TextFrame at hXtf
    rw [hXtf]
  have hedge' : c'.recv.edge = c.recv.edge := hedge1.trans hXe
  have hirs' : c'.recv.irs = c.recv.irs := hirs1.trans hirsX
  have hk : keptPeerFin c' = none :=
    (keptPeerFin_none_iff c').2 (fun ⟨h, _, _⟩ => by rw [hc1f] at h; cases h)
  have e1 : boardOf (lwE.view c'.early.rows) c'.early.len = [] := by
    rw [hc1l]; exact boardOf_zero
  have hq1 : x.d.queued = [] := by
    rw [hq, e1, hk]; rfl
  -- The FIN's place and the positions before it, in the log's terms.
  have hfin_lo : c.recv.next.val ≤
      lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
    rw [hpos_eq, hlen_eq, ← hXn]; exact hX_ge
  have hfin_hi : lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length <
      c.recv.edge.val := by
    rw [hpos_eq, hlen_eq, ← hXn]; exact hXlt
  have hcovX : ∀ q, c.recv.next.val ≤ q →
      q < lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]
    intro q h1 h2
    exact hcovF q h1 (by rw [hXn]; exact h2)
  -- The log after the arrival.
  obtain ⟨-, hrs', hpf', hrcvd'⟩ := TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_taken
    a p x rs b0 c.recv.next.val c.recv.edge.val hverd hact hnosyn hfin hpeer hest hrs hrn
    hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hfin_lo hfin_hi
    (fun q h1 h2 => (hcovX q h1 h2).imp id (fun h => h.1)) hq1
  have hoct := TcpLayerTopDataProcRfcFin.recvOctets_and_acceptedBytes_snoc_process_fin_taken
    a p x rs b0 c.recv.irs.val c.recv.next.val c.recv.edge.val
    (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val)))
    hverd hact hnosyn hfin hpeer hest hrs hrn hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle
    hspan hdlen hsa1 hfin_lo hfin_hi hcovX hq1 hnxt_rcvd'
    (fun q hin => by
      obtain ⟨r, hr, h1, h2⟩ := hin
      exact hearly r hr q h1 h2)
  dsimp only at hoct
  rw [hpos_eq, hlen_eq, ← hXn] at hrs' hpf' hrcvd' hoct
  obtain ⟨hab_mono, hpo_old, hpo_new⟩ := hoct
  -- The octet the segment carries at stream position `q`, outside the old runs.
  have hseg_byte : ∀ q, ¬ inBoard b0 q →
      (max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
        q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val) →
      x.seg.data.getD (q - lifted c.recv.next.val sg.seq.val) 0 =
        UInt8.ofNat (bytes.val.getD (sg.at.val + (q - lifted c.recv.next.val sg.seq.val))
          0#u8).val := by
    intro q _ hacc
    exact hdata _ (by have := Nat.max_le.mp hacc.1; have := Nat.lt_min.mp hacc.2; omega)
  refine ⟨?_, ?_, ?_⟩
  · -- `rcv_sync`
    obtain ⟨hs1, hs2⟩ := sentAcks_advance a p x c.recv.next.val c'.recv.next.val
      c.recv.edge.val hpeer hnxt (by omega) (by omega) hspan
      (fun sa hsa w hw => hsa2 sa hsa w hw)
    refine ⟨_, hrs', (by rw [hn1]), (by rw [hc1f]), (fun h => by rw [hc1f] at h; cases h),
      (by simp [hpf', hc1f]), ?_, ?_, ?_⟩
    · rw [hedge']; exact hs1
    · rw [hedge']; exact hs2
    · intro y hy
      simp at hy
  · -- `recv_buf_bytes`
    refine ⟨by rw [hrcvd', hbuf1, hXlen]; omega, ?_, ?_, ?_⟩
    · rw [hc1f, hirs', hrcvd']
      simp only [↓reduceIte]
      omega
    · intro _ h
      rw [hc1f] at h
      cases h
    · intro k hk
      dsimp only
      rw [hbuf1] at hk ⊢
      by_cases hkl : k < c.recv_buffer.len.val
      · rw [hXold k hkl]
        obtain ⟨h1, h2⟩ := hbytes0 k hkl
        refine ⟨?_, hab_mono _ h2⟩
        rw [hpo_old (dl + k) (by omega)]
        exact h1
      · obtain ⟨j, rfl⟩ : ∃ j, k = c.recv_buffer.len.val + j :=
          ⟨k - c.recv_buffer.len.val, by omega⟩
        have hj : j < X.recv.next.val - c.recv.next.val := by omega
        obtain ⟨h1, h2⟩ := hpo_new j hj
        have hidx : rcvdData a p + j = dl + (c.recv_buffer.len.val + j) := by omega
        have hbyte := hXnew j hj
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
            rcases hcovF (c.recv.next.val + j) (Nat.le_add_right _ _) (by omega) with h | h
            · exact absurd h hin
            · exact h
          rw [← hseg_byte _ hin hacc]
          exact ⟨h1, h2⟩
  · -- `recv_early_bytes`: no run is held.
    intro r hr
    rw [e1] at hr
    simp at hr

/-- **The receive side of an accepted FIN segment** (the FIN analogue of
`TcpLayerTopDataGeneralGoTextOpen.text_open_accept`): on a row in
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that has not taken the peer's FIN and
keeps none, an acceptable segment without SYN, with FIN, processed, runs
`arrive_text` from `c` to `c'`. Given the receive-side clauses of `c` against
the log `p`, the decision meets `ReceiveQueueOk` (`text_fin_queue`) and `c'`
meets them against `p ++ [.received x]`, by the cases of
`arrive_text_fin_board`:

* (A) the FIN taken in order (RFC 9293 section 3.10.7.4, eighth check):
  RCV.NXT past the FIN, the FIN done, the text before it delivered
  (`TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_taken`,
  `recvOctets_and_acceptedBytes_snoc_process_fin_taken`), no run held;
* (B), and (C) with the FIN's place outside the window: the FIN not offered,
  the row the FIN-free run's up to its ACK bit (`text_open_accept`);
* (C) with the FIN offered and not reached: `text_fin_held`. -/
theorem text_fin_accept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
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
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c' a (p ++ [.received x]) ∧
    RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
  have hrq := text_fin_queue lwB lwE hstate hfin0 hseg hbytes hnosyn hfin hverd hact hnxt hwnd hq
    hpeer hest hcms hwf hruns hroom hnext_lo hle hspan hedge hnot_at_next hrcv hearly hnoKept hrun
  refine ⟨hrq, ?_⟩
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  -- The Rust run, by case (N1).
  obtain ⟨c0, c1, hrun0, hpost0, ⟨hnk0, -⟩, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hnosyn) hcms hwf hruns hroom hle
      hedge hnot_at_next hbytes (Nat.lt_of_le_of_lt hseg.text_le (by decide)) hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [← hc1] at hcases
  -- The FIN-free run `c0`.
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost, TcpLayerTopCloseArriveFinTake.finFree] at htake
  obtain ⟨-, -, -, -, hn_ge, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := htake
  -- The FIN not offered: the row is the FIN-free run's up to its ACK bit.
  have hnoOff : (lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.next.val ∨
      c.recv.edge.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val) →
      FinNotOffered x c.recv.next.val c.recv.edge.val := by
    intro h
    unfold FinNotOffered
    rw [hpos_eq, hlen_eq]
    exact Or.inr h
  have viaFree : ∀ ao : Bool, c' = { c0 with incarnation.ack_owed := ao } →
      FinNotOffered x c.recv.next.val c.recv.edge.val →
      RcvSyncAt lwE c' a (p ++ [.received x]) ∧
      RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
      RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
    intro ao hc1 hno
    have hk : keptPeerFin c' = none := by
      rw [hc1]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
    have hq1 : x.d.queued = boardSeqs (boardOf (lwE.view c0.early.rows) c0.early.len) := by
      rw [hq, hk, hc1]
      exact List.append_nil _
    obtain ⟨-, hrcv0, hbuf0, hearly0, -⟩ :=
      TcpLayerTopDataGeneralGoTextOpen.text_open_accept lwB lwE (c := c) (c6 := c0)
        (sg := TcpLayerTopCloseArriveFinTake.finFree sg) (sl := sg) (x := x) hstate hfin0 hseg
        rfl rfl
        (and_zero_of_flag (TcpLayerArrive.has_syn _)
          (by rw [TcpLayerTopCloseArriveFinTake.finFree_syn, ← hfl]; exact hnosyn))
        (and_zero_of_flag (TcpLayerArrive.has_fin _) (TcpLayerTopCloseArriveFinTake.finFree_fin sg))
        hbytes hdata hnosyn hno hverd hact hnxt hwnd hq1 hpeer hest hwf hruns hroom hnext_lo hle
        hspan hedge hnot_at_next hrcv hbuf hearly hnoKept hrun0
    rw [hc1]
    exact ⟨hrcv0, hbuf0, hearly0⟩
  rcases hcases with ⟨X, hXrun, hXn, hXlt, hXe, hXf, hXs, hc1f, hc1l, hXtf, hXbytes, -, -⟩ |
    ⟨hc0n, hc0e, hc1B⟩ | ⟨-, hNew, hheld⟩
  · -- (A) the FIN taken in order.
    exact text_fin_taken lwB lwE hfin0 hseg hdata hnosyn hfin hverd hact hnxt hwnd hq hpeer hest
      hruns hnext_lo hle hspan hrcv hbuf hearly (Or.inl hnoKept) hXrun hXn hXlt hXe hXf
      (by rw [hXs]; exact hstate) hc1f hc1l hXtf hXbytes
  · -- (B) the text whole at the receive edge: the FIN at the edge, not offered.
    exact viaFree true hc1B (hnoOff (Or.inr (Nat.le_of_eq (hc0e.symm.trans hc0n))))
  · -- (C) the FIN not in order.
    by_cases hoff : c.recv.next.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val
    · exact text_fin_held lwB lwE hfin0 hseg hdata hnosyn hfin hverd hact hnxt hwnd
        hq hpeer hest hruns hnext_lo hle hspan hrcv hbuf
        hearly hnoKept hpost0 hnk0 hoff.1 hoff.2 (hNew hoff.1 hoff.2) hheld
    · obtain ⟨ao, -, ⟨hc1A, -⟩ | ⟨hlo, hhi, -⟩⟩ := hheld
      · exact viaFree ao hc1A (hnoOff (by omega))
      · exfalso
        omega

/-- **The receive side of a FIN segment the zero-window allowance lets
through** (not acceptable, RCV.WND = 0): the FIN is never taken or kept below
an empty edge, so the row is the FIN-free run's up to its ACK bit, and the
FIN-free zero-window step gives the receive-side clauses
(`TcpLayerTopDataGeneralGoTextZero.text_open_zero_window`). -/
theorem text_fin_zero (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict ≠ .accept)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hpeer : (peerSyn p).isSome = true)
    (hzero : c.recv.edge.val = c.recv.next.val)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    RcvSyncAt lwE c' a (p ++ [.received x]) ∧
    RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  obtain ⟨c0, c1, -, hpost0, ⟨hnk0, -⟩, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hnosyn) hcms hwf hruns hroom hle
      hedge hnot_at_next hbytes (Nat.lt_of_le_of_lt hseg.text_le (by decide)) hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [← hc1] at hcases
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost, TcpLayerTopCloseArriveFinTake.finFree] at htake
  obtain ⟨-, -, -, -, hn_ge, -⟩ := htake
  have viaFree : ∀ ao : Bool, c' = { c0 with incarnation.ack_owed := ao } →
      RcvSyncAt lwE c' a (p ++ [.received x]) ∧
      RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
      RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
    intro ao hc1
    have hk : keptPeerFin c' = none := by
      rw [hc1]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
    have hq1 : x.d.queued = boardSeqs (boardOf (lwE.view c0.early.rows) c0.early.len) := by
      rw [hq, hk, hc1]
      exact List.append_nil _
    obtain ⟨-, hrcv0, hbuf0, hearly0⟩ :=
      TcpLayerTopDataGeneralGoTextZero.text_open_zero_window lwB lwE hpost0 hfin0 hverd hnxt hq1
        hpeer hruns hzero hrcv hbuf
    rw [hc1]
    exact ⟨hrcv0, hbuf0, hearly0⟩
  rcases hcases with ⟨X, -, -, hXlt, -, -, -, -, -, -, hXbytes, -, -⟩ | ⟨-, -, hc1B⟩ |
    ⟨-, -, ao, -, ⟨hc1A, -⟩ | ⟨hlo, hhi, -⟩⟩
  · -- (A) the FIN taken below an empty edge: impossible.
    exfalso
    dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hXbytes
    have := hXbytes.1
    omega
  · exact viaFree true hc1B
  · exact viaFree ao hc1A
  · -- (C) a FIN kept strictly inside an empty window: impossible.
    exfalso
    omega

/-- **A FIN the zero-window allowance lets through stays untaken** (RCV.WND = 0): the window
`[RCV.NXT, RCV.EDGE)` is empty, so the FIN is neither taken in order nor kept
(`arrive_text_fin_board`, arms (A) and (C) with the FIN kept are impossible). -/
theorem fin_zero_untaken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (htext : sg.text.val < 2 ^ 62)
    (hzero : c.recv.edge.val = c.recv.next.val)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    c'.recv.fin = false := by
  obtain ⟨c0, c1, -, hpost0, -, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 hfin hsyn hcms hwf hruns hroom hle hedge hnot_at_next hbytes htext hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [← hc1] at hcases
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq0, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost, TcpLayerTopCloseArriveFinTake.finFree] at htake
  obtain ⟨-, -, -, -, hn_ge, -⟩ := htake
  have fin0 : c0.recv.fin = false := by rw [heq0]; exact hfin0
  rcases hcases with ⟨X, -, -, hXlt, -, -, -, -, -, -, hXbytes, -, -⟩ | ⟨-, -, hc1B⟩ |
    ⟨-, -, ao, -, ⟨hc1A, -⟩ | ⟨hlo, hhi, -⟩⟩
  · exfalso
    dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hXbytes
    have := hXbytes.1
    omega
  · rw [hc1B]; exact fin0
  · rw [hc1A]; exact fin0
  · exfalso
    omega

/-! ## A FIN segment on a row keeping the peer's FIN beyond RCV.NXT -/

private theorem sub_le_text {kf n pos t : Nat} (h1 : kf < pos + t) (h2 : pos ≤ n) :
    kf - n ≤ t - (n - pos) := by
  omega

private theorem apart_mem_lt : ∀ {b : Board} {r : Nat × Nat}, Apart b → r ∈ b → r.1 < r.2
  | [], _, _, hm => by cases hm
  | [s], r, ha, hm => by
    rw [List.mem_singleton] at hm
    subst hm
    exact ha
  | s :: t :: rest, r, ha, hm => by
    have ha' : s.1 < s.2 ∧ s.2 < t.1 ∧ Apart (t :: rest) := ha
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ha'.1
    · exact apart_mem_lt ha'.2.2 hm'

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
  have hfar : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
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

/-- **`ReceiveQueueOk` of an accepted FIN segment on a row keeping the peer's
FIN** (`KeptFin`: a FIN at `kf`, RCV.NXT ≤ `kf` < RCV.EDGE, held at the end
of a run, `hbacked`), from ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2: the decision
queuing the positions the row after `arrive_text` holds and the FIN it keeps
meets `ReceiveQueueOk` (RFC 9293 section 3.10.7.4). The Rust run, by case:

* text in order up to RCV.NXT: the FIN taken, at the segment's end
  (`take_text_kept_fin_split`, `fin_here`) or at `kf` when the text passes it
  (cut at `kf`, the held runs joined, `take_text_reaches_backed_fin_with_bytes`);
  a bare FIN or old text ending at RCV.NXT is taken too; nothing is queued;
* otherwise RCV.NXT stays: text ahead held below `kf` (`hold_early` under
  `fin_room`), then `hold_fin` at the segment's FIN (`kept_hold_fin_step`):
  the queue lies past RCV.NXT, at or before `kf`, held, the kept FIN or
  brought, and at or before the segment's FIN once that FIN is kept below
  `kf` (`TcpLayerTopDataProcRfcFin.receiveQueueOk_kept_fin_untaken`).

The held positions lie below `kf`: the log's queue is ordered up to its FIN
(`receiveState_queuedInOrder`, from `hvalid`) and `kf` ends a run. -/
theorem text_kept_fin_queue (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hpeer : (peerSyn p).isSome = true)
    (hvalid : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hearly : RecvEarlyAt lwB lwE c a p)
    (hkept : TcpLayerArrive.KeptFin c)
    (hbacked : ∃ r ∈ boardOf (lwE.view c.early.rows) c.early.len, r.2 = c.recv_cold.early_fin.val)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x := by
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  have htext_le : sg.text.val ≤ 1073741824 := Nat.le_trans hseg.text_le (by decide)
  have hfin' : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hnosyn
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, -, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  have hrfin' : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [hrfin hfin0]
    unfold keptPeerFin
    rw [ite_eq_left ⟨hfin0, hkf1, hkf2⟩]
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 ∨ rs.fin = some y :=
    queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly
  obtain ⟨rk, hrk, hrk2⟩ := hbacked
  have hn_kf : c.recv.next.val < c.recv_cold.early_fin.val := by
    have hw := hb0_win rk hrk
    have := apart_mem_lt hruns.apart hrk
    omega
  -- Held positions lie past RCV.NXT and below the kept FIN.
  have hb0_kf : ∀ q, inBoard b0 q → c.recv.next.val < q ∧ q < c.recv_cold.early_fin.val := by
    intro q hin
    obtain ⟨r, hr, h1, h2⟩ := hin
    have hw := hb0_win r hr
    have hqn : q ≠ c.recv.next.val := by
      intro he
      exact hnot_at_next (he ▸ ⟨r, hr, h1, h2⟩)
    have hmem : UInt32.ofNat q ∈ rs.queued :=
      (hq0 _).mpr (Or.inl ((mem_boardSeqs_iff hb0_win (by omega) (by omega) (by omega)).mpr
        ⟨r, hr, h1, h2⟩))
    have hord := (TcpLayerTopDataProcRfc.receiveState_queuedInOrder a p hvalid rs hrs _ hmem).2 _
      hrfin'
    have hne : q ≠ c.recv_cold.early_fin.val := by
      intro he
      have hk := TcpLayerTopDataRunsMem.run_end_not_inBoard hruns.apart hrk
      rw [hrk2, ← he] at hk
      exact hk ⟨r, hr, h1, h2⟩
    refine ⟨by omega, ?_⟩
    by_contra hge
    have hf := TcpLayerTopDataProcPos.le32_ofNat_false (a := q) (b := c.recv_cold.early_fin.val)
      (by omega) (by omega)
    rw [hf] at hord
    cases hord
  -- The Rust run in stages.
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  have hlift : lifted c.recv.next.val x.seg.header.seq.toNat = pos.val := by rw [hpos_eq, hposv]
  -- Nothing queued once the FIN is taken.
  have viaTaken : c'.recv.fin = true ∧ c'.early.len = 0#usize → ReceiveQueueOk a p x := by
    rintro ⟨hf, hl⟩
    have hk : keptPeerFin c' = none :=
      (keptPeerFin_none_iff c').2 (fun ⟨h, _, _⟩ => by rw [hf] at h; cases h)
    have e1 : boardOf (lwE.view c'.early.rows) c'.early.len = [] := by
      rw [hl]; exact boardOf_zero
    have hqnil : x.d.queued = [] := by
      rw [hq, e1, hk]; rfl
    unfold ReceiveQueueOk
    rw [hqnil]
    cases receiveArrival a p (receiveState a p) x with
    | none => exact rfl
    | some _ => intro y hy; cases hy
  -- RCV.NXT stays: the decision's queue as the spec reads it.
  have viaHold : ∀ R : conn.Conn B E,
      R.recv.next = c.recv.next → R.recv.edge = c.recv.edge → R.recv.fin = false →
      (R.recv_cold.early_fin = c.recv_cold.early_fin ∨ R.recv_cold.early_fin = seq.FAR) →
      R.early.len.val ≤ (lwE.view R.early.rows).length →
      (∀ q, inBoard (boardOf (lwE.view R.early.rows) R.early.len) q →
        c.recv.next.val < q ∧ q < c.recv_cold.early_fin.val ∧
        (inBoard b0 q ∨ (pos.val ≤ q ∧ q < pos.val + sg.text.val ∧ q < c.recv.edge.val))) →
      (c.recv.next.val < pos.val ∨ pos.val + sg.text.val < c.recv.next.val) →
      (do
        let c3 ← TcpLayerTopCloseArriveFinTake.finStep iR iM eR eM R false sg pos
        TcpLayerTopCloseArriveFinTake.limitStep iR iM eR eM c3) = ok c' →
      ReceiveQueueOk a p x := by
    intro R hRn hRe hRf hRk hRlen hRb hgap hR
    obtain ⟨c3, hc3, hl3⟩ := TcpLayerArrive.bind_ok_inv hR
    obtain ⟨h3n, h3b, h3k, h3cut⟩ := kept_hold_fin_step lwE c R c3 sg pos _ hfin' hfit
      hRn hRe hRf hRk hRlen hkf2 hedge hRb hc3
    rw [TcpLayerTopCloseArriveFinTake.limitStep_ok iR iM eR eM c3
      (by rw [h3n]; omega)] at hl3
    have e3 : c3 = c' := TcpLayerArrive.ok_inj hl3
    rw [e3] at h3b h3k h3cut
    apply TcpLayerTopDataProcRfcFin.receiveQueueOk_kept_fin_untaken a p x rs b0 c.recv.next.val
      c.recv.edge.val c.recv_cold.early_fin.val hverd hact hnosyn hfin hpeer hrs hrn hrfd' hrfin'
      hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hn_kf hkf2 hnot_at_next
    · rw [hlift, hlen_eq]; exact hgap
    · rw [hlift, hlen_eq]
      intro y hy
      rw [hq] at hy
      rcases List.mem_append.mp hy with hyb | hyf
      · obtain ⟨q, hinb, rfl⟩ := mem_boardSeqs_inBoard hyb
        obtain ⟨h1, h2, hs⟩ := h3b q hinb
        refine ⟨q, rfl, h1, Nat.le_of_lt h2, ?_, fun ha hb _ => Nat.le_of_lt (h3cut ha hb q hinb)⟩
        rcases hs with hs | ⟨s1, s2, s3⟩
        · exact Or.inl hs
        · exact Or.inr (Or.inr ⟨s1, Nat.le_of_lt s2, s3⟩)
      · obtain ⟨f, hkf, hyf'⟩ : ∃ f, keptPeerFin c' = some f ∧ y = f := by
          cases hk : keptPeerFin c' with
          | none => rw [hk] at hyf; cases hyf
          | some f => rw [hk] at hyf; exact ⟨f, rfl, List.mem_singleton.mp hyf⟩
        rw [hyf']
        rcases h3k f hkf with rfl | ⟨rfl, hlo, hhi⟩
        · refine ⟨c.recv_cold.early_fin.val, rfl, hn_kf, Nat.le_refl _, Or.inr (Or.inl rfl), ?_⟩
          intro ha hb hmem
          exfalso
          rw [hq] at hmem
          rcases List.mem_append.mp hmem with hmb | hmf
          · obtain ⟨q, hinb, heq⟩ := mem_boardSeqs_inBoard hmb
            have hq1 := (h3b q hinb).1
            have hq2 := h3cut ha hb q hinb
            have hmod : (pos.val + sg.text.val) % 4294967296 = q % 4294967296 := by
              have := congrArg UInt32.toNat heq; simpa [TcpLayerArrive.ofNat32] using this
            omega
          · rw [hkf] at hmf
            have heq := List.mem_singleton.mp hmf
            have hmod : (pos.val + sg.text.val) % 4294967296 =
                c.recv_cold.early_fin.val % 4294967296 := by
              have := congrArg UInt32.toNat heq; simpa [TcpLayerArrive.ofNat32] using this
            omega
        · exact ⟨pos.val + sg.text.val, rfl, hlo, Nat.le_of_lt hhi,
            Or.inr (Or.inr ⟨Nat.le_add_right _ _, Nat.le_refl _, by omega⟩), fun _ _ _ => Nat.le_refl _⟩
  -- Stages.
  have hstages := TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c sg bytes pos hstate
    hsyn' hpos
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf.1
    have h2 := hwf.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, hs1, hk1, hcms1, -⟩ :=
    TcpLayerTopCloseArriveFinTake.urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  rw [hc1, bind_ok] at hstages
  rw [hstages] at hrun
  obtain ⟨⟨Y, whole⟩, hts, htail⟩ := TcpLayerArrive.bind_ok_inv hrun
  change (do
      let c3 ← TcpLayerTopCloseArriveFinTake.finStep iR iM eR eM Y whole sg pos
      TcpLayerTopCloseArriveFinTake.limitStep iR iM eR eM c3) = ok c' at htail
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  have he1v : c1.recv.edge.val = c.recv.edge.val := by rw [he1]
  have hst1 : c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2 := by
    rw [hs1]; exact hstate
  -- The row the URG step leaves, up to its ACK bit, before `hold_fin`.
  have viaC1 : ∀ v : Bool,
      (c.recv.next.val < pos.val ∨ pos.val + sg.text.val < c.recv.next.val) →
      Y = { c1 with incarnation.ack_owed := v } → whole = false → ReceiveQueueOk a p x := by
    intro v hgap hY hw
    subst hY hw
    refine viaHold { c1 with incarnation.ack_owed := v } (by change c1.recv.next = _; exact hn1)
      (by change c1.recv.edge = _; exact he1) (by change c1.recv.fin = false; rw [hf1, hfin0])
      (Or.inl (by change c1.recv_cold.early_fin = _; exact hk1))
      (by change c1.early.len.val ≤ (lwE.view c1.early.rows).length; rw [hearly1]; exact hruns.len_le)
      ?_ hgap htail
    intro q hqin
    change inBoard (boardOf (lwE.view c1.early.rows) c1.early.len) q at hqin
    rw [hearly1] at hqin
    exact ⟨(hb0_kf q hqin).1, (hb0_kf q hqin).2, Or.inl hqin⟩
  by_cases htx : sg.text > 0#usize
  · have hopen : c1.recv.next.val < c1.recv.edge.val := by omega
    rw [TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 sg bytes pos htx hopen] at hts
    obtain ⟨⟨whole1, Z⟩, htake, hpair⟩ := TcpLayerArrive.bind_ok_inv hts
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hpair).symm
    by_cases hgt : pos > c1.recv.next
    · -- Ahead of RCV.NXT: held below the kept FIN.
      have hgtv : c.recv.next.val < pos.val := by rw [← hn1v]; exact hgt
      have hedge_u64 : c1.recv.edge.val ≤ U64.max := by
        have := c1.recv.edge.hBounds
        rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits] at *; omega
      obtain ⟨c2, hc2, hc2eq, marker, -, -, -, -, -, -, hinv2, -, hboard2, -⟩ :=
        TcpLayerTopDataRunsMem.arrive_hold_early_bytes_spec lwB lwE c1 sg.at sg.text bytes pos
          c1.recv.next.val c1.recv.edge.val (by rw [hb1]; exact hwf)
          (by rw [hearly1, hn1, he1]; exact hruns) (by omega) (Nat.le_refl _) (by omega) hbytes
          (by rw [hb1, hn1, he1]; exact hroom) rfl hedge_u64
      have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos = ok (false, c2) := by
        unfold arrive.Conn.take_text
        simp only [hgt, ↓reduceIte, hc2, bind_ok]
      rw [htk] at htake
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake)
      have hc2n : c2.recv.next = c.recv.next := by rw [hc2eq, hn1]
      have hc2e : c2.recv.edge = c.recv.edge := by rw [hc2eq, he1]
      refine viaHold c2 hc2n hc2e (by rw [hc2eq, hf1, hfin0]) ?_ hinv2.len_le ?_ (Or.inl hgtv) htail
      · rcases marker with h | h
        · exact Or.inl (h.trans hk1)
        · exact Or.inr h
      · intro q hqin
        rcases hboard2 q hqin with h0 | ⟨hp1, hp2, hp3⟩
        · rw [hearly1] at h0
          exact ⟨(hb0_kf q h0).1, (hb0_kf q h0).2, Or.inl h0⟩
        · have hk := hp3 (by rw [hn1, hk1]; exact hkf1)
          rw [hk1] at hk
          refine ⟨by omega, hk, Or.inr ⟨hp1, ?_, ?_⟩⟩
          · have := Nat.min_le_left sg.text.val (c1.recv.edge.val - pos.val)
            omega
          · have := Nat.min_le_right sg.text.val (c1.recv.edge.val - pos.val)
            omega
    · have hle_pos : pos.val ≤ c.recv.next.val := by
        have : ¬ c1.recv.next.val < pos.val := hgt
        omega
      obtain ⟨diff, hdiff, hdiffv, -⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.sub_spec (x := c1.recv.next) (y := pos) (by rw [hn1v]; exact hle_pos))
      set skip := UScalar.cast .Usize diff with hskip
      have hskipv : skip.val = c.recv.next.val - pos.val := by
        rw [hskip, TcpLayerTopDataArriveText.cast_u64_usize diff (by
          rw [hdiffv, hn1v, Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;>
            simp only [Usize.numBits, UScalarTy.Usize_numBits_eq, h] <;> omega),
          hdiffv, hn1v]
      by_cases hsk : skip >= sg.text
      · -- Old text only: an ACK; the FIN taken when the text ends at RCV.NXT.
        have hskv : sg.text.val ≤ skip.val := hsk
        have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos =
            ok (decide (skip = sg.text), { c1 with incarnation.ack_owed := true }) := by
          unfold arrive.Conn.take_text
          simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
          change (if skip >= sg.text then _ else _) = _
          simp only [hsk, ↓reduceIte]
          try rfl
        rw [htk] at htake
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
        by_cases hse : skip = sg.text
        · rw [decide_eq_true hse] at htail
          have hsev : skip.val = sg.text.val := congrArg UScalar.val hse
          exact viaTaken (kept_tail_whole _ c' sg pos hfin'
            (by change c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2
                exact hst1)
            (by change c1.recv.fin = false; rw [hf1, hfin0])
            (by change c1.recv.next.val < c1.recv.edge.val; exact hopen)
            (by change c1.recv.edge.val < _; rw [he1v]; exact hedge) htail)
        · have hsev : skip.val ≠ sg.text.val := fun h => hse (UScalar.eq_of_val_eq h)
          exact viaC1 true (Or.inr (by omega)) rfl (decide_eq_false hse)
      · -- New text in order: the FIN taken.
        have hnew : c.recv.next.val < pos.val + sg.text.val := by
          have : ¬ sg.text.val ≤ skip.val := hsk
          omega
        have hfin0f : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.FIN) = 0#u8 :=
          and_zero_of_flag (TcpLayerArrive.has_fin _) (TcpLayerTopCloseArriveFinTake.finFree_fin sg)
        have hbF : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
          have h := (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.FIN).symm.trans
            (TcpLayerArrive.has_fin sg.flags)
          rw [TcpLayerArrive.ok_inj h]; exact hfin'
        have hkept1 : TcpLayerArrive.KeptFin c1 := by
          unfold TcpLayerArrive.KeptFin
          rw [hn1, he1, hk1]
          exact hkept
        have hne0 : ¬ c1.early.len = 0#usize := by
          intro h0
          rw [hearly1] at h0
          have : b0 = [] := by rw [hb0, h0]; exact boardOf_zero
          rw [this] at hrk
          cases hrk
        have hsplit := TcpLayerTopCloseArriveTextSpec.take_text_kept_fin_split iR iM eR eM lwB lwE c1 sg
          (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos rfl rfl hfin0f hbF
          (by rw [hb1]; exact hwf) (by rw [hearly1, hn1, he1]; exact hruns)
          (by rw [hb1, hn1, he1]; exact hroom) (by omega) (by omega) hbytes hkept1 hne0
          (by omega) (by omega)
        by_cases hwithin : pos.val + sg.text.val ≤ c1.recv_cold.early_fin.val
        · obtain ⟨X, hX, hXn, hXe, hXf, hXs, -, -⟩ := hsplit.1 hwithin
          rw [hX] at htake
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
          rw [hk1] at hwithin
          exact viaTaken (kept_tail_whole _ c' sg pos hfin'
            (by rw [hXs]; exact hst1) (by rw [hXf, hf1, hfin0]) (by rw [hXn, hXe]; omega)
            (by rw [hXe, he1v]; exact hedge) htail)
        · have hpast : c1.recv_cold.early_fin.val < pos.val + sg.text.val := by omega
          rw [hsplit.2 hpast] at htake
          have hroomE : min c1.recv.edge.val (c1.recv.next.val +
              ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val)) =
              c1.recv.edge.val := by rw [hb1, hn1, he1]; omega
          have hrk' : rk ∈ boardOf (lwE.view c1.early.rows) c1.early.len := by
            rw [hearly1]; exact hrk
          have hrk2' : rk.2 = c1.recv_cold.early_fin.val := by rw [hk1]; exact hrk2
          have hrkw := hb0_win rk hrk
          obtain ⟨wh, beforeFin, afterFin, final, took, finish, atFin, bstate, -, -, ffin, fnext, -,
              -, fearly, bfin, -⟩ :=
            TcpLayerTopCloseArriveTextSpec.take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c1
              (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos c1.recv.next.val
              (by rw [hb1]; exact hwf) (by rw [hroomE, hearly1, hn1, he1]; exact hruns) hkept1
              (by omega) (by rw [hf1]; exact hfin0) (by omega) (by change _ < sg.text.val; omega)
              hfin0f hbytes ⟨rk, hrk', hrk2', by
                rw [hk1, hn1, hb1]
                have hft : (TcpLayerTopCloseArriveFinTake.finFree sg).text.val = sg.text.val := rfl
                rw [hft, he1v]
                have hk1v : c1.recv_cold.early_fin.val = c.recv_cold.early_fin.val := by rw [hk1]
                have hrk1 := apart_mem_lt hruns.apart hrk
                have hm : c.recv_cold.early_fin.val - c.recv.next.val ≤
                    min (min (min (sg.text.val - (c.recv.next.val - pos.val))
                      (c.recv.edge.val - c.recv.next.val))
                      ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
                      (c.recv_cold.early_fin.val - c.recv.next.val) :=
                  Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨sub_le_text (by rw [← hk1v]; exact hpast) hle_pos,
                    Nat.sub_le_sub_right (Nat.le_of_lt hkf2) _⟩,
                    Nat.le_trans (Nat.sub_le_sub_right (Nat.le_of_lt hkf2) _) hroom⟩,
                    Nat.le_refl _⟩
                omega⟩
          rw [took] at htake
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
          have hbst : beforeFin.state = .Established ∨ beforeFin.state = .FinWait1 ∨
              beforeFin.state = .FinWait2 := by rw [bstate]; exact hst1
          have hafter := (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_storage hbst bfin
            (by rw [atFin, hk1]; omega) finish).2
          exact viaTaken (kept_tail_done lwE _ c' sg pos _ hfin' hfit ffin
            (by rw [fearly]; exact hafter) (by rw [fnext, hk1]; omega) htail)
  · -- No text: the FIN at the segment's place.
    have htext0 : sg.text = 0#usize := by
      apply UScalar.eq_of_val_eq
      have : ¬ (0 < sg.text.val) := fun h => htx h
      have z : (0#usize : Usize).val = 0 := rfl
      omega
    have htv : sg.text.val = 0 := by rw [htext0]; rfl
    rw [TcpLayerTopCloseArriveFinTake.textStage_bare iR iM eR eM c1 sg bytes pos htext0] at hts
    by_cases hp : pos = c1.incarnation.recv.next
    · rw [ite_eq_left hp] at hts
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hts).symm
      exact viaTaken (kept_tail_whole _ c' sg pos hfin'
        (by change c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2
            exact hst1)
        (by change c1.recv.fin = false; rw [hf1, hfin0]) (by change c1.recv.next.val < c1.recv.edge.val; omega)
        (by change c1.recv.edge.val < _; rw [he1v]; exact hedge) htail)
    · rw [ite_eq_right hp] at hts
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hts).symm
      have hpv : pos.val ≠ c.recv.next.val := by
        intro h; exact hp (UScalar.eq_of_val_eq (by rw [h]; exact hn1v.symm))
      exact viaC1 _ (by omega) rfl rfl


/-- **In-order text on a row keeping a FIN takes a FIN** (RFC 9293 section 3.10.7.4): on an
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row that has not taken the peer's FIN and keeps one at
`kf` beyond RCV.NXT, held at the end of a run, a FIN segment whose text reaches RCV.NXT with
new octets leaves a row that has taken a FIN: its own when it ends at or before `kf`
(`take_text_kept_fin_split`, `fin_here`, `arrive_fin`), else the kept one, reached when the
text is cut at `kf` and the held runs are joined (`take_text_reaches_backed_fin_with_bytes`). -/
theorem arrive_text_kept_inorder_taken (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hfin' : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (htext_le : sg.text.val ≤ 1073741824)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hkept : TcpLayerArrive.KeptFin c)
    (hbacked : ∃ r ∈ boardOf (lwE.view c.early.rows) c.early.len, r.2 = c.recv_cold.early_fin.val)
    (hlo : lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val)
    (hhi : c.recv.next.val < lifted c.recv.next.val sg.seq.val + sg.text.val)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    c'.recv.fin = true := by
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  obtain ⟨rk, hrk, hrk2⟩ := hbacked
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  rw [← hposv] at hlo hhi
  have hstages := TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c sg bytes pos hstate
    hsyn' hpos
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf.1
    have h2 := hwf.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, hs1, hk1, hcms1, -⟩ :=
    TcpLayerTopCloseArriveFinTake.urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  rw [hc1, bind_ok] at hstages
  rw [hstages] at hrun
  obtain ⟨⟨Y, whole⟩, hts, htail⟩ := TcpLayerArrive.bind_ok_inv hrun
  change (do
      let c3 ← TcpLayerTopCloseArriveFinTake.finStep iR iM eR eM Y whole sg pos
      TcpLayerTopCloseArriveFinTake.limitStep iR iM eR eM c3) = ok c' at htail
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  have he1v : c1.recv.edge.val = c.recv.edge.val := by rw [he1]
  have hst1 : c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2 := by
    rw [hs1]; exact hstate
  have htx : sg.text > 0#usize := by change 0 < sg.text.val; omega
  have hopen : c1.recv.next.val < c1.recv.edge.val := by omega
  rw [TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 sg bytes pos htx hopen] at hts
  obtain ⟨⟨whole1, Z⟩, htake, hpair⟩ := TcpLayerArrive.bind_ok_inv hts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hpair).symm
  have hle_pos : pos.val ≤ c.recv.next.val := hlo
  have hfin0f : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin _) (TcpLayerTopCloseArriveFinTake.finFree_fin sg)
  have hbF : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h := (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.FIN).symm.trans
      (TcpLayerArrive.has_fin sg.flags)
    rw [TcpLayerArrive.ok_inj h]; exact hfin'
  have hkept1 : TcpLayerArrive.KeptFin c1 := by
    unfold TcpLayerArrive.KeptFin
    rw [hn1, he1, hk1]
    exact hkept
  have hne0 : ¬ c1.early.len = 0#usize := by
    intro h0
    rw [hearly1] at h0
    have : b0 = [] := by rw [hb0, h0]; exact boardOf_zero
    rw [this] at hrk
    cases hrk
  have hsplit := TcpLayerTopCloseArriveTextSpec.take_text_kept_fin_split iR iM eR eM lwB lwE c1 sg
    (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos rfl rfl hfin0f hbF
    (by rw [hb1]; exact hwf) (by rw [hearly1, hn1, he1]; exact hruns)
    (by rw [hb1, hn1, he1]; exact hroom) (by omega) (by omega) hbytes hkept1 hne0
    (by omega) (by omega)
  by_cases hwithin : pos.val + sg.text.val ≤ c1.recv_cold.early_fin.val
  · -- Its own FIN, at the end of the text below the kept one.
    obtain ⟨X, hX, hXn, hXe, hXf, hXs, -, -⟩ := hsplit.1 hwithin
    rw [hX] at htake
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
    rw [hk1] at hwithin
    exact (kept_tail_whole _ c' sg pos hfin'
      (by rw [hXs]; exact hst1) (by rw [hXf, hf1, hfin0]) (by rw [hXn, hXe]; omega)
      (by rw [hXe, he1v]; exact hedge) htail).1
  · -- Past the kept FIN: cut at it, the held runs joined, the kept FIN taken.
    have hpast : c1.recv_cold.early_fin.val < pos.val + sg.text.val := by omega
    rw [hsplit.2 hpast] at htake
    have hroomE : min c1.recv.edge.val (c1.recv.next.val +
        ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val)) =
        c1.recv.edge.val := by rw [hb1, hn1, he1]; omega
    have hrk' : rk ∈ boardOf (lwE.view c1.early.rows) c1.early.len := by
      rw [hearly1]; exact hrk
    have hrk2' : rk.2 = c1.recv_cold.early_fin.val := by rw [hk1]; exact hrk2
    have hrkw := hb0_win rk hrk
    obtain ⟨wh, beforeFin, afterFin, final, took, finish, atFin, bstate, -, -, ffin, fnext, -,
        -, fearly, bfin, -⟩ :=
      TcpLayerTopCloseArriveTextSpec.take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c1
        (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos c1.recv.next.val
        (by rw [hb1]; exact hwf) (by rw [hroomE, hearly1, hn1, he1]; exact hruns) hkept1
        (by omega) (by rw [hf1]; exact hfin0) (by omega) (by change _ < sg.text.val; omega)
        hfin0f hbytes ⟨rk, hrk', hrk2', by
          rw [hk1, hn1, hb1]
          have hft : (TcpLayerTopCloseArriveFinTake.finFree sg).text.val = sg.text.val := rfl
          rw [hft, he1v]
          have hk1v : c1.recv_cold.early_fin.val = c.recv_cold.early_fin.val := by rw [hk1]
          have hrk1 := apart_mem_lt hruns.apart hrk
          have hm : c.recv_cold.early_fin.val - c.recv.next.val ≤
              min (min (min (sg.text.val - (c.recv.next.val - pos.val))
                (c.recv.edge.val - c.recv.next.val))
                ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
                (c.recv_cold.early_fin.val - c.recv.next.val) :=
            Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨sub_le_text (by rw [← hk1v]; exact hpast) hle_pos,
              Nat.sub_le_sub_right (Nat.le_of_lt hkf2) _⟩,
              Nat.le_trans (Nat.sub_le_sub_right (Nat.le_of_lt hkf2) _) hroom⟩,
              Nat.le_refl _⟩
          omega⟩
    rw [took] at htake
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
    have hbst : beforeFin.state = .Established ∨ beforeFin.state = .FinWait1 ∨
        beforeFin.state = .FinWait2 := by rw [bstate]; exact hst1
    have hafter := (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_storage hbst bfin
      (by rw [atFin, hk1]; omega) finish).2
    exact (kept_tail_done lwE _ c' sg pos _ hfin' hfit ffin
      (by rw [fearly]; exact hafter) (by rw [fnext, hk1]; omega) htail).1

end Queue

end TcpLayerTopDataGeneralGoTextFin

#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_accept
#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_zero
#print axioms TcpLayerTopDataGeneralGoTextFin.text_open_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.text_kept_fin_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.arrive_text_kept_inorder_taken
#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_taken
