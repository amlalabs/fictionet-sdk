import TcpLayerTopCloseArriveFinTake
import TcpLayerTopDataProcRfcFin
import TcpLayerTopDataGeneralGoTextStay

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

private theorem mem_take_map {l : List assemble.Run} {len : Nat} {r : Nat × Nat}
    (h : r ∈ List.map (fun r : assemble.Run => (r.start.val, r.«end».val)) (List.take len l)) :
    ∃ k, ∃ hk : k < l.length, k < len ∧
      r = ((l[k]'hk).start.val, (l[k]'hk).«end».val) := by
  obtain ⟨run, hrun, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hrun
  have hk' : k < min len l.length := by rwa [List.length_take] at hk
  refine ⟨k, by omega, by omega, ?_⟩
  rw [← hget, List.getElem_take]

private theorem getElem_mem_take_map {l : List assemble.Run} {len k : Nat}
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
private theorem inBoard_below {l : List assemble.Run} {len fin : Nat}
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
private theorem inBoard_prefix {l : List assemble.Run} {len index fin : Nat}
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
private theorem inBoard_cut {l l' : List assemble.Run} {len index m fin : Nat}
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
    (hest : established a (p ++ [.received x]) = true)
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
  obtain ⟨c0, c1, -, hpost0, hnk0, hrun1, hcases⟩ :=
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
  obtain ⟨c0, hc0, hpost, hnk0⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c sg bytes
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
    c.recv.edge.val hverd hact hnosyn (Or.inl hnofin) hpeer hest hrs hrn hrfd' hrfin' hb0_win hq0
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
  obtain ⟨c0, c1, -, hpost0, hnk0, hrun1, hcases⟩ :=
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

end Queue

end TcpLayerTopDataGeneralGoTextFin

#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.text_open_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue
