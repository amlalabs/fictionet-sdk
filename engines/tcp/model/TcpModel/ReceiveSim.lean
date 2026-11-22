import TcpModel.LogFacts
import TcpModel.Conn

/-! # What `rfc/tcp`'s receive state does with one arrival

`rfc/tcp` says how far RCV.NXT moves when a segment is taken
(`receiveState`, through `receiveArrival` and `consumePositions`): over the
contiguous sequence positions from RCV.NXT that the segment carries inside
the receive window, or inside a window this side announced before
(RFC 7323 §2.4 rule 1). This module works that out for the arrivals the
model takes, in closed form:

* `arrival_sim`: an in-order receiver at RCV.NXT `N` with RCV.WND `W`, whose
  earlier announced windows end no later than `N + W`, moves RCV.NXT over
  `Tcb.textCount N W s` octets of a segment `s`, and over its FIN when the FIN
  is in order and in the window: what the model's `Tcb.takeText` takes.
* `first_sim`: the peer's <SYN,ACK> that establishes the connection moves
  RCV.NXT over all its text and its FIN.
* `passive_sim`: the peer's <SYN> in LISTEN leaves RCV.NXT just past it.
* `quiet_sim`: a segment not taken leaves the state as it was.

Every statement is about `rfc/tcp`'s own definitions. -/

namespace TcpModel.ReceiveSim

open TcpProtoSpec TcpProtoSpec.SendStream TcpModel.LogFacts

/-! ## Sequence numbers as offsets -/

theorem off_sub (N : UInt32) (j : Nat) (hj : j < 2 ^ 32) : ((N + UInt32.ofNat j) - N).toNat = j := by
  have hN := N.toNat_lt
  rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem le32_iff (N y : UInt32) : le32 N y = true ↔ (y - N).toNat < 2 ^ 31 := by
  unfold le32
  rw [lt32_toNat]
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨_, h⟩)
    · subst h; simp
    · exact h
  · intro h
    by_cases h0 : (y - N).toNat = 0
    · left
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub] at h0
      have := N.toNat_lt
      have := y.toNat_lt
      omega
    · right; omega

theorem lt32_iff' (x y : UInt32) : lt32 x y = true ↔ 0 < (y - x).toNat ∧ (y - x).toNat < 2 ^ 31 := by
  rw [lt32_toNat]
  simp

theorem off_add (N : UInt32) (a b : Nat) :
    N + UInt32.ofNat a + UInt32.ofNat b = N + UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem one_off (N : UInt32) (a : Nat) : N + 1 + UInt32.ofNat a = N + UInt32.ofNat (a + 1) := by
  rw [show (1 : UInt32) = UInt32.ofNat 1 from rfl, off_add, Nat.add_comm]

theorem off_zero (N : UInt32) : N + UInt32.ofNat 0 = N := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
  have := N.toNat_lt
  omega

/-! ## Walking a contiguous run -/

/-- `consumePositions` over a run of `m` positions from `N` that stops
there, with fuel enough. -/
theorem consume_run (qs : List UInt32) :
    ∀ (m fuel : Nat) (N : UInt32),
      (∀ j < m, qs.contains (N + UInt32.ofNat j) = true) →
      qs.contains (N + UInt32.ofNat m) = false → m ≤ fuel →
      consumePositions fuel N qs = N + UInt32.ofNat m := by
  intro m
  induction m with
  | zero =>
    intro fuel N _ hstop _
    rw [off_zero] at hstop ⊢
    cases fuel with
    | zero => rfl
    | succ f => simp only [consumePositions, hstop, Bool.false_eq_true, ↓reduceIte]
  | succ m ih =>
    intro fuel N hrun hstop hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h0 : qs.contains N = true := by
      have := hrun 0 (by omega)
      rwa [off_zero] at this
    simp only [consumePositions, h0, ↓reduceIte]
    rw [ih f (N + 1) (fun j hj => by rw [one_off]; exact hrun (j + 1) (by omega))
      (by rw [one_off]; exact hstop) (by omega), one_off]

/-- A list holding `m` distinct positions from `N` has at least `m` entries. -/
theorem run_le_length (qs : List UInt32) (N : UInt32) (m : Nat) (hm : m ≤ 2 ^ 32)
    (h : ∀ j < m, qs.contains (N + UInt32.ofNat j) = true) : m ≤ qs.length := by
  have hnd : ((List.range m).map fun j => N + UInt32.ofNat j).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro x y hx hy hxy hxy'
    rw [List.mem_range] at hx hy
    have := congrArg (fun z => (z - N).toNat) hxy'
    rw [off_sub N x (by omega), off_sub N y (by omega)] at this
    exact hxy this
  have hsub : ((List.range m).map fun j => N + UInt32.ofNat j) ⊆ qs := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [List.mem_range] at hj
    have := h j hj
    rwa [List.contains_iff_mem] at this
  have := hnd.length_le_of_subset hsub
  simpa using this

/-! ## `receiveArrival`, named in parts -/

/-- The FIN position `receiveArrival` keeps. -/
def finOf (added : List UInt32) (old : ReceiveState) (r : Rx) : Option UInt32 :=
  if r.seg.header.flags.fin && added.contains (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1))
  then some (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) else old.fin

/-- The positions `receiveArrival` may consume. -/
def qsOf (added : List UInt32) (old : ReceiveState) (r : Rx) : List UInt32 :=
  (old.queued ++ added).filter fun y =>
    le32 old.next y && (match finOf added old r with
      | none => true
      | some f => le32 y f)

/-- `receiveArrival`'s result past its first two tests. -/
def arrivalOf (added : List UInt32) (old : ReceiveState) (r : Rx) (ready : Bool) : ReceiveState :=
  let n := if ready then consumePositions (qsOf added old r).length old.next (qsOf added old r) else old.next
  { next := n, queued := (qsOf added old r).filter (fun y => le32 n y), fin := finOf added old r,
    finDone := (finOf added old r).any (fun f => lt32 f n) }

theorem receiveArrival_some (a : Agreed) (p : List TcpProtoSpec.Event) (old : ReceiveState) (r : Rx)
    (ht : r.taken = true) (hd : old.finDone = false) :
    receiveArrival a p (some old) r =
      some (arrivalOf (receivePositions a p r) old r (established a (p ++ [.received r]))) := by
  simp only [receiveArrival, ht, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
  rfl

theorem receiveArrival_none (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (ht : r.taken = true) :
    receiveArrival a p none r =
      some (arrivalOf (receivePositions a p r)
        { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false } r
        (established a (p ++ [.received r]))) := by
  simp only [receiveArrival, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
  rfl

theorem mem_qsOf (added : List UInt32) (old : ReceiveState) (r : Rx) (y : UInt32) :
    (qsOf added old r).contains y = true ↔
      (y ∈ old.queued ∨ y ∈ added) ∧ le32 old.next y = true ∧
        (∀ f, finOf added old r = some f → le32 y f = true) := by
  rw [List.contains_iff_mem, qsOf, List.mem_filter, List.mem_append]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hm, hl, hf⟩
    refine ⟨hm, hl, fun f hfe => ?_⟩
    rw [hfe] at hf
    exact hf
  · rintro ⟨hm, hl, hf⟩
    refine ⟨hm, hl, ?_⟩
    cases hfe : finOf added old r with
    | none => rfl
    | some f => exact hf f hfe

/-- The step's last touch: `receiveStep` keeps no position queued (the
decision's `queued` is empty) and keeps the FIN only once it is consumed. -/
theorem finalize (x : ReceiveState) :
    { x with queued := [], fin := x.fin.filter (fun f => x.finDone || ([] : List UInt32).contains f) } =
      { next := x.next, queued := [], fin := if x.finDone then x.fin else none, finDone := x.finDone } := by
  rcases x with ⟨n, q, fx, fd⟩
  cases fd <;> cases fx <;> rfl

/-! ## The receive window, with every window announced before -/

theorem not_lt32_of_win {y N : UInt32} {W : Nat} (hW : W ≤ 65535) (h : (y - N).toNat < W) :
    lt32 y N = false := by
  apply Bool.eq_false_iff.mpr
  intro hl
  rw [lt32_iff'] at hl
  rw [UInt32.toNat_sub] at hl h
  have := N.toNat_lt
  have := y.toNat_lt
  omega

/-- Past the peer's SYN, a position is one the receiver honors exactly when
it is in the current window, when every window announced before ends no
later than the current one (RFC 7323 §2.4 rule 1). -/
theorem window_iff (a : Agreed) (p : List TcpProtoSpec.Event) (N : UInt32) (W : Nat)
    (hW : W ≤ 65535)
    (hacks : ∀ w ∈ sentAcks a p, ∃ k, k < 2 ^ 17 ∧ w.1 + UInt32.ofNat k = N ∧ w.2 ≤ k + W)
    (y : UInt32) :
    (le32 N y && (inRange32 N W y || (sentAcks a p).any fun w => inRange32 w.1 w.2 y)) = true ↔
      (y - N).toNat < W := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, inRange32_toNat, decide_eq_true_eq,
    le32_iff]
  constructor
  · rintro ⟨hd, h | ⟨w, hw, hin⟩⟩
    · exact h
    · obtain ⟨k, hk, hwk, hw2⟩ := hacks w hw
      have e1 := congrArg UInt32.toNat hwk
      rw [UInt32.toNat_add, UInt32.toNat_ofNat'] at e1
      rw [UInt32.toNat_sub] at hin hd ⊢
      have := N.toNat_lt
      have := y.toNat_lt
      have := w.1.toNat_lt
      omega
  · intro h
    exact ⟨by omega, Or.inl h⟩

theorem mem_positions_synced (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx)
    (hps : (peerSyn p).isSome = true) (y : UInt32) :
    y ∈ receivePositions a p r ↔
      (∃ i < r.seg.segLen, r.seg.header.seq + UInt32.ofNat i = y) ∧
      (le32 r.d.rcvNxt y && (inRange32 r.d.rcvNxt r.d.rcvWnd y ||
        (sentAcks a p).any fun w => inRange32 w.1 w.2 y)) = true := by
  have hn : (peerSyn p).isNone = false := by
    cases h : peerSyn p <;> simp_all
  simp [receivePositions, List.mem_filter, List.mem_map, List.mem_range, hn]

theorem mem_positions_first (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx)
    (hps : peerSyn p = none) (y : UInt32) :
    y ∈ receivePositions a p r ↔
      (∃ i < r.seg.segLen, r.seg.header.seq + UInt32.ofNat i = y) ∧ y ≠ r.seg.header.seq := by
  simp [receivePositions, List.mem_filter, List.mem_map, List.mem_range, hps]

/-! ## What the model takes -/

/-- The receive state after taking `c` from RCV.NXT `N`. -/
def after (N : UInt32) (c : Nat × Bool) : ReceiveState :=
  { next := N + UInt32.ofNat (c.1 + if c.2 then 1 else 0), queued := [],
    fin := if c.2 then some (N + UInt32.ofNat c.1) else none, finDone := c.2 }

theorem takeCount_le (N : UInt32) (W : Nat) (s : Segment) : (Tcb.textCount N W s).1 ≤ W := by
  unfold Tcb.textCount
  split <;> simp

theorem takeCount_fin (N : UInt32) (W : Nat) (s : Segment) (h : (Tcb.textCount N W s).2 = true) :
    (Tcb.textCount N W s).1 < W := by
  unfold Tcb.textCount at h ⊢
  by_cases hlt : lt32 N s.firstDataSeq = true
  · simp [hlt] at h
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    omega

/-! ## One arrival -/

/-- The end of the computation, once the run consumed is known: the state
is `after N c` and `rcvdData` grows by `c.1`. -/
theorem arrival_finish (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (old : ReceiveState)
    (added : List UInt32) (N : UInt32) (c : Nat × Bool) (m : Nat)
    (hrs : receiveState a (p ++ [.received r]) = some { arrivalOf added old r true with
      queued := [], fin := (arrivalOf added old r true).fin.filter fun f =>
        (arrivalOf added old r true).finDone || ([] : List UInt32).contains f })
    (hold : old.next = N)
    (hbefore : rcvdTerm a (p, .received r) =
      ((arrivalOf added old r true).next - N).toNat - (if (arrivalOf added old r true).finDone then 1 else 0))
    (hm : m < 2 ^ 32)
    (hrun : ∀ j < m, (qsOf added old r).contains (N + UInt32.ofNat j) = true)
    (hstop : (qsOf added old r).contains (N + UInt32.ofNat m) = false)
    (hmc : m = c.1 + if c.2 then 1 else 0)
    (hfd : (finOf added old r).any (fun f => lt32 f (N + UInt32.ofNat m)) = c.2)
    (hff : c.2 = true → finOf added old r = some (N + UInt32.ofNat c.1)) :
    receiveState a (p ++ [.received r]) = some (after N c) ∧ rcvdTerm a (p, .received r) = c.1 := by
  have hn : (arrivalOf added old r true).next = N + UInt32.ofNat m := by
    simp only [arrivalOf, ↓reduceIte, hold]
    exact consume_run _ m _ N hrun hstop (run_le_length _ N m (by omega) hrun)
  have hd : (arrivalOf added old r true).finDone = c.2 := by
    rw [← hfd, ← hn]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hrs, finalize, hn, hd]
    simp only [after, Option.some.injEq]
    rw [← hmc]
    cases hc : c.2
    · rfl
    · simp only [↓reduceIte]
      rw [show (arrivalOf added old r true).fin = finOf added old r from rfl, hff hc]
  · rw [hbefore, hn, hd, off_sub N m hm, hmc, Nat.add_sub_cancel]

/-- An in-order receive state at RCV.NXT `N`: nothing queued, no FIN. -/
def inOrder (N : UInt32) : ReceiveState := ⟨N, [], none, false⟩

/-- The receive state after the arrival, as `receiveStep` leaves it, for a
taken segment arriving at an in-order state. -/
theorem receiveState_taken (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (N : UInt32)
    (hst : receiveState a p = some (inOrder N)) (htaken : r.taken = true) (hq : r.d.queued = []) :
    receiveState a (p ++ [.received r]) =
      some { arrivalOf (receivePositions a p r) (inOrder N) r (established a (p ++ [.received r])) with
        queued := [],
        fin := (arrivalOf (receivePositions a p r) (inOrder N) r
          (established a (p ++ [.received r]))).fin.filter fun f =>
          (arrivalOf (receivePositions a p r) (inOrder N) r
            (established a (p ++ [.received r]))).finDone || ([] : List UInt32).contains f } := by
  rw [receiveState_concat, hst]
  simp only [receiveStep]
  rw [receiveArrival_some a p (inOrder N) r htaken rfl, hq]
  rfl

/-- One arrival taken by an in-order receiver past the peer's SYN: RCV.NXT
moves over `Tcb.textCount N W s` octets and the FIN when it is taken, nothing
is queued, and `rcvdData` grows by the octets. -/
theorem arrival_sim (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (N : UInt32) (W : Nat)
    (hst : receiveState a p = some (inOrder N))
    (hps : (peerSyn p).isSome = true)
    (htaken : r.taken = true) (hN : r.d.rcvNxt = N) (hWd : r.d.rcvWnd = W) (hq : r.d.queued = [])
    (hW : W ≤ 65535) (hsyn : r.seg.header.flags.syn = false) (hlen : r.seg.data.length ≤ 65535)
    (hest : established a (p ++ [.received r]) = true)
    (hacks : ∀ w ∈ sentAcks a p, ∃ k, k < 2 ^ 17 ∧ w.1 + UInt32.ofNat k = N ∧ w.2 ≤ k + W) :
    receiveState a (p ++ [.received r]) = some (after N (Tcb.textCount N W r.seg)) ∧
      rcvdTerm a (p, .received r) = (Tcb.textCount N W r.seg).1 := by
  have hfirst : r.seg.firstDataSeq = r.seg.header.seq := by simp [Segment.firstDataSeq, hsyn]
  have hL : r.seg.segLen = r.seg.data.length + (if r.seg.header.flags.fin then 1 else 0) := by
    simp [Segment.segLen, hsyn]
  have hLb : r.seg.segLen ≤ 65536 := by rw [hL]; split <;> omega
  have hadd : ∀ y, y ∈ receivePositions a p r ↔
      (∃ i < r.seg.segLen, r.seg.header.seq + UInt32.ofNat i = y) ∧ (y - N).toNat < W := by
    intro y
    rw [mem_positions_synced a p r hps y, hN, hWd, window_iff a p N W hW hacks y]
  have hrs := receiveState_taken a p r N hst htaken hq
  rw [hest] at hrs
  have hbefore : rcvdTerm a (p, .received r) =
      ((arrivalOf (receivePositions a p r) (inOrder N) r true).next - N).toNat -
        (if (arrivalOf (receivePositions a p r) (inOrder N) r true).finDone then 1 else 0) := by
    simp only [rcvdTerm, hst, hrs]
    rfl
  have hseqb := r.seg.header.seq.toNat_lt
  have hNb := N.toNat_lt
  by_cases hlt : lt32 N r.seg.header.seq = true
  · -- The segment starts after RCV.NXT: nothing is taken.
    have hc : Tcb.textCount N W r.seg = (0, false) := by simp [Tcb.textCount, hfirst, hlt]
    rw [hc]
    refine arrival_finish a p r (inOrder N) _ N (0, false) 0 hrs rfl hbefore (by decide)
      (fun j hj => absurd hj (Nat.not_lt_zero _)) ?_ rfl ?_ (fun h => absurd h (by decide))
    · rw [off_zero]
      apply Bool.eq_false_iff.mpr
      intro hm
      rw [mem_qsOf] at hm
      obtain ⟨hm | hm, -, -⟩ := hm
      · simp [inOrder] at hm
      · rw [hadd] at hm
        obtain ⟨⟨i, hi, hi'⟩, -⟩ := hm
        rw [lt32_iff'] at hlt
        have e := congrArg UInt32.toNat hi'
        rw [UInt32.toNat_add, UInt32.toNat_ofNat'] at e
        rw [UInt32.toNat_sub] at hlt
        omega
    · rw [off_zero]
      unfold finOf
      split
      · rename_i hc'
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc'
        obtain ⟨-, hm⟩ := hc'
        rw [hadd] at hm
        simp only [Option.any_some]
        exact not_lt32_of_win hW hm.2
      · rfl
  · -- The segment starts at or before RCV.NXT.
    have hlt' : lt32 N r.seg.header.seq = false := Bool.eq_false_iff.mpr hlt
    obtain ⟨skip, hskip⟩ : ∃ skip, skip = (N - r.seg.header.seq).toNat := ⟨_, rfl⟩
    have hsk2 : skip = (2 ^ 32 - r.seg.header.seq.toNat + N.toNat) % 2 ^ 32 := by
      rw [hskip, UInt32.toNat_sub]
    have hsk : skip ≤ 2 ^ 31 := by
      rw [lt32_toNat] at hlt'
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hlt'
      rw [UInt32.toNat_sub] at hlt'
      omega
    have hLf : r.seg.data.length ≤ r.seg.segLen ∧ r.seg.segLen ≤ r.seg.data.length + 1 := by
      rw [hL]; split <;> omega
    have hc : Tcb.textCount N W r.seg = (min (r.seg.data.length - skip) W,
        r.seg.header.flags.fin && decide (skip ≤ r.seg.data.length) &&
          decide (r.seg.data.length - skip < W)) := by
      simp only [Tcb.textCount, hfirst, hlt', Bool.false_eq_true, ↓reduceIte]
      rw [← hskip]
    -- `N + j` is one of the segment's positions exactly when `skip + j` is.
    have hseg : ∀ j, j < 2 ^ 31 → ((∃ i < r.seg.segLen, r.seg.header.seq + UInt32.ofNat i =
        N + UInt32.ofNat j) ↔ skip + j < r.seg.segLen) := by
      intro j hj
      constructor
      · rintro ⟨i, hi, he⟩
        have e := congrArg UInt32.toNat he
        rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at e
        omega
      · intro h
        refine ⟨skip + j, h, ?_⟩
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
        omega
    -- The FIN, kept exactly when it is taken.
    have hfinOf : finOf (receivePositions a p r) (inOrder N) r =
        if (Tcb.textCount N W r.seg).2 then some (N + UInt32.ofNat (Tcb.textCount N W r.seg).1) else none := by
      simp only [hc]
      unfold finOf
      by_cases hfin : r.seg.header.flags.fin = true
      · have hL2 : r.seg.segLen = r.seg.data.length + 1 := by rw [hL, hfin]; simp
        have hL1 : r.seg.segLen - 1 = r.seg.data.length := by omega
        rw [hL1]
        by_cases hin : skip ≤ r.seg.data.length ∧ r.seg.data.length - skip < W
        · have hmem : (receivePositions a p r).contains
              (r.seg.header.seq + UInt32.ofNat r.seg.data.length) = true := by
            rw [List.contains_iff_mem, hadd]
            refine ⟨⟨r.seg.data.length, by omega, rfl⟩, ?_⟩
            rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
            omega
          rw [hfin, hmem, decide_eq_true hin.1, decide_eq_true hin.2]
          simp only [Bool.and_self, ↓reduceIte, Option.some.injEq]
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
          omega
        · have hmem : (receivePositions a p r).contains
              (r.seg.header.seq + UInt32.ofNat r.seg.data.length) = false := by
            apply Bool.eq_false_iff.mpr
            intro hm
            rw [List.contains_iff_mem, hadd] at hm
            obtain ⟨-, hw⟩ := hm
            rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat'] at hw
            apply hin
            omega
          have hd : (decide (skip ≤ r.seg.data.length) && decide (r.seg.data.length - skip < W)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          rw [hfin, hmem, Bool.true_and, Bool.and_assoc, hd]
          rfl
      · have hfin' : r.seg.header.flags.fin = false := Bool.eq_false_iff.mpr hfin
        rw [hfin']
        rfl
    -- Which positions from `N` may be consumed.
    have hqm : ∀ j, j < 2 ^ 31 →
        ((qsOf (receivePositions a p r) (inOrder N) r).contains (N + UInt32.ofNat j) = true ↔
          skip + j < r.seg.segLen ∧ j < W) := by
      intro j hj
      rw [mem_qsOf]
      constructor
      · rintro ⟨hm | hm, -, -⟩
        · simp [inOrder] at hm
        · rw [hadd, hseg j hj, off_sub N j (by omega)] at hm
          exact hm
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr ?_, ?_, ?_⟩
        · rw [hadd, hseg j hj, off_sub N j (by omega)]
          exact ⟨h1, h2⟩
        · show le32 N (N + UInt32.ofNat j) = true
          rw [le32_iff, off_sub N j (by omega)]
          omega
        · intro f hf
          rw [hfinOf] at hf
          split at hf
          · rename_i hc2
            rw [Option.some.injEq] at hf
            subst hf
            simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hc2 ⊢
            rw [le32_iff, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat',
              UInt32.toNat_ofNat']
            omega
          · simp at hf
    -- The run consumed.
    obtain ⟨m, hm⟩ : ∃ m, m = min W (r.seg.segLen - skip) := ⟨_, rfl⟩
    have hmW : m ≤ W := by omega
    refine arrival_finish a p r (inOrder N) _ N _ m hrs rfl hbefore (by omega)
      (fun j hj => (hqm j (by omega)).mpr ⟨by omega, by omega⟩) ?_ ?_ ?_ ?_
    · apply Bool.eq_false_iff.mpr
      intro h
      have := (hqm m (by omega)).mp h
      omega
    · simp only [hc]
      cases hfin : r.seg.header.flags.fin
      · have hL0 : r.seg.segLen = r.seg.data.length := by rw [hL, hfin]; simp
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hL2 : r.seg.segLen = r.seg.data.length + 1 := by rw [hL, hfin]; simp
        simp only [Bool.true_and]
        by_cases h1 : skip ≤ r.seg.data.length ∧ r.seg.data.length - skip < W
        · rw [decide_eq_true h1.1, decide_eq_true h1.2]
          simp only [Bool.and_self, ↓reduceIte]
          omega
        · have hd : (decide (skip ≤ r.seg.data.length) && decide (r.seg.data.length - skip < W)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          rw [hd]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
    · rw [hfinOf]
      split
      · rename_i hc2
        simp only [Option.any_some]
        have hcf := takeCount_fin N W r.seg hc2
        rw [hc2]
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hc2 hcf ⊢
        have hL2 : r.seg.segLen = r.seg.data.length + 1 := by rw [hL, hc2.1.1]; simp
        rw [lt32_iff', UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat',
          UInt32.toNat_ofNat']
        omega
      · rename_i hc2
        simp only [Option.any_none]
        exact (Bool.eq_false_iff.mpr hc2).symm
    · intro h
      simp only [hfinOf, h, ↓reduceIte]

/-- The peer's <SYN,ACK> that establishes the connection, its text and FIN
fitting the window: RCV.NXT moves from just past its SYN over all its text
and its FIN, which is what `Tcb.textCount` takes of it. -/
theorem first_sim (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (W : Nat)
    (hst : receiveState a p = none) (hps : peerSyn p = none)
    (htaken : r.taken = true) (hq : r.d.queued = [])
    (hsyn : r.seg.header.flags.syn = true) (hlen : r.seg.data.length ≤ 65535)
    (hfit : r.seg.data.length + (if r.seg.header.flags.fin then 1 else 0) ≤ W)
    (hest : established a (p ++ [.received r]) = true) :
    receiveState a (p ++ [.received r]) =
        some (after (r.seg.header.seq + 1) (Tcb.textCount (r.seg.header.seq + 1) W r.seg)) ∧
      rcvdTerm a (p, .received r) = (Tcb.textCount (r.seg.header.seq + 1) W r.seg).1 := by
  have hL : r.seg.segLen = 1 + r.seg.data.length + (if r.seg.header.flags.fin then 1 else 0) := by
    simp [Segment.segLen, hsyn]; omega
  have hLf : 1 + r.seg.data.length ≤ r.seg.segLen ∧ r.seg.segLen ≤ r.seg.data.length + 2 := by
    rw [hL]; split <;> omega
  have hrs : receiveState a (p ++ [.received r]) = some { arrivalOf (receivePositions a p r)
      (inOrder (r.seg.header.seq + 1)) r true with
        queued := [],
        fin := (arrivalOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r true).fin.filter
          fun f => (arrivalOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r true).finDone ||
            ([] : List UInt32).contains f } := by
    rw [receiveState_concat, hst]
    simp only [receiveStep]
    rw [receiveArrival_none a p r htaken, hest, hq]
    rfl
  have hbefore : rcvdTerm a (p, .received r) =
      ((arrivalOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r true).next -
          (r.seg.header.seq + 1)).toNat -
        (if (arrivalOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r true).finDone
          then 1 else 0) := by
    simp only [rcvdTerm, hst, hrs]
  have hseqb := r.seg.header.seq.toNat_lt
  -- The text starts just past the SYN, inside what the window holds.
  have hc : Tcb.textCount (r.seg.header.seq + 1) W r.seg = (r.seg.data.length, r.seg.header.flags.fin) := by
    have hf : r.seg.firstDataSeq = r.seg.header.seq + 1 := by simp [Segment.firstDataSeq, hsyn]
    simp only [Tcb.textCount, hf, lt32_self, Bool.false_eq_true, ↓reduceIte, UInt32.sub_self,
      UInt32.toNat_zero, Nat.sub_zero, Nat.zero_le, decide_true, Bool.and_true]
    cases hfin : r.seg.header.flags.fin
    · rw [hfin] at hfit
      simp only [Bool.false_and, Prod.mk.injEq, and_true]
      simp at hfit
      omega
    · rw [hfin] at hfit
      simp only [Bool.true_and, Prod.mk.injEq, decide_eq_true_eq]
      simp at hfit
      omega
  have hseq1 : ∀ j, (r.seg.header.seq + 1 + UInt32.ofNat j) = r.seg.header.seq + UInt32.ofNat (1 + j) := by
    intro j
    rw [one_off, Nat.add_comm]
  -- `seq + 1 + j` is one of the segment's positions past its SYN exactly when `1 + j` is.
  have hadd : ∀ j, j < 2 ^ 31 → ((r.seg.header.seq + 1 + UInt32.ofNat j) ∈ receivePositions a p r ↔
      1 + j < r.seg.segLen) := by
    intro j hj
    rw [mem_positions_first a p r hps, hseq1]
    constructor
    · rintro ⟨⟨i, hi, he⟩, -⟩
      have e := congrArg UInt32.toNat he
      rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at e
      omega
    · intro h
      refine ⟨⟨1 + j, h, rfl⟩, ?_⟩
      intro he
      have e := congrArg UInt32.toNat he
      rw [UInt32.toNat_add, UInt32.toNat_ofNat'] at e
      omega
  have hfinOf : finOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r =
      if r.seg.header.flags.fin then some (r.seg.header.seq + 1 + UInt32.ofNat r.seg.data.length)
      else none := by
    unfold finOf
    cases hfin : r.seg.header.flags.fin
    · rfl
    · have hL2 : r.seg.segLen - 1 = 1 + r.seg.data.length := by rw [hL, hfin]; simp
      have hmem : (receivePositions a p r).contains
          (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) = true := by
        rw [List.contains_iff_mem, hL2, ← hseq1, hadd _ (by omega)]
        rw [hL, hfin]; simp
      rw [hmem, hL2, ← hseq1]
      rfl
  have hqm : ∀ j, j < 2 ^ 31 →
      ((qsOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r).contains
        (r.seg.header.seq + 1 + UInt32.ofNat j) = true ↔ 1 + j < r.seg.segLen) := by
    intro j hj
    rw [mem_qsOf]
    constructor
    · rintro ⟨hm | hm, -, -⟩
      · simp [inOrder] at hm
      · exact (hadd j hj).mp hm
    · intro h
      refine ⟨Or.inr ((hadd j hj).mpr h), ?_, ?_⟩
      · show le32 (r.seg.header.seq + 1) (r.seg.header.seq + 1 + UInt32.ofNat j) = true
        rw [le32_iff, off_sub _ j (by omega)]
        omega
      · intro f hf
        rw [hfinOf] at hf
        cases hfin : r.seg.header.flags.fin
        · rw [hfin] at hf; simp at hf
        · rw [hfin] at hf
          simp only [↓reduceIte, Option.some.injEq] at hf
          subst hf
          rw [hL, hfin] at h
          simp at h
          rw [hseq1, hseq1, le32_iff, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add,
            UInt32.toNat_ofNat', UInt32.toNat_ofNat']
          omega
  rw [hc]
  refine arrival_finish a p r (inOrder (r.seg.header.seq + 1)) _ (r.seg.header.seq + 1)
    (r.seg.data.length, r.seg.header.flags.fin) (r.seg.segLen - 1) hrs rfl hbefore (by omega)
    (fun j hj => (hqm j (by omega)).mpr (by omega)) ?_ ?_ ?_ ?_
  · apply Bool.eq_false_iff.mpr
    intro h
    have := (hqm _ (by omega)).mp h
    omega
  · rw [hL]
    split <;> simp_all
    omega
  · rw [hfinOf]
    cases hfin : r.seg.header.flags.fin
    · rfl
    · have hL2 : r.seg.segLen - 1 = r.seg.data.length + 1 := by rw [hL, hfin]; simp; omega
      simp only [↓reduceIte, Option.any_some, hL2]
      rw [hseq1, hseq1, lt32_iff', UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add,
        UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      omega
  · intro h
    simp only at h
    rw [hfinOf, h]
    rfl

/-- The peer's <SYN> in LISTEN (no ACK, so the connection is not yet
established): RCV.NXT is just past it, and its text waits. -/
theorem passive_sim (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx)
    (hst : receiveState a p = none)
    (htaken : r.taken = true) (hq : r.d.queued = [])
    (hsyn : r.seg.header.flags.syn = true) (hlen : r.seg.data.length ≤ 65535)
    (hest : established a (p ++ [.received r]) = false) :
    receiveState a (p ++ [.received r]) = some (inOrder (r.seg.header.seq + 1)) ∧
      rcvdTerm a (p, .received r) = 0 := by
  have hseqb := r.seg.header.seq.toNat_lt
  have hfd : (finOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r).any
      (fun f => lt32 f (r.seg.header.seq + 1)) = false := by
    unfold finOf
    split
    · simp only [Option.any_some]
      apply Bool.eq_false_iff.mpr
      intro hl
      rw [lt32_iff', UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat'] at hl
      have : r.seg.segLen ≤ r.seg.data.length + 2 := by
        simp only [Segment.segLen]; split <;> split <;> omega
      have : 2 ≤ r.seg.segLen := by
        simp only [Segment.segLen, hsyn]; rename_i hc; simp only [Bool.and_eq_true] at hc
        rw [hc.1]; simp
      simp only [UInt32.toNat_ofNat] at hl
      omega
    · rfl
  have hrs : receiveState a (p ++ [.received r]) = some { arrivalOf (receivePositions a p r)
      (inOrder (r.seg.header.seq + 1)) r false with
        queued := [],
        fin := (arrivalOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r false).fin.filter
          fun f => (arrivalOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r false).finDone ||
            ([] : List UInt32).contains f } := by
    rw [receiveState_concat, hst]
    simp only [receiveStep]
    rw [receiveArrival_none a p r htaken, hest, hq]
    rfl
  have hd : (arrivalOf (receivePositions a p r) (inOrder (r.seg.header.seq + 1)) r false).finDone = false :=
    hfd
  refine ⟨?_, ?_⟩
  · rw [hrs, finalize, hd]
    rfl
  · simp only [rcvdTerm, hst, hrs, hd]
    simp [arrivalOf, inOrder]

/-- A segment not taken, or taken after the peer's FIN: the receive state
stays as it was. -/
theorem stays_sim (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (N : UInt32)
    (F : Option UInt32) (fd : Bool)
    (hst : receiveState a p = some ⟨N, [], F, fd⟩) (h : r.taken = false ∨ fd = true)
    (hq : r.d.queued = []) (hF : fd = false → F = none) :
    receiveState a (p ++ [.received r]) = some ⟨N, [], F, fd⟩ ∧ rcvdTerm a (p, .received r) = 0 := by
  have ha : receiveArrival a p (some ⟨N, [], F, fd⟩) r = some ⟨N, [], F, fd⟩ := by
    rcases h with h | h
    · simp [receiveArrival, h]
    · cases ht : r.taken
      · simp [receiveArrival, ht]
      · simp [receiveArrival, ht, h]
  have hrs : receiveState a (p ++ [.received r]) = some ⟨N, [], F, fd⟩ := by
    rw [receiveState_concat, hst]
    simp only [receiveStep]
    rw [ha, hq]
    cases fd
    · rw [hF rfl]
      rfl
    · cases F <;> rfl
  refine ⟨hrs, ?_⟩
  simp only [rcvdTerm, hst, hrs]
  cases fd <;> simp

/-- A segment not taken before the peer's SYN: still no receive state. -/
theorem none_sim (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx)
    (hst : receiveState a p = none) (ht : r.taken = false) :
    receiveState a (p ++ [.received r]) = none ∧ rcvdTerm a (p, .received r) = 0 := by
  have hrs : receiveState a (p ++ [.received r]) = none := by
    rw [receiveState_concat, hst]
    simp [receiveStep, receiveArrival, ht]
  refine ⟨hrs, ?_⟩
  simp [rcvdTerm, hst, hrs]

/-- A segment sent: the receive state keeps all it had when nothing is
queued. -/
theorem sent_sim (a : Agreed) (p : List TcpProtoSpec.Event) (t : Tx)
    (hq : ∀ q, receiveState a p = some q → q.queued = []) :
    receiveState a (p ++ [.sent t]) = receiveState a p ∧ rcvdTerm a (p, .sent t) = 0 := by
  refine ⟨?_, rfl⟩
  rw [receiveState_concat]
  simp only [receiveStep]
  cases h : receiveState a p with
  | none => rfl
  | some q =>
    have hq' := hq q h
    obtain ⟨n, qq, f, d⟩ := q
    simp only at hq'
    subst hq'
    rfl

/-- Any other protocol log entry leaves the receive state as it was. -/
theorem other_sim (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event)
    (h1 : e.rx? = none) (h2 : e.tx? = none) :
    receiveState a (p ++ [e]) = receiveState a p ∧ rcvdTerm a (p, e) = 0 := by
  cases e with
  | sent x => simp [Event.tx?] at h2
  | received x => simp [Event.rx?] at h1
  | _ => exact ⟨by rw [receiveState_concat]; rfl, rfl⟩

/-! ## The receiver's octets (`recvOctets`)

`rfc/tcp`'s `ReceiveDataOk` reads what RECEIVE returned against
`peerOctets`: at each sequence number, the octet the receiver took there
while it was new (`recvOctetStep`). The model holds nothing out of order, so
after every entry no octet is held, and an in-order arrival adds to the
stream exactly the octets `Tcb.takeText` takes. -/

theorem recvOctets_concat (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    recvOctets a (p ++ [e]) = recvOctetStep a (recvOctets a p) (p, e) := by
  simp [recvOctets, withPrefix_concat, List.foldl_append]

theorem receiveState_none_prev (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event)
    (h : receiveState a (p ++ [e]) = none) : receiveState a p = none := by
  rw [receiveState_concat] at h
  cases hs : receiveState a p with
  | none => rfl
  | some st =>
    rw [hs] at h
    exfalso
    cases e with
    | received r =>
      have hne : receiveArrival a p (some st) r ≠ none := by
        unfold receiveArrival
        intro h
        simp only [Option.getD_some] at h
        split at h
        · simp at h
        · split at h <;> simp at h
      simp only [receiveStep] at h
      cases hra : receiveArrival a p (some st) r with
      | none => exact hne hra
      | some q => rw [hra] at h; simp at h
    | sent t => simp [receiveStep] at h
    | _ => simp [receiveStep] at h

/-- Before the receive state exists, nothing is held and the stream is
empty. -/
theorem octets_of_none (a : Agreed) :
    ∀ p : List TcpProtoSpec.Event, receiveState a p = none → recvOctets a p = ⟨[], []⟩ := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro h
    have hp := receiveState_none_prev a p e h
    rw [recvOctets_concat, ih hp]
    cases e with
    | received r => simp only [recvOctetStep, h]
    | sent t => simp only [recvOctetStep, h]
    | _ => rfl

/-- An entry that is neither a segment sent nor one received leaves the
octets as they were. -/
theorem octets_other (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event)
    (h1 : e.rx? = none) (h2 : e.tx? = none) : recvOctets a (p ++ [e]) = recvOctets a p := by
  rw [recvOctets_concat]
  cases e with
  | sent x => simp [Event.tx?] at h2
  | received x => simp [Event.rx?] at h1
  | _ => rfl

/-- A segment sent, with no octet held, leaves the octets as they were. -/
theorem octets_sent (a : Agreed) (p : List TcpProtoSpec.Event) (t : Tx) (s : List (Option UInt8))
    (hp : recvOctets a p = ⟨[], s⟩) : recvOctets a (p ++ [.sent t]) = ⟨[], s⟩ := by
  rw [recvOctets_concat, hp]
  cases hc : receiveState a (p ++ [.sent t]) with
  | none => simp [recvOctetStep, hc]
  | some c => simp [recvOctetStep, hc]

/-- A segment after which RCV.NXT has not moved and nothing is queued, with
no octet held before it: the octets are as they were. -/
theorem octets_still (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (s : List (Option UInt8))
    (hp : recvOctets a p = ⟨[], s⟩)
    (h : ∀ c, receiveState a (p ++ [.received r]) = some c →
      c.queued = [] ∧ c.next = ((receiveState a p).getD
        { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }).next) :
    recvOctets a (p ++ [.received r]) = ⟨[], s⟩ := by
  rw [recvOctets_concat, hp]
  cases hc : receiveState a (p ++ [.received r]) with
  | none => simp [recvOctetStep, hc]
  | some c =>
    obtain ⟨hq, hn⟩ := h c hc
    simp only [recvOctetStep, hc, hq]
    rw [← hn, UInt32.sub_self]
    simp

theorem sub_add_off (N f : UInt32) (k : Nat) (h : (N - f).toNat + k < 2 ^ 32) :
    (N + UInt32.ofNat k - f).toNat = (N - f).toNat + k := by
  have hN := N.toNat_lt
  have hf := f.toNat_lt
  rw [UInt32.toNat_sub] at h
  rw [UInt32.toNat_sub, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

/-- What `List.lookup` finds among the octets a segment brings in. -/
theorem lookup_fresh (L : List UInt32) (P : UInt32 → Bool) (g : UInt32 → Option UInt8) (y : UInt32) :
    (L.filterMap fun z => if P z then (g z).map (z, ·) else none).lookup y =
      if y ∈ L ∧ P y = true then g y else none := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.filterMap_cons]
    by_cases hyz : y = z
    · subst hyz
      by_cases hP : P y = true
      · cases hg : g y with
        | none => simp [hP, hg, ih]
        | some v => simp [hP]
      · simp [hP, ih]
    · have hb : (y == z) = false := beq_false_of_ne hyz
      by_cases hP : P z = true
      · cases hg : g z with
        | none => simp [hP, ih, hyz]
        | some v => simp [hP, List.lookup, ih, hyz, hb]
      · simp [hP, ih, hyz]

theorem range_getElem? (D : List UInt8) (n : Nat) (h : n ≤ D.length) :
    (List.range n).map (fun k => D[k]?) = (D.take n).map some := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take]
    omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getElem?_eq_getElem (show i < D.length by omega)]

/-- The run of positions `after N c` consumed, with the FIN's left out. -/
theorem got_after (N : UInt32) (c : Nat × Bool) (L : List (UInt32 × UInt8)) (hc : c.1 < 2 ^ 31) :
    (List.range ((after N c).next - N).toNat).filterMap (fun k =>
      if (after N c).fin == some (N + UInt32.ofNat k) then none
      else some (L.lookup (N + UInt32.ofNat k))) =
    (List.range c.1).map fun k => L.lookup (N + UInt32.ofNat k) := by
  have hn : ((after N c).next - N).toNat = c.1 + (if c.2 then 1 else 0) := by
    simp only [after]
    exact off_sub N _ (by split <;> omega)
  rw [hn]
  have hmain : (List.range c.1).filterMap (fun k =>
      if (after N c).fin == some (N + UInt32.ofNat k) then none
      else some (L.lookup (N + UInt32.ofNat k))) =
      (List.range c.1).map fun k => L.lookup (N + UInt32.ofNat k) := by
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro k hk
    rw [List.mem_range] at hk
    have hne : ((after N c).fin == some (N + UInt32.ofNat k)) = false := by
      simp only [after]
      split
      · apply Bool.eq_false_iff.mpr
        intro he
        rw [beq_iff_eq, Option.some.injEq] at he
        have := congrArg (fun z => (z - N).toNat) he
        rw [off_sub N _ (by omega), off_sub N _ (by omega)] at this
        omega
      · rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
  cases hc2 : c.2
  · simpa using hmain
  · simp only [↓reduceIte]
    rw [List.range_succ, List.filterMap_append, hmain]
    have hfin : (after N c).fin = some (N + UInt32.ofNat c.1) := by simp [after, hc2]
    simp [hfin]


/-- An in-order receiver at RCV.NXT `N`, nothing queued and no octet held,
taking `c.1` octets of `r` from its octet `skip` on, and its FIN when `c.2`:
the stream grows by exactly those octets, and nothing is held after. -/
theorem octets_take (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (s : List (Option UInt8))
    (N : UInt32) (c : Nat × Bool) (skip : Nat)
    (hp : recvOctets a p = ⟨[], s⟩)
    (hold : (receiveState a p).getD
      { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false } = inOrder N)
    (htaken : r.taken = true)
    (hrs : receiveState a (p ++ [.received r]) = some (after N c))
    (hcW : c.1 < 2 ^ 31)
    (hpos : ∀ k < c.1, N + UInt32.ofNat k ∈ receivePositions a p r)
    (hoct : ∀ k < c.1, octetAt r.seg (N + UInt32.ofNat k) = r.seg.data[skip + k]?)
    (hlen : c.1 ≤ r.seg.data.length - skip) :
    recvOctets a (p ++ [.received r]) = ⟨[], s ++ ((r.seg.data.drop skip).take c.1).map some⟩ := by
  rw [recvOctets_concat, hp]
  have h1 : (inOrder N).next = N := rfl
  have h2 : (inOrder N).queued = [] := rfl
  have h3 : (inOrder N).finDone = false := rfl
  have h4 : (after N c).queued = [] := rfl
  simp only [recvOctetStep, hrs, hold, htaken, h1, h2, h3, h4, Bool.not_false, Bool.and_self, ↓reduceIte,
    List.nil_append, List.contains_nil, Bool.not_false, Bool.and_true, List.filter_false]
  congr 2
  rw [got_after N c _ hcW, ← range_getElem? _ _ (by rw [List.length_drop]; omega)]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [lookup_fresh, List.getElem?_drop, ← hoct k hk]
  have hle : le32 N (N + UInt32.ofNat k) = true := by
    rw [le32_iff, off_sub N k (by omega)]
    omega
  simp [hpos k hk, hle]

end TcpModel.ReceiveSim
