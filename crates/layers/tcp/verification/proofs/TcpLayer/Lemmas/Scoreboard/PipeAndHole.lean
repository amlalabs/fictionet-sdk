module

public import TcpLayer.Lemmas.Scoreboard.LostEdge
import all Aeneas.Std.Scalar.SaturatingOps
import TcpLayer.Effect.Assemble.HolePipe
import TcpLayer.Effect.Assemble.LostEdge
import TcpLayer.Effect.Assemble.Pipe
public import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsLostEdge
import TcpLayer.Effect.Assemble.RunsPipe
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Seq.Sub0

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

public section

namespace TcpLayerScoreboard

/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)


private def sackedOctetsAbove (b : Board) (s : Nat) : List Nat :=
  b.flatMap fun r => List.range' (max r.1 (s + 1)) (r.2 - max r.1 (s + 1))

private theorem mem_sackedOctetsAbove {b : Board} {s x : Nat} :
    x ∈ sackedOctetsAbove b s ↔ s < x ∧ sacked b x = true := by
  unfold sackedOctetsAbove sacked
  simp only [List.mem_flatMap, List.mem_range'_1, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, lower, upper⟩
    have hleft := Nat.le_max_left r.1 (s + 1)
    have hright := Nat.le_max_right r.1 (s + 1)
    exact ⟨by omega, r, hr, by omega, by omega⟩
  · rintro ⟨above, r, hr, lower, upper⟩
    have bound : max r.1 (s + 1) ≤ x := max_le lower (by omega)
    exact ⟨r, hr, bound, by omega⟩

private theorem sackedOctetsAbove_nodup {b : Board} (s : Nat)
    (pairwise : b.Pairwise fun r q => r.2 < q.1) :
    (sackedOctetsAbove b s).Nodup := by
  induction b with
  | nil => simp [sackedOctetsAbove]
  | cons r rest ih =>
    have separated := List.pairwise_cons.mp pairwise
    rw [sackedOctetsAbove, List.flatMap_cons, List.nodup_append]
    refine ⟨List.nodup_range', ih separated.2, ?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
    have gap := separated.1 q hq
    have left := List.mem_range'_1.mp hx
    have right := List.mem_range'_1.mp hy
    have lo := Nat.le_max_left q.1 (s + 1)
    omega

/-- Retaining fewer acknowledged octets cannot increase the octet count
above the checked position. The history may merge the retained ranges. -/
theorem octetsAbove_mono_of_sacked {retained history : Board} (s : Nat)
    (hap : Apart retained)
    (covered : ∀ x, s < x → sacked retained x = true → sacked history x = true) :
    octetsAbove retained s ≤ octetsAbove history s := by
  have included : sackedOctetsAbove retained s ⊆ sackedOctetsAbove history s := by
    intro x inside
    obtain ⟨hs, hx⟩ := mem_sackedOctetsAbove.mp inside
    exact mem_sackedOctetsAbove.mpr ⟨hs, covered x hs hx⟩
  have bound := (sackedOctetsAbove_nodup s ((apart_iff retained).1 hap).2).length_le_of_subset included
  simpa only [sackedOctetsAbove, List.length_flatMap, List.length_range', octetsAbove] using bound

/-! ## `SetPipe` -/

/-- What the octets `a ≤ s < c`, none SACKed, add to pipe: those at or
past the edge, and those below `rxt`. -/
@[expose] def holePipe (edge rxt a c : Nat) : Nat := (c - max a edge) + (min c rxt - a)

/-- The sum of `holePipe` over the holes before, between and after the
runs. -/
@[expose] def holeSum (edge rxt : Nat) : Board → Nat → Nat → Nat
  | [], a, mx => holePipe edge rxt a mx
  | r :: rest, a, mx => holePipe edge rxt a r.1 + holeSum edge rxt rest r.2 mx

/-- What one octet that is not SACKed adds to pipe, by the edge. -/
private def octetEdge (edge rxt s : Nat) : Nat :=
  (if s < edge then 0 else 1) + (if s < rxt then 1 else 0)

private theorem hole_pipe_val {a c edge rxt r : U64}
    (h : assemble.hole_pipe a c edge rxt = ok r) :
    r.val = holePipe edge.val rxt.val a.val c.val := by
  match (TcpEffect.hole_pipe_effect a c edge rxt r).mp h with
  | .mk (low := hi) (liveBytes := hlive) (high := hi1) (againBytes := hagain) (add := hadd) =>
    have h1 := TcpEffect.max64_val hi
    have h2 := sub0_val hlive
    have h3 := TcpEffect.min64_val hi1
    have h4 := sub0_val hagain
    have h5 := add_ok _ _ r hadd
    unfold holePipe
    omega

private theorem pipe_loop_spec (rows : Slice assemble.Run) (len : Usize)
    (b : Board) (hlen : b.length ≤ len.val)
    (hget : ∀ i, i < len.val → ∀ hi : i < rows.val.length,
      ∃ h : i < b.length, b[i] = ((rows.val[i]).start.val, (rows.val[i]).end.val))
    (edge rxt : U64) (i : Usize) (acc out : U64 × U64)
    (hrun : TcpEffect.PipeLoopRun rows len edge rxt i acc out) :
    ∀ mx : Nat, out.1.val + holePipe edge.val rxt.val out.2.val mx =
      acc.1.val + holeSum edge.val rxt.val (b.drop i.val) acc.2.val mx := by
  induction hrun with
  | @done i acc hge =>
    intro mx
    have hd : b.drop i.val = [] := List.drop_of_length_le (by omega)
    simp only [hd, holeSum]
  | @step i i1 acc acc' _ hlt hstep hinc _ ih =>
    match hstep with
    | .mk (run := run) (hole := hval) (pipe1 := p1) (read := hrun) (holeBytes := hi1) (add := hp1) =>
      dsimp only at ih
      obtain ⟨hir, hrv⟩ := slice_index_ok rows i run hrun
      obtain ⟨hib, hbv⟩ := hget i.val hlt hir
      have hb1 : (b[i.val]).1 = run.start.val := by simp [hbv, hrv]
      have hb2 : (b[i.val]).2 = run.end.val := by simp [hbv, hrv]
      have hi1v := hole_pipe_val hi1
      have hp1v := add_ok acc.1 hval p1 hp1
      have hi2v : i1.val = i.val + 1 := add_ok i 1#usize i1 hinc
      intro mx
      have hrec := ih mx
      rw [List.drop_eq_getElem_cons hib]
      simp only [holeSum]
      rw [hb1, hb2, ← hi2v]
      omega

theorem pipe_val (rows : Slice assemble.Run) (len : Usize)
    (b : Board) (hlen : b.length ≤ len.val)
    (hget : ∀ i, i < len.val → ∀ hi : i < rows.val.length,
      ∃ h : i < b.length, b[i] = ((rows.val[i]).start.val, (rows.val[i]).end.val))
    (una mx edge rxt p : U64)
    (h : assemble.pipe rows len una mx edge rxt = ok p) :
    p.val = holeSum edge.val rxt.val b una.val mx.val := by
  match (TcpEffect.pipe_effect rows len una mx edge rxt p).mp h with
  | .mk (pipeAcc := p1) (fromEnd := a1) (tail := i) (loop := hloop) (tailBytes := hi) (add := hadd) =>
    have hiv := hole_pipe_val hi
    have hpv := add_ok p1 i p hadd
    have hsum := pipe_loop_spec rows len b hlen hget edge rxt 0#usize (0#u64, una) (p1, a1)
      hloop mx.val
    have h0 : (0#usize : Usize).val = 0 := rfl
    have h0' : (0#u64 : U64).val = 0 := rfl
    dsimp only at hsum
    rw [h0, h0', List.drop_zero] at hsum
    omega

private theorem range_split {a c d : Nat} (hac : a ≤ c) (hcd : c ≤ d) :
    List.range' a (d - a) = List.range' a (c - a) ++ List.range' c (d - c) := by
  obtain ⟨m, rfl⟩ : ∃ m, c = a + m := ⟨c - a, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = a + m + n := ⟨d - (a + m), by omega⟩
  rw [show a + m + n - a = m + n by omega, show a + m - a = m by omega,
    show a + m + n - (a + m) = n by omega, List.range'_append_1]

private theorem range_sum (edge rxt : Nat) (n a : Nat) :
    ((List.range' a n).map (octetEdge edge rxt)).sum = holePipe edge rxt a (a + n) := by
  induction n generalizing a with
  | zero =>
    simp only [List.range'_zero, List.map_nil, List.sum_nil, holePipe, Nat.add_zero]
    omega
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1)]
    unfold holePipe octetEdge
    split_ifs <;> omega

private theorem range_sum' (edge rxt a c : Nat) :
    ((List.range' a (c - a)).map (octetEdge edge rxt)).sum = holePipe edge rxt a c := by
  rw [range_sum]
  unfold holePipe
  omega

/-- The octets `a ≤ s < mx` that are not SACKed are those of the holes
before, between and after the runs. -/
private theorem unsacked_sum (edge rxt mx : Nat) (b : Board) :
    ∀ a, (∀ r ∈ b, r.1 < r.2) → b.Pairwise (fun r q => r.2 < q.1) →
    (∀ r ∈ b, a ≤ r.1) → (∀ r ∈ b, r.2 ≤ mx) →
    (((List.range' a (mx - a)).filter fun s => !sacked b s).map (octetEdge edge rxt)).sum =
      holeSum edge rxt b a mx := by
  induction b with
  | nil =>
    intro a _ _ _ _
    have hf : (List.range' a (mx - a)).filter (fun s => !sacked [] s) =
        List.range' a (mx - a) := by
      rw [List.filter_eq_self]
      intro s _
      simp [sacked]
    rw [hf, range_sum']
    simp only [holeSum]
  | cons r rest ih =>
    intro a hne hpw ha hmx
    have hr := hne r List.mem_cons_self
    have har := ha r List.mem_cons_self
    have hrm := hmx r List.mem_cons_self
    have hp := List.pairwise_cons.1 hpw
    have h1 : (List.range' a (r.1 - a)).filter (fun s => !sacked (r :: rest) s) =
        List.range' a (r.1 - a) := by
      rw [List.filter_eq_self]
      intro s hs
      have hs' := List.mem_range'_1.1 hs
      have hf : sacked (r :: rest) s = false := by
        rw [sacked_false_iff]
        intro q hq
        rcases List.mem_cons.1 hq with hq | hq
        · rw [hq]; left; omega
        · have := hp.1 q hq
          left; omega
      simp [hf]
    have h2 : (List.range' r.1 (r.2 - r.1)).filter (fun s => !sacked (r :: rest) s) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      have hs' := List.mem_range'_1.1 hs
      have ht : sacked (r :: rest) s = true :=
        sacked_true_of 0 (Nat.zero_lt_succ _) (show r.1 ≤ s by omega) (show s < r.2 by omega)
      simp [ht]
    have h3 : (List.range' r.2 (mx - r.2)).filter (fun s => !sacked (r :: rest) s) =
        (List.range' r.2 (mx - r.2)).filter (fun s => !sacked rest s) := by
      apply List.filter_congr
      intro s hs
      have hs' := List.mem_range'_1.1 hs
      have hf : (decide (r.1 ≤ s) && decide (s < r.2)) = false := by
        simp
        omega
      show (!sacked (r :: rest) s) = (!sacked rest s)
      unfold sacked
      rw [List.any_cons, hf, Bool.false_or]
    rw [range_split har (show r.1 ≤ mx by omega), range_split (Nat.le_of_lt hr) hrm]
    simp only [List.filter_append, List.map_append, List.sum_append_nat]
    rw [h1, h2, h3, range_sum',
      ih r.2 (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hp.2
        (fun q hq => Nat.le_of_lt (hp.1 q hq)) (fun q hq => hmx q (List.mem_cons_of_mem _ hq))]
    simp only [holeSum, List.map_nil, List.sum_nil, Nat.zero_add]

@[expose] def octetPipeWith (lost : Nat → Bool) (rxt s : Nat) : Nat :=
  (if lost s then 0 else 1) + (if s < rxt then 1 else 0)

@[expose] def pipeWith (b : Board) (lost : Nat → Bool) (una mx rxt : Nat) : Nat :=
  (((List.range' una (mx - una)).filter fun s => !sacked b s).map
    (octetPipeWith lost rxt)).sum

/-- The pipe computed with the native filtered loss criterion and the stored
board's SACK coverage. -/
@[expose] def PipeOkKept (b : Board) (dropped smss una mx rxt p : Nat) : Prop :=
  p = pipeWith b (isLostKept b dropped smss) una mx rxt

theorem PipeOkKept.unique {b : Board} {dropped smss una mx rxt p p' : Nat}
    (left : PipeOkKept b dropped smss una mx rxt p)
    (right : PipeOkKept b dropped smss una mx rxt p') : p = p' :=
  left.trans right.symm

theorem pipeOkKept_zero (b : Board) (smss una mx rxt p : Nat) :
    PipeOkKept b 0 smss una mx rxt p = PipeOk b smss una mx rxt p := by
  have zero : isLostKept b 0 smss = isLost b smss := funext (isLostKept_zero b smss)
  unfold PipeOkKept
  rw [zero]
  rfl

theorem pipe_ok {b : Board} {lost : Nat → Bool} {una mx edge rxt p : Nat} (hap : Apart b)
    (hin : ∀ r ∈ b, una ≤ r.1 ∧ r.2 ≤ mx)
    (hedge : ∀ s, sacked b s = false → (s < edge ↔ lost s = true))
    (hpv : p = holeSum edge rxt b una mx) : p = pipeWith b lost una mx rxt := by
  unfold pipeWith
  rw [hpv, ← unsacked_sum edge rxt mx b una ((apart_iff b).1 hap).1 ((apart_iff b).1 hap).2
    (fun r hr => (hin r hr).1) (fun r hr => (hin r hr).2)]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hs' : sacked b s = false := by
    have := (List.mem_filter.1 hs).2
    simpa using this
  have hiff := hedge s hs'
  unfold octetPipeWith octetEdge
  by_cases hl : lost s = true
  · have hlt : s < edge := hiff.2 hl
    simp [hl, hlt]
  · have hnl : ¬ s < edge := fun h => hl (hiff.1 h)
    simp [hl, hnl]


/-- With HighRxt at SND.UNA the pipe is the count of the octets neither SACKed nor lost. -/
theorem pipeWith_una (b : Board) (lost : Nat → Bool) (una mx : Nat) :
    pipeWith b lost una mx una =
      (List.range (mx - una)).countP fun i => !sacked b (una + i) && !lost (una + i) := by
  unfold pipeWith
  rw [List.range'_eq_map_range, List.filter_map, List.map_map]
  generalize List.range (mx - una) = offsets
  induction offsets with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.filter_cons, List.countP_cons, Function.comp_apply]
    by_cases taken : sacked b (una + i) = true <;> by_cases gone : lost (una + i) = true <;>
      simp_all [octetPipeWith, Nat.add_comm]

/-- The native loss edge gives an exact pipe readback for any drop boundary. -/
theorem pipe_kept (rows : Slice assemble.Run) (len : Usize) (mss dropped una mx edge rxt p : U64)
    (h : assemble.pipe rows len una mx edge rxt = ok p)
    (hap : Apart board⟦rows, len⟧)
    (hin : ∀ r ∈ board⟦rows, len⟧, una.val ≤ r.1 ∧ r.2 ≤ mx.val)
    (hedge : ∀ s, sacked board⟦rows, len⟧ s = false →
      (s < edge.val ↔ isLostKept board⟦rows, len⟧ dropped.val mss.val s = true)) :
    PipeOkKept board⟦rows, len⟧ dropped.val mss.val una.val mx.val rxt.val p.val :=
  pipe_ok hap hin hedge
    (pipe_val rows len _ (board_length_le rows len) (board_get rows len) una mx edge rxt p h)

/-! ## The first hole and `NextSeg` rule (1) -/

theorem first_hole_loop_spec (rows : Slice assemble.Run) (len : Usize)
    (b : Board) (hlen : b.length ≤ len.val)
    (hget : ∀ i, i < len.val → ∀ hi : i < rows.val.length,
      ∃ h : i < b.length, b[i] = ((rows.val[i]).start.val, (rows.val[i]).end.val))
    (hap : Apart b) (frm : Nat) (mx : U64) (p : U64 × Usize) (out : U64 × U64)
    (hrun : TcpEffect.FirstHoleLoopRun rows len mx p out) :
    frm ≤ p.1.val → p.1.val < mx.val →
    (∀ s, frm ≤ s → s < p.1.val → sacked b s = true) →
    (∀ j (hj : j < b.length), j < p.2.val → b[j].2 ≤ p.1.val) →
    frm ≤ out.1.val ∧ (∀ s, frm ≤ s → s < out.1.val → sacked b s = true) ∧
    ((out.1.val < out.2.val ∧ out.2.val ≤ mx.val ∧
        ∀ s, out.1.val ≤ s → s < out.2.val → sacked b s = false) ∨
      (out.1.val = mx.val ∧ out.2.val = mx.val)) := by
  induction hrun with
  | done stop =>
    intro hfc hcm hsk hprev
    match stop with
    | .past (cur := cur) (i := i) (atEnd := hge) =>
      dsimp only at hfc hcm hsk hprev
      have hgev : ¬ (i.val < len.val) := hge
      exact ⟨hfc, hsk, Or.inl ⟨hcm, Nat.le_refl _, fun s h1 _ =>
        unsacked_of hap _ _ s hprev h1 (fun hi => absurd hi (by omega))⟩⟩
    | .gap (i := i) (cur := cur) (hi := i1) (run := run)
        (below := hlt) (read := hrun) (reaches := _) (ahead := hsc) (clamped := hi1) =>
      dsimp only at hfc hcm hsk hprev ⊢
      have hltv : i.val < len.val := hlt
      obtain ⟨hir, hrv⟩ := slice_index_ok rows i run hrun
      obtain ⟨hib, hbv⟩ := hget i.val hltv hir
      have hb1 : (b[i.val]).1 = run.start.val := by simp [hbv, hrv]
      have hscv : cur.val < run.start.val := hsc
      have hi1v := TcpEffect.min64_val hi1
      refine ⟨hfc, hsk, Or.inl ⟨by omega, by omega, fun s h1 h2 => ?_⟩⟩
      exact unsacked_of hap _ _ s hprev h1 (fun hi => by rw [hb1]; omega)
    | .covered (i := i) (cur := cur) (run := run)
        (below := hlt) (read := hrun) (reaches := _) (covers := hsc) (atMax := hem) =>
      dsimp only at hfc hcm hsk hprev ⊢
      have hltv : i.val < len.val := hlt
      obtain ⟨hir, hrv⟩ := slice_index_ok rows i run hrun
      obtain ⟨hib, hbv⟩ := hget i.val hltv hir
      have hb1 : (b[i.val]).1 = run.start.val := by simp [hbv, hrv]
      have hb2 : (b[i.val]).2 = run.end.val := by simp [hbv, hrv]
      have hscv : run.start.val ≤ cur.val := by
        have : ¬ (cur.val < run.start.val) := hsc
        omega
      have hemv : mx.val ≤ run.end.val := hem
      refine ⟨by omega, ?_, Or.inr ⟨rfl, rfl⟩⟩
      intro s h1 h2
      by_cases hsc' : s < cur.val
      · exact hsk s h1 hsc'
      · exact sacked_true_of i.val hib (by rw [hb1]; omega) (by rw [hb2]; omega)
  | step next _ ih =>
    intro hfc hcm hsk hprev
    match next with
    | .skip (i := i) (i1 := i1) (cur := cur) (run := run)
        (below := hlt) (read := hrun) (behind := hle) (inc := hi1) =>
      dsimp only at hfc hcm hsk hprev ih
      have hltv : i.val < len.val := hlt
      obtain ⟨hir, hrv⟩ := slice_index_ok rows i run hrun
      obtain ⟨hib, hbv⟩ := hget i.val hltv hir
      have hb2 : (b[i.val]).2 = run.end.val := by simp [hbv, hrv]
      have hlev : run.end.val ≤ cur.val := hle
      have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
      refine ih hfc hcm hsk ?_
      intro j hj hji
      by_cases hjlt : j < i.val
      · exact hprev j hj hjlt
      · have hje : j = i.val := by omega
        subst hje
        rw [hb2]; exact hlev
    | .advance (i := i) (i1 := i1) (cur := cur) (run := run)
        (below := hlt) (read := hrun) (reaches := hgt) (covers := hsc)
        (underMax := hem) (inc := hi1) =>
      dsimp only at hfc hcm hsk hprev ih
      have hltv : i.val < len.val := hlt
      obtain ⟨hir, hrv⟩ := slice_index_ok rows i run hrun
      obtain ⟨hib, hbv⟩ := hget i.val hltv hir
      have hb1 : (b[i.val]).1 = run.start.val := by simp [hbv, hrv]
      have hb2 : (b[i.val]).2 = run.end.val := by simp [hbv, hrv]
      have hgtv : cur.val < run.end.val := by
        have : ¬ (run.end.val ≤ cur.val) := hgt
        omega
      have hscv : run.start.val ≤ cur.val := by
        have : ¬ (cur.val < run.start.val) := hsc
        omega
      have hemv : run.end.val < mx.val := by
        have : ¬ (mx.val ≤ run.end.val) := hem
        omega
      have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
      refine ih (by omega) hemv ?_ ?_
      · intro s h1 h2
        by_cases hsc' : s < cur.val
        · exact hsk s h1 hsc'
        · exact sacked_true_of i.val hib (by rw [hb1]; omega) (by rw [hb2]; omega)
      · intro j hj hji
        by_cases hjlt : j < i.val
        · have := hprev j hj hjlt
          omega
        · have hje : j = i.val := by omega
          subst hje
          rw [hb2]


private theorem foldl_max_ge (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    have h := ih (max init a)
    refine ⟨by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]; omega
    · exact h.2 x hx

private theorem le_highest {b : Board} {r : Nat × Nat} (hr : r ∈ b) : r.2 ≤ highestSacked b := by
  unfold highestSacked
  exact (foldl_max_ge _ 0).2 r.2 (List.mem_map.2 ⟨r, hr, rfl⟩)

/-- A lost octet has a SACKed octet more than one above it. -/
private theorem lost_above {b : Board} {smss s : Nat} (h : isLost b smss s = true) :
    ∃ r ∈ b, s + 1 < r.2 := by
  unfold isLost dupThresh at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨-, h⟩
  · unfold runsAbove at h
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos
      (l := b.filter fun r => decide (max r.1 (s + 1) < r.2)) (by omega)
    have hm := List.mem_filter.1 hr
    have hlt : max r.1 (s + 1) < r.2 := of_decide_eq_true hm.2
    exact ⟨r, hm.1, by omega⟩
  · unfold octetsAbove at h
    obtain ⟨r, hr, hpos⟩ := sum_pos_exists b (fun r => r.2 - max r.1 (s + 1)) (by omega)
    have hpos' : 0 < r.2 - max r.1 (s + 1) := hpos
    exact ⟨r, hr, by omega⟩

/-- A hole that starts at a lost octet ends at or before the start of a
SACKed run: the octets SACKed above the lost octet lie past the hole. -/
theorem lost_hole_end {b : Board} (hap : Apart b) {smss hs he : Nat}
    (hl : isLost b smss hs = true)
    (hun : ∀ s, hs ≤ s → s < he → sacked b s = false) (hlt : hs < he) :
    ∃ r ∈ b, he ≤ r.1 ∧ r.1 < r.2 := by
  obtain ⟨r, hr, hgt⟩ := lost_above hl
  have hne := ((apart_iff b).1 hap).1 r hr
  refine ⟨r, hr, ?_, hne⟩
  by_cases h1 : hs ≤ r.1
  · by_cases hc : r.1 < he
    · have := (sacked_false_iff.1 (hun r.1 h1 hc)) r hr
      omega
    · omega
  · have := (sacked_false_iff.1 (hun hs (Nat.le_refl _) hlt)) r hr
    omega

@[expose] def rule1With (b : Board) (lost : Nat → Bool) (una mx rxt s : Nat) : Prop :=
  una ≤ s ∧ s < mx ∧ sacked b s = false ∧
  rxt ≤ s ∧ s + 1 < highestSacked b ∧ lost s = true

/-- The first retransmission rule using the stored board's filtered loss
criterion. -/
@[expose] def Rule1Kept (b : Board) (dropped smss una mx rxt s : Nat) : Prop :=
  rule1With b (isLostKept b dropped smss) una mx rxt s

theorem rule1Kept_iff {b : Board} {dropped smss una mx rxt s : Nat} :
    Rule1Kept b dropped smss una mx rxt s ↔
      una ≤ s ∧ s < mx ∧ sacked b s = false ∧
      rxt ≤ s ∧ s + 1 < highestSacked b ∧ isLostKept b dropped smss s = true :=
  Iff.rfl

theorem rule1Kept_zero (b : Board) (smss una mx rxt s : Nat) :
    Rule1Kept b 0 smss una mx rxt s = Rule1 b smss una mx rxt s := by
  simp [Rule1Kept, rule1With, Rule1, isLostKept_zero]

theorem next_lost_pure {b : Board} {lost : Nat → Bool} {smss una mx rxt frm edge hs he : Nat}
    (hfrm : frm = max una rxt)
    (hin : ∀ r ∈ b, r.2 ≤ mx)
    (hedge : ∀ s, sacked b s = false → (s < edge ↔ lost s = true))
    (sound : ∀ s, lost s = true → isLost b smss s = true)
    (hfh : (edge ≤ frm ∧ hs = frm ∧ he = frm) ∨
      (frm < edge ∧ frm ≤ hs ∧ (∀ s, frm ≤ s → s < hs → sacked b s = true) ∧
        ((hs < he ∧ he ≤ edge ∧ ∀ s, hs ≤ s → s < he → sacked b s = false) ∨
          (hs = edge ∧ he = edge)))) :
    (hs < he →
      rule1With b lost una mx rxt hs ∧ (∀ s, s < hs → ¬ rule1With b lost una mx rxt s) ∧
      (∀ s, hs ≤ s → s < he → sacked b s = false)) ∧
    (¬ hs < he → ∀ s, ¬ rule1With b lost una mx rxt s) := by
  have key : ∀ s, rule1With b lost una mx rxt s → frm ≤ s ∧ s < edge ∧ sacked b s = false := by
    intro s hr
    unfold rule1With at hr
    obtain ⟨h1, _, h3, h4, _, h6⟩ := hr
    exact ⟨by omega, (hedge s h3).2 h6, h3⟩
  rcases hfh with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨fun hlt => absurd hlt (by omega), fun _ s hr => ?_⟩
    have := key s hr
    omega
  · rcases h4 with ⟨h5, h6, h7⟩ | ⟨h5, h6⟩
    · refine ⟨fun _ => ⟨?_, ?_, h7⟩, fun hn => absurd h5 hn⟩
      · have hun := h7 hs (Nat.le_refl _) h5
        have hl := (hedge hs hun).1 (by omega)
        obtain ⟨r, hr, hgt⟩ := lost_above (sound hs hl)
        have hrm := hin r hr
        have hrh := le_highest hr
        unfold rule1With
        exact ⟨by omega, by omega, hun, by omega, by omega, hl⟩
      · intro s hlt hr
        have hk := key s hr
        have hsk := h3 s hk.1 hlt
        rw [hk.2.2] at hsk
        exact absurd hsk (by decide)
    · refine ⟨fun hlt => absurd hlt (by omega), fun _ s hr => ?_⟩
      have hk := key s hr
      have hsk := h3 s hk.1 (by omega)
      rw [hk.2.2] at hsk
      exact absurd hsk (by decide)


end TcpLayerScoreboard
