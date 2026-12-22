module

public import FictionetLayerTcp
public import TcpProtoSpec.SackRecovery
public import Pool
import all Aeneas.Std.Scalar.SaturatingOps
public import TcpLayer.Effect.Seq.Min64
public import TcpLayer.Effect.Seq.Max64
public import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Effect.Assemble.HolePipe
import TcpLayer.Effect.Assemble.LostEdge
import TcpLayer.Effect.Assemble.Pipe
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsLostEdge
import TcpLayer.Effect.Assemble.RunsPipe
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Seq.Sub0
import all FictionetLayerTcp.Groups.seq_sub0

/-! # The run table as the SACK scoreboard, against RFC 6675

The slice-level functions of `layers/tcp/src/assemble.rs` that the sender's
loss recovery reads, each against `TcpProtoSpec.SackRecovery` (`rfc/tcp`).
The board of a table is its first `len` rows, each `(start, end)`; it is
written `board⟦rows, len⟧`, a notation, so every statement is over the
spec's `Board` and the translated functions only.

* `lost_edge_kept`: the edge matches the filtered run count and full byte
  count on each unsacked octet. `lost_edge_implies_lostKept` reads the
  filtered loss criterion below the edge on every octet (the runs it counts
  start at or past the drop boundary); `lost_edge_implies_loss` reads
  sufficient RFC 6675 loss evidence from it for every drop boundary.
* `lost_edge_rfc`: with a zero drop boundary the edge is exact for RFC 6675
  section 4 `IsLost` on every unsacked octet.
* `pipe_rfc`: given an edge exact for `IsLost`, `assemble.pipe` answers
  RFC 6675 section 4 `SetPipe` (`PipeOk`, an equality with the octet-level sum).
* `first_hole_rfc`: `assemble.first_hole` answers the first octet at or
  after `from` and below `max` that is not SACKed, with an end up to which
  no octet is SACKed; or `(max, max)` when every octet there is SACKed.
* `next_lost_rfc`: `assemble.first_hole`, asked from `max una rxt` up to
  the edge, answers RFC 6675 section 4 `NextSeg` rule (1): the smallest
  octet that meets `Rule1`, in a hole, or an empty interval when no octet
  meets it.
* `runs_lost_edge_eq`, `runs_pipe_eq`, `runs_first_hole_eq`: the methods
  of `Runs<E>` are the slice-level functions on the storage's rows, for
  storage that keeps `PoolProofs.Lawful`.

The `Witnesses` section runs each function on the example scoreboard of
`TcpProtoSpec.SackRecovery.exBoard` and checks every hypothesis there. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

public section

namespace fictionet_layer_tcp.conn.Conn

variable {B E : Type}

/- These projections name the fields shared by the row-level readback proofs. -/
abbrev state (c : Conn B E) := c.incarnation.state
abbrev ack_owed (c : Conn B E) := c.incarnation.ack_owed
abbrev idle (c : Conn B E) := c.incarnation.idle
abbrev resend (c : Conn B E) := c.incarnation.resend
abbrev keep_alive_owed (c : Conn B E) := c.incarnation.keep_alive_owed
abbrev ts_recent (c : Conn B E) := c.incarnation.ts_recent
abbrev cold_mask (c : Conn B E) := c.incarnation.cold_mask
abbrev has_rx_ack_window (c : Conn B E) := c.incarnation.has_rx_ack_window
abbrev last_rx_ack_window (c : Conn B E) := c.incarnation.last_rx_ack_window
abbrev last_ack_sent (c : Conn B E) := c.incarnation.last_ack_sent
abbrev last_send (c : Conn B E) := c.incarnation.last_send
abbrev ends (c : Conn B E) := c.incarnation.ends
abbrev tx_base_sum (c : Conn B E) := c.incarnation.tx_base_sum
abbrev tx_max_len (c : Conn B E) := c.incarnation.tx_max_len
abbrev agreed (c : Conn B E) := c.incarnation.agreed
abbrev timers (c : Conn B E) := c.incarnation.timers
abbrev send (c : Conn B E) := c.incarnation.send
abbrev recv (c : Conn B E) := c.incarnation.recv
abbrev congestion (c : Conn B E) := c.incarnation.congestion
abbrev rtt (c : Conn B E) := c.incarnation.rtt
abbrev rtt_config (c : Conn B E) := c.incarnation.rtt_config
abbrev opened (c : Conn B E) := c.incarnation.opened
abbrev isn (c : Conn B E) := c.incarnation.isn
abbrev probes_unanswered (c : Conn B E) := c.incarnation.probes_unanswered
abbrev probe_answered (c : Conn B E) := c.incarnation.probe_answered
abbrev last_heard (c : Conn B E) := c.incarnation.last_heard
abbrev keep_alive_from (c : Conn B E) := c.incarnation.keep_alive_from
abbrev last_keep_alive (c : Conn B E) := c.incarnation.last_keep_alive
abbrev outstanding_since (c : Conn B E) := c.incarnation.outstanding_since
abbrev keep_alive_at (c : Conn B E) := c.incarnation.keep_alive_at
abbrev user_timeout_at (c : Conn B E) := c.incarnation.user_timeout_at
abbrev soft_error (c : Conn B E) := c.incarnation.soft_error
abbrev retrans (c : Conn B E) := c.incarnation.retrans
abbrev karn (c : Conn B E) := c.incarnation.karn
abbrev challenge (c : Conn B E) := c.incarnation.challenge
abbrev ecn (c : Conn B E) := c.incarnation.ecn
abbrev recv_cold (c : Conn B E) := c.incarnation.recv_cold
abbrev cc (c : Conn B E) := c.incarnation.cc
abbrev tw_at_far (c : Conn B E) := c.incarnation.tw_at_far

abbrev nagle (c : Conn B E) := c.settings.nagle
abbrev user_timeout_ms (c : Conn B E) := c.settings.user_timeout_ms
abbrev keep_alive_ms (c : Conn B E) := c.settings.keep_alive_ms
abbrev tos (c : Conn B E) := c.settings.tos
abbrev hop_limit (c : Conn B E) := c.settings.hop_limit
abbrev ack_delay_ms (c : Conn B E) := c.settings.ack_delay_ms

end fictionet_layer_tcp.conn.Conn

namespace TcpLayerScoreboard

/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

/-! ## Results, scalars and slices -/

private theorem ok_ne_vis {α : Type} (y : α) (e) (k) :
    (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem ok_ne_div {α : Type} (y : α) :
    (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem ok_inj {α : Type} {x y : α}
    (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = Result.ok y) :
    ∃ x, m = Result.ok x ∧ f x = Result.ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok y := h
    rw [bind_vis] at h'
    exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok y := h
    rw [bind_div] at h'
    exact absurd h'.symm (ok_ne_div _)

theorem add_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem sub_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

theorem mul_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x * y = ok z) :
    z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  have hm : x * y = UScalar.mul x y := rfl
  rw [← hm, h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem sub0_val {a b c : U64} (h : seq.sub0 a b = ok c) :
    c.val = a.val - b.val :=
  TcpEffect.sub0_val h

theorem slice_index_ok {α : Type} (s : Slice α) (i : Usize) (v : α)
    (h : Slice.index_usize s i = ok v) :
    ∃ hi : i.val < s.val.length, v = s.val[i.val] := by
  unfold Slice.index_usize at h
  change (match s.val[i.val]? with
    | none => fail Error.arrayOutOfBounds
    | some x => ok x) = ok v at h
  by_cases hi : i.val < s.val.length
  · rw [List.getElem?_eq_getElem hi] at h
    exact ⟨hi, (ok_inj h).symm⟩
  · rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h fail_not_ok

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem sat_val (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val :=
  sub0_val (a := a) (b := b) rfl

theorem usize_lt (i : Usize) : i.val < 2 ^ 64 := by
  have h := i.hBounds
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    apply Nat.pow_le_pow_right (by norm_num)
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e
    · rw [e]; norm_num
    · rw [e]
  exact lt_of_lt_of_le h this

theorem cast_usize_u64 (x : Usize) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (usize_lt x)

/-! Scalar operations on values that are known: each answers the value
whose number is the result. The witnesses run the translated functions
with them. -/

theorem add_lit {ty : UScalarTy} {x y z : UScalar ty} (h : x.val + y.val = z.val) :
    x + y = ok z := by
  obtain ⟨w, run, wv⟩ := ok_of_spec (UScalar.add_spec (x := x) (y := y) (by
    have hz := z.hBounds
    simp only [UScalar.max]
    omega))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by omega))

theorem sub_lit {ty : UScalarTy} {x y z : UScalar ty} (h : x.val = z.val + y.val) :
    x - y = ok z := by
  obtain ⟨w, run, wv⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) (by omega))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by omega))

theorem mul_lit {ty : UScalarTy} {x y z : UScalar ty} (h : x.val * y.val = z.val) :
    x * y = ok z := by
  obtain ⟨w, run, wv⟩ := ok_of_spec (UScalar.mul_spec (x := x) (y := y) (by
    have hz := z.hBounds
    rw [h]
    simp only [UScalar.max]
    omega))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [wv, h]))

theorem sat_lit {x y z : U64} (h : x.val - y.val = z.val) :
    core.num.U64.saturating_sub x y = z :=
  UScalar.eq_of_val_eq (by rw [sat_val, h])

theorem cast_lit {x : Usize} {z : U64} (h : x.val = z.val) :
    (UScalar.cast UScalarTy.U64 x : U64) = z :=
  UScalar.eq_of_val_eq (by rw [cast_usize_u64, h])

theorem idx_lit {α : Type} (s : Slice α) (i : Usize) (x : α) (h : s.val[i.val]? = some x) :
    s.index_usize i = ok x := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

/-! ## The board of a table -/

theorem board_length_le (rows : Slice assemble.Run) (len : Usize) :
    (board⟦rows, len⟧).length ≤ len.val := by
  simp only [List.length_map, List.length_take]
  omega

theorem board_get (rows : Slice assemble.Run) (len : Usize) (i : Nat)
    (hl : i < len.val) (hi : i < rows.val.length) :
    ∃ h : i < (board⟦rows, len⟧).length,
      (board⟦rows, len⟧)[i] = ((rows.val[i]).start.val, (rows.val[i]).end.val) := by
  refine ⟨by simp only [List.length_map, List.length_take]; omega, ?_⟩
  simp only [List.getElem_map, List.getElem_take]

/-! ## The scoreboard of the spec, by index -/

theorem apart_iff (b : Board) :
    Apart b ↔ (∀ r ∈ b, r.1 < r.2) ∧ b.Pairwise (fun r q => r.2 < q.1) := by
  induction b with
  | nil => simp [Apart]
  | cons r rest ih =>
    cases rest with
    | nil => simp [Apart]
    | cons q rest' =>
      simp only [Apart]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, hne, hpw⟩
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]; exact h1
          · exact hne x hx
        · refine List.pairwise_cons.2 ⟨?_, hpw⟩
          intro x hx
          rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]; exact h2
          · have h3 := (List.pairwise_cons.1 hpw).1 x hx
            have h4 := hne q List.mem_cons_self
            omega
      · rintro ⟨hne, hpw⟩
        have hp := List.pairwise_cons.1 hpw
        exact ⟨hne r List.mem_cons_self, hp.1 q List.mem_cons_self,
          fun x hx => hne x (List.mem_cons_of_mem _ hx), hp.2⟩

private theorem apart_ne {b : Board} (h : Apart b) (i : Nat) (hi : i < b.length) :
    b[i].1 < b[i].2 :=
  ((apart_iff b).1 h).1 _ (List.getElem_mem hi)

private theorem apart_lt {b : Board} (h : Apart b) (i j : Nat) (hij : i < j)
    (hj : j < b.length) : (b[i]'(by omega)).2 < b[j].1 :=
  List.pairwise_iff_getElem.1 ((apart_iff b).1 h).2 i j (by omega) hj hij

theorem sacked_true_of {b : Board} {s : Nat} (j : Nat) (hj : j < b.length)
    (h1 : b[j].1 ≤ s) (h2 : s < b[j].2) : sacked b s = true := by
  unfold sacked
  rw [List.any_eq_true]
  exact ⟨b[j], List.getElem_mem hj, by simp [h1, h2]⟩

theorem sacked_false_iff {b : Board} {s : Nat} :
    sacked b s = false ↔ ∀ r ∈ b, s < r.1 ∨ r.2 ≤ s := by
  unfold sacked
  rw [List.any_eq_false]
  constructor
  · intro h r hr
    have h1 := h r hr
    by_cases h2 : s < r.1
    · exact Or.inl h2
    · by_cases h3 : r.2 ≤ s
      · exact Or.inr h3
      · exact absurd (by simp; omega) h1
  · intro h r hr
    have h1 := h r hr
    simp
    omega

/-- An octet at or after `c` is not SACKed when the runs before `i` end at
or before `c` and the run at `i`, if there is one, starts after the octet. -/
theorem unsacked_of {b : Board} (hap : Apart b) (i c s : Nat)
    (hprev : ∀ j (hj : j < b.length), j < i → b[j].2 ≤ c)
    (hc : c ≤ s)
    (hnext : ∀ hi : i < b.length, s < b[i].1) : sacked b s = false := by
  rw [sacked_false_iff]
  intro r hr
  obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem hr
  rw [← hjr]
  by_cases hji : j < i
  · right
    have := hprev j hj hji
    omega
  · left
    have hib : i < b.length := by omega
    have h1 := hnext hib
    by_cases hje : j = i
    · subst hje; exact h1
    · have h2 := apart_lt hap i j (by omega) hj
      have h3 := apart_ne hap i hib
      omega

/-! ## `IsLost` and the loss edge -/

/-- The octets the runs of a board hold. -/
private def bytes (l : Board) : Nat := (l.map fun r => r.2 - r.1).sum

/-- Run counting uses only ranges starting at or above the end of the
highest dropped range. The byte threshold uses every stored range. -/
def isLostKept (b : Board) (dropped smss s : Nat) : Bool :=
  decide (dupThresh ≤ runsAbove (b.filter (fun r => dropped ≤ r.1)) s) ||
    (decide (0 < smss) && decide ((dupThresh - 1) * smss < octetsAbove b s))

@[reducible] private def crit (dropped smss : Nat) (l : Board) : Prop :=
  3 ≤ (l.filter (fun r => dropped ≤ r.1)).length ∨ (0 < smss ∧ 2 * smss < bytes l)

theorem isLostKept_zero (b : Board) (smss s : Nat) :
    isLostKept b 0 smss s = isLost b smss s := by
  simp [isLostKept, isLost]

/-- Filtering the run count preserves sufficient loss evidence in the
unfiltered board. -/
theorem isLostKept_sound {b : Board} {dropped smss s : Nat}
    (h : isLostKept b dropped smss s = true) : isLost b smss s = true := by
  simp only [isLostKept, isLost, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine h.imp_left fun enough => enough.trans ?_
  unfold runsAbove
  have same :
      (b.filter (fun r => dropped ≤ r.1)).filter (fun r => max r.1 (s + 1) < r.2) =
        (b.filter (fun r => max r.1 (s + 1) < r.2)).filter (fun r => dropped ≤ r.1) := by
    simp only [List.filter_filter, Bool.and_comm]
  rw [same]
  exact List.length_filter_le _ _

private theorem bytes_cons (x : Nat × Nat) (l : Board) :
    bytes (x :: l) = (x.2 - x.1) + bytes l := rfl

private theorem bytes_drop_le (l : Board) (n : Nat) : bytes (l.drop n) ≤ bytes l := by
  induction l generalizing n with
  | nil => simp [bytes]
  | cons a t ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.drop_succ_cons, bytes_cons]
      have := ih n
      omega

private theorem crit_mono {dropped smss : Nat} {l : Board} {k k' : Nat} (hk : k ≤ k')
    (h : crit dropped smss (l.drop k')) : crit dropped smss (l.drop k) := by
  have hd : l.drop k' = (l.drop k).drop (k' - k) := by
    rw [List.drop_drop]
    congr 1
    omega
  rcases h with h | h
  · apply Or.inl
    rw [hd] at h
    have split := congrArg (fun b : Board => (b.filter (fun r => dropped ≤ r.1)).length)
      (List.take_append_drop (k' - k) (l.drop k))
    simp only [List.filter_append, List.length_append] at split
    omega
  · exact Or.inr (by
      rw [hd] at h
      have := bytes_drop_le (l.drop k) (k' - k)
      omega)

private theorem sum_map_zero {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sum_pos_exists {α : Type} (l : List α) (f : α → Nat) (h : 0 < (l.map f).sum) :
    ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : 0 < f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hpos⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hpos⟩

/-- A board whose ranges are apart splits at an octet that is not SACKed:
the runs before it, and the runs after it. -/
private theorem split_at (b : Board) (s : Nat) :
    (∀ r ∈ b, r.1 < r.2) → b.Pairwise (fun r q => r.2 < q.1) →
    (∀ r ∈ b, s < r.1 ∨ r.2 ≤ s) →
    ∃ pre suf, b = pre ++ suf ∧ (∀ r ∈ pre, r.2 ≤ s) ∧ (∀ r ∈ suf, s < r.1) := by
  induction b with
  | nil => intro _ _ _; exact ⟨[], [], rfl, by simp, by simp⟩
  | cons r rest ih =>
    intro hne hpw hun
    have hp := List.pairwise_cons.1 hpw
    by_cases hr : s < r.1
    · refine ⟨[], r :: rest, rfl, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact hr
      · have h1 := hp.1 x hx
        have h2 := hne r List.mem_cons_self
        omega
    · obtain ⟨pre, suf, hb, hpre, hsuf⟩ :=
        ih (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hp.2
          (fun x hx => hun x (List.mem_cons_of_mem _ hx))
      refine ⟨r :: pre, suf, by simp [hb], ?_, hsuf⟩
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        have := hun r List.mem_cons_self
        omega
      · exact hpre x hx

/-- Above an octet between `pre` and `suf`, the runs and the octets the
spec counts are those of `suf`. -/
private theorem above_split (pre suf : Board) (s : Nat)
    (hp : ∀ r ∈ pre, r.2 ≤ s) (hsf : ∀ r ∈ suf, s < r.1 ∧ r.1 < r.2) :
    runsAbove (pre ++ suf) s = suf.length ∧ octetsAbove (pre ++ suf) s = bytes suf := by
  have h1 : pre.filter (fun r => decide (max r.1 (s + 1) < r.2)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    have := hp r hr
    simp only [decide_eq_true_eq]
    omega
  have h2 : suf.filter (fun r => decide (max r.1 (s + 1) < r.2)) = suf := by
    rw [List.filter_eq_self]
    intro r hr
    have := hsf r hr
    simp only [decide_eq_true_eq]
    omega
  have h3 : (pre.map fun r => r.2 - max r.1 (s + 1)).sum = 0 := by
    apply sum_map_zero
    intro r hr
    have := hp r hr
    omega
  have h4 : suf.map (fun r => r.2 - max r.1 (s + 1)) = suf.map (fun r => r.2 - r.1) := by
    apply List.map_congr_left
    intro r hr
    have := hsf r hr
    omega
  unfold runsAbove octetsAbove bytes
  rw [List.filter_append, List.length_append, List.map_append, List.sum_append_nat, h1, h2, h3,
    h4]
  exact ⟨by simp, by simp⟩

/-- What the scan of `assemble.lost_edge` answers is the filtered loss criterion on
octets that are not SACKed. -/
private theorem lost_iff {b : Board} (hap : Apart b) {dropped smss s e : Nat}
    (hs : sacked b s = false)
    (hloop : (∃ k, ∃ hk : k < b.length, e = b[k].1 ∧ crit dropped smss (b.drop k) ∧
        ¬ crit dropped smss (b.drop (k + 1))) ∨ (e = 0 ∧ ¬ crit dropped smss b)) :
    (s < e ↔ isLostKept b dropped smss s = true) := by
  have hne := ((apart_iff b).1 hap).1
  obtain ⟨pre, suf, hb, hp, hsf⟩ :=
    split_at b s hne ((apart_iff b).1 hap).2 (sacked_false_iff.1 hs)
  subst hb
  have hsf' : ∀ r ∈ suf, s < r.1 ∧ r.1 < r.2 :=
    fun r hr => ⟨hsf r hr, hne r (List.mem_append_right _ hr)⟩
  have habove := above_split pre suf s hp hsf'
  have keptAbove :
      runsAbove ((pre ++ suf).filter (fun r => dropped ≤ r.1)) s =
        (suf.filter (fun r => dropped ≤ r.1)).length := by
    rw [List.filter_append]
    exact (above_split _ _ s
      (fun r hr => hp r (List.mem_filter.1 hr).1)
      (fun r hr => hsf' r (List.mem_filter.1 hr).1)).1
  have hd : (pre ++ suf).drop pre.length = suf := List.drop_left
  have hlost : isLostKept (pre ++ suf) dropped smss s = true ↔ crit dropped smss ((pre ++ suf).drop pre.length) := by
    rw [hd]
    unfold isLostKept dupThresh
    rw [keptAbove, habove.2]
    simp
  have hidx : ∀ k (hk : k < (pre ++ suf).length), s < (pre ++ suf)[k].1 ↔ pre.length ≤ k := by
    intro k hk
    by_cases hkp : k < pre.length
    · have h1 : (pre ++ suf)[k] = pre[k] := List.getElem_append_left hkp
      have h2 := hp _ (List.getElem_mem hkp)
      have h3 := hne _ (List.getElem_mem hk)
      rw [h1] at h3 ⊢
      constructor
      · intro h4; omega
      · intro h4; omega
    · have hks : k - pre.length < suf.length := by
        rw [List.length_append] at hk; omega
      have h1 : (pre ++ suf)[k] = suf[k - pre.length] :=
        List.getElem_append_right (by omega)
      have h2 := (hsf _ (List.getElem_mem hks))
      rw [h1]
      constructor
      · intro _; omega
      · intro _; exact h2
  rw [hlost]
  rcases hloop with ⟨k, hk, he, hc, hnc⟩ | ⟨he, hnc⟩
  · rw [he, hidx k hk]
    constructor
    · intro hle; exact crit_mono hle hc
    · intro hc'
      by_contra hlt
      exact hnc (crit_mono (show k + 1 ≤ pre.length by omega) hc')
  · rw [he]
    constructor
    · intro h0; omega
    · intro hc'
      have := crit_mono (Nat.zero_le _) hc'
      rw [List.drop_zero] at this
      exact absurd this hnc

private theorem lost_edge_count_val {dropped ar ar1 : U64} {run : assemble.Run}
    {b : Board} {i1 : Nat} (hib : i1 < b.length)
    (hb1 : (b[i1]).1 = run.start.val)
    (har : ar.val = ((b.drop (i1 + 1)).filter (fun r => dropped.val ≤ r.1)).length)
    (hcount : TcpEffect.LostEdgeCount dropped ar run ar1) :
    ar1.val = ((b.drop i1).filter (fun r => dropped.val ≤ r.1)).length := by
  rw [List.drop_eq_getElem_cons hib, List.filter_cons, hb1]
  match hcount with
  | .counted (atOrAbove := kept) (inc := hinc) =>
    have keptVal : dropped.val ≤ run.start.val := kept
    simp only [keptVal, decide_true, ↓reduceIte, List.length_cons]
    rw [add_ok ar 1#u64 ar1 hinc, har, show (1#u64 : U64).val = 1 from rfl]
  | .skipped (below := kept) =>
    have keptVal : ¬ dropped.val ≤ run.start.val := kept
    simp only [keptVal, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact har

/-- The scan of `assemble.lost_edge`, from the highest run down. -/
private theorem lost_edge_loop_spec (rows : Slice assemble.Run) (len : Usize)
    (b : Board) (hlen : b.length ≤ len.val)
    (hget : ∀ i, i < len.val → ∀ hi : i < rows.val.length,
      ∃ h : i < b.length, b[i] = ((rows.val[i]).start.val, (rows.val[i]).end.val))
    (mss dropped : U64) (p : U64 × U64 × Usize) (e : U64)
    (hrun : TcpEffect.LostEdgeLoopRun rows mss dropped p e) :
    p.2.2.val ≤ len.val →
    (p.2.2.val < len.val → b.length = len.val) →
    p.1.val = bytes (b.drop p.2.2.val) →
    p.2.1.val = ((b.drop p.2.2.val).filter (fun r => dropped.val ≤ r.1)).length →
    ¬ crit dropped.val mss.val (b.drop p.2.2.val) →
    (∃ k, ∃ hk : k < b.length, e.val = b[k].1 ∧ crit dropped.val mss.val (b.drop k) ∧
        ¬ crit dropped.val mss.val (b.drop (k + 1))) ∨ (e.val = 0 ∧ ¬ crit dropped.val mss.val b) := by
  induction hrun with
  | done stop =>
    intro hi hbl hab har hnc
    match stop with
    | .none (i := i) (atZero := hng) =>
      dsimp only at hi hbl hab har hnc
      have hi0 : i.val = 0 := by
        have : ¬ (0 < i.val) := hng
        omega
      rw [hi0, List.drop_zero] at hnc
      exact Or.inr ⟨rfl, hnc⟩
    | .byRuns (i := i) (i1 := i1) (ab := ab) (ab1 := ab1) (ar := ar) (ar1 := ar1) (run := run)
        (pos := hgt) (dec := hi1) (read := hrun) (width := hi2) (addBytes := hab1)
        (countRuns := hcount) (hitRuns := hge) =>
      dsimp only at hi hbl hab har hnc
      have hpos : 0 < i.val := hgt
      have hi1e : i1.val = i.val - 1 := (sub_ok i 1#usize i1 hi1).2
      have hii : i1.val + 1 = i.val := by omega
      obtain ⟨hir, hrv⟩ := slice_index_ok rows i1 run hrun
      obtain ⟨hib, hbv⟩ := hget i1.val (by omega) hir
      have hb1 : (b[i1.val]).1 = run.start.val := by simp [hbv, hrv]
      have har1v := lost_edge_count_val hib hb1 (by rw [hii]; exact har) hcount
      have hge' : 3 ≤ ar1.val := hge
      refine Or.inl ⟨i1.val, hib, hb1.symm, Or.inl ?_, ?_⟩
      · exact har1v ▸ hge'
      · rw [hii]; exact hnc
    | .byBytes (i := i) (i1 := i1) (ab := ab) (ab1 := ab1) (ar := ar) (ar1 := ar1) (run := run)
        (span := i2) (twoMss := i3) (pos := hgt) (dec := hi1) (read := hrun) (width := hi2)
        (addBytes := hab1) (countRuns := hcount) (underRuns := _) (dblMss := hi3)
        (hitBytes := hgt2) =>
      dsimp only at hi hbl hab har hnc
      have hpos : 0 < i.val := hgt
      have hi1e : i1.val = i.val - 1 := (sub_ok i 1#usize i1 hi1).2
      have hii : i1.val + 1 = i.val := by omega
      obtain ⟨hir, hrv⟩ := slice_index_ok rows i1 run hrun
      obtain ⟨hib, hbv⟩ := hget i1.val (by omega) hir
      have hb1 : (b[i1.val]).1 = run.start.val := by simp [hbv, hrv]
      have hb2 : (b[i1.val]).2 = run.end.val := by simp [hbv, hrv]
      have hi2v := sub_ok run.end run.start i2 hi2
      have hab1v := add_ok ab i2 ab1 hab1
      have hbd : bytes (b.drop i1.val) = (run.end.val - run.start.val) + bytes (b.drop i.val) := by
        rw [List.drop_eq_getElem_cons hib, hii, bytes_cons, hb1, hb2]
      have hi3v : i3.val = 2 * mss.val := mul_ok 2#u64 mss i3 hi3
      have hpos' : 0 < mss.val := hgt2.1
      have hgt2' : i3.val < ab1.val := hgt2.2
      refine Or.inl ⟨i1.val, hib, hb1.symm, Or.inr ⟨hpos', ?_⟩, ?_⟩
      · rw [hbd]; omega
      · rw [hii]; exact hnc
  | step next _ ih =>
    intro hi hbl hab har hnc
    match next with
    | .mk (i := i) (i1 := i1) (ab := ab) (ab1 := ab1) (ar := ar) (ar1 := ar1) (run := run)
        (span := i2) (twoMss := i3) (pos := hgt) (dec := hi1) (read := hrun) (width := hi2)
        (addBytes := hab1) (countRuns := hcount) (underRuns := hlt3) (dblMss := hi3)
        (underBytes := hle2) =>
      dsimp only at hi hbl hab har hnc ih
      have hpos : 0 < i.val := hgt
      have hi1e : i1.val = i.val - 1 := (sub_ok i 1#usize i1 hi1).2
      have hii : i1.val + 1 = i.val := by omega
      obtain ⟨hir, hrv⟩ := slice_index_ok rows i1 run hrun
      obtain ⟨hib, hbv⟩ := hget i1.val (by omega) hir
      have hbl' : b.length = len.val := by
        by_cases hc : i.val < len.val
        · exact hbl hc
        · omega
      have hb1 : (b[i1.val]).1 = run.start.val := by simp [hbv, hrv]
      have hb2 : (b[i1.val]).2 = run.end.val := by simp [hbv, hrv]
      have hi2v := sub_ok run.end run.start i2 hi2
      have hab1v := add_ok ab i2 ab1 hab1
      have har1v := lost_edge_count_val hib hb1 (by rw [hii]; exact har) hcount
      have hbd : bytes (b.drop i1.val) = (run.end.val - run.start.val) + bytes (b.drop i.val) := by
        rw [List.drop_eq_getElem_cons hib, hii, bytes_cons, hb1, hb2]
      have hlt3' : ¬ (3 ≤ ar1.val) := hlt3
      have hi3v : i3.val = 2 * mss.val := mul_ok 2#u64 mss i3 hi3
      refine ih (by omega) (fun _ => hbl') (by rw [hbd]; omega) har1v ?_
      rintro (h3 | ⟨hpos', h2⟩)
      · exact hlt3' (har1v.symm ▸ h3)
      · have hle2' : ¬ (i3.val < ab1.val) := fun hlt => hle2 ⟨hpos', hlt⟩
        rw [hbd] at h2; omega

private theorem lost_edge_scan (rows : Slice assemble.Run) (len : Usize) (mss dropped e : U64)
    (h : assemble.lost_edge rows len mss dropped = ok e) :
    let b := board⟦rows, len⟧
    (∃ k, ∃ hk : k < b.length, e.val = b[k].1 ∧ crit dropped.val mss.val (b.drop k) ∧
      ¬ crit dropped.val mss.val (b.drop (k + 1))) ∨ (e.val = 0 ∧ ¬ crit dropped.val mss.val b) := by
  have hd : (board⟦rows, len⟧).drop len.val = [] :=
    List.drop_of_length_le (board_length_le rows len)
  exact lost_edge_loop_spec rows len _ (board_length_le rows len)
    (board_get rows len) mss dropped (0#u64, 0#u64, len) e
    ((TcpEffect.lost_edge_effect rows len mss dropped e).mp h)
    (Nat.le_refl _) (fun hc => absurd hc (Nat.lt_irrefl _)) (by rw [hd]; rfl) (by rw [hd]; rfl)
    (by
      rw [hd]
      intro hc
      rcases hc with hc | hc <;> simp [bytes] at hc)

/-- An octet below the native edge has enough SACK evidence above it, with
the run count read only over the runs that start at or past the dropped
marker (`isLostKept`): every run the edge counts lies above the octet. -/
theorem lost_edge_implies_lostKept (rows : Slice assemble.Run) (len : Usize) (mss dropped e : U64)
    (h : assemble.lost_edge rows len mss dropped = ok e) (hap : Apart board⟦rows, len⟧)
    {s : Nat} (before : s < e.val) : isLostKept board⟦rows, len⟧ dropped.val mss.val s = true := by
  let b := board⟦rows, len⟧
  change Apart b at hap
  rcases lost_edge_scan rows len mss dropped e h with ⟨k, hk, edge, evidence, -⟩ | ⟨edge, -⟩
  · have above : ∀ r ∈ b.drop k, s < r.1 ∧ r.1 < r.2 := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have limit : k + j < b.length := by
        rw [List.length_drop] at hj
        omega
      rw [List.getElem_drop]
      refine ⟨?_, apart_ne hap (k + j) limit⟩
      change e.val = b[k].1 at edge
      rw [edge] at before
      cases j with
      | zero => exact before
      | succ j =>
        have gap : b[k].2 < b[k + (j + 1)].1 := apart_lt hap k (k + (j + 1)) (by omega) limit
        have width : b[k].1 < b[k].2 := apart_ne hap k hk
        exact before.trans (width.trans gap)
    have bytesSuffix :
        (b.drop k).map (fun r => r.2 - max r.1 (s + 1)) =
          (b.drop k).map (fun r => r.2 - r.1) := by
      apply List.map_congr_left
      intro r hr
      have lower := (above r hr).1
      rw [Nat.max_eq_left (by omega)]
    have keptSuffix :
        ((b.drop k).filter (fun r => decide (dropped.val ≤ r.1))).filter
            (fun r => decide (max r.1 (s + 1) < r.2)) =
          (b.drop k).filter (fun r => decide (dropped.val ≤ r.1)) := by
      apply List.filter_eq_self.mpr
      intro r hr
      have ⟨lower, width⟩ := above r (List.mem_of_mem_filter hr)
      simp only [decide_eq_true_eq]
      omega
    change isLostKept b dropped.val mss.val s = true
    unfold isLostKept runsAbove octetsAbove dupThresh
    conv_lhs => rw [← List.take_append_drop k b]
    simp only [List.filter_append, keptSuffix, List.length_append, List.map_append,
      bytesSuffix, List.sum_append_nat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases evidence with runs | ⟨pos, octets⟩
    · have kept : 3 ≤ ((b.drop k).filter (fun r => dropped.val ≤ r.1)).length := runs
      exact Or.inl (kept.trans (Nat.le_add_left _ _))
    · change 2 * mss.val < ((b.drop k).map fun r => r.2 - r.1).sum at octets
      exact Or.inr ⟨pos, by omega⟩
  · omega

/-- A positive native edge is the start of a run of the board from which the
runs starting at or past the dropped marker number three, or, with a positive
`mss`, the runs hold more than two segments of `mss` octets (the suffix the
scan stopped on). -/
theorem lost_edge_suffix (rows : Slice assemble.Run) (len : Usize) (mss dropped e : U64)
    (h : assemble.lost_edge rows len mss dropped = ok e) (pos : 0 < e.val) :
    ∃ k, ∃ hk : k < (board⟦rows, len⟧).length, e.val = (board⟦rows, len⟧)[k].1 ∧
      (3 ≤ (((board⟦rows, len⟧).drop k).filter (fun r => decide (dropped.val ≤ r.1))).length ∨
        (0 < mss.val ∧
          2 * mss.val < (((board⟦rows, len⟧).drop k).map fun r => r.2 - r.1).sum)) := by
  rcases lost_edge_scan rows len mss dropped e h with ⟨k, hk, edge, evidence, -⟩ | ⟨edge, -⟩
  · exact ⟨k, hk, edge, evidence⟩
  · omega

/-- An octet below the native edge has enough SACK evidence above it
(`lost_edge_implies_lostKept`, the filtered count read on the whole board). -/
theorem lost_edge_implies_loss (rows : Slice assemble.Run) (len : Usize) (mss dropped e : U64)
    (h : assemble.lost_edge rows len mss dropped = ok e) (hap : Apart board⟦rows, len⟧)
    {s : Nat} (before : s < e.val) : isLost board⟦rows, len⟧ mss.val s = true :=
  isLostKept_sound (lost_edge_implies_lostKept rows len mss dropped e h hap before)

/-- On a non-SACKed octet, the native edge agrees exactly with the loss
criterion using the filtered run count and the full byte count. -/
theorem lost_edge_kept (rows : Slice assemble.Run) (len : Usize) (mss dropped e : U64)
    (h : assemble.lost_edge rows len mss dropped = ok e)
    (hap : Apart board⟦rows, len⟧) :
    ∀ s, sacked board⟦rows, len⟧ s = false →
      (s < e.val ↔ isLostKept board⟦rows, len⟧ dropped.val mss.val s = true) := by
  intro s hs
  exact lost_iff hap hs (lost_edge_scan rows len mss dropped e h)


end TcpLayerScoreboard
