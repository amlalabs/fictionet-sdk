import FictionetStack
import Library
import TcpLayer.Effect.Flight.SmallestMss

/-! # `socket_layout`: what a socket set needs, for every configuration

`socket_layout(cfg)` always returns. When it answers `Ok`, each arena's
length is the exact product of the limits, as natural numbers, with no
bound on them. When the limits are ones the layers take and every product
fits a `usize`, it answers `Ok`; when one does not fit, `Overflow`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.SocketLayout

/-- What a checked sum answers: the sum, or `none` past `usize`. -/
def SumIs (a b : Nat) : Option Usize → Prop
  | none => Usize.max < a + b
  | some s => s.val = a + b

/-- What a checked product answers: the product, or `none` past `usize`. -/
def ProdIs (a b : Nat) : Option Usize → Prop
  | none => Usize.max < a * b
  | some s => s.val = a * b

theorem max_val : (core.num.Usize.MAX).val = Usize.max := by
  simp [core.num.Usize.MAX]

theorem add_spec (a b : Usize) :
    ∃ r, sockets.layout.add a b = ok r ∧ SumIs a.val b.val r := by
  unfold sockets.layout.add
  have hm := max_val
  have hb : b.val ≤ (core.num.Usize.MAX).val := by rw [hm]; scalar_tac
  obtain ⟨i, hi, hiv, -⟩ := Library.ok_of_spec (Usize.sub_spec hb)
  rw [hi, bind_ok]
  split
  · next h =>
    refine ⟨none, rfl, ?_⟩
    simp only [SumIs]
    have : i.val < a.val := h
    omega
  · next h =>
    have hle : a.val + b.val ≤ Usize.max := by
      have : a.val ≤ i.val := Nat.le_of_not_lt h
      omega
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Usize.add_spec hle)
    rw [hs, bind_ok]
    exact ⟨some s, rfl, hsv⟩

theorem mul_spec (a b : Usize) :
    ∃ r, sockets.layout.mul a b = ok r ∧ ProdIs a.val b.val r := by
  unfold sockets.layout.mul
  have hm := max_val
  split
  · next hne =>
    have ha : a.val ≠ 0 := by
      intro h0; apply absurd hne; simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      exact UScalar.eq_of_val_eq (by simpa using h0)
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.div_spec core.num.Usize.MAX ha)
    rw [hm] at hiv
    rw [hi, bind_ok]
    split
    · next h =>
      refine ⟨none, rfl, ?_⟩
      simp only [ProdIs]
      have hlt : Usize.max / a.val < b.val := by have : i.val < b.val := h; omega
      have := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero ha)).mp hlt
      rw [Nat.mul_comm] at this
      exact this
    · next h =>
      have hle : a.val * b.val ≤ Usize.max := by
        have hb : b.val ≤ Usize.max / a.val := by
          have : b.val ≤ i.val := Nat.le_of_not_lt h
          omega
        exact (Nat.mul_le_mul_left a.val hb).trans (Nat.mul_div_le Usize.max a.val)
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Usize.mul_spec hle)
      rw [hs, bind_ok]
      exact ⟨some s, rfl, hsv⟩
  · next hz =>
    have ha : a.val = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
      simpa using congrArg UScalar.val (by simpa using hz : a = 0#usize)
    have hle : a.val * b.val ≤ Usize.max := by rw [ha]; simp
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Usize.mul_spec hle)
    rw [hs, bind_ok]
    exact ⟨some s, rfl, hsv⟩

/-- `flight_runs_for(b)` is `b / 17 + 2`: one sent packet's boundary per
smallest segment (16 octets) and two more. -/
theorem flight_runs_for_spec (b : Usize) :
    ∃ f, fictionet_layer_tcp.flight.flight_runs_for b = ok f ∧ f.val = b.val / 17 + 2 := by
  unfold fictionet_layer_tcp.flight.flight_runs_for
  rw [TcpEffect.flight_smallest_mss_eq, bind_ok]
  have hc : (UScalar.cast UScalarTy.Usize 16#u64).val = 16 := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  simp only [lift, bind_ok]
  obtain ⟨i2, h2, h2v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := UScalar.cast UScalarTy.Usize 16#u64) (y := 1#usize) (by scalar_tac))
  rw [h2, bind_ok]
  have hnz : i2.val ≠ 0 := by scalar_tac
  obtain ⟨i3, h3, h3v⟩ := Library.ok_of_spec (Usize.div_spec b hnz)
  rw [h3, bind_ok]
  have hle : i3.val + (2#usize : Usize).val ≤ Usize.max := by
    have : i2.val = 17 := by scalar_tac
    rw [this] at h3v
    have : b.val ≤ Usize.max := by scalar_tac
    simp only [h3v]
    have : b.val / 17 ≤ b.val := Nat.div_le_self _ _
    scalar_tac
  obtain ⟨i4, h4, h4v⟩ := Library.ok_of_spec (Usize.add_spec hle)
  refine ⟨i4, h4, ?_⟩
  have : i2.val = 17 := by scalar_tac
  rw [h4v, h3v, this]
  simp

/-- `tcp_row_runs(cfg)` is a row's early, scoreboard and sent-packet runs
together, or `none` past `usize`. -/
theorem tcp_row_runs_spec (t : fictionet_layer_tcp.memory.Config) :
    ∃ r, sockets.layout.tcp_row_runs t = ok r ∧
      (match r with
        | none => Usize.max < t.early_runs.val + t.runs.val + (t.send_bytes.val / 17 + 2)
        | some s => s.val = t.early_runs.val + t.runs.val + (t.send_bytes.val / 17 + 2)) := by
  unfold sockets.layout.tcp_row_runs
  obtain ⟨o, ho, hos⟩ := add_spec t.early_runs t.runs
  rw [ho, bind_ok]
  cases o with
  | none => exact ⟨none, rfl, by simp only [SumIs] at hos; omega⟩
  | some n =>
    simp only [SumIs] at hos
    obtain ⟨f, hf, hfv⟩ := flight_runs_for_spec t.send_bytes
    dsimp only
    rw [hf, bind_ok]
    obtain ⟨r, hr, hrs⟩ := add_spec n f
    refine ⟨r, hr, ?_⟩
    cases r with
    | none => simp only [SumIs] at hrs; simp only; omega
    | some s => simp only [SumIs] at hrs; simp only; omega

/-- The limits the layers take. -/
def Valid (cfg : sockets.layout.SocketConfig) : Prop :=
  cfg.tcp.resets.val ≠ 0 ∧ cfg.tcp.receive_bytes.val ≤ Usize.max / 2 ∧
    cfg.tcp.send_bytes.val ≤ Usize.max / 2 ∧ cfg.udp.entries.val ≠ 0 ∧
    1452 ≤ cfg.udp.payload_bytes.val

/-- The runs of one TCP row, as natural numbers. -/
def rowRuns (cfg : sockets.layout.SocketConfig) : Nat :=
  cfg.tcp.early_runs.val + cfg.tcp.runs.val + (cfg.tcp.send_bytes.val / 17 + 2)

/-- Every sum and product the layout takes fits a `usize`. -/
def Fits (cfg : sockets.layout.SocketConfig) : Prop :=
  cfg.tcp.receive_bytes.val + cfg.tcp.send_bytes.val ≤ Usize.max ∧
    cfg.tcp.connections.val * (cfg.tcp.receive_bytes.val + cfg.tcp.send_bytes.val) ≤ Usize.max ∧
    cfg.tcp.early_runs.val + cfg.tcp.runs.val ≤ Usize.max ∧ rowRuns cfg ≤ Usize.max ∧
    cfg.tcp.connections.val * rowRuns cfg ≤ Usize.max ∧ 2 * cfg.udp.sockets.val ≤ Usize.max ∧
    2 * cfg.udp.sockets.val * cfg.udp.entries.val ≤ Usize.max ∧
    2 * cfg.udp.sockets.val * cfg.udp.payload_bytes.val ≤ Usize.max

/-- Every arena's length is its exact product. -/
def Exact (cfg : sockets.layout.SocketConfig) (l : sockets.layout.SocketLayout) : Prop :=
  l.tcp_rows = cfg.tcp.connections ∧ l.tcp_entries = cfg.tcp.connections ∧
    l.tcp_bytes.val = cfg.tcp.connections.val * (cfg.tcp.receive_bytes.val + cfg.tcp.send_bytes.val) ∧
    l.tcp_runs.val = cfg.tcp.connections.val * rowRuns cfg ∧ l.tcp_owed = cfg.tcp.resets ∧
    l.udp_rows = cfg.udp.sockets ∧ l.udp_entries = cfg.udp.sockets ∧
    l.udp_meta.val = 2 * cfg.udp.sockets.val * cfg.udp.entries.val ∧
    l.udp_bytes.val = 2 * cfg.udp.sockets.val * cfg.udp.payload_bytes.val

/-- What `socket_layout` answers. -/
def Answer (cfg : sockets.layout.SocketConfig) :
    core.result.Result sockets.layout.SocketLayout sockets.layout.LayoutError → Prop
  | .Ok l => Valid cfg ∧ Fits cfg ∧ Exact cfg l
  | .Err .InvalidConfig => ¬ Valid cfg
  | .Err .Overflow => Valid cfg ∧ ¬ Fits cfg

/-- **`socket_layout` is exact, for every configuration.** It returns; it
refuses exactly the limits the layers refuse; for the others it answers
`Overflow` exactly when a length does not fit a `usize`, and otherwise each
arena's length is its exact product, with no bound on the limits. -/
theorem socket_layout_spec (cfg : sockets.layout.SocketConfig) :
    ∃ r, sockets.layout.socket_layout cfg = ok r ∧ Answer cfg r := by
  have hm := max_val
  unfold sockets.layout.socket_layout
  have h2 : (2#usize : Usize).val ≠ 0 := by simp
  obtain ⟨half, hh, hhv⟩ := Library.ok_of_spec (Usize.div_spec core.num.Usize.MAX h2)
  rw [hm] at hhv
  simp only [fictionet_layer_tcp.memory.MAX_HALF, hh, bind_ok]
  split
  · next hbad =>
    refine ⟨_, rfl, ?_⟩
    simp only [Answer, Valid]
    simp only [Bool.or_eq_true, decide_eq_true_eq, fictionet_layer_udp.MIN_RECEIVE_BUFFER] at hbad
    intro ⟨r0, rx, tx, e0, p0⟩
    rcases hbad with ((((h | h) | h) | h) | h) <;> scalar_tac
  · next hgood =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, fictionet_layer_udp.MIN_RECEIVE_BUFFER] at hgood
    have hv : Valid cfg := by
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hgood
      simp only [Valid] at *
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac
    have h2v : (2#usize : Usize).val = 2 := by simp
    obtain ⟨o, ho, hos⟩ := add_spec cfg.tcp.receive_bytes cfg.tcp.send_bytes
    rw [ho, bind_ok]
    cases o with
    | none =>
      simp only [SumIs] at hos
      exact ⟨_, rfl, hv, fun hf => absurd hf.1 (Nat.not_le.mpr hos)⟩
    | some prb =>
    simp only [SumIs] at hos
    dsimp only
    obtain ⟨o1, ho1, hos1⟩ := mul_spec cfg.tcp.connections prb
    rw [ho1, bind_ok]
    cases o1 with
    | none =>
      simp only [ProdIs] at hos1
      rw [hos] at hos1
      exact ⟨_, rfl, hv, fun hf => absurd hf.2.1 (Nat.not_le.mpr hos1)⟩
    | some tb =>
    simp only [ProdIs] at hos1
    dsimp only
    obtain ⟨o2, ho2, hos2⟩ := tcp_row_runs_spec cfg.tcp
    rw [ho2, bind_ok]
    cases o2 with
    | none =>
      dsimp only at hos2
      exact ⟨_, rfl, hv, fun hf => absurd hf.2.2.2.1 (by simp only [rowRuns]; exact Nat.not_le.mpr hos2)⟩
    | some rr =>
    dsimp only at hos2
    dsimp only
    obtain ⟨o3, ho3, hos3⟩ := mul_spec cfg.tcp.connections rr
    rw [ho3, bind_ok]
    cases o3 with
    | none =>
      simp only [ProdIs] at hos3
      rw [hos2] at hos3
      exact ⟨_, rfl, hv, fun hf => absurd hf.2.2.2.2.1 (by simp only [rowRuns]; exact Nat.not_le.mpr hos3)⟩
    | some tr =>
    simp only [ProdIs] at hos3
    dsimp only
    obtain ⟨o4, ho4, hos4⟩ := mul_spec 2#usize cfg.udp.sockets
    rw [ho4, bind_ok]
    cases o4 with
    | none =>
      simp only [ProdIs, h2v] at hos4
      exact ⟨_, rfl, hv, fun hf => absurd hf.2.2.2.2.2.1 (Nat.not_le.mpr hos4)⟩
    | some q =>
    simp only [ProdIs, h2v] at hos4
    dsimp only
    obtain ⟨o5, ho5, hos5⟩ := mul_spec q cfg.udp.entries
    rw [ho5, bind_ok]
    cases o5 with
    | none =>
      simp only [ProdIs] at hos5
      rw [hos4] at hos5
      exact ⟨_, rfl, hv, fun hf => absurd hf.2.2.2.2.2.2.1 (Nat.not_le.mpr hos5)⟩
    | some um =>
    simp only [ProdIs] at hos5
    dsimp only
    obtain ⟨o6, ho6, hos6⟩ := mul_spec q cfg.udp.payload_bytes
    rw [ho6, bind_ok]
    cases o6 with
    | none =>
      simp only [ProdIs] at hos6
      rw [hos4] at hos6
      exact ⟨_, rfl, hv, fun hf => absurd hf.2.2.2.2.2.2.2 (Nat.not_le.mpr hos6)⟩
    | some ub =>
    simp only [ProdIs] at hos6
    dsimp only
    have bprb : prb.val ≤ Usize.max := by scalar_tac
    have btb : tb.val ≤ Usize.max := by scalar_tac
    have brr : rr.val ≤ Usize.max := by scalar_tac
    have btr : tr.val ≤ Usize.max := by scalar_tac
    have bq : q.val ≤ Usize.max := by scalar_tac
    have bum : um.val ≤ Usize.max := by scalar_tac
    have bub : ub.val ≤ Usize.max := by scalar_tac
    refine ⟨_, rfl, hv, ?_, ?_⟩
    · refine ⟨hos ▸ bprb, ?_, ?_, ?_, ?_, hos4 ▸ bq, ?_, ?_⟩
      · rw [← hos, ← hos1]; exact btb
      · omega
      · simp only [rowRuns]; rw [← hos2]; exact brr
      · simp only [rowRuns]; rw [← hos2, ← hos3]; exact btr
      · rw [← hos4, ← hos5]; exact bum
      · rw [← hos4, ← hos6]; exact bub
    · refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
      · rw [hos1, hos]
      · simp only [rowRuns]; rw [hos3, hos2]
      · rw [hos5, hos4]
      · rw [hos6, hos4]

end StackEffect.SocketLayout

#print axioms StackEffect.SocketLayout.socket_layout_spec
