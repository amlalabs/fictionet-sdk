import DhcpEngine.PublicReturns
import DhcpEngine.Effect.Returns.BuildIn

/-! # Clock and timer bounds set by construction -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S


structure TimesFit (now startTime requestTime : U64) (config : ClientConfig) (backoff : U64) : Prop where
  time : now.val ≤ 2^62
  absolute : config.opened.val + now.val ≤ U64.max
  start : startTime.val ≤ 2^62
  request : requestTime.val ≤ 2^62
  collect : config.collect_milliseconds.val ≤ 2^62
  maximum : config.nak_backoff_milliseconds_max.val ≤ 2^62
  delay : backoff.val ≤ 2^62

abbrev Clock (c : State) := TimesFit c.now c.started_at c.request_at c.config c.nak_backoff_ms

/-- Each public operation checks the counters before doing any work.
Count how many further increments the current call may have made. -/
structure CountersFit (now startTime requestTime : U64) (config : ClientConfig)
    (backoff index attempts : U64) (n : Nat) : Prop extends TimesFit now startTime requestTime config backoff where
  draws : index.val ≤ 2^62 + n
  tries : attempts.val ≤ 2^62 + n

abbrev Bounds (c : State) := CountersFit c.now c.started_at c.request_at c.config
  c.nak_backoff_ms c.entropy_index c.tries

def Finishes (n : Nat) (run : Result State) : Prop := ∃ c, run = ok c ∧ Bounds c n

theorem Bounds.more {c : State} {n k : Nat} (h : Bounds c n) (le : n ≤ k) : Bounds c k where
  toTimesFit := h.toTimesFit
  draws := h.draws.trans (by omega)
  tries := h.tries.trans (by omega)

private theorem ms_checked {t : setup.TimeSpan} {n : U64} (run : t.milliseconds = ok (some n)) :
    n.val ≤ 2^62 := by
  simp only [setup.TimeSpan.milliseconds, DhcpEngineClient.limit_eq, bind_ok, lift] at run
  obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_inj run
  iterate 4 obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_inj run
  obtain rfl := Option.some.inj (ok_inj run)
  scalar_tac

private theorem waits_checked {b : builder.Builder A} {w : setup.Waits}
    (run : b.checked = ok (.Ok w)) :
    w.collect_ms.val ≤ 2^62 ∧ w.nak_backoff_ms.val ≤ 2^62 := by
  unfold builder.Builder.checked at run
  iterate 2
    split at run
    · cases ok_inj run
  iterate 4 obtain ⟨_, -, run⟩ := try_ok run
  unfold builder.waits at run
  have most : (4611686018427387904#u64 / 1000#u64 : Result U64) = ok 4611686018427387#u64 := rfl
  obtain ⟨a, col, run⟩ := bind_eq_ok.mp run
  cases a with
  | none => simp [DhcpEngineClient.limit_eq, most] at run
  | some a =>
    obtain ⟨d, nak, run⟩ := bind_eq_ok.mp run
    cases d with
    | none => simp [DhcpEngineClient.limit_eq, most] at run
    | some d =>
      obtain ⟨l, -, run⟩ := bind_eq_ok.mp run
      cases l with
      | none => cases ok_inj run
      | some l =>
        obtain rfl := core.result.Result.Ok.inj (ok_inj run)
        exact ⟨ms_checked col, ms_checked nak⟩

private theorem store_times {s : setup.Settings} {w : setup.Waits} {t : U64} {v u : Slice U8}
    {rows rows' : Slice server.config.Span} {cfg : ClientConfig}
    (run : s.store t w v rows = ok (cfg, u, rows')) :
    cfg.collect_milliseconds = w.collect_ms ∧
    cfg.nak_backoff_milliseconds_max = w.nak_backoff_ms := by
  unfold setup.Settings.store at run
  obtain ⟨addr, -, run⟩ := bind_eq_ok.mp run
  simp only [uncurry] at run
  iterate 6 obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok.mp run
  cases ok_inj run
  exact ⟨rfl, rfl⟩

theorem built_clock {b : builder.Builder A} {t : U64} {arenas : Arenas B M O Q V W S}
    {c : State} (run : builder.Builder.build_in inst b t arenas = ok (.Ok c)) :
    Clock c := by
  unfold builder.Builder.build_in at run
  obtain ⟨w, checked, run⟩ := try_ok run
  obtain ⟨col, nak⟩ := waits_checked checked
  obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  iterate 5
    obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨_, -, run⟩ := try_ok run
  unfold builder.client at run
  iterate 2
    obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok.mp run
    simp only [uncurry_apply_pair] at run
  iterate 2
    split at run
    · cases ok_inj run
  obtain ⟨_, -, run⟩ := try_ok run
  obtain ⟨saved, store, run⟩ := bind_eq_ok.mp run
  simp only [uncurry] at run
  obtain ⟨copy, copy'⟩ := store_times store
  iterate 8 obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  obtain rfl := core.result.Result.Ok.inj (ok_inj run)
  exact {
    time := by change 0 ≤ (2:Nat)^62; decide
    absolute := by change saved.1.opened.val + 0 ≤ U64.max; scalar_tac
    start := by change 0 ≤ (2:Nat)^62; decide
    request := by change 0 ≤ (2:Nat)^62; decide
    collect := copy.symm ▸ col
    maximum := copy'.symm ▸ nak
    delay := by change 0 ≤ (2:Nat)^62; decide }

end DhcpReturns
