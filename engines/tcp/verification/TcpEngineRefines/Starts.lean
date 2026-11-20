import TcpEngineRefines.Allowed
import TcpEngineRefines.Reads
import TcpEngineRefines.WindowOps
import TcpEngineRefines.View.TcbOf

/-! # The engine's start: `TcpConnection::new` against the machine's `init`

Fable's round-12 finding 3. `TcpConnection::new` (lib.rs) refuses a configuration
in two places: `valid` answers false, or `TcpConfig::new` (core's RTT
settings) refuses the configured granularity, initial RTO and ceiling.
`starts` states both sides over the translation:

- the configuration is one the spec allows, the machine's queues hold the
  engine's reserves and the engine's storage holds it (the right-hand side
  of `config_iff`): then `new` returns an engine related by `Rel` to the
  machine state `startOf` the configuration names, and that state meets
  the machine's `init` (RFC 9293 section 3.3.2: a new connection is
  CLOSED, its TCB holding the configured settings);
- otherwise `new` returns `none`.

`rtt_config_some` shows the second refusal never happens once `valid`
accepts: the four checks of `TcpConfig::new` (RFC 6298 sections 2.4 and
2.5) are among `RetriesOk`'s.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type}

/-- The receiving side's positions start at `2^32` (spec position 0). -/
theorem receive_base_spec : control.RECEIVE_BASE ⦃ b => b.val = 2 ^ 32 ⦄ := by
  unfold control.RECEIVE_BASE
  step*

/-- RFC 5681 section 3.1: the congestion state before a connection
starts, the spec's defaults (`TcpSpec.Congestion`). -/
theorem congestion_new_spec : control.Congestion.new ⦃ c => cong c = {} ⦄ := by
  unfold control.Congestion.new control.LARGEST_WINDOW
  step*
  simp_all [cong, U64.size, U64.numBits, TcpSpec.largestWindow]

/-- The spec's estimator for the engine's (as `rttOf` reads it). -/
def rttFrom (r : rtt.Tcp) (rc : rtt.TcpConfig) (ceiling : Option U64) : TcpSpec.Rtt :=
  { estimate := r.estimate.map RttProofs.estimate, rto := r.rto.val,
    granularity := rc.granularity.val, ceiling := ceiling.map (·.val) }

/-- RFC 6298 section 2.1: a new estimator has no estimate and its RTO is the
configured initial RTO; its settings are the configured granularity, the
one-second floor and the ceiling. Then `RttRel` holds with the spec's
`Rtt` of the same numbers, outside the handshake's lost-SYN case. -/
theorem rttRel_start {r : rtt.Tcp} {rc : rtt.TcpConfig} {ceiling : Option U64}
    (valid : (RttProofs.config rc).Valid)
    (hr : RttProofs.tcp r = RttSpec.FiniteTcp.initial ⟨RttProofs.config rc, valid⟩)
    (minimum : rc.minimum.val = 1000) (maximum : rc.maximum.map (·.val) = ceiling.map (·.val))
    (cap : ∀ x, ceiling = some x → 60000 ≤ x.val) (st : TcpSpec.State) :
    RttRel r rc ceiling (rttFrom r rc ceiling) false st := by
  simp only [RttProofs.tcp, RttSpec.FiniteTcp.initial, RttSpec.FiniteTcp.State.mk.injEq] at hr
  obtain ⟨he, hrto, hb, hs⟩ := hr
  have g : 0 < rc.granularity.val := valid.1
  have rtoLt : r.rto.val ≤ RttSpec.clockLimit := by
    rw [hrto]
    have : rc.initial_rto.val < 2 ^ 64 := by scalar_tac
    simp only [RttProofs.config, RttSpec.clockLimit]
    omega
  refine ⟨valid, ?_, rfl, (Nat.min_eq_right rtoLt).symm, (Nat.max_eq_right g).symm, minimum, ?_,
    rfl, by simp [hs]⟩
  · refine ⟨rtoLt, by simp [RttProofs.tcp, hb], fun e h => ?_⟩
    simp only [RttProofs.tcp, he] at h
    cases h
  · rw [maximum]
    cases hc : ceiling with
    | none => rfl
    | some x => exact congrArg some (Nat.max_eq_right (cap x hc)).symm

/-- `TcpConfig::new` with the configured granularity, initial RTO, the floor
1000 and the ceiling accepts exactly what `RetriesOk` asks of them (RFC 6298
sections 2.4 and 2.5), and keeps the four numbers. -/
theorem rtt_config_some (c : Config) (ok : RetriesOk c) :
    ∃ rc, rtt.TcpConfig.new c.granularity c.initial_rto 1000#u64 c.ceiling = Result.ok (some rc) ∧
      RttProofs.config rc =
        ⟨c.granularity.val, c.initial_rto.val, 1000, c.ceiling.map (·.val)⟩ := by
  obtain ⟨o, ho, hp⟩ := TableProofs.ok_of_spec
    (RttProofs.config_new_spec c.granularity c.initial_rto 1000#u64 c.ceiling)
  have v : RttSpec.Tcp.Config.Valid
      ⟨c.granularity.val, c.initial_rto.val, (1000#u64 : U64).val, c.ceiling.map (·.val)⟩ := by
    obtain ⟨-, rto, -, -, -, g, cap⟩ := ok
    refine ⟨g, by simp, by simpa using rto, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact cap y hy
  simp only [RttSpec.Tcp.Config.check, v, ↓reduceDIte, Option.map_some] at hp
  cases o with
  | none => cases hp
  | some rc =>
    simp only [Option.map_some, Option.some.injEq] at hp
    exact ⟨rc, ho, hp⟩

theorem none_le : ∀ x : U64, (none : Option U64) = some x → x.val ≤ far :=
  fun _ h => by cases h

/-- RFC 9293 section 3.4.1: the quiet time, two minutes, is stored as itself. -/
theorem quiet_le : ∀ x : U64, some 120000#u64 = some x → x.val ≤ far := by
  intro x h
  cases h
  simp [far]

/-- An engine TCB keeping its invariants whose fields are the spec TCB's
holds it. -/
theorem tcbRel_of_eq {t : control.Tcb} {a : TcpSpec.Tcb} (ok : TcbOk t) (h : tcbOf a t = a) :
    TcbRel t a :=
  Eq.subst (motive := fun x => TcbRel t x) h (tcbRel_tcbOf a ok)

/-- RFC 9293 section 3.3.2: the TCB `new` builds is the spec's `initial` TCB
for the configured settings (every field of `TcbRel`): CLOSED, every
position, count and timer clear, the estimator at the configured initial
RTO, and the settings as configured. -/
theorem initial_tcb_rel (W : World B S) (SENT : Usize) (c : Config) (rc : rtt.TcpConfig)
    (cfg : RttProofs.config rc =
      ⟨c.granularity.val, c.initial_rto.val, 1000, c.ceiling.map (·.val)⟩)
    (valid : (RttProofs.config rc).Valid) (cap : ∀ x, c.ceiling = some x → 60000 ≤ x.val)
    (fs : 0 < c.send_fraction.2.val) (fr : 0 < c.receive_fraction.2.val) :
    ∃ t, initial_tcb c rc = ok t ∧
      TcbRel t (TcpSpec.initial (specConfig W SENT.val c) c.recovery) := by
  obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (RttProofs.tcp_new_spec rc valid)
  obtain ⟨cg, hcg, hcgv⟩ := TableProofs.ok_of_spec congestion_new_spec
  obtain ⟨tab, htab, len0, slots⟩ := TimersProofs.new_spec 8#usize 8#usize
  obtain ⟨rb, hrb, hrbv⟩ := TableProofs.ok_of_spec receive_base_spec
  have table := (TimersProofs.inv_of_empty len0 slots).1
  have rows : ∀ r, TimersProofs.specDeadline tab r = none := by
    intro r
    unfold TimersProofs.specDeadline
    rw [len0]
    simp
  simp only [RttProofs.config, RttSpec.Tcp.Config.mk.injEq] at cfg
  obtain ⟨cg1, cg2, cg3, cg4⟩ := cfg
  have rtt := rttRel_start valid hrv cg3 cg4 cap
  have hrv' := hrv
  simp only [RttProofs.tcp, RttSpec.FiniteTcp.initial, RttSpec.FiniteTcp.State.mk.injEq,
    Option.map_eq_none_iff] at hrv'
  obtain ⟨est, rto, -, -⟩ := hrv'
  unfold initial_tcb
  simp only [hr, hcg, htab, hrb, bind_ok]
  repeat' split
  all_goals (simp only [bind_ok]; refine ⟨_, rfl, ?_⟩)
  all_goals
    refine tcbRel_of_eq
      { userDeadline := fun x h => by cases h
        ecnBlocked := fun x h => by cases h
        quietUntil := by first | exact none_le | exact quiet_le
        rows := fun r x h => ?_
        probeInterval := by simp [far]
        table := table
        rtt := rtt _
        rttInitial := cg2
        sackHistoryLen := by simp
        tsClockRange := by simp
        sendFraction := fs
        receiveFraction := fr } ?_
  all_goals first
    | (simp [row, rows] at h)
    | (simp [tcbOf, TcpSpec.initial, specConfig, rttOf, rposOf, hrbv, hcgv, row, rows, est, state,
        rto, cg1, byte, RttProofs.config])
  all_goals (simp_all [TcpSpec.seconds, seq]; try scalar_tac)

/-! ## The empty storage -/

/-- No range is live and the gather ring is empty: the ranges hold no text. -/
theorem ranges_new_view (W : World B S) (SLOTS : Usize) (hs : 0 < SLOTS.val) (cap : Usize) :
    ∃ r, send.Ranges.new SLOTS W.asRef W.asMut W.clone cap = ok r ∧
      RangesView W r 0 [] ∧ r.gather.val.length = cap.val := by
  have hf := core.array.from_fn.spec SLOTS
    (send.Ranges.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOctets SLOTS W.asRef
      W.asMut W.clone) () (fun _ _ => True) (fun _ _ => True) trivial
    (fun i g _ _ => by
      simp [send.Ranges.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOctets.call_mut])
  obtain ⟨a, ha, -⟩ := TableProofs.ok_of_spec hf
  obtain ⟨v, hv, hvv, -⟩ := TableProofs.ok_of_spec
    (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 cap rfl)
  unfold send.Ranges.new
  simp only [ha, hv, bind_ok]
  refine ⟨_, rfl, ⟨by simpa using hs, by simp, by simp [liveSlots], by simp [liveSlots],
    Or.inl rfl, by simp,
    by simp, by simp, by simp, by simp [rangesText, liveSlots, gatherText]⟩, by simp [hvv]⟩

/-- An empty retransmission queue holds the spec's empty queue and no
timestamp record. -/
theorem sent_new_view (SENT : Usize) (hs : 0 < SENT.val) :
    ∃ q, send.SentRing.new SENT = ok q ∧ SentView q 0 [] [] [] := by
  refine ⟨_, rfl, ⟨by simpa using hs, by simp, ?_, by simp [ringEntries], by simp [ringEntries],
    List.nodup_nil⟩⟩
  simp [ringEntries]

/-- A clear scoreboard holds the spec's SACK state when nothing is in flight. -/
theorem board_new_view (WORDS : Usize) (t : TcpSpec.Tcb) (una : t.sndUna = 0)
    (nxt : t.sndNext = 0) : ∃ b, send.Scoreboard.new WORDS = ok b ∧ BoardView b t := by
  obtain ⟨v, hv, hvv, hvl⟩ := TableProofs.ok_of_spec
    (alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 WORDS rfl)
  unfold send.Scoreboard.new
  simp only [hv, bind_ok]
  refine ⟨_, rfl, ⟨by simp [hvv], by rw [una, nxt]; omega, by rw [una], fun p lo hi => ?_,
    fun i _ h => ?_, ?_⟩⟩
  · rw [una] at lo
    rw [nxt] at hi
    omega
  · simp only [hvv, bitOf_zeros] at h
    cases h
  · simp [hvv, bitOf_zeros]

/-- With every held bit clear, the window holds no text out of order. -/
theorem heldFrom_clear {n : Nat} {l : List U64} {bytes : List U8} (hn : 0 < n)
    (clear : ∀ s < n, bitOf l s = false) : ∀ k base, heldFrom n l bytes base k = []
  | 0, _ => rfl
  | k + 1, base => by
    simp only [heldFrom, clear (base % n) (Nat.mod_lt _ hn), Bool.false_eq_true, ↓reduceIte]
    exact heldFrom_clear hn clear k (base + 1)

/-- `Window::new` then `reset(RECEIVE_BASE)`: an empty window at spec
position 0, with room for every position the relation needs. -/
theorem window_new_view (RECV RECV_WORDS : Usize) (hN : RECV.val = 64 * RECV_WORDS.val)
    (hW : 0 < RECV_WORDS.val) (small : RECV.val < 2 ^ 32) (t : TcpSpec.Tcb) (next : t.rcvNext = 0)
    (ready : t.ready = []) (held : t.held = []) (fin : t.peerFin = false) (base : U64)
    (hb : base.val = 2 ^ 32) :
    ∃ w w', receive.Window.new RECV RECV_WORDS = ok w ∧ receive.Window.reset w base = ok w' ∧
      WindowView w' t := by
  obtain ⟨w, hw, sh, re, -, -, -⟩ := new_spec RECV RECV_WORDS hN hW
    (by simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega)
  obtain ⟨w', hw', sh', re', start', ready', count'⟩ := reset_spec w sh re base
    (by simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega)
  refine ⟨w, w', hw, hw', sh', re', ?_, ?_, ?_⟩
  · simp only [nextPos, start', ready', hb, next, fin, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp [readyList, ready', ready]
  · rw [held]
    have hn : 0 < RECV.val := by omega
    simp only [heldList]
    rw [heldFrom_clear hn (fun s hs => clear_of_count w' sh' count' s hs)]

/-! ## `starts` -/

/-- The storage `new` checks: the engine's sizes and the world's IP option
octets. -/
def sizes (o : U64) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) : Storage :=
  { option_octets := o, slots := SLOTS, sent := SENT, sack_words := SACK_WORDS, recv := RECV,
    recv_words := RECV_WORDS, ipq := IPQ, userq := USERQ, defer := DEFER }

/-- `Sized` reads only the engine's sizes, not the option octets. -/
theorem sized_sizes {c : Config} {o o' : U64}
    {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize} :
    Sized c (sizes o SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) ↔
      Sized c (sizes o' SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :=
  ⟨fun h => ⟨h.slots, h.window, h.send, h.receive, h.path, h.defer, h.rto⟩,
    fun h => ⟨h.slots, h.window, h.send, h.receive, h.path, h.defer, h.rto⟩⟩

/-- What `new` accepts, as the spec states it (the right-hand side of
`config_iff`): the machine's start is a configuration the spec allows
(`ValidConfig`, `Allowed`), its queues hold the engine's reserves
(`Engine.Sized engineReserve`), and the engine's storage holds it
(`Sized`). -/
def Accepts (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)
    (c : Config) : Prop :=
  TcpSpec.ValidConfig (startOf W IPQ USERQ SENT c).engine.tcb ∧
    TcpSpec.Allowed (startOf W IPQ USERQ SENT c).engine.tcb (startOf W IPQ USERQ SENT c).choice ∧
    (startOf W IPQ USERQ SENT c).engine.Sized TcpSpec.engineReserve ∧
    Sized c (sizes 0#u64 SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)

/-- `TcpConnection::new`, both ways. A configuration `Accepts` takes gives an engine
related by `Rel` to the machine's start `startOf`, and that start meets
the machine's `init` (RFC 9293 section 3.3.2: CLOSED, with the configured
settings, nothing queued). Any other configuration gives `none`: `new`
refuses exactly what the spec and the engine's storage do not allow. -/
theorem starts (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)
    (c : Config) (sv : S) (serves : W.Serves sv) :
    (Accepts W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER c →
      ∃ s, TcpConnection.new SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER W.asRef W.asMut W.clone
          W.services c sv = ok (some s) ∧
        Rel W s (startOf W IPQ USERQ SENT c) ∧
        (TcpSpec.shell W.source TcpSpec.engineReserve (startOf W IPQ USERQ SENT c)).init
          (startOf W IPQ USERQ SENT c)) ∧
    (¬ Accepts W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER c →
      TcpConnection.new SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER W.asRef W.asMut W.clone
        W.services c sv = ok none) := by
  obtain ⟨n, hn, hnv⟩ := W.options sv c.source_route serves
  let o : U64 := UScalar.cast .U64 n
  have ho : o.val = W.optionOctets (c.source_route.map route) := by
    rw [← hnv, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  let st := sizes o SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  obtain ⟨b, hb, hiff⟩ := valid_allowed W IPQ USERQ SENT c st rfl rfl rfl ho
  have acc : Accepts W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER c ↔ b = true := by
    rw [hiff, Accepts, sized_sizes (o' := o)]
  have hb' : valid c (sizes (UScalar.cast .U64 n) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
      DEFER) = ok b := hb
  simp only [sizes] at hb'
  unfold TcpConnection.new
  simp only [hn, lift, bind_ok, hb']
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun a => absurd (acc.mp a) (by simp), fun _ => by trivial⟩
  | true =>
    have a := acc.mpr rfl
    obtain ⟨retries, settings, -, storage⟩ :=
      (config_iff W IPQ USERQ SENT c st rfl rfl rfl ho).mpr (hiff.mp rfl)
    refine ⟨fun _ => ?_, fun na => absurd a na⟩
    obtain ⟨rc, hrc, cfg⟩ := rtt_config_some c retries
    have valid : (RttProofs.config rc).Valid := by
      rw [cfg]
      obtain ⟨-, rto, -, -, -, g, cap⟩ := retries
      refine ⟨g, by simp, by simpa using rto, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact cap y hy
    have cap : ∀ x, c.ceiling = some x → 60000 ≤ x.val := fun x h => (retries.2.2.2.2.2.2 x h).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, fs1, fs2, fr1, fr2⟩ := settings
    obtain ⟨t, ht, trel⟩ := initial_tcb_rel W SENT c rc cfg valid cap (by omega) (by omega)
    -- The cached `spent()`: the TCB's words; the retransmission queue is empty.
    obtain ⟨sc, hsc, hscv⟩ := TableProofs.ok_of_spec
      (spent_spec t (startOf W IPQ USERQ SENT c).engine trel)
    obtain ⟨sl, se, rw, rr, rs, -, scmax, sack, rcap, rcap32, -, -, -, defer⟩ := storage
    simp only [st, sizes] at sl se rw rr rs sack rcap defer
    obtain ⟨rb, hrb, hrbv⟩ := TableProofs.ok_of_spec receive_base_spec
    obtain ⟨w, w', hw, hw', wview⟩ := window_new_view RECV RECV_WORDS rr rw rs
      (TcpSpec.initial (specConfig W SENT.val c) c.recovery) rfl rfl rfl rfl rb hrbv
    obtain ⟨q, hq, qview⟩ := sent_new_view SENT se
    have hcast : (UScalar.cast .Usize c.send_capacity).val = c.send_capacity.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    obtain ⟨r, hr, rview, rlen⟩ := ranges_new_view W SLOTS (by omega)
      (UScalar.cast .Usize c.send_capacity)
    obtain ⟨bd, hbd, bview⟩ := board_new_view SACK_WORDS
      (TcpSpec.initial (specConfig W SENT.val c) c.recovery) rfl rfl
    obtain ⟨ipq, hipq, ipv⟩ := QueueProofs.new_spec (types.IpOutput B) IPQ
    obtain ⟨userq, huserq, userv⟩ := QueueProofs.new_spec (types.Notice B) USERQ
    obtain ⟨fx, hfx, -⟩ := TableProofs.ok_of_spec (core.array.from_fn.spec 24#usize
      (TcpConnection.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionFx SLOTS SENT SACK_WORDS RECV
        RECV_WORDS IPQ USERQ DEFER W.asRef W.asMut W.clone W.services) ()
      (fun _ _ => True) (fun _ _ => True) trivial
      (fun i g _ _ => by
        simp [TcpConnection.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionFx.call_mut]))
    obtain ⟨df, hdf, -⟩ := TableProofs.ok_of_spec (core.array.from_fn.spec DEFER
      (TcpConnection.new.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeOptionSegment SLOTS SENT SACK_WORDS
        RECV RECV_WORDS IPQ USERQ DEFER W.asRef W.asMut W.clone W.services) ()
      (fun _ _ => True) (fun _ _ => True) trivial
      (fun i g _ _ => by
        simp [TcpConnection.new.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeOptionSegment.call_mut]))
    simp only [bind_ok, ↓reduceIte, hrc, ht, hsc, hw, hrb, hw', hq, hr, hbd, hipq, huserq, hfx,
      hdf]
    refine ⟨_, rfl, ⟨⟨trel, wview,
      ⟨0, [], rview, qview, rfl, rfl, by simp [startOf, TcpSpec.initial],
        ⟨by intro h; simp [startOf, TcpSpec.initial, TcpSpec.holdsSequence] at h, trivial,
          by simp [startOf, TcpSpec.initial], fun _ => by simp [startOf, TcpSpec.initial]⟩⟩,
        ?_, bview, by simp,
      by simp, by simp [taken, startOf, TcpSpec.initial], by simp [taken],
      rfl, (fun _ h => by cases h), (fun _ h => by cases h), rfl, rfl,
      by simp [startOf, TcpSpec.initial, TcpSpec.horizon],
      by simpa [startOf, TcpSpec.initial, specConfig] using rcap,
      by simpa [startOf, TcpSpec.initial, specConfig] using sack⟩,
      ⟨⟨[], ipv, rfl⟩, ⟨[], userv, rfl⟩⟩,
      ⟨rfl, rfl, rfl, rfl, choice_new c, serves, rs, defer⟩, ⟨rfl, rfl⟩, rfl, ?_, ?_, ?_⟩, ?_⟩
    · rw [rlen, hcast]
      rfl
    · intro h hh
      simp [startOf, TcpSpec.initial] at hh
    · obtain ⟨-, -, -, sz⟩ := a
      have cap := sz.send.1
      refine ⟨by simp [startOf, TcpSpec.initial], by simp [startOf, TcpSpec.initial], ?_,
        by simp [startOf, TcpSpec.initial],
        by simpa [startOf, TcpSpec.initial, specConfig] using cap, ?_,
        by simp [startOf, TcpSpec.initial], by simp [startOf, TcpSpec.initial]⟩
      · show TcpSpec.honoredWindow (TcpSpec.initial (specConfig W SENT.val c) c.recovery) < 2 ^ 32
        unfold TcpSpec.honoredWindow TcpSpec.initial
        refine Nat.max_lt.mpr ⟨?_, by simp⟩
        dsimp only
        split <;> omega
      · simp only [startOf, TcpSpec.initial, specConfig]
        omega
    · refine ⟨?_⟩
      show sc = true ↔ _
      rw [TcpSpec.Engine.spent_iff, hscv]
      have head : ¬ (startOf W IPQ USERQ SENT c).engine.HeadSpent := by
        simp [TcpSpec.Engine.HeadSpent, startOf, TcpSpec.initial]
      exact ⟨Or.inl, fun h => h.resolve_right head⟩
    · obtain ⟨vc, al, sz, sizes⟩ := a
      exact ⟨rfl, ⟨_, _, rfl⟩, vc, al, rfl, sz, rfl, rfl, rfl, rfl, rfl,
        by simpa [startOf, TcpSpec.initial, specConfig] using sizes.send.1,
        by simpa [startOf, TcpSpec.initial, specConfig] using rcap32⟩

#print axioms starts

/-- `starts` in core's form (`Machines.Starts`, the constructor part of a
machine's refinement): for every configuration, `TcpConnection::new` with the world's
services value returns; an engine it builds is related by `RelOver` to a
state of `machine W (startOf ..)` that meets the machine's `init` (the
configured start with an empty trace); and a refusal means the
configuration is not one `Accepts` takes. -/
theorem starts_machine (W : World B S)
    (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) (sv : S)
    (serves : W.Serves sv) :
    Machines.Starts
      (fun c => TcpConnection.new SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER W.asRef W.asMut
        W.clone W.services c sv)
      (fun c => machine W (startOf W IPQ USERQ SENT c)) (RelOver W)
      (Accepts W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) := by
  intro c
  have h := starts W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER c sv serves
  by_cases acc : Accepts W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER c
  · obtain ⟨s, e, rel, init⟩ := h.1 acc
    exact ⟨some s, e, (startOf W IPQ USERQ SENT c, ⟨[], [], [], []⟩), ⟨init, rfl⟩, rel⟩
  · exact ⟨none, h.2 acc, acc⟩

#print axioms starts_machine

end TcpEngineRefines
