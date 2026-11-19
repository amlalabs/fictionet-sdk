module
public import QuicStreamAdmission
import Table
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape.stream
open fictionet_engine_quic_shape.stream.control
open QuicStreamAdmission (direction)

namespace QuicStreamControl

abbrev Streams := Nat → Option QuicStreamSpec.Stream

/-- Transport parameters as the stream spec reads them. The live-row capacity
is local configuration and no transport parameter, so the peer's keeps the
spec's default. -/
def parameters (p : Parameters) : QuicStreamSpec.Parameters where
  maxData := p.max_data.val
  bidiLocal := p.bidi_local.val
  bidiRemote := p.bidi_remote.val
  uni := p.uni.val
  streamsBidi := p.streams_bidi.val
  streamsUni := p.streams_uni.val

/-- RFC 9000 section 4.6: the configured row of live-stream capacity for
stream type `k`. -/
def capacityRow (c : Config) (k : Nat) : U64 :=
  c.live_capacity.val[k % 4]'(by
    rw [c.live_capacity.property]
    change k % 4 < 4
    omega)

/-- RFC 9000 section 4.6: the most live rows of stream type `k`. -/
def capacity (c : Config) (k : Nat) : Nat := (capacityRow c k).val

/-- This endpoint's parameters with its configured live-row capacity. -/
def localParameters (p : Parameters) (c : Config) : QuicStreamSpec.Parameters :=
  { parameters p with liveCapacity := capacity c }

/-- RFC 9000 section 4.6: the initial stream counts fit the live rows. -/
def Rows (p : Parameters) (c : Config) : Prop :=
  ∀ k, k < 4 → (if k < 2 then p.streams_bidi.val else p.streams_uni.val) ≤ capacity c k

def lane (r : Control) (k : Nat) : Lane :=
  r.lanes.val[k % 4]'(by
    rw [r.lanes.property]
    change k % 4 < 4
    omega)

def dirIndex : Direction → Usize
  | .Bidi => 0#usize
  | .Uni => 1#usize

def directionIndex : QuicStreamSpec.Dir → Nat
  | .bidi => 0
  | .uni => 1

def kind (server own : Bool) (dir : Direction) : Nat :=
  2 * (dirIndex dir).val + if server = own then 1 else 0

def demand (values : Array Bool 2#usize) : QuicStreamSpec.Dir → Bool :=
  fun dir => values.val[directionIndex dir]'(by
    rw [values.property]
    cases dir <;> decide)

def initialName (r : Control) (k : Nat) : Nat :=
  QuicStreamSpec.initialNameLimit r.server (localParameters r.local r.config) (parameters r.peer) k

def sendLimits (r : SendLimits) : QuicStreamSpec.Limits :=
  ⟨r.slots.val, r.bytes.val, r.segment.val, r.backing.val⟩

def configured (p : Parameters) (c : Config) : Prop :=
  QuicStreamSpec.Configured (localParameters p c) (UInt64.ofNat c.receive_window.val)
    (UInt64.ofNat c.connection_window.val) (sendLimits c.send)

def init (server : Bool) (lp pp : Parameters) (period : U64) (c : Config) :
    QuicStreamSpec.Machine :=
  QuicStreamSpec.init server (localParameters lp c) (parameters pp) period.val
    (UInt64.ofNat c.receive_window.val) (UInt64.ofNat c.connection_window.val) (sendLimits c.send)

def view (r : Control) (streams : Streams) : QuicStreamSpec.Machine where
  server := r.server
  localParameters := localParameters r.local r.config
  peerParameters := parameters r.peer
  streams := streams
  nextNames k := if k < 4 then (lane r k).names.next.val else 0
  nameLimit k := if k < 4 ∨ (k % 2 == 1) = r.server
    then (lane r k).names.limit.val else initialName r k
  nameLimitKnown k := (lane r k).known.val
  acceptLimit k := if k < 4 then (lane r k).accept.val else initialName r k
  peerMaxData := r.peer_max_data.val
  receiveMaxData := r.receive_max_data.val
  maxDataKnown := r.max_data_known.val
  closed := r.closed
  nowMs := r.now_ms.val
  ackElicitingInFlight := r.in_flight.val
  blockedPeriodMs := r.blocked_period_ms.val
  openDemand := demand r.open_demand
  receiveWindow := UInt64.ofNat r.config.receive_window.val
  connectionWindow := UInt64.ofNat r.config.connection_window.val
  sendLimits := sendLimits r.config.send

def Enabled (m : QuicStreamSpec.Machine) (a : QuicStreamSpec.Action) : Prop :=
  ∃ effects after, QuicStreamSpec.MachineStep m a effects after

def ControlStep (r : Control) (streams : Streams) (a : QuicStreamSpec.Action)
    (effects : List QuicStreamSpec.Effect) (result : Bool × Control) : Prop :=
  if result.1 then QuicStreamSpec.MachineStep (view r streams) a effects (view result.2 streams)
  else result.2 = r ∧ ¬ Enabled (view r streams) a

private theorem valid_spec (p : Parameters) :
    Parameters.valid p ⦃ b => b = true ↔ (parameters p).Valid ⦄ := by
  rw [Parameters.valid, ID_LIMIT, COUNT_LIMIT]
  simp only [WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
    refine ⟨a, b, c, d, e, f, fun k _ => ?_⟩
    change (if k < 2 then p.streams_bidi.val else p.streams_uni.val) ≤ QuicStreamSpec.streamBound
    split
    · exact e
    · exact f
  · rintro ⟨a, b, c, d, e, f, _⟩
    exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩

/-- This endpoint's parameters are valid when its transport parameters are
and its initial stream counts fit the configured live rows. -/
theorem local_valid (p : Parameters) (c : Config) :
    (localParameters p c).Valid ↔ (parameters p).Valid ∧ Rows p c := by
  constructor
  · rintro ⟨a, b, c', d, e, f, live⟩
    refine ⟨⟨a, b, c', d, e, f, fun k _ => ?_⟩, live⟩
    change (if k < 2 then p.streams_bidi.val else p.streams_uni.val) ≤ QuicStreamSpec.streamBound
    split
    · exact e
    · exact f
  · rintro ⟨⟨a, b, c', d, e, f, _⟩, live⟩
    exact ⟨a, b, c', d, e, f, live⟩

private theorem read_capacity (c : Config) (i : Usize) (inside : i.val < 4) :
    Array.index_usize c.live_capacity i = ok (capacityRow c i.val) := by
  have h : i.val < c.live_capacity.val.length := by rwa [c.live_capacity.property]
  simp [capacityRow, Array.index_usize, List.getElem?_eq_getElem h, Nat.mod_eq_of_lt inside]

private theorem saturating_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  unfold core.num.U64.saturating_sub
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bv.isLt

theorem send_valid (limits : SendLimits) :
    SendLimits.valid limits ⦃ b => b = true ↔ (sendLimits limits).Valid ⦄ := by
  simp only [SendLimits.valid, WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq,
    UScalar.lt_equiv, UScalar.le_equiv, sendLimits, ByteStream.Ownership.Limits.Valid]
  scalar_tac

private theorem fits_spec (p : Parameters) (c : Config) :
    Parameters.fits p c ⦃ b => b = true ↔ configured p c ∧ Rows p c ⦄ := by
  unfold Parameters.fits
  obtain ⟨valid, run, hv⟩ := TableProofs.ok_of_spec (send_valid c.send)
  simp only [run, bind_ok, read_capacity c _ (by decide : (0#usize : Usize).val < 4),
    read_capacity c _ (by decide : (1#usize : Usize).val < 4),
    read_capacity c _ (by decide : (2#usize : Usize).val < 4),
    read_capacity c _ (by decide : (3#usize : Usize).val < 4),
    WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq,
    UScalar.le_equiv, hv, configured, QuicStreamSpec.Configured, localParameters, parameters]
  have w : (UInt64.ofNat c.receive_window.val).toNat = c.receive_window.val := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]; scalar_tac
  have cw : (UInt64.ofNat c.connection_window.val).toNat = c.connection_window.val := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]; scalar_tac
  rw [w, cw]
  have rows : Rows p c ↔
      (p.streams_bidi.val ≤ capacity c 0 ∧ p.streams_bidi.val ≤ capacity c 1) ∧
        p.streams_uni.val ≤ capacity c 2 ∧ p.streams_uni.val ≤ capacity c 3 := by
    constructor
    · intro all
      exact ⟨⟨all 0 (by decide), all 1 (by decide)⟩, all 2 (by decide), all 3 (by decide)⟩
    · rintro ⟨⟨a, b⟩, c', d⟩ k inside
      interval_cases k
      · exact a
      · exact b
      · exact c'
      · exact d
  rw [rows]
  simp only [capacity]
  tauto

private theorem raise_spec (old maximum : U64) : raise old maximum = ok (max old maximum) := by
  unfold raise
  split
  · simp [max_eq_right (le_of_lt ‹_›)]
  · simp [max_eq_left (le_of_not_gt ‹_›)]

private theorem dir_index (dir : Direction) : control.Direction.index dir = ok (dirIndex dir) := by
  cases dir <;> rfl

private theorem direction_index (dir : Direction) :
    directionIndex (direction dir) = (dirIndex dir).val := by
  cases dir <;> rfl

private theorem direction_injective : Function.Injective direction := by
  intro a b
  cases a <;> cases b <;> simp [direction]

private theorem kind_lt (server own : Bool) (dir : Direction) : kind server own dir < 4 := by
  cases server <;> cases own <;> cases dir <;> decide

private theorem kind_spec (r : Control) (dir : Direction) (own : Bool) :
    Control.kind r dir own ⦃ i => i.val = kind r.server own dir ⦄ := by
  unfold Control.kind
  simp only [dir_index, lift, bind_ok, dirIndex]
  cases r.server <;> cases dir <;> cases own <;>
    step* <;> simp_all [kind, dirIndex] <;> scalar_tac

private theorem peer_kind (r : Control) (dir : Direction) :
    kind r.server false dir =
      (if r.server then 0 else 1) + (if direction dir = .uni then 2 else 0) := by
  cases r.server <;> cases dir <;> rfl

private theorem local_kind (r : Control) (dir : Direction) :
    kind r.server true dir =
      (if r.server then 1 else 0) + (if direction dir = .uni then 2 else 0) := by
  cases r.server <;> cases dir <;> rfl

private theorem name_selector (server own : Bool) (dir : Direction) (k : Nat) :
    k % 4 = kind server own dir ↔
      ((k % 4 ≥ 2) ↔ direction dir = .uni) ∧ ((k % 2 == 1) == server) = own := by
  have inside : k % 4 < 4 := by omega
  have residue : (k % 4) % 2 = k % 2 := Nat.mod_mod_of_dvd _ (by decide)
  rw [← residue]
  generalize k % 4 = m at inside ⊢
  interval_cases m <;> cases server <;> cases own <;> cases dir <;> decide

private theorem initial_name_mod (server : Bool) (lp pp : QuicStreamSpec.Parameters) (k : Nat) :
    QuicStreamSpec.initialNameLimit server lp pp (k % 4) =
      QuicStreamSpec.initialNameLimit server lp pp k := by
  simp only [QuicStreamSpec.initialNameLimit, Nat.mod_mod,
    Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)]

private theorem lane_mod (r : Control) (k : Nat) : lane r (k % 4) = lane r k := by
  simp [lane]

private theorem starts_view (r : Control)
    (initial : ∀ k, (lane r k).names.next.val = 0 ∧
      (lane r k).names.limit.val = initialName r k ∧
      (lane r k).known.val = initialName r k ∧
      (lane r k).accept.val = initialName r k)
    (demandEmpty : demand r.open_demand = fun _ => false)
    (closed : r.closed = false) (now : r.now_ms.val = 0) (flight : r.in_flight.val = 0)
    (send : r.peer_max_data = r.peer.max_data) (recv : r.receive_max_data = r.local.max_data)
    (known : r.max_data_known = r.local.max_data) :
    view r (fun _ => none) = init r.server r.local r.peer r.blocked_period_ms r.config := by
  simp [view, init, QuicStreamSpec.init, demandEmpty, closed, now, flight, send, recv, known, parameters, localParameters,
    initial, initialName]

private theorem starts_at (r : Control) (server : Bool) (lp pp : Parameters) (period : U64)
    (c : Config) (lv : (localParameters lp c).Valid) (pv : (parameters pp).Valid)
    (positive : 0 < period.val) (fits : configured lp c)
    (agrees : view r (fun _ => none) = init server lp pp period c) :
    view r (fun _ => none) = init server lp pp period c ∧
    QuicStreamSpec.Initial (view r (fun _ => none)) :=
  ⟨agrees, ⟨server, _, _, _, _, _, _, lv, pv, positive, fits, agrees⟩⟩

theorem starts (server : Bool) (lp pp : Parameters) (period : U64) (c : Config) :
    Control.new server lp pp period c ⦃ result => match result with
      | none => ¬ (localParameters lp c).Valid ∨ ¬ (parameters pp).Valid ∨ period.val = 0 ∨
          ¬ configured lp c
      | some start =>
          view start (fun _ => none) = init server lp pp period c ∧
          QuicStreamSpec.Initial (view start (fun _ => none)) ⦄ := by
  unfold Control.new
  obtain ⟨l, left, vl⟩ := TableProofs.ok_of_spec (valid_spec lp)
  rw [left, bind_ok]
  split
  · rename_i localValid
    obtain ⟨p, right, vp⟩ := TableProofs.ok_of_spec (valid_spec pp)
    rw [right, bind_ok]
    split
    · rename_i peerValid
      split
      · rename_i zero
        rw [WP.spec_ok]
        exact Or.inr (Or.inr (Or.inl (by rw [zero]; rfl)))
      · rename_i nonzero
        have positive : 0 < period.val := by scalar_tac
        obtain ⟨_, fitRun, hf⟩ := TableProofs.ok_of_spec (fits_spec lp c)
        rw [fitRun, bind_ok]
        split
        · rename_i fits
          cases server <;>
            simp only [↓reduceIte, Bool.false_eq_true, Lane.initial, bind_ok, WP.spec_ok] <;>
            apply starts_at _ _ _ _ _ _ ((local_valid lp c).mpr ⟨vl.mp localValid, (hf.mp fits).2⟩)
              (vp.mp peerValid) positive (hf.mp fits).1 <;>
            apply starts_view <;> try rfl
          all_goals first
            | case initial =>
              intro k
              unfold initialName
              rw [← initial_name_mod]
              rw [← lane_mod _ k]
              have h : k % 4 < 4 := by omega
              generalize k % 4 = n at h ⊢
              interval_cases n <;> exact ⟨rfl, rfl, rfl, rfl⟩
            | funext dir
              cases dir <;> rfl
        · rename_i refused
          rw [WP.spec_ok]
          by_cases rows : Rows lp c
          · exact Or.inr (Or.inr (Or.inr (fun hv => refused (hf.mpr ⟨hv, rows⟩))))
          · exact Or.inl (fun hv => rows ((local_valid lp c).mp hv).2)
    · rename_i refused
      rw [WP.spec_ok]
      exact Or.inr (Or.inl (fun hv => refused (vp.mpr hv)))
  · rename_i refused
    rw [WP.spec_ok]
    exact Or.inl (fun hv => refused (vl.mpr ((local_valid lp c).mp hv).1))

private theorem idx_lt {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (h : i.val < n.val) : i.val < a.val.length := by rwa [a.property]

private theorem update_eq {T : Type} {n : Usize} (a : Array T n) (i : Usize) (x : T)
    (h : i.val < n.val) : Array.update a i x = ok (a.set i x) := by
  obtain ⟨next, result, rfl⟩ := TableProofs.ok_of_spec (Array.update_spec a i x (idx_lt a i h))
  exact result

private theorem set_lane (r : Control) (i : Usize) (x : Lane) (k : Nat) :
    lane { r with lanes := r.lanes.set i x } k =
      if k % 4 = i.val then x else lane r k := by
  simp [lane, List.getElem_set, eq_comm]

private theorem read_lane (r : Control) (i : Usize) (inside : i.val < 4) :
    Array.index_usize r.lanes i = ok (lane r i.val) := by
  have h := idx_lt r.lanes i inside
  simp [lane, Array.index_usize, List.getElem?_eq_getElem h, Nat.mod_eq_of_lt inside]

private theorem edit_lane (r : Control) (i : Usize) (inside : i.val < 4) :
    Array.index_mut_usize r.lanes i = ok (lane r i.val, r.lanes.set i) := by
  simp [Array.index_mut_usize, read_lane r i inside]

private theorem set_demand (r : Control) (dir : Direction) (v : Bool) :
    demand (r.open_demand.set (dirIndex dir) v) =
      Function.update (demand r.open_demand) (direction dir) v := by
  funext d
  cases dir <;> cases d <;>
    simp [demand, direction, directionIndex, dirIndex]

/-- An open request can be withdrawn even after connection closure. -/
theorem cancel_open_step (r : Control) (streams : Streams) (dir : Direction) :
    Control.cancel_open r dir ⦃ next =>
      QuicStreamSpec.MachineStep (view r streams) (.cancelOpen (direction dir)) [] (view next streams) ⦄ := by
  unfold Control.cancel_open
  have inside : (dirIndex dir).val < (2#usize : Usize).val := by cases dir <;> decide
  rw [dir_index, bind_ok, update_eq r.open_demand _ false inside, bind_ok, WP.spec_ok]
  have taken := QuicStreamSpec.MachineStep.cancelOpen (m := view r streams) (dir := direction dir)
  simpa [view, lane, initialName, set_demand] using taken

private theorem accept_view (r : Control) (streams : Streams) (i : Usize)
    (inside : i.val < 4) (maximum : U64) :
    view { r with lanes := r.lanes.set i { lane r i.val with accept := max (lane r i.val).accept maximum } }
      streams = { view r streams with acceptLimit := fun k =>
        if k = i.val then (max ((view r streams).acceptLimit i.val) maximum.val)
        else (view r streams).acceptLimit k } := by
  unfold view
  simp only [initialName]
  congr 1 <;> funext k <;>
    by_cases h : k < 4 <;>
    simp_all only [set_lane, Nat.mod_eq_of_lt, ↓reduceIte]
  all_goals
    have excluded : 4 ≤ k → k ≠ i.val := by omega
    by_cases hit : k % 4 = i.val
    · have same : lane r k = lane r i.val := by rw [← lane_mod r k, hit]
      simp_all [show k < 4 → k % 4 = k from Nat.mod_eq_of_lt, UScalar.coe_max]
    · simp_all [show k < 4 → k % 4 = k from Nat.mod_eq_of_lt]

theorem accept_step (r : Control) (streams : Streams) (dir : Direction) (maximum : U64) :
    Control.accept r dir maximum ⦃
      ControlStep r streams (.accept (direction dir) maximum.val) [] ⦄ := by
  unfold Control.accept
  split
  · rename_i closed
    simp only [WP.spec_ok, ControlStep, Bool.false_eq_true, ↓reduceIte, true_and]
    rintro ⟨_, _, step⟩
    cases step with
    | accept live _ => exact Bool.noConfusion (live.symm.trans closed)
    | stream _ _ step _ _ _ => cases step
  · rename_i live
    obtain ⟨i, search, index⟩ := TableProofs.ok_of_spec (kind_spec r dir false)
    have inside : i.val < 4 := index ▸ kind_lt r.server false dir
    simp only [search, bind_ok, edit_lane r i inside]
    change (do
      let raised ← raise (lane r i.val).accept maximum
      ok (true, { r with lanes := r.lanes.set i { lane r i.val with accept := raised } })) ⦃ _ ⦄
    rw [raise_spec, bind_ok, WP.spec_ok]
    simp only [ControlStep, ↓reduceIte]
    rw [accept_view r streams i inside]
    exact QuicStreamSpec.MachineStep.accept (m := view r streams) (dir := direction dir)
      (Bool.not_eq_true _ |>.mp live) (index.trans (peer_kind r dir))

/-- Closing always consumes the input, with a notification exactly once. -/
theorem closed_step (r : Control) (streams : Streams) :
    Control.close r ⦃ (first, next) =>
      QuicStreamSpec.MachineStep (view r streams) .closed
        (if first then [.deliver (.connectionClosed none)] else []) (view next streams) ⦄ := by
  cases h : r.closed <;> simpa [Control.close, h, view, lane, demand, initialName, WP.spec_ok] using
    (QuicStreamSpec.MachineStep.closed (m := view r streams))

/-- A trusted clock supplies elapsed milliseconds in the u64 time horizon. -/
def ClockFits (r : Control) (elapsed : U64) : Prop :=
  r.now_ms.val + elapsed.val ≤ U64.max

theorem tick_step (r : Control) (streams : Streams) (elapsed count : U64)
    (clock : ClockFits r elapsed) :
    Control.tick r elapsed count ⦃ result =>
      result.1 = true ∧ ControlStep r streams (.tick elapsed.val count.val) [] result ⦄ := by
  unfold Control.tick
  unfold ClockFits at clock
  have maxVal : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
  obtain ⟨room, sub, hroom⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := r.now_ms) (by rw [maxVal]; omega))
  rw [maxVal] at hroom
  rw [sub, bind_ok]
  have h : ¬ elapsed > room := by scalar_tac
  simp only [h, ↓reduceIte]
  obtain ⟨time, add, htime⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := r.now_ms) (y := elapsed) (by scalar_tac))
  rw [add, bind_ok]
  have taken : QuicStreamSpec.MachineStep (view r streams) (.tick elapsed.val count.val) []
      { view r streams with nowMs := r.now_ms.val + elapsed.val, ackElicitingInFlight := count.val } :=
    .tick
  simpa [WP.spec_ok, ControlStep, view, lane, initialName, demand, htime] using taken

private theorem no_max_data (m : QuicStreamSpec.Machine) (maxData : Nat)
    (disabled : m.closed = true ∨ QuicStreamSpec.bound ≤ maxData ∨
      QuicStreamSpec.total m QuicStreamSpec.released + m.connectionWindow.toNat < maxData) :
    ¬ Enabled m (.transmit (.maxData maxData)) := by
  rintro ⟨_, _, h⟩
  cases h with
  | maxData live range window =>
    exact disabled.elim (by simp [live])
      (fun failed => failed.elim (Nat.not_le_of_lt range) (Nat.not_lt_of_ge window))
  | stream live member step priority credit reserved =>
    generalize hframe : QuicStreamSpec.Frame.maxData maxData = frame at step
    cases step <;> simp [QuicStreamSpec.resetFrame] at hframe

theorem transmit_max_data_step (r : Control) (streams : Streams) (maximum released : U64)
    (total : released.val = QuicStreamSpec.total (view r streams) QuicStreamSpec.released) :
    Control.transmit_max_data r maximum released ⦃
      ControlStep r streams (.transmit (.maxData maximum.val)) [.wire (.maxData maximum.val)] ⦄ := by
  have idBound : (4611686018427387904#u64 : U64).val = QuicStreamSpec.bound := rfl
  have window : (view r streams).connectionWindow.toNat = r.config.connection_window.val := by
    change (UInt64.ofNat r.config.connection_window.val).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]; scalar_tac
  unfold Control.transmit_max_data
  rw [ID_LIMIT]
  split
  · rename_i h
    simp only [WP.spec_ok, ControlStep, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, no_max_data _ _ ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.le_equiv, idBound] at h
    exact h.elim Or.inl (fun bad => .inr (.inl bad))
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true,
      UScalar.le_equiv, idBound] at h
    have hr := saturating_sub_val maximum r.config.connection_window
    simp only [lift, bind_ok, gt_iff_lt, UScalar.lt_equiv, hr]
    split
    · rename_i insufficient
      simp only [WP.spec_ok, ControlStep, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, no_max_data _ _ (.inr (.inr ?_))⟩
      rw [window, ← total]
      omega
    · rename_i sufficient
      rw [raise_spec, bind_ok]
      have fits : maximum.val ≤ QuicStreamSpec.total (view r streams) QuicStreamSpec.released +
          (view r streams).connectionWindow.toNat := by
        rw [window, ← total]
        omega
      have taken := QuicStreamSpec.MachineStep.maxData (m := view r streams)
        (maximum := maximum.val) h.1 (Nat.lt_of_not_ge h.2) fits
      simpa [WP.spec_ok, ControlStep, view, lane, initialName, demand, UScalar.coe_max] using taken

theorem max_data_cap_spec (r : Control) (released : U64) :
    Control.max_data_cap r released ⦃ cap =>
      cap.val = min (QuicStreamSpec.bound - 1) (released.val + r.config.connection_window.val) ⦄ := by
  unfold Control.max_data_cap
  rw [ID_LIMIT]
  step as ⟨legal, value⟩
  have maximum : legal.val = QuicStreamSpec.bound - 1 := value
  have machine : legal.val ≤ UScalar.max .U64 := by
    simpa only [UScalar.max_UScalarTy_U64_eq, U64.max_eq] using legal.le_max
  simp only [lift, bind_ok, WP.spec_ok, core.cmp.impls.OrdU64.min_val,
    core.num.U64.saturating_add_val_eq]
  rw [← Nat.min_assoc, Nat.min_eq_left machine, maximum]

theorem acknowledge_max_data_step (r : Control) (streams : Streams) (maximum sentAt : U64) :
    Control.acknowledge_max_data r maximum ⦃ next =>
      QuicStreamSpec.MachineStep (view r streams) (.acknowledge sentAt.val (.maxData maximum.val))
        [] (view next streams) ⦄ := by
  cases h : r.closed <;>
    simpa [Control.acknowledge_max_data, h, raise_spec, QuicStreamSpec.acknowledge, view,
      lane, initialName, demand, UScalar.coe_max, WP.spec_ok] using
      (QuicStreamSpec.MachineStep.acknowledge
        (m := view r streams) (sentAt := sentAt.val) (f := .maxData maximum.val))

def received (frame : QuicStreamSpec.Frame) : Receive → List QuicStreamSpec.Effect
  | .Quiet => []
  | .Opened batch => (QuicStreamAdmission.ids batch).map fun id => .deliver (.opened id false)
  | .EncodingError => [.fail .encoding frame, .deliver (.connectionClosed (some .encoding))]
  | .StreamStateError => [.fail .streamState frame, .deliver (.connectionClosed (some .streamState))]
  | .StreamLimitError => [.fail .streamLimit frame, .deliver (.connectionClosed (some .streamLimit))]

private def choice (code : QuicStreamSpec.Error) : QuicStreamSpec.Choice :=
  ⟨false, false, false, false, false, none, true, code⟩

private theorem receive_transition (m : QuicStreamSpec.Machine) (f : QuicStreamSpec.Frame)
    (code : QuicStreamSpec.Error) :
    QuicStreamSpec.MachineStep m (.receive f)
      (QuicStreamSpec.input (choice code) m f).2 (QuicStreamSpec.input (choice code) m f).1 :=
  .receive (by simp [choice, QuicStreamSpec.Choice.Valid])

private theorem receive_closed (m : QuicStreamSpec.Machine) (f : QuicStreamSpec.Frame)
    (h : m.closed = true) : QuicStreamSpec.MachineStep m (.receive f) [] m := by
  simpa [QuicStreamSpec.input, h] using receive_transition m f .encoding

private theorem receive_error (m : QuicStreamSpec.Machine) (f : QuicStreamSpec.Frame)
    (code : QuicStreamSpec.Error) (live : m.closed = false)
    (error : QuicStreamSpec.receiveFrame (choice code) m f = .error code) :
    QuicStreamSpec.MachineStep m (.receive f)
      [.fail code f, .deliver (.connectionClosed (some code))] { m with closed := true } := by
  have taken := receive_transition m f code
  simp only [QuicStreamSpec.input, live, Bool.false_eq_true, ↓reduceIte, error] at taken
  have same : QuicStreamSpec.closeCodeFor (choice code) m f code = code := by
    unfold QuicStreamSpec.closeCodeFor
    split <;> rfl
  have report : (choice code).reportFinalSize = true := rfl
  simpa [QuicStreamSpec.closeWith, same, report] using taken

private theorem receive_ok (m : QuicStreamSpec.Machine) (f : QuicStreamSpec.Frame)
    (live : m.closed = false) (next : QuicStreamSpec.Machine) (out : List QuicStreamSpec.Effect)
    (h : QuicStreamSpec.receiveFrame (choice .encoding) m f = .ok (next, out)) :
    QuicStreamSpec.MachineStep m (.receive f) out next := by
  simpa [QuicStreamSpec.input, live, h] using receive_transition m f .encoding

private theorem id_bound : (4611686018427387904#u64 : U64).val = QuicStreamSpec.bound := rfl
private theorem count_bound : (1152921504606846976#u64 : U64).val = QuicStreamSpec.streamBound := rfl

private theorem known_view (r : Control) (streams : Streams) (i : Usize) (maximum : U64) :
    view { r with lanes := r.lanes.set i { lane r i.val with known := max (lane r i.val).known maximum } }
      streams = { view r streams with nameLimitKnown := fun k =>
        if k % 4 = i.val then (max ((view r streams).nameLimitKnown k) maximum.val)
        else (view r streams).nameLimitKnown k } := by
  unfold view
  simp only [initialName]
  congr 1 <;> funext k <;> by_cases hit : k % 4 = i.val
  all_goals
    first
    | simp only [set_lane, hit, ↓reduceIte]
      have same : lane r k = lane r i.val := by rw [← lane_mod r k, hit]
      simp [same, UScalar.coe_max]
    | simp_all [set_lane]

theorem acknowledge_max_streams_step (r : Control) (streams : Streams) (dir : Direction)
    (maximum sentAt : U64) :
    Control.acknowledge_max_streams r dir maximum ⦃ next =>
      QuicStreamSpec.MachineStep (view r streams)
        (.acknowledge sentAt.val (.maxStreams (direction dir) maximum.val)) [] (view next streams) ⦄ := by
  unfold Control.acknowledge_max_streams
  have step := QuicStreamSpec.MachineStep.acknowledge (m := view r streams)
    (sentAt := sentAt.val) (f := .maxStreams (direction dir) maximum.val)
  split
  · rename_i closed
    have h : (view r streams).closed = true := closed
    simpa [WP.spec_ok, QuicStreamSpec.acknowledge, h] using step
  · rename_i live
    have hl : (view r streams).closed = false := Bool.not_eq_true _ |>.mp live
    obtain ⟨i, search, index⟩ := TableProofs.ok_of_spec (kind_spec r dir false)
    have inside : i.val < 4 := index ▸ kind_lt r.server false dir
    simp only [search, bind_ok, edit_lane r i inside]
    change (do
      let raised ← raise (lane r i.val).known maximum
      ok { r with lanes := r.lanes.set i { lane r i.val with known := raised } }) ⦃ _ ⦄
    rw [raise_spec, bind_ok, WP.spec_ok, known_view]
    simp only [QuicStreamSpec.acknowledge, hl, Bool.false_eq_true, ↓reduceIte] at step
    have hc : r.closed = false := hl
    simpa only [index, name_selector, view, hc] using step

private theorem name_limit_view (r : Control) (streams : Streams) (i : Usize) (limit : U64) :
    view { r with lanes := r.lanes.set i { lane r i.val with names :=
      { (lane r i.val).names with limit } } } streams =
      { view r streams with nameLimit := fun k =>
        if (k < 4 ∨ (k % 2 == 1) = r.server) ∧ k % 4 = i.val then limit.val
        else (view r streams).nameLimit k } := by
  unfold view
  simp only [initialName]
  congr 1 <;> funext k <;> by_cases hit : k % 4 = i.val
  all_goals
    first
    | simp only [set_lane, hit, ↓reduceIte]
      have same : lane r k = lane r i.val := by rw [← lane_mod r k, hit]
      simp (config := {contextual := true}) [same]
    | simp_all [set_lane]

/-- RFC 9000 sections 4.6 and 19.11: what refuses a MAX_STREAMS of type `k`. -/
private theorem no_max_streams (m : QuicStreamSpec.Machine) (dir : Direction) (maximum k : Nat)
    (peerKind : k = (if m.server then 0 else 1) + (if direction dir = .uni then 2 else 0))
    (disabled : m.closed = true ∨ QuicStreamSpec.streamBound < maximum ∨
      m.acceptLimit k < maximum ∨
      m.localParameters.liveCapacity k < QuicStreamSpec.LiveRows m k + (maximum - m.nextNames k)) :
    ¬ Enabled m (.transmit (.maxStreams (direction dir) maximum)) := by
  rintro ⟨_, _, h⟩
  cases h with
  | maxStreams live kind range accepted room =>
    have same := kind.trans peerKind.symm
    subst same
    rcases disabled with closed | large | refused | full
    · simp [live] at closed
    · exact Nat.not_lt_of_ge range large
    · exact Nat.not_lt_of_ge accepted refused
    · exact Nat.not_lt_of_ge room full
  | stream live member step priority credit reserved =>
    generalize hframe : QuicStreamSpec.Frame.maxStreams (direction dir) maximum = frame at step
    cases step <;> simp [QuicStreamSpec.resetFrame] at hframe

/-- RFC 9000 sections 4.6 and 19.11: MAX_STREAMS is authorized exactly when
the spec's step is enabled. `live` is the row owner's count of live rows of
the type the frame is for. -/
theorem transmit_max_streams_step (r : Control) (streams : Streams) (dir : Direction)
    (maximum live : U64) (names : QuicStreamSpec.Names (view r streams))
    (rows : live.val = QuicStreamSpec.LiveRows (view r streams) (kind r.server false dir)) :
    Control.transmit_max_streams r dir maximum live ⦃
      ControlStep r streams (.transmit (.maxStreams (direction dir) maximum.val))
        [.wire (.maxStreams (direction dir) maximum.val)] ⦄ := by
  have peerKind := peer_kind r dir
  unfold Control.transmit_max_streams
  split
  · rename_i closed
    rw [WP.spec_ok]
    exact ⟨rfl, no_max_streams (view r streams) dir _ _ peerKind (.inl closed)⟩
  · rename_i live'
    obtain ⟨i, search, index⟩ := TableProofs.ok_of_spec (kind_spec r dir false)
    have inside : i.val < 4 := index ▸ kind_lt r.server false dir
    rw [← index] at rows peerKind
    have acceptView : (view r streams).acceptLimit i.val = (lane r i.val).accept.val := by
      simp [view, inside]
    have nextView : (view r streams).nextNames i.val = (lane r i.val).names.next.val := by
      simp [view, inside]
    have capacityView :
        (view r streams).localParameters.liveCapacity i.val = (capacityRow r.config i.val).val := rfl
    simp only [search, bind_ok, read_lane r i inside]
    split
    · rename_i above
      rw [WP.spec_ok]
      refine ⟨rfl, no_max_streams (view r streams) dir _ _ peerKind (.inr (.inr (.inl ?_)))⟩
      rw [acceptView]
      scalar_tac
    · rename_i within
      have accepted : maximum.val ≤ (view r streams).acceptLimit i.val := by
        rw [acceptView]
        scalar_tac
      simp only [read_capacity r.config i inside, bind_ok]
      split
      · rename_i full
        rw [WP.spec_ok]
        refine ⟨rfl, no_max_streams (view r streams) dir _ _ peerKind (.inr (.inr (.inr ?_)))⟩
        rw [capacityView, ← rows]
        have : (capacityRow r.config i.val).val < live.val := by scalar_tac
        omega
      · rename_i fitsRows
        have fitsRows' : live.val ≤ (capacityRow r.config i.val).val := by scalar_tac
        have wanted := saturating_sub_val maximum (lane r i.val).names.next
        obtain ⟨free, freeRun, freeVal⟩ := TableProofs.ok_of_spec
          (U64.sub_spec (x := capacityRow r.config i.val) (y := live) (by scalar_tac))
        simp only [lift, bind_ok, freeRun]
        split
        · rename_i short
          rw [WP.spec_ok]
          refine ⟨rfl, no_max_streams (view r streams) dir _ _ peerKind (.inr (.inr (.inr ?_)))⟩
          rw [capacityView, ← rows, nextView]
          have : free.val < maximum.val - (lane r i.val).names.next.val := by
            rw [← wanted]
            scalar_tac
          omega
        · rename_i enough
          have room : QuicStreamSpec.LiveRows (view r streams) i.val +
              (maximum.val - (view r streams).nextNames i.val) ≤
                (view r streams).localParameters.liveCapacity i.val := by
            rw [capacityView, ← rows, nextView]
            have : maximum.val - (lane r i.val).names.next.val ≤ free.val := by
              rw [← wanted]
              scalar_tac
            omega
          have legal : QuicStreamAdmission.Legal (lane r i.val).names := by
            simpa [view, inside, QuicStreamAdmission.Legal] using names.limits i.val inside
          simp only [edit_lane r i inside, bind_ok]
          change (do
            let (taken, updated) ← Names.extend (lane r i.val).names maximum
            ok (taken, { r with lanes := r.lanes.set i { lane r i.val with names := updated } })) ⦃ _ ⦄
          apply WP.spec_bind (QuicStreamAdmission.extend_spec _ _ legal)
          rintro ⟨taken, updated⟩ ⟨permitted, unchanged, mark, limit, _⟩
          change ok (taken, { r with lanes := r.lanes.set i { lane r i.val with names := updated } }) ⦃ _ ⦄
          rw [WP.spec_ok]
          cases taken
          · have equal := unchanged rfl
            have same : r.lanes.set i (lane r i.val) = r.lanes := by
              simpa [lane, Nat.mod_eq_of_lt inside] using
                Array.set_getElem_eq r.lanes i (by simpa using inside)
            have tooLarge : QuicStreamSpec.streamBound < maximum.val := by
              by_contra! range
              exact Bool.noConfusion (permitted.mpr range)
            have laneSame : { lane r i.val with names := updated } = lane r i.val := by rw [equal]
            simp only [ControlStep, Bool.false_eq_true, ↓reduceIte, laneSame, same]
            exact ⟨trivial, no_max_streams (view r streams) dir _ _ peerKind (.inr (.inl tooLarge))⟩
          · have range := permitted.mp rfl
            have eqNames : updated = { (lane r i.val).names with limit := updated.limit } := by
              cases updated
              simp_all
            simp only [ControlStep, ↓reduceIte]
            rw [eqNames, name_limit_view]
            have hl : (view r streams).closed = false := Bool.not_eq_true _ |>.mp live'
            have step := QuicStreamSpec.MachineStep.maxStreams (m := view r streams)
              (dir := direction dir) (maximum := maximum.val) hl peerKind range accepted room
            have updatedLimit :
                updated.limit.val = max ((view r streams).nameLimit i.val) maximum.val := by
              simpa [view, inside] using limit rfl
            have select : ∀ k, ((k < 4 ∨ (k % 2 == 1) = r.server) ∧ k % 4 = i.val) ↔ k = i.val := by
              intro k
              constructor
              · rintro ⟨h | own, hit⟩
                · omega
                · have selected := (name_selector r.server false dir k).mp (hit.trans index)
                  simp [own] at selected
              · intro h
                subst k
                simp [inside, Nat.mod_eq_of_lt inside]
            simpa only [select, updatedLimit] using step

theorem receive_max_data_step (r : Control) (streams : Streams) (maximum : U64) :
    Control.impl.receive_max_data r maximum ⦃ (out, next) =>
      QuicStreamSpec.MachineStep (view r streams) (.receive (.maxData maximum.val))
        (received (.maxData maximum.val) out) (view next streams) ⦄ := by
  unfold Control.impl.receive_max_data
  rw [ID_LIMIT]
  split
  · rw [WP.spec_ok]
    exact receive_closed (view r streams) (.maxData maximum.val) ‹r.closed = true›
  · rename_i live
    have hl : (view r streams).closed = false := Bool.not_eq_true _ |>.mp live
    split
    · rename_i range
      have h : QuicStreamSpec.bound ≤ maximum.val := by
        simpa only [UScalar.le_equiv, id_bound] using range
      have step := receive_error (view r streams) (.maxData maximum.val) .encoding hl
        (by simp [QuicStreamSpec.receiveFrame, h])
      simpa [Control.encoding_error, WP.spec_ok, received, view, lane, initialName, demand] using step
    · rename_i range
      have h : ¬ QuicStreamSpec.bound ≤ maximum.val := by
        simpa only [UScalar.le_equiv, id_bound] using range
      rw [raise_spec, bind_ok]
      have step := receive_ok (view r streams) (.maxData maximum.val) hl
        { view r streams with peerMaxData := max r.peer_max_data.val maximum.val } []
        (by simp [QuicStreamSpec.receiveFrame, h, view])
      simpa [WP.spec_ok, received, view, lane, initialName, demand, UScalar.coe_max] using step

theorem receive_max_streams_step (r : Control) (streams : Streams) (dir : Direction)
    (maximum : U64) :
    Control.receive_max_streams r dir maximum ⦃ (out, next) =>
      QuicStreamSpec.MachineStep (view r streams) (.receive (.maxStreams (direction dir) maximum.val))
        (received (.maxStreams (direction dir) maximum.val) out) (view next streams) ⦄ := by
  unfold Control.receive_max_streams
  rw [COUNT_LIMIT]
  let m := view r streams
  let f := QuicStreamSpec.Frame.maxStreams (direction dir) maximum.val
  split
  · rw [WP.spec_ok]
    exact receive_closed m f ‹r.closed = true›
  · rename_i live
    have hl : m.closed = false := Bool.not_eq_true _ |>.mp live
    split
    · rename_i range
      have h : QuicStreamSpec.streamBound < maximum.val := by
        simpa only [UScalar.lt_equiv, count_bound] using range
      have step := receive_error m f .encoding hl (by simp [f, QuicStreamSpec.receiveFrame, h])
      simpa [Control.encoding_error, WP.spec_ok, received, m, f, view, lane, initialName, demand] using step
    · rename_i range
      have h : ¬ QuicStreamSpec.streamBound < maximum.val := by
        simpa only [UScalar.lt_equiv, count_bound] using range
      obtain ⟨i, search, index⟩ := TableProofs.ok_of_spec (kind_spec r dir true)
      have inside : i.val < 4 := index ▸ kind_lt r.server true dir
      simp only [search, bind_ok, edit_lane r i inside]
      change (do
        let limit ← raise (lane r i.val).names.limit maximum
        ok (Receive.Quiet, { r with lanes := r.lanes.set i { lane r i.val with names :=
          { (lane r i.val).names with limit } } })) ⦃ _ ⦄
      rw [raise_spec, bind_ok, WP.spec_ok]
      change QuicStreamSpec.MachineStep m (.receive f) []
        (view { r with lanes := r.lanes.set i { lane r i.val with names :=
          { (lane r i.val).names with limit := max (lane r i.val).names.limit maximum } } } streams)
      rw [name_limit_view]
      have own : ∀ k, k % 4 = i.val → (k % 2 == 1) = r.server := by
        intro k hit
        simpa using ((name_selector r.server true dir k).mp (hit.trans index)).2
      have filter : ∀ k, ((k < 4 ∨ (k % 2 == 1) = r.server) ∧ k % 4 = i.val) ↔ k % 4 = i.val :=
        fun k => ⟨And.right, fun hit => ⟨.inr (own k hit), hit⟩⟩
      suffices eq : (fun k =>
        if (k < 4 ∨ (k % 2 == 1) = r.server) ∧ k % 4 = i.val
        then ((max (lane r i.val).names.limit maximum : U64).val) else m.nameLimit k) =
        QuicStreamSpec.raiseOwnLimit m (direction dir) maximum.val by
        change QuicStreamSpec.MachineStep m (.receive f) [] _
        rw [eq]
        exact receive_ok m f hl _ [] (by simp [f, m, QuicStreamSpec.receiveFrame, h])
      funext k
      have test : (((k % 4 ≥ 2) ↔ direction dir = .uni) ∧ ((k % 2 == 1) == m.server) = true) ↔
          k % 4 = i.val := by simp only [m, view, index, name_selector]
      simp only [filter, QuicStreamSpec.raiseOwnLimit, test]
      by_cases hit : k % 4 = i.val
      · have same : lane r k = lane r i.val := by rw [← lane_mod r k, hit]
        simp [m, view, hit, own k hit, same, UScalar.coe_max]
      · simp [hit]

theorem receive_data_blocked_step (r : Control) (streams : Streams) (maximum : U64) :
    Control.receive_data_blocked r maximum ⦃ (out, next) =>
      QuicStreamSpec.MachineStep (view r streams) (.receive (.dataBlocked maximum.val))
        (received (.dataBlocked maximum.val) out) (view next streams) ⦄ := by
  unfold Control.receive_data_blocked
  rw [ID_LIMIT]
  split
  · rw [WP.spec_ok]
    exact receive_closed (view r streams) (.dataBlocked maximum.val) ‹r.closed = true›
  · rename_i live
    have hl : (view r streams).closed = false := Bool.not_eq_true _ |>.mp live
    split
    · rename_i range
      have h : QuicStreamSpec.bound ≤ maximum.val := by
        simpa only [UScalar.le_equiv, id_bound] using range
      have step := receive_error (view r streams) (.dataBlocked maximum.val) .encoding hl
        (by simp [QuicStreamSpec.receiveFrame, h])
      simpa [Control.encoding_error, WP.spec_ok, received, view, lane, initialName, demand] using step
    · rename_i range
      have h : ¬ QuicStreamSpec.bound ≤ maximum.val := by
        simpa only [UScalar.le_equiv, id_bound] using range
      rw [WP.spec_ok]
      exact receive_ok (view r streams) (.dataBlocked maximum.val) hl (view r streams) []
        (by simp [QuicStreamSpec.receiveFrame, h])

theorem receive_streams_blocked_step (r : Control) (streams : Streams) (dir : Direction)
    (maximum : U64) :
    Control.receive_streams_blocked r maximum ⦃ (out, next) =>
      QuicStreamSpec.MachineStep (view r streams) (.receive (.streamsBlocked (direction dir) maximum.val))
        (received (.streamsBlocked (direction dir) maximum.val) out) (view next streams) ⦄ := by
  unfold Control.receive_streams_blocked
  rw [COUNT_LIMIT]
  split
  · rw [WP.spec_ok]
    exact receive_closed (view r streams) (.streamsBlocked (direction dir) maximum.val) ‹r.closed = true›
  · rename_i live
    have hl : (view r streams).closed = false := Bool.not_eq_true _ |>.mp live
    split
    · rename_i range
      have h : QuicStreamSpec.streamBound < maximum.val := by
        simpa only [UScalar.lt_equiv, count_bound] using range
      have step := receive_error (view r streams) (.streamsBlocked (direction dir) maximum.val)
        .encoding hl (by simp [QuicStreamSpec.receiveFrame, h])
      simpa [Control.encoding_error, WP.spec_ok, received, view, lane, initialName, demand] using step
    · rename_i range
      have h : ¬ QuicStreamSpec.streamBound < maximum.val := by
        simpa only [UScalar.lt_equiv, count_bound] using range
      rw [WP.spec_ok]
      exact receive_ok (view r streams) (.streamsBlocked (direction dir) maximum.val) hl
        (view r streams) [] (by simp [QuicStreamSpec.receiveFrame, h])

private theorem no_streams_blocked (m : QuicStreamSpec.Machine) (dir : Direction) (limit : Nat)
    (disabled : ¬ (m.closed = false ∧ m.nextNames (QuicStreamAdmission.localKind m dir) =
      m.nameLimit (QuicStreamAdmission.localKind m dir) ∧
      limit = m.nameLimit (QuicStreamAdmission.localKind m dir) ∧
      m.openDemand (direction dir) = true)) :
    ¬ Enabled m (.transmit (.streamsBlocked (direction dir) limit)) := by
  rintro ⟨_, _, h⟩
  cases h with
  | streamsBlocked live kindEq atLimit waiting =>
    apply disabled
    refine ⟨live, ?_, ?_, waiting⟩ <;>
      rw [QuicStreamAdmission.localKind, ← kindEq]
    exact atLimit
  | stream live member step priority credit reserved =>
    generalize hframe : QuicStreamSpec.Frame.streamsBlocked (direction dir) limit = frame at step
    cases step <;> simp [QuicStreamSpec.resetFrame] at hframe

private theorem read_demand (r : Control) (dir : Direction) :
    Array.index_usize r.open_demand (dirIndex dir) =
      ok (demand r.open_demand (direction dir)) := by
  have inside : (dirIndex dir).val < (2#usize : Usize).val := by cases dir <;> decide
  simp [demand, Array.index_usize, List.getElem?_eq_getElem (idx_lt r.open_demand _ inside),
    direction_index]

theorem transmit_streams_blocked_step (r : Control) (streams : Streams) (dir : Direction)
    (limit : U64) :
    Control.transmit_streams_blocked r dir limit ⦃ taken =>
      ControlStep r streams (.transmit (.streamsBlocked (direction dir) limit.val))
        [.wire (.streamsBlocked (direction dir) limit.val)] (taken, r) ⦄ := by
  unfold Control.transmit_streams_blocked
  let m := view r streams
  split
  · rename_i closed
    simp only [WP.spec_ok, ControlStep, Bool.false_eq_true, ↓reduceIte, true_and]
    exact no_streams_blocked m dir limit.val (fun h => Bool.noConfusion (h.1.symm.trans closed))
  · rename_i live
    have hl : m.closed = false := Bool.not_eq_true _ |>.mp live
    obtain ⟨i, search, index⟩ := TableProofs.ok_of_spec (kind_spec r dir true)
    have inside : i.val < 4 := index ▸ kind_lt r.server true dir
    simp only [search, bind_ok, read_lane r i inside, dir_index, read_demand, WP.spec_ok]
    have ki : i.val = QuicStreamAdmission.localKind m dir := index.trans (local_kind r dir)
    have mark : m.nextNames i.val = (lane r i.val).names.next.val := by simp [m, view, inside]
    have credit : m.nameLimit i.val = (lane r i.val).names.limit.val := by simp [m, view, inside]
    change ControlStep r streams _ _ (_, r)
    unfold ControlStep
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have atLimit : m.nextNames i.val = m.nameLimit i.val := by rw [mark, credit, h.1.1]
      have same : limit.val = m.nameLimit i.val := by rw [credit, h.1.2]
      rw [same]
      exact QuicStreamSpec.MachineStep.streamsBlocked (m := m) (dir := direction dir)
        hl ki atLimit h.2
    · rename_i blocked
      refine ⟨rfl, no_streams_blocked m dir limit.val ?_⟩
      intro h
      rw [← ki, mark, credit] at h
      apply blocked
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨UScalar.eq_of_val_eq h.2.1, UScalar.eq_of_val_eq h.2.2.1⟩, h.2.2.2⟩

private theorem set_self (r : Control) (i : Usize) (inside : i.val < 4) :
    r.lanes.set i (lane r i.val) = r.lanes := by
  simpa [lane, Nat.mod_eq_of_lt inside] using
    Array.set_getElem_eq r.lanes i (by simpa using inside)

private theorem names_rep (r : Control) (streams : Streams) (i : Nat) (inside : i < 4) :
    QuicStreamAdmission.NamesRep (lane r i).names (view r streams) i := by
  simp [QuicStreamAdmission.NamesRep, view, inside]

private theorem advance_view (r : Control) (before : Streams) (i : Usize)
    (inside : i.val < 4) (mark : U64) (after : Streams) :
    view { r with lanes := r.lanes.set i { lane r i.val with names :=
      { (lane r i.val).names with next := mark } } } after =
      { view r before with
        streams := after
        nextNames := fun k => if k = i.val then mark.val else (view r before).nextNames k } := by
  unfold view
  simp only [initialName]
  congr 1 <;> funext k <;> by_cases hit : k % 4 = i.val
  all_goals
    first
    | simp only [set_lane, hit, ↓reduceIte]
      have same : lane r k = lane r i.val := by rw [← lane_mod r k, hit]
      have select : k < 4 ↔ k = i.val := by omega
      simp (config := {contextual := true}) [same, select]
    | have ne : k ≠ i.val := by omega
      simp [set_lane, hit, ne]

private theorem advance_directory (r : Control) (streams : Streams) (i : Usize)
    (inside : i.val < 4) (id mark : U64) (kindEq : id.val % 4 = i.val)
    (advanced : mark.val = max ((view r streams).nextNames i.val) (id.val / 4 + 1)) :
    view { r with lanes := r.lanes.set i { lane r i.val with names :=
      { (lane r i.val).names with next := mark } } }
      (QuicStreamSpec.openThrough (view r streams) id.val).streams =
      QuicStreamSpec.openThrough (view r streams) id.val := by
  rw [advance_view r streams i inside mark]
  simp (config := {contextual := true}) [QuicStreamSpec.openThrough, kindEq, Admission.advance, advanced]

/-- Open advances exactly the selected lane and starts the named stream.
The stream directory receives the new initial row through the open result. -/
theorem open_step (r : Control) (streams : Streams) (dir : Direction)
    (names : QuicStreamSpec.Names (view r streams)) :
    Control.open r dir ⦃ (out, next) =>
      match out with
      | .Closed => next = r ∧ ¬ Enabled (view r streams) (.open (direction dir))
      | .Blocked limit =>
        QuicStreamSpec.MachineStep (view r streams) (.open (direction dir))
          [.wire (.streamsBlocked (direction dir) limit.val), .deliver (.blocked (direction dir))]
          (view next streams)
      | .Opened id =>
        QuicStreamSpec.MachineStep (view r streams) (.open (direction dir)) [.deliver (.opened id.val true)]
          (view next (QuicStreamSpec.openThrough (view r streams) id.val).streams) ⦄ := by
  let m := view r streams
  unfold Control.open
  obtain ⟨i, search, index⟩ := TableProofs.ok_of_spec (kind_spec r dir true)
  have inside : i.val < 4 := index ▸ kind_lt r.server true dir
  have insideDir : (dirIndex dir).val < (2#usize : Usize).val := by cases dir <;> decide
  have rep := names_rep r streams i.val inside
  have legal : QuicStreamAdmission.Legal (lane r i.val).names := by
    simpa only [QuicStreamAdmission.Legal, rep.1, rep.2] using names.limits i.val inside
  have ki : i.val = QuicStreamAdmission.localKind m dir := index.trans (local_kind r dir)
  simp only [search, bind_ok, dir_index, edit_lane r i inside]
  change (do
    let result ← Names.open (lane r i.val).names r.server r.closed dir
    let lanes := r.lanes.set i { lane r i.val with names := result.2 }
    match result.1 with
    | .Opened _ =>
      let flags ← Array.update r.open_demand (dirIndex dir) false
      ok (result.1, { r with lanes, open_demand := flags })
    | .Blocked _ =>
      let flags ← Array.update r.open_demand (dirIndex dir) true
      ok (result.1, { r with lanes, open_demand := flags })
    | .Closed => ok (.Closed, { r with lanes })) ⦃ _ ⦄
  apply WP.spec_bind (QuicStreamAdmission.open_spec _ _ _ _ legal)
  rintro ⟨out, updated⟩ ⟨sameLimit, _, outcome⟩
  cases out with
  | Closed =>
    obtain ⟨closed, equal⟩ := outcome
    have laneSame : { lane r i.val with names := updated } = lane r i.val := by rw [equal]
    simp only [WP.spec_ok, laneSame, set_self r i inside]
    exact ⟨rfl, fun ⟨_, _, h⟩ => QuicStreamSpec.closed_no_open closed h⟩
  | Blocked limit =>
    obtain ⟨live, blocked, rfl, equal⟩ := outcome
    have laneSame : { lane r i.val with names := updated } = lane r i.val := by rw [equal]
    have exhausted : m.nameLimit i.val ≤ m.nextNames i.val := by
      simpa only [rep.1, rep.2] using blocked
    have took := QuicStreamSpec.MachineStep.blocked (m := m) (dir := direction dir)
      live ki exhausted
    simp only [WP.spec_ok, update_eq r.open_demand _ true insideDir, bind_ok, laneSame,
      set_self r i inside]
    change QuicStreamSpec.MachineStep m (.open (direction dir))
      [.wire (.streamsBlocked (direction dir) (lane r i.val).names.limit.val),
        .deliver (.blocked (direction dir))]
      { m with openDemand := demand (r.open_demand.set (dirIndex dir) true) }
    rw [rep.2, set_demand]
    exact took
  | Opened id =>
    obtain ⟨live, free, advanced, issued⟩ := outcome
    have credit : m.nextNames i.val < m.nameLimit i.val := by
      simpa only [rep.1, rep.2] using free
    have idEq : id.val = 4 * m.nextNames i.val + i.val := by
      calc
        id.val = 4 * (lane r i.val).names.next.val + QuicStreamAdmission.localKind m dir := issued
        _ = _ := by rw [rep.1, ← ki]
    have kindEq : id.val % 4 = i.val := by omega
    have sequence : id.val / 4 = m.nextNames i.val := by omega
    have advanced' : updated.next.val = max (m.nextNames i.val) (id.val / 4 + 1) := by
      rw [sequence, advanced, rep.1, Nat.max_eq_right (by omega)]
    have eqNames : updated = { (lane r i.val).names with next := updated.next } := by
      cases updated
      simp_all
    have took := QuicStreamSpec.MachineStep.open (m := m) (dir := direction dir)
      live ki ⟨credit, lt_of_lt_of_le credit (names.limits i.val inside).2⟩ idEq
    simp only [WP.spec_ok, update_eq r.open_demand _ false insideDir, bind_ok]
    change QuicStreamSpec.MachineStep m (.open (direction dir)) [.deliver (.opened id.val true)]
      { view { r with lanes := r.lanes.set i { lane r i.val with names := updated } }
          (QuicStreamSpec.openThrough m id.val).streams with
        openDemand := demand (r.open_demand.set (dirIndex dir) false) }
    rw [eqNames, advance_directory r streams i inside id _ kindEq advanced', set_demand]
    exact took

/-- RFC 9000 sections 4.5 and 19.13 with this engine's choices: a
STREAM_DATA_BLOCKED frame on a retired name is ignored; on any other name the
outcome is `prepare`'s. -/
private theorem receive_stream_data_blocked_frame (m : QuicStreamSpec.Machine) (id limit : Nat)
    (code : QuicStreamSpec.Error) (inRange : ¬ QuicStreamSpec.bound ≤ limit) :
    QuicStreamSpec.receiveFrame (choice code) m (.streamDataBlocked id limit) =
      if QuicStreamSpec.RetiredName m id false then .ok (m, []) else
      match QuicStreamSpec.prepare m id false with
      | .error err => .error err
      | .ok (next, _, events) => .ok (next, events) := by
  by_cases retired : QuicStreamSpec.RetiredName m id false
  · simp [QuicStreamSpec.receiveFrame, choice, inRange, retired]
  · simp [QuicStreamSpec.receiveFrame, choice, inRange, retired]
    cases h : QuicStreamSpec.prepare m id false <;> rfl

theorem receive_stream_data_blocked_step (r : Control) (streams : Streams) (id maximum : U64)
    (names : QuicStreamSpec.Names (view r streams)) :
    Control.receive_stream_data_blocked r id maximum ⦃ (out, next) =>
      let frame := QuicStreamSpec.Frame.streamDataBlocked id.val maximum.val
      let after := match out with
        | .Opened _ => (QuicStreamSpec.openThrough (view r streams) id.val).streams
        | _ => streams
      QuicStreamSpec.MachineStep (view r streams) (.receive frame) (received frame out)
        (view next after) ⦄ := by
  let m := view r streams
  let f := QuicStreamSpec.Frame.streamDataBlocked id.val maximum.val
  have frame : f = .streamDataBlocked id.val maximum.val := rfl
  unfold Control.receive_stream_data_blocked
  rw [ID_LIMIT]
  split
  · rw [WP.spec_ok]
    exact receive_closed m f ‹r.closed = true›
  · rename_i live
    have hl : m.closed = false := Bool.not_eq_true _ |>.mp live
    split
    · rename_i range
      have h : QuicStreamSpec.bound ≤ maximum.val := by
        simpa only [UScalar.le_equiv, id_bound] using range
      have step := receive_error m f .encoding hl (by simp [f, QuicStreamSpec.receiveFrame, h])
      simpa [Control.encoding_error, WP.spec_ok, received, f, m, view, lane, initialName, demand] using step
    · rename_i range
      have h : ¬ QuicStreamSpec.bound ≤ maximum.val := by
        simpa only [UScalar.le_equiv, id_bound] using range
      obtain ⟨low, rlow, hlv⟩ := TableProofs.ok_of_spec
        (U64.rem_spec id (y := 4#u64) (by decide))
      obtain ⟨i, ri, hiv⟩ := TableProofs.ok_of_spec
        (UScalar.cast_inBounds_spec .Usize low (by scalar_tac))
      have index : i.val = id.val % 4 := by scalar_tac
      have inside : i.val < 4 := by omega
      have rep : QuicStreamAdmission.NamesRep (lane r i.val).names m (id.val % 4) := by
        simpa only [← index] using names_rep r streams i.val inside
      simp only [rlow, bind_ok, ri, read_lane r i inside]
      apply WP.spec_bind (QuicStreamAdmission.prepare_spec _ m id false names rep)
      intro p prepared
      cases p with
      | Existing =>
        rw [WP.spec_ok]
        rcases prepared.2 with ⟨_, row, planned⟩ | retired
        · have active : ¬ QuicStreamSpec.RetiredName m id.val false := fun retired => by
            simp [retired.2.2.2] at row
          exact receive_ok m f hl m []
            (by rw [frame, receive_stream_data_blocked_frame _ _ _ _ h, ite_eq_right active, planned])
        · exact receive_ok m f hl m []
            (by rw [frame, receive_stream_data_blocked_frame _ _ _ _ h, ite_eq_left retired])
      | New batch =>
        obtain ⟨active, last, within, _, lower, _, planned⟩ := prepared
        have validId : id.val < QuicStreamSpec.bound := last ▸ within
        obtain ⟨ord, divided, hov⟩ := TableProofs.ok_of_spec (U64.div_spec id (y := 4#u64) (by decide))
        have small : ord.val < 2 ^ 60 := by
          have bound : id.val < 2 ^ 62 := validId
          scalar_tac
        obtain ⟨mark, advanced, hmv⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := ord) (y := 1#u64) (by scalar_tac))
        simp only [divided, bind_ok, advanced, edit_lane r i inside]
        let next := QuicStreamSpec.openThrough m id.val
        change ok (Receive.Opened batch, { r with lanes := r.lanes.set i { lane r i.val with names :=
          { (lane r i.val).names with next := mark } } }) ⦃ _ ⦄
        rw [WP.spec_ok]
        change QuicStreamSpec.MachineStep m (.receive f) (received f (.Opened batch))
          (view { r with lanes := r.lanes.set i { lane r i.val with names :=
            { (lane r i.val).names with next := mark } } } next.streams)
        have markEq : mark.val = max (m.nextNames i.val) (id.val / 4 + 1) := by
          rw [← index] at lower
          rw [Nat.max_eq_right (by omega)]
          scalar_tac
        rw [advance_directory r streams i inside id mark index.symm markEq]
        exact receive_ok m f hl next (received f (.Opened batch))
          (by rw [frame, receive_stream_data_blocked_frame _ _ _ _ h, ite_eq_right active, planned]; rfl)
      | Encoding =>
        have step := receive_error m f .encoding hl
          (by rw [frame, receive_stream_data_blocked_frame _ _ _ _ h, ite_eq_right prepared.1, prepared.2])
        simpa [Control.encoding_error, WP.spec_ok, received, f, m, view, lane, initialName, demand] using step
      | StreamState =>
        have step := receive_error m f .streamState hl
          (by rw [frame, receive_stream_data_blocked_frame _ _ _ _ h, ite_eq_right prepared.1, prepared.2])
        simpa [WP.spec_ok, received, f, m, view, lane, initialName, demand] using step
      | StreamLimit =>
        have step := receive_error m f .streamLimit hl
          (by rw [frame, receive_stream_data_blocked_frame _ _ _ _ h, ite_eq_right prepared.1, prepared.2])
        simpa [WP.spec_ok, received, f, m, view, lane, initialName, demand] using step

theorem initial_limits_spec (r : Control) (streams : Streams) (id : U64) :
    Control.initial_limits r id ⦃ limits =>
      limits.send.val = QuicStreamSpec.initialSendLimit (view r streams) id.val ∧
      limits.receive.val = QuicStreamSpec.initialReceiveLimit (view r streams) id.val ∧
      UInt64.ofNat limits.window.val = (QuicStreamSpec.initial (view r streams) id.val).receiveWindow ⦄ := by
  unfold Control.initial_limits
  obtain ⟨role, parity, roleVal⟩ := TableProofs.ok_of_spec
    (U64.rem_spec id (y := 2#u64) (by decide))
  obtain ⟨row, kind, rowVal⟩ := TableProofs.ok_of_spec
    (U64.rem_spec id (y := 4#u64) (by decide))
  have hrole : role = 1#u64 ↔ id.val % 2 = 1 := by
    constructor
    · intro eq
      simpa [eq] using roleVal.symm
    · intro eq
      exact UScalar.eq_of_val_eq (roleVal.trans eq)
  have hrow : row ≥ 2#u64 ↔ id.val % 4 ≥ 2 := by
    simp only [ge_iff_le, UScalar.le_equiv, rowVal]
    rfl
  have isOwn : (role = 1#u64 ↔ r.server = true) ↔ (id.val % 2 == 1) = r.server := by
    cases r.server <;> simp [hrole]
  simp only [parity, kind, bind_ok, hrow, eq_iff_iff, isOwn]
  by_cases direction : id.val % 4 ≥ 2 <;>
    by_cases own : (id.val % 2 == 1) = r.server <;>
    simp [direction, own, WP.spec_ok, QuicStreamSpec.initial, QuicStreamSpec.initialSendLimit,
      QuicStreamSpec.initialReceiveLimit, QuicStreamSpec.Local, view, parameters, localParameters]

#print axioms starts
#print axioms open_step
#print axioms cancel_open_step
#print axioms accept_step
#print axioms tick_step
#print axioms closed_step
#print axioms transmit_max_data_step
#print axioms max_data_cap_spec
#print axioms transmit_max_streams_step
#print axioms transmit_streams_blocked_step
#print axioms receive_max_data_step
#print axioms receive_max_streams_step
#print axioms receive_data_blocked_step
#print axioms receive_streams_blocked_step
#print axioms receive_stream_data_blocked_step
#print axioms acknowledge_max_data_step
#print axioms acknowledge_max_streams_step
#print axioms initial_limits_spec

end QuicStreamControl
