module
public import QuicStreamControl
import Table
import all Aeneas.Std.Slice
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape (read_varint read_varint_loop)
open fictionet_engine_quic_shape.stream
open fictionet_engine_quic_shape.stream.control
open QuicStreamControl

namespace QuicStreamControlWitness

def offered : Parameters := ⟨8192#u64, 256#u64, 512#u64, 1024#u64, 4#u64, 0#u64⟩
def peer : Parameters := ⟨2048#u64, 128#u64, 64#u64, 32#u64, 0#u64, 0#u64⟩

def initialLane (credit : U64) : Lane := ⟨⟨0#u64, credit⟩, credit, credit⟩

def settings : Config := ⟨65536#u64, 65536#u64, ⟨16#usize, 65536#usize, 16384#usize, 65536#usize⟩⟩

def fresh : Control where
  lanes := Array.make 4#usize
    [initialLane 0#u64, initialLane 4#u64, initialLane 0#u64, initialLane 0#u64]
  open_demand := Array.repeat 2#usize false
  server := false
  closed := false
  «local» := offered
  peer := peer
  peer_max_data := 2048#u64
  receive_max_data := 8192#u64
  max_data_known := 8192#u64
  now_ms := 0#u64
  in_flight := 0#u64
  blocked_period_ms := 1000#u64
  config := settings

abbrev emptyRows : Streams := fun _ => none

theorem started :
    Control.new false offered peer 1000#u64 settings = ok (some fresh) ∧
    QuicStreamSpec.Initial (view fresh emptyRows) := by
  have executed : Control.new false offered peer 1000#u64 settings = ok (some fresh) := by
    have lp : Parameters.valid offered = ok true := by
      rw [Parameters.valid, offered, ID_LIMIT, COUNT_LIMIT]
      congr 1
    have pp : Parameters.valid peer = ok true := by
      rw [Parameters.valid, peer, ID_LIMIT, COUNT_LIMIT]
      congr 1
    have interval : (1000#u64 : U64) ≠ 0#u64 := by decide
    have fits : Parameters.fits offered settings = ok true := by
      rw [Parameters.fits, SendLimits.valid]
      simp only [offered, settings, bind_ok, Bool.and_eq_true, decide_eq_true_eq,
        UScalar.lt_equiv, UScalar.le_equiv, Result.ok.injEq]
      repeat' apply And.intro <;> scalar_tac
    simp only [Control.new, lp, pp, fits, interval, bind_ok, Bool.false_eq_true, ↓reduceIte, Lane.initial]
    rfl
  refine ⟨executed, ?_⟩
  have h := starts false offered peer 1000#u64 settings
  rw [executed, WP.spec_ok] at h
  exact h.2

private theorem initial_names : QuicStreamSpec.Names (view fresh emptyRows) :=
  (QuicStreamSpec.initial_machine_bounded started.2).names

private theorem add64 (a b goal : U64) (value : a.val + b.val = goal.val) :
    a + b = ok goal := by
  obtain ⟨n, advanced, hn⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := a) (y := b) (by rw [value]; scalar_tac))
  rw [advanced, UScalar.eq_of_val_eq (hn.trans value)]

def wire : Slice U8 := Slice.from [0x15#u8, 9#u8, 0#u8] (by scalar_tac)

private theorem single_octet (buf : Slice U8) (pos : Usize) (byte : U8)
    (inside : pos.val < buf.length) (atByte : Slice.index_usize buf pos = ok byte)
    (small : byte.val < 64) :
    read_varint buf pos ⦃ out =>
      ∃ value cursor, out = some (value, cursor) ∧ value.val = byte.val ∧ cursor.val = pos.val + 1 ⦄ := by
  unfold read_varint
  dsimp only
  have begins : ¬ pos ≥ Slice.len buf := by
    have := Slice.len_val buf
    scalar_tac
  simp only [begins, ↓reduceIte, atByte, bind_ok]
  step as ⟨bits, hv⟩
  have zero : bits = 0#u8 := by
    apply UScalar.eq_of_val_eq
    simp [hv, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
  subst bits
  step as ⟨size, hs, _⟩
  have one : size = 1#usize := by
    apply UScalar.eq_of_val_eq
    have bounded : 1 < Usize.size := by scalar_tac
    simp [hs, Nat.mod_eq_of_lt bounded]
  subst size
  step as ⟨rest, hr⟩
  have room : ¬ (1#usize : Usize) > rest := by
    have := Slice.len_val buf
    scalar_tac
  have done (value : U64) : read_varint_loop buf pos 1#usize value 1#usize = ok value := by
    rw [read_varint_loop.eq_1]
    simp
  simp only [room, ↓reduceIte, lift, bind_ok, done]
  step as ⟨cursor, hc⟩
  have value : (UScalar.cast .U64 (byte &&& 63#u8)).val = byte.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, UScalar.val_and]
    change (byte.val &&& (2 ^ 6 - 1)) % 2 ^ 64 = byte.val
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
  exact ⟨_, cursor, rfl, value, by simpa using hc⟩

private theorem varint_at_one : read_varint wire 1#usize = ok (some (9#u64, 2#usize)) := by
  obtain ⟨_, made, value, cursor, rfl, hv, hc⟩ := TableProofs.ok_of_spec
    (single_octet wire 1#usize 9#u8 (by decide) rfl (by decide))
  rw [made, UScalar.eq_of_val_eq (show value.val = (9#u64 : U64).val from hv),
    UScalar.eq_of_val_eq (show cursor.val = (2#usize : Usize).val from hc)]

private theorem varint_at_two : read_varint wire 2#usize = ok (some (0#u64, 3#usize)) := by
  obtain ⟨_, made, value, cursor, rfl, hv, hc⟩ := TableProofs.ok_of_spec
    (single_octet wire 2#usize 0#u8 (by decide) rfl (by decide))
  rw [made, UScalar.eq_of_val_eq (show value.val = (0#u64 : U64).val from hv),
    UScalar.eq_of_val_eq (show cursor.val = (3#usize : Usize).val from hc)]

def openedBatch : Openings := ⟨1#u64, 9#u64⟩

def opened : Control :=
  { fresh with lanes := fresh.lanes.set 1#usize ⟨⟨3#u64, 4#u64⟩, 4#u64, 4#u64⟩ }

private theorem drain_opened :
    Openings.Insts.Fictionet_coreSourceU64.next openedBatch =
      ok (some 1#u64, ⟨5#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨5#u64, 9#u64⟩ =
      ok (some 5#u64, ⟨9#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨9#u64, 9#u64⟩ =
      ok (some 9#u64, ⟨13#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨13#u64, 9#u64⟩ =
      ok (none, ⟨13#u64, 9#u64⟩) := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp only [Openings.Insts.Fictionet_coreSourceU64.next, Openings.pull, openedBatch,
      add64 1#u64 4#u64 5#u64 (by decide), bind_ok]
    rfl
  · simp only [Openings.Insts.Fictionet_coreSourceU64.next, Openings.pull,
      add64 5#u64 4#u64 9#u64 (by decide), bind_ok]
    rfl
  · simp only [Openings.Insts.Fictionet_coreSourceU64.next, Openings.pull,
      add64 9#u64 4#u64 13#u64 (by decide), bind_ok]
    rfl

/-- A STREAM_DATA_BLOCKED at stream 9 decodes both fields through the Rust
varint reader. The translated control path opens IDs 1, 5 and 9 in order. -/
theorem wire_peer_open_run :
    read_varint wire 1#usize = ok (some (9#u64, 2#usize)) ∧
    read_varint wire 2#usize = ok (some (0#u64, 3#usize)) ∧
    Control.receive_stream_data_blocked fresh 9#u64 0#u64 = ok (.Opened openedBatch, opened) ∧
    QuicStreamSpec.MachineStep (view fresh emptyRows) (.receive (.streamDataBlocked 9 0))
      [.deliver (.opened 1 false), .deliver (.opened 5 false), .deliver (.opened 9 false)]
      (view opened (QuicStreamSpec.openThrough (view fresh emptyRows) 9).streams) := by
  have executed : Control.receive_stream_data_blocked fresh 9#u64 0#u64 =
      ok (.Opened openedBatch, opened) := by
    have kind : 9#u64 % 4#u64 = ok 1#u64 := by cbv
    have number : 9#u64 / 4#u64 = ok 2#u64 := by cbv
    have parity : 9#u64 % 2#u64 = ok 1#u64 := by cbv
    have base : 4#u64 * 0#u64 = ok 0#u64 := by cbv
    have row : lift (UScalar.cast .Usize (1#u64 : U64)) = ok 1#usize := by
      obtain ⟨i, h, value⟩ := TableProofs.ok_of_spec
        (UScalar.cast_inBounds_spec .Usize (1#u64 : U64) (by scalar_tac))
      rw [h, UScalar.eq_of_val_eq (show i.val = (1#usize : Usize).val from value)]
    have prepared : Names.prepare ⟨0#u64, 4#u64⟩ false 9#u64 false =
        ok (.New openedBatch) := by
      simp only [Names.prepare, ID_LIMIT, parity, kind, number, base,
        add64 0#u64 1#u64 1#u64 (by decide), bind_ok, openedBatch]
      rfl
    have read : Array.index_usize fresh.lanes 1#usize = ok (initialLane 4#u64) := rfl
    have edit : Array.index_mut_usize fresh.lanes 1#usize =
        ok (initialLane 4#u64, fresh.lanes.set 1#usize) := by
      simp [Array.index_mut_usize, read]
    simp only [Control.receive_stream_data_blocked, show fresh.closed = false from rfl,
      Bool.false_eq_true, ↓reduceIte, ID_LIMIT, show ¬ (0#u64 : U64) ≥ 4611686018427387904#u64 by decide,
      kind, row, bind_ok, read, show (initialLane 4#u64).names = ⟨0#u64, 4#u64⟩ from rfl,
      show fresh.server = false from rfl, prepared, number, add64 2#u64 1#u64 3#u64 (by decide),
      edit, opened]
    rfl
  have refinement := receive_stream_data_blocked_step fresh emptyRows 9#u64 0#u64 initial_names
  rw [executed, WP.spec_ok] at refinement
  refine ⟨varint_at_one, varint_at_two, executed, ?_⟩
  exact refinement

theorem wire_peer_open_drain :
    Control.receive_stream_data_blocked fresh 9#u64 0#u64 = ok (.Opened openedBatch, opened) ∧
    Openings.Insts.Fictionet_coreSourceU64.next openedBatch =
      ok (some 1#u64, ⟨5#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨5#u64, 9#u64⟩ =
      ok (some 5#u64, ⟨9#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨9#u64, 9#u64⟩ =
      ok (some 9#u64, ⟨13#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨13#u64, 9#u64⟩ =
      ok (none, ⟨13#u64, 9#u64⟩) :=
  ⟨wire_peer_open_run.2.2.1, drain_opened⟩

def waiting : Control := { fresh with open_demand := fresh.open_demand.set 0#usize true }

private theorem local_bidi : Control.kind fresh .Bidi true = ok 0#usize := by
  have product : (2#usize : Usize) * 0#usize = ok 0#usize := by
    obtain ⟨p, mul, val⟩ := TableProofs.ok_of_spec
      (Usize.mul_spec (x := 2#usize) (y := 0#usize) (by scalar_tac))
    rw [mul, UScalar.eq_of_val_eq (by simpa using val : p.val = (0#usize : Usize).val)]
  have sum : (0#usize : Usize) + 0#usize = ok 0#usize := by
    obtain ⟨p, add, val⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
    rw [add, UScalar.eq_of_val_eq (by simpa using val : p.val = (0#usize : Usize).val)]
  have init : lift (UScalar.cast_fromBool .Usize false) = ok 0#usize := rfl
  simp only [Control.kind, show fresh.server = false from rfl, Bool.false_eq_true, decide_false,
    init, control.Direction.index, bind_ok, product, sum]

theorem blocked_and_cancel_run :
    Control.open fresh .Bidi = ok (.Blocked 0#u64, waiting) ∧
    Control.transmit_streams_blocked waiting .Bidi 0#u64 = ok true ∧
    Control.cancel_open waiting .Bidi = ok fresh ∧
    Control.transmit_streams_blocked fresh .Bidi 0#u64 = ok false ∧
    QuicStreamSpec.MachineStep (view fresh emptyRows) (.open .bidi)
      [.wire (.streamsBlocked .bidi 0), .deliver (.blocked .bidi)] (view waiting emptyRows) ∧
    QuicStreamSpec.MachineStep (view waiting emptyRows) (.transmit (.streamsBlocked .bidi 0))
      [.wire (.streamsBlocked .bidi 0)] (view waiting emptyRows) ∧
    QuicStreamSpec.MachineStep (view waiting emptyRows) (.cancelOpen .bidi) [] (view fresh emptyRows) ∧
    ¬ Enabled (view fresh emptyRows) (.transmit (.streamsBlocked .bidi 0)) := by
  have read : Array.index_usize fresh.lanes 0#usize = ok (initialLane 0#u64) := rfl
  have edit : Array.index_mut_usize fresh.lanes 0#usize =
      ok (initialLane 0#u64, fresh.lanes.set 0#usize) := by simp [Array.index_mut_usize, read]
  have set : Array.update fresh.open_demand 0#usize true = ok waiting.open_demand := rfl
  have unchanged : fresh.lanes.set 0#usize (initialLane 0#u64) = fresh.lanes := rfl
  have blocked : Names.open (initialLane 0#u64).names false false .Bidi =
      ok (.Blocked 0#u64, (initialLane 0#u64).names) := by simp [Names.open, initialLane]
  have need : Control.open fresh .Bidi = ok (.Blocked 0#u64, waiting) := by
    simp only [Control.open, local_bidi, control.Direction.index, bind_ok, edit,
      show fresh.server = false from rfl, show fresh.closed = false from rfl]
    change (do
      let out ← Names.open (initialLane 0#u64).names false false .Bidi
      match out.1 with
      | .Opened _ => _
      | .Blocked _ => _
      | .Closed => _) = ok (LocalOpen.Blocked 0#u64, waiting)
    rw [blocked, bind_ok]
    change (do
      let flags ← Array.update fresh.open_demand 0#usize true
      ok (LocalOpen.Blocked 0#u64, { fresh with
        lanes := fresh.lanes.set 0#usize (initialLane 0#u64)
        open_demand := flags })) = ok (LocalOpen.Blocked 0#u64, waiting)
    rw [set, bind_ok, unchanged]
    rfl
  have later : Control.transmit_streams_blocked waiting .Bidi 0#u64 = ok true := by
    simp only [Control.transmit_streams_blocked, show waiting.closed = false from rfl,
      Bool.false_eq_true, ↓reduceIte, show Control.kind waiting .Bidi true = ok 0#usize from local_bidi,
      control.Direction.index, bind_ok, show Array.index_usize waiting.lanes 0#usize =
        ok (initialLane 0#u64) from read,
      show Array.index_usize waiting.open_demand 0#usize = ok true from rfl,
      initialLane, decide_true, Bool.and_self]
  have cancel : Control.cancel_open waiting .Bidi = ok fresh := by
    have cleared : Array.update waiting.open_demand 0#usize false = ok fresh.open_demand := rfl
    simp only [Control.cancel_open, control.Direction.index, bind_ok, cleared]
    rfl
  have gone : Control.transmit_streams_blocked fresh .Bidi 0#u64 = ok false := by
    simp only [Control.transmit_streams_blocked, show fresh.closed = false from rfl,
      Bool.false_eq_true, ↓reduceIte, local_bidi, control.Direction.index, bind_ok, read,
      show Array.index_usize fresh.open_demand 0#usize = ok false from rfl,
      Bool.and_false]
  have onOpen := open_step fresh emptyRows .Bidi initial_names
  have onReport := transmit_streams_blocked_step waiting emptyRows .Bidi 0#u64
  have onCancel := cancel_open_step waiting emptyRows .Bidi
  have disabled := transmit_streams_blocked_step fresh emptyRows .Bidi 0#u64
  rw [need, WP.spec_ok] at onOpen
  rw [later, WP.spec_ok] at onReport
  rw [cancel, WP.spec_ok] at onCancel
  rw [gone, WP.spec_ok] at disabled
  exact ⟨need, later, cancel, gone, onOpen, onReport, onCancel, disabled.2⟩

/-- Recovery reports two ack-eliciting packets in flight after 250 ms. -/
theorem clock_run :
    ∃ next, Control.tick fresh 250#u64 2#u64 = ok (true, next) ∧
      QuicStreamSpec.MachineStep (view fresh emptyRows) (.tick 250 2) [] (view next emptyRows) := by
  have clock : ClockFits fresh 250#u64 := by unfold ClockFits fresh; scalar_tac
  obtain ⟨⟨_, next⟩, executed, rfl, taken⟩ :=
    TableProofs.ok_of_spec (tick_step fresh emptyRows 250#u64 2#u64 clock)
  exact ⟨next, executed, taken⟩

/-- The receiver can advertise its full reserve when empty. One byte more
has no reference transition and leaves all control fields unchanged. -/
theorem connection_window_run :
    ∃ next,
      Control.transmit_max_data fresh 65536#u64 0#u64 = ok (true, next) ∧
      QuicStreamSpec.MachineStep (view fresh emptyRows) (.transmit (.maxData 65536))
        [.wire (.maxData 65536)] (view next emptyRows) ∧
      Control.transmit_max_data next 65537#u64 0#u64 = ok (false, next) ∧
      ¬ Enabled (view next emptyRows) (.transmit (.maxData 65537)) := by
  have empty (r : Control) :
      (0#u64 : U64).val = QuicStreamSpec.total (view r emptyRows) QuicStreamSpec.released := by
    simp [QuicStreamSpec.total, view]
  have granted : Control.transmit_max_data fresh 65536#u64 0#u64 =
      ok (true, { fresh with receive_max_data := 65536#u64 }) := by
    have update := show raise fresh.receive_max_data 65536#u64 = ok 65536#u64 from rfl
    rw [Control.transmit_max_data, ID_LIMIT]
    have live : (fresh.closed || decide (65536#u64 ≥ 4611686018427387904#u64)) = false := rfl
    have fits : ¬ core.num.U64.saturating_sub 65536#u64 fresh.config.connection_window > 0#u64 :=
      by unfold core.num.U64.saturating_sub UScalar.saturating_sub; decide
    simp only [live, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, fits, update]
  let next := { fresh with receive_max_data := 65536#u64 }
  have refused : Control.transmit_max_data next 65537#u64 0#u64 = ok (false, next) := by
    rw [Control.transmit_max_data, ID_LIMIT]
    have live : (next.closed || decide (65537#u64 ≥ 4611686018427387904#u64)) = false := rfl
    have full : core.num.U64.saturating_sub 65537#u64 next.config.connection_window > 0#u64 :=
      by unfold core.num.U64.saturating_sub UScalar.saturating_sub; decide
    simp only [live, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, full]
  have acceptedStep := transmit_max_data_step fresh emptyRows 65536#u64 0#u64 (empty fresh)
  have refusedStep := transmit_max_data_step next emptyRows 65537#u64 0#u64 (empty next)
  rw [granted, WP.spec_ok] at acceptedStep
  rw [refused, WP.spec_ok] at refusedStep
  exact ⟨next, granted, acceptedStep, refused, refusedStep.2⟩

#print axioms started
#print axioms wire_peer_open_run
#print axioms wire_peer_open_drain
#print axioms blocked_and_cancel_run
#print axioms clock_run
#print axioms connection_window_run

end QuicStreamControlWitness
