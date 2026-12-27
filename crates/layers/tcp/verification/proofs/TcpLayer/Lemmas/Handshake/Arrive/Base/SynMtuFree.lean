import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Effect.Arrive.Constants

/-! # A SYN to a row that reads no device MTU

The general path reads the device MTU in four places: `confirm_cookie`, which
seats a cookie only for an ACK without SYN and RST; `time_wait_handoff`, which
hands a SYN on a TIME-WAIT row to a listener; `syn_would_owe_reset`, which
reads it for a listener; and `arrive_row_with_mtu`, which reads it only in
LISTEN; `confirm_cookie` returns on a row that is not LISTEN before it reads
the MTU. A segment whose row is found, is neither LISTEN, TIME-WAIT nor
CLOSED, and has no timer due takes the same run at every MTU, whatever its
flags (`run_row_quiet`; for a SYN, `run_syn_quiet`). So does one whose row
the tick keeps open, neither LISTEN nor TIME-WAIT, when the row arrival on it
reads no MTU (`run_row_kept`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace TcpLayerArriveSynMtu

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A segment with SYN is no cookie confirmation. -/
theorem confirmBits_ne_of_syn {f : U8} (syn : f &&& arrive.SYN ≠ 0#u8) :
    TcpEffect.confirmBits f ≠ arrive.ACK := by
  intro bits
  have hv : f.val &&& 22 = 16 := by
    have := congrArg UScalar.val bits
    unfold TcpEffect.confirmBits at this
    rw [UScalar.val_and] at this
    simpa [arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq] using this
  have b1 := congrArg (·.testBit 1) hv
  simp only [Nat.testBit_and] at b1
  apply syn
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  simp only [arrive.SYN_eq]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k = 1
  · subst hk
    revert b1
    cases f.val.testBit 1 <;> decide
  · have two : (2 : Nat).testBit k = false := by
      cases k with
      | zero => decide
      | succ k' =>
        cases k' with
        | zero => exact False.elim (hk rfl)
        | succ k'' =>
          exact Nat.testBit_lt_two_pow (by
            calc 2 < 2 ^ 2 := by decide
            _ ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by omega) (by omega))
    simp [two]

/-- What makes a SYN read no MTU on the host `s1` at `eff`: its row is found,
is neither LISTEN, TIME-WAIT nor CLOSED, and no timer of it is due. -/
def SynQuiet (s1 : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (eff : U64) : Prop :=
  sg.flags &&& arrive.SYN ≠ 0#u8 ∧ ∃ (at_ : Usize) (row : conn.Conn Bf Rn),
    Tcp.find_for mem s1 network decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) ∧
    row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .TimeWait ∧
    row.incarnation.state ≠ .Closed ∧
    ¬ (row.incarnation.timers.wake.val ≤ eff.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∧
    ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)

/-- What makes a segment read no MTU on the host `s1` at `eff`, whatever its
flags: its row is found, is neither LISTEN, TIME-WAIT nor CLOSED, and no timer
of it is due. `confirm_cookie` returns on a row that is not LISTEN before it
reads the MTU (`open_cookie_listener`). -/
def RowQuiet (s1 : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (eff : U64) : Prop :=
  ∃ (at_ : Usize) (row : conn.Conn Bf Rn),
    Tcp.find_for mem s1 network decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) ∧
    row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .TimeWait ∧
    row.incarnation.state ≠ .Closed ∧
    ¬ (row.incarnation.timers.wake.val ≤ eff.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∧
    ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)

theorem rowQuiet_of_synQuiet {s1 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {eff : U64}
    (h : SynQuiet mem s1 network decoded sg eff) : RowQuiet mem s1 network decoded eff := h.2

/-- `time_wait_handoff` on a row that is not TIME-WAIT hands nothing off, at every MTU. -/
theorem time_wait_handoff_quiet {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row : conn.Conn Bf Rn} (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      h.rows at_ = ok (some row))
    (ntw : row.incarnation.state ≠ .TimeWait)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (sg : arrive.Seg)
    (mss : Option U16) (mtu : U32) :
    ∃ x, Tcp.time_wait_handoff mem h at_ net sp dp sg mss mtu = ok (x, none) ∧
      ∀ mtu', Tcp.time_wait_handoff mem h at_ net sp dp sg mss mtu' = ok (x, none) := by
  have one : ∀ m : U32, Tcp.time_wait_handoff mem h at_ net sp dp sg mss m =
      ok (if (sg.flags &&& arrive.SYN) != 0#u8 then row.settings.offer_timestamps else false, none) := by
    intro m
    rw [TcpEffect.time_wait_handoff_eq]
    split
    · next syn =>
      simp only [rowAt, bind_ok]
    · next syn => simp only [syn, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, one mtu, fun m => one m⟩

/-- `syn_would_owe_reset` on a row that is not LISTEN answers alike at every MTU. -/
theorem syn_would_owe_reset_quiet {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row : conn.Conn Bf Rn} (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      h.rows at_ = ok (some row))
    (nl : row.incarnation.state ≠ .Listen)
    (sg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network) (mtu mtu' : U32) :
    Tcp.syn_would_owe_reset mem h at_ sg mss net mtu =
      Tcp.syn_would_owe_reset mem h at_ sg mss net mtu' := by
  unfold Tcp.syn_would_owe_reset
  simp only [rowAt, bind_ok]
  cases hs : row.incarnation.state <;> simp only [hs] <;> first | rfl | exact absurd hs nl

/-- `arrive_row_with_mtu` on a row with no timer due and not LISTEN answers alike
at every MTU. -/
theorem arrive_row_with_mtu_quiet {B E : Type} (i1 : core.convert.AsRef B (Slice U8))
    (i2 : core.convert.AsMut B (Slice U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Std.Array U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (network : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (ce twOffers : Bool) (now : U64) (mtu mtu' : U32)
    (noTick : seq.reached row.incarnation.timers.wake now = ok false)
    (nl : row.incarnation.state ≠ .Listen) :
    arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp ce twOffers now mtu =
      arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp ce twOffers now mtu' := by
  unfold arrive_row_with_mtu
  simp only [noTick, bind_ok, Bool.false_eq_true, ↓reduceIte]
  split <;> simp only [bind_ok] <;>
    cases hs : row.incarnation.state <;> simp only [hs] <;> first | rfl | exact absurd hs nl

/-- What makes `arrive_row_with_mtu` on `row` at `now` read no MTU: it answers
alike at every MTU, whatever the segment. -/
def ArriveFree (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  ∀ (key : Std.Array U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (network : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (ce twOffers : Bool) (mtu mtu' : U32),
    arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros decoded sg bytes network sp dp ce
        twOffers now mtu =
      arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros decoded sg bytes network sp dp ce
        twOffers now mtu'

theorem arriveFree_of_noTick {row : conn.Conn Bf Rn} {now : U64}
    (noTick : seq.reached row.incarnation.timers.wake now = ok false)
    (nl : row.incarnation.state ≠ .Listen) : ArriveFree mem row now :=
  fun key _ decoded sg bytes network sp dp ce twOffers mtu mtu' =>
    arrive_row_with_mtu_quiet _ _ _ _ row key decoded sg bytes network sp dp ce twOffers now mtu
      mtu' noTick nl

/-- What makes a segment read no MTU on the host `s1` at `eff`, whatever its
flags, when its row's timers may run: its row is found, the tick leaves it
open, neither LISTEN nor TIME-WAIT, and the row arrival on it reads no MTU
(`ArriveFree`). -/
def RowKept (s1 : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (eff : U64) : Prop :=
  ∃ at_ : Usize,
    Tcp.find_for mem s1 network decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_) ∧
    ∀ (b : Bool) (s2 : Tcp M Bf Rn Rw Ow), Tcp.tick_row_for_take mem s1 at_ eff = ok (b, s2) →
      b = false ∧ ∃ row1 : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row1) ∧
        row1.incarnation.state ≠ .Listen ∧ row1.incarnation.state ≠ .TimeWait ∧
        ArriveFree mem row1 eff

variable {mem}

theorem row_of_mut {laws : TcpStorageLaws mem} {t : Rw} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t at_ = ok (some row))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t at_ = ok (some row', back)) :
    row' = row := by
  obtain ⟨o, back', ho, hm⟩ := laws.rows.1 t at_
  rw [rowAt] at ho
  rw [hmut] at hm
  have e := Prod.mk.inj (Library.ok_inj hm)
  have e2 := Library.ok_inj ho
  rw [← e2] at e
  exact Option.some.inj e.1

/-- An `AtRow` on a row that is neither LISTEN nor TIME-WAIT, whose row
arrival reads no MTU, reads no MTU. -/
theorem atRow_row_free (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row h.rows at_ = ok (some row))
    (nl : row.incarnation.state ≠ .Listen) (ntw : row.incarnation.state ≠ .TimeWait)
    (free : ArriveFree mem row eff)
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    AtRow mem h at_ network bytes decoded sg ce eff mtu' r t := by
  obtain ⟨x, hx, hx'⟩ := time_wait_handoff_quiet mem rowAt ntw network
    decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss mtu
  have sw := fun {b : Bool}
      (e : Tcp.syn_would_owe_reset mem h at_ sg decoded.options.mss network mtu = ok b) =>
    (syn_would_owe_reset_quiet mem rowAt nl sg decoded.options.mss network mtu' mtu).trans e
  cases run with
  | refused handoff view full would =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    exact .refused (hx' mtu') view full would
  | refusedSyn handoff view full noRow would =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    exact .refusedSyn (hx' mtu') view full noRow (sw would)
  | taken handoff view room hand arrive =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    cases hand with
    | vacant hnd => cases hnd
    | live hnd => cases hnd
    | none _ =>
      refine .taken (hx' mtu') view (fun full => ⟨(room full).1, sw (room full).2⟩) (.none rfl) ?_
      cases arrive with
      | vacant slot => exact .vacant slot
      | live slot arrived finish fields owe =>
        have same := row_of_mut (laws := laws) rowAt slot
        subst same
        refine .live slot ?_ finish fields owe
        rw [free _ _ _ _ _ _ _ _ _ mtu' mtu]
        exact arrived

/-- An `AtRow` on a row that is neither LISTEN nor TIME-WAIT and has no timer
due reads no MTU. -/
theorem atRow_syn_quiet (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row h.rows at_ = ok (some row))
    (nl : row.incarnation.state ≠ .Listen) (ntw : row.incarnation.state ≠ .TimeWait)
    (noTick : seq.reached row.incarnation.timers.wake eff = ok false)
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    AtRow mem h at_ network bytes decoded sg ce eff mtu' r t :=
  atRow_row_free laws rowAt nl ntw (arriveFree_of_noTick mem noTick nl) run

/-- A row that reads no MTU stays so through the tick: no timer of it is due,
so the tick only steps its clock. -/
theorem rowKept_of_rowQuiet (laws : TcpStorageLaws mem) {s1 : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {eff : U64}
    (quiet : RowQuiet mem s1 network decoded eff) : RowKept mem s1 network decoded eff := by
  obtain ⟨at0, row, find0, rowAt, nl, ntw, ncl, notDue, notFar⟩ := quiet
  have noTickAt : seq.reached row.incarnation.timers.wake eff = ok false := by
    rw [TcpLayerTier1.reached_eq_le_lt]
    congr 1
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases due : row.incarnation.timers.wake.val ≤ eff.val
    · right; intro lt; exact notDue ⟨due, lt⟩
    · left; exact due
  refine ⟨at0, find0, fun b s2 tick => ?_⟩
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s1 at0 eff b s2).mp tick with
  | vacant slot =>
    obtain ⟨o, back', ho, hm⟩ := laws.rows.1 s1.rows at0
    rw [rowAt] at ho
    rw [slot] at hm
    have e := Prod.mk.inj (Library.ok_inj hm)
    rw [← Library.ok_inj ho] at e
    cases e.1
  | @live row' row1 back slot runT =>
    have same := row_of_mut (laws := laws) rowAt slot
    subst same
    have quietRun : row1 = { row' with now := if eff > row'.now then eff else row'.now } := by
      unfold TcpLayerTickRowForTake.TickRun at runT
      simp only at runT
      have off : ¬ ((row'.incarnation.timers.wake.val ≤ eff.val ∧
          row'.incarnation.timers.wake.val < seq.FAR.val) ∨
          (eff = seq.FAR ∧ row'.incarnation.tw_at_far = true)) := by
        rintro (due | far)
        · exact notDue due
        · exact notFar far
      simp only [off, ↓reduceIte] at runT
      exact runT
    subst quietRun
    refine ⟨?_, { row' with now := if eff > row'.now then eff else row'.now }, ?_, nl, ntw,
      arriveFree_of_noTick mem noTickAt nl⟩
    · show TcpLayerTickRowForTake.stateClosed row'.incarnation.state = false
      cases hs : row'.incarnation.state <;> first | rfl | exact absurd hs ncl
    · show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some _)) at0 = _
      rw [((laws.rows.2.1 s1.rows at0 row' back slot _).2 at0)]
      simp

/-- **A segment whose row the tick keeps open, neither LISTEN nor TIME-WAIT,
with a row arrival that reads no MTU, takes the same general path at every
device MTU**, whatever its flags. `confirm_cookie` returns on a row that is
not LISTEN before it reads the MTU. -/
theorem run_row_kept (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (keptRow : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowKept mem s1 network decoded eff)
    (run : Run mem s network bytes syns ce now mtu r t) :
    Run mem s network bytes syns ce now mtu' r t := by
  cases run with
  | dropped c decode => exact .dropped c decode
  | ignored c decode seg ignore => exact .ignored c decode seg ignore
  | @kept eff s1 decoded sg _ _ c decode seg keep found =>
    obtain ⟨at0, find0, ticked⟩ := keptRow _ _ _ _ c decode seg
    refine .kept c decode seg keep ?_
    -- `confirm_cookie` on a row that is not LISTEN returns before it reads the MTU.
    have confirmed : ∀ {s2 s3 : Tcp M Bf Rn Rw Ow} {a : Usize} {row1 : conn.Conn Bf Rn},
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows a = ok (some row1) →
        row1.incarnation.state ≠ .Listen →
        cookie.Tcp.confirm_cookie mem s2 a network decoded sg syns eff mtu = ok s3 →
        s3 = s2 ∧ cookie.Tcp.confirm_cookie mem s2 a network decoded sg syns eff mtu' = ok s2 := by
      intro s2 s3 a row1 rowAt1 nl1 h
      have back := fun run =>
        (TcpEffect.open_cookie_listener_effect mem s2 a network decoded sg syns eff mtu' s2).mpr run
      have same : ∀ {x : conn.Conn Bf Rn},
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows a = ok (some x) →
          x = row1 := fun e => Option.some.inj (Library.ok_inj (e.symm.trans rowAt1))
      cases (TcpEffect.open_cookie_listener_effect mem s2 a network decoded sg syns eff mtu s3).mp h with
      | noKey k => exact ⟨rfl, back (.noKey k)⟩
      | flags k b => exact ⟨rfl, back (.flags k b)⟩
      | noRow k b sl => exact absurd (Library.ok_inj (sl.symm.trans rowAt1)) (by simp)
      | notListen k b sl st => exact ⟨rfl, back (.notListen k b sl st)⟩
      | noCookie k b sl st => exact absurd (same sl ▸ st) nl1
      | noRoute k b sl st => exact absurd (same sl ▸ st) nl1
      | synIgnored k b sl st => exact absurd (same sl ▸ st) nl1
      | vacant k b sl st => exact absurd (same sl ▸ st) nl1
      | seated k b sl st => exact absurd (same sl ▸ st) nl1
    cases found with
    | untaken find => rw [find0] at find; exact absurd find (by simp)
    | closed find => rw [find0] at find; exact absurd find (by simp)
    | cookie find => rw [find0] at find; exact absurd find (by simp)
    | row find tick confirm atRow =>
      rw [find0] at find
      obtain rfl := Option.some.inj (Library.ok_inj find).symm
      obtain ⟨-, row1, rowAt1, nl1, ntw1, free1⟩ := ticked _ _ tick
      obtain ⟨rfl, confirm'⟩ := confirmed rowAt1 nl1 confirm
      exact .row find0 tick confirm' (atRow_row_free laws rowAt1 nl1 ntw1 free1 atRow)
    | gone find tick =>
      rw [find0] at find
      obtain rfl := Option.some.inj (Library.ok_inj find).symm
      cases (ticked _ _ tick).1
    | goneClosed find tick =>
      rw [find0] at find
      obtain rfl := Option.some.inj (Library.ok_inj find).symm
      cases (ticked _ _ tick).1
    | goneCookie find tick =>
      rw [find0] at find
      obtain rfl := Option.some.inj (Library.ok_inj find).symm
      cases (ticked _ _ tick).1
    | moved find tick =>
      rw [find0] at find
      obtain rfl := Option.some.inj (Library.ok_inj find).symm
      cases (ticked _ _ tick).1

/-- **A segment whose row reads no MTU takes the same general path at every
device MTU**, whatever its flags. -/
theorem run_row_quiet (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded eff)
    (run : Run mem s network bytes syns ce now mtu r t) :
    Run mem s network bytes syns ce now mtu' r t :=
  run_row_kept laws (fun eff s1 decoded sg c decode seg =>
    rowKept_of_rowQuiet laws (quiet eff s1 decoded sg c decode seg)) run

/-- **A SYN whose row reads no MTU takes the same general path at every
device MTU.** -/
theorem run_syn_quiet (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → SynQuiet mem s1 network decoded sg eff)
    (run : Run mem s network bytes syns ce now mtu r t) :
    Run mem s network bytes syns ce now mtu' r t := by
  exact run_row_quiet laws (fun eff s1 decoded sg c decode seg =>
    rowQuiet_of_synQuiet mem (quiet eff s1 decoded sg c decode seg)) run

end TcpLayerArriveSynMtu
