import TcpLayerTopAssembly

/-! # Phase 1 (`Handshake`) host-arrival `*_spec` lemmas for a row taking a segment

Per-function `*_spec` lemmas for the host side of a segment that `find_for`
sends to a row (`Tcp.take_general` past `find_for`), used by the
`SYN-RECEIVED` arrival (`TcpLayerTopHandshakeSynRecv*`):

* `StampMarks`, `stampMarks_exists`: what `take_general` reads off the TSopt for a reset.
* `tick_row_for_take_quiet_spec`: `Tcp.tick_row_for_take` on a live row with
  no timer reached: the row's clock steps to `now`, the report and advice flags take the row's.
* `arrive_row_with_synReceived_quiet_spec`: `arrive_row_with` on a
  `SYN-RECEIVED` row with no timer reached is `arrive_open_with` on it.
* `take_general_row_spec`: `Tcp.take_general` once `find_for` named slot
  `at_` and `tick_row_for_take` left it open: `Untaken` when the reset ring
  is full and the row would owe a reset, else the row's `arrive_row_with`,
  its report flag, and its reply owed with `owe_with_ts`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvTake

/-- `Tcp.tick_row_for_take` on a row that is not `CLOSED` and whose timers are
not reached at `now` (and not the `TIME-WAIT` at `FAR` case): the row's clock
steps to `now`, and the report and advice flags pick up the row's. -/
theorem tick_row_for_take_quiet_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hwake : ¬ (row.timers.wake ≤ now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (now = seq.FAR ∧ row.reopen.tw_at_far = true))
    (hst : row.state ≠ .Closed) :
    Tcp.tick_row_for_take mem s at_ now =
      ok (false,
        { s with
          rows := back (some { row with now := if now > row.now then now else row.now })
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) := by
  unfold Tcp.tick_row_for_take
  rw [hmut, bind_ok]
  have hrch : seq.reached row.timers.wake now = ok false := by
    unfold seq.reached
    simp only [ok.injEq]
    by_contra hne
    apply hwake
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
    exact hne
  have hif : (if now > row.now then (ok now : Result U64) else ok row.now) =
      ok (if now > row.now then now else row.now) := by split <;> rfl
  have htw' : ((now = seq.FAR) && row.reopen.tw_at_far) = false := by
    cases hb : row.reopen.tw_at_far with
    | false => simp
    | true =>
      simp only [Bool.and_true, decide_eq_false_iff_not]
      intro heq; exact htw ⟨heq, hb⟩
  show _ = ok (false,
    { s with
      rows := back (some { row with state := row.state,
                                    now := if now > row.now then now else row.now })
      reports_owed := row.reports.pending || s.reports_owed
      advice_owed := row.retrans.negative_advice_owed || s.advice_owed })
  cases hs : row.state with
  | Closed => exact absurd hs hst
  | _ =>
    simp only [hs, bind_ok, uncurry_apply_pair, hif, hrch, htw', Bool.false_eq_true, ↓reduceIte,
      Bool.and_false, Bool.false_and, Bool.true_and]
    cases hp : row.reports.pending <;> cases ha : row.retrans.negative_advice_owed <;>
      simp

/-- `arrive_row_with` on a `SYN-RECEIVED` row whose timers are not reached at
`now`: the row's clock steps to `now`, then `arrive_open_with`. -/
theorem arrive_row_with_synReceived_quiet_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends)
    (hst : row.state = .SynReceived)
    (hwake : ¬ (row.timers.wake ≤ now ∧ row.timers.wake < seq.FAR)) :
    arrive_row_with iR iM eR eM row key decoded sg bytes net sp dp ce now =
      arrive.Conn.arrive_open_with iR iM eR eM
        { row with now := if now > row.now then now else row.now } decoded sg bytes ends ce now := by
  unfold arrive_row_with
  have hrch : seq.reached row.timers.wake now = ok false := by
    unfold seq.reached
    simp only [ok.injEq]
    by_contra hne
    apply hwake
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
    exact hne
  have hif : (if now > row.now then (ok now : Result U64) else ok row.now) =
      ok (if now > row.now then now else row.now) := by split <;> rfl
  rw [hif, bind_ok, hrch, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hst, hends]

/-- A row whose clock already reached `now`: `arrive_row_with`'s clock step
leaves it. -/
theorem now_step_idem {B E : Type} (row : conn.Conn B E) (now : U64) (h : now.val ≤ row.now.val) :
    ({ row with now := if now > row.now then now else row.now } : conn.Conn B E) = row := by
  have hng : ¬ (now > row.now) := by
    intro hgt; have : row.now.val < now.val := hgt; omega
  simp only [hng, ↓reduceIte]

/-- The send-side `tos` and hop limit `take_general` owes a reset with, by the
row's state after the arrival. -/
def ResetMarks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row' : conn.Conn B E) (tos : U8) (hop : Option U8) : Prop :=
  ((row'.state = .Closed ∨ row'.state = .Listen) → tos = 0#u8 ∧ hop = none) ∧
  ((row'.state ≠ .Closed ∧ row'.state ≠ .Listen) →
    conn.Conn.tx_tos iR iM eR eM row' 0#u64 0#u64 arrive.RST = ok tos ∧ hop = row'.hop_limit)

/-- What `take_general` reads off the segment's timestamps for a reset it
owes: whether a TSopt came, and its TSval (RFC 7323 §4.2: the reset echoes
it). -/
def StampMarks (sg : arrive.Seg) (present : Bool) (ecr : U32) : Prop :=
  (sg.stamps = none ∧ present = false ∧ ecr = 0#u32) ∨
  (∃ e, sg.stamps = some (ecr, e) ∧ present = true)

theorem stampMarks_exists (sg : arrive.Seg) : ∃ present ecr, StampMarks sg present ecr := by
  cases h : sg.stamps with
  | none => exact ⟨false, 0#u32, Or.inl ⟨h, rfl, rfl⟩⟩
  | some p => exact ⟨true, p.1, Or.inr ⟨p.2, by rw [h], rfl⟩⟩

private theorem seg_stamps_none (sg : arrive.Seg) (h : sg.stamps = none) :
    ({ sg with stamps := none } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

private theorem seg_stamps_some (sg : arrive.Seg) (p : U32 × U32) (h : sg.stamps = some p) :
    ({ sg with stamps := some p } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

private theorem with_state_self {B E : Type} (r : conn.Conn B E) (st : conn.State)
    (h : r.state = st) : ({ r with state := st } : conn.Conn B E) = r := by
  subst h; rfl

/-- The host after the row's write-back, `sb`, and after `settle_listen` when
the arrival took a SYN-RECEIVED row back to LISTEN (`s3`). -/
def SettleStep {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (sb : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row2 row' : conn.Conn Bf Rn)
    (s3 : Tcp M Bf Rn Rw Ow) : Prop :=
  (row2.state = .SynReceived ∧ row'.state = .Listen →
    ∃ c, Tcp.settle_listen mem sb at_ = ok (c, s3)) ∧
  (¬ (row2.state = .SynReceived ∧ row'.state = .Listen) → s3 = sb)


/-- `Tcp.take_general` on a segment `find_for` sends to slot `at_`, when
`tick_row_for_take` left the slot open (`false`) as `s2` holding `row2`:
`Untaken` when the reset ring is full and the row would owe a reset, else
the row takes the segment (`arrive_row_with`), the host settles a return to
LISTEN (`SettleStep`), notes the row's report, and a reply the row gives is
owed with `owe_with_ts`. -/
theorem take_general_synReceived_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .SynReceived)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      Tcp.take_general mem s net bytes sy ce now = ok (.Untaken, s2)) ∧
    (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8)
        (s3 : Tcp M Bf Rn Rw Ow),
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port ce now1 = ok (r1, row') →
        ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
        SettleStep mem { s2 with rows := back (some row') } at_ row2 row' s3 →
        (r1 = .None →
          Tcp.take_general mem s net bytes sy ce now =
            ok (.Row at_, { s3 with reports_owed := row'.reports.pending || s3.reports_owed })) ∧
        (∀ s4, r1 ≠ .None →
          Tcp.owe_with_ts mem { s3 with reports_owed := row'.reports.pending || s3.reports_owed }
            ends r1 tos hop present 0#u32 ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) := by
  unfold Tcp.take_general
  rw [hclk, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hdec, bind_ok]
  dsimp only
  rw [hseg, bind_ok, hign, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hmarks with ⟨hst, rfl, rfl⟩ | ⟨e, hst, rfl⟩ <;>
    simp only [hst, bind_ok, uncurry_apply_pair] <;>
    first
    | rw [seg_stamps_none sg hst]
    | rw [seg_stamps_some sg _ hst]
  all_goals
    rw [hfind, bind_ok]
    dsimp only
    rw [htick, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [(owedLaw laws).as_ref, bind_ok]
    refine ⟨fun ⟨hfull, hwr⟩ => ?_, fun hnot r1 row' tos hop s3 harr hm hs3 => ?_⟩
    · simp only [eq_true hfull, ↓reduceIte]; rw [hrw hfull, bind_ok, hwr]
      simp only [↓reduceIte]
    · obtain ⟨hm1, hm2⟩ := hm
      by_cases hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)
      all_goals first
        | (have hwr : wr = false := by
             cases wr with
             | false => rfl
             | true => exact absurd ⟨hfull, rfl⟩ hnot
           simp only [eq_true hfull, ↓reduceIte]; rw [hrw hfull, bind_ok, hwr]
           simp only [Bool.false_eq_true, ↓reduceIte])
        | simp only [eq_false hfull, ↓reduceIte]
      all_goals
        rw [hmut, bind_ok]
        simp only [uncurry_apply_pair]
        simp only [hst2, bind_ok, uncurry_apply_pair]
        rw [with_state_self row2 _ hst2, harr, bind_ok]
        simp only [uncurry_apply_pair]
        by_cases hc : row'.state = .Closed ∨ row'.state = .Listen
        all_goals first
          | (obtain ⟨rfl, rfl⟩ := hm1 hc
             rcases hc with hs | hs <;>
               simp only [hs, bind_ok, ↓reduceIte, uncurry_apply_pair, Bool.true_and,
                 Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_eq_true])
          | (have hc' : row'.state ≠ .Closed ∧ row'.state ≠ .Listen :=
               ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
             obtain ⟨htos, rfl⟩ := hm2 hc'
             cases hs : row'.state <;>
               first
               | exact absurd hs hc'.1
               | exact absurd hs hc'.2
               | simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, htos,
                   Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false])
        all_goals
          first
          | (obtain ⟨c3, hc3⟩ := hs3.1 ⟨hst2, hs⟩
             rw [hc3, bind_ok]
             simp only [uncurry_apply_pair])
          | rw [hs3.2 (fun hh => absurd (hh.2.symm.trans hs) (fun h => conn.State.noConfusion h))]
        all_goals
          cases r1 with
          | None =>
            refine ⟨fun _ => ?_, fun s4 hne _ => absurd rfl hne⟩
            cases hpend : row'.reports.pending <;>
              simp only [hpend, bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.true_or,
                Bool.false_or]
          | Reset q =>
            refine ⟨fun h => (by cases h), fun s4 _ howe => ?_⟩
            cases hpend : row'.reports.pending <;>
              simp only [hpend, Bool.true_or, Bool.false_or] at howe <;>
              simp only [hpend, bind_ok, Bool.false_eq_true, ↓reduceIte, hends] <;>
              erw [howe, bind_ok]
          | ResetAck q =>
            refine ⟨fun h => (by cases h), fun s4 _ howe => ?_⟩
            cases hpend : row'.reports.pending <;>
              simp only [hpend, Bool.true_or, Bool.false_or] at howe <;>
              simp only [hpend, bind_ok, Bool.false_eq_true, ↓reduceIte, hends] <;>
              erw [howe, bind_ok]

end TcpLayerTopHandshakeSynRecvTake

namespace TcpLayerTopHandshakeSynRecvTake

/-- When the tick closes the selected row, a second lookup with no match takes
the closed-port path in the actual arrival. Both outcomes retain the tick's
writeback. The closed outcome also applies the exact reset queue operation. -/
theorem take_general_after_tick_no_match_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize) (present : Bool) (echo : U32)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (stamps : StampMarks seg present echo)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none) :
    (ticked.owed_len = Slice.len ((owedLaw laws).view ticked.owed) →
      Tcp.take_general mem s net bytes syns ce now = ok (.Untaken, ticked)) ∧
    (ticked.owed_len ≠ Slice.len ((owedLaw laws).view ticked.owed) →
      ∀ (ends : conn.Ends) (reply : arrive.Reply) (after : Tcp M Bf Rn Rw Ow),
        ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends →
        arrive.reset_for seg = ok reply →
        Tcp.owe_with_ts mem ticked ends reply 0#u8 none present 0#u32 echo = ok after →
        Tcp.take_general mem s net bytes syns ce now = ok (.Closed, after)) := by
  unfold Tcp.take_general
  rw [clock, bind_ok]
  simp only [uncurry_apply_pair]
  rw [decode, bind_ok]
  dsimp only
  rw [segment, bind_ok, keep, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases stamps with ⟨stamp, rfl, rfl⟩ | ⟨e, stamp, rfl⟩ <;>
    simp only [stamp, bind_ok, uncurry_apply_pair] <;>
    first
    | rw [seg_stamps_none seg stamp]
    | rw [seg_stamps_some seg _ stamp]
  all_goals
    rw [selected, bind_ok]
    dsimp only
    rw [tick, bind_ok]
    simp only [uncurry_apply_pair, ↓reduceIte]
    rw [noMatch, bind_ok]
    dsimp only
    rw [(owedLaw laws).as_ref, bind_ok]
    constructor
    · intro full
      simp only [full, ↓reduceIte]
    · intro space ends reply after endsEq replyEq owe
      simp only [space, ↓reduceIte, endsEq, replyEq, owe, bind_ok]

#print axioms take_general_after_tick_no_match_spec

end TcpLayerTopHandshakeSynRecvTake
