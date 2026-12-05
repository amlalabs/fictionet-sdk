import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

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

namespace TcpLayerTopHandshakeSynRecvArmRstItem

/-- `tx_tos` of a reset: the row's TOS with the ECN bits cleared. -/
theorem tx_tos_rst_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.tx_tos iR iM eR eM c 0#u64 0#u64 arrive.RST = ok (c.tos &&& 252#u8) := by
  unfold conn.Conn.tx_tos
  cases c.agreed.ecn with
  | Off => simp [bind_ok]
  | On =>
    have hbit : (arrive.RST &&& (arrive.SYN ||| arrive.RST) != 0#u8) = true := by
      unfold arrive.SYN arrive.RST; decide
    simp [bind_ok, lift, hbit]

end TcpLayerTopHandshakeSynRecvArmRstItem

namespace TcpLayerTopHandshakeSynRecvTake

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.tick_row_for_take` on a row that is not `CLOSED` and whose timers are
not reached at `now` (and not the `TIME-WAIT` at `FAR` case): the row's clock
steps to `now`, and the report and advice flags pick up the row's. -/
theorem tick_row_for_take_quiet_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hwake : ¬ (row.incarnation.timers.wake ≤ now ∧ row.incarnation.timers.wake < seq.FAR))
    (htw : ¬ (now = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (hst : row.incarnation.state ≠ .Closed) :
    Tcp.tick_row_for_take mem s at_ now =
      ok (false,
        { s with
          rows := back (some { row with now := if now > row.now then now else row.now })
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.incarnation.retrans.negative_advice_owed || s.advice_owed }) := by
  unfold Tcp.tick_row_for_take
  rw [hmut, bind_ok]
  have hrch : seq.reached row.incarnation.timers.wake now = ok false := by
    unfold seq.reached
    simp only [ok.injEq]
    by_contra hne
    apply hwake
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
    exact hne
  have hif : (if now > row.now then (ok now : Result U64) else ok row.now) =
      ok (if now > row.now then now else row.now) := by split <;> rfl
  have htw' : ((now = seq.FAR) && row.incarnation.tw_at_far) = false := by
    cases hb : row.incarnation.tw_at_far with
    | false => simp
    | true =>
      simp only [Bool.and_true, decide_eq_false_iff_not]
      intro heq; exact htw ⟨heq, hb⟩
  show _ = ok (false,
    { s with
      rows := back (some { row with incarnation.state := row.incarnation.state,
                                    now := if now > row.now then now else row.now })
      reports_owed := row.reports.pending || s.reports_owed
      advice_owed := row.incarnation.retrans.negative_advice_owed || s.advice_owed })
  cases hs : row.incarnation.state with
  | Closed => exact absurd hs hst
  | _ =>
    simp only [hs, bind_ok, uncurry_apply_pair, hif, hrch, htw', Bool.false_eq_true, ↓reduceIte,
      Bool.and_false, Bool.false_and, Bool.true_and]
    cases hp : row.reports.pending <;> cases ha : row.incarnation.retrans.negative_advice_owed <;>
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
    (hst : row.incarnation.state = .SynReceived)
    (hwake : ¬ (row.incarnation.timers.wake ≤ now ∧ row.incarnation.timers.wake < seq.FAR)) :
    arrive_row_with iR iM eR eM row key decoded sg bytes net sp dp ce now =
      arrive.Conn.arrive_open_with iR iM eR eM
        { row with now := if now > row.now then now else row.now } decoded sg bytes ends ce now := by
  unfold arrive_row_with
  have hrch : seq.reached row.incarnation.timers.wake now = ok false := by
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
  ((row'.incarnation.state = .Closed ∨ row'.incarnation.state = .Listen) → tos = 0#u8 ∧ hop = none) ∧
  ((row'.incarnation.state ≠ .Closed ∧ row'.incarnation.state ≠ .Listen) →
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
    (h : r.incarnation.state = st) : ({ r with incarnation.state := st } : conn.Conn B E) = r := by
  subst h; rfl

/-- The host after the row's write-back, `sb`, and after `settle_listen` when
the arrival took a SYN-RECEIVED row back to LISTEN (`s3`). -/
def SettleStep (mem : memory.Memory M Bf Rn Rw Ow)
    (sb : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row2 row' : conn.Conn Bf Rn)
    (s3 : Tcp M Bf Rn Rw Ow) : Prop :=
  (row2.incarnation.state = .SynReceived ∧ row'.incarnation.state = .Listen →
    ∃ c, Tcp.settle_listen mem sb at_ = ok (c, s3)) ∧
  (¬ (row2.incarnation.state = .SynReceived ∧ row'.incarnation.state = .Listen) → s3 = sb)

private def wasSynReceived : conn.State → Bool
  | .SynReceived => true
  | _ => false

private theorem wasSynReceived_true (state : conn.State) :
    wasSynReceived state = true ↔ state = .SynReceived := by
  cases state <;> simp [wasSynReceived]

-- Isolate the extracted match so the arrival proof can use a state frame.
set_option linter.auxLemma false in
private theorem syn_received_match_spec {B E : Type} (row : conn.Conn B E) :
    Tcp.tick_row_for_take.match_3 (fun _ => Result (conn.State × Bool)) row.incarnation.state
      (fun _ => ok (.Closed, false))
      (fun _ => ok (.Listen, false))
      (fun _ => ok (.SynSent, false))
      (fun _ => ok (.SynReceived, true))
      (fun _ => ok (.Established, false))
      (fun _ => ok (.FinWait1, false))
      (fun _ => ok (.FinWait2, false))
      (fun _ => ok (.CloseWait, false))
      (fun _ => ok (.Closing, false))
      (fun _ => ok (.LastAck, false))
      (fun _ => ok (.TimeWait, false)) =
    (ok (row.incarnation.state, wasSynReceived row.incarnation.state) : Result (conn.State × Bool)) := by
  cases row.incarnation.state <;> rfl

set_option hygiene false in
/-- The rest of `take_general_after_tick_row_spec` once the segment's
timestamps are read: the same steps for a segment with timestamps and one
without. It names the hypotheses of the two lemmas below. -/
local macro "take_after_stamps" : tactic => `(tactic| (
    all_goals
      rw [hfind, bind_ok]
      dsimp only
      rw [htick, bind_ok]
      cases closed <;>
        first
        | (have same : initial = at_ := hselect
           subst initial
           simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
        | (simp only [uncurry_apply_pair, ↓reduceIte]
           rw [hselect, bind_ok]
           dsimp only)
    all_goals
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
             simp only [Bool.false_eq_true, ↓reduceIte]
             rw [noOpeningReset, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte])
          | simp only [eq_false hfull, ↓reduceIte]
        all_goals
          rw [hmut, bind_ok]
          simp only [uncurry_apply_pair]
          rw [syn_received_match_spec row2]
          simp only [bind_ok, uncurry_apply_pair]
          rw [with_state_self row2 _ rfl, harr, bind_ok]
          simp only [uncurry_apply_pair]
          by_cases hc : row'.incarnation.state = .Closed ∨ row'.incarnation.state = .Listen
          all_goals first
            | (obtain ⟨rfl, rfl⟩ := hm1 hc
               rcases hc with hs | hs <;>
                 simp only [hs, bind_ok, ↓reduceIte, uncurry_apply_pair, Bool.true_and,
                   Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_eq_true])
            | (have hc' : row'.incarnation.state ≠ .Closed ∧ row'.incarnation.state ≠ .Listen :=
                 ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
               obtain ⟨htos, rfl⟩ := hm2 hc'
               cases hs : row'.incarnation.state <;>
                 first
                 | exact absurd hs hc'.1
                 | exact absurd hs hc'.2
                 | simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, htos, TcpLayerTopCloseSpec.reset_tsval_spec,
                     Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false])
          all_goals
            by_cases relisten : row2.incarnation.state = .SynReceived ∧ row'.incarnation.state = .Listen <;>
              first
              | (have same := relisten.2
                 rw [hs] at same
                 contradiction)
              | (obtain ⟨c3, settled⟩ := hs3.1 relisten
                 simp only [relisten.1, wasSynReceived, Bool.true_and, ↓reduceIte]
                 rw [settled, bind_ok]
                 simp only [uncurry_apply_pair])
              | (have noSettle := hs3.2 relisten
                 subst s3
                 by_cases listener : row'.incarnation.state = .Listen <;>
                   first
                   | (have same := hs.symm.trans listener
                      contradiction)
                   | (have noFlag : wasSynReceived row2.incarnation.state = false := by
                        apply Bool.eq_false_iff.mpr
                        intro flag
                        exact relisten ⟨(wasSynReceived_true _).1 flag, listener⟩
                      simp only [noFlag, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok])
                   | exact False.elim (listener hs)
                   | try simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok])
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
                simp only [hpend, Bool.true_or, Bool.false_or, TcpLayerTopCloseSpec.resetTimestampValue, hs] at howe <;>
                simp only [hpend, bind_ok, Bool.false_eq_true, ↓reduceIte, hends] <;>
                erw [howe, bind_ok]
            | ResetAck q =>
              refine ⟨fun h => (by cases h), fun s4 _ howe => ?_⟩
              cases hpend : row'.reports.pending <;>
                simp only [hpend, Bool.true_or, Bool.false_or, TcpLayerTopCloseSpec.resetTimestampValue, hs] at howe <;>
                simp only [hpend, bind_ok, Bool.false_eq_true, ↓reduceIte, hends] <;>
                erw [howe, bind_ok]))

/-- `take_general_after_tick_row_spec` for a segment without timestamps. -/
private theorem after_tick_row_without_stamps (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 : Tcp M Bf Rn Rw Ow)
    (closed : Bool) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : sg.stamps = none ∧ present = false ∧ ecr = 0#u32)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (closed, s2))
    (hselect : if closed then Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) else initial = at_)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hstate : row2.incarnation.state = .SynReceived)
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
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) := by
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) := by
    obtain ⟨option, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have notSynSent : row2.incarnation.state ≠ .SynSent := by
    rw [hstate]
    intro h
    cases h
  have noOpeningReset : Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem s2 at_ row2 sg
      decoded.options.mss selected notSynSent]
    simp only [hstate, Bool.and_false]
  unfold Tcp.take_general
  rw [hclk, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hdec, bind_ok]
  dsimp only
  rw [hseg, bind_ok, hign, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hst, rfl, rfl⟩ := hmarks
  simp only [hst, bind_ok, uncurry_apply_pair]
  rw [seg_stamps_none sg hst]
  take_after_stamps

/-- `take_general_after_tick_row_spec` for a segment with timestamps. -/
private theorem after_tick_row_with_stamps (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 : Tcp M Bf Rn Rw Ow)
    (closed : Bool) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : ∃ e, sg.stamps = some (ecr, e) ∧ present = true)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (closed, s2))
    (hselect : if closed then Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) else initial = at_)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hstate : row2.incarnation.state = .SynReceived)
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
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) := by
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) := by
    obtain ⟨option, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have notSynSent : row2.incarnation.state ≠ .SynSent := by
    rw [hstate]
    intro h
    cases h
  have noOpeningReset : Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem s2 at_ row2 sg
      decoded.options.mss selected notSynSent]
    simp only [hstate, Bool.and_false]
  unfold Tcp.take_general
  rw [hclk, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hdec, bind_ok]
  dsimp only
  rw [hseg, bind_ok, hign, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨e, hst, rfl⟩ := hmarks
  simp only [hst, bind_ok, uncurry_apply_pair]
  rw [seg_stamps_some sg _ hst]
  take_after_stamps

/-- After the arrival tick, the real take uses either the retained slot or
the slot found by redispatch. The reset gate, row writeback, and any listener
settlement use that same selected slot. -/
theorem take_general_after_tick_row_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 : Tcp M Bf Rn Rw Ow)
    (closed : Bool) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (closed, s2))
    (hselect : if closed then Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) else initial = at_)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hstate : row2.incarnation.state = .SynReceived)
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
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) := by
  -- One lemma per way the segment's timestamps read: each proves the take
  -- for both ways the tick can leave the slot.
  rcases hmarks with hmarks | hmarks
  · exact after_tick_row_without_stamps
      mem laws s net bytes sy ce now now1 decoded sg initial at_ clocked s2 closed row2 back ends wr present ecr
      hclk hdec hseg hign hmarks hfind htick hselect hmut hstate hends hrw
  · exact after_tick_row_with_stamps
      mem laws s net bytes sy ce now now1 decoded sg initial at_ clocked s2 closed row2 back ends wr present ecr
      hclk hdec hseg hign hmarks hfind htick hselect hmut hstate hends hrw

/-- `Tcp.take_general` on a segment `find_for` sends to slot `at_`, when
`tick_row_for_take` left the slot open (`false`) as `s2` holding `row2`:
`Untaken` when the reset ring is full and the row would owe a reset, else
the row takes the segment (`arrive_row_with`), the host settles a return to
LISTEN (`SettleStep`), notes the row's report, and a reply the row gives is
owed with `owe_with_ts`. -/
theorem take_general_synReceived_spec (mem : memory.Memory M Bf Rn Rw Ow)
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
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.incarnation.state = .SynReceived)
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
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) :=
  take_general_after_tick_row_spec mem laws s net bytes sy ce now now1 decoded sg
    at_ at_ { s with clock := now1 } s2 false row2 back ends wr present ecr hclk hdec hseg
    hign hmarks hfind htick rfl hmut hst2 hends hrw

#print axioms take_general_after_tick_row_spec

/-- The arrival continues at the same slot when its tick does not close it.
When the tick closes it, the subsequent native lookup either selects an
occupied slot in the updated host or finds no match. -/
theorem find_after_tick_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (ticked : Tcp M Bf Rn Rw Ow)
    (slot : Usize) (current : conn.Conn Bf Rn) (closed : Bool)
    (net : fictionet_proto_tcp.segment.Network) (sourcePort destinationPort : U16)
    (present : SlotSome mem ticked slot current) :
    (∃ selected row, SlotSome mem ticked selected row ∧
      (if closed then
        Tcp.find_for mem ticked net sourcePort destinationPort = ok (some selected)
       else slot = selected)) ∨
    (closed = true ∧ Tcp.find_for mem ticked net sourcePort destinationPort = ok none) := by
  cases closed
  · exact Or.inl ⟨slot, current, present, rfl⟩
  · obtain ⟨count, counted, _, _⟩ := present
    obtain ⟨result, lookup, found, _⟩ :=
      TcpLayerTopHandshakeSpecs.find_for_spec laws.rows ticked count counted
        net sourcePort destinationPort
    cases result with
    | none => exact Or.inr ⟨rfl, lookup⟩
    | some selected =>
      obtain ⟨row, selectedSlot, _⟩ := found selected rfl
      exact Or.inl ⟨selected, row, selectedSlot, lookup⟩

private theorem arrive_has_rst (seg : arrive.Seg) :
    arrive.has seg.flags arrive.RST = ok ((seg.flags &&& arrive.RST) != 0#u8) := by
  unfold arrive.has
  simp [lift]

/-- After the selected row expires and the second lookup finds no match,
the rest of the native take is exactly a closed-port take on the ticked host
at the effective clock. This lets the closed-port proof consume the actual
timer writeback and event prefix. -/
theorem take_general_after_tick_no_match_eq
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (clockTicked : Tcp.step_clock mem ticked eff = ok (eff, ticked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (guard : ((seg.flags &&& arrive.RST) != 0#u8) = false ∨
      ticked.owed_len ≠ Slice.len ((owedLaw laws).view ticked.owed)) :
    Tcp.take_general mem s net bytes syns ce now =
      Tcp.take_general mem ticked net bytes syns ce eff := by
  unfold Tcp.take_general
  simp only [clock, clockTicked, bind_ok, uncurry_apply_pair, decode, segment, keep,
    Bool.false_eq_true, ↓reduceIte, selected, tick, noMatch, arrive_has_rst]
  rcases guard with hRst | hSpace
  · simp [hRst]
  · simp [((owedLaw laws).as_ref ticked.owed), bind_ok, hSpace]

#print axioms take_general_after_tick_no_match_eq

/-- When the tick closes the selected row, a second lookup with no match takes
the closed-port path in the actual arrival. Both outcomes retain the tick's
writeback. The closed outcome also applies the exact reset queue operation. -/
theorem take_general_after_tick_no_match_spec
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
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      Tcp.take_general mem s net bytes syns ce now = ok (.Untaken, ticked)) ∧
    (ticked.owed_len ≠ Slice.len ((owedLaw laws).view ticked.owed) ∨
      ((seg.flags &&& arrive.RST) != 0#u8) = true →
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
    rw [(owedLaw laws).as_ref, bind_ok, arrive_has_rst, bind_ok]
    constructor
    · intro full rst
      simp [full, rst]
    · rintro (space | rst) ends reply after endsEq replyEq owe <;>
        simp [*, bind_ok]

/-- A reset after expiry takes the closed-port path regardless of ring
space. It queues nothing and preserves the underlying queue view. -/
theorem take_general_after_tick_no_match_rst_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (rst : ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    ∃ owed', (owedLaw laws).view owed' = (owedLaw laws).view ticked.owed ∧
      Tcp.take_general mem s net bytes syns ce now = ok (.Closed, { ticked with owed := owed' }) := by
  obtain ⟨present, echo, stamp⟩ := stampMarks_exists seg
  obtain ⟨ends, endsRun⟩ : ∃ ends,
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends := by
    cases net <;> exact ⟨_, rfl⟩
  have resetRun : arrive.reset_for seg = ok .None := by
    unfold arrive.reset_for
    simp [arrive_has_rst, rst, bind_ok]
  obtain ⟨back, mutate, unchanged⟩ := (owedLaw laws).as_mut ticked.owed
  refine ⟨back ((owedLaw laws).view ticked.owed), unchanged _ rfl, ?_⟩
  apply (take_general_after_tick_no_match_spec mem laws s clocked ticked net bytes syns ce now eff
    decoded seg slot present echo clock decode segment keep stamp selected tick noMatch).2
    (Or.inr rst) ends .None _ endsRun resetRun
  unfold Tcp.owe_with_ts
  rw [mutate, bind_ok]
  simp only [uncurry_apply_pair]
  split <;> rfl

#print axioms take_general_after_tick_no_match_rst_spec
#print axioms take_general_after_tick_no_match_spec
#print axioms find_after_tick_spec

end TcpLayerTopHandshakeSynRecvTake
