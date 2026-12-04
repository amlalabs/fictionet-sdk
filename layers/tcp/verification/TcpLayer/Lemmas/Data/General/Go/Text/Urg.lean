import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Scoreboard

/-! # The urgent pointer of a processed segment (`TcpLayerTopDataGeneralGoTextUrg`)

RFC 9293 section 3.10.7.4, sixth check, ESTABLISHED, FIN-WAIT-1 and
FIN-WAIT-2: "If the URG bit is set, RCV.UP <- max(RCV.UP,SEG.UP), and signal
the user that the remote side has urgent data if the urgent pointer (RCV.UP)
is in advance of the data consumed." `arrive_text`'s `note_urgent` does it on
a row before the peer's FIN (`ArriveTextOpenPost`'s urgent part).

`urgent_report_log`: the urgent report the run queued, `urgentReport c c6 sg`
(`some n` when `note_urgent` signalled on `c`, with `n =
reports.urgent_remaining`), is the one `proc_rx_react_burst_ok` takes: its
`hurg_ok` (a report is owed) and `hurg_new` (an owed report is queued) hold,
given the remaining count `note_urgent` leaves (RCV.UP less the octets
consumed). It reads no text, FIN or verdict.

`text_urgent_open`: from the row `c` `arrive_text` starts from to the row
`c6` it leaves, on a segment `sg` without FIN (the decoded segment is that of
`sl`, which agrees with `sg` on the sequence number and the URG bit: the same
segment, or the segment with the FIN that `sg` is without),

* `c6` meets `RxUrgentAt` (`RowMatchesInc.rx_urgent_sync`) against the log
  with the arrival appended;
* the remaining count of the report is the one `urgent_report_log` reads;
* the report fields are `UrgentSet` (`note_urgent` signalled) or unchanged;
* the two row facts the proof uses carry over to `c6`.

The two row facts are hypotheses: RCV.UP is at least IRS + 1 (`hlo`), and
an urgent offset past the octets the user received has been signalled
(`hsig`, the converse of `rx_urgent_sync`'s second clause). `note_urgent` and
RECEIVE keep both; they are not fields of `RowMatchesInc` today. The decoded
segment's urgent pointer is the run's (`hurgp`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerArrive (ofNat32)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextUrg

/-- The urgent part of `ArriveTextOpenPost`: `note_urgent`'s effect on RCV.UP,
the consumed count, the signal and the reports (RFC 9293 section 3.10.7.4,
sixth check), with the state and IRS kept. It holds for every text stage on
an ESTABLISHED row, a retained FIN or not. -/
def ArriveTextUrgentPost {B E : Type} (c c' : conn.Conn B E) (seg : arrive.Seg) : Prop :=
  let urg_on := ((seg.flags &&& arrive.URG) != 0#u8)
  let cons := c.recv.next.val - c.recv_buffer.len.val
  let up := lifted c.recv.next.val ((seg.seq.val + seg.urgent.val) % 4294967296)
  let newUrg := if urg_on then max c.recv.urgent.val up else c.recv.urgent.val
  let notify := urg_on && decide (cons < up) &&
    ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))
  c'.state = c.state ∧ c'.recv.irs = c.recv.irs ∧
  c'.recv.urgent.val = newUrg ∧
  c'.recv_cold.urgent_signaled = (notify || c.recv_cold.urgent_signaled) ∧
  (notify = true →
    c'.reports = { c.reports with urgent := true, urgent_remaining := c'.reports.urgent_remaining, pending := true } ∧
    c'.reports.urgent_remaining.val = newUrg - cons) ∧
  (notify = false → c'.reports = c.reports)

/-- `ArriveTextOpenPost` carries its urgent part. -/
theorem urgentPost_of_open {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hpost : ArriveTextOpenPost lwB lwE c c' seg bytes) : ArriveTextUrgentPost c c' seg := by
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, hU, -, -, hS, hN1, hN2, -⟩ := hpost
  exact ⟨by rw [heq], by rw [heq], hU, hS, hN1, hN2⟩

/-- A text stage on a segment with URG clear that keeps RCV.UP, the cold
receive state, the reports, the state and IRS meets `ArriveTextUrgentPost`. -/
theorem urgentPost_of_kept {B E : Type} {c c' : conn.Conn B E} {seg : arrive.Seg}
    (noUrg : (seg.flags &&& arrive.URG) = 0#u8)
    (state : c'.state = c.state) (irs : c'.recv.irs = c.recv.irs)
    (urgent : c'.recv.urgent = c.recv.urgent) (cold : c'.recv_cold = c.recv_cold)
    (reports : c'.reports = c.reports) : ArriveTextUrgentPost c c' seg := by
  have off : ((seg.flags &&& arrive.URG) != 0#u8) = false := by rw [noUrg]; rfl
  dsimp only [ArriveTextUrgentPost]
  rw [off]
  refine ⟨state, irs, ?_, ?_, fun h => ?_, fun _ => reports⟩
  · rw [urgent]; rfl
  · rw [cold]; rfl
  · simp at h

/-- A text stage whose urgent step (`note_urgent` when URG is set, the row itself
when not) leaves `u`, and which then keeps `u`'s RCV.UP, cold receive state and
reports, with the state and IRS of `c`, meets `ArriveTextUrgentPost`. -/
theorem urgentPost_of_stage {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) {c u c' : conn.Conn B E} {seg : arrive.Seg}
    (ring : RingWf lwB c.recv_buffer) (bounded : c.recv.next.val < 2 ^ 62)
    (fresh : c.recv.fin = false)
    (stage : (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
      arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok u)
    (state : c'.state = c.state) (irs : c'.recv.irs = c.recv.irs)
    (urgent : c'.recv.urgent = u.recv.urgent) (cold : c'.recv_cold = u.recv_cold)
    (reports : c'.reports = u.reports) : ArriveTextUrgentPost c c' seg := by
  obtain ⟨u', stage', -, -, -, -, -, pointer, -, -, signal, notified, quiet⟩ :=
    arrive_urgent_stage_spec lwB c seg ring bounded fresh
  obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans stage)
  dsimp only [ArriveTextUrgentPost]
  refine ⟨state, irs, by rw [urgent]; exact pointer, by rw [cold]; exact signal, fun h => ?_,
    fun h => by rw [reports]; exact quiet h⟩
  rw [reports]
  exact notified h

/-- A control bit as `arrive.has` reads it is the octet test the run makes. -/
theorem bne_zero_eq_flag {f b : U8} {v : Bool} (hh : arrive.has f b = ok v) :
    ((f &&& b) != 0#u8) = v := by
  obtain ⟨r, hr, hp⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.has_spec f b)
  rw [hh] at hr
  rw [TcpLayerArrive.ok_inj hr, hp]
  by_cases h : f &&& b = 0#u8
  · have h0 : (f &&& b).val = 0 := by rw [h]; rfl
    rw [UScalar.val_and] at h0; simp [h, h0]
  · have h0 : (f &&& b).val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    rw [UScalar.val_and] at h0; simp [h, h0]

/-- Whether `note_urgent` signals urgent data on row `c` for segment `sg`. -/
def urgentNotify {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : Bool :=
  let up := lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)
  ((sg.flags &&& arrive.URG) != 0#u8) &&
    decide (c.recv.next.val - c.recv_buffer.len.val < up) &&
    ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))

/-- The urgent report the run queued: the octets left to the urgent pointer
when `note_urgent` signalled. -/
def urgentReport {B E : Type} (c c6 : conn.Conn B E) (sg : arrive.Seg) : Option Nat :=
  if urgentNotify c sg then some c6.reports.urgent_remaining.val else none

/-- `note_urgent` reads only the segment's sequence number, urgent pointer and
URG bit, so two segments that agree on them (a segment and the same segment
without its FIN) signal alike. -/
theorem urgentNotify_congr {B E : Type} (c : conn.Conn B E) {sg sl : arrive.Seg}
    (hslq : sl.seq = sg.seq) (hslp : sl.urgent.val = sg.urgent.val)
    (hslu : ((sl.flags &&& arrive.URG) != 0#u8) = ((sg.flags &&& arrive.URG) != 0#u8)) :
    urgentNotify c sl = urgentNotify c sg := by
  simp only [urgentNotify, hslq, hslp, hslu]

/-- **The urgent report against the log** (RFC 9293 section 3.10.7.4, sixth
check): the report `urgentReport c c6 sg` of a run whose `note_urgent`, on the
row `c`, leaves `c6`'s remaining count at RCV.UP (`max` of the old RCV.UP and
SEG.UP) less the octets consumed (`hrem`), is the one `proc_rx_react_burst_ok`
takes: its `hurg_ok` (a report is owed) and `hurg_new` (an owed report is
queued) hold. It reads no text, no FIN and no verdict. -/
theorem urgent_report_log {B E : Type} {c c6 : conn.Conn B E} {sg : arrive.Seg}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hseg : SegRel sg x.seg)
    (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hph : phase a p ≠ .synSent)
    (hest : phase a (p ++ [.received x]) = .synchronized)
    (hpfin : (peerFinSeq a p).isNone = true)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hnxt_rcvd : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p)
    (hrcvd : rcvdData a p = dl + c.recv_buffer.len.val)
    (hold : RxUrgentAt c a p dl)
    (hlo : c.recv.irs.val + 1 ≤ c.recv.urgent.val)
    (hsig : c.recv_cold.urgent_signaled = false → ∀ v, rcvUpOffset a p = some v → v ≤ dl)
    (hrem : urgentNotify c sg = true → c6.reports.urgent_remaining.val =
      max c.recv.urgent.val (lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
        (c.recv.next.val - c.recv_buffer.len.val)) :
    (∀ n, urgentReport c c6 sg = some n →
      phase a (p ++ [.received x]) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
      ∃ uOff, rxUrgentOffset a p x = some uOff ∧ dl < uOff ∧
        (match rcvUpOffset a p with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true ∧
        n = uOff - dl) ∧
    (phase a (p ++ [.received x]) = .synchronized → (peerFinSeq a p).isNone = true →
      ∀ uOff, rxUrgentOffset a p x = some uOff → dl < uOff →
      (match rcvUpOffset a p with
       | none => true
       | some v => decide (v ≤ dl) || decide (v < uOff)) = true →
      ∃ n, urgentReport c c6 sg = some n ∧ n = uOff - dl) := by
  -- The run's URG test is the decoded flag.
  have hurg_eq : ((sg.flags &&& arrive.URG) != 0#u8) = x.seg.header.flags.urg := by
    rw [bne_zero_eq_flag (TcpLayerArrive.has_urg sg.flags), ← hseg.flags]
  -- The urgent pointer in sequence numbers.
  have hu : (x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat).toNat =
      (sg.seq.val + sg.urgent.val) % 4294967296 := by
    simp only [UInt32.toNat_add, hseg.seq_toNat, ofNat32, hurgp, Nat.reducePow]
    omega
  have hrx : rxUrgentOffset a p x =
      if x.seg.header.flags.urg then
        some (lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296) -
          (c.recv.irs.val + 1))
      else none := by
    rw [rxUrgentOffset_open a p x c.recv.irs.val c.recv.next.val hph hnxt hnxt_rcvd]
    simp only [hu]
  have hnot : urgentNotify c sg =
      (x.seg.header.flags.urg &&
        decide (c.recv.next.val - c.recv_buffer.len.val <
          lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) &&
        ((!c.recv_cold.urgent_signaled) ||
          decide (c.recv.urgent.val <
            lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)))) := by
    unfold urgentNotify; simp only [hurg_eq]
  have hcons_eq : c.recv.next.val - c.recv_buffer.len.val = c.recv.irs.val + 1 + dl := by omega
  generalize hLg : lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296) = L
    at hrx hnot hrem
  generalize hNg : urgentNotify c sg = nt at hnot hrem
  have hrep_t : nt = true → urgentReport c c6 sg = some c6.reports.urgent_remaining.val := by
    intro ht; unfold urgentReport; simp [hNg, ht]
  have hrep_f : nt = false → urgentReport c c6 sg = none := by
    intro ht; unfold urgentReport; simp [hNg, ht]
  obtain ⟨hold1, hold2⟩ := hold
  -- RCV.UP before the arrival, in stream positions.
  have hU0 : (rcvUpOffset a p = none → c.recv.urgent.val = c.recv.irs.val + 1 ∧
        c.recv_cold.urgent_signaled = false) ∧
      (∀ v0, rcvUpOffset a p = some v0 → c.recv.urgent.val = c.recv.irs.val + 1 + v0) := by
    refine ⟨fun h => ?_, fun v0 h => (hold2 v0 h).1⟩
    obtain ⟨h1, h2⟩ := hold1 h
    exact ⟨Nat.le_antisymm h2 hlo, h1⟩
  cases hg : x.seg.header.flags.urg with
  | false =>
    rw [hg] at hrx hnot
    simp only [Bool.false_eq_true, ↓reduceIte] at hrx
    simp only [Bool.false_and] at hnot
    subst hnot
    have hr0 := hrep_f rfl
    exact ⟨fun n hn => (by rw [hr0] at hn; cases hn),
      fun _ _ uOff hx => (by rw [hrx] at hx; cases hx)⟩
  | true =>
    rw [hg] at hrx hnot
    simp only [↓reduceIte] at hrx
    simp only [Bool.true_and] at hnot
    have hrxs : rxUrgentOffset a p x = some (L - (c.recv.irs.val + 1)) := hrx
    -- When `note_urgent` signals, RCV.UP was at most the new pointer.
    have hmax : nt = true → c.recv.irs.val + 1 + dl < L ∧ c.recv.urgent.val ≤ L := by
      intro ht
      rw [ht] at hnot
      have hn2 := hnot.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hn2
      obtain ⟨hlt, hsg⟩ := hn2
      refine ⟨by omega, ?_⟩
      rcases hsg with hs | hs
      · cases ho : rcvUpOffset a p with
        | none => have := (hU0.1 ho).1; omega
        | some v0 => have := hU0.2 v0 ho; have := hsig hs v0 ho; omega
      · omega
    refine ⟨?_, ?_⟩
    · -- `hurg_ok`
      intro n hn
      cases ht : nt
      · rw [hrep_f ht] at hn; cases hn
      · rw [hrep_t ht] at hn
        obtain rfl := Option.some.inj hn
        obtain ⟨hlt, hle⟩ := hmax ht
        have hrm := hrem ht
        rw [Nat.max_eq_right hle] at hrm
        refine ⟨hest, hpfin, L - (c.recv.irs.val + 1), hrxs, by omega, ?_, by omega⟩
        rw [ht] at hnot
        have hn2 := hnot.symm
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hn2
        obtain ⟨-, hsg⟩ := hn2
        cases ho : rcvUpOffset a p with
        | none => rfl
        | some v0 =>
          have hu0 := hU0.2 v0 ho
          rcases hsg with hs | hs
          · have := hsig hs v0 ho
            simp [this]
          · have : v0 < L - (c.recv.irs.val + 1) := by omega
            simp [this]
    · -- `hurg_new`
      intro _ _ uOff hx hlt hm
      rw [hrxs] at hx
      obtain rfl := Option.some.inj hx
      have hnt : nt = true := by
        rw [hnot]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨by omega, ?_⟩
        cases ho : rcvUpOffset a p with
        | none => exact Or.inl (hU0.1 ho).2
        | some v0 =>
          rw [ho] at hm
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
          rcases hm with hm | hm
          · exact Or.inl ((hold2 v0 ho).2 hm)
          · have := hU0.2 v0 ho; exact Or.inr (by omega)
      obtain ⟨-, hle⟩ := hmax hnt
      have hrm := hrem hnt
      rw [Nat.max_eq_right hle] at hrm
      refine ⟨c6.reports.urgent_remaining.val, hrep_t hnt, by omega⟩

#print axioms urgent_report_log

theorem text_urgent_open {B E : Type}
    {c c6 : conn.Conn B E} {sg sl : arrive.Seg}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hpost : ArriveTextUrgentPost c c6 sg)
    (hseg : SegRel sl x.seg) (hslq : sl.seq = sg.seq)
    (hslu : ((sl.flags &&& arrive.URG) != 0#u8) = ((sg.flags &&& arrive.URG) != 0#u8))
    (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hph : phase a p ≠ .synSent)
    (hest : phase a (p ++ [.received x]) = .synchronized)
    (hpfin : (peerFinSeq a p).isNone = true)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hnxt_rcvd : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p)
    (hrcvd : rcvdData a p = dl + c.recv_buffer.len.val)
    (hold : RxUrgentAt c a p dl)
    (hlo : c.recv.irs.val + 1 ≤ c.recv.urgent.val)
    (hsig : c.recv_cold.urgent_signaled = false → ∀ v, rcvUpOffset a p = some v → v ≤ dl) :
    RxUrgentAt c6 a (p ++ [.received x]) dl ∧
    (urgentNotify c sg = true → c6.reports.urgent_remaining.val =
      max c.recv.urgent.val (lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
        (c.recv.next.val - c.recv_buffer.len.val)) ∧
    (∀ n, urgentReport c c6 sg = some n →
      c6.reports =
        { c.reports with urgent := true, urgent_remaining := c6.reports.urgent_remaining, pending := true } ∧
      c6.reports.urgent_remaining.val = n) ∧
    (urgentReport c c6 sg = none → c6.reports = c.reports) ∧
    c6.recv.irs.val + 1 ≤ c6.recv.urgent.val ∧
    (c6.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset a (p ++ [.received x]) = some v → v ≤ dl) := by
  dsimp only [ArriveTextUrgentPost] at hpost
  obtain ⟨-, hirs6, hU6, hS6, hN1, hN2⟩ := hpost
  -- The remaining count `note_urgent` reports, when it signals.
  have hrem : urgentNotify c sg = true → c6.reports.urgent_remaining.val =
      max c.recv.urgent.val (lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
        (c.recv.next.val - c.recv_buffer.len.val) := by
    intro ht
    have hon : ((sg.flags &&& arrive.URG) != 0#u8) = true := by
      unfold urgentNotify at ht
      simp only [Bool.and_eq_true] at ht
      exact ht.1.1
    rw [(hN1 ht).2, ite_eq_left hon]
  -- (stated before the generalizations below, which would rewrite it)
  refine (fun (H : _ ∧ _) => ⟨H.1, hrem, H.2⟩) ?_
  -- The run's URG test is the decoded flag.
  have hurg_eq : ((sg.flags &&& arrive.URG) != 0#u8) = x.seg.header.flags.urg := by
    rw [← hslu, bne_zero_eq_flag (TcpLayerArrive.has_urg sl.flags), ← hseg.flags]
  -- The urgent pointer in sequence numbers.
  have hu : (x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat).toNat =
      (sg.seq.val + sg.urgent.val) % 4294967296 := by
    simp only [UInt32.toNat_add, hseg.seq_toNat, hslq, ofNat32, hurgp, Nat.reducePow]
    omega
  have hrx : rxUrgentOffset a p x =
      if x.seg.header.flags.urg then
        some (lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296) -
          (c.recv.irs.val + 1))
      else none := by
    rw [rxUrgentOffset_open a p x c.recv.irs.val c.recv.next.val hph hnxt hnxt_rcvd]
    simp only [hu]
  have hup' := rcvUpOffset_snoc_process_open a p x hact hest hpfin
  have hnot : urgentNotify c sg =
      (x.seg.header.flags.urg &&
        decide (c.recv.next.val - c.recv_buffer.len.val <
          lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) &&
        ((!c.recv_cold.urgent_signaled) ||
          decide (c.recv.urgent.val <
            lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)))) := by
    unfold urgentNotify; simp only [hurg_eq]
  rw [hurg_eq] at hU6 hS6 hN1 hN2
  rw [← hnot] at hS6 hN1 hN2
  have hcons_eq : c.recv.next.val - c.recv_buffer.len.val = c.recv.irs.val + 1 + dl := by omega
  generalize hLg : lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296) = L
    at hU6 hrx hnot hN1
  generalize hNg : urgentNotify c sg = nt at hS6 hN1 hN2 hnot
  have hrep_t : nt = true → urgentReport c c6 sg = some c6.reports.urgent_remaining.val := by
    intro ht; unfold urgentReport; simp [hNg, ht]
  have hrep_f : nt = false → urgentReport c c6 sg = none := by
    intro ht; unfold urgentReport; simp [hNg, ht]
  obtain ⟨hold1, hold2⟩ := hold
  -- RCV.UP before the arrival, in stream positions.
  have hU0 : (rcvUpOffset a p = none → c.recv.urgent.val = c.recv.irs.val + 1 ∧
        c.recv_cold.urgent_signaled = false) ∧
      (∀ v0, rcvUpOffset a p = some v0 → c.recv.urgent.val = c.recv.irs.val + 1 + v0) := by
    refine ⟨fun h => ?_, fun v0 h => (hold2 v0 h).1⟩
    obtain ⟨h1, h2⟩ := hold1 h
    exact ⟨Nat.le_antisymm h2 hlo, h1⟩
  cases hg : x.seg.header.flags.urg with
  | false =>
    rw [hg] at hrx hnot hU6 hN1
    simp only [Bool.false_eq_true, ↓reduceIte] at hrx hU6
    simp only [Bool.false_and] at hnot
    subst hnot
    simp only [hrx] at hup'
    simp only [Bool.false_or] at hS6
    have hN2' := hN2 rfl
    have hr0 := hrep_f rfl
    refine ⟨⟨?_, ?_⟩,
      fun n hn => (by rw [hr0] at hn; cases hn), fun _ => hN2', ?_, ?_⟩
    · rw [hup', hS6, hirs6, hU6]; exact hold1
    · rw [hup', hirs6, hU6, hS6]; exact hold2
    · rw [hirs6, hU6]; exact hlo
    · rw [hS6, hup']; exact hsig
  | true =>
    rw [hg] at hrx hnot hU6 hN1
    simp only [↓reduceIte] at hrx hU6 hN1
    simp only [Bool.true_and] at hnot
    have hrxs : rxUrgentOffset a p x = some (L - (c.recv.irs.val + 1)) := hrx
    have hcase : ∀ v, rcvUpOffset a (p ++ [.received x]) = some v →
        (rcvUpOffset a p = none ∧ v = L - (c.recv.irs.val + 1)) ∨
        (∃ v0, rcvUpOffset a p = some v0 ∧ v = max v0 (L - (c.recv.irs.val + 1))) := by
      intro v hv
      rw [hup', hrxs] at hv
      cases ho : rcvUpOffset a p with
      | none => simp only [ho, Option.some.injEq] at hv; exact Or.inl ⟨rfl, hv.symm⟩
      | some v0 => simp only [ho, Option.some.injEq] at hv; exact Or.inr ⟨v0, rfl, hv.symm⟩
    have hsome : rcvUpOffset a (p ++ [.received x]) ≠ none := by
      rw [hup', hrxs]
      cases rcvUpOffset a p <;> simp
    -- When `note_urgent` signals, RCV.UP was at most the new pointer.
    have hmax : nt = true → c.recv.irs.val + 1 + dl < L ∧ c.recv.urgent.val ≤ L := by
      intro ht
      rw [ht] at hnot
      have hn2 := hnot.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hn2
      obtain ⟨hlt, hsg⟩ := hn2
      refine ⟨by omega, ?_⟩
      rcases hsg with hs | hs
      · cases ho : rcvUpOffset a p with
        | none => have := (hU0.1 ho).1; omega
        | some v0 => have := hU0.2 v0 ho; have := hsig hs v0 ho; omega
      · omega
    -- When it does not, the pointer is not past the octets received, or it was signalled.
    have hnone : nt = false → c.recv_cold.urgent_signaled = false → L ≤ c.recv.irs.val + 1 + dl := by
      intro hf hs
      rw [hf, hs] at hnot
      have hn2 := hnot.symm
      simp only [Bool.not_false, Bool.true_or, Bool.and_true, decide_eq_false_iff_not] at hn2
      omega
    refine ⟨⟨fun h => absurd h hsome, ?_⟩, ?_, ?_, ?_, ?_⟩
    · -- `rx_urgent_sync`
      intro v hv
      rw [hirs6, hU6]
      rcases hcase v hv with ⟨ho, rfl⟩ | ⟨v0, ho, rfl⟩
      · obtain ⟨hu0, hs0⟩ := hU0.1 ho
        refine ⟨?_, fun hle => ?_⟩
        · rcases Nat.le_total c.recv.urgent.val L with h | h
          · rw [Nat.max_eq_right h]; omega
          · rw [Nat.max_eq_left h]; omega
        · rw [hS6, hs0, Bool.or_false]
          cases ht : nt
          · rfl
          · have := (hmax ht).1; exfalso; omega
      · have hu0 := hU0.2 v0 ho
        refine ⟨?_, fun hle => ?_⟩
        · rcases Nat.le_total c.recv.urgent.val L with h | h
          · rw [Nat.max_eq_right h]
            rcases Nat.le_total v0 (L - (c.recv.irs.val + 1)) with h' | h'
            · rw [Nat.max_eq_right h']; omega
            · rw [Nat.max_eq_left h']; omega
          · rw [Nat.max_eq_left h]
            rcases Nat.le_total v0 (L - (c.recv.irs.val + 1)) with h' | h'
            · rw [Nat.max_eq_right h']; omega
            · rw [Nat.max_eq_left h']; omega
        · have hv0 : v0 ≤ dl := Nat.le_trans (Nat.le_max_left _ _) hle
          have hu1 : L - (c.recv.irs.val + 1) ≤ dl := Nat.le_trans (Nat.le_max_right _ _) hle
          rw [hS6, (hold2 v0 ho).2 hv0, Bool.or_false]
          cases ht : nt
          · rfl
          · have := (hmax ht).1; exfalso; omega
    · -- the report fields when signalled
      intro n hn
      cases ht : nt
      · rw [hrep_f ht] at hn; cases hn
      · rw [hrep_t ht] at hn
        obtain rfl := Option.some.inj hn
        exact ⟨(hN1 ht).1, rfl⟩
    · -- and when not
      intro hn
      cases ht : nt
      · exact hN2 ht
      · rw [hrep_t ht] at hn; cases hn
    · rw [hirs6, hU6]
      exact Nat.le_trans hlo (Nat.le_max_left _ _)
    · intro hs6 v hv
      rw [hS6] at hs6
      simp only [Bool.or_eq_false_iff] at hs6
      obtain ⟨hnf, hs0⟩ := hs6
      have hL := hnone hnf hs0
      rcases hcase v hv with ⟨-, rfl⟩ | ⟨v0, ho, rfl⟩
      · omega
      · have := hsig hs0 v0 ho
        rcases Nat.le_total v0 (L - (c.recv.irs.val + 1)) with h' | h'
        · rw [Nat.max_eq_right h']; omega
        · rw [Nat.max_eq_left h']; omega

#print axioms text_urgent_open

end TcpLayerTopDataGeneralGoTextUrg
