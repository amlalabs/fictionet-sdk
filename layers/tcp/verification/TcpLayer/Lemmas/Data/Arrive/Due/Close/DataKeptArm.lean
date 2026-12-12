import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakePredictedStateAckDue
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveDueClose

variable {cookieKey : Option TcpCookieKey}

/-! # Phase 2: a data arrival whose due tick closes the open row

A data segment (no `<FIN>`) for an open data row (ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2, CLOSE-WAIT) whose wake is reached at the arrival clock.

* `take_with_ce_due_to_general_received`: header prediction in `Tcp.take`
  tests `seq.reached wake now1` and fails on a due row, so the take is
  `Tcp.take_general` on the same rows, as for a `<FIN>` or a closing row
  (`TcpLayerTopCloseArriveUntaken.take_with_ce_phase3_to_general_received`).
* `data_due_public_take_general`: the public arrival is that general take.
* `arrive_data_transport`: the decoded group verdict before any row.
-/

variable {M Bf Rn Rw Ow : Type}

/-- A segment for an open data row whose wake is reached at the stepped clock
skips header prediction: `Tcp.take` reads `seq.reached wake now1 = true` and
enters `Tcp.take_general` on rows observationally equal to the host's. -/
theorem take_with_ce_due_to_general_received
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {i : Usize} {row : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hopen : IsOpenDataState row.state)
    (hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (one : ∀ sp dp, TcpLayerFlow.OneConnection mem s.rows net sp dp := by one_connection) :
    let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    let sClk : Tcp M Bf Rn Rw Ow := { s with clock := now1 }
    ∃ rows', SameRows mem rows' s.rows ∧
      Tcp.take_with_ce mem s net bytes syns ce now =
        Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 := by
  intro now1 sClk
  have hsc : Tcp.step_clock mem s now = ok (now1, sClk) := by
    rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq]; rfl
  have htg_idem : ∀ rows', SameRows mem rows' s.rows →
      Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 =
      Tcp.take_general mem { s with rows := rows' } net bytes syns ce now := by
    intro rows' _
    rw [TcpLayerTakeGeneral.take_general_step mem { s with rows := rows' }]; rfl
  rw [TcpLayerTakeWithCe.take_with_ce_eq]
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [TcpLayerFlow.take_by_find_for laws.rows (by obtain ⟨n, hn, -⟩ := hslot; exact ⟨n, hn⟩) net one
        bytes syns now, TcpLayerFlow.takeWith_of_clock _ hsc]
    simp only [TcpLayerFlow.takeAfterClock, TcpLayerFlow.scanPredicted]
    obtain ⟨h20, -, -, -, hph⟩ := decode_received_ok_hdr_facts hdec
    have hge20 : Slice.len bytes >= 20#usize := by
      show (20#usize).val ≤ (Slice.len bytes).val; rw [Slice.len_val]; simpa using h20
    simp only [hge20, ↓reduceIte]
    obtain ⟨w0, i1, i2, w3, i3, i4, i5, w1, w2, w4, hlen,
      hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, rfl, rfl⟩ :=
      be32_hdr_ports_flags bytes h20 decoded hph
    simp only [hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, lift, bind_ok]
    set mask : U8 := ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)
    by_cases hfast : ((((UScalar.cast .Usize i3 = 5#usize) || (UScalar.cast .Usize i3 = 8#usize)) &&
        (hlen <= Slice.len bytes)) && ((decoded.fields.flags &&& mask) = arrive.ACK)) = true
    · simp only [hfast, ↓reduceIte]
      have hfind1 : Tcp.find_for mem sClk net decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
        find_for_congr_ok mem (s2 := s) ⟨rfl, fun _ => rfl⟩ net _ _ hfind
      rw [hfind1, bind_ok]
      dsimp only
      obtain ⟨o, back, ho, hmut⟩ := (laws.rows).1 sClk.rows i
      obtain ⟨_, _, _, hrow⟩ := hslot
      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sClk.rows i = ok (some row) := hrow
      rw [hrow1] at ho; obtain rfl := ok_inj ho
      rw [TcpEffect.Tcp.take_predicted_eq, hmut, bind_ok]; simp only [uncurry_apply_pair]
      have hwire : ∃ w, seq.wire row.recv.next = ok w := by exact ⟨_, TcpEffect.wire_eq _⟩
      obtain ⟨wr, hwr⟩ := hwire
      have hbr : seq.reached row.timers.wake now1 = ok true := by
        have h1 : row.timers.wake ≤ now1 := hdue.1
        have h2 : row.timers.wake < seq.FAR := hdue.2
        rw [TcpLayerTier1.reached_eq_le_lt]
        simp [h1, h2]
      have hsame_t : SameRows mem (back (some row)) s.rows := by
        obtain ⟨hcnt, hget⟩ := (laws.rows).2.1 sClk.rows i row back hmut row
        refine ⟨hcnt, fun j => ?_⟩
        rw [hget j]
        by_cases hji : j = i
        · subst hji; simp [hrow]
        · simp [hji, sClk]
      cases hs : row.state <;> simp only [IsOpenDataState, hs] at hopen
      -- FIN-WAIT-1 and CLOSE-WAIT go on to `take_predicted_state_ack`, which declines a due row
      case FinWait1 | CloseWait =>
        obtain ⟨hcnt1, hget1⟩ := (laws.rows).2.1 sClk.rows i row back hmut row
        obtain ⟨o2, back2, hrd2, hmut2⟩ := (laws.rows).1 (back (some row)) i
        rw [hget1 i] at hrd2
        simp only [↓reduceIte] at hrd2
        obtain rfl := (ok_inj hrd2).symm
        obtain ⟨hcnt2, hget2⟩ := (laws.rows).2.1 (back (some row)) i row back2 hmut2 row
        have hsame2 : SameRows mem (back2 (some row)) s.rows := by
          refine ⟨hcnt2.trans hsame_t.1, fun j => ?_⟩
          rw [hget2 j]
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]; rw [← hsame_t.2 j, hget1 j]; simp
          · simp only [hji, ↓reduceIte]; exact hsame_t.2 j
        have hge' : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
          unfold fictionet_proto_tcp.segment.FIXED_LEN; exact not_lt.mpr hge20
        refine ⟨back2 (some row), hsame2, ?_⟩
        all_goals
          cases hfn : row.send.fin <;> cases hid : row.idle <;>
            (simp only [hs, hfn, hid, bind_ok, uncurry_apply_pair, hwr, hbr,
              eq_self_iff_true, not_true_eq_false, decide_false, decide_not, Bool.decide_eq_true,
              Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
             rw [← hs, ← hfn, ← hid];
             rw [TcpLayerTakePredictedStateAckDeclined.take_predicted_state_ack_due mem _ i bytes now1 row back2
               w1 w2 w3 w4 i3 i4 hlen hge' hw1 hw2 hw3 hi3 hi4 hw4 hhlen hmut2 hbr];
             simp only [bind_ok, uncurry_apply_pair])
      all_goals
        refine ⟨back (some row), hsame_t, ?_⟩
        cases hfn : row.send.fin <;> cases hid : row.idle <;>
          (simp only [hs, hfn, hid, bind_ok, uncurry_apply_pair, hwr, hbr,
            eq_self_iff_true, not_true_eq_false, decide_false, decide_not, Bool.decide_eq_true,
            Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
           rw [← hs, ← hfn, ← hid])
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, (htg_idem s.rows ⟨rfl, fun _ => rfl⟩).symm⟩

/-- A transport arrival selecting a row uses the decoded group verdict before
touching the row (`TcpLayerTopCloseArrivalRoute.arrive_close_transport`, from a
`TargetsRow` of either `<FIN>` flag). -/
theorem arrive_data_transport
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key cookieKey s l h) (target : TargetsRow mem s b i row hasFin)
    (unicast : DestinationUnicast b → ArriveObl mem laws config key cookieKey s l h now b) :
    ArriveObl mem laws config key cookieKey s l h now b := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses, network, datagram, decode,
    _, _, _, _, _⟩ := target
  subst b
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', datagram',
    _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [datagram] at datagram'
  obtain rfl := Result.ok_injective datagram'
  cases group : input.facts.broadcastDestination with
  | true =>
      obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
      have hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
          time ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now := by
        intro event member time recorded
        have before := rel.clock_inv.host_time_le event member time recorded
        rw [rel.clock_inv.clock_eq] at before
        exact Nat.le_trans before (Nat.le_max_right _ _)
      obtain ⟨seg, wire, _⟩ := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Ok decoded) decode
      have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
        cases net <;> exact wire
      exact arrive_transport_group now eff proto dg src dst net bytes input seg rel effVal
        hostTime (clockOnly s now eff group clock) group inputBytes inputLocal pairNet below received
  | false =>
      apply unicast
      intro p d s' d' n' transport readAddr readNetwork
      cases transport
      rw [addresses] at readAddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective readAddr)
      rw [network] at readNetwork
      obtain rfl := Option.some.inj (Result.ok_injective readNetwork)
      exact broadcast.symm.trans group

section Arms

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize)

/-- The data arrival after a due tick that kept the open data row in its
state: the public take on `start` stepped the clock and ticked slot `i`
(`closed = false`) to `after`, whose slot `i` holds `current` in the row's
state, with the tick's events, records and timing. What remains is the data
segment on `current`. -/
def DataKeptArm (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {rows : Rw} {after : Tcp M Bf Rn Rw Ow} {current : conn.Conn Bf Rn}
    {events : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)},
    TcpTopRel mem laws config key cookieKey s l h →
    TargetsRow mem s b i row false →
    IsOpenDataState row.state →
    (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
    DestinationUnicast b →
    TcpTopRel mem laws config key cookieKey { s with rows := rows } l h →
    (∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem { s with rows := rows } i row ∧ ce_of net dg = ok ce) →
    TargetsRow mem { s with rows := rows } b i row false →
    (∀ r final, Tcp.take_general mem { s with rows := rows } net bytes sy ce now =
        ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final)) →
    Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) →
    Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (false, after) →
    TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after i →
    SlotSome mem after i current →
    current.state = row.state →
    TcpTopRel mem laws config key cookieKey after (l ++ events) h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey after cs (l ++ events) →
    NotBeforeInv mem laws after cs (l ++ events) →
    DueInv mem laws after cs (l ++ events) →
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events →
    OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val →
    ArriveObl mem laws config key cookieKey s l h now b

end Arms

#print axioms take_with_ce_due_to_general_received
#print axioms arrive_data_transport

end TcpLayerTopDataArriveDueClose
