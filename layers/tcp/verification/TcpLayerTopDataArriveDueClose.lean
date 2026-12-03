import TcpLayerTopDataArriveDue
import TcpLayerStepClock
import TcpLayerTopCloseArriveOpenDueClose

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalInputs (PrepareTotal)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TickDeferredReceipt)
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveDueClose

/-- A segment for an open data row whose wake is reached at the stepped clock
skips header prediction: `Tcp.take` reads `seq.reached wake now1 = true` and
enters `Tcp.take_general` on rows observationally equal to the host's. -/
theorem take_with_ce_due_to_general_received {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {i : Usize} {row : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hopen : IsOpenDataState row.state)
    (hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) :
    let now1 : U64 := if now > s.clock then now else s.clock
    let sClk : Tcp M Bf Rn Rw Ow Ls := { s with clock := now1 }
    ∃ rows', SameRows mem rows' s.rows ∧
      Tcp.take_with_ce mem s net bytes syns ce now =
        Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 := by
  intro now1 sClk
  have hsc : Tcp.step_clock mem s now = ok (now1, sClk) := by
    rw [TcpLayerStepClock.step_clock_ite]
    by_cases hgt : now > s.clock <;> simp [now1, sClk, hgt]
  have htg_idem : ∀ rows', SameRows mem rows' s.rows →
      Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 =
      Tcp.take_general mem { s with rows := rows' } net bytes syns ce now := by
    intro rows' _
    unfold Tcp.take_general; simp only [TcpLayerStepClock.step_clock_ite]
    by_cases hgt : now > s.clock
    · have hnot : ¬ (now > now) := fun h => Nat.lt_irrefl _ h
      simp [now1, sClk, hgt, hnot]
    · simp [now1, sClk, hgt]
  unfold Tcp.take_with_ce
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Tcp.take
    rw [hsc, bind_ok]; simp only [uncurry_apply_pair]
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
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row sClk.rows i = ok (some row) := hrow
      rw [hrow1] at ho; obtain rfl := ok_inj ho
      rw [hmut, bind_ok]; simp only [uncurry_apply_pair]
      have hwire : ∃ w, seq.wire row.recv.next = ok w := by unfold seq.wire; simp [lift]
      obtain ⟨wr, hwr⟩ := hwire
      have hbr : seq.reached row.timers.wake now1 = ok true := by
        have h1 : row.timers.wake ≤ now1 := hdue.1
        have h2 : row.timers.wake < seq.FAR := hdue.2
        unfold seq.reached
        simp [h1, h2]
      have hsame_t : SameRows mem (back (some row)) s.rows := by
        obtain ⟨hcnt, hget⟩ := (laws.rows).2.1 sClk.rows i row back hmut row
        refine ⟨hcnt, fun j => ?_⟩
        rw [hget j]
        by_cases hji : j = i
        · subst hji; simp [hrow]
        · simp [hji, sClk]
      refine ⟨back (some row), hsame_t, ?_⟩
      cases hs : row.state <;> simp only [IsOpenDataState, hs] at hopen
      all_goals
        cases hfn : row.send.fin <;> cases hid : row.idle <;>
          (simp only [hs, hfn, hid, bind_ok, uncurry_apply_pair, hwr, hbr,
            eq_self_iff_true, not_true_eq_false, decide_false, decide_not, Bool.decide_eq_true,
            Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
           rw [← hs, ← hfn, ← hid])
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, (htg_idem s.rows ⟨rfl, fun _ => rfl⟩).symm⟩

/-- The public arrival of a data segment on an open data row due at the
arrival clock is the general take on rows equal to the host's
(`take_with_ce_due_to_general_received`), with the same selected slot. -/
theorem data_due_public_take_general {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row false)
    (openRow : IsOpenDataState row.state)
    (due : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (unicast : DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
      TcpTopRel mem laws config key start l h ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ ce_of net dg = ok ce) ∧
      TargetsRow mem start b i row false ∧
      ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
        (tcpTakes mem).arrive s now b = ok (.Done, after) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := dgCeBit dg
  have readCe : ce_of net dg = ok ce := ce_of_eq_dgCeBit addresses network
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_due_to_general_received mem laws s net bytes sy ce now decode find slot openRow due
  let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
  have started : TcpTopRel mem laws config key start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv (s0 := start) (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2⟩ rel
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, ce, rows, started,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after run
  have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows } net bytes sy ce
      (effNow s now) = Tcp.take_general mem start net bytes sy ce now := by
    unfold Tcp.take_general; simp only [TcpLayerStepClock.step_clock_ite]
    by_cases later : now > s.clock
    · have notLater : ¬ now > now := Nat.lt_irrefl _
      simp only [effNow, later, ↓reduceIte, notLater, start, bind_ok, uncurry_apply_pair]
    · simp only [effNow, later, ↓reduceIte, lt_irrefl, start, bind_ok, uncurry_apply_pair]
  rw [input]
  exact takes_arrive_of_take_with_ce mem s after now proto dg addresses network datagram syns readCe
    (raw.trans (rerun.trans run)) (unicast _ _ _ _ _ input addresses network)

/-- A transport arrival selecting a row uses the decoded group verdict before
touching the row (`TcpLayerTopCloseArrivalRoute.arrive_close_transport`, from a
`TargetsRow` of either `<FIN>` flag). -/
theorem arrive_data_transport {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b i row hasFin)
    (unicast : DestinationUnicast b → ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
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
          time ≤ (tcpHostForm config.receive_bytes key).clock l now := by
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

variable {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
  (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize)

/-- The data arrival after a due tick that kept the open data row in its
state: the public take on `start` stepped the clock and ticked slot `i`
(`closed = false`) to `after`, whose slot `i` holds `current` in the row's
state, with the tick's events, records and timing. What remains is the data
segment on `current`. -/
def DataKeptArm : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {rows : Rw} {after : Tcp M Bf Rn Rw Ow Ls} {current : conn.Conn Bf Rn}
    {events : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)},
    TcpTopRel mem laws config key s l h →
    TargetsRow mem s b i row false →
    IsOpenDataState row.state →
    (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
    DestinationUnicast b →
    TcpTopRel mem laws config key { s with rows := rows } l h →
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
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now) →
    Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now) = ok (false, after) →
    TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now) after i →
    SlotSome mem after i current →
    current.state = row.state →
    TcpTopRel mem laws config key after (l ++ events) h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs →
    RowsInv mem laws config key after cs (l ++ events) →
    NotBeforeInv mem laws after cs (l ++ events) →
    DueInv mem laws after cs (l ++ events) →
    (tcpHostForm config.receive_bytes key).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now).val events →
    OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now).val →
    ArriveObl mem laws config key s l h now b

end Arms

#print axioms take_with_ce_due_to_general_received
#print axioms data_due_public_take_general
#print axioms arrive_data_transport

end TcpLayerTopDataArriveDueClose
