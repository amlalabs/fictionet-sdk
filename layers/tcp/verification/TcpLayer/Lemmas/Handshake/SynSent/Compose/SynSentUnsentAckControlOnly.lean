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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Tier1.TakeGeneralResetQueueFull
import TcpLayer.Lemmas.Cookie.NoKeyTactic

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentCompose

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

theorem slot_row_eq
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (ok_inj readB)

/-! ## Section 1: Unsent `SYN-SENT` (quiet non-`<RST>` `<ACK>` with `OwesPrepare`) -/

/-- A non-RST ACK for an unsent SYN requires a reset. The full reset ring
leaves the segment untaken after ticking the selected row. -/
theorem take_general_syn_sent_unsent_ack_full
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp start stepped : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (now effective : U64) (slot : Usize)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (row : conn.Conn Bf Rn) (ring : Slice Owed)
    (clock : Tcp.step_clock mem tcp now = ok (effective, start))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (segment : arrive.seg_of d (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (find : Tcp.find_for mem start net d.fields.source_port d.fields.destination_port =
      ok (some slot))
    (tick : Tcp.tick_row_for_take mem start slot effective = ok (false, stepped))
    (selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows slot = ok (some row))
    (state : row.state = .SynSent)
    (unaBound : row.send.una.val < 2 ^ 62)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (readRing : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref stepped.owed = ok ring)
    (full : stepped.owed_len = Slice.len ring)
    (noKey : tcp.cookies = none := by cookie_none) :
    Tcp.take_general mem tcp net bytes sy ce now = ok (.Untaken, stepped) := by
  obtain ⟨ack, _, reset⟩ := TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec
    mem stepped slot row sg selected state unaBound
  have outside : ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
    apply Bool.or_eq_true_iff.mpr
    by_cases below : ack.val ≤ row.send.iss.val
    · exact Or.inl (decide_eq_true below)
    · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
  have owesReset : Tcp.row_would_owe_reset mem stepped slot sg = ok true := by
    simpa only [noRst, ackSet, Bool.false_eq_true, ↓reduceIte, outside, Bool.true_or] using reset
  have notTimeWait : row.incarnation.state ≠ .TimeWait := by
    change row.state ≠ .TimeWait
    rw [state]
    exact conn.State.noConfusion
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem stepped slot net d.fields.source_port
    d.fields.destination_port sg d.options.mss 0#u32 row selected notTimeWait
  exact TcpLayerTier1.take_general_reset_queue_full mem tcp start stepped net bytes sy ce
    now effective slot d sg ring clock decode segment admitted find tick
    (TcpEffect.rowSynOffer row sg) none handoff readRing full true owesReset
    (fun impossible => by cases impossible)

/-- Any non-`<RST>` `<ACK>` segment targeting an unsent `SYN-SENT` row
(`row.state = .SynSent`, `row.send.max.val ≤ row.send.iss.val`) satisfies
`HostCalls.form.controlOnly` (branch 3a: `phase = .start ∧ activeOpen = true ∧
hdr.flags.ack = true`). -/
theorem synSent_unsent_ack_controlOnly
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have wf := (rows.slot_wf slot row selected).connected four
  obtain ⟨inc, last, matched, _⟩ := wf.matched
  have hphase : phase inc.agreed inc.proto = .start := by
    have hp := matched.phase_eq
    unfold rowPhase at hp
    rw [state] at hp
    have hnot : ¬ (row.send.iss.val < row.send.max.val) := Nat.not_lt.mpr unsent
    simp only [hnot, ↓reduceIte] at hp
    exact hp
  have hlive := matched.live_sync four
  have hopenCall : (entries inc.log).any Entry.openCall = true := by
    have hcl := hlive.1
    unfold connectionLive at hcl
    have hphS : phase inc.agreed (proj (entries inc.log)) = .start := hphase
    rw [hphS] at hcl
    simp only [bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hcl
    exact hcl.1
  have hactive : activeOpen inc.log = true :=
    TcpLayerTopHandshakeSynSentFolded.activeOpen_of_openCall_not_listens hopenCall (hlive.2 state)
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net
      decoded.fields.source_port decoded.fields.destination_port slot row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ :=
    TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (ok_inj readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := ok_inj read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq, noReset] at nativeRst
  have noRstSpec : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (ok_inj nativeRst).symm
  have nativeAck := TcpLayerArrive.has_ack seg.flags
  rw [TcpLayerHas.has_eq, ackSet] at nativeAck
  have ackSpec : spec.header.flags.ack = true := by
    rw [header, ← flags]
    exact (ok_inj nativeAck).symm
  obtain ⟨input, readBelow, dataRead, _⟩ :=
    below_transport_eq h proto dg addr network data
  have parsed : parseHeader input.bytes = spec.header := by
    rw [dataRead]
    exact (TcpLayerTopCloseArriveCommon.received_netSwap wire).2.2.2.2.2.1.symm
  let nm := slotRecordId slot row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  rw [readBelow]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [parsed]; exact noRstSpec,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pairEq ▸ local_, pairEq ▸ remote,
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [localPort],
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [remotePort],
    Or.inl ⟨Or.inr (Or.inr ⟨hphase, hactive⟩), by rw [parsed]; exact ackSpec⟩⟩)⟩

/-! ## Section 4: Zero-duplication `ArriveObl → TakenArriveObl` bridges -/

private theorem tookBelow_append_offered {h : List LayerEv} {b : Bl} :
    tookBelow tcpReading [] (h ++ [.offered b]) = tookBelow tcpReading [] h := by
  have hgo : ∀ (acc : List LayerEv) (xs : List LayerEv),
      tookBelow tcpReading acc (xs ++ [.offered b]) = tookBelow tcpReading acc xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons x rest ih => cases x <;> simp [tookBelow, ih]
  exact hgo [] h

private theorem tookAbove_append_offered {h : List LayerEv} {b : Bl} :
    tookAbove tcpReading [] (h ++ [.offered b]) = tookAbove tcpReading [] h := by
  have hgo : ∀ (acc : List LayerEv) (xs : List LayerEv),
      tookAbove tcpReading acc (xs ++ [.offered b]) = tookAbove tcpReading acc xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons x rest ih => cases x <;> simp [tookAbove, ih]
  exact hgo [] h

private theorem downs_append_offered {h : List LayerEv} {b : Bl} :
    downs (h ++ [.offered b]) = downs h := by
  unfold downs
  rw [List.filterMap_append]
  simp [Ev.asDown]

theorem silent_own_of_offered {rb : Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {h : List LayerEv} {b : Bl}
    (h1 : Kept (tcpHostForm rb key) tcpReading l h)
    (h2 : Kept (tcpHostForm rb key) tcpReading (l ++ es) (h ++ [.offered b])) :
    (∀ e ∈ es, (tcpHostForm rb key).Own e) ∧
    (∀ e ∈ es, (tcpHostForm rb key).down e = []) := by
  have hbel : es.flatMap (tcpHostForm rb key).below = [] := by
    have h1b := h1.below
    have h2b := h2.below
    rw [List.flatMap_append, tookBelow_append_offered, ← h1b] at h2b
    exact List.append_cancel_left (by simpa only [List.append_nil] using h2b)
  have hab : es.flatMap (tcpHostForm rb key).above = [] := by
    have h1a := h1.above
    have h2a := h2.above
    rw [List.flatMap_append, tookAbove_append_offered, ← h1a] at h2a
    exact List.append_cancel_left (by simpa only [List.append_nil] using h2a)
  have hdn : es.flatMap (tcpHostForm rb key).down = [] := by
    have hl1 := h1.down.length_eq
    have hl2 := h2.down.length_eq
    rw [downs_append_offered] at hl2
    have hlen : ((l ++ es).flatMap (tcpHostForm rb key).down).length =
        (l.flatMap (tcpHostForm rb key).down).length := hl2.symm.trans hl1
    rw [List.flatMap_append, List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨fun e he => ⟨?_, ?_⟩, fun e he => ?_⟩
  · exact List.flatMap_eq_nil_iff.mp hbel e he
  · exact List.flatMap_eq_nil_iff.mp hab e he
  · exact List.flatMap_eq_nil_iff.mp hdn e he

theorem listenCarried_proj_eq {Message : Type} {a : Agreed} {l : List (Ev Message)}
    (hclean : proj (entries (startPrefix a l)) = []) :
    proj (entries (listenCarried a l)) = [] := by
  unfold listenCarried
  rw [TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append,
    hclean, List.nil_append]
  have hgo : ∀ xs : List (Ev Message),
      proj (entries (xs.filter fun
        | .entry (.user _ c) => isListenerSetting c
        | .rebuilt (.user _ c) => isListenerSetting c
        | _ => false)) = [] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      cases x with
      | entry e =>
        cases e with
        | user t c =>
          by_cases hc : isListenerSetting c = true
          · have hcons : proj (entries (Ev.entry (Entry.user t c) ::
                rest.filter fun | .entry (.user _ c) => isListenerSetting c
                  | .rebuilt (.user _ c) => isListenerSetting c | _ => false)) =
                proj (entries (rest.filter fun | .entry (.user _ c) => isListenerSetting c
                  | .rebuilt (.user _ c) => isListenerSetting c | _ => false)) := by
              cases c <;> simp only [isListenerSetting] at hc <;> first | exact Bool.noConfusion hc | rfl
            simp only [List.filter_cons, hc, ↓reduceIte, hcons]
            exact ih
          · simp only [List.filter_cons, hc, Bool.false_eq_true, ↓reduceIte]
            exact ih
        | _ =>
          simp only [List.filter_cons]
          exact ih
      | rebuilt e =>
        cases e with
        | user t c =>
          by_cases hc : isListenerSetting c = true
          · have hcons : proj (entries (Ev.rebuilt (Entry.user t c) ::
                rest.filter fun | .entry (.user _ c) => isListenerSetting c
                  | .rebuilt (.user _ c) => isListenerSetting c | _ => false)) =
                proj (entries (rest.filter fun | .entry (.user _ c) => isListenerSetting c
                  | .rebuilt (.user _ c) => isListenerSetting c | _ => false)) := by
              cases c <;> simp only [isListenerSetting] at hc <;> first | exact Bool.noConfusion hc | rfl
            simp only [List.filter_cons, hc, ↓reduceIte, hcons]
            exact ih
          · simp only [List.filter_cons, hc, Bool.false_eq_true, ↓reduceIte]
            exact ih
        | _ =>
          simp only [List.filter_cons]
          exact ih
      | _ =>
        simp only [List.filter_cons]
        exact ih
  exact hgo _

theorem linked_suffix {Message : Type} {b : Option (Conn Message)}
    {xs ys : List (Conn Message)} (h : Linked b (xs ++ ys)) :
    ∃ b', Linked b' ys := by
  induction xs generalizing b with
  | nil => exact ⟨b, h⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact ⟨some x, trivial⟩
      | cons y ys' => exact ⟨some x, h.2⟩
    | cons x2 rest' =>
      exact ih h.2

theorem linked_init_ended {Message : Type} {b : Option (Conn Message)}
    {init : List (Conn Message)} {last : Conn Message}
    (h : Linked b (init ++ [last])) :
    ∀ (k : Nat) (c : Conn Message), init[k]? = some c → ended c.proto = true := by
  induction init generalizing b with
  | nil => intro k c hk; cases hk
  | cons x rest ih =>
    intro k c hk
    rw [List.cons_append] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases rest with
      | nil => exact h.1.1
      | cons _ _ => exact h.1.1
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      cases rest with
      | nil => cases hk
      | cons _ _ => exact ih h.2 k' c hk

theorem ended_nil_false : ended [] = false := rfl

theorem proj_entries_flatten_pevs {Message : Type} (xs : List (Inc Message)) :
    proj (entries (xs.map fun c => c.own).flatten) =
      (xs.map HostCalls.Uniq.pevs).flatten := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, TcpProtoSpec.HostCalls.Uniq.entries_append,
      TcpProtoSpec.HostCalls.Uniq.proj_append, ih]
    rfl

theorem nextStart_eq_none_of_ne_reopened {Message : Type}
    {prev : Conn Message} {bef : Option (Conn Message)}
    (_hSt : prev.start ≠ .reopened) :
    nextStart prev bef = nextStart prev none := by
  unfold nextStart
  cases hgl : prev.proto.getLast? with
  | none => rfl
  | some ev =>
    cases ev with
    | received x =>
      rfl
    | closed _ k =>
      cases k with
      | toListenTimeout => rfl
      | hardIcmp _ => rfl
      | _ => rfl
    | _ => rfl

theorem nextStart_ne_reopened_and_resumed {Message : Type}
    {prev : Conn Message} {bef : Option (Conn Message)}
    (_hSt : prev.start ≠ .reopened)
    (hEnd : ∀ x, prev.proto.getLast? = some (.received x) → x.d.action ≠ .reopen) :
    nextStart prev bef ≠ .reopened ∧ ∀ r, nextStart prev bef ≠ .resumed r := by
  unfold nextStart
  cases hgl : prev.proto.getLast? with
  | none =>
    exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
  | some ev =>
    cases ev with
    | received x =>
      dsimp only
      by_cases htl : x.d.action = .toListen
      · simp only [htl, ↓reduceIte]
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
      · by_cases hre : x.d.action = .reopen
        · exact False.elim (hEnd x hgl hre)
        · simp only [htl, hre, ↓reduceIte]
          exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
    | closed _ k =>
      cases k with
      | toListenTimeout =>
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
      | hardIcmp passive =>
        cases passive <;> exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
      | _ =>
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
    | _ =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩

#print axioms take_general_syn_sent_unsent_ack_full
#print axioms synSent_unsent_ack_controlOnly
end TcpLayerTopHandshakeSynSentCompose
